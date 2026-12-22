import RecursivePlanner
import Lean.Util.CollectAxioms
import Lean.Util.CollectLevelParams
open Lean Meta Elab Tactic
open ZetaRecursivePlanner

namespace ZetaHarvestAudit

def audit (goal : MVarId) (entry : LemmaEntry) (idx : Nat) : TacticM Json := do
  let fail (reason : String) := Json.mkObj [("checked",Lean.toJson false),("reason",Lean.toJson reason)]
  try
    goal.withContext do
      let proof := entry.proof
      let mut fvars : Array Expr := #[]
      for d in ← getLCtx do
        -- Lean may expose the currently elaborating theorem as a recursive
        -- local. A harvested lemma must never use or abstract that hypothesis.
        if d.userName.eraseMacroScopes == `zr_harvest_test then
          if proof.containsFVar d.fvarId then return fail "depends on unresolved target"
        else
          fvars := fvars.push d.toExpr
      let closedProof ← instantiateMVars (← mkLambdaFVars fvars proof (usedOnly := true))
      let closedTy ← instantiateMVars (← inferType closedProof)
      if closedTy.hasFVar || closedProof.hasFVar || closedTy.hasMVar || closedProof.hasMVar then
        return fail "not closed over the root local context"
      unless ← isProp closedTy do return fail "not a proposition"
      let levels := ((CollectLevelParams.State.collect {} closedTy).collect closedProof).params.toList
      let name := Name.mkSimple "zr_harvest_test" |>.append (Name.mkSimple s!"local_cert_{idx}")
      let decl := Declaration.thmDecl {name, levelParams := levels, type := closedTy, value := closedProof}
      -- Isolated environment: no certificate declaration is added to the active proof context.
      let env ← getEnv
      match env.addDeclCore (12000*1000).toUSize 4096 decl none true with
      | .error _ => return fail "independent kernel check rejected"
      | .ok checked =>
        let axioms ← withEnv checked (collectAxioms name)
        let allowed : List Name := [`propext,`Classical.choice,`Quot.sound]
        if !(axioms.all (fun n => allowed.contains n)) then return fail "disallowed axioms"
        let (tyText,proofText) ← withOptions (fun o => o.set `pp.universes (DataValue.ofBool true) |>.set `pp.fullNames (DataValue.ofBool true) |>.set `pp.explicit (DataValue.ofBool true) |>.set `pp.notation (DataValue.ofBool false)) do
          let t ← ppExpr closedTy
          let p ← ppExpr closedProof
          return (t.pretty,p.pretty)
        return Json.mkObj [("checked",Lean.toJson true),("axioms",Lean.toJson (axioms.map Name.toString)),("levels",Lean.toJson (levels.map Name.toString)),("type",Lean.toJson tyText),("proof",Lean.toJson proofText)]
  catch _ => return fail "root context cannot close candidate"

def run (names : Array String) (cap depth bankCap : Nat) (path : String) : TacticM Unit := do
  let root ← Tactic.saveState
  let goal ← getMainGoal
  let count ← IO.mkRef ({used:=0}:Counter)
  let bank ← IO.mkRef (#[] : Array LemmaEntry)
  let start ← IO.getNumHeartbeats
  let solved ← solve (actionPool names) depth cap start count bank bankCap [] 0
  let entries ← bank.get
  root.restore
  let mut records := #[]
  for i in [:entries.size] do
    if let some e := entries[i]? then records := records.push (← audit goal e i)
  IO.FS.writeFile path (Json.mkObj [("target_solved",Lean.toJson solved.isSome),("entries",Json.arr records),("actions",Lean.toJson (← count.get).used)]).compress
  throwError "ZetaHarvestAudit: independent lemma export only"

end ZetaHarvestAudit
