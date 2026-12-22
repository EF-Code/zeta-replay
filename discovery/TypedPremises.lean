import ProofSearch
import ProofIndex
open Lean Meta Elab Tactic

namespace ZetaTypedPremises

structure Probe where
  name : String
  mode : String
  applicable : Bool := false
  remaining : Nat := 9999
  relationProgress : Bool := false
  overlap : Nat := 0
  residualSize : Nat := 0
  deriving Inhabited

def toJson (p : Probe) : Json :=
  Json.mkObj [("name", Lean.toJson p.name), ("mode",Lean.toJson p.mode),
    ("applicable",Lean.toJson p.applicable),("remaining",Lean.toJson p.remaining),
    ("progress",Lean.toJson p.relationProgress),("overlap",Lean.toJson p.overlap),
    ("residual_size",Lean.toJson p.residualSize)]

def targetKey (g : MVarId) : TacticM String := g.withContext do
  return reprStr (← instantiateMVars (← g.getType))

def tryClose : TacticM Unit := do
  withoutRecover (evalTactic (← ZetaProofSearch.parseAction "all_goals (try (first | assumption | rfl))"))

/-- Probe exactly one action in the current full tactic state. The caller
    restores the original state after each probe. Failed/uncompleted probes
    are not proof results. -/
def probe (name mode : String) : TacticM Probe := do
  let gs ← getUnsolvedGoals
  let before ← gs.mapM targetKey
  let goal ← getMainGoal
  let target ← goal.withContext do instantiateMVars (← goal.getType)
  let p : Probe := {name,mode}
  try
    -- A local heartbeat allowance bounds each probe. The enclosing
    -- process also has a fixed total wall deadline and finite probe count.
    withTheReader Core.Context (fun ctx => {ctx with maxHeartbeats := 5000*1000}) do
      Core.withCurrHeartbeats do
        if mode == "apply" then
          withoutRecover (evalTactic (← ZetaProofSearch.parseAction ("apply " ++ name)))
        else
          withoutRecover (evalTactic (← ZetaProofSearch.parseAction ("zr_forward " ++ name)))
        let mut p := {p with applicable := true}
        if mode == "forward" then
          let g ← getMainGoal
          let overlap ← g.withContext do
            let d ← getLocalDeclFromUserName `zr_fact
            let v ← instantiateMVars d.type
            let a := ZetaProofIndex.constantsOf target
            let b := (ZetaProofIndex.constantsOf v).eraseDups
            pure ((b.filter (fun x => a.contains x)).length)
          p := {p with overlap}
        tryClose
        let remain ← getUnsolvedGoals
        let after ← remain.mapM targetKey
        let size := after.foldl (fun n s => n+s.length) 0
        return {p with remaining := remain.length, relationProgress := before != after, residualSize := size}
  catch _ => return p

def run (names : Array String) (split : Bool) (path : String) : TacticM Unit := do
  let root ← Tactic.saveState
  let mut rows : Array Json := #[]
  -- The slate begins with intros, exactly as the replay plans do.
  withoutRecover (evalTactic (← ZetaProofSearch.parseAction "intros"))
  if split then
    try withoutRecover (evalTactic (← ZetaProofSearch.parseAction "constructor"))
    catch _ =>
      root.restore
      IO.FS.writeFile path (Json.mkObj [("status",Lean.toJson "no_split"),("rows",Json.arr #[])]).compress
      throwError "ZetaTypedPremises: no split"
  let gs ← getUnsolvedGoals
  -- At most two immediate subgoals, using their exact local contexts.
  if gs.isEmpty || gs.length > 2 then
    root.restore
    IO.FS.writeFile path (Json.mkObj [("status",Lean.toJson "unsupported_goal_count"),("rows",Json.arr #[])]).compress
    throwError "ZetaTypedPremises: unsupported split"
  let state ← Tactic.saveState
  for idx in [:gs.length] do
    for name in names do
      for mode in (if split then #["apply"] else #["apply","forward"]) do
        state.restore
        setGoals [gs[idx]!]
        let p ← probe name mode
        rows := rows.push (Json.mkObj [("goal",Lean.toJson idx),("probe",toJson p)])
  root.restore
  IO.FS.writeFile path (Json.mkObj [("status", Lean.toJson "probed"), ("goals", Lean.toJson gs.length), ("rows",Json.arr rows)]).compress
  throwError "ZetaTypedPremises: ranking only; target not certified"

end ZetaTypedPremises
