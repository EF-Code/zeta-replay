import ProofSearch
open Lean Meta Elab Tactic

namespace ZetaPolicyProbe

/-- Return actual states through the Lean pretty printer. The result is an
    observation, not an equivalence key or a certificate. -/
def observe : TacticM (Array Json) := do
  let mut out := #[]
  for g in ← getUnsolvedGoals do
    let row ← g.withContext do
      let mut ctx : Array String := #[]
      for decl in ← getLCtx do
        if decl.isImplementationDetail then continue
        let ty ← ppExpr (← instantiateMVars decl.type)
        ctx := ctx.push s!"{decl.userName} : {ty}"
      let target ← ppExpr (← instantiateMVars (← g.getType))
      let pretty ← Meta.ppGoal g
      pure <| Json.mkObj [("context",toJson ctx),("goal",toJson target.pretty),
        ("pretty",toJson pretty.pretty)]
    out := out.push row
  return out

def bounded (s : String) : TacticM Unit :=
  withTheReader Core.Context (fun ctx => {ctx with maxHeartbeats := 12000*1000}) do
    Core.withCurrHeartbeats do
      withoutRecover (evalTactic (← ZetaProofSearch.parseAction s))

/-- Replay the exact prefix, snapshot it, and independently check each proposal.
    Deliberately fail the outer example: only a separately replayed script can
    count as a proof. -/
def run (steps : Array String) (actions : Array String) (path : String) : TacticM Unit := do
  let initial ← Tactic.saveState
  for s in steps do
    bounded s
  let before ← observe
  let base ← Tactic.saveState
  let mut rows : Array Json := #[]
  for action in actions do
    base.restore
    let mut worked := true
    let mut diagnostic := ""
    try
      bounded action
    catch e =>
      worked := false
      diagnostic := (← e.toMessageData.toString)
    let after ← if worked then observe else pure #[]
    rows := rows.push (Json.mkObj [("action",toJson action),("applied",toJson worked),
      ("goals",toJson after),("diagnostic",toJson diagnostic)])
  initial.restore
  IO.FS.writeFile path (Json.mkObj [("before",toJson before),("rows",toJson rows),
    ("prefix_actions",toJson steps.size),("candidate_actions",toJson actions.size)]).compress
  throwError "ZetaPolicyProbe: observation only"

end ZetaPolicyProbe
