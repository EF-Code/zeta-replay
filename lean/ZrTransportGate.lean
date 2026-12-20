import ZrTransportAuto

open Lean Meta Elab Tactic
open Lean.Meta.Rewrites

namespace ZetaReplay

/-- A cheap, namespace-blind probe. It does not call typeclass synthesis or
    consult the module rewrite index. Restore all probe metavariables. -/
private def localTransportSignal (goal : MVarId) (target : Expr) : TacticM Bool := do
  let some cls ← Meta.isClass? target | return false
  let rules ← localHypotheses
  for (e, s, w) in rules.take 4 do
    let saved ← Tactic.saveState
    let mut hit := false
    try
      if let some r ← rwLemma (← getMCtx) goal target .assumption (.inl e) s w then
        setMCtx r.mctx
        let moved ← instantiateMVars r.result.eNew
        hit := moved != target && (← Meta.isClass? moved) == some cls
    catch _ =>
      pure ()
    saved.restore true
    if hit then return true
  return false

elab "zr_gated_transport" : tactic => do
  let goal ← getMainGoal
  let dispatch ← goal.withContext do
    localTransportSignal goal (← instantiateMVars (← goal.getType))
  unless dispatch do throwError "zr-gate: abstained"
  try
    evalTactic (← `(tactic| zr_auto_transport))
    logInfo "zr-gate: dispatched"
  catch _ =>
    throwError "zr-gate: dispatched but transport failed"

end ZetaReplay
