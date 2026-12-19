import Lean

open Lean Meta Elab Tactic
open Lean.Meta.Rewrites

namespace ZetaReplay

private def tryTransport (goal : MVarId) (target : Expr)
    (candidate : (Expr ⊕ Name) × Bool × Nat) : TacticM Bool := do
  let (lemma, symm, weight) := candidate
  let saved ← Tactic.saveState
  try
    let some r ← rwLemma (← getMCtx) goal target .assumption lemma symm weight | return false
    if r.result.eNew == target then return false
    setMCtx r.mctx
    let moved ← goal.replaceTargetEq r.result.eNew r.result.eqProof
    moved.withContext do
      let some _ ← Meta.isClass? (← moved.getType) | throwError "not a class target"
      let proof ← synthInstance (← moved.getType)
      moved.assign proof
    replaceMainGoal []
    logInfo m!"zr-transport selected {(if symm then "← " else "")}{r.expr}"
    return true
  catch _ =>
    saved.restore true
    return false

/-- Fixed local-first selector: no supplied premise, at most eight local
    directions and 16 indexed directions, one rewrite per branch. -/
elab "zr_auto_transport" : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let target ← instantiateMVars (← goal.getType)
    let some _ ← Meta.isClass? target | throwError "zr-transport: nonclass target"
    let localRules ← localHypotheses
    for (e, s, w) in localRules.take 8 do
      if ← tryTransport goal target (.inl e, s, w) then return
    let ref ← createModuleTreeRef
    let global ← rewriteCandidates #[] ref target
    for candidate in global.take 16 do
      if ← tryTransport goal target candidate then return
    throwError "zr-transport: bounded selector exhausted"

macro "zr_native_then_transport" : tactic =>
  `(tactic| first | (simp_all; done) | (grind; done) | zr_auto_transport)

end ZetaReplay

