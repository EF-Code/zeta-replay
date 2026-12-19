import Lean

open Lean Meta Elab Tactic
open Lean.Meta.Rewrites

namespace ZetaReplay

private inductive Attempt where
  | noRewrite
  | unchanged
  | lostClass
  | noInstance
  | accepted
  | exceptionAfterRewrite
  | exceptionBeforeRewrite
  deriving BEq

private structure Counts where
  attempted : Nat := 0
  changed : Nat := 0
  unchanged : Nat := 0
  lostClass : Nat := 0
  noInstance : Nat := 0
  exceptions : Nat := 0
  accepted : Nat := 0

private def Counts.add (c : Counts) (attempt : Attempt) : Counts :=
  let c := {c with attempted := c.attempted + 1}
  match attempt with
  | .noRewrite => c
  | .unchanged => {c with unchanged := c.unchanged + 1}
  | .lostClass => {c with changed := c.changed + 1, lostClass := c.lostClass + 1}
  | .noInstance => {c with changed := c.changed + 1, noInstance := c.noInstance + 1}
  | .exceptionBeforeRewrite => {c with exceptions := c.exceptions + 1}
  | .exceptionAfterRewrite => {c with changed := c.changed + 1, exceptions := c.exceptions + 1}
  | .accepted => {c with changed := c.changed + 1, accepted := c.accepted + 1}

private def inspect (goal : MVarId) (target : Expr)
    (candidate : (Expr ⊕ Name) × Bool × Nat) : TacticM Attempt := do
  let (lemma, symm, weight) := candidate
  let saved ← Tactic.saveState
  let mut changed := false
  try
    let some rewritten ← rwLemma (← getMCtx) goal target .assumption lemma symm weight |
      saved.restore true
      return .noRewrite
    if rewritten.result.eNew == target then
      saved.restore true
      return .unchanged
    changed := true
    setMCtx rewritten.mctx
    let moved ← goal.replaceTargetEq rewritten.result.eNew rewritten.result.eqProof
    let status ← moved.withContext do
      let ty ← moved.getType
      let some _ ← Meta.isClass? ty | return .lostClass
      let some p ← synthInstance? ty | return .noInstance
      moved.assign p
      return .accepted
    if status == .accepted then
      replaceMainGoal []
    else
      saved.restore true
    return status
  catch _ =>
    saved.restore true
    return if changed then .exceptionAfterRewrite else .exceptionBeforeRewrite

private def printStats (reason : String) (c : Counts) (localN globalN start : Nat) : TacticM Unit := do
  let used ← IO.getNumHeartbeats
  IO.eprintln s!"zr_transport_telemetry reason={reason} local={localN} indexed={globalN} attempted={c.attempted} changed={c.changed} unchanged={c.unchanged} lost_class={c.lostClass} no_instance={c.noInstance} exceptions={c.exceptions} accepted={c.accepted} raw_heartbeats={used-start}"

/-- Diagnostic-only companion. Search has a cooperative minimum remaining
    heartbeat reserve, in user-visible units; the outer Lean hard cap remains
    in force. This tactic does not change the normal automatic policy. -/
elab "zr_transport_diagnose " reserve:num : tactic => do
  let start ← IO.getNumHeartbeats
  let minRaw := reserve.getNat * 1000
  let goal ← getMainGoal
  let empty : Counts := {}
  goal.withContext do
    let target ← instantiateMVars (← goal.getType)
    let some _ ← Meta.isClass? target |
      printStats "nonclass" empty 0 0 start
      throwError "zr-transport-diagnose: nonclass"
    if (← getMaxHeartbeats) == 0 then
      printStats "no_hard_cap" empty 0 0 start
      throwError "zr-transport-diagnose: set a finite hard cap"
    let locals ← localHypotheses
    let localChoices := locals.take 8
    let mut counts := empty
    for (e,s,w) in localChoices do
      if (← getRemainingHeartbeats) < minRaw then
        printStats "reserve" counts localChoices.size 0 start
        throwError "zr-transport-diagnose: reserve reached"
      let result ← inspect goal target (.inl e,s,w)
      counts := counts.add result
      if result == .accepted then
        printStats "proved" counts localChoices.size 0 start
        return
    if (← getRemainingHeartbeats) < minRaw then
      printStats "reserve" counts localChoices.size 0 start
      throwError "zr-transport-diagnose: reserve reached"
    let globals : Array ((Expr ⊕ Name) × Bool × Nat) ← try
        let ref ← createModuleTreeRef
        pure ((← rewriteCandidates #[] ref target).take 16)
      catch e =>
        printStats "index_exception" counts localChoices.size 0 start
        throw e
    for candidate in globals do
      if (← getRemainingHeartbeats) < minRaw then
        printStats "reserve" counts localChoices.size globals.size start
        throwError "zr-transport-diagnose: reserve reached"
      let result ← inspect goal target candidate
      counts := counts.add result
      if result == .accepted then
        printStats "proved" counts localChoices.size globals.size start
        return
    printStats "exhausted" counts localChoices.size globals.size start
    throwError "zr-transport-diagnose: bounded candidate prefix exhausted"

end ZetaReplay
