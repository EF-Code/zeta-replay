module
public meta import Lean

open Lean Meta Elab Tactic
open Lean.Meta.Rewrites

private meta def key : TacticM (List String) := do
  (← getGoals).mapM fun goal => do
    return (← Meta.ppGoal goal).pretty

private meta def finish (tac : Syntax) : TacticM Bool := do
  let state ← saveState
  try
    evalTactic tac
    if (← getGoals).isEmpty then return true
  catch _ => pure ()
  state.restore
  return false

private meta def frontier (prune : Bool) (finisher : Syntax) : TacticM Unit := do
  if ← finish finisher then
    logInfo "zr-frontier 0 0 0 0 0"
    return
  let start ← saveState
  let tree ← createModuleTreeRef
  let mut seen := [← key]
  let mut queue : List (Tactic.SavedState × Nat) := [(start, 0)]
  let mut expanded : Nat := 0
  let mut tried : Nat := 0
  let mut duplicates : Nat := 0
  let mut solved := false
  while !queue.isEmpty && decide (expanded < 3) && !solved do
    let (state, depth) :: tail := queue | break
    queue := tail
    state.restore
    let goal ← getMainGoal
    expanded := expanded + 1
    let rewrites ← goal.withContext do
      findRewrites (← localHypotheses) tree goal (← instantiateMVars (← goal.getType))
        (stopAtRfl := false) (max := 3) (leavePercentHeartbeats := 35)
    for r in rewrites do
      if solved then break
      state.restore
      setMCtx r.mctx
      let next ← goal.replaceTargetEq r.result.eNew r.result.eqProof
      replaceMainGoal (next :: r.result.mvarIds)
      tried := tried + 1
      let k ← key
      if seen.contains k then
        duplicates := duplicates + 1
        if prune then continue
      else
        seen := k :: seen
      if ← finish finisher then
        solved := true
      else if depth + 1 < 3 then
        queue := queue ++ [(← saveState, depth + 1)]
  if !solved then start.restore
  logInfo m!"zr-frontier {expanded} {tried} {duplicates} {queue.length} {seen.length - 1}"

elab "zr_frontier" " => " finisher:tacticSeq : tactic => frontier true finisher

elab "zr_frontier_unpruned" " => " finisher:tacticSeq : tactic => frontier false finisher
