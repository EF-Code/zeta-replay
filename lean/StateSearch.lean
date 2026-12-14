import ForwardApply

open Lean Elab Tactic

namespace ZetaReplay

private structure SearchNode where
  saved : Tactic.SavedState
  depth : Nat
  goals : Nat
  usedHint : Bool
  usedResidual : Bool

private structure ShortlistCandidate where
  rank : Nat
  hint : TSyntax `ident
  cachedApply : Option Tactic.SavedState := none
  goalsAfterApply : Nat := 0

private structure SearchRule where
  rank : Nat -- Zero for generic tactics.
  tactic : TSyntax `tactic
  cachedAtRoot : Option Tactic.SavedState := none

private def applicationProbe (root : Tactic.SavedState) (hint : TSyntax `ident) :
    TacticM (Option (Nat × Tactic.SavedState)) := do
  root.restore true
  let before ← getUnsolvedGoals
  let start ← IO.getNumHeartbeats
  let ctx ← readThe Core.Context
  -- Rebase the local cap, but never increase the remaining theorem budget.
  let remaining := if ctx.maxHeartbeats == 0 then 4_000_000
                   else ctx.maxHeartbeats - (start - ctx.initHeartbeats)
  if remaining == 0 then
    Core.checkMaxHeartbeats "zr-probe"
    return none
  let applyRule ← `(tactic| apply $hint)
  let ok ← withTheReader Core.Context
      (fun c => {c with initHeartbeats := start, maxHeartbeats := min 4_000_000 remaining}) do
    (do
      withoutRecover <| focus (evalTactic applyRule)
      Core.checkMaxHeartbeats "zr-probe"
      pure true) <|> pure false
  if !ok then return none
  let after ← getUnsolvedGoals
  if before == after then return none
  return some (after.length, ← Tactic.saveState)

private def premiseRules (rank : Nat) (hint : TSyntax `ident)
    (cached : Option Tactic.SavedState := none) : TacticM (Array SearchRule) := do
  let hterm : TSyntax `term := ⟨hint.raw⟩
  return #[
      ⟨rank, ← `(tactic| apply $hint), cached⟩,
      ⟨rank, ← `(tactic| rw [$hterm:term]), none⟩,
      ⟨rank, ← `(tactic| rw [← $hterm:term]), none⟩,
      ⟨rank, ← `(tactic| (zr_forward $hint as hzr candidate 0; rcases hzr with ⟨wzr, pzr, uzr⟩; refine ⟨wzr, ?_⟩)), none⟩,
      ⟨rank, ← `(tactic| (zr_forward $hint as hzr candidate 0; rcases hzr with ⟨azr, bzr⟩)), none⟩,
      ⟨rank, ← `(tactic| zr_forward $hint as hzr candidate 0), none⟩]

/-- All arms share the same proof-state queue and global theorem heartbeat budget.
    A useful bounded probe is replayed from its complete saved state, not rerun. -/
def runPremiseSearch (hints : Array (TSyntax `ident)) (rerank : Bool := false)
    (residual : Option (TacticM (String × Option Name)) := none) : TacticM Unit := do
  let searchStart ← IO.getNumHeartbeats
  let goalCount := (← getUnsolvedGoals).length
  let root ← Tactic.saveState
  let mut candidates : Array ShortlistCandidate := #[]
  let mut probesUseful : Nat := 0
  for idx in [:hints.size] do
    let hint := hints[idx]!
    let rank := idx + 1
    let probe ← if rerank then applicationProbe root hint else pure none
    Core.checkMaxHeartbeats "zr-shortlist"
    if let some (n, saved) := probe then
      probesUseful := probesUseful + 1
      candidates := candidates.push ⟨rank, hint, some saved, n⟩
    else
      candidates := candidates.push ⟨rank, hint, none, 0⟩
  let afterProbes ← IO.getNumHeartbeats
  let probeCost := if rerank then afterProbes - searchStart else 0
  root.restore true
  if rerank then
    candidates := candidates.qsort fun a b =>
      match a.cachedApply.isSome, b.cachedApply.isSome with
      | true, false => true
      | false, true => false
      | true, true =>
        a.goalsAfterApply < b.goalsAfterApply ||
          (a.goalsAfterApply == b.goalsAfterApply && a.rank < b.rank)
      | false, false => a.rank < b.rank
  let order := candidates.toList.map (·.rank)
  let mut rules : Array SearchRule := #[
    ⟨0, ← `(tactic| assumption), none⟩,
    ⟨0, ← `(tactic| rfl), none⟩,
    ⟨0, ← `(tactic| simp_all), none⟩]
  for c in candidates do
    rules := rules ++ (← premiseRules c.rank c.hint c.cachedApply)
  rules := rules ++ #[
    ⟨0, ← `(tactic| intro), none⟩,
    ⟨0, ← `(tactic| constructor), none⟩,
    ⟨0, ← `(tactic| (solve_by_elim; done)), none⟩,
    ⟨0, ← `(tactic| (omega; done)), none⟩,
    ⟨0, ← `(tactic| (grind; done)), none⟩]
  let mut agenda : Array SearchNode := #[⟨root, 0, goalCount, false, false⟩]
  let mut expanded : Nat := 0
  let mut hintMoves : Nat := 0
  let mut pendingAfterHint : Nat := 0
  let mut firstUsefulRank : Nat := 0
  let mut reused : Nat := 0
  let mut lateStatus := "not_attempted"
  let mut lateName := "-"
  let mut lateMoves : Nat := 0
  let mut lateDepth : Nat := 0
  let mut lateCost : Nat := 0
  while expanded < 16 && !agenda.isEmpty do
    let mut best := 0
    for j in [1:agenda.size] do
      let some x := agenda[j]? | continue
      let some y := agenda[best]? | continue
      if 2 * x.goals + x.depth < 2 * y.goals + y.depth then best := j
    let some node := agenda[best]? | break
    agenda := agenda.extract 0 best ++ agenda.extract (best + 1) agenda.size
    if node.depth >= 5 then continue
    expanded := expanded + 1
    let mut localRules := rules
    let mut i := 0
    while i < localRules.size ||
        (node.usedHint && residual.isSome && lateStatus == "not_attempted") do
      if i == localRules.size then
        if let some retrieve := residual then
          node.saved.restore true
          let start ← IO.getNumHeartbeats
          let (status, name) ← retrieve
          lateCost := (← IO.getNumHeartbeats) - start
          lateStatus := status
          lateDepth := node.depth
          if let some premise := name then
            lateName := premise.toString
            localRules := localRules ++ (← premiseRules (hints.size + 1) (mkIdent premise))
        continue
      let some rule := localRules[i]? | break
      i := i + 1
      let isLate := rule.rank > hints.size
      Core.checkMaxHeartbeats "zr-shortlist"
      let hintRule := rule.rank != 0
      node.saved.restore true
      let before ← getUnsolvedGoals
      let mut ok := false
      if node.depth == 0 && rule.cachedAtRoot.isSome then
        if let some cached := rule.cachedAtRoot then
          cached.restore true
          reused := reused + 1
          ok := true
      else
        ok ← (do
          withoutRecover <| focus (evalTactic rule.tactic)
          pure true) <|> pure false
      Core.checkMaxHeartbeats "zr-shortlist"
      if !ok then continue
      let after ← getUnsolvedGoals
      if after == before then continue
      if isLate then lateMoves := lateMoves + 1
      if hintRule then
        if firstUsefulRank == 0 then firstUsefulRank := rule.rank
        hintMoves := hintMoves + 1
        if !after.isEmpty then pendingAfterHint := pendingAfterHint + 1
      if after.isEmpty then
        let searchCost := (← IO.getNumHeartbeats) - searchStart
        logInfo m!"zr-search expanded={expanded} hint_moves={hintMoves} residual_moves={pendingAfterHint} proof_depth={node.depth + 1} proof_used_hint={node.usedHint || hintRule} first_useful_rank={firstUsefulRank} probes_useful={probesUseful} reused={reused} order={order} probe_raw_heartbeats={probeCost} search_raw_heartbeats={searchCost} late_status={lateStatus} late_name={lateName} late_depth={lateDepth} late_raw_heartbeats={lateCost} late_moves={lateMoves} proof_used_late={node.usedResidual || isLate}"
        return
      if agenda.size < 64 then
        agenda := agenda.push ⟨← Tactic.saveState, node.depth + 1, after.length, node.usedHint || hintRule, node.usedResidual || isLate⟩
  let searchCost := (← IO.getNumHeartbeats) - searchStart
  root.restore true
  throwError "zr-search expanded={expanded} hint_moves={hintMoves} residual_moves={pendingAfterHint} first_useful_rank={firstUsefulRank} probes_useful={probesUseful} reused={reused} order={order} probe_raw_heartbeats={probeCost} search_raw_heartbeats={searchCost} late_status={lateStatus} late_name={lateName} late_depth={lateDepth} late_raw_heartbeats={lateCost} late_moves={lateMoves}"

/-- Retain the entire tactic state, including shared metavariable obligations. -/
elab "zr_search " hint:ident : tactic => runPremiseSearch #[hint]

/-- Test a specified shortlist (used for state reuse regression fixtures). -/
elab "zr_probe_search " hints:ident,+ : tactic => runPremiseSearch hints.getElems true

end ZetaReplay
