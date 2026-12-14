import ForwardApply

open Lean Elab Tactic

namespace ZetaReplay

private structure SearchNode where
  saved : Tactic.SavedState
  depth : Nat
  goals : Nat
  usedHint : Bool

/-- Retain the entire Lean tactic state. In particular, goals sharing a
    metavariable are not detached or solved in independently cloned contexts. -/
elab "zr_search " hint:ident : tactic => do
  let goalCount := (← getUnsolvedGoals).length
  let root ← Tactic.saveState
  let hterm : TSyntax `term := ⟨hint.raw⟩
  let rules : Array (Bool × TSyntax `tactic) := #[
    (false, ← `(tactic| assumption)),
    (false, ← `(tactic| rfl)),
    (false, ← `(tactic| simp_all)),
    (true,  ← `(tactic| apply $hint)),
    (true,  ← `(tactic| rw [$hterm:term])),
    (true,  ← `(tactic| rw [← $hterm:term])),
    (true,  ← `(tactic| (zr_forward $hint as hzr candidate 0; rcases hzr with ⟨wzr, pzr, uzr⟩; refine ⟨wzr, ?_⟩))),
    (true,  ← `(tactic| (zr_forward $hint as hzr candidate 0; rcases hzr with ⟨azr, bzr⟩))),
    (true,  ← `(tactic| zr_forward $hint as hzr candidate 0)),
    (false, ← `(tactic| intro)),
    (false, ← `(tactic| constructor)),
    (false, ← `(tactic| (solve_by_elim; done))),
    (false, ← `(tactic| (omega; done))),
    (false, ← `(tactic| (grind; done)))]
  let mut agenda : Array SearchNode := #[⟨root, 0, goalCount, false⟩]
  let mut expanded : Nat := 0
  let mut hintMoves : Nat := 0
  let mut pendingAfterHint : Nat := 0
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
    for (hintRule, rule) in rules do
      node.saved.restore true
      let before ← getUnsolvedGoals
      let ok ← (do
        withoutRecover <| focus (evalTactic rule)
        pure true) <|> pure false
      if !ok then continue
      let after ← getUnsolvedGoals
      if after == before then continue
      if hintRule then
        hintMoves := hintMoves + 1
        if !after.isEmpty then pendingAfterHint := pendingAfterHint + 1
      if after.isEmpty then
        logInfo m!"zr-search expanded={expanded} hint_moves={hintMoves} residual_moves={pendingAfterHint} proof_depth={node.depth + 1} proof_used_hint={node.usedHint || hintRule}"
        return
      if agenda.size < 64 then
        agenda := agenda.push ⟨← Tactic.saveState, node.depth + 1, after.length, node.usedHint || hintRule⟩
  root.restore true
  throwError "zr-search expanded={expanded} hint_moves={hintMoves} residual_moves={pendingAfterHint}"

end ZetaReplay
