import RecursivePlanner
open Lean Elab Tactic
open ZetaRecursivePlanner

theorem zr_bad_branch (p q : Prop) (_ : p) (hf : False) : p ∧ q := False.elim hf

elab "zr_hindsight_canary " bankSize:num : tactic => do
  let cap := bankSize.getNat
  let count ← IO.mkRef ({ used := 0 } : Counter)
  let bank ← IO.mkRef (#[] : Array LemmaEntry)
  let start ← IO.getNumHeartbeats
  let result ← solve #["apply zr_bad_branch","constructor","assumption"]
    4 64 start count bank cap [] 0
  let some tree := result | throwError "canary failed"
  let c ← count.get
  if cap > 0 && c.hits == 0 then throwError "canary failed to reuse a harvested local proof"
  logInfo m!"ZR_HINDSIGHT {cap} {c.used} {c.backtracks} {c.harvests} {c.hits}"
  logInfo m!"ZR_SCRIPT {reprStr (render tree)}"

theorem zr_without_bank (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  zr_hindsight_canary 0

theorem zr_with_bank (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  zr_hindsight_canary 8

theorem zr_plain_replay (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  constructor
  · assumption
  · assumption

#print axioms zr_without_bank
#print axioms zr_with_bank
#print axioms zr_plain_replay
