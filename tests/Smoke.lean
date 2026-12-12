import Lean

theorem nonempty_steps (n : Nat) : n + 0 = n := by
  rfl

theorem unicode_steps (α : Type) (a b : α) (h : a = b) : b = a := by
  symm
  exact h

theorem alternatives (x : Nat) : x = x := by
  first | contradiction | rfl
