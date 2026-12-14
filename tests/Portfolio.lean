import PremiseRank

example : (2 : Nat) = 2 := by
  zr_portfolio

example (p : Prop) (h : p) : p := by
  zr_test_native_miss
  exact h
