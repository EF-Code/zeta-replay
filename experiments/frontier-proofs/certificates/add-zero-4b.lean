import Lean
set_option maxHeartbeats 200000
set_option maxRecDepth 4096
theorem zr_textbook_test (n : Nat) : n + 0 = n := by
  have h : n + 0 = n := by
    rfl
  exact h
#print axioms zr_textbook_test
