import Lean
theorem zr_textbook_test (P Q : Prop) : P → Q → P ∧ Q := by
  intro hP hQ
  exact ⟨hP, hQ⟩
#print axioms zr_textbook_test
