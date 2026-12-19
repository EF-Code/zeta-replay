import Mathlib.Data.Set.Finite.Basic
set_option maxHeartbeats 250000 in
theorem emptySubtypeIsNotNonempty : ¬ Nonempty (∅ : Set Bool) := by simp
#print axioms emptySubtypeIsNotNonempty
