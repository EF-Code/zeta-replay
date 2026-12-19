import Mathlib.Topology.Separation.Basic
set_option maxHeartbeats 250000 in
theorem hammerMathlibSmoke {X : Type*} (A B : Set X) : A ∩ B = B ∩ A := by
  grind only
#print axioms hammerMathlibSmoke
