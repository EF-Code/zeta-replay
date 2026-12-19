import Hammer
import Mathlib.Topology.Separation.Basic
set_option maxHeartbeats 250000 in
theorem hammerMathlibSmoke {X : Type*} (A B : Set X) : A ∩ B = B ∩ A := by
  hammer {parallelism := false, aesopPremises := 0, duperPremisesShort := 0, duperPremisesLong := 0, grindPremises := 0, smtPremises := 0}
#print axioms hammerMathlibSmoke
