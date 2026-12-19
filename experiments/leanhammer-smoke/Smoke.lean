import Hammer
set_option maxHeartbeats 250000 in
theorem hammerSmoke (P Q : Prop) (h : P ∧ Q) : Q ∧ P := by
  hammer {parallelism := false, aesopPremises := 0, duperPremisesShort := 0, duperPremisesLong := 0, grindPremises := 0, smtPremises := 0}
#print axioms hammerSmoke
