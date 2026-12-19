import Mathlib.Combinatorics.SimpleGraph.Basic
set_option maxHeartbeats 250000 in
theorem emptyGraphHasNoEdgeWitness : ¬ Nonempty ((⊥ : SimpleGraph Bool).edgeSet) := by
  rw [SimpleGraph.edgeSet_bot]
  simp
#print axioms emptyGraphHasNoEdgeWitness
