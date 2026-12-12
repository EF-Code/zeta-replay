import Lean

namespace ZetaDiscovery

inductive Step where
  | down
  | right

open Step

def rights : List Step → Nat
  | [] => 0
  | right :: xs => rights xs + 1
  | down :: xs => rights xs

def downs : List Step → Nat
  | [] => 0
  | down :: xs => downs xs + 1
  | right :: xs => downs xs

-- The number of right-before-down pairs.
def area : List Step → Nat
  | [] => 0
  | down :: xs => area xs
  | right :: xs => area xs + downs xs

def swapSteps : List Step → List Step
  | [] => []
  | down :: xs => right :: swapSteps xs
  | right :: xs => down :: swapSteps xs

end ZetaDiscovery

open ZetaDiscovery ZetaDiscovery.Step
set_option linter.unusedSimpArgs false
theorem refute_law_flip_rights_eq_rights : ¬ (rights (swapSteps ([down] : List Step)) = rights ([down] : List Step)) := by decide
theorem refute_law_flip_rights_eq_area : ¬ (rights (swapSteps ([down] : List Step)) = area ([down] : List Step)) := by decide
theorem refute_law_flip_rights_eq_capacity : ¬ (rights (swapSteps ([down] : List Step)) = rights ([down] : List Step) * downs ([down] : List Step)) := by decide
theorem refute_law_flip_downs_eq_downs : ¬ (downs (swapSteps ([down] : List Step)) = downs ([down] : List Step)) := by decide
theorem refute_law_flip_downs_eq_area : ¬ (downs (swapSteps ([right] : List Step)) = area ([right] : List Step)) := by decide
theorem refute_law_flip_downs_eq_capacity : ¬ (downs (swapSteps ([right] : List Step)) = rights ([right] : List Step) * downs ([right] : List Step)) := by decide
theorem refute_law_flip_area_eq_rights : ¬ (area (swapSteps ([right] : List Step)) = rights ([right] : List Step)) := by decide
theorem refute_law_flip_area_eq_downs : ¬ (area (swapSteps ([down] : List Step)) = downs ([down] : List Step)) := by decide
theorem refute_law_flip_area_eq_area : ¬ (area (swapSteps ([down, right] : List Step)) = area ([down, right] : List Step)) := by decide
theorem refute_law_flip_area_eq_capacity : ¬ (area (swapSteps ([right, down] : List Step)) = rights ([right, down] : List Step) * downs ([right, down] : List Step)) := by decide
theorem refute_law_area_pair_eq_rights : ¬ (area (swapSteps ([right] : List Step)) + area ([right] : List Step) = rights ([right] : List Step)) := by decide
theorem refute_law_area_pair_eq_downs : ¬ (area (swapSteps ([down] : List Step)) + area ([down] : List Step) = downs ([down] : List Step)) := by decide
theorem refute_law_area_pair_eq_area : ¬ (area (swapSteps ([down, right] : List Step)) + area ([down, right] : List Step) = area ([down, right] : List Step)) := by decide
theorem refute_law_area_pair_le_nine : ¬ (area (swapSteps ([down, down, down, down, down, right, right] : List Step)) + area ([down, down, down, down, down, right, right] : List Step) ≤ 9) := by decide
#print axioms refute_law_flip_rights_eq_rights
#print axioms refute_law_flip_rights_eq_area
#print axioms refute_law_flip_rights_eq_capacity
#print axioms refute_law_flip_downs_eq_downs
#print axioms refute_law_flip_downs_eq_area
#print axioms refute_law_flip_downs_eq_capacity
#print axioms refute_law_flip_area_eq_rights
#print axioms refute_law_flip_area_eq_downs
#print axioms refute_law_flip_area_eq_area
#print axioms refute_law_flip_area_eq_capacity
#print axioms refute_law_area_pair_eq_rights
#print axioms refute_law_area_pair_eq_downs
#print axioms refute_law_area_pair_eq_area
#print axioms refute_law_area_pair_le_nine
