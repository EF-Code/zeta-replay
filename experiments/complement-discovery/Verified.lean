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
theorem law_flip_rights_eq_downs (xs : List Step) : rights (swapSteps xs) = downs xs := by
  induction xs with
  | nil => decide
  | cons s xs ih => cases s <;> simp only [swapSteps, rights, downs, area, Nat.succ_mul, Nat.mul_succ] at ih ⊢ <;> omega

theorem law_flip_downs_eq_rights (xs : List Step) : downs (swapSteps xs) = rights xs := by
  induction xs with
  | nil => decide
  | cons s xs ih => cases s <;> simp only [swapSteps, rights, downs, area, Nat.succ_mul, Nat.mul_succ, law_flip_rights_eq_downs] at ih ⊢ <;> omega

theorem law_area_pair_eq_capacity (xs : List Step) : area (swapSteps xs) + area xs = rights xs * downs xs := by
  induction xs with
  | nil => decide
  | cons s xs ih => cases s <;> simp only [swapSteps, rights, downs, area, Nat.succ_mul, Nat.mul_succ, law_flip_rights_eq_downs, law_flip_downs_eq_rights] at ih ⊢ <;> omega

#print axioms law_flip_rights_eq_downs
#print axioms law_flip_downs_eq_rights
#print axioms law_area_pair_eq_capacity
