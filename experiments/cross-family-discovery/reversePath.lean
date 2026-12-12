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

namespace ZetaDiscovery
open Step

def reversePath : List Step → List Step
  | [] => []
  | s :: xs => reversePath xs ++ [s]

def doubleSteps : List Step → List Step
  | [] => []
  | s :: xs => s :: s :: doubleSteps xs

-- Fixed lemmas for the prover. None mentions either target transformation.
theorem rights_append_step (xs : List Step) (s : Step) :
    rights (xs ++ [s]) = rights xs + (match s with | right => 1 | down => 0) := by
  induction xs with
  | nil => cases s <;> decide
  | cons x xs ih =>
      cases x <;> simp only [List.cons_append, rights, ih] <;> omega

theorem downs_append_step (xs : List Step) (s : Step) :
    downs (xs ++ [s]) = downs xs + (match s with | down => 1 | right => 0) := by
  induction xs with
  | nil => cases s <;> decide
  | cons x xs ih =>
      cases x <;> simp only [List.cons_append, downs, ih] <;> omega

theorem area_append_step (xs : List Step) (s : Step) :
    area (xs ++ [s]) = area xs + (match s with | down => rights xs | right => 0) := by
  induction xs with
  | nil => cases s <;> decide
  | cons x xs ih =>
      cases x <;> cases s <;> simp only [List.cons_append, area, rights, ih, downs_append_step] <;> omega

end ZetaDiscovery

open ZetaDiscovery ZetaDiscovery.Step
set_option linter.unusedSimpArgs false
theorem law_reversePath_rights_eq_rights (xs : List Step) : rights (reversePath xs) = rights xs := by
  induction xs with
  | nil => decide
  | cons s xs ih => cases s <;> simp only [reversePath, rights, downs, area, Nat.succ_mul, Nat.mul_succ, rights_append_step, downs_append_step, area_append_step] at ih ⊢ <;> omega

theorem refute_law_reversePath_rights_eq_downs : ¬ (rights (reversePath ([down] : List Step)) = downs ([down] : List Step)) := by decide

theorem refute_law_reversePath_rights_eq_area : ¬ (rights (reversePath ([right] : List Step)) = area ([right] : List Step)) := by decide

theorem refute_law_reversePath_rights_eq_capacity : ¬ (rights (reversePath ([right] : List Step)) = rights ([right] : List Step) * downs ([right] : List Step)) := by decide

theorem refute_law_reversePath_downs_eq_rights : ¬ (downs (reversePath ([down] : List Step)) = rights ([down] : List Step)) := by decide

theorem law_reversePath_downs_eq_downs (xs : List Step) : downs (reversePath xs) = downs xs := by
  induction xs with
  | nil => decide
  | cons s xs ih => cases s <;> simp only [reversePath, rights, downs, area, Nat.succ_mul, Nat.mul_succ, rights_append_step, downs_append_step, area_append_step, law_reversePath_rights_eq_rights] at ih ⊢ <;> omega

theorem refute_law_reversePath_downs_eq_area : ¬ (downs (reversePath ([down] : List Step)) = area ([down] : List Step)) := by decide

theorem refute_law_reversePath_downs_eq_capacity : ¬ (downs (reversePath ([down] : List Step)) = rights ([down] : List Step) * downs ([down] : List Step)) := by decide

theorem refute_law_reversePath_area_eq_rights : ¬ (area (reversePath ([right] : List Step)) = rights ([right] : List Step)) := by decide

theorem refute_law_reversePath_area_eq_downs : ¬ (area (reversePath ([down] : List Step)) = downs ([down] : List Step)) := by decide

theorem refute_law_reversePath_area_eq_area : ¬ (area (reversePath ([down, right] : List Step)) = area ([down, right] : List Step)) := by decide

theorem refute_law_reversePath_area_eq_capacity : ¬ (area (reversePath ([right, down] : List Step)) = rights ([right, down] : List Step) * downs ([right, down] : List Step)) := by decide

theorem refute_law_reversePath_area_pair_eq_rights : ¬ (area (reversePath ([right] : List Step)) + area ([right] : List Step) = rights ([right] : List Step)) := by decide

theorem refute_law_reversePath_area_pair_eq_downs : ¬ (area (reversePath ([down] : List Step)) + area ([down] : List Step) = downs ([down] : List Step)) := by decide

theorem refute_law_reversePath_area_pair_eq_area : ¬ (area (reversePath ([down, right] : List Step)) + area ([down, right] : List Step) = area ([down, right] : List Step)) := by decide

theorem law_reversePath_area_pair_eq_capacity (xs : List Step) : area (reversePath xs) + area xs = rights xs * downs xs := by
  induction xs with
  | nil => decide
  | cons s xs ih => cases s <;> simp only [reversePath, rights, downs, area, Nat.succ_mul, Nat.mul_succ, rights_append_step, downs_append_step, area_append_step, law_reversePath_rights_eq_rights, law_reversePath_downs_eq_downs] at ih ⊢ <;> omega

#print axioms ZetaDiscovery.rights_append_step
#print axioms ZetaDiscovery.downs_append_step
#print axioms ZetaDiscovery.area_append_step
#print axioms law_reversePath_rights_eq_rights
#print axioms law_reversePath_downs_eq_downs
#print axioms law_reversePath_area_pair_eq_capacity
#print axioms refute_law_reversePath_rights_eq_downs
#print axioms refute_law_reversePath_rights_eq_area
#print axioms refute_law_reversePath_rights_eq_capacity
#print axioms refute_law_reversePath_downs_eq_rights
#print axioms refute_law_reversePath_downs_eq_area
#print axioms refute_law_reversePath_downs_eq_capacity
#print axioms refute_law_reversePath_area_eq_rights
#print axioms refute_law_reversePath_area_eq_downs
#print axioms refute_law_reversePath_area_eq_area
#print axioms refute_law_reversePath_area_eq_capacity
#print axioms refute_law_reversePath_area_pair_eq_rights
#print axioms refute_law_reversePath_area_pair_eq_downs
#print axioms refute_law_reversePath_area_pair_eq_area
