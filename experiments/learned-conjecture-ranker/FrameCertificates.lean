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

namespace ZetaDiscovery
open Step
def framedPath (xs : List Step) : List Step := down :: right :: (xs ++ [down])
end ZetaDiscovery
theorem frame_rights_count_right (xs : List Step) : rights (framedPath xs) = rights xs + 1 := by
  simp only [framedPath, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem frame_rights_count_down : ¬ (rights (framedPath ([] : List Step)) = downs ([] : List Step) + 2) := by decide

theorem frame_rights_area_linear : ¬ (rights (framedPath ([down] : List Step)) = area ([down] : List Step) + rights ([down] : List Step) + downs ([down] : List Step) + 1) := by decide

theorem frame_rights_linear : ¬ (rights (framedPath ([down] : List Step)) = rights ([down] : List Step) + downs ([down] : List Step) + 1) := by decide

theorem frame_rights_two_area_linear : ¬ (rights (framedPath ([down] : List Step)) = 2 * area ([down] : List Step) + rights ([down] : List Step) + downs ([down] : List Step) + 1) := by decide

theorem frame_downs_count_right : ¬ (downs (framedPath ([] : List Step)) = rights ([] : List Step) + 1) := by decide

theorem frame_downs_count_down (xs : List Step) : downs (framedPath xs) = downs xs + 2 := by
  simp only [framedPath, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem frame_downs_area_linear : ¬ (downs (framedPath ([] : List Step)) = area ([] : List Step) + rights ([] : List Step) + downs ([] : List Step) + 1) := by decide

theorem frame_downs_linear : ¬ (downs (framedPath ([] : List Step)) = rights ([] : List Step) + downs ([] : List Step) + 1) := by decide

theorem frame_downs_two_area_linear : ¬ (downs (framedPath ([] : List Step)) = 2 * area ([] : List Step) + rights ([] : List Step) + downs ([] : List Step) + 1) := by decide

theorem frame_area_count_right : ¬ (area (framedPath ([down] : List Step)) = rights ([down] : List Step) + 1) := by decide

theorem frame_area_count_down : ¬ (area (framedPath ([] : List Step)) = downs ([] : List Step) + 2) := by decide

theorem frame_area_area_linear (xs : List Step) : area (framedPath xs) = area xs + rights xs + downs xs + 1 := by
  simp only [framedPath, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem frame_area_linear : ¬ (area (framedPath ([right, down] : List Step)) = rights ([right, down] : List Step) + downs ([right, down] : List Step) + 1) := by decide

theorem frame_area_two_area_linear : ¬ (area (framedPath ([right, down] : List Step)) = 2 * area ([right, down] : List Step) + rights ([right, down] : List Step) + downs ([right, down] : List Step) + 1) := by decide

#print axioms ZetaDiscovery.rights_append_step
#print axioms ZetaDiscovery.downs_append_step
#print axioms ZetaDiscovery.area_append_step
#print axioms frame_rights_count_right
#print axioms frame_rights_count_down
#print axioms frame_rights_area_linear
#print axioms frame_rights_linear
#print axioms frame_rights_two_area_linear
#print axioms frame_downs_count_right
#print axioms frame_downs_count_down
#print axioms frame_downs_area_linear
#print axioms frame_downs_linear
#print axioms frame_downs_two_area_linear
#print axioms frame_area_count_right
#print axioms frame_area_count_down
#print axioms frame_area_area_linear
#print axioms frame_area_linear
#print axioms frame_area_two_area_linear
