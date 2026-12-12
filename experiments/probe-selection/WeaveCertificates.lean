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

def wovenPath : List Step → List Step
  | [] => []
  | down :: xs => down :: right :: wovenPath xs
  | right :: xs => right :: down :: wovenPath xs

def triangular : Nat → Nat
  | 0 => 0
  | n + 1 => triangular n + n

end ZetaDiscovery
theorem weave_rights_length (xs : List Step) : rights (wovenPath xs) = xs.length := by
  induction xs with
  | nil => decide
  | cons s xs ih => cases s <;> simp only [wovenPath, rights, downs, area, triangular, List.length_cons] at ih ⊢ <;> omega

theorem weave_rights_right_count : ¬ (rights (wovenPath ([down] : List Step)) = rights ([down] : List Step)) := by decide

theorem weave_rights_triangle : ¬ (rights (wovenPath ([down] : List Step)) = triangular ([down] : List Step).length) := by decide

theorem weave_rights_triangle_right : ¬ (rights (wovenPath ([down] : List Step)) = triangular ([down] : List Step).length + rights ([down] : List Step)) := by decide

theorem weave_rights_triangle_down : ¬ (rights (wovenPath ([right] : List Step)) = triangular ([right] : List Step).length + downs ([right] : List Step)) := by decide

theorem weave_rights_triangle_right_tail : ¬ (rights (wovenPath ([down] : List Step)) = triangular ([down] : List Step).length + rights ([down] : List Step) + (([down] : List Step).length - 2)) := by decide

theorem weave_downs_length (xs : List Step) : downs (wovenPath xs) = xs.length := by
  induction xs with
  | nil => decide
  | cons s xs ih => cases s <;> simp only [wovenPath, rights, downs, area, triangular, List.length_cons, weave_rights_length] at ih ⊢ <;> omega

theorem weave_downs_right_count : ¬ (downs (wovenPath ([down] : List Step)) = rights ([down] : List Step)) := by decide

theorem weave_downs_triangle : ¬ (downs (wovenPath ([down] : List Step)) = triangular ([down] : List Step).length) := by decide

theorem weave_downs_triangle_right : ¬ (downs (wovenPath ([down] : List Step)) = triangular ([down] : List Step).length + rights ([down] : List Step)) := by decide

theorem weave_downs_triangle_down : ¬ (downs (wovenPath ([right] : List Step)) = triangular ([right] : List Step).length + downs ([right] : List Step)) := by decide

theorem weave_downs_triangle_right_tail : ¬ (downs (wovenPath ([down] : List Step)) = triangular ([down] : List Step).length + rights ([down] : List Step) + (([down] : List Step).length - 2)) := by decide

theorem weave_area_length : ¬ (area (wovenPath ([down] : List Step)) = ([down] : List Step).length) := by decide

theorem weave_area_right_count : ¬ (area (wovenPath ([down, down] : List Step)) = rights ([down, down] : List Step)) := by decide

theorem weave_area_triangle : ¬ (area (wovenPath ([right] : List Step)) = triangular ([right] : List Step).length) := by decide

theorem weave_area_triangle_right (xs : List Step) : area (wovenPath xs) = triangular xs.length + rights xs := by
  induction xs with
  | nil => decide
  | cons s xs ih => cases s <;> simp only [wovenPath, rights, downs, area, triangular, List.length_cons, weave_rights_length, weave_downs_length] at ih ⊢ <;> omega

theorem weave_area_triangle_down : ¬ (area (wovenPath ([down] : List Step)) = triangular ([down] : List Step).length + downs ([down] : List Step)) := by decide

theorem weave_area_triangle_right_tail : ¬ (area (wovenPath ([down, down, down] : List Step)) = triangular ([down, down, down] : List Step).length + rights ([down, down, down] : List Step) + (([down, down, down] : List Step).length - 2)) := by decide

#print axioms weave_rights_length
#print axioms weave_rights_right_count
#print axioms weave_rights_triangle
#print axioms weave_rights_triangle_right
#print axioms weave_rights_triangle_down
#print axioms weave_rights_triangle_right_tail
#print axioms weave_downs_length
#print axioms weave_downs_right_count
#print axioms weave_downs_triangle
#print axioms weave_downs_triangle_right
#print axioms weave_downs_triangle_down
#print axioms weave_downs_triangle_right_tail
#print axioms weave_area_length
#print axioms weave_area_right_count
#print axioms weave_area_triangle
#print axioms weave_area_triangle_right
#print axioms weave_area_triangle_down
#print axioms weave_area_triangle_right_tail
