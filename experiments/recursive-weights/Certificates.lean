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
def path_DDR_nil (xs : List Step) : List Step := down :: (down :: (right :: (xs)))
def path_DRD_nil (xs : List Step) : List Step := down :: (right :: (down :: (xs)))
def path_RDR_nil (xs : List Step) : List Step := right :: (down :: (right :: (xs)))
def path_RRD_nil (xs : List Step) : List Step := right :: (right :: (down :: (xs)))
def path_nil_DDR (xs : List Step) : List Step := (((xs ++ [down]) ++ [down]) ++ [right])
def path_nil_DRD (xs : List Step) : List Step := (((xs ++ [down]) ++ [right]) ++ [down])
def path_nil_DRR (xs : List Step) : List Step := (((xs ++ [down]) ++ [right]) ++ [right])
def path_nil_RDR (xs : List Step) : List Step := (((xs ++ [right]) ++ [down]) ++ [right])

theorem law_path_RRD_nil_rights_1_0_2 (xs : List Step) : rights (path_RRD_nil xs) = rights xs + 2 := by
  simp only [path_RRD_nil, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RRD_nil_rights_0_1_1 : ¬ (rights (path_RRD_nil ([] : List Step)) = downs ([] : List Step) + 1) := by decide

theorem law_path_RRD_nil_downs_0_1_1 (xs : List Step) : downs (path_RRD_nil xs) = downs xs + 1 := by
  simp only [path_RRD_nil, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RRD_nil_downs_1_0_0 : ¬ (downs (path_RRD_nil ([] : List Step)) = rights ([] : List Step)) := by decide

theorem law_path_RRD_nil_area_0_0_4 : ¬ (area (path_RRD_nil ([] : List Step)) = area ([] : List Step) + 4) := by decide

theorem law_path_RRD_nil_area_2_2_0 : ¬ (area (path_RRD_nil ([] : List Step)) = area ([] : List Step) + 2 * rights ([] : List Step) + 2 * downs ([] : List Step)) := by decide

theorem law_path_nil_DRR_rights_1_0_2 (xs : List Step) : rights (path_nil_DRR xs) = rights xs + 2 := by
  simp only [path_nil_DRR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_nil_DRR_rights_0_1_3 : ¬ (rights (path_nil_DRR ([] : List Step)) = downs ([] : List Step) + 3) := by decide

theorem law_path_nil_DRR_downs_0_1_1 (xs : List Step) : downs (path_nil_DRR xs) = downs xs + 1 := by
  simp only [path_nil_DRR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_nil_DRR_downs_1_0_0 : ¬ (downs (path_nil_DRR ([] : List Step)) = rights ([] : List Step)) := by decide

theorem law_path_nil_DRR_area_0_0_1 : ¬ (area (path_nil_DRR ([] : List Step)) = area ([] : List Step) + 1) := by decide

theorem law_path_nil_DRR_area_1_0_0 (xs : List Step) : area (path_nil_DRR xs) = area xs + rights xs := by
  simp only [path_nil_DRR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RDR_nil_rights_1_0_2 (xs : List Step) : rights (path_RDR_nil xs) = rights xs + 2 := by
  simp only [path_RDR_nil, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RDR_nil_downs_0_1_1 (xs : List Step) : downs (path_RDR_nil xs) = downs xs + 1 := by
  simp only [path_RDR_nil, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RDR_nil_area_3_0_0 : ¬ (area (path_RDR_nil ([] : List Step)) = area ([] : List Step) + 3 * rights ([] : List Step)) := by decide

theorem law_path_nil_DDR_rights_1_0_1 (xs : List Step) : rights (path_nil_DDR xs) = rights xs + 1 := by
  simp only [path_nil_DDR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_nil_DDR_downs_0_1_2 (xs : List Step) : downs (path_nil_DDR xs) = downs xs + 2 := by
  simp only [path_nil_DDR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_nil_DDR_area_0_2_0 : ¬ (area (path_nil_DDR ([down] : List Step)) = area ([down] : List Step) + 2 * downs ([down] : List Step)) := by decide

theorem law_path_RDR_nil_area_1_0_2 : ¬ (area (path_RDR_nil ([] : List Step)) = area ([] : List Step) + rights ([] : List Step) + 2) := by decide

theorem law_path_nil_DDR_area_2_0_0 (xs : List Step) : area (path_nil_DDR xs) = area xs + 2 * rights xs := by
  simp only [path_nil_DDR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_DRD_nil_rights_1_0_1 (xs : List Step) : rights (path_DRD_nil xs) = rights xs + 1 := by
  simp only [path_DRD_nil, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_DRD_nil_rights_0_1_0 : ¬ (rights (path_DRD_nil ([] : List Step)) = downs ([] : List Step)) := by decide

theorem law_path_DRD_nil_downs_0_1_2 (xs : List Step) : downs (path_DRD_nil xs) = downs xs + 2 := by
  simp only [path_DRD_nil, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_DRD_nil_downs_1_0_1 : ¬ (downs (path_DRD_nil ([] : List Step)) = rights ([] : List Step) + 1) := by decide

theorem law_path_DRD_nil_area_1_0_1 : ¬ (area (path_DRD_nil ([down] : List Step)) = area ([down] : List Step) + rights ([down] : List Step) + 1) := by decide

theorem law_path_DRD_nil_area_1_1_0 : ¬ (area (path_DRD_nil ([] : List Step)) = area ([] : List Step) + rights ([] : List Step) + downs ([] : List Step)) := by decide

theorem law_path_nil_RDR_rights_1_0_2 (xs : List Step) : rights (path_nil_RDR xs) = rights xs + 2 := by
  simp only [path_nil_RDR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_nil_RDR_rights_0_1_1 : ¬ (rights (path_nil_RDR ([] : List Step)) = downs ([] : List Step) + 1) := by decide

theorem law_path_nil_RDR_downs_0_1_1 (xs : List Step) : downs (path_nil_RDR xs) = downs xs + 1 := by
  simp only [path_nil_RDR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_nil_RDR_downs_1_0_0 : ¬ (downs (path_nil_RDR ([] : List Step)) = rights ([] : List Step)) := by decide

theorem law_path_nil_RDR_area_2_0_0 : ¬ (area (path_nil_RDR ([] : List Step)) = area ([] : List Step) + 2 * rights ([] : List Step)) := by decide

theorem law_path_nil_RDR_area_1_1_0 : ¬ (area (path_nil_RDR ([] : List Step)) = area ([] : List Step) + rights ([] : List Step) + downs ([] : List Step)) := by decide

theorem law_path_DDR_nil_rights_1_0_1 (xs : List Step) : rights (path_DDR_nil xs) = rights xs + 1 := by
  simp only [path_DDR_nil, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_DDR_nil_downs_0_1_2 (xs : List Step) : downs (path_DDR_nil xs) = downs xs + 2 := by
  simp only [path_DDR_nil, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_DDR_nil_area_1_0_0 : ¬ (area (path_DDR_nil ([down] : List Step)) = area ([down] : List Step) + rights ([down] : List Step)) := by decide

theorem law_path_nil_DRD_rights_1_0_1 (xs : List Step) : rights (path_nil_DRD xs) = rights xs + 1 := by
  simp only [path_nil_DRD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_nil_DRD_downs_0_1_2 (xs : List Step) : downs (path_nil_DRD xs) = downs xs + 2 := by
  simp only [path_nil_DRD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_nil_DRD_area_3_0_0 : ¬ (area (path_nil_DRD ([] : List Step)) = area ([] : List Step) + 3 * rights ([] : List Step)) := by decide

theorem law_path_DDR_nil_area_0_0_1 : ¬ (area (path_DDR_nil ([] : List Step)) = area ([] : List Step) + 1) := by decide

theorem law_path_nil_DRD_area_0_0_3 : ¬ (area (path_nil_DRD ([] : List Step)) = area ([] : List Step) + 3) := by decide

#print axioms law_path_RRD_nil_rights_1_0_2
#print axioms law_path_RRD_nil_rights_0_1_1
#print axioms law_path_RRD_nil_downs_0_1_1
#print axioms law_path_RRD_nil_downs_1_0_0
#print axioms law_path_RRD_nil_area_0_0_4
#print axioms law_path_RRD_nil_area_2_2_0
#print axioms law_path_nil_DRR_rights_1_0_2
#print axioms law_path_nil_DRR_rights_0_1_3
#print axioms law_path_nil_DRR_downs_0_1_1
#print axioms law_path_nil_DRR_downs_1_0_0
#print axioms law_path_nil_DRR_area_0_0_1
#print axioms law_path_nil_DRR_area_1_0_0
#print axioms law_path_RDR_nil_rights_1_0_2
#print axioms law_path_RDR_nil_downs_0_1_1
#print axioms law_path_RDR_nil_area_3_0_0
#print axioms law_path_nil_DDR_rights_1_0_1
#print axioms law_path_nil_DDR_downs_0_1_2
#print axioms law_path_nil_DDR_area_0_2_0
#print axioms law_path_RDR_nil_area_1_0_2
#print axioms law_path_nil_DDR_area_2_0_0
#print axioms law_path_DRD_nil_rights_1_0_1
#print axioms law_path_DRD_nil_rights_0_1_0
#print axioms law_path_DRD_nil_downs_0_1_2
#print axioms law_path_DRD_nil_downs_1_0_1
#print axioms law_path_DRD_nil_area_1_0_1
#print axioms law_path_DRD_nil_area_1_1_0
#print axioms law_path_nil_RDR_rights_1_0_2
#print axioms law_path_nil_RDR_rights_0_1_1
#print axioms law_path_nil_RDR_downs_0_1_1
#print axioms law_path_nil_RDR_downs_1_0_0
#print axioms law_path_nil_RDR_area_2_0_0
#print axioms law_path_nil_RDR_area_1_1_0
#print axioms law_path_DDR_nil_rights_1_0_1
#print axioms law_path_DDR_nil_downs_0_1_2
#print axioms law_path_DDR_nil_area_1_0_0
#print axioms law_path_nil_DRD_rights_1_0_1
#print axioms law_path_nil_DRD_downs_0_1_2
#print axioms law_path_nil_DRD_area_3_0_0
#print axioms law_path_DDR_nil_area_0_0_1
#print axioms law_path_nil_DRD_area_0_0_3
