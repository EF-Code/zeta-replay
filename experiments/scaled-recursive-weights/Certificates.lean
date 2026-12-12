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
def path_DD_R (xs : List Step) : List Step := down :: (down :: ((xs ++ [right])))
def path_DR_DRR (xs : List Step) : List Step := down :: (right :: ((((xs ++ [down]) ++ [right]) ++ [right])))
def path_DR_RR (xs : List Step) : List Step := down :: (right :: (((xs ++ [right]) ++ [right])))
def path_D_DRRR (xs : List Step) : List Step := down :: (((((xs ++ [down]) ++ [right]) ++ [right]) ++ [right]))
def path_RDDR_nil (xs : List Step) : List Step := right :: (down :: (down :: (right :: (xs))))
def path_RD_DD (xs : List Step) : List Step := right :: (down :: (((xs ++ [down]) ++ [down])))
def path_RRDD_nil (xs : List Step) : List Step := right :: (right :: (down :: (down :: (xs))))
def path_RR_DDR (xs : List Step) : List Step := right :: (right :: ((((xs ++ [down]) ++ [down]) ++ [right])))
def path_R_DRD (xs : List Step) : List Step := right :: ((((xs ++ [down]) ++ [right]) ++ [down]))
def path_nil_DDRR (xs : List Step) : List Step := ((((xs ++ [down]) ++ [down]) ++ [right]) ++ [right])
def path_nil_RDRD (xs : List Step) : List Step := ((((xs ++ [right]) ++ [down]) ++ [right]) ++ [down])
def path_nil_RRDD (xs : List Step) : List Step := ((((xs ++ [right]) ++ [right]) ++ [down]) ++ [down])

theorem law_path_RRDD_nil_rights_1_0_2 (xs : List Step) : rights (path_RRDD_nil xs) = rights xs + 2 := by
  simp only [path_RRDD_nil, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RRDD_nil_rights_0_1_1 : ¬ (rights (path_RRDD_nil ([] : List Step)) = downs ([] : List Step) + 1) := by decide

theorem law_path_RRDD_nil_rights_0_1_3 : ¬ (rights (path_RRDD_nil ([] : List Step)) = downs ([] : List Step) + 3) := by decide

theorem law_path_RRDD_nil_rights_1_0_0 : ¬ (rights (path_RRDD_nil ([] : List Step)) = rights ([] : List Step)) := by decide

theorem law_path_RRDD_nil_downs_0_1_2 (xs : List Step) : downs (path_RRDD_nil xs) = downs xs + 2 := by
  simp only [path_RRDD_nil, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RRDD_nil_downs_1_0_1 : ¬ (downs (path_RRDD_nil ([] : List Step)) = rights ([] : List Step) + 1) := by decide

theorem law_path_RRDD_nil_downs_1_0_3 : ¬ (downs (path_RRDD_nil ([] : List Step)) = rights ([] : List Step) + 3) := by decide

theorem law_path_RRDD_nil_downs_1_0_0 : ¬ (downs (path_RRDD_nil ([] : List Step)) = rights ([] : List Step)) := by decide

theorem law_path_RRDD_nil_area_1_0_5 : ¬ (area (path_RRDD_nil ([] : List Step)) = area ([] : List Step) + rights ([] : List Step) + 5) := by decide

theorem law_path_RRDD_nil_area_1_1_4 : ¬ (area (path_RRDD_nil ([down] : List Step)) = area ([down] : List Step) + rights ([down] : List Step) + downs ([down] : List Step) + 4) := by decide

theorem law_path_RRDD_nil_area_2_0_4 : ¬ (area (path_RRDD_nil ([down] : List Step)) = area ([down] : List Step) + 2 * rights ([down] : List Step) + 4) := by decide

theorem law_path_RRDD_nil_area_2_1_3 : ¬ (area (path_RRDD_nil ([] : List Step)) = area ([] : List Step) + 2 * rights ([] : List Step) + downs ([] : List Step) + 3) := by decide

theorem law_path_nil_DDRR_rights_1_0_2 (xs : List Step) : rights (path_nil_DDRR xs) = rights xs + 2 := by
  simp only [path_nil_DDRR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_nil_DDRR_rights_0_1_1 : ¬ (rights (path_nil_DDRR ([] : List Step)) = downs ([] : List Step) + 1) := by decide

theorem law_path_nil_DDRR_rights_0_1_3 : ¬ (rights (path_nil_DDRR ([] : List Step)) = downs ([] : List Step) + 3) := by decide

theorem law_path_nil_DDRR_rights_1_0_0 : ¬ (rights (path_nil_DDRR ([] : List Step)) = rights ([] : List Step)) := by decide

theorem law_path_nil_DDRR_downs_0_1_2 (xs : List Step) : downs (path_nil_DDRR xs) = downs xs + 2 := by
  simp only [path_nil_DDRR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_nil_DDRR_downs_1_0_1 : ¬ (downs (path_nil_DDRR ([] : List Step)) = rights ([] : List Step) + 1) := by decide

theorem law_path_nil_DDRR_downs_1_0_3 : ¬ (downs (path_nil_DDRR ([] : List Step)) = rights ([] : List Step) + 3) := by decide

theorem law_path_nil_DDRR_downs_1_0_0 : ¬ (downs (path_nil_DDRR ([] : List Step)) = rights ([] : List Step)) := by decide

theorem law_path_nil_DDRR_area_2_0_0 (xs : List Step) : area (path_nil_DDRR xs) = area xs + 2 * rights xs := by
  simp only [path_nil_DDRR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_nil_DDRR_area_1_1_0 : ¬ (area (path_nil_DDRR ([down] : List Step)) = area ([down] : List Step) + rights ([down] : List Step) + downs ([down] : List Step)) := by decide

theorem law_path_nil_DDRR_area_1_0_1 : ¬ (area (path_nil_DDRR ([] : List Step)) = area ([] : List Step) + rights ([] : List Step) + 1) := by decide

theorem law_path_nil_DDRR_area_0_1_1 : ¬ (area (path_nil_DDRR ([] : List Step)) = area ([] : List Step) + downs ([] : List Step) + 1) := by decide

theorem law_path_R_DRD_rights_1_0_2 (xs : List Step) : rights (path_R_DRD xs) = rights xs + 2 := by
  simp only [path_R_DRD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_R_DRD_rights_0_1_1 : ¬ (rights (path_R_DRD ([] : List Step)) = downs ([] : List Step) + 1) := by decide

theorem law_path_R_DRD_rights_0_1_3 : ¬ (rights (path_R_DRD ([] : List Step)) = downs ([] : List Step) + 3) := by decide

theorem law_path_R_DRD_rights_1_0_0 : ¬ (rights (path_R_DRD ([] : List Step)) = rights ([] : List Step)) := by decide

theorem law_path_R_DRD_downs_0_1_2 (xs : List Step) : downs (path_R_DRD xs) = downs xs + 2 := by
  simp only [path_R_DRD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_R_DRD_downs_1_0_1 : ¬ (downs (path_R_DRD ([] : List Step)) = rights ([] : List Step) + 1) := by decide

theorem law_path_R_DRD_downs_1_0_3 : ¬ (downs (path_R_DRD ([] : List Step)) = rights ([] : List Step) + 3) := by decide

theorem law_path_R_DRD_downs_1_0_0 : ¬ (downs (path_R_DRD ([] : List Step)) = rights ([] : List Step)) := by decide

theorem law_path_R_DRD_area_1_0_5 : ¬ (area (path_R_DRD ([] : List Step)) = area ([] : List Step) + rights ([] : List Step) + 5) := by decide

theorem law_path_R_DRD_area_1_1_4 : ¬ (area (path_R_DRD ([] : List Step)) = area ([] : List Step) + rights ([] : List Step) + downs ([] : List Step) + 4) := by decide

theorem law_path_R_DRD_area_2_0_4 : ¬ (area (path_R_DRD ([] : List Step)) = area ([] : List Step) + 2 * rights ([] : List Step) + 4) := by decide

theorem law_path_R_DRD_area_2_1_3 (xs : List Step) : area (path_R_DRD xs) = area xs + 2 * rights xs + downs xs + 3 := by
  simp only [path_R_DRD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_DR_RR_rights_1_0_3 (xs : List Step) : rights (path_DR_RR xs) = rights xs + 3 := by
  simp only [path_DR_RR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_DR_RR_rights_0_1_2 : ¬ (rights (path_DR_RR ([] : List Step)) = downs ([] : List Step) + 2) := by decide

theorem law_path_DR_RR_rights_0_1_4 : ¬ (rights (path_DR_RR ([] : List Step)) = downs ([] : List Step) + 4) := by decide

theorem law_path_DR_RR_rights_1_0_0 : ¬ (rights (path_DR_RR ([] : List Step)) = rights ([] : List Step)) := by decide

theorem law_path_DR_RR_downs_0_1_1 (xs : List Step) : downs (path_DR_RR xs) = downs xs + 1 := by
  simp only [path_DR_RR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_DR_RR_downs_1_0_0 : ¬ (downs (path_DR_RR ([] : List Step)) = rights ([] : List Step)) := by decide

theorem law_path_DR_RR_downs_1_0_2 : ¬ (downs (path_DR_RR ([] : List Step)) = rights ([] : List Step) + 2) := by decide

theorem law_path_DR_RR_downs_1_0_1 : ¬ (downs (path_DR_RR ([down] : List Step)) = rights ([down] : List Step) + 1) := by decide

theorem law_path_DR_RR_area_1_0_0 : ¬ (area (path_DR_RR ([down] : List Step)) = area ([down] : List Step) + rights ([down] : List Step)) := by decide

theorem law_path_DR_RR_area_0_0_1 : ¬ (area (path_DR_RR ([] : List Step)) = area ([] : List Step) + 1) := by decide

theorem law_path_DR_RR_area_0_1_0 (xs : List Step) : area (path_DR_RR xs) = area xs + downs xs := by
  simp only [path_DR_RR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_DR_RR_area_1_0_1 : ¬ (area (path_DR_RR ([] : List Step)) = area ([] : List Step) + rights ([] : List Step) + 1) := by decide

theorem law_path_D_DRRR_rights_1_0_3 (xs : List Step) : rights (path_D_DRRR xs) = rights xs + 3 := by
  simp only [path_D_DRRR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_D_DRRR_rights_0_1_2 : ¬ (rights (path_D_DRRR ([] : List Step)) = downs ([] : List Step) + 2) := by decide

theorem law_path_D_DRRR_rights_0_1_4 : ¬ (rights (path_D_DRRR ([] : List Step)) = downs ([] : List Step) + 4) := by decide

theorem law_path_D_DRRR_rights_1_0_0 : ¬ (rights (path_D_DRRR ([] : List Step)) = rights ([] : List Step)) := by decide

theorem law_path_D_DRRR_downs_0_1_2 (xs : List Step) : downs (path_D_DRRR xs) = downs xs + 2 := by
  simp only [path_D_DRRR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_D_DRRR_downs_1_0_1 : ¬ (downs (path_D_DRRR ([] : List Step)) = rights ([] : List Step) + 1) := by decide

theorem law_path_D_DRRR_downs_1_0_3 : ¬ (downs (path_D_DRRR ([] : List Step)) = rights ([] : List Step) + 3) := by decide

theorem law_path_D_DRRR_downs_1_0_0 : ¬ (downs (path_D_DRRR ([] : List Step)) = rights ([] : List Step)) := by decide

theorem law_path_D_DRRR_area_1_0_0 (xs : List Step) : area (path_D_DRRR xs) = area xs + rights xs := by
  simp only [path_D_DRRR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_D_DRRR_area_0_0_1 : ¬ (area (path_D_DRRR ([] : List Step)) = area ([] : List Step) + 1) := by decide

theorem law_path_D_DRRR_area_0_1_0 : ¬ (area (path_D_DRRR ([down] : List Step)) = area ([down] : List Step) + downs ([down] : List Step)) := by decide

theorem law_path_D_DRRR_area_1_0_1 : ¬ (area (path_D_DRRR ([] : List Step)) = area ([] : List Step) + rights ([] : List Step) + 1) := by decide

theorem law_path_nil_RRDD_rights_1_0_2 (xs : List Step) : rights (path_nil_RRDD xs) = rights xs + 2 := by
  simp only [path_nil_RRDD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_nil_RRDD_rights_0_1_1 : ¬ (rights (path_nil_RRDD ([] : List Step)) = downs ([] : List Step) + 1) := by decide

theorem law_path_nil_RRDD_rights_0_1_3 : ¬ (rights (path_nil_RRDD ([] : List Step)) = downs ([] : List Step) + 3) := by decide

theorem law_path_nil_RRDD_rights_1_0_0 : ¬ (rights (path_nil_RRDD ([] : List Step)) = rights ([] : List Step)) := by decide

theorem law_path_nil_RRDD_downs_0_1_2 (xs : List Step) : downs (path_nil_RRDD xs) = downs xs + 2 := by
  simp only [path_nil_RRDD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_nil_RRDD_downs_1_0_1 : ¬ (downs (path_nil_RRDD ([] : List Step)) = rights ([] : List Step) + 1) := by decide

theorem law_path_nil_RRDD_downs_1_0_3 : ¬ (downs (path_nil_RRDD ([] : List Step)) = rights ([] : List Step) + 3) := by decide

theorem law_path_nil_RRDD_downs_1_0_0 : ¬ (downs (path_nil_RRDD ([] : List Step)) = rights ([] : List Step)) := by decide

theorem law_path_nil_RRDD_area_4_1_1 : ¬ (area (path_nil_RRDD ([] : List Step)) = area ([] : List Step) + 4 * rights ([] : List Step) + downs ([] : List Step) + 1) := by decide

theorem law_path_nil_RRDD_area_4_2_0 : ¬ (area (path_nil_RRDD ([] : List Step)) = area ([] : List Step) + 4 * rights ([] : List Step) + 2 * downs ([] : List Step)) := by decide

theorem law_path_nil_RRDD_area_4_0_2 : ¬ (area (path_nil_RRDD ([] : List Step)) = area ([] : List Step) + 4 * rights ([] : List Step) + 2) := by decide

theorem law_path_nil_RRDD_area_3_1_2 : ¬ (area (path_nil_RRDD ([] : List Step)) = area ([] : List Step) + 3 * rights ([] : List Step) + downs ([] : List Step) + 2) := by decide

theorem law_path_RDDR_nil_rights_1_0_2 (xs : List Step) : rights (path_RDDR_nil xs) = rights xs + 2 := by
  simp only [path_RDDR_nil, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RDDR_nil_downs_0_1_2 (xs : List Step) : downs (path_RDDR_nil xs) = downs xs + 2 := by
  simp only [path_RDDR_nil, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RDDR_nil_area_1_0_3 : ¬ (area (path_RDDR_nil ([] : List Step)) = area ([] : List Step) + rights ([] : List Step) + 3) := by decide

theorem law_path_nil_RDRD_rights_1_0_2 (xs : List Step) : rights (path_nil_RDRD xs) = rights xs + 2 := by
  simp only [path_nil_RDRD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_nil_RDRD_downs_0_1_2 (xs : List Step) : downs (path_nil_RDRD xs) = downs xs + 2 := by
  simp only [path_nil_RDRD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_nil_RDRD_area_4_1_0 : ¬ (area (path_nil_RDRD ([] : List Step)) = area ([] : List Step) + 4 * rights ([] : List Step) + downs ([] : List Step)) := by decide

theorem law_path_RD_DD_rights_1_0_1 (xs : List Step) : rights (path_RD_DD xs) = rights xs + 1 := by
  simp only [path_RD_DD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RD_DD_downs_0_1_3 (xs : List Step) : downs (path_RD_DD xs) = downs xs + 3 := by
  simp only [path_RD_DD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RD_DD_area_1_0_5 : ¬ (area (path_RD_DD ([] : List Step)) = area ([] : List Step) + rights ([] : List Step) + 5) := by decide

theorem law_path_DR_DRR_rights_1_0_3 (xs : List Step) : rights (path_DR_DRR xs) = rights xs + 3 := by
  simp only [path_DR_DRR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_DR_DRR_downs_0_1_2 (xs : List Step) : downs (path_DR_DRR xs) = downs xs + 2 := by
  simp only [path_DR_DRR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_DR_DRR_area_1_0_2 : ¬ (area (path_DR_DRR ([] : List Step)) = area ([] : List Step) + rights ([] : List Step) + 2) := by decide

theorem law_path_RR_DDR_rights_1_0_3 (xs : List Step) : rights (path_RR_DDR xs) = rights xs + 3 := by
  simp only [path_RR_DDR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RR_DDR_downs_0_1_2 (xs : List Step) : downs (path_RR_DDR xs) = downs xs + 2 := by
  simp only [path_RR_DDR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RR_DDR_area_1_0_7 : ¬ (area (path_RR_DDR ([] : List Step)) = area ([] : List Step) + rights ([] : List Step) + 7) := by decide

theorem law_path_DD_R_rights_1_0_1 (xs : List Step) : rights (path_DD_R xs) = rights xs + 1 := by
  simp only [path_DD_R, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_DD_R_downs_0_1_2 (xs : List Step) : downs (path_DD_R xs) = downs xs + 2 := by
  simp only [path_DD_R, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_DD_R_area_0_0_0 (xs : List Step) : area (path_DD_R xs) = area xs := by
  simp only [path_DD_R, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RDDR_nil_area_0_4_0 : ¬ (area (path_RDDR_nil ([] : List Step)) = area ([] : List Step) + 4 * downs ([] : List Step)) := by decide

theorem law_path_nil_RDRD_area_0_1_4 : ¬ (area (path_nil_RDRD ([] : List Step)) = area ([] : List Step) + downs ([] : List Step) + 4) := by decide

theorem law_path_RD_DD_area_0_4_2 : ¬ (area (path_RD_DD ([] : List Step)) = area ([] : List Step) + 4 * downs ([] : List Step) + 2) := by decide

theorem law_path_DR_DRR_area_0_3_0 : ¬ (area (path_DR_DRR ([] : List Step)) = area ([] : List Step) + 3 * downs ([] : List Step)) := by decide

theorem law_path_RR_DDR_area_0_4_4 : ¬ (area (path_RR_DDR ([down] : List Step)) = area ([down] : List Step) + 4 * downs ([down] : List Step) + 4) := by decide

#print axioms law_path_RRDD_nil_rights_1_0_2
#print axioms law_path_RRDD_nil_rights_0_1_1
#print axioms law_path_RRDD_nil_rights_0_1_3
#print axioms law_path_RRDD_nil_rights_1_0_0
#print axioms law_path_RRDD_nil_downs_0_1_2
#print axioms law_path_RRDD_nil_downs_1_0_1
#print axioms law_path_RRDD_nil_downs_1_0_3
#print axioms law_path_RRDD_nil_downs_1_0_0
#print axioms law_path_RRDD_nil_area_1_0_5
#print axioms law_path_RRDD_nil_area_1_1_4
#print axioms law_path_RRDD_nil_area_2_0_4
#print axioms law_path_RRDD_nil_area_2_1_3
#print axioms law_path_nil_DDRR_rights_1_0_2
#print axioms law_path_nil_DDRR_rights_0_1_1
#print axioms law_path_nil_DDRR_rights_0_1_3
#print axioms law_path_nil_DDRR_rights_1_0_0
#print axioms law_path_nil_DDRR_downs_0_1_2
#print axioms law_path_nil_DDRR_downs_1_0_1
#print axioms law_path_nil_DDRR_downs_1_0_3
#print axioms law_path_nil_DDRR_downs_1_0_0
#print axioms law_path_nil_DDRR_area_2_0_0
#print axioms law_path_nil_DDRR_area_1_1_0
#print axioms law_path_nil_DDRR_area_1_0_1
#print axioms law_path_nil_DDRR_area_0_1_1
#print axioms law_path_R_DRD_rights_1_0_2
#print axioms law_path_R_DRD_rights_0_1_1
#print axioms law_path_R_DRD_rights_0_1_3
#print axioms law_path_R_DRD_rights_1_0_0
#print axioms law_path_R_DRD_downs_0_1_2
#print axioms law_path_R_DRD_downs_1_0_1
#print axioms law_path_R_DRD_downs_1_0_3
#print axioms law_path_R_DRD_downs_1_0_0
#print axioms law_path_R_DRD_area_1_0_5
#print axioms law_path_R_DRD_area_1_1_4
#print axioms law_path_R_DRD_area_2_0_4
#print axioms law_path_R_DRD_area_2_1_3
#print axioms law_path_DR_RR_rights_1_0_3
#print axioms law_path_DR_RR_rights_0_1_2
#print axioms law_path_DR_RR_rights_0_1_4
#print axioms law_path_DR_RR_rights_1_0_0
#print axioms law_path_DR_RR_downs_0_1_1
#print axioms law_path_DR_RR_downs_1_0_0
#print axioms law_path_DR_RR_downs_1_0_2
#print axioms law_path_DR_RR_downs_1_0_1
#print axioms law_path_DR_RR_area_1_0_0
#print axioms law_path_DR_RR_area_0_0_1
#print axioms law_path_DR_RR_area_0_1_0
#print axioms law_path_DR_RR_area_1_0_1
#print axioms law_path_D_DRRR_rights_1_0_3
#print axioms law_path_D_DRRR_rights_0_1_2
#print axioms law_path_D_DRRR_rights_0_1_4
#print axioms law_path_D_DRRR_rights_1_0_0
#print axioms law_path_D_DRRR_downs_0_1_2
#print axioms law_path_D_DRRR_downs_1_0_1
#print axioms law_path_D_DRRR_downs_1_0_3
#print axioms law_path_D_DRRR_downs_1_0_0
#print axioms law_path_D_DRRR_area_1_0_0
#print axioms law_path_D_DRRR_area_0_0_1
#print axioms law_path_D_DRRR_area_0_1_0
#print axioms law_path_D_DRRR_area_1_0_1
#print axioms law_path_nil_RRDD_rights_1_0_2
#print axioms law_path_nil_RRDD_rights_0_1_1
#print axioms law_path_nil_RRDD_rights_0_1_3
#print axioms law_path_nil_RRDD_rights_1_0_0
#print axioms law_path_nil_RRDD_downs_0_1_2
#print axioms law_path_nil_RRDD_downs_1_0_1
#print axioms law_path_nil_RRDD_downs_1_0_3
#print axioms law_path_nil_RRDD_downs_1_0_0
#print axioms law_path_nil_RRDD_area_4_1_1
#print axioms law_path_nil_RRDD_area_4_2_0
#print axioms law_path_nil_RRDD_area_4_0_2
#print axioms law_path_nil_RRDD_area_3_1_2
#print axioms law_path_RDDR_nil_rights_1_0_2
#print axioms law_path_RDDR_nil_downs_0_1_2
#print axioms law_path_RDDR_nil_area_1_0_3
#print axioms law_path_nil_RDRD_rights_1_0_2
#print axioms law_path_nil_RDRD_downs_0_1_2
#print axioms law_path_nil_RDRD_area_4_1_0
#print axioms law_path_RD_DD_rights_1_0_1
#print axioms law_path_RD_DD_downs_0_1_3
#print axioms law_path_RD_DD_area_1_0_5
#print axioms law_path_DR_DRR_rights_1_0_3
#print axioms law_path_DR_DRR_downs_0_1_2
#print axioms law_path_DR_DRR_area_1_0_2
#print axioms law_path_RR_DDR_rights_1_0_3
#print axioms law_path_RR_DDR_downs_0_1_2
#print axioms law_path_RR_DDR_area_1_0_7
#print axioms law_path_DD_R_rights_1_0_1
#print axioms law_path_DD_R_downs_0_1_2
#print axioms law_path_DD_R_area_0_0_0
#print axioms law_path_RDDR_nil_area_0_4_0
#print axioms law_path_nil_RDRD_area_0_1_4
#print axioms law_path_RD_DD_area_0_4_2
#print axioms law_path_DR_DRR_area_0_3_0
#print axioms law_path_RR_DDR_area_0_4_4
