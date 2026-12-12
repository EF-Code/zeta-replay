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
def path_DDDD_DDDDRD (xs : List Step) : List Step := down :: (down :: (down :: (down :: (((((((xs ++ [down]) ++ [down]) ++ [down]) ++ [down]) ++ [right]) ++ [down])))))
def path_DDDD_DRRD (xs : List Step) : List Step := down :: (down :: (down :: (down :: (((((xs ++ [down]) ++ [right]) ++ [right]) ++ [down])))))
def path_DDDD_RRDRDD (xs : List Step) : List Step := down :: (down :: (down :: (down :: (((((((xs ++ [right]) ++ [right]) ++ [down]) ++ [right]) ++ [down]) ++ [down])))))
def path_DDDRD_DRR (xs : List Step) : List Step := down :: (down :: (down :: (right :: (down :: ((((xs ++ [down]) ++ [right]) ++ [right]))))))
def path_DDDRR_DDRDR (xs : List Step) : List Step := down :: (down :: (down :: (right :: (right :: ((((((xs ++ [down]) ++ [down]) ++ [right]) ++ [down]) ++ [right]))))))
def path_DDRDDD_RD (xs : List Step) : List Step := down :: (down :: (right :: (down :: (down :: (down :: (((xs ++ [right]) ++ [down])))))))
def path_DDRDD_RDRRD (xs : List Step) : List Step := down :: (down :: (right :: (down :: (down :: ((((((xs ++ [right]) ++ [down]) ++ [right]) ++ [right]) ++ [down]))))))
def path_DDRDR_DRR (xs : List Step) : List Step := down :: (down :: (right :: (down :: (right :: ((((xs ++ [down]) ++ [right]) ++ [right]))))))
def path_DDRD_DDRRDD (xs : List Step) : List Step := down :: (down :: (right :: (down :: (((((((xs ++ [down]) ++ [down]) ++ [right]) ++ [right]) ++ [down]) ++ [down])))))
def path_DDRRRR_DD (xs : List Step) : List Step := down :: (down :: (right :: (right :: (right :: (right :: (((xs ++ [down]) ++ [down])))))))
def path_DDR_DDRRR (xs : List Step) : List Step := down :: (down :: (right :: ((((((xs ++ [down]) ++ [down]) ++ [right]) ++ [right]) ++ [right]))))
def path_DDR_RRDRR (xs : List Step) : List Step := down :: (down :: (right :: ((((((xs ++ [right]) ++ [right]) ++ [down]) ++ [right]) ++ [right]))))
def path_DD_DDRRRD (xs : List Step) : List Step := down :: (down :: (((((((xs ++ [down]) ++ [down]) ++ [right]) ++ [right]) ++ [right]) ++ [down])))
def path_DD_DRDRDD (xs : List Step) : List Step := down :: (down :: (((((((xs ++ [down]) ++ [right]) ++ [down]) ++ [right]) ++ [down]) ++ [down])))
def path_DD_RRDDDR (xs : List Step) : List Step := down :: (down :: (((((((xs ++ [right]) ++ [right]) ++ [down]) ++ [down]) ++ [down]) ++ [right])))
def path_DRDDD_DDDRD (xs : List Step) : List Step := down :: (right :: (down :: (down :: (down :: ((((((xs ++ [down]) ++ [down]) ++ [down]) ++ [right]) ++ [down]))))))
def path_DRDDD_RRDDR (xs : List Step) : List Step := down :: (right :: (down :: (down :: (down :: ((((((xs ++ [right]) ++ [right]) ++ [down]) ++ [down]) ++ [right]))))))
def path_DRDDR_DRDRD (xs : List Step) : List Step := down :: (right :: (down :: (down :: (right :: ((((((xs ++ [down]) ++ [right]) ++ [down]) ++ [right]) ++ [down]))))))
def path_DRDRDD_RD (xs : List Step) : List Step := down :: (right :: (down :: (right :: (down :: (down :: (((xs ++ [right]) ++ [down])))))))
def path_DRDRD_DRR (xs : List Step) : List Step := down :: (right :: (down :: (right :: (down :: ((((xs ++ [down]) ++ [right]) ++ [right]))))))
def path_DRDRD_RDDRD (xs : List Step) : List Step := down :: (right :: (down :: (right :: (down :: ((((((xs ++ [right]) ++ [down]) ++ [down]) ++ [right]) ++ [down]))))))
def path_DRRDRR_RD (xs : List Step) : List Step := down :: (right :: (right :: (down :: (right :: (right :: (((xs ++ [right]) ++ [down])))))))
def path_DRRD_RDDR (xs : List Step) : List Step := down :: (right :: (right :: (down :: (((((xs ++ [right]) ++ [down]) ++ [down]) ++ [right])))))
def path_DRRD_RDRRDR (xs : List Step) : List Step := down :: (right :: (right :: (down :: (((((((xs ++ [right]) ++ [down]) ++ [right]) ++ [right]) ++ [down]) ++ [right])))))
def path_DRRD_RDRRRD (xs : List Step) : List Step := down :: (right :: (right :: (down :: (((((((xs ++ [right]) ++ [down]) ++ [right]) ++ [right]) ++ [right]) ++ [down])))))
def path_DRRRD_DRDDD (xs : List Step) : List Step := down :: (right :: (right :: (right :: (down :: ((((((xs ++ [down]) ++ [right]) ++ [down]) ++ [down]) ++ [down]))))))
def path_DRRRD_RDDRD (xs : List Step) : List Step := down :: (right :: (right :: (right :: (down :: ((((((xs ++ [right]) ++ [down]) ++ [down]) ++ [right]) ++ [down]))))))
def path_DRRRRD_DR (xs : List Step) : List Step := down :: (right :: (right :: (right :: (right :: (down :: (((xs ++ [down]) ++ [right])))))))
def path_DR_DDDRRD (xs : List Step) : List Step := down :: (right :: (((((((xs ++ [down]) ++ [down]) ++ [down]) ++ [right]) ++ [right]) ++ [down])))
def path_DR_DRRDDD (xs : List Step) : List Step := down :: (right :: (((((((xs ++ [down]) ++ [right]) ++ [right]) ++ [down]) ++ [down]) ++ [down])))
def path_RDDDR_DDR (xs : List Step) : List Step := right :: (down :: (down :: (down :: (right :: ((((xs ++ [down]) ++ [down]) ++ [right]))))))
def path_RDDD_DRRD (xs : List Step) : List Step := right :: (down :: (down :: (down :: (((((xs ++ [down]) ++ [right]) ++ [right]) ++ [down])))))
def path_RDDRD_RRRDR (xs : List Step) : List Step := right :: (down :: (down :: (right :: (down :: ((((((xs ++ [right]) ++ [right]) ++ [right]) ++ [down]) ++ [right]))))))
def path_RDDR_DDRRDD (xs : List Step) : List Step := right :: (down :: (down :: (right :: (((((((xs ++ [down]) ++ [down]) ++ [right]) ++ [right]) ++ [down]) ++ [down])))))
def path_RDDR_RDDRDD (xs : List Step) : List Step := right :: (down :: (down :: (right :: (((((((xs ++ [right]) ++ [down]) ++ [down]) ++ [right]) ++ [down]) ++ [down])))))
def path_RDD_RRRRD (xs : List Step) : List Step := right :: (down :: (down :: ((((((xs ++ [right]) ++ [right]) ++ [right]) ++ [right]) ++ [down]))))
def path_RDRDDR_DD (xs : List Step) : List Step := right :: (down :: (right :: (down :: (down :: (right :: (((xs ++ [down]) ++ [down])))))))
def path_RDRDRD_DD (xs : List Step) : List Step := right :: (down :: (right :: (down :: (right :: (down :: (((xs ++ [down]) ++ [down])))))))
def path_RDRDRR_DD (xs : List Step) : List Step := right :: (down :: (right :: (down :: (right :: (right :: (((xs ++ [down]) ++ [down])))))))
def path_RDRDR_DDR (xs : List Step) : List Step := right :: (down :: (right :: (down :: (right :: ((((xs ++ [down]) ++ [down]) ++ [right]))))))
def path_RDRD_DDDDRR (xs : List Step) : List Step := right :: (down :: (right :: (down :: (((((((xs ++ [down]) ++ [down]) ++ [down]) ++ [down]) ++ [right]) ++ [right])))))
def path_RDRD_RDRR (xs : List Step) : List Step := right :: (down :: (right :: (down :: (((((xs ++ [right]) ++ [down]) ++ [right]) ++ [right])))))
def path_RDRRD_RRD (xs : List Step) : List Step := right :: (down :: (right :: (right :: (down :: ((((xs ++ [right]) ++ [right]) ++ [down]))))))
def path_RDRRD_RRR (xs : List Step) : List Step := right :: (down :: (right :: (right :: (down :: ((((xs ++ [right]) ++ [right]) ++ [right]))))))
def path_RDRR_DRRR (xs : List Step) : List Step := right :: (down :: (right :: (right :: (((((xs ++ [down]) ++ [right]) ++ [right]) ++ [right])))))
def path_RDRR_RRRDRD (xs : List Step) : List Step := right :: (down :: (right :: (right :: (((((((xs ++ [right]) ++ [right]) ++ [right]) ++ [down]) ++ [right]) ++ [down])))))
def path_RDR_RDRRR (xs : List Step) : List Step := right :: (down :: (right :: ((((((xs ++ [right]) ++ [down]) ++ [right]) ++ [right]) ++ [right]))))
def path_RD_DDDDDR (xs : List Step) : List Step := right :: (down :: (((((((xs ++ [down]) ++ [down]) ++ [down]) ++ [down]) ++ [down]) ++ [right])))
def path_RD_RDDRDD (xs : List Step) : List Step := right :: (down :: (((((((xs ++ [right]) ++ [down]) ++ [down]) ++ [right]) ++ [down]) ++ [down])))
def path_RD_RRDDRD (xs : List Step) : List Step := right :: (down :: (((((((xs ++ [right]) ++ [right]) ++ [down]) ++ [down]) ++ [right]) ++ [down])))
def path_RD_RRRDRD (xs : List Step) : List Step := right :: (down :: (((((((xs ++ [right]) ++ [right]) ++ [right]) ++ [down]) ++ [right]) ++ [down])))
def path_RRDDDD_DR (xs : List Step) : List Step := right :: (right :: (down :: (down :: (down :: (down :: (((xs ++ [down]) ++ [right])))))))
def path_RRDDRD_RR (xs : List Step) : List Step := right :: (right :: (down :: (down :: (right :: (down :: (((xs ++ [right]) ++ [right])))))))
def path_RRDDRR_RD (xs : List Step) : List Step := right :: (right :: (down :: (down :: (right :: (right :: (((xs ++ [right]) ++ [down])))))))
def path_RRDDRR_RR (xs : List Step) : List Step := right :: (right :: (down :: (down :: (right :: (right :: (((xs ++ [right]) ++ [right])))))))
def path_RRDD_DDDRDR (xs : List Step) : List Step := right :: (right :: (down :: (down :: (((((((xs ++ [down]) ++ [down]) ++ [down]) ++ [right]) ++ [down]) ++ [right])))))
def path_RRDRD_DDDRR (xs : List Step) : List Step := right :: (right :: (down :: (right :: (down :: ((((((xs ++ [down]) ++ [down]) ++ [down]) ++ [right]) ++ [right]))))))
def path_RRDRD_RDD (xs : List Step) : List Step := right :: (right :: (down :: (right :: (down :: ((((xs ++ [right]) ++ [down]) ++ [down]))))))
def path_RRDRR_DDDRR (xs : List Step) : List Step := right :: (right :: (down :: (right :: (right :: ((((((xs ++ [down]) ++ [down]) ++ [down]) ++ [right]) ++ [right]))))))
def path_RRDRR_RDRDD (xs : List Step) : List Step := right :: (right :: (down :: (right :: (right :: ((((((xs ++ [right]) ++ [down]) ++ [right]) ++ [down]) ++ [down]))))))
def path_RRDR_DRDD (xs : List Step) : List Step := right :: (right :: (down :: (right :: (((((xs ++ [down]) ++ [right]) ++ [down]) ++ [down])))))
def path_RRDR_DRDDDD (xs : List Step) : List Step := right :: (right :: (down :: (right :: (((((((xs ++ [down]) ++ [right]) ++ [down]) ++ [down]) ++ [down]) ++ [down])))))
def path_RRDR_RDRR (xs : List Step) : List Step := right :: (right :: (down :: (right :: (((((xs ++ [right]) ++ [down]) ++ [right]) ++ [right])))))
def path_RRRDDD_DD (xs : List Step) : List Step := right :: (right :: (right :: (down :: (down :: (down :: (((xs ++ [down]) ++ [down])))))))
def path_RRRDR_DRDDR (xs : List Step) : List Step := right :: (right :: (right :: (down :: (right :: ((((((xs ++ [down]) ++ [right]) ++ [down]) ++ [down]) ++ [right]))))))
def path_RRRD_RDRRRR (xs : List Step) : List Step := right :: (right :: (right :: (down :: (((((((xs ++ [right]) ++ [down]) ++ [right]) ++ [right]) ++ [right]) ++ [right])))))
def path_RRRD_RRDDRD (xs : List Step) : List Step := right :: (right :: (right :: (down :: (((((((xs ++ [right]) ++ [right]) ++ [down]) ++ [down]) ++ [right]) ++ [down])))))
def path_RRRRDR_DD (xs : List Step) : List Step := right :: (right :: (right :: (right :: (down :: (right :: (((xs ++ [down]) ++ [down])))))))
def path_RRRRDR_RR (xs : List Step) : List Step := right :: (right :: (right :: (right :: (down :: (right :: (((xs ++ [right]) ++ [right])))))))
def path_RRRRD_RDRDR (xs : List Step) : List Step := right :: (right :: (right :: (right :: (down :: ((((((xs ++ [right]) ++ [down]) ++ [right]) ++ [down]) ++ [right]))))))
def path_RRRRR_RDRRR (xs : List Step) : List Step := right :: (right :: (right :: (right :: (right :: ((((((xs ++ [right]) ++ [down]) ++ [right]) ++ [right]) ++ [right]))))))
def path_RRRR_RDDRDR (xs : List Step) : List Step := right :: (right :: (right :: (right :: (((((((xs ++ [right]) ++ [down]) ++ [down]) ++ [right]) ++ [down]) ++ [right])))))
def path_RRRR_RRDD (xs : List Step) : List Step := right :: (right :: (right :: (right :: (((((xs ++ [right]) ++ [right]) ++ [down]) ++ [down])))))
def path_RRRR_RRDDDR (xs : List Step) : List Step := right :: (right :: (right :: (right :: (((((((xs ++ [right]) ++ [right]) ++ [down]) ++ [down]) ++ [down]) ++ [right])))))
def path_RRR_DDDDR (xs : List Step) : List Step := right :: (right :: (right :: ((((((xs ++ [down]) ++ [down]) ++ [down]) ++ [down]) ++ [right]))))
def path_RRR_DRDDD (xs : List Step) : List Step := right :: (right :: (right :: ((((((xs ++ [down]) ++ [right]) ++ [down]) ++ [down]) ++ [down]))))
def path_RRR_RDDDR (xs : List Step) : List Step := right :: (right :: (right :: ((((((xs ++ [right]) ++ [down]) ++ [down]) ++ [down]) ++ [right]))))
def path_RRR_RRDDR (xs : List Step) : List Step := right :: (right :: (right :: ((((((xs ++ [right]) ++ [right]) ++ [down]) ++ [down]) ++ [right]))))
def path_RR_DDDDRD (xs : List Step) : List Step := right :: (right :: (((((((xs ++ [down]) ++ [down]) ++ [down]) ++ [down]) ++ [right]) ++ [down])))
def path_RR_DDRRDD (xs : List Step) : List Step := right :: (right :: (((((((xs ++ [down]) ++ [down]) ++ [right]) ++ [right]) ++ [down]) ++ [down])))
def path_RR_DRDRRR (xs : List Step) : List Step := right :: (right :: (((((((xs ++ [down]) ++ [right]) ++ [down]) ++ [right]) ++ [right]) ++ [right])))
def path_RR_DRRDRR (xs : List Step) : List Step := right :: (right :: (((((((xs ++ [down]) ++ [right]) ++ [right]) ++ [down]) ++ [right]) ++ [right])))
def path_RR_RDRDDD (xs : List Step) : List Step := right :: (right :: (((((((xs ++ [right]) ++ [down]) ++ [right]) ++ [down]) ++ [down]) ++ [down])))
def path_RR_RDRDRD (xs : List Step) : List Step := right :: (right :: (((((((xs ++ [right]) ++ [down]) ++ [right]) ++ [down]) ++ [right]) ++ [down])))

theorem law_path_RDRRD_RRD_area_0_0_12 : ¬ (area (path_RDRRD_RRD ([] : List Step)) = area ([] : List Step) + 12) := by decide

theorem law_path_RDRRD_RRD_area_1_3_9 (xs : List Step) : area (path_RDRRD_RRD xs) = area xs + rights xs + 3 * downs xs + 9 := by
  simp only [path_RDRRD_RRD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RDRRD_RRD_area_2_6_6 : ¬ (area (path_RDRRD_RRD ([] : List Step)) = area ([] : List Step) + 2 * rights ([] : List Step) + 6 * downs ([] : List Step) + 6) := by decide

theorem law_path_RDDDR_DDR_area_2_2_7 (xs : List Step) : area (path_RDDDR_DDR xs) = area xs + 2 * rights xs + 2 * downs xs + 7 := by
  simp only [path_RDDDR_DDR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RDDDR_DDR_area_3_5_4 : ¬ (area (path_RDDDR_DDR ([] : List Step)) = area ([] : List Step) + 3 * rights ([] : List Step) + 5 * downs ([] : List Step) + 4) := by decide

theorem law_path_RDDDR_DDR_area_1_0_9 : ¬ (area (path_RDDDR_DDR ([] : List Step)) = area ([] : List Step) + rights ([] : List Step) + 9) := by decide

theorem law_path_DDRDR_DRR_area_1_2_3 (xs : List Step) : area (path_DDRDR_DRR xs) = area xs + rights xs + 2 * downs xs + 3 := by
  simp only [path_DDRDR_DRR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_DDRDR_DRR_area_2_5_0 : ¬ (area (path_DDRDR_DRR ([] : List Step)) = area ([] : List Step) + 2 * rights ([] : List Step) + 5 * downs ([] : List Step)) := by decide

theorem law_path_DDRDR_DRR_area_1_0_3 : ¬ (area (path_DDRDR_DRR ([down] : List Step)) = area ([down] : List Step) + rights ([down] : List Step) + 3) := by decide

theorem law_path_DDDRD_DRR_area_1_1_2 (xs : List Step) : area (path_DDDRD_DRR xs) = area xs + rights xs + downs xs + 2 := by
  simp only [path_DDDRD_DRR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_DDDRD_DRR_area_1_0_2 : ¬ (area (path_DDDRD_DRR ([down] : List Step)) = area ([down] : List Step) + rights ([down] : List Step) + 2) := by decide

theorem law_path_DDDRD_DRR_area_1_0_3 : ¬ (area (path_DDDRD_DRR ([] : List Step)) = area ([] : List Step) + rights ([] : List Step) + 3) := by decide

theorem law_path_RDRRD_RRR_area_0_3_4 (xs : List Step) : area (path_RDRRD_RRR xs) = area xs + 3 * downs xs + 4 := by
  simp only [path_RDRRD_RRR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RDRRD_RRR_area_1_6_1 : ¬ (area (path_RDRRD_RRR ([] : List Step)) = area ([] : List Step) + rights ([] : List Step) + 6 * downs ([] : List Step) + 1) := by decide

theorem law_path_RDRRD_RRR_area_1_0_1 : ¬ (area (path_RDRRD_RRR ([] : List Step)) = area ([] : List Step) + rights ([] : List Step) + 1) := by decide

theorem law_path_RDRDR_DDR_area_1_0_12 : ¬ (area (path_RDRDR_DDR ([] : List Step)) = area ([] : List Step) + rights ([] : List Step) + 12) := by decide

theorem law_path_RDRDR_DDR_area_2_3_9 (xs : List Step) : area (path_RDRDR_DDR xs) = area xs + 2 * rights xs + 3 * downs xs + 9 := by
  simp only [path_RDRDR_DDR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RDRDR_DDR_area_3_6_6 : ¬ (area (path_RDRDR_DDR ([] : List Step)) = area ([] : List Step) + 3 * rights ([] : List Step) + 6 * downs ([] : List Step) + 6) := by decide

theorem law_path_RRDRD_RDD_area_1_0_16 : ¬ (area (path_RRDRD_RDD ([] : List Step)) = area ([] : List Step) + rights ([] : List Step) + 16) := by decide

theorem law_path_RRDRD_RDD_area_2_3_13 (xs : List Step) : area (path_RRDRD_RDD xs) = area xs + 2 * rights xs + 3 * downs xs + 13 := by
  simp only [path_RRDRD_RDD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RRDRD_RDD_area_3_6_10 : ¬ (area (path_RRDRD_RDD ([] : List Step)) = area ([] : List Step) + 3 * rights ([] : List Step) + 6 * downs ([] : List Step) + 10) := by decide

theorem law_path_DRDRD_DRR_area_1_2_5 (xs : List Step) : area (path_DRDRD_DRR xs) = area xs + rights xs + 2 * downs xs + 5 := by
  simp only [path_DRDRD_DRR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_DRDRD_DRR_area_2_5_2 : ¬ (area (path_DRDRD_DRR ([] : List Step)) = area ([] : List Step) + 2 * rights ([] : List Step) + 5 * downs ([] : List Step) + 2) := by decide

theorem law_path_DRDRD_DRR_area_1_0_5 : ¬ (area (path_DRDRD_DRR ([down] : List Step)) = area ([down] : List Step) + rights ([down] : List Step) + 5) := by decide

theorem law_path_RRR_DDDDR_area_3_0_15 : ¬ (area (path_RRR_DDDDR ([] : List Step)) = area ([] : List Step) + 3 * rights ([] : List Step) + 15) := by decide

theorem law_path_RRR_DDDDR_area_4_3_12 (xs : List Step) : area (path_RRR_DDDDR xs) = area xs + 4 * rights xs + 3 * downs xs + 12 := by
  simp only [path_RRR_DDDDR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RRR_DDDDR_area_5_6_9 : ¬ (area (path_RRR_DDDDR ([] : List Step)) = area ([] : List Step) + 5 * rights ([] : List Step) + 6 * downs ([] : List Step) + 9) := by decide

theorem law_path_RRR_RRDDR_area_1_0_13 : ¬ (area (path_RRR_RRDDR ([] : List Step)) = area ([] : List Step) + rights ([] : List Step) + 13) := by decide

theorem law_path_RRR_RRDDR_area_2_3_10 (xs : List Step) : area (path_RRR_RRDDR xs) = area xs + 2 * rights xs + 3 * downs xs + 10 := by
  simp only [path_RRR_RRDDR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RRR_RRDDR_area_3_6_7 : ¬ (area (path_RRR_RRDDR ([] : List Step)) = area ([] : List Step) + 3 * rights ([] : List Step) + 6 * downs ([] : List Step) + 7) := by decide

theorem law_path_RDR_RDRRR_area_1_2_4 (xs : List Step) : area (path_RDR_RDRRR xs) = area xs + rights xs + 2 * downs xs + 4 := by
  simp only [path_RDR_RDRRR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RDR_RDRRR_area_2_5_1 : ¬ (area (path_RDR_RDRRR ([] : List Step)) = area ([] : List Step) + 2 * rights ([] : List Step) + 5 * downs ([] : List Step) + 1) := by decide

theorem law_path_RDR_RDRRR_area_1_0_4 : ¬ (area (path_RDR_RDRRR ([down] : List Step)) = area ([down] : List Step) + rights ([down] : List Step) + 4) := by decide

theorem law_path_RDD_RRRRD_area_1_1_7 (xs : List Step) : area (path_RDD_RRRRD xs) = area xs + rights xs + downs xs + 7 := by
  simp only [path_RDD_RRRRD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RDD_RRRRD_area_2_4_4 : ¬ (area (path_RDD_RRRRD ([] : List Step)) = area ([] : List Step) + 2 * rights ([] : List Step) + 4 * downs ([] : List Step) + 4) := by decide

theorem law_path_RDD_RRRRD_area_1_0_7 : ¬ (area (path_RDD_RRRRD ([down] : List Step)) = area ([down] : List Step) + rights ([down] : List Step) + 7) := by decide

theorem law_path_DDR_RRDRR_area_1_1_3 (xs : List Step) : area (path_DDR_RRDRR xs) = area xs + rights xs + downs xs + 3 := by
  simp only [path_DDR_RRDRR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_DDR_RRDRR_area_2_4_0 : ¬ (area (path_DDR_RRDRR ([] : List Step)) = area ([] : List Step) + 2 * rights ([] : List Step) + 4 * downs ([] : List Step)) := by decide

theorem law_path_DDR_RRDRR_area_1_0_3 : ¬ (area (path_DDR_RRDRR ([down] : List Step)) = area ([down] : List Step) + rights ([down] : List Step) + 3) := by decide

theorem law_path_RRR_RDDDR_area_2_0_15 : ¬ (area (path_RRR_RDDDR ([] : List Step)) = area ([] : List Step) + 2 * rights ([] : List Step) + 15) := by decide

theorem law_path_RRR_RDDDR_area_3_3_12 (xs : List Step) : area (path_RRR_RDDDR xs) = area xs + 3 * rights xs + 3 * downs xs + 12 := by
  simp only [path_RRR_RDDDR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RRR_RDDDR_area_4_6_9 : ¬ (area (path_RRR_RDDDR ([] : List Step)) = area ([] : List Step) + 4 * rights ([] : List Step) + 6 * downs ([] : List Step) + 9) := by decide

theorem law_path_RRR_DRDDD_area_3_0_18 : ¬ (area (path_RRR_DRDDD ([] : List Step)) = area ([] : List Step) + 3 * rights ([] : List Step) + 18) := by decide

theorem law_path_RRR_DRDDD_area_4_3_15 (xs : List Step) : area (path_RRR_DRDDD xs) = area xs + 4 * rights xs + 3 * downs xs + 15 := by
  simp only [path_RRR_DRDDD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RRR_DRDDD_area_5_6_12 : ¬ (area (path_RRR_DRDDD ([] : List Step)) = area ([] : List Step) + 5 * rights ([] : List Step) + 6 * downs ([] : List Step) + 12) := by decide

theorem law_path_DDR_DDRRR_area_2_1_2 (xs : List Step) : area (path_DDR_DDRRR xs) = area xs + 2 * rights xs + downs xs + 2 := by
  simp only [path_DDR_DDRRR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_DDR_DDRRR_area_1_0_3 : ¬ (area (path_DDR_DDRRR ([] : List Step)) = area ([] : List Step) + rights ([] : List Step) + 3) := by decide

theorem law_path_DDR_DDRRR_area_1_0_5 : ¬ (area (path_DDR_DDRRR ([] : List Step)) = area ([] : List Step) + rights ([] : List Step) + 5) := by decide

theorem law_path_RDRR_DRRR_area_0_0_7 : ¬ (area (path_RDRR_DRRR ([] : List Step)) = area ([] : List Step) + 7) := by decide

theorem law_path_RDRR_DRRR_area_1_3_4 (xs : List Step) : area (path_RDRR_DRRR xs) = area xs + rights xs + 3 * downs xs + 4 := by
  simp only [path_RDRR_DRRR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RDRR_DRRR_area_2_6_1 : ¬ (area (path_RDRR_DRRR ([] : List Step)) = area ([] : List Step) + 2 * rights ([] : List Step) + 6 * downs ([] : List Step) + 1) := by decide

theorem law_path_RRDR_RDRR_area_0_0_9 : ¬ (area (path_RRDR_RDRR ([] : List Step)) = area ([] : List Step) + 9) := by decide

theorem law_path_RRDR_RDRR_area_1_3_6 (xs : List Step) : area (path_RRDR_RDRR xs) = area xs + rights xs + 3 * downs xs + 6 := by
  simp only [path_RRDR_RDRR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RRDR_RDRR_area_2_6_3 : ¬ (area (path_RRDR_RDRR ([] : List Step)) = area ([] : List Step) + 2 * rights ([] : List Step) + 6 * downs ([] : List Step) + 3) := by decide

theorem law_path_RRDR_DRDD_area_2_0_16 : ¬ (area (path_RRDR_DRDD ([] : List Step)) = area ([] : List Step) + 2 * rights ([] : List Step) + 16) := by decide

theorem law_path_RRDR_DRDD_area_3_3_13 (xs : List Step) : area (path_RRDR_DRDD xs) = area xs + 3 * rights xs + 3 * downs xs + 13 := by
  simp only [path_RRDR_DRDD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RRDR_DRDD_area_4_6_10 : ¬ (area (path_RRDR_DRDD ([] : List Step)) = area ([] : List Step) + 4 * rights ([] : List Step) + 6 * downs ([] : List Step) + 10) := by decide

theorem law_path_DDDD_DRRD_area_2_0_2 (xs : List Step) : area (path_DDDD_DRRD xs) = area xs + 2 * rights xs + 2 := by
  simp only [path_DDDD_DRRD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_DDDD_DRRD_area_1_0_2 : ¬ (area (path_DDDD_DRRD ([right] : List Step)) = area ([right] : List Step) + rights ([right] : List Step) + 2) := by decide

theorem law_path_DDDD_DRRD_area_1_0_5 : ¬ (area (path_DDDD_DRRD ([] : List Step)) = area ([] : List Step) + rights ([] : List Step) + 5) := by decide

theorem law_path_RDDD_DRRD_area_2_1_7 (xs : List Step) : area (path_RDDD_DRRD xs) = area xs + 2 * rights xs + downs xs + 7 := by
  simp only [path_RDDD_DRRD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RDDD_DRRD_area_3_4_4 : ¬ (area (path_RDDD_DRRD ([] : List Step)) = area ([] : List Step) + 3 * rights ([] : List Step) + 4 * downs ([] : List Step) + 4) := by decide

theorem law_path_RDDD_DRRD_area_1_0_8 : ¬ (area (path_RDDD_DRRD ([] : List Step)) = area ([] : List Step) + rights ([] : List Step) + 8) := by decide

theorem law_path_RDRD_RDRR_area_1_2_6 (xs : List Step) : area (path_RDRD_RDRR xs) = area xs + rights xs + 2 * downs xs + 6 := by
  simp only [path_RDRD_RDRR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RDRD_RDRR_area_2_5_3 : ¬ (area (path_RDRD_RDRR ([] : List Step)) = area ([] : List Step) + 2 * rights ([] : List Step) + 5 * downs ([] : List Step) + 3) := by decide

theorem law_path_RDRD_RDRR_area_1_0_6 : ¬ (area (path_RDRD_RDRR ([down] : List Step)) = area ([down] : List Step) + rights ([down] : List Step) + 6) := by decide

theorem law_path_RRRR_RRDD_area_1_1_15 : ¬ (area (path_RRRR_RRDD ([] : List Step)) = area ([] : List Step) + rights ([] : List Step) + downs ([] : List Step) + 15) := by decide

theorem law_path_RRRR_RRDD_area_2_4_12 (xs : List Step) : area (path_RRRR_RRDD xs) = area xs + 2 * rights xs + 4 * downs xs + 12 := by
  simp only [path_RRRR_RRDD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RRRR_RRDD_area_1_0_15 : ¬ (area (path_RRRR_RRDD ([] : List Step)) = area ([] : List Step) + rights ([] : List Step) + 15) := by decide

theorem law_path_DRRD_RDDR_area_2_2_8 (xs : List Step) : area (path_DRRD_RDDR xs) = area xs + 2 * rights xs + 2 * downs xs + 8 := by
  simp only [path_DRRD_RDDR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_DRRD_RDDR_area_3_5_5 : ¬ (area (path_DRRD_RDDR ([] : List Step)) = area ([] : List Step) + 3 * rights ([] : List Step) + 5 * downs ([] : List Step) + 5) := by decide

theorem law_path_DRRD_RDDR_area_1_0_10 : ¬ (area (path_DRRD_RDDR ([] : List Step)) = area ([] : List Step) + rights ([] : List Step) + 10) := by decide

theorem law_path_DD_RRDDDR_area_3_0_6 (xs : List Step) : area (path_DD_RRDDDR xs) = area xs + 3 * rights xs + 6 := by
  simp only [path_DD_RRDDDR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RR_DDRRDD_area_4_2_12 (xs : List Step) : area (path_RR_DDRRDD xs) = area xs + 4 * rights xs + 2 * downs xs + 12 := by
  simp only [path_RR_DDRRDD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RR_DRRDRR_area_2_2_6 (xs : List Step) : area (path_RR_DRRDRR xs) = area xs + 2 * rights xs + 2 * downs xs + 6 := by
  simp only [path_RR_DRRDRR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_DR_DDDRRD_area_4_1_6 (xs : List Step) : area (path_DR_DDDRRD xs) = area xs + 4 * rights xs + downs xs + 6 := by
  simp only [path_DR_DDDRRD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_DR_DRRDDD_area_4_1_10 (xs : List Step) : area (path_DR_DRRDDD xs) = area xs + 4 * rights xs + downs xs + 10 := by
  simp only [path_DR_DRRDDD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RR_DRDRRR_area_2_2_5 (xs : List Step) : area (path_RR_DRDRRR xs) = area xs + 2 * rights xs + 2 * downs xs + 5 := by
  simp only [path_RR_DRDRRR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RR_DDDDRD_area_5_2_11 (xs : List Step) : area (path_RR_DDDDRD xs) = area xs + 5 * rights xs + 2 * downs xs + 11 := by
  simp only [path_RR_DDDDRD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RD_DDDDDR_area_5_1_6 (xs : List Step) : area (path_RD_DDDDDR xs) = area xs + 5 * rights xs + downs xs + 6 := by
  simp only [path_RD_DDDDDR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RD_RDDRDD_area_4_1_11 (xs : List Step) : area (path_RD_RDDRDD xs) = area xs + 4 * rights xs + downs xs + 11 := by
  simp only [path_RD_RDDRDD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_DD_DRDRDD_area_4_0_5 (xs : List Step) : area (path_DD_DRDRDD xs) = area xs + 4 * rights xs + 5 := by
  simp only [path_DD_DRDRDD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RD_RRDDRD_area_3_1_11 (xs : List Step) : area (path_RD_RRDDRD xs) = area xs + 3 * rights xs + downs xs + 11 := by
  simp only [path_RD_RRDDRD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RD_RRRDRD_area_2_1_10 (xs : List Step) : area (path_RD_RRRDRD xs) = area xs + 2 * rights xs + downs xs + 10 := by
  simp only [path_RD_RRRDRD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_DD_DDRRRD_area_3_0_3 (xs : List Step) : area (path_DD_DDRRRD xs) = area xs + 3 * rights xs + 3 := by
  simp only [path_DD_DDRRRD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RR_RDRDRD_area_3_2_12 (xs : List Step) : area (path_RR_RDRDRD xs) = area xs + 3 * rights xs + 2 * downs xs + 12 := by
  simp only [path_RR_RDRDRD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RR_RDRDDD_area_4_2_15 (xs : List Step) : area (path_RR_RDRDDD xs) = area xs + 4 * rights xs + 2 * downs xs + 15 := by
  simp only [path_RR_RDRDDD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RDRDRD_DD_area_1_0_15 : ¬ (area (path_RDRDRD_DD ([] : List Step)) = area ([] : List Step) + rights ([] : List Step) + 15) := by decide

theorem law_path_RRDDRR_RR_area_0_4_4 (xs : List Step) : area (path_RRDDRR_RR xs) = area xs + 4 * downs xs + 4 := by
  simp only [path_RRDDRR_RR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RDRDRR_DD_area_1_1_14 : ¬ (area (path_RDRDRR_DD ([] : List Step)) = area ([] : List Step) + rights ([] : List Step) + downs ([] : List Step) + 14) := by decide

theorem law_path_DRRDRR_RD_area_0_1_10 : ¬ (area (path_DRRDRR_RD ([] : List Step)) = area ([] : List Step) + downs ([] : List Step) + 10) := by decide

theorem law_path_RRRDDD_DD_area_1_0_18 : ¬ (area (path_RRRDDD_DD ([] : List Step)) = area ([] : List Step) + rights ([] : List Step) + 18) := by decide

theorem law_path_DDRRRR_DD_area_1_1_11 : ¬ (area (path_DDRRRR_DD ([] : List Step)) = area ([] : List Step) + rights ([] : List Step) + downs ([] : List Step) + 11) := by decide

theorem law_path_RRDDDD_DR_area_1_2_10 (xs : List Step) : area (path_RRDDDD_DR xs) = area xs + rights xs + 2 * downs xs + 10 := by
  simp only [path_RRDDDD_DR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_DDRDDD_RD_area_1_1_5 (xs : List Step) : area (path_DDRDDD_RD xs) = area xs + rights xs + downs xs + 5 := by
  simp only [path_DDRDDD_RD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RRRRDR_DD_area_1_2_17 : ¬ (area (path_RRRRDR_DD ([] : List Step)) = area ([] : List Step) + rights ([] : List Step) + 2 * downs ([] : List Step) + 17) := by decide

theorem law_path_RDRDDR_DD_area_1_0_14 : ¬ (area (path_RDRDDR_DD ([] : List Step)) = area ([] : List Step) + rights ([] : List Step) + 14) := by decide

theorem law_path_DRRRRD_DR_area_0_1_11 : ¬ (area (path_DRRRRD_DR ([] : List Step)) = area ([] : List Step) + downs ([] : List Step) + 11) := by decide

theorem law_path_RRRRDR_RR_area_0_5_4 (xs : List Step) : area (path_RRRRDR_RR xs) = area xs + 5 * downs xs + 4 := by
  simp only [path_RRRRDR_RR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RRDDRD_RR_area_0_3_7 (xs : List Step) : area (path_RRDDRD_RR xs) = area xs + 3 * downs xs + 7 := by
  simp only [path_RRDDRD_RR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RRDDRR_RD_area_0_1_12 : ¬ (area (path_RRDDRR_RD ([] : List Step)) = area ([] : List Step) + downs ([] : List Step) + 12) := by decide

theorem law_path_DRDRDD_RD_area_1_2_8 (xs : List Step) : area (path_DRDRDD_RD xs) = area xs + rights xs + 2 * downs xs + 8 := by
  simp only [path_DRDRDD_RD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RRDRR_DDDRR_area_2_1_17 : ¬ (area (path_RRDRR_DDDRR ([] : List Step)) = area ([] : List Step) + 2 * rights ([] : List Step) + downs ([] : List Step) + 17) := by decide

theorem law_path_DDDRR_DDRDR_area_3_2_7 (xs : List Step) : area (path_DDDRR_DDRDR xs) = area xs + 3 * rights xs + 2 * downs xs + 7 := by
  simp only [path_DDDRR_DDRDR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RRDRR_RDRDD_area_2_1_22 : ¬ (area (path_RRDRR_RDRDD ([] : List Step)) = area ([] : List Step) + 2 * rights ([] : List Step) + downs ([] : List Step) + 22) := by decide

theorem law_path_RRDRD_DDDRR_area_2_0_17 : ¬ (area (path_RRDRD_DDDRR ([] : List Step)) = area ([] : List Step) + 2 * rights ([] : List Step) + 17) := by decide

theorem law_path_DRDDR_DRDRD_area_3_2_11 (xs : List Step) : area (path_DRDDR_DRDRD xs) = area xs + 3 * rights xs + 2 * downs xs + 11 := by
  simp only [path_DRDDR_DRDRD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_DRDDD_DDDRD_area_4_1_8 (xs : List Step) : area (path_DRDDD_DDDRD xs) = area xs + 4 * rights xs + downs xs + 8 := by
  simp only [path_DRDDD_DDDRD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RDDRD_RRRDR_area_1_2_9 (xs : List Step) : area (path_RDDRD_RRRDR xs) = area xs + rights xs + 2 * downs xs + 9 := by
  simp only [path_RDDRD_RRRDR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RRRRD_RDRDR_area_1_1_18 : ¬ (area (path_RRRRD_RDRDR ([] : List Step)) = area ([] : List Step) + rights ([] : List Step) + downs ([] : List Step) + 18) := by decide

theorem law_path_RRRDR_DRDDR_area_2_1_20 : ¬ (area (path_RRRDR_DRDDR ([] : List Step)) = area ([] : List Step) + 2 * rights ([] : List Step) + downs ([] : List Step) + 20) := by decide

theorem law_path_RRRRR_RDRRR_area_0_2_9 : ¬ (area (path_RRRRR_RDRRR ([] : List Step)) = area ([] : List Step) + 2 * downs ([] : List Step) + 9) := by decide

theorem law_path_DRRRD_RDDRD_area_2_0_19 : ¬ (area (path_DRRRD_RDDRD ([] : List Step)) = area ([] : List Step) + 2 * rights ([] : List Step) + 19) := by decide

theorem law_path_DRRRD_DRDDD_area_3_0_21 : ¬ (area (path_DRRRD_DRDDD ([] : List Step)) = area ([] : List Step) + 3 * rights ([] : List Step) + 21) := by decide

theorem law_path_DRDDD_RRDDR_area_2_1_9 (xs : List Step) : area (path_DRDDD_RRDDR xs) = area xs + 2 * rights xs + downs xs + 9 := by
  simp only [path_DRDDD_RRDDR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_DRDRD_RDDRD_area_3_2_13 (xs : List Step) : area (path_DRDRD_RDDRD xs) = area xs + 3 * rights xs + 2 * downs xs + 13 := by
  simp only [path_DRDRD_RDDRD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_DDRDD_RDRRD_area_2_1_8 (xs : List Step) : area (path_DDRDD_RDRRD xs) = area xs + 2 * rights xs + downs xs + 8 := by
  simp only [path_DDRDD_RDRRD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RDRD_DDDDRR_area_4_2_11 (xs : List Step) : area (path_RDRD_DDDDRR xs) = area xs + 4 * rights xs + 2 * downs xs + 11 := by
  simp only [path_RDRD_DDDDRR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RRRD_RDRRRR_area_0_0_10 : ¬ (area (path_RRRD_RDRRRR ([] : List Step)) = area ([] : List Step) + 10) := by decide

theorem law_path_DDRD_DDRRDD_area_4_1_9 (xs : List Step) : area (path_DDRD_DDRRDD xs) = area xs + 4 * rights xs + downs xs + 9 := by
  simp only [path_DDRD_DDRRDD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_DDDD_DDDDRD_area_5_0_1 (xs : List Step) : area (path_DDDD_DDDDRD xs) = area xs + 5 * rights xs + 1 := by
  simp only [path_DDDD_DDDDRD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RRRD_RRDDRD_area_2_0_22 : ¬ (area (path_RRRD_RRDDRD ([] : List Step)) = area ([] : List Step) + 2 * rights ([] : List Step) + 22) := by decide

theorem law_path_DRRD_RDRRDR_area_2_2_10 (xs : List Step) : area (path_DRRD_RDRRDR xs) = area xs + 2 * rights xs + 2 * downs xs + 10 := by
  simp only [path_DRRD_RDRRDR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RRRR_RDDRDR_area_2_1_19 : ¬ (area (path_RRRR_RDDRDR ([] : List Step)) = area ([] : List Step) + 2 * rights ([] : List Step) + downs ([] : List Step) + 19) := by decide

theorem law_path_RDDR_RDDRDD_area_4_2_16 (xs : List Step) : area (path_RDDR_RDDRDD xs) = area xs + 4 * rights xs + 2 * downs xs + 16 := by
  simp only [path_RDDR_RDDRDD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RDDR_DDRRDD_area_4_2_14 (xs : List Step) : area (path_RDDR_DDRRDD xs) = area xs + 4 * rights xs + 2 * downs xs + 14 := by
  simp only [path_RDDR_DDRRDD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RRDR_DRDDDD_area_4_0_24 : ¬ (area (path_RRDR_DRDDDD ([] : List Step)) = area ([] : List Step) + 4 * rights ([] : List Step) + 24) := by decide

theorem law_path_RRDD_DDDRDR_area_4_2_13 (xs : List Step) : area (path_RRDD_DDDRDR xs) = area xs + 4 * rights xs + 2 * downs xs + 13 := by
  simp only [path_RRDD_DDDRDR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_DDDD_RRDRDD_area_3_0_8 (xs : List Step) : area (path_DDDD_RRDRDD xs) = area xs + 3 * rights xs + 8 := by
  simp only [path_DDDD_RRDRDD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RRRR_RRDDDR_area_2_1_21 : ¬ (area (path_RRRR_RRDDDR ([] : List Step)) = area ([] : List Step) + 2 * rights ([] : List Step) + downs ([] : List Step) + 21) := by decide

theorem law_path_RDRR_RRRDRD_area_1_0_17 : ¬ (area (path_RDRR_RRRDRD ([] : List Step)) = area ([] : List Step) + rights ([] : List Step) + 17) := by decide

theorem law_path_DRRD_RDRRRD_area_2_2_11 (xs : List Step) : area (path_DRRD_RDRRRD xs) = area xs + 2 * rights xs + 2 * downs xs + 11 := by
  simp only [path_DRRD_RDRRRD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_DD_RRDDDR_area_4_3_3 : ¬ (area (path_DD_RRDDDR ([] : List Step)) = area ([] : List Step) + 4 * rights ([] : List Step) + 3 * downs ([] : List Step) + 3) := by decide

theorem law_path_DD_DRDRDD_area_5_3_2 : ¬ (area (path_DD_DRDRDD ([] : List Step)) = area ([] : List Step) + 5 * rights ([] : List Step) + 3 * downs ([] : List Step) + 2) := by decide

theorem law_path_DD_DDRRRD_area_4_3_0 : ¬ (area (path_DD_DDRRRD ([] : List Step)) = area ([] : List Step) + 4 * rights ([] : List Step) + 3 * downs ([] : List Step)) := by decide

theorem law_path_RDRDRD_DD_area_2_3_12 (xs : List Step) : area (path_RDRDRD_DD xs) = area xs + 2 * rights xs + 3 * downs xs + 12 := by
  simp only [path_RDRDRD_DD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RRRDDD_DD_area_2_3_15 (xs : List Step) : area (path_RRRDDD_DD xs) = area xs + 2 * rights xs + 3 * downs xs + 15 := by
  simp only [path_RRRDDD_DD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RDRDDR_DD_area_2_3_11 (xs : List Step) : area (path_RDRDDR_DD xs) = area xs + 2 * rights xs + 3 * downs xs + 11 := by
  simp only [path_RDRDDR_DD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RRDRR_RDRDD_area_3_4_19 (xs : List Step) : area (path_RRDRR_RDRDD xs) = area xs + 3 * rights xs + 4 * downs xs + 19 := by
  simp only [path_RRDRR_RDRDD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RRDRD_DDDRR_area_3_3_14 (xs : List Step) : area (path_RRDRD_DDDRR xs) = area xs + 3 * rights xs + 3 * downs xs + 14 := by
  simp only [path_RRDRD_DDDRR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_DRRRD_RDDRD_area_3_3_16 (xs : List Step) : area (path_DRRRD_RDDRD xs) = area xs + 3 * rights xs + 3 * downs xs + 16 := by
  simp only [path_DRRRD_RDDRD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_DRRRD_DRDDD_area_4_3_18 (xs : List Step) : area (path_DRRRD_DRDDD xs) = area xs + 4 * rights xs + 3 * downs xs + 18 := by
  simp only [path_DRRRD_DRDDD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RRRD_RDRRRR_area_1_3_7 (xs : List Step) : area (path_RRRD_RDRRRR xs) = area xs + rights xs + 3 * downs xs + 7 := by
  simp only [path_RRRD_RDRRRR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RRRD_RRDDRD_area_3_3_19 (xs : List Step) : area (path_RRRD_RRDDRD xs) = area xs + 3 * rights xs + 3 * downs xs + 19 := by
  simp only [path_RRRD_RRDDRD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RRDR_DRDDDD_area_5_3_21 (xs : List Step) : area (path_RRDR_DRDDDD xs) = area xs + 5 * rights xs + 3 * downs xs + 21 := by
  simp only [path_RRDR_DRDDDD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_DDDD_RRDRDD_area_4_3_5 : ¬ (area (path_DDDD_RRDRDD ([] : List Step)) = area ([] : List Step) + 4 * rights ([] : List Step) + 3 * downs ([] : List Step) + 5) := by decide

theorem law_path_RRRR_RRDDDR_area_3_4_18 (xs : List Step) : area (path_RRRR_RRDDDR xs) = area xs + 3 * rights xs + 4 * downs xs + 18 := by
  simp only [path_RRRR_RRDDDR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RDRR_RRRDRD_area_2_3_14 (xs : List Step) : area (path_RDRR_RRRDRD xs) = area xs + 2 * rights xs + 3 * downs xs + 14 := by
  simp only [path_RDRR_RRRDRD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

#print axioms law_path_RDRRD_RRD_area_0_0_12
#print axioms law_path_RDRRD_RRD_area_1_3_9
#print axioms law_path_RDRRD_RRD_area_2_6_6
#print axioms law_path_RDDDR_DDR_area_2_2_7
#print axioms law_path_RDDDR_DDR_area_3_5_4
#print axioms law_path_RDDDR_DDR_area_1_0_9
#print axioms law_path_DDRDR_DRR_area_1_2_3
#print axioms law_path_DDRDR_DRR_area_2_5_0
#print axioms law_path_DDRDR_DRR_area_1_0_3
#print axioms law_path_DDDRD_DRR_area_1_1_2
#print axioms law_path_DDDRD_DRR_area_1_0_2
#print axioms law_path_DDDRD_DRR_area_1_0_3
#print axioms law_path_RDRRD_RRR_area_0_3_4
#print axioms law_path_RDRRD_RRR_area_1_6_1
#print axioms law_path_RDRRD_RRR_area_1_0_1
#print axioms law_path_RDRDR_DDR_area_1_0_12
#print axioms law_path_RDRDR_DDR_area_2_3_9
#print axioms law_path_RDRDR_DDR_area_3_6_6
#print axioms law_path_RRDRD_RDD_area_1_0_16
#print axioms law_path_RRDRD_RDD_area_2_3_13
#print axioms law_path_RRDRD_RDD_area_3_6_10
#print axioms law_path_DRDRD_DRR_area_1_2_5
#print axioms law_path_DRDRD_DRR_area_2_5_2
#print axioms law_path_DRDRD_DRR_area_1_0_5
#print axioms law_path_RRR_DDDDR_area_3_0_15
#print axioms law_path_RRR_DDDDR_area_4_3_12
#print axioms law_path_RRR_DDDDR_area_5_6_9
#print axioms law_path_RRR_RRDDR_area_1_0_13
#print axioms law_path_RRR_RRDDR_area_2_3_10
#print axioms law_path_RRR_RRDDR_area_3_6_7
#print axioms law_path_RDR_RDRRR_area_1_2_4
#print axioms law_path_RDR_RDRRR_area_2_5_1
#print axioms law_path_RDR_RDRRR_area_1_0_4
#print axioms law_path_RDD_RRRRD_area_1_1_7
#print axioms law_path_RDD_RRRRD_area_2_4_4
#print axioms law_path_RDD_RRRRD_area_1_0_7
#print axioms law_path_DDR_RRDRR_area_1_1_3
#print axioms law_path_DDR_RRDRR_area_2_4_0
#print axioms law_path_DDR_RRDRR_area_1_0_3
#print axioms law_path_RRR_RDDDR_area_2_0_15
#print axioms law_path_RRR_RDDDR_area_3_3_12
#print axioms law_path_RRR_RDDDR_area_4_6_9
#print axioms law_path_RRR_DRDDD_area_3_0_18
#print axioms law_path_RRR_DRDDD_area_4_3_15
#print axioms law_path_RRR_DRDDD_area_5_6_12
#print axioms law_path_DDR_DDRRR_area_2_1_2
#print axioms law_path_DDR_DDRRR_area_1_0_3
#print axioms law_path_DDR_DDRRR_area_1_0_5
#print axioms law_path_RDRR_DRRR_area_0_0_7
#print axioms law_path_RDRR_DRRR_area_1_3_4
#print axioms law_path_RDRR_DRRR_area_2_6_1
#print axioms law_path_RRDR_RDRR_area_0_0_9
#print axioms law_path_RRDR_RDRR_area_1_3_6
#print axioms law_path_RRDR_RDRR_area_2_6_3
#print axioms law_path_RRDR_DRDD_area_2_0_16
#print axioms law_path_RRDR_DRDD_area_3_3_13
#print axioms law_path_RRDR_DRDD_area_4_6_10
#print axioms law_path_DDDD_DRRD_area_2_0_2
#print axioms law_path_DDDD_DRRD_area_1_0_2
#print axioms law_path_DDDD_DRRD_area_1_0_5
#print axioms law_path_RDDD_DRRD_area_2_1_7
#print axioms law_path_RDDD_DRRD_area_3_4_4
#print axioms law_path_RDDD_DRRD_area_1_0_8
#print axioms law_path_RDRD_RDRR_area_1_2_6
#print axioms law_path_RDRD_RDRR_area_2_5_3
#print axioms law_path_RDRD_RDRR_area_1_0_6
#print axioms law_path_RRRR_RRDD_area_1_1_15
#print axioms law_path_RRRR_RRDD_area_2_4_12
#print axioms law_path_RRRR_RRDD_area_1_0_15
#print axioms law_path_DRRD_RDDR_area_2_2_8
#print axioms law_path_DRRD_RDDR_area_3_5_5
#print axioms law_path_DRRD_RDDR_area_1_0_10
#print axioms law_path_DD_RRDDDR_area_3_0_6
#print axioms law_path_RR_DDRRDD_area_4_2_12
#print axioms law_path_RR_DRRDRR_area_2_2_6
#print axioms law_path_DR_DDDRRD_area_4_1_6
#print axioms law_path_DR_DRRDDD_area_4_1_10
#print axioms law_path_RR_DRDRRR_area_2_2_5
#print axioms law_path_RR_DDDDRD_area_5_2_11
#print axioms law_path_RD_DDDDDR_area_5_1_6
#print axioms law_path_RD_RDDRDD_area_4_1_11
#print axioms law_path_DD_DRDRDD_area_4_0_5
#print axioms law_path_RD_RRDDRD_area_3_1_11
#print axioms law_path_RD_RRRDRD_area_2_1_10
#print axioms law_path_DD_DDRRRD_area_3_0_3
#print axioms law_path_RR_RDRDRD_area_3_2_12
#print axioms law_path_RR_RDRDDD_area_4_2_15
#print axioms law_path_RDRDRD_DD_area_1_0_15
#print axioms law_path_RRDDRR_RR_area_0_4_4
#print axioms law_path_RDRDRR_DD_area_1_1_14
#print axioms law_path_DRRDRR_RD_area_0_1_10
#print axioms law_path_RRRDDD_DD_area_1_0_18
#print axioms law_path_DDRRRR_DD_area_1_1_11
#print axioms law_path_RRDDDD_DR_area_1_2_10
#print axioms law_path_DDRDDD_RD_area_1_1_5
#print axioms law_path_RRRRDR_DD_area_1_2_17
#print axioms law_path_RDRDDR_DD_area_1_0_14
#print axioms law_path_DRRRRD_DR_area_0_1_11
#print axioms law_path_RRRRDR_RR_area_0_5_4
#print axioms law_path_RRDDRD_RR_area_0_3_7
#print axioms law_path_RRDDRR_RD_area_0_1_12
#print axioms law_path_DRDRDD_RD_area_1_2_8
#print axioms law_path_RRDRR_DDDRR_area_2_1_17
#print axioms law_path_DDDRR_DDRDR_area_3_2_7
#print axioms law_path_RRDRR_RDRDD_area_2_1_22
#print axioms law_path_RRDRD_DDDRR_area_2_0_17
#print axioms law_path_DRDDR_DRDRD_area_3_2_11
#print axioms law_path_DRDDD_DDDRD_area_4_1_8
#print axioms law_path_RDDRD_RRRDR_area_1_2_9
#print axioms law_path_RRRRD_RDRDR_area_1_1_18
#print axioms law_path_RRRDR_DRDDR_area_2_1_20
#print axioms law_path_RRRRR_RDRRR_area_0_2_9
#print axioms law_path_DRRRD_RDDRD_area_2_0_19
#print axioms law_path_DRRRD_DRDDD_area_3_0_21
#print axioms law_path_DRDDD_RRDDR_area_2_1_9
#print axioms law_path_DRDRD_RDDRD_area_3_2_13
#print axioms law_path_DDRDD_RDRRD_area_2_1_8
#print axioms law_path_RDRD_DDDDRR_area_4_2_11
#print axioms law_path_RRRD_RDRRRR_area_0_0_10
#print axioms law_path_DDRD_DDRRDD_area_4_1_9
#print axioms law_path_DDDD_DDDDRD_area_5_0_1
#print axioms law_path_RRRD_RRDDRD_area_2_0_22
#print axioms law_path_DRRD_RDRRDR_area_2_2_10
#print axioms law_path_RRRR_RDDRDR_area_2_1_19
#print axioms law_path_RDDR_RDDRDD_area_4_2_16
#print axioms law_path_RDDR_DDRRDD_area_4_2_14
#print axioms law_path_RRDR_DRDDDD_area_4_0_24
#print axioms law_path_RRDD_DDDRDR_area_4_2_13
#print axioms law_path_DDDD_RRDRDD_area_3_0_8
#print axioms law_path_RRRR_RRDDDR_area_2_1_21
#print axioms law_path_RDRR_RRRDRD_area_1_0_17
#print axioms law_path_DRRD_RDRRRD_area_2_2_11
#print axioms law_path_DD_RRDDDR_area_4_3_3
#print axioms law_path_DD_DRDRDD_area_5_3_2
#print axioms law_path_DD_DDRRRD_area_4_3_0
#print axioms law_path_RDRDRD_DD_area_2_3_12
#print axioms law_path_RRRDDD_DD_area_2_3_15
#print axioms law_path_RDRDDR_DD_area_2_3_11
#print axioms law_path_RRDRR_RDRDD_area_3_4_19
#print axioms law_path_RRDRD_DDDRR_area_3_3_14
#print axioms law_path_DRRRD_RDDRD_area_3_3_16
#print axioms law_path_DRRRD_DRDDD_area_4_3_18
#print axioms law_path_RRRD_RDRRRR_area_1_3_7
#print axioms law_path_RRRD_RRDDRD_area_3_3_19
#print axioms law_path_RRDR_DRDDDD_area_5_3_21
#print axioms law_path_DDDD_RRDRDD_area_4_3_5
#print axioms law_path_RRRR_RRDDDR_area_3_4_18
#print axioms law_path_RDRR_RRRDRD_area_2_3_14
