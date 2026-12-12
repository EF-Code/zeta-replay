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

theorem empty_separates_the_alias (a b c a' b' c' : Nat)
    (he : c = c') (hd : b + c = b' + c')
    (hr : 3 * a + c = 3 * a' + c') : a = a' ∧ b = b' ∧ c = c' := by
  omega

theorem packed_bound_six (a b c a' b' c' : Nat) (hb : b ≤ 6) (hb' : b' ≤ 6)
    (he : c = c') (hp : 7 * a + b + c = 7 * a' + b' + c') :
    a = a' ∧ b = b' ∧ c = c' := by
  omega

def path_DDDDR_RRRD (xs : List Step) : List Step := down :: (down :: (down :: (down :: (right :: (((((xs ++ [right]) ++ [right]) ++ [right]) ++ [down]))))))
def path_DDDD_DDDDRD (xs : List Step) : List Step := down :: (down :: (down :: (down :: (((((((xs ++ [down]) ++ [down]) ++ [down]) ++ [down]) ++ [right]) ++ [down])))))
def path_DDDD_RRDRDD (xs : List Step) : List Step := down :: (down :: (down :: (down :: (((((((xs ++ [right]) ++ [right]) ++ [down]) ++ [right]) ++ [down]) ++ [down])))))
def path_DDDRD_RDDR (xs : List Step) : List Step := down :: (down :: (down :: (right :: (down :: (((((xs ++ [right]) ++ [down]) ++ [down]) ++ [right]))))))
def path_DDDRR_DDRDR (xs : List Step) : List Step := down :: (down :: (down :: (right :: (right :: ((((((xs ++ [down]) ++ [down]) ++ [right]) ++ [down]) ++ [right]))))))
def path_DDDR_DDDDR (xs : List Step) : List Step := down :: (down :: (down :: (right :: ((((((xs ++ [down]) ++ [down]) ++ [down]) ++ [down]) ++ [right])))))
def path_DDDR_RDDRD (xs : List Step) : List Step := down :: (down :: (down :: (right :: ((((((xs ++ [right]) ++ [down]) ++ [down]) ++ [right]) ++ [down])))))
def path_DDD_RRDRRR (xs : List Step) : List Step := down :: (down :: (down :: (((((((xs ++ [right]) ++ [right]) ++ [down]) ++ [right]) ++ [right]) ++ [right]))))
def path_DDRDDD_RD (xs : List Step) : List Step := down :: (down :: (right :: (down :: (down :: (down :: (((xs ++ [right]) ++ [down])))))))
def path_DDRDDD_RRR (xs : List Step) : List Step := down :: (down :: (right :: (down :: (down :: (down :: ((((xs ++ [right]) ++ [right]) ++ [right])))))))
def path_DDRDD_RDRRD (xs : List Step) : List Step := down :: (down :: (right :: (down :: (down :: ((((((xs ++ [right]) ++ [down]) ++ [right]) ++ [right]) ++ [down]))))))
def path_DDRD_DDRRDD (xs : List Step) : List Step := down :: (down :: (right :: (down :: (((((((xs ++ [down]) ++ [down]) ++ [right]) ++ [right]) ++ [down]) ++ [down])))))
def path_DDRD_RDDRD (xs : List Step) : List Step := down :: (down :: (right :: (down :: ((((((xs ++ [right]) ++ [down]) ++ [down]) ++ [right]) ++ [down])))))
def path_DDRRRR_DD (xs : List Step) : List Step := down :: (down :: (right :: (right :: (right :: (right :: (((xs ++ [down]) ++ [down])))))))
def path_DDRRR_DDRR (xs : List Step) : List Step := down :: (down :: (right :: (right :: (right :: (((((xs ++ [down]) ++ [down]) ++ [right]) ++ [right]))))))
def path_DD_DDRRRD (xs : List Step) : List Step := down :: (down :: (((((((xs ++ [down]) ++ [down]) ++ [right]) ++ [right]) ++ [right]) ++ [down])))
def path_DD_DRDRDD (xs : List Step) : List Step := down :: (down :: (((((((xs ++ [down]) ++ [right]) ++ [down]) ++ [right]) ++ [down]) ++ [down])))
def path_DD_RRDDDR (xs : List Step) : List Step := down :: (down :: (((((((xs ++ [right]) ++ [right]) ++ [down]) ++ [down]) ++ [down]) ++ [right])))
def path_DRDDD_DDDRD (xs : List Step) : List Step := down :: (right :: (down :: (down :: (down :: ((((((xs ++ [down]) ++ [down]) ++ [down]) ++ [right]) ++ [down]))))))
def path_DRDDD_RRDDR (xs : List Step) : List Step := down :: (right :: (down :: (down :: (down :: ((((((xs ++ [right]) ++ [right]) ++ [down]) ++ [down]) ++ [right]))))))
def path_DRDDR_DRDRD (xs : List Step) : List Step := down :: (right :: (down :: (down :: (right :: ((((((xs ++ [down]) ++ [right]) ++ [down]) ++ [right]) ++ [down]))))))
def path_DRDRDD_RD (xs : List Step) : List Step := down :: (right :: (down :: (right :: (down :: (down :: (((xs ++ [right]) ++ [down])))))))
def path_DRDRD_RDDRD (xs : List Step) : List Step := down :: (right :: (down :: (right :: (down :: ((((((xs ++ [right]) ++ [down]) ++ [down]) ++ [right]) ++ [down]))))))
def path_DRD_DDRRDR (xs : List Step) : List Step := down :: (right :: (down :: (((((((xs ++ [down]) ++ [down]) ++ [right]) ++ [right]) ++ [down]) ++ [right]))))
def path_DRRDRR_RD (xs : List Step) : List Step := down :: (right :: (right :: (down :: (right :: (right :: (((xs ++ [right]) ++ [down])))))))
def path_DRRD_RDRRDR (xs : List Step) : List Step := down :: (right :: (right :: (down :: (((((((xs ++ [right]) ++ [down]) ++ [right]) ++ [right]) ++ [down]) ++ [right])))))
def path_DRRD_RDRRRD (xs : List Step) : List Step := down :: (right :: (right :: (down :: (((((((xs ++ [right]) ++ [down]) ++ [right]) ++ [right]) ++ [right]) ++ [down])))))
def path_DRRRD_DRDDD (xs : List Step) : List Step := down :: (right :: (right :: (right :: (down :: ((((((xs ++ [down]) ++ [right]) ++ [down]) ++ [down]) ++ [down]))))))
def path_DRRRD_RDDRD (xs : List Step) : List Step := down :: (right :: (right :: (right :: (down :: ((((((xs ++ [right]) ++ [down]) ++ [down]) ++ [right]) ++ [down]))))))
def path_DRRRRD_DR (xs : List Step) : List Step := down :: (right :: (right :: (right :: (right :: (down :: (((xs ++ [down]) ++ [right])))))))
def path_DRRRRD_RDD (xs : List Step) : List Step := down :: (right :: (right :: (right :: (right :: (down :: ((((xs ++ [right]) ++ [down]) ++ [down])))))))
def path_DRRRRR_RDD (xs : List Step) : List Step := down :: (right :: (right :: (right :: (right :: (right :: ((((xs ++ [right]) ++ [down]) ++ [down])))))))
def path_DRRR_RRDDD (xs : List Step) : List Step := down :: (right :: (right :: (right :: ((((((xs ++ [right]) ++ [right]) ++ [down]) ++ [down]) ++ [down])))))
def path_DRR_DDDRRR (xs : List Step) : List Step := down :: (right :: (right :: (((((((xs ++ [down]) ++ [down]) ++ [down]) ++ [right]) ++ [right]) ++ [right]))))
def path_DR_DDDRRD (xs : List Step) : List Step := down :: (right :: (((((((xs ++ [down]) ++ [down]) ++ [down]) ++ [right]) ++ [right]) ++ [down])))
def path_DR_DRRDDD (xs : List Step) : List Step := down :: (right :: (((((((xs ++ [down]) ++ [right]) ++ [right]) ++ [down]) ++ [down]) ++ [down])))
def path_RDDD_DDDDR (xs : List Step) : List Step := right :: (down :: (down :: (down :: ((((((xs ++ [down]) ++ [down]) ++ [down]) ++ [down]) ++ [right])))))
def path_RDDRD_RRRDR (xs : List Step) : List Step := right :: (down :: (down :: (right :: (down :: ((((((xs ++ [right]) ++ [right]) ++ [right]) ++ [down]) ++ [right]))))))
def path_RDDR_DDRRDD (xs : List Step) : List Step := right :: (down :: (down :: (right :: (((((((xs ++ [down]) ++ [down]) ++ [right]) ++ [right]) ++ [down]) ++ [down])))))
def path_RDDR_RDDRDD (xs : List Step) : List Step := right :: (down :: (down :: (right :: (((((((xs ++ [right]) ++ [down]) ++ [down]) ++ [right]) ++ [down]) ++ [down])))))
def path_RDD_RDDRRR (xs : List Step) : List Step := right :: (down :: (down :: (((((((xs ++ [right]) ++ [down]) ++ [down]) ++ [right]) ++ [right]) ++ [right]))))
def path_RDD_RRRDRD (xs : List Step) : List Step := right :: (down :: (down :: (((((((xs ++ [right]) ++ [right]) ++ [right]) ++ [down]) ++ [right]) ++ [down]))))
def path_RDRDDR_DD (xs : List Step) : List Step := right :: (down :: (right :: (down :: (down :: (right :: (((xs ++ [down]) ++ [down])))))))
def path_RDRDRD_DD (xs : List Step) : List Step := right :: (down :: (right :: (down :: (right :: (down :: (((xs ++ [down]) ++ [down])))))))
def path_RDRDRR_DD (xs : List Step) : List Step := right :: (down :: (right :: (down :: (right :: (right :: (((xs ++ [down]) ++ [down])))))))
def path_RDRD_DDDDRR (xs : List Step) : List Step := right :: (down :: (right :: (down :: (((((((xs ++ [down]) ++ [down]) ++ [down]) ++ [down]) ++ [right]) ++ [right])))))
def path_RDRRDD_DRR (xs : List Step) : List Step := right :: (down :: (right :: (right :: (down :: (down :: ((((xs ++ [down]) ++ [right]) ++ [right])))))))
def path_RDRR_RRRDRD (xs : List Step) : List Step := right :: (down :: (right :: (right :: (((((((xs ++ [right]) ++ [right]) ++ [right]) ++ [down]) ++ [right]) ++ [down])))))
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
def path_RRDRD_RRRR (xs : List Step) : List Step := right :: (right :: (down :: (right :: (down :: (((((xs ++ [right]) ++ [right]) ++ [right]) ++ [right]))))))
def path_RRDRR_DDDRR (xs : List Step) : List Step := right :: (right :: (down :: (right :: (right :: ((((((xs ++ [down]) ++ [down]) ++ [down]) ++ [right]) ++ [right]))))))
def path_RRDRR_RDRDD (xs : List Step) : List Step := right :: (right :: (down :: (right :: (right :: ((((((xs ++ [right]) ++ [down]) ++ [right]) ++ [down]) ++ [down]))))))
def path_RRDR_DRDDDD (xs : List Step) : List Step := right :: (right :: (down :: (right :: (((((((xs ++ [down]) ++ [right]) ++ [down]) ++ [down]) ++ [down]) ++ [down])))))
def path_RRDR_DRRRR (xs : List Step) : List Step := right :: (right :: (down :: (right :: ((((((xs ++ [down]) ++ [right]) ++ [right]) ++ [right]) ++ [right])))))
def path_RRD_RDRDRR (xs : List Step) : List Step := right :: (right :: (down :: (((((((xs ++ [right]) ++ [down]) ++ [right]) ++ [down]) ++ [right]) ++ [right]))))
def path_RRRDDD_DD (xs : List Step) : List Step := right :: (right :: (right :: (down :: (down :: (down :: (((xs ++ [down]) ++ [down])))))))
def path_RRRDDD_RDD (xs : List Step) : List Step := right :: (right :: (right :: (down :: (down :: (down :: ((((xs ++ [right]) ++ [down]) ++ [down])))))))
def path_RRRDD_RRDR (xs : List Step) : List Step := right :: (right :: (right :: (down :: (down :: (((((xs ++ [right]) ++ [right]) ++ [down]) ++ [right]))))))
def path_RRRDRD_RDD (xs : List Step) : List Step := right :: (right :: (right :: (down :: (right :: (down :: ((((xs ++ [right]) ++ [down]) ++ [down])))))))
def path_RRRDR_DRDDR (xs : List Step) : List Step := right :: (right :: (right :: (down :: (right :: ((((((xs ++ [down]) ++ [right]) ++ [down]) ++ [down]) ++ [right]))))))
def path_RRRD_RDRRRR (xs : List Step) : List Step := right :: (right :: (right :: (down :: (((((((xs ++ [right]) ++ [down]) ++ [right]) ++ [right]) ++ [right]) ++ [right])))))
def path_RRRD_RRDDRD (xs : List Step) : List Step := right :: (right :: (right :: (down :: (((((((xs ++ [right]) ++ [right]) ++ [down]) ++ [down]) ++ [right]) ++ [down])))))
def path_RRRRDR_DD (xs : List Step) : List Step := right :: (right :: (right :: (right :: (down :: (right :: (((xs ++ [down]) ++ [down])))))))
def path_RRRRDR_RR (xs : List Step) : List Step := right :: (right :: (right :: (right :: (down :: (right :: (((xs ++ [right]) ++ [right])))))))
def path_RRRRD_RDRDR (xs : List Step) : List Step := right :: (right :: (right :: (right :: (down :: ((((((xs ++ [right]) ++ [down]) ++ [right]) ++ [down]) ++ [right]))))))
def path_RRRRR_DDDD (xs : List Step) : List Step := right :: (right :: (right :: (right :: (right :: (((((xs ++ [down]) ++ [down]) ++ [down]) ++ [down]))))))
def path_RRRRR_RDRRR (xs : List Step) : List Step := right :: (right :: (right :: (right :: (right :: ((((((xs ++ [right]) ++ [down]) ++ [right]) ++ [right]) ++ [right]))))))
def path_RRRR_RDDRDR (xs : List Step) : List Step := right :: (right :: (right :: (right :: (((((((xs ++ [right]) ++ [down]) ++ [down]) ++ [right]) ++ [down]) ++ [right])))))
def path_RRRR_RRDDDR (xs : List Step) : List Step := right :: (right :: (right :: (right :: (((((((xs ++ [right]) ++ [right]) ++ [down]) ++ [down]) ++ [down]) ++ [right])))))
def path_RR_DDDDRD (xs : List Step) : List Step := right :: (right :: (((((((xs ++ [down]) ++ [down]) ++ [down]) ++ [down]) ++ [right]) ++ [down])))
def path_RR_DDRRDD (xs : List Step) : List Step := right :: (right :: (((((((xs ++ [down]) ++ [down]) ++ [right]) ++ [right]) ++ [down]) ++ [down])))
def path_RR_DRDRRR (xs : List Step) : List Step := right :: (right :: (((((((xs ++ [down]) ++ [right]) ++ [down]) ++ [right]) ++ [right]) ++ [right])))
def path_RR_DRRDRR (xs : List Step) : List Step := right :: (right :: (((((((xs ++ [down]) ++ [right]) ++ [right]) ++ [down]) ++ [right]) ++ [right])))
def path_RR_RDRDDD (xs : List Step) : List Step := right :: (right :: (((((((xs ++ [right]) ++ [down]) ++ [right]) ++ [down]) ++ [down]) ++ [down])))
def path_RR_RDRDRD (xs : List Step) : List Step := right :: (right :: (((((((xs ++ [right]) ++ [down]) ++ [right]) ++ [down]) ++ [right]) ++ [down])))
theorem law_path_DD_RRDDDR_area_3_0_6 (xs : List Step) : area (path_DD_RRDDDR xs) = area xs + 3 * rights xs + 6 := by
  simp only [path_DD_RRDDDR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_DD_RRDDDR_area_4_3_3 : ¬ (area (path_DD_RRDDDR ([] : List Step)) = area ([] : List Step) + 4 * rights ([] : List Step) + 3 * downs ([] : List Step) + 3) := by decide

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

theorem law_path_DD_DRDRDD_area_5_3_2 : ¬ (area (path_DD_DRDRDD ([] : List Step)) = area ([] : List Step) + 5 * rights ([] : List Step) + 3 * downs ([] : List Step) + 2) := by decide

theorem law_path_RD_RRDDRD_area_3_1_11 (xs : List Step) : area (path_RD_RRDDRD xs) = area xs + 3 * rights xs + downs xs + 11 := by
  simp only [path_RD_RRDDRD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RD_RRRDRD_area_2_1_10 (xs : List Step) : area (path_RD_RRRDRD xs) = area xs + 2 * rights xs + downs xs + 10 := by
  simp only [path_RD_RRRDRD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_DD_DDRRRD_area_3_0_3 (xs : List Step) : area (path_DD_DDRRRD xs) = area xs + 3 * rights xs + 3 := by
  simp only [path_DD_DDRRRD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_DD_DDRRRD_area_4_3_0 : ¬ (area (path_DD_DDRRRD ([] : List Step)) = area ([] : List Step) + 4 * rights ([] : List Step) + 3 * downs ([] : List Step)) := by decide

theorem law_path_RR_RDRDRD_area_3_2_12 (xs : List Step) : area (path_RR_RDRDRD xs) = area xs + 3 * rights xs + 2 * downs xs + 12 := by
  simp only [path_RR_RDRDRD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RR_RDRDDD_area_4_2_15 (xs : List Step) : area (path_RR_RDRDDD xs) = area xs + 4 * rights xs + 2 * downs xs + 15 := by
  simp only [path_RR_RDRDDD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RDRDRD_DD_area_1_0_15 : ¬ (area (path_RDRDRD_DD ([] : List Step)) = area ([] : List Step) + rights ([] : List Step) + 15) := by decide

theorem law_path_RDRDRD_DD_area_2_3_12 (xs : List Step) : area (path_RDRDRD_DD xs) = area xs + 2 * rights xs + 3 * downs xs + 12 := by
  simp only [path_RDRDRD_DD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RRDDRR_RR_area_0_4_4 (xs : List Step) : area (path_RRDDRR_RR xs) = area xs + 4 * downs xs + 4 := by
  simp only [path_RRDDRR_RR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RDRDRR_DD_area_1_1_14 : ¬ (area (path_RDRDRR_DD ([] : List Step)) = area ([] : List Step) + rights ([] : List Step) + downs ([] : List Step) + 14) := by decide

theorem law_path_RDRDRR_DD_area_2_4_11 (xs : List Step) : area (path_RDRDRR_DD xs) = area xs + 2 * rights xs + 4 * downs xs + 11 := by
  simp only [path_RDRDRR_DD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_DRRDRR_RD_area_0_1_10 : ¬ (area (path_DRRDRR_RD ([] : List Step)) = area ([] : List Step) + downs ([] : List Step) + 10) := by decide

theorem law_path_DRRDRR_RD_area_1_4_7 (xs : List Step) : area (path_DRRDRR_RD xs) = area xs + rights xs + 4 * downs xs + 7 := by
  simp only [path_DRRDRR_RD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RRRDDD_DD_area_1_0_18 : ¬ (area (path_RRRDDD_DD ([] : List Step)) = area ([] : List Step) + rights ([] : List Step) + 18) := by decide

theorem law_path_RRRDDD_DD_area_2_3_15 (xs : List Step) : area (path_RRRDDD_DD xs) = area xs + 2 * rights xs + 3 * downs xs + 15 := by
  simp only [path_RRRDDD_DD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_DDRRRR_DD_area_1_1_11 : ¬ (area (path_DDRRRR_DD ([] : List Step)) = area ([] : List Step) + rights ([] : List Step) + downs ([] : List Step) + 11) := by decide

theorem law_path_DDRRRR_DD_area_2_4_8 (xs : List Step) : area (path_DDRRRR_DD xs) = area xs + 2 * rights xs + 4 * downs xs + 8 := by
  simp only [path_DDRRRR_DD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RRDDDD_DR_area_1_2_10 (xs : List Step) : area (path_RRDDDD_DR xs) = area xs + rights xs + 2 * downs xs + 10 := by
  simp only [path_RRDDDD_DR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_DDRDDD_RD_area_1_1_5 (xs : List Step) : area (path_DDRDDD_RD xs) = area xs + rights xs + downs xs + 5 := by
  simp only [path_DDRDDD_RD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RRRRDR_DD_area_1_2_17 : ¬ (area (path_RRRRDR_DD ([] : List Step)) = area ([] : List Step) + rights ([] : List Step) + 2 * downs ([] : List Step) + 17) := by decide

theorem law_path_RRRRDR_DD_area_2_5_14 (xs : List Step) : area (path_RRRRDR_DD xs) = area xs + 2 * rights xs + 5 * downs xs + 14 := by
  simp only [path_RRRRDR_DD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RDRDDR_DD_area_1_0_14 : ¬ (area (path_RDRDDR_DD ([] : List Step)) = area ([] : List Step) + rights ([] : List Step) + 14) := by decide

theorem law_path_RDRDDR_DD_area_2_3_11 (xs : List Step) : area (path_RDRDDR_DD xs) = area xs + 2 * rights xs + 3 * downs xs + 11 := by
  simp only [path_RDRDDR_DD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_DRRRRD_DR_area_0_1_11 : ¬ (area (path_DRRRRD_DR ([] : List Step)) = area ([] : List Step) + downs ([] : List Step) + 11) := by decide

theorem law_path_DRRRRD_DR_area_1_4_8 (xs : List Step) : area (path_DRRRRD_DR xs) = area xs + rights xs + 4 * downs xs + 8 := by
  simp only [path_DRRRRD_DR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RRRRDR_RR_area_0_5_4 (xs : List Step) : area (path_RRRRDR_RR xs) = area xs + 5 * downs xs + 4 := by
  simp only [path_RRRRDR_RR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RRDDRD_RR_area_0_3_7 (xs : List Step) : area (path_RRDDRD_RR xs) = area xs + 3 * downs xs + 7 := by
  simp only [path_RRDDRD_RR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RRDDRR_RD_area_0_1_12 : ¬ (area (path_RRDDRR_RD ([] : List Step)) = area ([] : List Step) + downs ([] : List Step) + 12) := by decide

theorem law_path_RRDDRR_RD_area_1_4_9 (xs : List Step) : area (path_RRDDRR_RD xs) = area xs + rights xs + 4 * downs xs + 9 := by
  simp only [path_RRDDRR_RD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_DRDRDD_RD_area_1_2_8 (xs : List Step) : area (path_DRDRDD_RD xs) = area xs + rights xs + 2 * downs xs + 8 := by
  simp only [path_DRDRDD_RD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RRDRR_DDDRR_area_2_1_17 : ¬ (area (path_RRDRR_DDDRR ([] : List Step)) = area ([] : List Step) + 2 * rights ([] : List Step) + downs ([] : List Step) + 17) := by decide

theorem law_path_RRDRR_DDDRR_area_3_4_14 (xs : List Step) : area (path_RRDRR_DDDRR xs) = area xs + 3 * rights xs + 4 * downs xs + 14 := by
  simp only [path_RRDRR_DDDRR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_DDDRR_DDRDR_area_3_2_7 (xs : List Step) : area (path_DDDRR_DDRDR xs) = area xs + 3 * rights xs + 2 * downs xs + 7 := by
  simp only [path_DDDRR_DDRDR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RRDRR_RDRDD_area_2_1_22 : ¬ (area (path_RRDRR_RDRDD ([] : List Step)) = area ([] : List Step) + 2 * rights ([] : List Step) + downs ([] : List Step) + 22) := by decide

theorem law_path_RRDRR_RDRDD_area_3_4_19 (xs : List Step) : area (path_RRDRR_RDRDD xs) = area xs + 3 * rights xs + 4 * downs xs + 19 := by
  simp only [path_RRDRR_RDRDD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RRDRD_DDDRR_area_2_0_17 : ¬ (area (path_RRDRD_DDDRR ([] : List Step)) = area ([] : List Step) + 2 * rights ([] : List Step) + 17) := by decide

theorem law_path_RRDRD_DDDRR_area_3_3_14 (xs : List Step) : area (path_RRDRD_DDDRR xs) = area xs + 3 * rights xs + 3 * downs xs + 14 := by
  simp only [path_RRDRD_DDDRR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_DRDDR_DRDRD_area_3_2_11 (xs : List Step) : area (path_DRDDR_DRDRD xs) = area xs + 3 * rights xs + 2 * downs xs + 11 := by
  simp only [path_DRDDR_DRDRD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_DRDDD_DDDRD_area_4_1_8 (xs : List Step) : area (path_DRDDD_DDDRD xs) = area xs + 4 * rights xs + downs xs + 8 := by
  simp only [path_DRDDD_DDDRD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RDDRD_RRRDR_area_1_2_9 (xs : List Step) : area (path_RDDRD_RRRDR xs) = area xs + rights xs + 2 * downs xs + 9 := by
  simp only [path_RDDRD_RRRDR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RRRRD_RDRDR_area_1_1_18 : ¬ (area (path_RRRRD_RDRDR ([] : List Step)) = area ([] : List Step) + rights ([] : List Step) + downs ([] : List Step) + 18) := by decide

theorem law_path_RRRRD_RDRDR_area_2_4_15 (xs : List Step) : area (path_RRRRD_RDRDR xs) = area xs + 2 * rights xs + 4 * downs xs + 15 := by
  simp only [path_RRRRD_RDRDR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RRRDR_DRDDR_area_2_1_20 : ¬ (area (path_RRRDR_DRDDR ([] : List Step)) = area ([] : List Step) + 2 * rights ([] : List Step) + downs ([] : List Step) + 20) := by decide

theorem law_path_RRRDR_DRDDR_area_3_4_17 (xs : List Step) : area (path_RRRDR_DRDDR xs) = area xs + 3 * rights xs + 4 * downs xs + 17 := by
  simp only [path_RRRDR_DRDDR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RRRRR_RDRRR_area_0_2_9 : ¬ (area (path_RRRRR_RDRRR ([] : List Step)) = area ([] : List Step) + 2 * downs ([] : List Step) + 9) := by decide

theorem law_path_RRRRR_RDRRR_area_1_5_6 (xs : List Step) : area (path_RRRRR_RDRRR xs) = area xs + rights xs + 5 * downs xs + 6 := by
  simp only [path_RRRRR_RDRRR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_DRRRD_RDDRD_area_2_0_19 : ¬ (area (path_DRRRD_RDDRD ([] : List Step)) = area ([] : List Step) + 2 * rights ([] : List Step) + 19) := by decide

theorem law_path_DRRRD_RDDRD_area_3_3_16 (xs : List Step) : area (path_DRRRD_RDDRD xs) = area xs + 3 * rights xs + 3 * downs xs + 16 := by
  simp only [path_DRRRD_RDDRD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_DRRRD_DRDDD_area_3_0_21 : ¬ (area (path_DRRRD_DRDDD ([] : List Step)) = area ([] : List Step) + 3 * rights ([] : List Step) + 21) := by decide

theorem law_path_DRRRD_DRDDD_area_4_3_18 (xs : List Step) : area (path_DRRRD_DRDDD xs) = area xs + 4 * rights xs + 3 * downs xs + 18 := by
  simp only [path_DRRRD_DRDDD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_DRDDD_RRDDR_area_2_1_9 (xs : List Step) : area (path_DRDDD_RRDDR xs) = area xs + 2 * rights xs + downs xs + 9 := by
  simp only [path_DRDDD_RRDDR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_DRDRD_RDDRD_area_3_2_13 (xs : List Step) : area (path_DRDRD_RDDRD xs) = area xs + 3 * rights xs + 2 * downs xs + 13 := by
  simp only [path_DRDRD_RDDRD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_DDRDD_RDRRD_area_2_1_8 (xs : List Step) : area (path_DDRDD_RDRRD xs) = area xs + 2 * rights xs + downs xs + 8 := by
  simp only [path_DDRDD_RDRRD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RDRD_DDDDRR_area_4_2_11 (xs : List Step) : area (path_RDRD_DDDDRR xs) = area xs + 4 * rights xs + 2 * downs xs + 11 := by
  simp only [path_RDRD_DDDDRR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RRRD_RDRRRR_area_0_0_10 : ¬ (area (path_RRRD_RDRRRR ([] : List Step)) = area ([] : List Step) + 10) := by decide

theorem law_path_RRRD_RDRRRR_area_1_3_7 (xs : List Step) : area (path_RRRD_RDRRRR xs) = area xs + rights xs + 3 * downs xs + 7 := by
  simp only [path_RRRD_RDRRRR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_DDRD_DDRRDD_area_4_1_9 (xs : List Step) : area (path_DDRD_DDRRDD xs) = area xs + 4 * rights xs + downs xs + 9 := by
  simp only [path_DDRD_DDRRDD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_DDDD_DDDDRD_area_5_0_1 (xs : List Step) : area (path_DDDD_DDDDRD xs) = area xs + 5 * rights xs + 1 := by
  simp only [path_DDDD_DDDDRD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RRRD_RRDDRD_area_2_0_22 : ¬ (area (path_RRRD_RRDDRD ([] : List Step)) = area ([] : List Step) + 2 * rights ([] : List Step) + 22) := by decide

theorem law_path_RRRD_RRDDRD_area_3_3_19 (xs : List Step) : area (path_RRRD_RRDDRD xs) = area xs + 3 * rights xs + 3 * downs xs + 19 := by
  simp only [path_RRRD_RRDDRD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_DRRD_RDRRDR_area_2_2_10 (xs : List Step) : area (path_DRRD_RDRRDR xs) = area xs + 2 * rights xs + 2 * downs xs + 10 := by
  simp only [path_DRRD_RDRRDR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RRRR_RDDRDR_area_2_1_19 : ¬ (area (path_RRRR_RDDRDR ([] : List Step)) = area ([] : List Step) + 2 * rights ([] : List Step) + downs ([] : List Step) + 19) := by decide

theorem law_path_RRRR_RDDRDR_area_3_4_16 (xs : List Step) : area (path_RRRR_RDDRDR xs) = area xs + 3 * rights xs + 4 * downs xs + 16 := by
  simp only [path_RRRR_RDDRDR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RDDR_RDDRDD_area_4_2_16 (xs : List Step) : area (path_RDDR_RDDRDD xs) = area xs + 4 * rights xs + 2 * downs xs + 16 := by
  simp only [path_RDDR_RDDRDD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RDDR_DDRRDD_area_4_2_14 (xs : List Step) : area (path_RDDR_DDRRDD xs) = area xs + 4 * rights xs + 2 * downs xs + 14 := by
  simp only [path_RDDR_DDRRDD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RRDR_DRDDDD_area_4_0_24 : ¬ (area (path_RRDR_DRDDDD ([] : List Step)) = area ([] : List Step) + 4 * rights ([] : List Step) + 24) := by decide

theorem law_path_RRDR_DRDDDD_area_5_3_21 (xs : List Step) : area (path_RRDR_DRDDDD xs) = area xs + 5 * rights xs + 3 * downs xs + 21 := by
  simp only [path_RRDR_DRDDDD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RRDD_DDDRDR_area_4_2_13 (xs : List Step) : area (path_RRDD_DDDRDR xs) = area xs + 4 * rights xs + 2 * downs xs + 13 := by
  simp only [path_RRDD_DDDRDR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_DDDD_RRDRDD_area_3_0_8 (xs : List Step) : area (path_DDDD_RRDRDD xs) = area xs + 3 * rights xs + 8 := by
  simp only [path_DDDD_RRDRDD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_DDDD_RRDRDD_area_4_3_5 : ¬ (area (path_DDDD_RRDRDD ([] : List Step)) = area ([] : List Step) + 4 * rights ([] : List Step) + 3 * downs ([] : List Step) + 5) := by decide

theorem law_path_RRRR_RRDDDR_area_2_1_21 : ¬ (area (path_RRRR_RRDDDR ([] : List Step)) = area ([] : List Step) + 2 * rights ([] : List Step) + downs ([] : List Step) + 21) := by decide

theorem law_path_RRRR_RRDDDR_area_3_4_18 (xs : List Step) : area (path_RRRR_RRDDDR xs) = area xs + 3 * rights xs + 4 * downs xs + 18 := by
  simp only [path_RRRR_RRDDDR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RDRR_RRRDRD_area_1_0_17 : ¬ (area (path_RDRR_RRRDRD ([] : List Step)) = area ([] : List Step) + rights ([] : List Step) + 17) := by decide

theorem law_path_RDRR_RRRDRD_area_2_3_14 (xs : List Step) : area (path_RDRR_RRRDRD xs) = area xs + 2 * rights xs + 3 * downs xs + 14 := by
  simp only [path_RDRR_RRRDRD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_DRRD_RDRRRD_area_2_2_11 (xs : List Step) : area (path_DRRD_RDRRRD xs) = area xs + 2 * rights xs + 2 * downs xs + 11 := by
  simp only [path_DRRD_RDRRRD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RDD_RRRDRD_area_2_1_11 (xs : List Step) : area (path_RDD_RRRDRD xs) = area xs + 2 * rights xs + downs xs + 11 := by
  simp only [path_RDD_RRRDRD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RRD_RDRDRR_area_2_2_9 (xs : List Step) : area (path_RRD_RDRDRR xs) = area xs + 2 * rights xs + 2 * downs xs + 9 := by
  simp only [path_RRD_RDRDRR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_DDD_RRDRRR_area_1_0_2 (xs : List Step) : area (path_DDD_RRDRRR xs) = area xs + rights xs + 2 := by
  simp only [path_DDD_RRDRRR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RDD_RDDRRR_area_2_1_6 (xs : List Step) : area (path_RDD_RDDRRR xs) = area xs + 2 * rights xs + downs xs + 6 := by
  simp only [path_RDD_RDDRRR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_DRD_DDRRDR_area_3_1_6 (xs : List Step) : area (path_DRD_DDRRDR xs) = area xs + 3 * rights xs + downs xs + 6 := by
  simp only [path_DRD_DDRRDR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_DRR_DDDRRR_area_3_2_6 (xs : List Step) : area (path_DRR_DDDRRR xs) = area xs + 3 * rights xs + 2 * downs xs + 6 := by
  simp only [path_DRR_DDDRRR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_DDRDDD_RRR_area_0_1_3 (xs : List Step) : area (path_DDRDDD_RRR xs) = area xs + downs xs + 3 := by
  simp only [path_DDRDDD_RRR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RRRDDD_RDD_area_1_0_20 : ¬ (area (path_RRRDDD_RDD ([] : List Step)) = area ([] : List Step) + rights ([] : List Step) + 20) := by decide

theorem law_path_RRRDDD_RDD_area_2_3_17 (xs : List Step) : area (path_RRRDDD_RDD xs) = area xs + 2 * rights xs + 3 * downs xs + 17 := by
  simp only [path_RRRDDD_RDD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RDRRDD_DRR_area_0_0_13 : ¬ (area (path_RDRRDD_DRR ([] : List Step)) = area ([] : List Step) + 13) := by decide

theorem law_path_RDRRDD_DRR_area_1_3_10 (xs : List Step) : area (path_RDRRDD_DRR xs) = area xs + rights xs + 3 * downs xs + 10 := by
  simp only [path_RDRRDD_DRR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RRRDRD_RDD_area_1_1_20 : ¬ (area (path_RRRDRD_RDD ([] : List Step)) = area ([] : List Step) + rights ([] : List Step) + downs ([] : List Step) + 20) := by decide

theorem law_path_RRRDRD_RDD_area_2_4_17 (xs : List Step) : area (path_RRRDRD_RDD xs) = area xs + 2 * rights xs + 4 * downs xs + 17 := by
  simp only [path_RRRDRD_RDD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_DRRRRR_RDD_area_1_2_15 : ¬ (area (path_DRRRRR_RDD ([] : List Step)) = area ([] : List Step) + rights ([] : List Step) + 2 * downs ([] : List Step) + 15) := by decide

theorem law_path_DRRRRR_RDD_area_2_5_12 (xs : List Step) : area (path_DRRRRR_RDD xs) = area xs + 2 * rights xs + 5 * downs xs + 12 := by
  simp only [path_DRRRRR_RDD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_DRRRRD_RDD_area_1_1_17 : ¬ (area (path_DRRRRD_RDD ([] : List Step)) = area ([] : List Step) + rights ([] : List Step) + downs ([] : List Step) + 17) := by decide

theorem law_path_DRRRRD_RDD_area_2_4_14 (xs : List Step) : area (path_DRRRRD_RDD xs) = area xs + 2 * rights xs + 4 * downs xs + 14 := by
  simp only [path_DRRRRD_RDD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RRDR_DRRRR_area_0_0_8 : ¬ (area (path_RRDR_DRRRR ([] : List Step)) = area ([] : List Step) + 8) := by decide

theorem law_path_RRDR_DRRRR_area_1_3_5 (xs : List Step) : area (path_RRDR_DRRRR xs) = area xs + rights xs + 3 * downs xs + 5 := by
  simp only [path_RRDR_DRRRR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_DRRR_RRDDD_area_2_0_18 : ¬ (area (path_DRRR_RRDDD ([] : List Step)) = area ([] : List Step) + 2 * rights ([] : List Step) + 18) := by decide

theorem law_path_DRRR_RRDDD_area_3_3_15 (xs : List Step) : area (path_DRRR_RRDDD xs) = area xs + 3 * rights xs + 3 * downs xs + 15 := by
  simp only [path_DRRR_RRDDD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_DDRD_RDDRD_area_3_1_8 (xs : List Step) : area (path_DDRD_RDDRD xs) = area xs + 3 * rights xs + downs xs + 8 := by
  simp only [path_DDRD_RDDRD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_DDDR_RDDRD_area_3_1_7 (xs : List Step) : area (path_DDDR_RDDRD xs) = area xs + 3 * rights xs + downs xs + 7 := by
  simp only [path_DDDR_RDDRD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RDDD_DDDDR_area_4_1_7 (xs : List Step) : area (path_RDDD_DDDDR xs) = area xs + 4 * rights xs + downs xs + 7 := by
  simp only [path_RDDD_DDDDR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_DDDR_DDDDR_area_4_1_4 (xs : List Step) : area (path_DDDR_DDDDR xs) = area xs + 4 * rights xs + downs xs + 4 := by
  simp only [path_DDDR_DDDDR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_DDRRR_DDRR_area_1_0_9 : ¬ (area (path_DDRRR_DDRR ([] : List Step)) = area ([] : List Step) + rights ([] : List Step) + 9) := by decide

theorem law_path_DDRRR_DDRR_area_2_3_6 (xs : List Step) : area (path_DDRRR_DDRR xs) = area xs + 2 * rights xs + 3 * downs xs + 6 := by
  simp only [path_DDRRR_DDRR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RRDRD_RRRR_area_0_3_5 (xs : List Step) : area (path_RRDRD_RRRR xs) = area xs + 3 * downs xs + 5 := by
  simp only [path_RRDRD_RRRR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RRRDD_RRDR_area_0_0_14 : ¬ (area (path_RRRDD_RRDR ([] : List Step)) = area ([] : List Step) + 14) := by decide

theorem law_path_RRRDD_RRDR_area_1_3_11 (xs : List Step) : area (path_RRRDD_RRDR xs) = area xs + rights xs + 3 * downs xs + 11 := by
  simp only [path_RRRDD_RRDR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_DDDDR_RRRD_area_1_1_4 (xs : List Step) : area (path_DDDDR_RRRD xs) = area xs + rights xs + downs xs + 4 := by
  simp only [path_DDDDR_RRRD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_DDDRD_RDDR_area_2_1_5 (xs : List Step) : area (path_DDDRD_RDDR xs) = area xs + 2 * rights xs + downs xs + 5 := by
  simp only [path_DDDRD_RDDR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RRRRR_DDDD_area_3_2_23 : ¬ (area (path_RRRRR_DDDD ([] : List Step)) = area ([] : List Step) + 3 * rights ([] : List Step) + 2 * downs ([] : List Step) + 23) := by decide

theorem law_path_RRRRR_DDDD_area_4_5_20 (xs : List Step) : area (path_RRRRR_DDDD xs) = area xs + 4 * rights xs + 5 * downs xs + 20 := by
  simp only [path_RRRRR_DDDD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

#print axioms empty_separates_the_alias
#print axioms packed_bound_six
#print axioms law_path_DD_RRDDDR_area_3_0_6
#print axioms law_path_DD_RRDDDR_area_4_3_3
#print axioms law_path_RR_DDRRDD_area_4_2_12
#print axioms law_path_RR_DRRDRR_area_2_2_6
#print axioms law_path_DR_DDDRRD_area_4_1_6
#print axioms law_path_DR_DRRDDD_area_4_1_10
#print axioms law_path_RR_DRDRRR_area_2_2_5
#print axioms law_path_RR_DDDDRD_area_5_2_11
#print axioms law_path_RD_DDDDDR_area_5_1_6
#print axioms law_path_RD_RDDRDD_area_4_1_11
#print axioms law_path_DD_DRDRDD_area_4_0_5
#print axioms law_path_DD_DRDRDD_area_5_3_2
#print axioms law_path_RD_RRDDRD_area_3_1_11
#print axioms law_path_RD_RRRDRD_area_2_1_10
#print axioms law_path_DD_DDRRRD_area_3_0_3
#print axioms law_path_DD_DDRRRD_area_4_3_0
#print axioms law_path_RR_RDRDRD_area_3_2_12
#print axioms law_path_RR_RDRDDD_area_4_2_15
#print axioms law_path_RDRDRD_DD_area_1_0_15
#print axioms law_path_RDRDRD_DD_area_2_3_12
#print axioms law_path_RRDDRR_RR_area_0_4_4
#print axioms law_path_RDRDRR_DD_area_1_1_14
#print axioms law_path_RDRDRR_DD_area_2_4_11
#print axioms law_path_DRRDRR_RD_area_0_1_10
#print axioms law_path_DRRDRR_RD_area_1_4_7
#print axioms law_path_RRRDDD_DD_area_1_0_18
#print axioms law_path_RRRDDD_DD_area_2_3_15
#print axioms law_path_DDRRRR_DD_area_1_1_11
#print axioms law_path_DDRRRR_DD_area_2_4_8
#print axioms law_path_RRDDDD_DR_area_1_2_10
#print axioms law_path_DDRDDD_RD_area_1_1_5
#print axioms law_path_RRRRDR_DD_area_1_2_17
#print axioms law_path_RRRRDR_DD_area_2_5_14
#print axioms law_path_RDRDDR_DD_area_1_0_14
#print axioms law_path_RDRDDR_DD_area_2_3_11
#print axioms law_path_DRRRRD_DR_area_0_1_11
#print axioms law_path_DRRRRD_DR_area_1_4_8
#print axioms law_path_RRRRDR_RR_area_0_5_4
#print axioms law_path_RRDDRD_RR_area_0_3_7
#print axioms law_path_RRDDRR_RD_area_0_1_12
#print axioms law_path_RRDDRR_RD_area_1_4_9
#print axioms law_path_DRDRDD_RD_area_1_2_8
#print axioms law_path_RRDRR_DDDRR_area_2_1_17
#print axioms law_path_RRDRR_DDDRR_area_3_4_14
#print axioms law_path_DDDRR_DDRDR_area_3_2_7
#print axioms law_path_RRDRR_RDRDD_area_2_1_22
#print axioms law_path_RRDRR_RDRDD_area_3_4_19
#print axioms law_path_RRDRD_DDDRR_area_2_0_17
#print axioms law_path_RRDRD_DDDRR_area_3_3_14
#print axioms law_path_DRDDR_DRDRD_area_3_2_11
#print axioms law_path_DRDDD_DDDRD_area_4_1_8
#print axioms law_path_RDDRD_RRRDR_area_1_2_9
#print axioms law_path_RRRRD_RDRDR_area_1_1_18
#print axioms law_path_RRRRD_RDRDR_area_2_4_15
#print axioms law_path_RRRDR_DRDDR_area_2_1_20
#print axioms law_path_RRRDR_DRDDR_area_3_4_17
#print axioms law_path_RRRRR_RDRRR_area_0_2_9
#print axioms law_path_RRRRR_RDRRR_area_1_5_6
#print axioms law_path_DRRRD_RDDRD_area_2_0_19
#print axioms law_path_DRRRD_RDDRD_area_3_3_16
#print axioms law_path_DRRRD_DRDDD_area_3_0_21
#print axioms law_path_DRRRD_DRDDD_area_4_3_18
#print axioms law_path_DRDDD_RRDDR_area_2_1_9
#print axioms law_path_DRDRD_RDDRD_area_3_2_13
#print axioms law_path_DDRDD_RDRRD_area_2_1_8
#print axioms law_path_RDRD_DDDDRR_area_4_2_11
#print axioms law_path_RRRD_RDRRRR_area_0_0_10
#print axioms law_path_RRRD_RDRRRR_area_1_3_7
#print axioms law_path_DDRD_DDRRDD_area_4_1_9
#print axioms law_path_DDDD_DDDDRD_area_5_0_1
#print axioms law_path_RRRD_RRDDRD_area_2_0_22
#print axioms law_path_RRRD_RRDDRD_area_3_3_19
#print axioms law_path_DRRD_RDRRDR_area_2_2_10
#print axioms law_path_RRRR_RDDRDR_area_2_1_19
#print axioms law_path_RRRR_RDDRDR_area_3_4_16
#print axioms law_path_RDDR_RDDRDD_area_4_2_16
#print axioms law_path_RDDR_DDRRDD_area_4_2_14
#print axioms law_path_RRDR_DRDDDD_area_4_0_24
#print axioms law_path_RRDR_DRDDDD_area_5_3_21
#print axioms law_path_RRDD_DDDRDR_area_4_2_13
#print axioms law_path_DDDD_RRDRDD_area_3_0_8
#print axioms law_path_DDDD_RRDRDD_area_4_3_5
#print axioms law_path_RRRR_RRDDDR_area_2_1_21
#print axioms law_path_RRRR_RRDDDR_area_3_4_18
#print axioms law_path_RDRR_RRRDRD_area_1_0_17
#print axioms law_path_RDRR_RRRDRD_area_2_3_14
#print axioms law_path_DRRD_RDRRRD_area_2_2_11
#print axioms law_path_RDD_RRRDRD_area_2_1_11
#print axioms law_path_RRD_RDRDRR_area_2_2_9
#print axioms law_path_DDD_RRDRRR_area_1_0_2
#print axioms law_path_RDD_RDDRRR_area_2_1_6
#print axioms law_path_DRD_DDRRDR_area_3_1_6
#print axioms law_path_DRR_DDDRRR_area_3_2_6
#print axioms law_path_DDRDDD_RRR_area_0_1_3
#print axioms law_path_RRRDDD_RDD_area_1_0_20
#print axioms law_path_RRRDDD_RDD_area_2_3_17
#print axioms law_path_RDRRDD_DRR_area_0_0_13
#print axioms law_path_RDRRDD_DRR_area_1_3_10
#print axioms law_path_RRRDRD_RDD_area_1_1_20
#print axioms law_path_RRRDRD_RDD_area_2_4_17
#print axioms law_path_DRRRRR_RDD_area_1_2_15
#print axioms law_path_DRRRRR_RDD_area_2_5_12
#print axioms law_path_DRRRRD_RDD_area_1_1_17
#print axioms law_path_DRRRRD_RDD_area_2_4_14
#print axioms law_path_RRDR_DRRRR_area_0_0_8
#print axioms law_path_RRDR_DRRRR_area_1_3_5
#print axioms law_path_DRRR_RRDDD_area_2_0_18
#print axioms law_path_DRRR_RRDDD_area_3_3_15
#print axioms law_path_DDRD_RDDRD_area_3_1_8
#print axioms law_path_DDDR_RDDRD_area_3_1_7
#print axioms law_path_RDDD_DDDDR_area_4_1_7
#print axioms law_path_DDDR_DDDDR_area_4_1_4
#print axioms law_path_DDRRR_DDRR_area_1_0_9
#print axioms law_path_DDRRR_DDRR_area_2_3_6
#print axioms law_path_RRDRD_RRRR_area_0_3_5
#print axioms law_path_RRRDD_RRDR_area_0_0_14
#print axioms law_path_RRRDD_RRDR_area_1_3_11
#print axioms law_path_DDDDR_RRRD_area_1_1_4
#print axioms law_path_DDDRD_RDDR_area_2_1_5
#print axioms law_path_RRRRR_DDDD_area_3_2_23
#print axioms law_path_RRRRR_DDDD_area_4_5_20
