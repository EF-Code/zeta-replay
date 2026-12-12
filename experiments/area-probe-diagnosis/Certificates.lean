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

def areaSignal (a b c rights downs : Nat) : Nat := a * rights + b * downs + c

theorem mixed_probes_alias :
    areaSignal 1 0 0 1 1 = areaSignal 0 1 0 1 1 ∧
    areaSignal 1 0 0 1 0 ≠ areaSignal 0 1 0 1 0 := by decide

theorem basis_identifies (a b c a' b' c' : Nat)
    (h0 : areaSignal a b c 0 0 = areaSignal a' b' c' 0 0)
    (hD : areaSignal a b c 0 1 = areaSignal a' b' c' 0 1)
    (hR : areaSignal a b c 1 0 = areaSignal a' b' c' 1 0) :
    a = a' ∧ b = b' ∧ c = c' := by
  simp only [areaSignal, Nat.mul_zero, Nat.mul_one, Nat.add_zero, Nat.zero_add] at *
  omega

theorem packed_identifies (a b c a' b' c' : Nat) (hb : b ≤ 4) (hb' : b' ≤ 4)
    (h0 : areaSignal a b c 0 0 = areaSignal a' b' c' 0 0)
    (hP : areaSignal a b c 5 1 = areaSignal a' b' c' 5 1) :
    a = a' ∧ b = b' ∧ c = c' := by
  simp only [areaSignal, Nat.mul_zero, Nat.mul_one, Nat.add_zero, Nat.zero_add] at *
  omega

theorem packed_outside_bound_alias :
    areaSignal 0 5 0 0 0 = areaSignal 1 0 0 0 0 ∧
    areaSignal 0 5 0 5 1 = areaSignal 1 0 0 5 1 ∧
    areaSignal 0 5 0 0 1 ≠ areaSignal 1 0 0 0 1 := by decide

def path_DDR_RDDR (xs : List Step) : List Step := down :: (down :: (right :: (((((xs ++ [right]) ++ [down]) ++ [down]) ++ [right]))))
def path_DD_R (xs : List Step) : List Step := down :: (down :: ((xs ++ [right])))
def path_DR_DRR (xs : List Step) : List Step := down :: (right :: ((((xs ++ [down]) ++ [right]) ++ [right])))
def path_RDDR_nil (xs : List Step) : List Step := right :: (down :: (down :: (right :: (xs))))
def path_RD_DD (xs : List Step) : List Step := right :: (down :: (((xs ++ [down]) ++ [down])))
def path_RRR_DDDR (xs : List Step) : List Step := right :: (right :: (right :: (((((xs ++ [down]) ++ [down]) ++ [down]) ++ [right]))))
def path_RR_DDR (xs : List Step) : List Step := right :: (right :: ((((xs ++ [down]) ++ [down]) ++ [right])))
def path_nil_RDRD (xs : List Step) : List Step := ((((xs ++ [right]) ++ [down]) ++ [right]) ++ [down])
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

theorem law_path_RRR_DDDR_rights_1_0_4 (xs : List Step) : rights (path_RRR_DDDR xs) = rights xs + 4 := by
  simp only [path_RRR_DDDR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RRR_DDDR_downs_0_1_3 (xs : List Step) : downs (path_RRR_DDDR xs) = downs xs + 3 := by
  simp only [path_RRR_DDDR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RRR_DDDR_area_2_1_12 : ¬ (area (path_RRR_DDDR ([] : List Step)) = area ([] : List Step) + 2 * rights ([] : List Step) + downs ([] : List Step) + 12) := by decide

theorem law_path_DDR_RDDR_rights_1_0_3 (xs : List Step) : rights (path_DDR_RDDR xs) = rights xs + 3 := by
  simp only [path_DDR_RDDR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_DDR_RDDR_downs_0_1_4 (xs : List Step) : downs (path_DDR_RDDR xs) = downs xs + 4 := by
  simp only [path_DDR_RDDR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_DDR_RDDR_area_1_0_6 : ¬ (area (path_DDR_RDDR ([] : List Step)) = area ([] : List Step) + rights ([] : List Step) + 6) := by decide

theorem law_path_RRR_DDDR_area_0_4_11 : ¬ (area (path_RRR_DDDR ([] : List Step)) = area ([] : List Step) + 4 * downs ([] : List Step) + 11) := by decide

theorem law_path_DDR_RDDR_area_0_4_3 : ¬ (area (path_DDR_RDDR ([] : List Step)) = area ([] : List Step) + 4 * downs ([] : List Step) + 3) := by decide

theorem law_path_RDDR_nil_area_0_2_2 (xs : List Step) : area (path_RDDR_nil xs) = area xs + 2 * downs xs + 2 := by
  simp only [path_RDDR_nil, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_nil_RDRD_area_3_3_0 : ¬ (area (path_nil_RDRD ([] : List Step)) = area ([] : List Step) + 3 * rights ([] : List Step) + 3 * downs ([] : List Step)) := by decide

theorem law_path_RD_DD_area_2_1_3 (xs : List Step) : area (path_RD_DD xs) = area xs + 2 * rights xs + downs xs + 3 := by
  simp only [path_RD_DD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_DR_DRR_area_1_1_1 (xs : List Step) : area (path_DR_DRR xs) = area xs + rights xs + downs xs + 1 := by
  simp only [path_DR_DRR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RR_DDR_area_2_2_4 (xs : List Step) : area (path_RR_DDR xs) = area xs + 2 * rights xs + 2 * downs xs + 4 := by
  simp only [path_RR_DDR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_nil_RDRD_area_2_0_3 (xs : List Step) : area (path_nil_RDRD xs) = area xs + 2 * rights xs + 3 := by
  simp only [path_nil_RDRD, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RD_DD_area_3_4_0 : ¬ (area (path_RD_DD ([] : List Step)) = area ([] : List Step) + 3 * rights ([] : List Step) + 4 * downs ([] : List Step)) := by decide

theorem law_path_RRR_DDDR_area_2_0_12 : ¬ (area (path_RRR_DDDR ([] : List Step)) = area ([] : List Step) + 2 * rights ([] : List Step) + 12) := by decide

theorem law_path_DDR_RDDR_area_2_1_4 (xs : List Step) : area (path_DDR_RDDR xs) = area xs + 2 * rights xs + downs xs + 4 := by
  simp only [path_DDR_RDDR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_RRR_DDDR_area_3_3_9 (xs : List Step) : area (path_RRR_DDDR xs) = area xs + 3 * rights xs + 3 * downs xs + 9 := by
  simp only [path_RRR_DDDR, rights, downs, area, rights_append_step, downs_append_step, area_append_step] <;> omega

theorem law_path_DDR_RDDR_area_3_4_1 : ¬ (area (path_DDR_RDDR ([] : List Step)) = area ([] : List Step) + 3 * rights ([] : List Step) + 4 * downs ([] : List Step) + 1) := by decide

#print axioms mixed_probes_alias
#print axioms basis_identifies
#print axioms packed_identifies
#print axioms packed_outside_bound_alias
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
#print axioms law_path_RRR_DDDR_rights_1_0_4
#print axioms law_path_RRR_DDDR_downs_0_1_3
#print axioms law_path_RRR_DDDR_area_2_1_12
#print axioms law_path_DDR_RDDR_rights_1_0_3
#print axioms law_path_DDR_RDDR_downs_0_1_4
#print axioms law_path_DDR_RDDR_area_1_0_6
#print axioms law_path_RRR_DDDR_area_0_4_11
#print axioms law_path_DDR_RDDR_area_0_4_3
#print axioms law_path_RDDR_nil_area_0_2_2
#print axioms law_path_nil_RDRD_area_3_3_0
#print axioms law_path_RD_DD_area_2_1_3
#print axioms law_path_DR_DRR_area_1_1_1
#print axioms law_path_RR_DDR_area_2_2_4
#print axioms law_path_nil_RDRD_area_2_0_3
#print axioms law_path_RD_DD_area_3_4_0
#print axioms law_path_RRR_DDDR_area_2_0_12
#print axioms law_path_DDR_RDDR_area_2_1_4
#print axioms law_path_RRR_DDDR_area_3_3_9
#print axioms law_path_DDR_RDDR_area_3_4_1
