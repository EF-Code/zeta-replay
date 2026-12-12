
import Lean
set_option linter.unusedSimpArgs false

def costPairs : Nat → Nat
  | 0 => 0
  | n + 1 => costPairs n + n

-- Scan the indices 0 through n-1; add one for each odd index.
def oddCount : Nat → Nat
  | 0 => 0
  | n + 1 => oddCount n + n % 2

def oddWeight : Nat → Nat
  | 0 => 0
  | n + 1 => oddWeight n + n * (n % 2)

def evenWeight : Nat → Nat
  | 0 => 0
  | n + 1 => evenWeight n + n * (1 - n % 2)

def plainCharge : Nat → Nat
  | 0 => 0
  | n + 1 => plainCharge n + 2 * n + 3

def thirdFee (n : Nat) : Nat := n * n + n / 3

-- Extended fixtures; interpreted after the already-published parity context.
def tripleScan : Nat → Nat
  | 0 => 0
  | n + 1 => tripleScan n + (if n % 3 = 2 then n + 1 else 0)

def quarterFee (n : Nat) : Nat := n * n + 3 * (n / 4)

def seventhFee (n : Nat) : Nat := n * n + n / 7


theorem residue_square_in_newton_basis (k : Nat) : k * k = k + 2 * costPairs k := by
  induction k with
  | zero => decide
  | succ k ih =>
    simp only [costPairs, Nat.succ_mul, Nat.mul_succ, Nat.mul_add, Nat.add_mul] at ih ⊢ <;> omega

theorem residue_scaled_square (m k : Nat) :
    (m * k) * (m * k) = m * m * (k + 2 * costPairs k) := by
  calc
    _ = m * m * (k * k) := by ac_rfl
    _ = _ := by rw [residue_square_in_newton_basis k]

theorem incremental_plainCharge_law (n : Nat) : plainCharge n = 3 * n + 2 * (costPairs n) := by
  induction n with
  | zero => decide
  | succ n ih => simp only [plainCharge, costPairs, Nat.add_zero, Nat.zero_add, Nat.mul_zero, Nat.mul_one, Nat.zero_mul, Nat.one_mul, Nat.sub_self, Nat.sub_zero, Nat.mul_succ, true_and, and_true] at ih ⊢ <;> omega

theorem incremental_oddCount_period_1_refuted : ¬ (oddCount 3 = ((costPairs 3))) := by decide

theorem incremental_oddCount_law_paired (k : Nat) :
    oddCount (2 * k) = k ∧ oddCount (2 * k + 1) = k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rcases ih with ⟨he, ho⟩
    have h0 : (2 * k) % 2 = 0 := by omega
    have h1 : (2 * k + 1) % 2 = 1 := by omega
    have h2 : ((2 * k + 1) + 1) % 2 = 0 := by omega
    have se : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [se]
    simp only [oddCount, he, ho, h0, h1, h2, costPairs, Nat.add_zero, Nat.zero_add, Nat.mul_zero, Nat.mul_one, Nat.zero_mul, Nat.one_mul, Nat.sub_self, Nat.sub_zero, Nat.mul_succ, true_and, and_true] <;> omega

theorem incremental_oddCount_law (n : Nat) : oddCount n = (n / 2) := by
  have hm : n % 2 < 2 := Nat.mod_lt n (by decide)
  by_cases h : n % 2 = 0
  · have he : n = 2 * (n / 2) := by omega
    simpa only [ite_eq_left h] using (congrArg oddCount he).trans (incremental_oddCount_law_paired (n / 2)).1
  · have ho : n = 2 * (n / 2) + 1 := by omega
    simpa only [ite_eq_right h] using (congrArg oddCount ho).trans (incremental_oddCount_law_paired (n / 2)).2

theorem incremental_thirdFee_period_1_refuted : ¬ (thirdFee 3 = (3 + 2 * (costPairs 3))) := by decide

theorem incremental_thirdFee_period_2_refuted : ¬ (thirdFee 6 = (if 6 % 2 = 0 then 4 * (6 / 2) + 9 * (costPairs (6 / 2)) else 1 + 9 * (6 / 2) + 7 * (costPairs (6 / 2)))) := by decide

theorem incremental_thirdFee_law_residue (k : Nat) : thirdFee (3 * k) = 10 * k + 18 * (costPairs k) ∧ thirdFee (3 * k + 1) = 1 + 16 * k + 18 * (costPairs k) ∧ thirdFee (3 * k + 2) = 4 + 22 * k + 18 * (costPairs k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rcases ih with ⟨ih_0, ih_1, ih_2⟩
    have square : (3 * k) * (3 * k) = 3 * 3 * (k + 2 * costPairs k) := residue_scaled_square 3 k
    have ite_yes (u v : Nat) : (if True then u else v) = u := rfl
    have ite_no (u v : Nat) : (if False then u else v) = v := rfl
    have mod_0 : (3 * k) % 3 = 0 := by omega
    have div_0 : (3 * k) / 3 = k + 0 := by omega
    have mod_1 : (3 * k + 1) % 3 = 1 := by omega
    have div_1 : (3 * k + 1) / 3 = k + 0 := by omega
    have mod_2 : (3 * k + 2) % 3 = 2 := by omega
    have div_2 : (3 * k + 2) / 3 = k + 0 := by omega
    have mod_3 : (3 * k + 3) % 3 = 0 := by omega
    have div_3 : (3 * k + 3) / 3 = k + 1 := by omega
    have mod_4 : (3 * k + 4) % 3 = 1 := by omega
    have div_4 : (3 * k + 4) / 3 = k + 1 := by omega
    have mod_5 : (3 * k + 5) % 3 = 2 := by omega
    have div_5 : (3 * k + 5) / 3 = k + 1 := by omega
    have ite_0_0 (u v : Nat) : (if (0 : Nat) = 0 then u else v) = u := ite_eq_left (by decide)
    have ite_0_1 (u v : Nat) : (if (0 : Nat) = 1 then u else v) = v := ite_eq_right (by decide)
    have ite_0_2 (u v : Nat) : (if (0 : Nat) = 2 then u else v) = v := ite_eq_right (by decide)
    have ite_1_0 (u v : Nat) : (if (1 : Nat) = 0 then u else v) = v := ite_eq_right (by decide)
    have ite_1_1 (u v : Nat) : (if (1 : Nat) = 1 then u else v) = u := ite_eq_left (by decide)
    have ite_1_2 (u v : Nat) : (if (1 : Nat) = 2 then u else v) = v := ite_eq_right (by decide)
    have ite_2_0 (u v : Nat) : (if (2 : Nat) = 0 then u else v) = v := ite_eq_right (by decide)
    have ite_2_1 (u v : Nat) : (if (2 : Nat) = 1 then u else v) = v := ite_eq_right (by decide)
    have ite_2_2 (u v : Nat) : (if (2 : Nat) = 2 then u else v) = u := ite_eq_left (by decide)
    rw [show 3 * (k + 1) = 3 * k + 3 by omega]
    simp only [thirdFee, ih_0, ih_1, ih_2, square, ite_yes, ite_no, mod_0, div_0, mod_1, div_1, mod_2, div_2, mod_3, div_3, mod_4, div_4, mod_5, div_5, ite_0_0, ite_0_1, ite_0_2, ite_1_0, ite_1_1, ite_1_2, ite_2_0, ite_2_1, ite_2_2, costPairs, Nat.add_zero, Nat.zero_add, Nat.mul_zero, Nat.mul_one, Nat.zero_mul, Nat.one_mul, Nat.sub_self, Nat.sub_zero, Nat.mul_succ, true_and, and_true, Nat.add_assoc, Nat.mul_add, Nat.add_mul] <;> omega

theorem incremental_thirdFee_law (n : Nat) : thirdFee n = if n % 3 = 0 then 10 * (n / 3) + 18 * (costPairs (n / 3)) else if n % 3 = 1 then 1 + 16 * (n / 3) + 18 * (costPairs (n / 3)) else 4 + 22 * (n / 3) + 18 * (costPairs (n / 3)) := by
  have hm : n % 3 < 3 := Nat.mod_lt n (by decide)
  have hr : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hr with h | h | h
  · have hn : n = 3 * (n / 3) + 0 := by omega
    simpa [h] using (congrArg thirdFee hn).trans (incremental_thirdFee_law_residue (n / 3)).1
  · have hn : n = 3 * (n / 3) + 1 := by omega
    simpa [h] using (congrArg thirdFee hn).trans (incremental_thirdFee_law_residue (n / 3)).2.1
  · have hn : n = 3 * (n / 3) + 2 := by omega
    simpa [h] using (congrArg thirdFee hn).trans (incremental_thirdFee_law_residue (n / 3)).2.2

theorem incremental_tripleScan_period_1_refuted : ¬ (tripleScan 3 = (0)) := by decide

theorem incremental_tripleScan_law_residue (k : Nat) : tripleScan (3 * k) = 3 * k + 3 * (costPairs k) ∧ tripleScan (3 * k + 1) = 3 * k + 3 * (costPairs k) ∧ tripleScan (3 * k + 2) = 3 * k + 3 * (costPairs k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rcases ih with ⟨ih_0, ih_1, ih_2⟩
    have square : (3 * k) * (3 * k) = 3 * 3 * (k + 2 * costPairs k) := residue_scaled_square 3 k
    have ite_yes (u v : Nat) : (if True then u else v) = u := rfl
    have ite_no (u v : Nat) : (if False then u else v) = v := rfl
    have mod_0 : (3 * k) % 3 = 0 := by omega
    have div_0 : (3 * k) / 3 = k + 0 := by omega
    have mod_1 : (3 * k + 1) % 3 = 1 := by omega
    have div_1 : (3 * k + 1) / 3 = k + 0 := by omega
    have mod_2 : (3 * k + 2) % 3 = 2 := by omega
    have div_2 : (3 * k + 2) / 3 = k + 0 := by omega
    have mod_3 : (3 * k + 3) % 3 = 0 := by omega
    have div_3 : (3 * k + 3) / 3 = k + 1 := by omega
    have mod_4 : (3 * k + 4) % 3 = 1 := by omega
    have div_4 : (3 * k + 4) / 3 = k + 1 := by omega
    have mod_5 : (3 * k + 5) % 3 = 2 := by omega
    have div_5 : (3 * k + 5) / 3 = k + 1 := by omega
    have ite_0_0 (u v : Nat) : (if (0 : Nat) = 0 then u else v) = u := ite_eq_left (by decide)
    have ite_0_1 (u v : Nat) : (if (0 : Nat) = 1 then u else v) = v := ite_eq_right (by decide)
    have ite_0_2 (u v : Nat) : (if (0 : Nat) = 2 then u else v) = v := ite_eq_right (by decide)
    have ite_1_0 (u v : Nat) : (if (1 : Nat) = 0 then u else v) = v := ite_eq_right (by decide)
    have ite_1_1 (u v : Nat) : (if (1 : Nat) = 1 then u else v) = u := ite_eq_left (by decide)
    have ite_1_2 (u v : Nat) : (if (1 : Nat) = 2 then u else v) = v := ite_eq_right (by decide)
    have ite_2_0 (u v : Nat) : (if (2 : Nat) = 0 then u else v) = v := ite_eq_right (by decide)
    have ite_2_1 (u v : Nat) : (if (2 : Nat) = 1 then u else v) = v := ite_eq_right (by decide)
    have ite_2_2 (u v : Nat) : (if (2 : Nat) = 2 then u else v) = u := ite_eq_left (by decide)
    rw [show 3 * (k + 1) = 3 * k + 3 by omega]
    simp only [tripleScan, ih_0, ih_1, ih_2, square, ite_yes, ite_no, mod_0, div_0, mod_1, div_1, mod_2, div_2, mod_3, div_3, mod_4, div_4, mod_5, div_5, ite_0_0, ite_0_1, ite_0_2, ite_1_0, ite_1_1, ite_1_2, ite_2_0, ite_2_1, ite_2_2, costPairs, Nat.add_zero, Nat.zero_add, Nat.mul_zero, Nat.mul_one, Nat.zero_mul, Nat.one_mul, Nat.sub_self, Nat.sub_zero, Nat.mul_succ, true_and, and_true, Nat.add_assoc, Nat.mul_add, Nat.add_mul] <;> omega

theorem incremental_tripleScan_law (n : Nat) : tripleScan n = 3 * (n / 3) + 3 * (costPairs (n / 3)) := by
  have hm : n % 3 < 3 := Nat.mod_lt n (by decide)
  have hr : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hr with h | h | h
  · have hn : n = 3 * (n / 3) + 0 := by omega
    simpa [h] using (congrArg tripleScan hn).trans (incremental_tripleScan_law_residue (n / 3)).1
  · have hn : n = 3 * (n / 3) + 1 := by omega
    simpa [h] using (congrArg tripleScan hn).trans (incremental_tripleScan_law_residue (n / 3)).2.1
  · have hn : n = 3 * (n / 3) + 2 := by omega
    simpa [h] using (congrArg tripleScan hn).trans (incremental_tripleScan_law_residue (n / 3)).2.2

theorem incremental_quarterFee_period_1_refuted : ¬ (quarterFee 4 = (4 + 2 * (costPairs 4))) := by decide

theorem incremental_quarterFee_period_2_refuted : ¬ (quarterFee 6 = (if 6 % 2 = 0 then 4 * (6 / 2) + 11 * (costPairs (6 / 2)) else 1 + 8 * (6 / 2) + 11 * (costPairs (6 / 2)))) := by decide

theorem incremental_quarterFee_period_3_refuted : ¬ (quarterFee 9 = (if 9 % 3 = 0 then 9 * (9 / 3) + 21 * (costPairs (9 / 3)) else if 9 % 3 = 1 then 1 + 18 * (9 / 3) + 15 * (costPairs (9 / 3)) else 4 + 24 * (9 / 3) + 18 * (costPairs (9 / 3)))) := by decide

theorem incremental_quarterFee_law_residue (k : Nat) : quarterFee (4 * k) = 19 * k + 32 * (costPairs k) ∧ quarterFee (4 * k + 1) = 1 + 27 * k + 32 * (costPairs k) ∧ quarterFee (4 * k + 2) = 4 + 35 * k + 32 * (costPairs k) ∧ quarterFee (4 * k + 3) = 9 + 43 * k + 32 * (costPairs k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rcases ih with ⟨ih_0, ih_1, ih_2, ih_3⟩
    have square : (4 * k) * (4 * k) = 4 * 4 * (k + 2 * costPairs k) := residue_scaled_square 4 k
    have ite_yes (u v : Nat) : (if True then u else v) = u := rfl
    have ite_no (u v : Nat) : (if False then u else v) = v := rfl
    have mod_0 : (4 * k) % 4 = 0 := by omega
    have div_0 : (4 * k) / 4 = k + 0 := by omega
    have mod_1 : (4 * k + 1) % 4 = 1 := by omega
    have div_1 : (4 * k + 1) / 4 = k + 0 := by omega
    have mod_2 : (4 * k + 2) % 4 = 2 := by omega
    have div_2 : (4 * k + 2) / 4 = k + 0 := by omega
    have mod_3 : (4 * k + 3) % 4 = 3 := by omega
    have div_3 : (4 * k + 3) / 4 = k + 0 := by omega
    have mod_4 : (4 * k + 4) % 4 = 0 := by omega
    have div_4 : (4 * k + 4) / 4 = k + 1 := by omega
    have mod_5 : (4 * k + 5) % 4 = 1 := by omega
    have div_5 : (4 * k + 5) / 4 = k + 1 := by omega
    have mod_6 : (4 * k + 6) % 4 = 2 := by omega
    have div_6 : (4 * k + 6) / 4 = k + 1 := by omega
    have mod_7 : (4 * k + 7) % 4 = 3 := by omega
    have div_7 : (4 * k + 7) / 4 = k + 1 := by omega
    have ite_0_0 (u v : Nat) : (if (0 : Nat) = 0 then u else v) = u := ite_eq_left (by decide)
    have ite_0_1 (u v : Nat) : (if (0 : Nat) = 1 then u else v) = v := ite_eq_right (by decide)
    have ite_0_2 (u v : Nat) : (if (0 : Nat) = 2 then u else v) = v := ite_eq_right (by decide)
    have ite_0_3 (u v : Nat) : (if (0 : Nat) = 3 then u else v) = v := ite_eq_right (by decide)
    have ite_1_0 (u v : Nat) : (if (1 : Nat) = 0 then u else v) = v := ite_eq_right (by decide)
    have ite_1_1 (u v : Nat) : (if (1 : Nat) = 1 then u else v) = u := ite_eq_left (by decide)
    have ite_1_2 (u v : Nat) : (if (1 : Nat) = 2 then u else v) = v := ite_eq_right (by decide)
    have ite_1_3 (u v : Nat) : (if (1 : Nat) = 3 then u else v) = v := ite_eq_right (by decide)
    have ite_2_0 (u v : Nat) : (if (2 : Nat) = 0 then u else v) = v := ite_eq_right (by decide)
    have ite_2_1 (u v : Nat) : (if (2 : Nat) = 1 then u else v) = v := ite_eq_right (by decide)
    have ite_2_2 (u v : Nat) : (if (2 : Nat) = 2 then u else v) = u := ite_eq_left (by decide)
    have ite_2_3 (u v : Nat) : (if (2 : Nat) = 3 then u else v) = v := ite_eq_right (by decide)
    have ite_3_0 (u v : Nat) : (if (3 : Nat) = 0 then u else v) = v := ite_eq_right (by decide)
    have ite_3_1 (u v : Nat) : (if (3 : Nat) = 1 then u else v) = v := ite_eq_right (by decide)
    have ite_3_2 (u v : Nat) : (if (3 : Nat) = 2 then u else v) = v := ite_eq_right (by decide)
    have ite_3_3 (u v : Nat) : (if (3 : Nat) = 3 then u else v) = u := ite_eq_left (by decide)
    rw [show 4 * (k + 1) = 4 * k + 4 by omega]
    simp only [quarterFee, ih_0, ih_1, ih_2, ih_3, square, ite_yes, ite_no, mod_0, div_0, mod_1, div_1, mod_2, div_2, mod_3, div_3, mod_4, div_4, mod_5, div_5, mod_6, div_6, mod_7, div_7, ite_0_0, ite_0_1, ite_0_2, ite_0_3, ite_1_0, ite_1_1, ite_1_2, ite_1_3, ite_2_0, ite_2_1, ite_2_2, ite_2_3, ite_3_0, ite_3_1, ite_3_2, ite_3_3, costPairs, Nat.add_zero, Nat.zero_add, Nat.mul_zero, Nat.mul_one, Nat.zero_mul, Nat.one_mul, Nat.sub_self, Nat.sub_zero, Nat.mul_succ, true_and, and_true, Nat.add_assoc, Nat.mul_add, Nat.add_mul] <;> omega

theorem incremental_quarterFee_law (n : Nat) : quarterFee n = if n % 4 = 0 then 19 * (n / 4) + 32 * (costPairs (n / 4)) else if n % 4 = 1 then 1 + 27 * (n / 4) + 32 * (costPairs (n / 4)) else if n % 4 = 2 then 4 + 35 * (n / 4) + 32 * (costPairs (n / 4)) else 9 + 43 * (n / 4) + 32 * (costPairs (n / 4)) := by
  have hm : n % 4 < 4 := Nat.mod_lt n (by decide)
  have hr : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hr with h | h | h | h
  · have hn : n = 4 * (n / 4) + 0 := by omega
    simpa [h] using (congrArg quarterFee hn).trans (incremental_quarterFee_law_residue (n / 4)).1
  · have hn : n = 4 * (n / 4) + 1 := by omega
    simpa [h] using (congrArg quarterFee hn).trans (incremental_quarterFee_law_residue (n / 4)).2.1
  · have hn : n = 4 * (n / 4) + 2 := by omega
    simpa [h] using (congrArg quarterFee hn).trans (incremental_quarterFee_law_residue (n / 4)).2.2.1
  · have hn : n = 4 * (n / 4) + 3 := by omega
    simpa [h] using (congrArg quarterFee hn).trans (incremental_quarterFee_law_residue (n / 4)).2.2.2

theorem incremental_seventhFee_period_1_refuted : ¬ (seventhFee 11 = (11 + 2 * (costPairs 11))) := by decide

theorem incremental_seventhFee_period_2_refuted : ¬ (seventhFee 7 = (if 7 % 2 = 0 then 4 * (7 / 2) + 8 * (costPairs (7 / 2)) else 1 + 8 * (7 / 2) + 8 * (costPairs (7 / 2)))) := by decide

theorem incremental_seventhFee_period_3_refuted : ¬ (seventhFee 9 = (if 9 % 3 = 0 then 9 * (9 / 3) + 18 * (costPairs (9 / 3)) else if 9 % 3 = 1 then 1 + 15 * (9 / 3) + 19 * (costPairs (9 / 3)) else 4 + 21 * (9 / 3) + 19 * (costPairs (9 / 3)))) := by decide

theorem incremental_seventhFee_period_4_refuted : ¬ (seventhFee 12 = (if 12 % 4 = 0 then 16 * (12 / 4) + 33 * (costPairs (12 / 4)) else if 12 % 4 = 1 then 1 + 24 * (12 / 4) + 33 * (costPairs (12 / 4)) else if 12 % 4 = 2 then 4 + 32 * (12 / 4) + 33 * (costPairs (12 / 4)) else 9 + 41 * (12 / 4) + 31 * (costPairs (12 / 4)))) := by decide

theorem wide_plainCharge_law (n : Nat) : plainCharge n = 3 * n + 2 * (costPairs n) := by
  induction n with
  | zero => decide
  | succ n ih => simp only [plainCharge, costPairs, Nat.add_zero, Nat.zero_add, Nat.mul_zero, Nat.mul_one, Nat.zero_mul, Nat.one_mul, Nat.sub_self, Nat.sub_zero, Nat.mul_succ, true_and, and_true] at ih ⊢ <;> omega

theorem wide_oddCount_period_1_refuted : ¬ (oddCount 3 = ((costPairs 3))) := by decide

theorem wide_oddCount_law_paired (k : Nat) :
    oddCount (2 * k) = k ∧ oddCount (2 * k + 1) = k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rcases ih with ⟨he, ho⟩
    have h0 : (2 * k) % 2 = 0 := by omega
    have h1 : (2 * k + 1) % 2 = 1 := by omega
    have h2 : ((2 * k + 1) + 1) % 2 = 0 := by omega
    have se : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [se]
    simp only [oddCount, he, ho, h0, h1, h2, costPairs, Nat.add_zero, Nat.zero_add, Nat.mul_zero, Nat.mul_one, Nat.zero_mul, Nat.one_mul, Nat.sub_self, Nat.sub_zero, Nat.mul_succ, true_and, and_true] <;> omega

theorem wide_oddCount_law (n : Nat) : oddCount n = (n / 2) := by
  have hm : n % 2 < 2 := Nat.mod_lt n (by decide)
  by_cases h : n % 2 = 0
  · have he : n = 2 * (n / 2) := by omega
    simpa only [ite_eq_left h] using (congrArg oddCount he).trans (wide_oddCount_law_paired (n / 2)).1
  · have ho : n = 2 * (n / 2) + 1 := by omega
    simpa only [ite_eq_right h] using (congrArg oddCount ho).trans (wide_oddCount_law_paired (n / 2)).2

theorem wide_thirdFee_period_1_refuted : ¬ (thirdFee 3 = (3 + 2 * (costPairs 3))) := by decide

theorem wide_thirdFee_period_2_refuted : ¬ (thirdFee 6 = (if 6 % 2 = 0 then 4 * (6 / 2) + 9 * (costPairs (6 / 2)) else 1 + 9 * (6 / 2) + 7 * (costPairs (6 / 2)))) := by decide

theorem wide_thirdFee_law_residue (k : Nat) : thirdFee (3 * k) = 10 * k + 18 * (costPairs k) ∧ thirdFee (3 * k + 1) = 1 + 16 * k + 18 * (costPairs k) ∧ thirdFee (3 * k + 2) = 4 + 22 * k + 18 * (costPairs k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rcases ih with ⟨ih_0, ih_1, ih_2⟩
    have square : (3 * k) * (3 * k) = 3 * 3 * (k + 2 * costPairs k) := residue_scaled_square 3 k
    have ite_yes (u v : Nat) : (if True then u else v) = u := rfl
    have ite_no (u v : Nat) : (if False then u else v) = v := rfl
    have mod_0 : (3 * k) % 3 = 0 := by omega
    have div_0 : (3 * k) / 3 = k + 0 := by omega
    have mod_1 : (3 * k + 1) % 3 = 1 := by omega
    have div_1 : (3 * k + 1) / 3 = k + 0 := by omega
    have mod_2 : (3 * k + 2) % 3 = 2 := by omega
    have div_2 : (3 * k + 2) / 3 = k + 0 := by omega
    have mod_3 : (3 * k + 3) % 3 = 0 := by omega
    have div_3 : (3 * k + 3) / 3 = k + 1 := by omega
    have mod_4 : (3 * k + 4) % 3 = 1 := by omega
    have div_4 : (3 * k + 4) / 3 = k + 1 := by omega
    have mod_5 : (3 * k + 5) % 3 = 2 := by omega
    have div_5 : (3 * k + 5) / 3 = k + 1 := by omega
    have ite_0_0 (u v : Nat) : (if (0 : Nat) = 0 then u else v) = u := ite_eq_left (by decide)
    have ite_0_1 (u v : Nat) : (if (0 : Nat) = 1 then u else v) = v := ite_eq_right (by decide)
    have ite_0_2 (u v : Nat) : (if (0 : Nat) = 2 then u else v) = v := ite_eq_right (by decide)
    have ite_1_0 (u v : Nat) : (if (1 : Nat) = 0 then u else v) = v := ite_eq_right (by decide)
    have ite_1_1 (u v : Nat) : (if (1 : Nat) = 1 then u else v) = u := ite_eq_left (by decide)
    have ite_1_2 (u v : Nat) : (if (1 : Nat) = 2 then u else v) = v := ite_eq_right (by decide)
    have ite_2_0 (u v : Nat) : (if (2 : Nat) = 0 then u else v) = v := ite_eq_right (by decide)
    have ite_2_1 (u v : Nat) : (if (2 : Nat) = 1 then u else v) = v := ite_eq_right (by decide)
    have ite_2_2 (u v : Nat) : (if (2 : Nat) = 2 then u else v) = u := ite_eq_left (by decide)
    rw [show 3 * (k + 1) = 3 * k + 3 by omega]
    simp only [thirdFee, ih_0, ih_1, ih_2, square, ite_yes, ite_no, mod_0, div_0, mod_1, div_1, mod_2, div_2, mod_3, div_3, mod_4, div_4, mod_5, div_5, ite_0_0, ite_0_1, ite_0_2, ite_1_0, ite_1_1, ite_1_2, ite_2_0, ite_2_1, ite_2_2, costPairs, Nat.add_zero, Nat.zero_add, Nat.mul_zero, Nat.mul_one, Nat.zero_mul, Nat.one_mul, Nat.sub_self, Nat.sub_zero, Nat.mul_succ, true_and, and_true, Nat.add_assoc, Nat.mul_add, Nat.add_mul] <;> omega

theorem wide_thirdFee_law (n : Nat) : thirdFee n = if n % 3 = 0 then 10 * (n / 3) + 18 * (costPairs (n / 3)) else if n % 3 = 1 then 1 + 16 * (n / 3) + 18 * (costPairs (n / 3)) else 4 + 22 * (n / 3) + 18 * (costPairs (n / 3)) := by
  have hm : n % 3 < 3 := Nat.mod_lt n (by decide)
  have hr : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hr with h | h | h
  · have hn : n = 3 * (n / 3) + 0 := by omega
    simpa [h] using (congrArg thirdFee hn).trans (wide_thirdFee_law_residue (n / 3)).1
  · have hn : n = 3 * (n / 3) + 1 := by omega
    simpa [h] using (congrArg thirdFee hn).trans (wide_thirdFee_law_residue (n / 3)).2.1
  · have hn : n = 3 * (n / 3) + 2 := by omega
    simpa [h] using (congrArg thirdFee hn).trans (wide_thirdFee_law_residue (n / 3)).2.2

theorem wide_tripleScan_period_1_refuted : ¬ (tripleScan 3 = (0)) := by decide

theorem wide_tripleScan_law_residue (k : Nat) : tripleScan (3 * k) = 3 * k + 3 * (costPairs k) ∧ tripleScan (3 * k + 1) = 3 * k + 3 * (costPairs k) ∧ tripleScan (3 * k + 2) = 3 * k + 3 * (costPairs k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rcases ih with ⟨ih_0, ih_1, ih_2⟩
    have square : (3 * k) * (3 * k) = 3 * 3 * (k + 2 * costPairs k) := residue_scaled_square 3 k
    have ite_yes (u v : Nat) : (if True then u else v) = u := rfl
    have ite_no (u v : Nat) : (if False then u else v) = v := rfl
    have mod_0 : (3 * k) % 3 = 0 := by omega
    have div_0 : (3 * k) / 3 = k + 0 := by omega
    have mod_1 : (3 * k + 1) % 3 = 1 := by omega
    have div_1 : (3 * k + 1) / 3 = k + 0 := by omega
    have mod_2 : (3 * k + 2) % 3 = 2 := by omega
    have div_2 : (3 * k + 2) / 3 = k + 0 := by omega
    have mod_3 : (3 * k + 3) % 3 = 0 := by omega
    have div_3 : (3 * k + 3) / 3 = k + 1 := by omega
    have mod_4 : (3 * k + 4) % 3 = 1 := by omega
    have div_4 : (3 * k + 4) / 3 = k + 1 := by omega
    have mod_5 : (3 * k + 5) % 3 = 2 := by omega
    have div_5 : (3 * k + 5) / 3 = k + 1 := by omega
    have ite_0_0 (u v : Nat) : (if (0 : Nat) = 0 then u else v) = u := ite_eq_left (by decide)
    have ite_0_1 (u v : Nat) : (if (0 : Nat) = 1 then u else v) = v := ite_eq_right (by decide)
    have ite_0_2 (u v : Nat) : (if (0 : Nat) = 2 then u else v) = v := ite_eq_right (by decide)
    have ite_1_0 (u v : Nat) : (if (1 : Nat) = 0 then u else v) = v := ite_eq_right (by decide)
    have ite_1_1 (u v : Nat) : (if (1 : Nat) = 1 then u else v) = u := ite_eq_left (by decide)
    have ite_1_2 (u v : Nat) : (if (1 : Nat) = 2 then u else v) = v := ite_eq_right (by decide)
    have ite_2_0 (u v : Nat) : (if (2 : Nat) = 0 then u else v) = v := ite_eq_right (by decide)
    have ite_2_1 (u v : Nat) : (if (2 : Nat) = 1 then u else v) = v := ite_eq_right (by decide)
    have ite_2_2 (u v : Nat) : (if (2 : Nat) = 2 then u else v) = u := ite_eq_left (by decide)
    rw [show 3 * (k + 1) = 3 * k + 3 by omega]
    simp only [tripleScan, ih_0, ih_1, ih_2, square, ite_yes, ite_no, mod_0, div_0, mod_1, div_1, mod_2, div_2, mod_3, div_3, mod_4, div_4, mod_5, div_5, ite_0_0, ite_0_1, ite_0_2, ite_1_0, ite_1_1, ite_1_2, ite_2_0, ite_2_1, ite_2_2, costPairs, Nat.add_zero, Nat.zero_add, Nat.mul_zero, Nat.mul_one, Nat.zero_mul, Nat.one_mul, Nat.sub_self, Nat.sub_zero, Nat.mul_succ, true_and, and_true, Nat.add_assoc, Nat.mul_add, Nat.add_mul] <;> omega

theorem wide_tripleScan_law (n : Nat) : tripleScan n = 3 * (n / 3) + 3 * (costPairs (n / 3)) := by
  have hm : n % 3 < 3 := Nat.mod_lt n (by decide)
  have hr : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hr with h | h | h
  · have hn : n = 3 * (n / 3) + 0 := by omega
    simpa [h] using (congrArg tripleScan hn).trans (wide_tripleScan_law_residue (n / 3)).1
  · have hn : n = 3 * (n / 3) + 1 := by omega
    simpa [h] using (congrArg tripleScan hn).trans (wide_tripleScan_law_residue (n / 3)).2.1
  · have hn : n = 3 * (n / 3) + 2 := by omega
    simpa [h] using (congrArg tripleScan hn).trans (wide_tripleScan_law_residue (n / 3)).2.2

theorem wide_quarterFee_period_1_refuted : ¬ (quarterFee 4 = (4 + 2 * (costPairs 4))) := by decide

theorem wide_quarterFee_period_2_refuted : ¬ (quarterFee 6 = (if 6 % 2 = 0 then 4 * (6 / 2) + 11 * (costPairs (6 / 2)) else 1 + 8 * (6 / 2) + 11 * (costPairs (6 / 2)))) := by decide

theorem wide_quarterFee_period_3_refuted : ¬ (quarterFee 9 = (if 9 % 3 = 0 then 9 * (9 / 3) + 21 * (costPairs (9 / 3)) else if 9 % 3 = 1 then 1 + 18 * (9 / 3) + 15 * (costPairs (9 / 3)) else 4 + 24 * (9 / 3) + 18 * (costPairs (9 / 3)))) := by decide

theorem wide_quarterFee_law_residue (k : Nat) : quarterFee (4 * k) = 19 * k + 32 * (costPairs k) ∧ quarterFee (4 * k + 1) = 1 + 27 * k + 32 * (costPairs k) ∧ quarterFee (4 * k + 2) = 4 + 35 * k + 32 * (costPairs k) ∧ quarterFee (4 * k + 3) = 9 + 43 * k + 32 * (costPairs k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rcases ih with ⟨ih_0, ih_1, ih_2, ih_3⟩
    have square : (4 * k) * (4 * k) = 4 * 4 * (k + 2 * costPairs k) := residue_scaled_square 4 k
    have ite_yes (u v : Nat) : (if True then u else v) = u := rfl
    have ite_no (u v : Nat) : (if False then u else v) = v := rfl
    have mod_0 : (4 * k) % 4 = 0 := by omega
    have div_0 : (4 * k) / 4 = k + 0 := by omega
    have mod_1 : (4 * k + 1) % 4 = 1 := by omega
    have div_1 : (4 * k + 1) / 4 = k + 0 := by omega
    have mod_2 : (4 * k + 2) % 4 = 2 := by omega
    have div_2 : (4 * k + 2) / 4 = k + 0 := by omega
    have mod_3 : (4 * k + 3) % 4 = 3 := by omega
    have div_3 : (4 * k + 3) / 4 = k + 0 := by omega
    have mod_4 : (4 * k + 4) % 4 = 0 := by omega
    have div_4 : (4 * k + 4) / 4 = k + 1 := by omega
    have mod_5 : (4 * k + 5) % 4 = 1 := by omega
    have div_5 : (4 * k + 5) / 4 = k + 1 := by omega
    have mod_6 : (4 * k + 6) % 4 = 2 := by omega
    have div_6 : (4 * k + 6) / 4 = k + 1 := by omega
    have mod_7 : (4 * k + 7) % 4 = 3 := by omega
    have div_7 : (4 * k + 7) / 4 = k + 1 := by omega
    have ite_0_0 (u v : Nat) : (if (0 : Nat) = 0 then u else v) = u := ite_eq_left (by decide)
    have ite_0_1 (u v : Nat) : (if (0 : Nat) = 1 then u else v) = v := ite_eq_right (by decide)
    have ite_0_2 (u v : Nat) : (if (0 : Nat) = 2 then u else v) = v := ite_eq_right (by decide)
    have ite_0_3 (u v : Nat) : (if (0 : Nat) = 3 then u else v) = v := ite_eq_right (by decide)
    have ite_1_0 (u v : Nat) : (if (1 : Nat) = 0 then u else v) = v := ite_eq_right (by decide)
    have ite_1_1 (u v : Nat) : (if (1 : Nat) = 1 then u else v) = u := ite_eq_left (by decide)
    have ite_1_2 (u v : Nat) : (if (1 : Nat) = 2 then u else v) = v := ite_eq_right (by decide)
    have ite_1_3 (u v : Nat) : (if (1 : Nat) = 3 then u else v) = v := ite_eq_right (by decide)
    have ite_2_0 (u v : Nat) : (if (2 : Nat) = 0 then u else v) = v := ite_eq_right (by decide)
    have ite_2_1 (u v : Nat) : (if (2 : Nat) = 1 then u else v) = v := ite_eq_right (by decide)
    have ite_2_2 (u v : Nat) : (if (2 : Nat) = 2 then u else v) = u := ite_eq_left (by decide)
    have ite_2_3 (u v : Nat) : (if (2 : Nat) = 3 then u else v) = v := ite_eq_right (by decide)
    have ite_3_0 (u v : Nat) : (if (3 : Nat) = 0 then u else v) = v := ite_eq_right (by decide)
    have ite_3_1 (u v : Nat) : (if (3 : Nat) = 1 then u else v) = v := ite_eq_right (by decide)
    have ite_3_2 (u v : Nat) : (if (3 : Nat) = 2 then u else v) = v := ite_eq_right (by decide)
    have ite_3_3 (u v : Nat) : (if (3 : Nat) = 3 then u else v) = u := ite_eq_left (by decide)
    rw [show 4 * (k + 1) = 4 * k + 4 by omega]
    simp only [quarterFee, ih_0, ih_1, ih_2, ih_3, square, ite_yes, ite_no, mod_0, div_0, mod_1, div_1, mod_2, div_2, mod_3, div_3, mod_4, div_4, mod_5, div_5, mod_6, div_6, mod_7, div_7, ite_0_0, ite_0_1, ite_0_2, ite_0_3, ite_1_0, ite_1_1, ite_1_2, ite_1_3, ite_2_0, ite_2_1, ite_2_2, ite_2_3, ite_3_0, ite_3_1, ite_3_2, ite_3_3, costPairs, Nat.add_zero, Nat.zero_add, Nat.mul_zero, Nat.mul_one, Nat.zero_mul, Nat.one_mul, Nat.sub_self, Nat.sub_zero, Nat.mul_succ, true_and, and_true, Nat.add_assoc, Nat.mul_add, Nat.add_mul] <;> omega

theorem wide_quarterFee_law (n : Nat) : quarterFee n = if n % 4 = 0 then 19 * (n / 4) + 32 * (costPairs (n / 4)) else if n % 4 = 1 then 1 + 27 * (n / 4) + 32 * (costPairs (n / 4)) else if n % 4 = 2 then 4 + 35 * (n / 4) + 32 * (costPairs (n / 4)) else 9 + 43 * (n / 4) + 32 * (costPairs (n / 4)) := by
  have hm : n % 4 < 4 := Nat.mod_lt n (by decide)
  have hr : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hr with h | h | h | h
  · have hn : n = 4 * (n / 4) + 0 := by omega
    simpa [h] using (congrArg quarterFee hn).trans (wide_quarterFee_law_residue (n / 4)).1
  · have hn : n = 4 * (n / 4) + 1 := by omega
    simpa [h] using (congrArg quarterFee hn).trans (wide_quarterFee_law_residue (n / 4)).2.1
  · have hn : n = 4 * (n / 4) + 2 := by omega
    simpa [h] using (congrArg quarterFee hn).trans (wide_quarterFee_law_residue (n / 4)).2.2.1
  · have hn : n = 4 * (n / 4) + 3 := by omega
    simpa [h] using (congrArg quarterFee hn).trans (wide_quarterFee_law_residue (n / 4)).2.2.2

theorem wide_seventhFee_period_1_refuted : ¬ (seventhFee 7 = (7 + 2 * (costPairs 7))) := by decide

theorem wide_seventhFee_period_2_refuted : ¬ (seventhFee 7 = (if 7 % 2 = 0 then 4 * (7 / 2) + 8 * (costPairs (7 / 2)) else 1 + 8 * (7 / 2) + 8 * (costPairs (7 / 2)))) := by decide

theorem wide_seventhFee_period_3_refuted : ¬ (seventhFee 9 = (if 9 % 3 = 0 then 9 * (9 / 3) + 18 * (costPairs (9 / 3)) else if 9 % 3 = 1 then 1 + 15 * (9 / 3) + 19 * (costPairs (9 / 3)) else 4 + 21 * (9 / 3) + 19 * (costPairs (9 / 3)))) := by decide

theorem wide_seventhFee_period_4_refuted : ¬ (seventhFee 12 = (if 12 % 4 = 0 then 16 * (12 / 4) + 33 * (costPairs (12 / 4)) else if 12 % 4 = 1 then 1 + 24 * (12 / 4) + 33 * (costPairs (12 / 4)) else if 12 % 4 = 2 then 4 + 32 * (12 / 4) + 33 * (costPairs (12 / 4)) else 9 + 41 * (12 / 4) + 31 * (costPairs (12 / 4)))) := by decide

theorem observed_plainCharge_0 : plainCharge 0 = 0 := by decide
theorem observed_plainCharge_1 : plainCharge 1 = 3 := by decide
theorem observed_plainCharge_2 : plainCharge 2 = 8 := by decide
theorem observed_plainCharge_3 : plainCharge 3 = 15 := by decide
theorem observed_plainCharge_4 : plainCharge 4 = 24 := by decide
theorem observed_plainCharge_5 : plainCharge 5 = 35 := by decide
theorem observed_plainCharge_6 : plainCharge 6 = 48 := by decide
theorem observed_plainCharge_7 : plainCharge 7 = 63 := by decide
theorem observed_plainCharge_8 : plainCharge 8 = 80 := by decide
theorem observed_plainCharge_9 : plainCharge 9 = 99 := by decide
theorem observed_plainCharge_10 : plainCharge 10 = 120 := by decide
theorem observed_plainCharge_11 : plainCharge 11 = 143 := by decide
theorem observed_plainCharge_12 : plainCharge 12 = 168 := by decide
theorem observed_plainCharge_13 : plainCharge 13 = 195 := by decide
theorem observed_plainCharge_14 : plainCharge 14 = 224 := by decide
theorem observed_plainCharge_15 : plainCharge 15 = 255 := by decide
theorem observed_plainCharge_16 : plainCharge 16 = 288 := by decide
theorem observed_plainCharge_17 : plainCharge 17 = 323 := by decide
theorem observed_oddCount_0 : oddCount 0 = 0 := by decide
theorem observed_oddCount_1 : oddCount 1 = 0 := by decide
theorem observed_oddCount_2 : oddCount 2 = 1 := by decide
theorem observed_oddCount_3 : oddCount 3 = 1 := by decide
theorem observed_oddCount_4 : oddCount 4 = 2 := by decide
theorem observed_oddCount_5 : oddCount 5 = 2 := by decide
theorem observed_oddCount_6 : oddCount 6 = 3 := by decide
theorem observed_oddCount_7 : oddCount 7 = 3 := by decide
theorem observed_oddCount_8 : oddCount 8 = 4 := by decide
theorem observed_oddCount_9 : oddCount 9 = 4 := by decide
theorem observed_oddCount_10 : oddCount 10 = 5 := by decide
theorem observed_oddCount_11 : oddCount 11 = 5 := by decide
theorem observed_oddCount_12 : oddCount 12 = 6 := by decide
theorem observed_oddCount_13 : oddCount 13 = 6 := by decide
theorem observed_oddCount_14 : oddCount 14 = 7 := by decide
theorem observed_oddCount_15 : oddCount 15 = 7 := by decide
theorem observed_oddCount_16 : oddCount 16 = 8 := by decide
theorem observed_oddCount_17 : oddCount 17 = 8 := by decide
theorem observed_thirdFee_0 : thirdFee 0 = 0 := by decide
theorem observed_thirdFee_1 : thirdFee 1 = 1 := by decide
theorem observed_thirdFee_2 : thirdFee 2 = 4 := by decide
theorem observed_thirdFee_3 : thirdFee 3 = 10 := by decide
theorem observed_thirdFee_4 : thirdFee 4 = 17 := by decide
theorem observed_thirdFee_5 : thirdFee 5 = 26 := by decide
theorem observed_thirdFee_6 : thirdFee 6 = 38 := by decide
theorem observed_thirdFee_7 : thirdFee 7 = 51 := by decide
theorem observed_thirdFee_8 : thirdFee 8 = 66 := by decide
theorem observed_thirdFee_9 : thirdFee 9 = 84 := by decide
theorem observed_thirdFee_10 : thirdFee 10 = 103 := by decide
theorem observed_thirdFee_11 : thirdFee 11 = 124 := by decide
theorem observed_thirdFee_12 : thirdFee 12 = 148 := by decide
theorem observed_thirdFee_13 : thirdFee 13 = 173 := by decide
theorem observed_thirdFee_14 : thirdFee 14 = 200 := by decide
theorem observed_thirdFee_15 : thirdFee 15 = 230 := by decide
theorem observed_thirdFee_16 : thirdFee 16 = 261 := by decide
theorem observed_thirdFee_17 : thirdFee 17 = 294 := by decide
theorem observed_tripleScan_0 : tripleScan 0 = 0 := by decide
theorem observed_tripleScan_1 : tripleScan 1 = 0 := by decide
theorem observed_tripleScan_2 : tripleScan 2 = 0 := by decide
theorem observed_tripleScan_3 : tripleScan 3 = 3 := by decide
theorem observed_tripleScan_4 : tripleScan 4 = 3 := by decide
theorem observed_tripleScan_5 : tripleScan 5 = 3 := by decide
theorem observed_tripleScan_6 : tripleScan 6 = 9 := by decide
theorem observed_tripleScan_7 : tripleScan 7 = 9 := by decide
theorem observed_tripleScan_8 : tripleScan 8 = 9 := by decide
theorem observed_tripleScan_9 : tripleScan 9 = 18 := by decide
theorem observed_tripleScan_10 : tripleScan 10 = 18 := by decide
theorem observed_tripleScan_11 : tripleScan 11 = 18 := by decide
theorem observed_tripleScan_12 : tripleScan 12 = 30 := by decide
theorem observed_tripleScan_13 : tripleScan 13 = 30 := by decide
theorem observed_tripleScan_14 : tripleScan 14 = 30 := by decide
theorem observed_tripleScan_15 : tripleScan 15 = 45 := by decide
theorem observed_tripleScan_16 : tripleScan 16 = 45 := by decide
theorem observed_tripleScan_17 : tripleScan 17 = 45 := by decide
theorem observed_quarterFee_0 : quarterFee 0 = 0 := by decide
theorem observed_quarterFee_1 : quarterFee 1 = 1 := by decide
theorem observed_quarterFee_2 : quarterFee 2 = 4 := by decide
theorem observed_quarterFee_3 : quarterFee 3 = 9 := by decide
theorem observed_quarterFee_4 : quarterFee 4 = 19 := by decide
theorem observed_quarterFee_5 : quarterFee 5 = 28 := by decide
theorem observed_quarterFee_6 : quarterFee 6 = 39 := by decide
theorem observed_quarterFee_7 : quarterFee 7 = 52 := by decide
theorem observed_quarterFee_8 : quarterFee 8 = 70 := by decide
theorem observed_quarterFee_9 : quarterFee 9 = 87 := by decide
theorem observed_quarterFee_10 : quarterFee 10 = 106 := by decide
theorem observed_quarterFee_11 : quarterFee 11 = 127 := by decide
theorem observed_quarterFee_12 : quarterFee 12 = 153 := by decide
theorem observed_quarterFee_13 : quarterFee 13 = 178 := by decide
theorem observed_quarterFee_14 : quarterFee 14 = 205 := by decide
theorem observed_quarterFee_15 : quarterFee 15 = 234 := by decide
theorem observed_quarterFee_16 : quarterFee 16 = 268 := by decide
theorem observed_quarterFee_17 : quarterFee 17 = 301 := by decide
theorem observed_seventhFee_0 : seventhFee 0 = 0 := by decide
theorem observed_seventhFee_1 : seventhFee 1 = 1 := by decide
theorem observed_seventhFee_2 : seventhFee 2 = 4 := by decide
theorem observed_seventhFee_3 : seventhFee 3 = 9 := by decide
theorem observed_seventhFee_4 : seventhFee 4 = 16 := by decide
theorem observed_seventhFee_5 : seventhFee 5 = 25 := by decide
theorem observed_seventhFee_6 : seventhFee 6 = 36 := by decide
theorem observed_seventhFee_7 : seventhFee 7 = 50 := by decide
theorem observed_seventhFee_8 : seventhFee 8 = 65 := by decide
theorem observed_seventhFee_9 : seventhFee 9 = 82 := by decide
theorem observed_seventhFee_10 : seventhFee 10 = 101 := by decide
theorem observed_seventhFee_11 : seventhFee 11 = 122 := by decide
theorem observed_seventhFee_12 : seventhFee 12 = 145 := by decide
theorem observed_seventhFee_13 : seventhFee 13 = 170 := by decide
theorem observed_seventhFee_14 : seventhFee 14 = 198 := by decide
theorem observed_seventhFee_15 : seventhFee 15 = 227 := by decide
theorem observed_seventhFee_16 : seventhFee 16 = 258 := by decide
theorem observed_seventhFee_17 : seventhFee 17 = 291 := by decide
#print axioms incremental_plainCharge_law
#print axioms incremental_oddCount_period_1_refuted
#print axioms incremental_oddCount_law
#print axioms incremental_thirdFee_period_1_refuted
#print axioms incremental_thirdFee_period_2_refuted
#print axioms incremental_thirdFee_law
#print axioms incremental_tripleScan_period_1_refuted
#print axioms incremental_tripleScan_law
#print axioms incremental_quarterFee_period_1_refuted
#print axioms incremental_quarterFee_period_2_refuted
#print axioms incremental_quarterFee_period_3_refuted
#print axioms incremental_quarterFee_law
#print axioms incremental_seventhFee_period_1_refuted
#print axioms incremental_seventhFee_period_2_refuted
#print axioms incremental_seventhFee_period_3_refuted
#print axioms incremental_seventhFee_period_4_refuted
#print axioms wide_plainCharge_law
#print axioms wide_oddCount_period_1_refuted
#print axioms wide_oddCount_law
#print axioms wide_thirdFee_period_1_refuted
#print axioms wide_thirdFee_period_2_refuted
#print axioms wide_thirdFee_law
#print axioms wide_tripleScan_period_1_refuted
#print axioms wide_tripleScan_law
#print axioms wide_quarterFee_period_1_refuted
#print axioms wide_quarterFee_period_2_refuted
#print axioms wide_quarterFee_period_3_refuted
#print axioms wide_quarterFee_law
#print axioms wide_seventhFee_period_1_refuted
#print axioms wide_seventhFee_period_2_refuted
#print axioms wide_seventhFee_period_3_refuted
#print axioms wide_seventhFee_period_4_refuted
#print axioms observed_plainCharge_0
#print axioms observed_plainCharge_1
#print axioms observed_plainCharge_2
#print axioms observed_plainCharge_3
#print axioms observed_plainCharge_4
#print axioms observed_plainCharge_5
#print axioms observed_plainCharge_6
#print axioms observed_plainCharge_7
#print axioms observed_plainCharge_8
#print axioms observed_plainCharge_9
#print axioms observed_plainCharge_10
#print axioms observed_plainCharge_11
#print axioms observed_plainCharge_12
#print axioms observed_plainCharge_13
#print axioms observed_plainCharge_14
#print axioms observed_plainCharge_15
#print axioms observed_plainCharge_16
#print axioms observed_plainCharge_17
#print axioms observed_oddCount_0
#print axioms observed_oddCount_1
#print axioms observed_oddCount_2
#print axioms observed_oddCount_3
#print axioms observed_oddCount_4
#print axioms observed_oddCount_5
#print axioms observed_oddCount_6
#print axioms observed_oddCount_7
#print axioms observed_oddCount_8
#print axioms observed_oddCount_9
#print axioms observed_oddCount_10
#print axioms observed_oddCount_11
#print axioms observed_oddCount_12
#print axioms observed_oddCount_13
#print axioms observed_oddCount_14
#print axioms observed_oddCount_15
#print axioms observed_oddCount_16
#print axioms observed_oddCount_17
#print axioms observed_thirdFee_0
#print axioms observed_thirdFee_1
#print axioms observed_thirdFee_2
#print axioms observed_thirdFee_3
#print axioms observed_thirdFee_4
#print axioms observed_thirdFee_5
#print axioms observed_thirdFee_6
#print axioms observed_thirdFee_7
#print axioms observed_thirdFee_8
#print axioms observed_thirdFee_9
#print axioms observed_thirdFee_10
#print axioms observed_thirdFee_11
#print axioms observed_thirdFee_12
#print axioms observed_thirdFee_13
#print axioms observed_thirdFee_14
#print axioms observed_thirdFee_15
#print axioms observed_thirdFee_16
#print axioms observed_thirdFee_17
#print axioms observed_tripleScan_0
#print axioms observed_tripleScan_1
#print axioms observed_tripleScan_2
#print axioms observed_tripleScan_3
#print axioms observed_tripleScan_4
#print axioms observed_tripleScan_5
#print axioms observed_tripleScan_6
#print axioms observed_tripleScan_7
#print axioms observed_tripleScan_8
#print axioms observed_tripleScan_9
#print axioms observed_tripleScan_10
#print axioms observed_tripleScan_11
#print axioms observed_tripleScan_12
#print axioms observed_tripleScan_13
#print axioms observed_tripleScan_14
#print axioms observed_tripleScan_15
#print axioms observed_tripleScan_16
#print axioms observed_tripleScan_17
#print axioms observed_quarterFee_0
#print axioms observed_quarterFee_1
#print axioms observed_quarterFee_2
#print axioms observed_quarterFee_3
#print axioms observed_quarterFee_4
#print axioms observed_quarterFee_5
#print axioms observed_quarterFee_6
#print axioms observed_quarterFee_7
#print axioms observed_quarterFee_8
#print axioms observed_quarterFee_9
#print axioms observed_quarterFee_10
#print axioms observed_quarterFee_11
#print axioms observed_quarterFee_12
#print axioms observed_quarterFee_13
#print axioms observed_quarterFee_14
#print axioms observed_quarterFee_15
#print axioms observed_quarterFee_16
#print axioms observed_quarterFee_17
#print axioms observed_seventhFee_0
#print axioms observed_seventhFee_1
#print axioms observed_seventhFee_2
#print axioms observed_seventhFee_3
#print axioms observed_seventhFee_4
#print axioms observed_seventhFee_5
#print axioms observed_seventhFee_6
#print axioms observed_seventhFee_7
#print axioms observed_seventhFee_8
#print axioms observed_seventhFee_9
#print axioms observed_seventhFee_10
#print axioms observed_seventhFee_11
#print axioms observed_seventhFee_12
#print axioms observed_seventhFee_13
#print axioms observed_seventhFee_14
#print axioms observed_seventhFee_15
#print axioms observed_seventhFee_16
#print axioms observed_seventhFee_17
