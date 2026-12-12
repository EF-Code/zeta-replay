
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

-- Additional fixtures for the bounded escalation comparison.
def fifthMeter (n : Nat) : Nat := n * n + 2 * (n / 5)
def braidedMeter (n : Nat) : Nat := n * n + n / 2 + n / 3
def eighthMeter (n : Nat) : Nat := n * n + n / 8
def cubicMeter (n : Nat) : Nat := n * n * n
def lateMeter (n : Nat) : Nat := n * n + (if n < 40 then 0 else 1)


def observeQuadratic (a b c k : Nat) : Nat := a + b * k + c * costPairs k

theorem quadratic_stride_anchors (a b c : Nat) :
    observeQuadratic a b c 3 + 3 * observeQuadratic a b c 1 =
    3 * observeQuadratic a b c 2 + observeQuadratic a b c 0 := by
  simp only [observeQuadratic, costPairs, Nat.mul_zero, Nat.mul_one, Nat.zero_add, Nat.add_zero]
  omega

theorem stride_first_plainCharge_m1 (n : Nat) : plainCharge n = 3 * n + 2 * (costPairs n) := by
  induction n with
  | zero => decide
  | succ n ih => simp only [plainCharge, costPairs, Nat.add_zero, Nat.zero_add, Nat.mul_zero, Nat.mul_one, Nat.zero_mul, Nat.one_mul, Nat.sub_self, Nat.sub_zero, Nat.mul_succ, true_and, and_true] at ih ⊢ <;> omega

theorem stride_first_thirdFee_m1_stride : ¬ (thirdFee 3 + 3 * thirdFee 1 = 3 * thirdFee 2 + thirdFee 0) := by decide

theorem stride_first_thirdFee_m2_stride : ¬ (thirdFee 6 + 3 * thirdFee 2 = 3 * thirdFee 4 + thirdFee 0) := by decide

theorem stride_first_thirdFee_m3_residue (k : Nat) : thirdFee (3 * k) = 10 * k + 18 * (costPairs k) ∧ thirdFee (3 * k + 1) = 1 + 16 * k + 18 * (costPairs k) ∧ thirdFee (3 * k + 2) = 4 + 22 * k + 18 * (costPairs k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rcases ih with ⟨ih_0, ih_1, ih_2⟩
    have square : (3 * k) * (3 * k) = 3 * 3 * (k + 2 * costPairs k) := residue_scaled_square 3 k
    have ite_yes (u v : Nat) : (if True then u else v) = u := rfl
    have ite_no (u v : Nat) : (if False then u else v) = v := rfl
    have mod_0 : (3 * k) % 3 = 0 := by clear ih_0 ih_1 ih_2 square ite_yes ite_no; omega
    have div_0_3 : (3 * k) / 3 = k + 0 := by clear ih_0 ih_1 ih_2 square ite_yes ite_no mod_0; omega
    have mod_1 : (3 * k + 1) % 3 = 1 := by clear ih_0 ih_1 ih_2 square ite_yes ite_no mod_0 div_0_3; omega
    have div_1_3 : (3 * k + 1) / 3 = k + 0 := by clear ih_0 ih_1 ih_2 square ite_yes ite_no mod_0 div_0_3 mod_1; omega
    have mod_2 : (3 * k + 2) % 3 = 2 := by clear ih_0 ih_1 ih_2 square ite_yes ite_no mod_0 div_0_3 mod_1 div_1_3; omega
    have div_2_3 : (3 * k + 2) / 3 = k + 0 := by clear ih_0 ih_1 ih_2 square ite_yes ite_no mod_0 div_0_3 mod_1 div_1_3 mod_2; omega
    have mod_3 : (3 * k + 3) % 3 = 0 := by clear ih_0 ih_1 ih_2 square ite_yes ite_no mod_0 div_0_3 mod_1 div_1_3 mod_2 div_2_3; omega
    have div_3_3 : (3 * k + 3) / 3 = k + 1 := by clear ih_0 ih_1 ih_2 square ite_yes ite_no mod_0 div_0_3 mod_1 div_1_3 mod_2 div_2_3 mod_3; omega
    have mod_4 : (3 * k + 4) % 3 = 1 := by clear ih_0 ih_1 ih_2 square ite_yes ite_no mod_0 div_0_3 mod_1 div_1_3 mod_2 div_2_3 mod_3 div_3_3; omega
    have div_4_3 : (3 * k + 4) / 3 = k + 1 := by clear ih_0 ih_1 ih_2 square ite_yes ite_no mod_0 div_0_3 mod_1 div_1_3 mod_2 div_2_3 mod_3 div_3_3 mod_4; omega
    have mod_5 : (3 * k + 5) % 3 = 2 := by clear ih_0 ih_1 ih_2 square ite_yes ite_no mod_0 div_0_3 mod_1 div_1_3 mod_2 div_2_3 mod_3 div_3_3 mod_4 div_4_3; omega
    have div_5_3 : (3 * k + 5) / 3 = k + 1 := by clear ih_0 ih_1 ih_2 square ite_yes ite_no mod_0 div_0_3 mod_1 div_1_3 mod_2 div_2_3 mod_3 div_3_3 mod_4 div_4_3 mod_5; omega
    have ite_0_0 (u v : Nat) : (if (0 : Nat) = 0 then u else v) = u := ite_eq_left (by decide)
    have ite_0_1 (u v : Nat) : (if (0 : Nat) = 1 then u else v) = v := ite_eq_right (by decide)
    have ite_0_2 (u v : Nat) : (if (0 : Nat) = 2 then u else v) = v := ite_eq_right (by decide)
    have ite_1_0 (u v : Nat) : (if (1 : Nat) = 0 then u else v) = v := ite_eq_right (by decide)
    have ite_1_1 (u v : Nat) : (if (1 : Nat) = 1 then u else v) = u := ite_eq_left (by decide)
    have ite_1_2 (u v : Nat) : (if (1 : Nat) = 2 then u else v) = v := ite_eq_right (by decide)
    have ite_2_0 (u v : Nat) : (if (2 : Nat) = 0 then u else v) = v := ite_eq_right (by decide)
    have ite_2_1 (u v : Nat) : (if (2 : Nat) = 1 then u else v) = v := ite_eq_right (by decide)
    have ite_2_2 (u v : Nat) : (if (2 : Nat) = 2 then u else v) = u := ite_eq_left (by decide)
    rw [show 3 * (k + 1) = 3 * k + 3 by clear ih_0 ih_1 ih_2 square ite_yes ite_no mod_0 div_0_3 mod_1 div_1_3 mod_2 div_2_3 mod_3 div_3_3 mod_4 div_4_3 mod_5 div_5_3 ite_0_0 ite_0_1 ite_0_2 ite_1_0 ite_1_1 ite_1_2 ite_2_0 ite_2_1 ite_2_2; omega]
    simp only [thirdFee, ih_0, ih_1, ih_2, square, ite_yes, ite_no, mod_0, div_0_3, mod_1, div_1_3, mod_2, div_2_3, mod_3, div_3_3, mod_4, div_4_3, mod_5, div_5_3, ite_0_0, ite_0_1, ite_0_2, ite_1_0, ite_1_1, ite_1_2, ite_2_0, ite_2_1, ite_2_2, costPairs, Nat.add_zero, Nat.zero_add, Nat.mul_zero, Nat.mul_one, Nat.zero_mul, Nat.one_mul, Nat.sub_self, Nat.sub_zero, Nat.mul_succ, true_and, and_true, Nat.add_assoc, Nat.mul_add, Nat.add_mul] <;> (clear square ite_yes ite_no mod_0 div_0_3 mod_1 div_1_3 mod_2 div_2_3 mod_3 div_3_3 mod_4 div_4_3 mod_5 div_5_3 ite_0_0 ite_0_1 ite_0_2 ite_1_0 ite_1_1 ite_1_2 ite_2_0 ite_2_1 ite_2_2; omega)

theorem stride_first_thirdFee_m3 (n : Nat) : thirdFee n = if n % 3 = 0 then 10 * (n / 3) + 18 * (costPairs (n / 3)) else if n % 3 = 1 then 1 + 16 * (n / 3) + 18 * (costPairs (n / 3)) else 4 + 22 * (n / 3) + 18 * (costPairs (n / 3)) := by
  have hm : n % 3 < 3 := Nat.mod_lt n (by decide)
  have hr : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hr with h | h | h
  · have hn : n = 3 * (n / 3) + 0 := by omega
    simpa [h] using (congrArg thirdFee hn).trans (stride_first_thirdFee_m3_residue (n / 3)).1
  · have hn : n = 3 * (n / 3) + 1 := by omega
    simpa [h] using (congrArg thirdFee hn).trans (stride_first_thirdFee_m3_residue (n / 3)).2.1
  · have hn : n = 3 * (n / 3) + 2 := by omega
    simpa [h] using (congrArg thirdFee hn).trans (stride_first_thirdFee_m3_residue (n / 3)).2.2

theorem stride_first_fifthMeter_m1_sentinel : ¬ (fifthMeter 31 = (31 + 2 * (costPairs 31))) := by decide

theorem stride_first_fifthMeter_m2_stride : ¬ (fifthMeter 6 + 3 * fifthMeter 2 = 3 * fifthMeter 4 + fifthMeter 0) := by decide

theorem stride_first_fifthMeter_m3_stride : ¬ (fifthMeter 9 + 3 * fifthMeter 3 = 3 * fifthMeter 6 + fifthMeter 0) := by decide

theorem stride_first_fifthMeter_m4_stride : ¬ (fifthMeter 12 + 3 * fifthMeter 4 = 3 * fifthMeter 8 + fifthMeter 0) := by decide

theorem stride_first_fifthMeter_m5_residue (k : Nat) : fifthMeter (5 * k) = 27 * k + 50 * (costPairs k) ∧ fifthMeter (5 * k + 1) = 1 + 37 * k + 50 * (costPairs k) ∧ fifthMeter (5 * k + 2) = 4 + 47 * k + 50 * (costPairs k) ∧ fifthMeter (5 * k + 3) = 9 + 57 * k + 50 * (costPairs k) ∧ fifthMeter (5 * k + 4) = 16 + 67 * k + 50 * (costPairs k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rcases ih with ⟨ih_0, ih_1, ih_2, ih_3, ih_4⟩
    have square : (5 * k) * (5 * k) = 5 * 5 * (k + 2 * costPairs k) := residue_scaled_square 5 k
    have ite_yes (u v : Nat) : (if True then u else v) = u := rfl
    have ite_no (u v : Nat) : (if False then u else v) = v := rfl
    have mod_0 : (5 * k) % 5 = 0 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 square ite_yes ite_no; omega
    have div_0_5 : (5 * k) / 5 = k + 0 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 square ite_yes ite_no mod_0; omega
    have mod_1 : (5 * k + 1) % 5 = 1 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 square ite_yes ite_no mod_0 div_0_5; omega
    have div_1_5 : (5 * k + 1) / 5 = k + 0 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 square ite_yes ite_no mod_0 div_0_5 mod_1; omega
    have mod_2 : (5 * k + 2) % 5 = 2 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 square ite_yes ite_no mod_0 div_0_5 mod_1 div_1_5; omega
    have div_2_5 : (5 * k + 2) / 5 = k + 0 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 square ite_yes ite_no mod_0 div_0_5 mod_1 div_1_5 mod_2; omega
    have mod_3 : (5 * k + 3) % 5 = 3 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 square ite_yes ite_no mod_0 div_0_5 mod_1 div_1_5 mod_2 div_2_5; omega
    have div_3_5 : (5 * k + 3) / 5 = k + 0 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 square ite_yes ite_no mod_0 div_0_5 mod_1 div_1_5 mod_2 div_2_5 mod_3; omega
    have mod_4 : (5 * k + 4) % 5 = 4 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 square ite_yes ite_no mod_0 div_0_5 mod_1 div_1_5 mod_2 div_2_5 mod_3 div_3_5; omega
    have div_4_5 : (5 * k + 4) / 5 = k + 0 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 square ite_yes ite_no mod_0 div_0_5 mod_1 div_1_5 mod_2 div_2_5 mod_3 div_3_5 mod_4; omega
    have mod_5 : (5 * k + 5) % 5 = 0 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 square ite_yes ite_no mod_0 div_0_5 mod_1 div_1_5 mod_2 div_2_5 mod_3 div_3_5 mod_4 div_4_5; omega
    have div_5_5 : (5 * k + 5) / 5 = k + 1 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 square ite_yes ite_no mod_0 div_0_5 mod_1 div_1_5 mod_2 div_2_5 mod_3 div_3_5 mod_4 div_4_5 mod_5; omega
    have mod_6 : (5 * k + 6) % 5 = 1 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 square ite_yes ite_no mod_0 div_0_5 mod_1 div_1_5 mod_2 div_2_5 mod_3 div_3_5 mod_4 div_4_5 mod_5 div_5_5; omega
    have div_6_5 : (5 * k + 6) / 5 = k + 1 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 square ite_yes ite_no mod_0 div_0_5 mod_1 div_1_5 mod_2 div_2_5 mod_3 div_3_5 mod_4 div_4_5 mod_5 div_5_5 mod_6; omega
    have mod_7 : (5 * k + 7) % 5 = 2 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 square ite_yes ite_no mod_0 div_0_5 mod_1 div_1_5 mod_2 div_2_5 mod_3 div_3_5 mod_4 div_4_5 mod_5 div_5_5 mod_6 div_6_5; omega
    have div_7_5 : (5 * k + 7) / 5 = k + 1 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 square ite_yes ite_no mod_0 div_0_5 mod_1 div_1_5 mod_2 div_2_5 mod_3 div_3_5 mod_4 div_4_5 mod_5 div_5_5 mod_6 div_6_5 mod_7; omega
    have mod_8 : (5 * k + 8) % 5 = 3 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 square ite_yes ite_no mod_0 div_0_5 mod_1 div_1_5 mod_2 div_2_5 mod_3 div_3_5 mod_4 div_4_5 mod_5 div_5_5 mod_6 div_6_5 mod_7 div_7_5; omega
    have div_8_5 : (5 * k + 8) / 5 = k + 1 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 square ite_yes ite_no mod_0 div_0_5 mod_1 div_1_5 mod_2 div_2_5 mod_3 div_3_5 mod_4 div_4_5 mod_5 div_5_5 mod_6 div_6_5 mod_7 div_7_5 mod_8; omega
    have mod_9 : (5 * k + 9) % 5 = 4 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 square ite_yes ite_no mod_0 div_0_5 mod_1 div_1_5 mod_2 div_2_5 mod_3 div_3_5 mod_4 div_4_5 mod_5 div_5_5 mod_6 div_6_5 mod_7 div_7_5 mod_8 div_8_5; omega
    have div_9_5 : (5 * k + 9) / 5 = k + 1 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 square ite_yes ite_no mod_0 div_0_5 mod_1 div_1_5 mod_2 div_2_5 mod_3 div_3_5 mod_4 div_4_5 mod_5 div_5_5 mod_6 div_6_5 mod_7 div_7_5 mod_8 div_8_5 mod_9; omega
    have ite_0_0 (u v : Nat) : (if (0 : Nat) = 0 then u else v) = u := ite_eq_left (by decide)
    have ite_0_1 (u v : Nat) : (if (0 : Nat) = 1 then u else v) = v := ite_eq_right (by decide)
    have ite_0_2 (u v : Nat) : (if (0 : Nat) = 2 then u else v) = v := ite_eq_right (by decide)
    have ite_0_3 (u v : Nat) : (if (0 : Nat) = 3 then u else v) = v := ite_eq_right (by decide)
    have ite_0_4 (u v : Nat) : (if (0 : Nat) = 4 then u else v) = v := ite_eq_right (by decide)
    have ite_1_0 (u v : Nat) : (if (1 : Nat) = 0 then u else v) = v := ite_eq_right (by decide)
    have ite_1_1 (u v : Nat) : (if (1 : Nat) = 1 then u else v) = u := ite_eq_left (by decide)
    have ite_1_2 (u v : Nat) : (if (1 : Nat) = 2 then u else v) = v := ite_eq_right (by decide)
    have ite_1_3 (u v : Nat) : (if (1 : Nat) = 3 then u else v) = v := ite_eq_right (by decide)
    have ite_1_4 (u v : Nat) : (if (1 : Nat) = 4 then u else v) = v := ite_eq_right (by decide)
    have ite_2_0 (u v : Nat) : (if (2 : Nat) = 0 then u else v) = v := ite_eq_right (by decide)
    have ite_2_1 (u v : Nat) : (if (2 : Nat) = 1 then u else v) = v := ite_eq_right (by decide)
    have ite_2_2 (u v : Nat) : (if (2 : Nat) = 2 then u else v) = u := ite_eq_left (by decide)
    have ite_2_3 (u v : Nat) : (if (2 : Nat) = 3 then u else v) = v := ite_eq_right (by decide)
    have ite_2_4 (u v : Nat) : (if (2 : Nat) = 4 then u else v) = v := ite_eq_right (by decide)
    have ite_3_0 (u v : Nat) : (if (3 : Nat) = 0 then u else v) = v := ite_eq_right (by decide)
    have ite_3_1 (u v : Nat) : (if (3 : Nat) = 1 then u else v) = v := ite_eq_right (by decide)
    have ite_3_2 (u v : Nat) : (if (3 : Nat) = 2 then u else v) = v := ite_eq_right (by decide)
    have ite_3_3 (u v : Nat) : (if (3 : Nat) = 3 then u else v) = u := ite_eq_left (by decide)
    have ite_3_4 (u v : Nat) : (if (3 : Nat) = 4 then u else v) = v := ite_eq_right (by decide)
    have ite_4_0 (u v : Nat) : (if (4 : Nat) = 0 then u else v) = v := ite_eq_right (by decide)
    have ite_4_1 (u v : Nat) : (if (4 : Nat) = 1 then u else v) = v := ite_eq_right (by decide)
    have ite_4_2 (u v : Nat) : (if (4 : Nat) = 2 then u else v) = v := ite_eq_right (by decide)
    have ite_4_3 (u v : Nat) : (if (4 : Nat) = 3 then u else v) = v := ite_eq_right (by decide)
    have ite_4_4 (u v : Nat) : (if (4 : Nat) = 4 then u else v) = u := ite_eq_left (by decide)
    rw [show 5 * (k + 1) = 5 * k + 5 by clear ih_0 ih_1 ih_2 ih_3 ih_4 square ite_yes ite_no mod_0 div_0_5 mod_1 div_1_5 mod_2 div_2_5 mod_3 div_3_5 mod_4 div_4_5 mod_5 div_5_5 mod_6 div_6_5 mod_7 div_7_5 mod_8 div_8_5 mod_9 div_9_5 ite_0_0 ite_0_1 ite_0_2 ite_0_3 ite_0_4 ite_1_0 ite_1_1 ite_1_2 ite_1_3 ite_1_4 ite_2_0 ite_2_1 ite_2_2 ite_2_3 ite_2_4 ite_3_0 ite_3_1 ite_3_2 ite_3_3 ite_3_4 ite_4_0 ite_4_1 ite_4_2 ite_4_3 ite_4_4; omega]
    simp only [fifthMeter, ih_0, ih_1, ih_2, ih_3, ih_4, square, ite_yes, ite_no, mod_0, div_0_5, mod_1, div_1_5, mod_2, div_2_5, mod_3, div_3_5, mod_4, div_4_5, mod_5, div_5_5, mod_6, div_6_5, mod_7, div_7_5, mod_8, div_8_5, mod_9, div_9_5, ite_0_0, ite_0_1, ite_0_2, ite_0_3, ite_0_4, ite_1_0, ite_1_1, ite_1_2, ite_1_3, ite_1_4, ite_2_0, ite_2_1, ite_2_2, ite_2_3, ite_2_4, ite_3_0, ite_3_1, ite_3_2, ite_3_3, ite_3_4, ite_4_0, ite_4_1, ite_4_2, ite_4_3, ite_4_4, costPairs, Nat.add_zero, Nat.zero_add, Nat.mul_zero, Nat.mul_one, Nat.zero_mul, Nat.one_mul, Nat.sub_self, Nat.sub_zero, Nat.mul_succ, true_and, and_true, Nat.add_assoc, Nat.mul_add, Nat.add_mul] <;> (clear square ite_yes ite_no mod_0 div_0_5 mod_1 div_1_5 mod_2 div_2_5 mod_3 div_3_5 mod_4 div_4_5 mod_5 div_5_5 mod_6 div_6_5 mod_7 div_7_5 mod_8 div_8_5 mod_9 div_9_5 ite_0_0 ite_0_1 ite_0_2 ite_0_3 ite_0_4 ite_1_0 ite_1_1 ite_1_2 ite_1_3 ite_1_4 ite_2_0 ite_2_1 ite_2_2 ite_2_3 ite_2_4 ite_3_0 ite_3_1 ite_3_2 ite_3_3 ite_3_4 ite_4_0 ite_4_1 ite_4_2 ite_4_3 ite_4_4; omega)

theorem stride_first_fifthMeter_m5 (n : Nat) : fifthMeter n = if n % 5 = 0 then 27 * (n / 5) + 50 * (costPairs (n / 5)) else if n % 5 = 1 then 1 + 37 * (n / 5) + 50 * (costPairs (n / 5)) else if n % 5 = 2 then 4 + 47 * (n / 5) + 50 * (costPairs (n / 5)) else if n % 5 = 3 then 9 + 57 * (n / 5) + 50 * (costPairs (n / 5)) else 16 + 67 * (n / 5) + 50 * (costPairs (n / 5)) := by
  have hm : n % 5 < 5 := Nat.mod_lt n (by decide)
  have hr : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  rcases hr with h | h | h | h | h
  · have hn : n = 5 * (n / 5) + 0 := by omega
    simpa [h] using (congrArg fifthMeter hn).trans (stride_first_fifthMeter_m5_residue (n / 5)).1
  · have hn : n = 5 * (n / 5) + 1 := by omega
    simpa [h] using (congrArg fifthMeter hn).trans (stride_first_fifthMeter_m5_residue (n / 5)).2.1
  · have hn : n = 5 * (n / 5) + 2 := by omega
    simpa [h] using (congrArg fifthMeter hn).trans (stride_first_fifthMeter_m5_residue (n / 5)).2.2.1
  · have hn : n = 5 * (n / 5) + 3 := by omega
    simpa [h] using (congrArg fifthMeter hn).trans (stride_first_fifthMeter_m5_residue (n / 5)).2.2.2.1
  · have hn : n = 5 * (n / 5) + 4 := by omega
    simpa [h] using (congrArg fifthMeter hn).trans (stride_first_fifthMeter_m5_residue (n / 5)).2.2.2.2

theorem stride_first_braidedMeter_m1_stride : ¬ (braidedMeter 3 + 3 * braidedMeter 1 = 3 * braidedMeter 2 + braidedMeter 0) := by decide

theorem stride_first_braidedMeter_m2_stride : ¬ (braidedMeter 6 + 3 * braidedMeter 2 = 3 * braidedMeter 4 + braidedMeter 0) := by decide

theorem stride_first_braidedMeter_m3_stride : ¬ (braidedMeter 9 + 3 * braidedMeter 3 = 3 * braidedMeter 6 + braidedMeter 0) := by decide

theorem stride_first_braidedMeter_m4_stride : ¬ (braidedMeter 12 + 3 * braidedMeter 4 = 3 * braidedMeter 8 + braidedMeter 0) := by decide

theorem stride_first_braidedMeter_m5_stride : ¬ (braidedMeter 15 + 3 * braidedMeter 5 = 3 * braidedMeter 10 + braidedMeter 0) := by decide

theorem stride_first_braidedMeter_m6_residue (k : Nat) : braidedMeter (6 * k) = 41 * k + 72 * (costPairs k) ∧ braidedMeter (6 * k + 1) = 1 + 53 * k + 72 * (costPairs k) ∧ braidedMeter (6 * k + 2) = 5 + 65 * k + 72 * (costPairs k) ∧ braidedMeter (6 * k + 3) = 11 + 77 * k + 72 * (costPairs k) ∧ braidedMeter (6 * k + 4) = 19 + 89 * k + 72 * (costPairs k) ∧ braidedMeter (6 * k + 5) = 28 + 101 * k + 72 * (costPairs k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rcases ih with ⟨ih_0, ih_1, ih_2, ih_3, ih_4, ih_5⟩
    have square : (6 * k) * (6 * k) = 6 * 6 * (k + 2 * costPairs k) := residue_scaled_square 6 k
    have ite_yes (u v : Nat) : (if True then u else v) = u := rfl
    have ite_no (u v : Nat) : (if False then u else v) = v := rfl
    have mod_0 : (6 * k) % 6 = 0 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no; omega
    have div_0_2 : (6 * k) / 2 = 3 * k + 0 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0; omega
    have div_0_3 : (6 * k) / 3 = 2 * k + 0 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2; omega
    have div_0_6 : (6 * k) / 6 = k + 0 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3; omega
    have mod_1 : (6 * k + 1) % 6 = 1 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6; omega
    have div_1_2 : (6 * k + 1) / 2 = 3 * k + 0 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6 mod_1; omega
    have div_1_3 : (6 * k + 1) / 3 = 2 * k + 0 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6 mod_1 div_1_2; omega
    have div_1_6 : (6 * k + 1) / 6 = k + 0 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6 mod_1 div_1_2 div_1_3; omega
    have mod_2 : (6 * k + 2) % 6 = 2 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6 mod_1 div_1_2 div_1_3 div_1_6; omega
    have div_2_2 : (6 * k + 2) / 2 = 3 * k + 1 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6 mod_1 div_1_2 div_1_3 div_1_6 mod_2; omega
    have div_2_3 : (6 * k + 2) / 3 = 2 * k + 0 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6 mod_1 div_1_2 div_1_3 div_1_6 mod_2 div_2_2; omega
    have div_2_6 : (6 * k + 2) / 6 = k + 0 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6 mod_1 div_1_2 div_1_3 div_1_6 mod_2 div_2_2 div_2_3; omega
    have mod_3 : (6 * k + 3) % 6 = 3 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6 mod_1 div_1_2 div_1_3 div_1_6 mod_2 div_2_2 div_2_3 div_2_6; omega
    have div_3_2 : (6 * k + 3) / 2 = 3 * k + 1 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6 mod_1 div_1_2 div_1_3 div_1_6 mod_2 div_2_2 div_2_3 div_2_6 mod_3; omega
    have div_3_3 : (6 * k + 3) / 3 = 2 * k + 1 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6 mod_1 div_1_2 div_1_3 div_1_6 mod_2 div_2_2 div_2_3 div_2_6 mod_3 div_3_2; omega
    have div_3_6 : (6 * k + 3) / 6 = k + 0 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6 mod_1 div_1_2 div_1_3 div_1_6 mod_2 div_2_2 div_2_3 div_2_6 mod_3 div_3_2 div_3_3; omega
    have mod_4 : (6 * k + 4) % 6 = 4 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6 mod_1 div_1_2 div_1_3 div_1_6 mod_2 div_2_2 div_2_3 div_2_6 mod_3 div_3_2 div_3_3 div_3_6; omega
    have div_4_2 : (6 * k + 4) / 2 = 3 * k + 2 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6 mod_1 div_1_2 div_1_3 div_1_6 mod_2 div_2_2 div_2_3 div_2_6 mod_3 div_3_2 div_3_3 div_3_6 mod_4; omega
    have div_4_3 : (6 * k + 4) / 3 = 2 * k + 1 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6 mod_1 div_1_2 div_1_3 div_1_6 mod_2 div_2_2 div_2_3 div_2_6 mod_3 div_3_2 div_3_3 div_3_6 mod_4 div_4_2; omega
    have div_4_6 : (6 * k + 4) / 6 = k + 0 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6 mod_1 div_1_2 div_1_3 div_1_6 mod_2 div_2_2 div_2_3 div_2_6 mod_3 div_3_2 div_3_3 div_3_6 mod_4 div_4_2 div_4_3; omega
    have mod_5 : (6 * k + 5) % 6 = 5 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6 mod_1 div_1_2 div_1_3 div_1_6 mod_2 div_2_2 div_2_3 div_2_6 mod_3 div_3_2 div_3_3 div_3_6 mod_4 div_4_2 div_4_3 div_4_6; omega
    have div_5_2 : (6 * k + 5) / 2 = 3 * k + 2 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6 mod_1 div_1_2 div_1_3 div_1_6 mod_2 div_2_2 div_2_3 div_2_6 mod_3 div_3_2 div_3_3 div_3_6 mod_4 div_4_2 div_4_3 div_4_6 mod_5; omega
    have div_5_3 : (6 * k + 5) / 3 = 2 * k + 1 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6 mod_1 div_1_2 div_1_3 div_1_6 mod_2 div_2_2 div_2_3 div_2_6 mod_3 div_3_2 div_3_3 div_3_6 mod_4 div_4_2 div_4_3 div_4_6 mod_5 div_5_2; omega
    have div_5_6 : (6 * k + 5) / 6 = k + 0 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6 mod_1 div_1_2 div_1_3 div_1_6 mod_2 div_2_2 div_2_3 div_2_6 mod_3 div_3_2 div_3_3 div_3_6 mod_4 div_4_2 div_4_3 div_4_6 mod_5 div_5_2 div_5_3; omega
    have mod_6 : (6 * k + 6) % 6 = 0 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6 mod_1 div_1_2 div_1_3 div_1_6 mod_2 div_2_2 div_2_3 div_2_6 mod_3 div_3_2 div_3_3 div_3_6 mod_4 div_4_2 div_4_3 div_4_6 mod_5 div_5_2 div_5_3 div_5_6; omega
    have div_6_2 : (6 * k + 6) / 2 = 3 * k + 3 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6 mod_1 div_1_2 div_1_3 div_1_6 mod_2 div_2_2 div_2_3 div_2_6 mod_3 div_3_2 div_3_3 div_3_6 mod_4 div_4_2 div_4_3 div_4_6 mod_5 div_5_2 div_5_3 div_5_6 mod_6; omega
    have div_6_3 : (6 * k + 6) / 3 = 2 * k + 2 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6 mod_1 div_1_2 div_1_3 div_1_6 mod_2 div_2_2 div_2_3 div_2_6 mod_3 div_3_2 div_3_3 div_3_6 mod_4 div_4_2 div_4_3 div_4_6 mod_5 div_5_2 div_5_3 div_5_6 mod_6 div_6_2; omega
    have div_6_6 : (6 * k + 6) / 6 = k + 1 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6 mod_1 div_1_2 div_1_3 div_1_6 mod_2 div_2_2 div_2_3 div_2_6 mod_3 div_3_2 div_3_3 div_3_6 mod_4 div_4_2 div_4_3 div_4_6 mod_5 div_5_2 div_5_3 div_5_6 mod_6 div_6_2 div_6_3; omega
    have mod_7 : (6 * k + 7) % 6 = 1 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6 mod_1 div_1_2 div_1_3 div_1_6 mod_2 div_2_2 div_2_3 div_2_6 mod_3 div_3_2 div_3_3 div_3_6 mod_4 div_4_2 div_4_3 div_4_6 mod_5 div_5_2 div_5_3 div_5_6 mod_6 div_6_2 div_6_3 div_6_6; omega
    have div_7_2 : (6 * k + 7) / 2 = 3 * k + 3 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6 mod_1 div_1_2 div_1_3 div_1_6 mod_2 div_2_2 div_2_3 div_2_6 mod_3 div_3_2 div_3_3 div_3_6 mod_4 div_4_2 div_4_3 div_4_6 mod_5 div_5_2 div_5_3 div_5_6 mod_6 div_6_2 div_6_3 div_6_6 mod_7; omega
    have div_7_3 : (6 * k + 7) / 3 = 2 * k + 2 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6 mod_1 div_1_2 div_1_3 div_1_6 mod_2 div_2_2 div_2_3 div_2_6 mod_3 div_3_2 div_3_3 div_3_6 mod_4 div_4_2 div_4_3 div_4_6 mod_5 div_5_2 div_5_3 div_5_6 mod_6 div_6_2 div_6_3 div_6_6 mod_7 div_7_2; omega
    have div_7_6 : (6 * k + 7) / 6 = k + 1 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6 mod_1 div_1_2 div_1_3 div_1_6 mod_2 div_2_2 div_2_3 div_2_6 mod_3 div_3_2 div_3_3 div_3_6 mod_4 div_4_2 div_4_3 div_4_6 mod_5 div_5_2 div_5_3 div_5_6 mod_6 div_6_2 div_6_3 div_6_6 mod_7 div_7_2 div_7_3; omega
    have mod_8 : (6 * k + 8) % 6 = 2 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6 mod_1 div_1_2 div_1_3 div_1_6 mod_2 div_2_2 div_2_3 div_2_6 mod_3 div_3_2 div_3_3 div_3_6 mod_4 div_4_2 div_4_3 div_4_6 mod_5 div_5_2 div_5_3 div_5_6 mod_6 div_6_2 div_6_3 div_6_6 mod_7 div_7_2 div_7_3 div_7_6; omega
    have div_8_2 : (6 * k + 8) / 2 = 3 * k + 4 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6 mod_1 div_1_2 div_1_3 div_1_6 mod_2 div_2_2 div_2_3 div_2_6 mod_3 div_3_2 div_3_3 div_3_6 mod_4 div_4_2 div_4_3 div_4_6 mod_5 div_5_2 div_5_3 div_5_6 mod_6 div_6_2 div_6_3 div_6_6 mod_7 div_7_2 div_7_3 div_7_6 mod_8; omega
    have div_8_3 : (6 * k + 8) / 3 = 2 * k + 2 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6 mod_1 div_1_2 div_1_3 div_1_6 mod_2 div_2_2 div_2_3 div_2_6 mod_3 div_3_2 div_3_3 div_3_6 mod_4 div_4_2 div_4_3 div_4_6 mod_5 div_5_2 div_5_3 div_5_6 mod_6 div_6_2 div_6_3 div_6_6 mod_7 div_7_2 div_7_3 div_7_6 mod_8 div_8_2; omega
    have div_8_6 : (6 * k + 8) / 6 = k + 1 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6 mod_1 div_1_2 div_1_3 div_1_6 mod_2 div_2_2 div_2_3 div_2_6 mod_3 div_3_2 div_3_3 div_3_6 mod_4 div_4_2 div_4_3 div_4_6 mod_5 div_5_2 div_5_3 div_5_6 mod_6 div_6_2 div_6_3 div_6_6 mod_7 div_7_2 div_7_3 div_7_6 mod_8 div_8_2 div_8_3; omega
    have mod_9 : (6 * k + 9) % 6 = 3 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6 mod_1 div_1_2 div_1_3 div_1_6 mod_2 div_2_2 div_2_3 div_2_6 mod_3 div_3_2 div_3_3 div_3_6 mod_4 div_4_2 div_4_3 div_4_6 mod_5 div_5_2 div_5_3 div_5_6 mod_6 div_6_2 div_6_3 div_6_6 mod_7 div_7_2 div_7_3 div_7_6 mod_8 div_8_2 div_8_3 div_8_6; omega
    have div_9_2 : (6 * k + 9) / 2 = 3 * k + 4 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6 mod_1 div_1_2 div_1_3 div_1_6 mod_2 div_2_2 div_2_3 div_2_6 mod_3 div_3_2 div_3_3 div_3_6 mod_4 div_4_2 div_4_3 div_4_6 mod_5 div_5_2 div_5_3 div_5_6 mod_6 div_6_2 div_6_3 div_6_6 mod_7 div_7_2 div_7_3 div_7_6 mod_8 div_8_2 div_8_3 div_8_6 mod_9; omega
    have div_9_3 : (6 * k + 9) / 3 = 2 * k + 3 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6 mod_1 div_1_2 div_1_3 div_1_6 mod_2 div_2_2 div_2_3 div_2_6 mod_3 div_3_2 div_3_3 div_3_6 mod_4 div_4_2 div_4_3 div_4_6 mod_5 div_5_2 div_5_3 div_5_6 mod_6 div_6_2 div_6_3 div_6_6 mod_7 div_7_2 div_7_3 div_7_6 mod_8 div_8_2 div_8_3 div_8_6 mod_9 div_9_2; omega
    have div_9_6 : (6 * k + 9) / 6 = k + 1 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6 mod_1 div_1_2 div_1_3 div_1_6 mod_2 div_2_2 div_2_3 div_2_6 mod_3 div_3_2 div_3_3 div_3_6 mod_4 div_4_2 div_4_3 div_4_6 mod_5 div_5_2 div_5_3 div_5_6 mod_6 div_6_2 div_6_3 div_6_6 mod_7 div_7_2 div_7_3 div_7_6 mod_8 div_8_2 div_8_3 div_8_6 mod_9 div_9_2 div_9_3; omega
    have mod_10 : (6 * k + 10) % 6 = 4 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6 mod_1 div_1_2 div_1_3 div_1_6 mod_2 div_2_2 div_2_3 div_2_6 mod_3 div_3_2 div_3_3 div_3_6 mod_4 div_4_2 div_4_3 div_4_6 mod_5 div_5_2 div_5_3 div_5_6 mod_6 div_6_2 div_6_3 div_6_6 mod_7 div_7_2 div_7_3 div_7_6 mod_8 div_8_2 div_8_3 div_8_6 mod_9 div_9_2 div_9_3 div_9_6; omega
    have div_10_2 : (6 * k + 10) / 2 = 3 * k + 5 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6 mod_1 div_1_2 div_1_3 div_1_6 mod_2 div_2_2 div_2_3 div_2_6 mod_3 div_3_2 div_3_3 div_3_6 mod_4 div_4_2 div_4_3 div_4_6 mod_5 div_5_2 div_5_3 div_5_6 mod_6 div_6_2 div_6_3 div_6_6 mod_7 div_7_2 div_7_3 div_7_6 mod_8 div_8_2 div_8_3 div_8_6 mod_9 div_9_2 div_9_3 div_9_6 mod_10; omega
    have div_10_3 : (6 * k + 10) / 3 = 2 * k + 3 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6 mod_1 div_1_2 div_1_3 div_1_6 mod_2 div_2_2 div_2_3 div_2_6 mod_3 div_3_2 div_3_3 div_3_6 mod_4 div_4_2 div_4_3 div_4_6 mod_5 div_5_2 div_5_3 div_5_6 mod_6 div_6_2 div_6_3 div_6_6 mod_7 div_7_2 div_7_3 div_7_6 mod_8 div_8_2 div_8_3 div_8_6 mod_9 div_9_2 div_9_3 div_9_6 mod_10 div_10_2; omega
    have div_10_6 : (6 * k + 10) / 6 = k + 1 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6 mod_1 div_1_2 div_1_3 div_1_6 mod_2 div_2_2 div_2_3 div_2_6 mod_3 div_3_2 div_3_3 div_3_6 mod_4 div_4_2 div_4_3 div_4_6 mod_5 div_5_2 div_5_3 div_5_6 mod_6 div_6_2 div_6_3 div_6_6 mod_7 div_7_2 div_7_3 div_7_6 mod_8 div_8_2 div_8_3 div_8_6 mod_9 div_9_2 div_9_3 div_9_6 mod_10 div_10_2 div_10_3; omega
    have mod_11 : (6 * k + 11) % 6 = 5 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6 mod_1 div_1_2 div_1_3 div_1_6 mod_2 div_2_2 div_2_3 div_2_6 mod_3 div_3_2 div_3_3 div_3_6 mod_4 div_4_2 div_4_3 div_4_6 mod_5 div_5_2 div_5_3 div_5_6 mod_6 div_6_2 div_6_3 div_6_6 mod_7 div_7_2 div_7_3 div_7_6 mod_8 div_8_2 div_8_3 div_8_6 mod_9 div_9_2 div_9_3 div_9_6 mod_10 div_10_2 div_10_3 div_10_6; omega
    have div_11_2 : (6 * k + 11) / 2 = 3 * k + 5 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6 mod_1 div_1_2 div_1_3 div_1_6 mod_2 div_2_2 div_2_3 div_2_6 mod_3 div_3_2 div_3_3 div_3_6 mod_4 div_4_2 div_4_3 div_4_6 mod_5 div_5_2 div_5_3 div_5_6 mod_6 div_6_2 div_6_3 div_6_6 mod_7 div_7_2 div_7_3 div_7_6 mod_8 div_8_2 div_8_3 div_8_6 mod_9 div_9_2 div_9_3 div_9_6 mod_10 div_10_2 div_10_3 div_10_6 mod_11; omega
    have div_11_3 : (6 * k + 11) / 3 = 2 * k + 3 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6 mod_1 div_1_2 div_1_3 div_1_6 mod_2 div_2_2 div_2_3 div_2_6 mod_3 div_3_2 div_3_3 div_3_6 mod_4 div_4_2 div_4_3 div_4_6 mod_5 div_5_2 div_5_3 div_5_6 mod_6 div_6_2 div_6_3 div_6_6 mod_7 div_7_2 div_7_3 div_7_6 mod_8 div_8_2 div_8_3 div_8_6 mod_9 div_9_2 div_9_3 div_9_6 mod_10 div_10_2 div_10_3 div_10_6 mod_11 div_11_2; omega
    have div_11_6 : (6 * k + 11) / 6 = k + 1 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6 mod_1 div_1_2 div_1_3 div_1_6 mod_2 div_2_2 div_2_3 div_2_6 mod_3 div_3_2 div_3_3 div_3_6 mod_4 div_4_2 div_4_3 div_4_6 mod_5 div_5_2 div_5_3 div_5_6 mod_6 div_6_2 div_6_3 div_6_6 mod_7 div_7_2 div_7_3 div_7_6 mod_8 div_8_2 div_8_3 div_8_6 mod_9 div_9_2 div_9_3 div_9_6 mod_10 div_10_2 div_10_3 div_10_6 mod_11 div_11_2 div_11_3; omega
    have ite_0_0 (u v : Nat) : (if (0 : Nat) = 0 then u else v) = u := ite_eq_left (by decide)
    have ite_0_1 (u v : Nat) : (if (0 : Nat) = 1 then u else v) = v := ite_eq_right (by decide)
    have ite_0_2 (u v : Nat) : (if (0 : Nat) = 2 then u else v) = v := ite_eq_right (by decide)
    have ite_0_3 (u v : Nat) : (if (0 : Nat) = 3 then u else v) = v := ite_eq_right (by decide)
    have ite_0_4 (u v : Nat) : (if (0 : Nat) = 4 then u else v) = v := ite_eq_right (by decide)
    have ite_0_5 (u v : Nat) : (if (0 : Nat) = 5 then u else v) = v := ite_eq_right (by decide)
    have ite_1_0 (u v : Nat) : (if (1 : Nat) = 0 then u else v) = v := ite_eq_right (by decide)
    have ite_1_1 (u v : Nat) : (if (1 : Nat) = 1 then u else v) = u := ite_eq_left (by decide)
    have ite_1_2 (u v : Nat) : (if (1 : Nat) = 2 then u else v) = v := ite_eq_right (by decide)
    have ite_1_3 (u v : Nat) : (if (1 : Nat) = 3 then u else v) = v := ite_eq_right (by decide)
    have ite_1_4 (u v : Nat) : (if (1 : Nat) = 4 then u else v) = v := ite_eq_right (by decide)
    have ite_1_5 (u v : Nat) : (if (1 : Nat) = 5 then u else v) = v := ite_eq_right (by decide)
    have ite_2_0 (u v : Nat) : (if (2 : Nat) = 0 then u else v) = v := ite_eq_right (by decide)
    have ite_2_1 (u v : Nat) : (if (2 : Nat) = 1 then u else v) = v := ite_eq_right (by decide)
    have ite_2_2 (u v : Nat) : (if (2 : Nat) = 2 then u else v) = u := ite_eq_left (by decide)
    have ite_2_3 (u v : Nat) : (if (2 : Nat) = 3 then u else v) = v := ite_eq_right (by decide)
    have ite_2_4 (u v : Nat) : (if (2 : Nat) = 4 then u else v) = v := ite_eq_right (by decide)
    have ite_2_5 (u v : Nat) : (if (2 : Nat) = 5 then u else v) = v := ite_eq_right (by decide)
    have ite_3_0 (u v : Nat) : (if (3 : Nat) = 0 then u else v) = v := ite_eq_right (by decide)
    have ite_3_1 (u v : Nat) : (if (3 : Nat) = 1 then u else v) = v := ite_eq_right (by decide)
    have ite_3_2 (u v : Nat) : (if (3 : Nat) = 2 then u else v) = v := ite_eq_right (by decide)
    have ite_3_3 (u v : Nat) : (if (3 : Nat) = 3 then u else v) = u := ite_eq_left (by decide)
    have ite_3_4 (u v : Nat) : (if (3 : Nat) = 4 then u else v) = v := ite_eq_right (by decide)
    have ite_3_5 (u v : Nat) : (if (3 : Nat) = 5 then u else v) = v := ite_eq_right (by decide)
    have ite_4_0 (u v : Nat) : (if (4 : Nat) = 0 then u else v) = v := ite_eq_right (by decide)
    have ite_4_1 (u v : Nat) : (if (4 : Nat) = 1 then u else v) = v := ite_eq_right (by decide)
    have ite_4_2 (u v : Nat) : (if (4 : Nat) = 2 then u else v) = v := ite_eq_right (by decide)
    have ite_4_3 (u v : Nat) : (if (4 : Nat) = 3 then u else v) = v := ite_eq_right (by decide)
    have ite_4_4 (u v : Nat) : (if (4 : Nat) = 4 then u else v) = u := ite_eq_left (by decide)
    have ite_4_5 (u v : Nat) : (if (4 : Nat) = 5 then u else v) = v := ite_eq_right (by decide)
    have ite_5_0 (u v : Nat) : (if (5 : Nat) = 0 then u else v) = v := ite_eq_right (by decide)
    have ite_5_1 (u v : Nat) : (if (5 : Nat) = 1 then u else v) = v := ite_eq_right (by decide)
    have ite_5_2 (u v : Nat) : (if (5 : Nat) = 2 then u else v) = v := ite_eq_right (by decide)
    have ite_5_3 (u v : Nat) : (if (5 : Nat) = 3 then u else v) = v := ite_eq_right (by decide)
    have ite_5_4 (u v : Nat) : (if (5 : Nat) = 4 then u else v) = v := ite_eq_right (by decide)
    have ite_5_5 (u v : Nat) : (if (5 : Nat) = 5 then u else v) = u := ite_eq_left (by decide)
    rw [show 6 * (k + 1) = 6 * k + 6 by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6 mod_1 div_1_2 div_1_3 div_1_6 mod_2 div_2_2 div_2_3 div_2_6 mod_3 div_3_2 div_3_3 div_3_6 mod_4 div_4_2 div_4_3 div_4_6 mod_5 div_5_2 div_5_3 div_5_6 mod_6 div_6_2 div_6_3 div_6_6 mod_7 div_7_2 div_7_3 div_7_6 mod_8 div_8_2 div_8_3 div_8_6 mod_9 div_9_2 div_9_3 div_9_6 mod_10 div_10_2 div_10_3 div_10_6 mod_11 div_11_2 div_11_3 div_11_6 ite_0_0 ite_0_1 ite_0_2 ite_0_3 ite_0_4 ite_0_5 ite_1_0 ite_1_1 ite_1_2 ite_1_3 ite_1_4 ite_1_5 ite_2_0 ite_2_1 ite_2_2 ite_2_3 ite_2_4 ite_2_5 ite_3_0 ite_3_1 ite_3_2 ite_3_3 ite_3_4 ite_3_5 ite_4_0 ite_4_1 ite_4_2 ite_4_3 ite_4_4 ite_4_5 ite_5_0 ite_5_1 ite_5_2 ite_5_3 ite_5_4 ite_5_5; omega]
    simp only [braidedMeter, ih_0, ih_1, ih_2, ih_3, ih_4, ih_5, square, ite_yes, ite_no, mod_0, div_0_2, div_0_3, div_0_6, mod_1, div_1_2, div_1_3, div_1_6, mod_2, div_2_2, div_2_3, div_2_6, mod_3, div_3_2, div_3_3, div_3_6, mod_4, div_4_2, div_4_3, div_4_6, mod_5, div_5_2, div_5_3, div_5_6, mod_6, div_6_2, div_6_3, div_6_6, mod_7, div_7_2, div_7_3, div_7_6, mod_8, div_8_2, div_8_3, div_8_6, mod_9, div_9_2, div_9_3, div_9_6, mod_10, div_10_2, div_10_3, div_10_6, mod_11, div_11_2, div_11_3, div_11_6, ite_0_0, ite_0_1, ite_0_2, ite_0_3, ite_0_4, ite_0_5, ite_1_0, ite_1_1, ite_1_2, ite_1_3, ite_1_4, ite_1_5, ite_2_0, ite_2_1, ite_2_2, ite_2_3, ite_2_4, ite_2_5, ite_3_0, ite_3_1, ite_3_2, ite_3_3, ite_3_4, ite_3_5, ite_4_0, ite_4_1, ite_4_2, ite_4_3, ite_4_4, ite_4_5, ite_5_0, ite_5_1, ite_5_2, ite_5_3, ite_5_4, ite_5_5, costPairs, Nat.add_zero, Nat.zero_add, Nat.mul_zero, Nat.mul_one, Nat.zero_mul, Nat.one_mul, Nat.sub_self, Nat.sub_zero, Nat.mul_succ, true_and, and_true, Nat.add_assoc, Nat.mul_add, Nat.add_mul] <;> (clear square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6 mod_1 div_1_2 div_1_3 div_1_6 mod_2 div_2_2 div_2_3 div_2_6 mod_3 div_3_2 div_3_3 div_3_6 mod_4 div_4_2 div_4_3 div_4_6 mod_5 div_5_2 div_5_3 div_5_6 mod_6 div_6_2 div_6_3 div_6_6 mod_7 div_7_2 div_7_3 div_7_6 mod_8 div_8_2 div_8_3 div_8_6 mod_9 div_9_2 div_9_3 div_9_6 mod_10 div_10_2 div_10_3 div_10_6 mod_11 div_11_2 div_11_3 div_11_6 ite_0_0 ite_0_1 ite_0_2 ite_0_3 ite_0_4 ite_0_5 ite_1_0 ite_1_1 ite_1_2 ite_1_3 ite_1_4 ite_1_5 ite_2_0 ite_2_1 ite_2_2 ite_2_3 ite_2_4 ite_2_5 ite_3_0 ite_3_1 ite_3_2 ite_3_3 ite_3_4 ite_3_5 ite_4_0 ite_4_1 ite_4_2 ite_4_3 ite_4_4 ite_4_5 ite_5_0 ite_5_1 ite_5_2 ite_5_3 ite_5_4 ite_5_5; omega)

theorem stride_first_braidedMeter_m6 (n : Nat) : braidedMeter n = if n % 6 = 0 then 41 * (n / 6) + 72 * (costPairs (n / 6)) else if n % 6 = 1 then 1 + 53 * (n / 6) + 72 * (costPairs (n / 6)) else if n % 6 = 2 then 5 + 65 * (n / 6) + 72 * (costPairs (n / 6)) else if n % 6 = 3 then 11 + 77 * (n / 6) + 72 * (costPairs (n / 6)) else if n % 6 = 4 then 19 + 89 * (n / 6) + 72 * (costPairs (n / 6)) else 28 + 101 * (n / 6) + 72 * (costPairs (n / 6)) := by
  have hm : n % 6 < 6 := Nat.mod_lt n (by decide)
  have hr : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  rcases hr with h | h | h | h | h | h
  · have hn : n = 6 * (n / 6) + 0 := by omega
    simpa [h] using (congrArg braidedMeter hn).trans (stride_first_braidedMeter_m6_residue (n / 6)).1
  · have hn : n = 6 * (n / 6) + 1 := by omega
    simpa [h] using (congrArg braidedMeter hn).trans (stride_first_braidedMeter_m6_residue (n / 6)).2.1
  · have hn : n = 6 * (n / 6) + 2 := by omega
    simpa [h] using (congrArg braidedMeter hn).trans (stride_first_braidedMeter_m6_residue (n / 6)).2.2.1
  · have hn : n = 6 * (n / 6) + 3 := by omega
    simpa [h] using (congrArg braidedMeter hn).trans (stride_first_braidedMeter_m6_residue (n / 6)).2.2.2.1
  · have hn : n = 6 * (n / 6) + 4 := by omega
    simpa [h] using (congrArg braidedMeter hn).trans (stride_first_braidedMeter_m6_residue (n / 6)).2.2.2.2.1
  · have hn : n = 6 * (n / 6) + 5 := by omega
    simpa [h] using (congrArg braidedMeter hn).trans (stride_first_braidedMeter_m6_residue (n / 6)).2.2.2.2.2

theorem stride_first_seventhFee_m1_sentinel : ¬ (seventhFee 31 = (31 + 2 * (costPairs 31))) := by decide

theorem stride_first_seventhFee_m2_stride : ¬ (seventhFee 7 + 3 * seventhFee 3 = 3 * seventhFee 5 + seventhFee 1) := by decide

theorem stride_first_seventhFee_m3_stride : ¬ (seventhFee 9 + 3 * seventhFee 3 = 3 * seventhFee 6 + seventhFee 0) := by decide

theorem stride_first_seventhFee_m4_stride : ¬ (seventhFee 12 + 3 * seventhFee 4 = 3 * seventhFee 8 + seventhFee 0) := by decide

theorem stride_first_seventhFee_m5_stride : ¬ (seventhFee 15 + 3 * seventhFee 5 = 3 * seventhFee 10 + seventhFee 0) := by decide

theorem stride_first_seventhFee_m6_stride : ¬ (seventhFee 18 + 3 * seventhFee 6 = 3 * seventhFee 12 + seventhFee 0) := by decide

theorem stride_first_seventhFee_m7_residue (k : Nat) : seventhFee (7 * k) = 50 * k + 98 * (costPairs k) ∧ seventhFee (7 * k + 1) = 1 + 64 * k + 98 * (costPairs k) ∧ seventhFee (7 * k + 2) = 4 + 78 * k + 98 * (costPairs k) ∧ seventhFee (7 * k + 3) = 9 + 92 * k + 98 * (costPairs k) ∧ seventhFee (7 * k + 4) = 16 + 106 * k + 98 * (costPairs k) ∧ seventhFee (7 * k + 5) = 25 + 120 * k + 98 * (costPairs k) ∧ seventhFee (7 * k + 6) = 36 + 134 * k + 98 * (costPairs k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rcases ih with ⟨ih_0, ih_1, ih_2, ih_3, ih_4, ih_5, ih_6⟩
    have square : (7 * k) * (7 * k) = 7 * 7 * (k + 2 * costPairs k) := residue_scaled_square 7 k
    have ite_yes (u v : Nat) : (if True then u else v) = u := rfl
    have ite_no (u v : Nat) : (if False then u else v) = v := rfl
    have mod_0 : (7 * k) % 7 = 0 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 square ite_yes ite_no; omega
    have div_0_7 : (7 * k) / 7 = k + 0 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 square ite_yes ite_no mod_0; omega
    have mod_1 : (7 * k + 1) % 7 = 1 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 square ite_yes ite_no mod_0 div_0_7; omega
    have div_1_7 : (7 * k + 1) / 7 = k + 0 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 square ite_yes ite_no mod_0 div_0_7 mod_1; omega
    have mod_2 : (7 * k + 2) % 7 = 2 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 square ite_yes ite_no mod_0 div_0_7 mod_1 div_1_7; omega
    have div_2_7 : (7 * k + 2) / 7 = k + 0 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 square ite_yes ite_no mod_0 div_0_7 mod_1 div_1_7 mod_2; omega
    have mod_3 : (7 * k + 3) % 7 = 3 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 square ite_yes ite_no mod_0 div_0_7 mod_1 div_1_7 mod_2 div_2_7; omega
    have div_3_7 : (7 * k + 3) / 7 = k + 0 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 square ite_yes ite_no mod_0 div_0_7 mod_1 div_1_7 mod_2 div_2_7 mod_3; omega
    have mod_4 : (7 * k + 4) % 7 = 4 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 square ite_yes ite_no mod_0 div_0_7 mod_1 div_1_7 mod_2 div_2_7 mod_3 div_3_7; omega
    have div_4_7 : (7 * k + 4) / 7 = k + 0 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 square ite_yes ite_no mod_0 div_0_7 mod_1 div_1_7 mod_2 div_2_7 mod_3 div_3_7 mod_4; omega
    have mod_5 : (7 * k + 5) % 7 = 5 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 square ite_yes ite_no mod_0 div_0_7 mod_1 div_1_7 mod_2 div_2_7 mod_3 div_3_7 mod_4 div_4_7; omega
    have div_5_7 : (7 * k + 5) / 7 = k + 0 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 square ite_yes ite_no mod_0 div_0_7 mod_1 div_1_7 mod_2 div_2_7 mod_3 div_3_7 mod_4 div_4_7 mod_5; omega
    have mod_6 : (7 * k + 6) % 7 = 6 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 square ite_yes ite_no mod_0 div_0_7 mod_1 div_1_7 mod_2 div_2_7 mod_3 div_3_7 mod_4 div_4_7 mod_5 div_5_7; omega
    have div_6_7 : (7 * k + 6) / 7 = k + 0 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 square ite_yes ite_no mod_0 div_0_7 mod_1 div_1_7 mod_2 div_2_7 mod_3 div_3_7 mod_4 div_4_7 mod_5 div_5_7 mod_6; omega
    have mod_7 : (7 * k + 7) % 7 = 0 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 square ite_yes ite_no mod_0 div_0_7 mod_1 div_1_7 mod_2 div_2_7 mod_3 div_3_7 mod_4 div_4_7 mod_5 div_5_7 mod_6 div_6_7; omega
    have div_7_7 : (7 * k + 7) / 7 = k + 1 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 square ite_yes ite_no mod_0 div_0_7 mod_1 div_1_7 mod_2 div_2_7 mod_3 div_3_7 mod_4 div_4_7 mod_5 div_5_7 mod_6 div_6_7 mod_7; omega
    have mod_8 : (7 * k + 8) % 7 = 1 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 square ite_yes ite_no mod_0 div_0_7 mod_1 div_1_7 mod_2 div_2_7 mod_3 div_3_7 mod_4 div_4_7 mod_5 div_5_7 mod_6 div_6_7 mod_7 div_7_7; omega
    have div_8_7 : (7 * k + 8) / 7 = k + 1 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 square ite_yes ite_no mod_0 div_0_7 mod_1 div_1_7 mod_2 div_2_7 mod_3 div_3_7 mod_4 div_4_7 mod_5 div_5_7 mod_6 div_6_7 mod_7 div_7_7 mod_8; omega
    have mod_9 : (7 * k + 9) % 7 = 2 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 square ite_yes ite_no mod_0 div_0_7 mod_1 div_1_7 mod_2 div_2_7 mod_3 div_3_7 mod_4 div_4_7 mod_5 div_5_7 mod_6 div_6_7 mod_7 div_7_7 mod_8 div_8_7; omega
    have div_9_7 : (7 * k + 9) / 7 = k + 1 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 square ite_yes ite_no mod_0 div_0_7 mod_1 div_1_7 mod_2 div_2_7 mod_3 div_3_7 mod_4 div_4_7 mod_5 div_5_7 mod_6 div_6_7 mod_7 div_7_7 mod_8 div_8_7 mod_9; omega
    have mod_10 : (7 * k + 10) % 7 = 3 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 square ite_yes ite_no mod_0 div_0_7 mod_1 div_1_7 mod_2 div_2_7 mod_3 div_3_7 mod_4 div_4_7 mod_5 div_5_7 mod_6 div_6_7 mod_7 div_7_7 mod_8 div_8_7 mod_9 div_9_7; omega
    have div_10_7 : (7 * k + 10) / 7 = k + 1 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 square ite_yes ite_no mod_0 div_0_7 mod_1 div_1_7 mod_2 div_2_7 mod_3 div_3_7 mod_4 div_4_7 mod_5 div_5_7 mod_6 div_6_7 mod_7 div_7_7 mod_8 div_8_7 mod_9 div_9_7 mod_10; omega
    have mod_11 : (7 * k + 11) % 7 = 4 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 square ite_yes ite_no mod_0 div_0_7 mod_1 div_1_7 mod_2 div_2_7 mod_3 div_3_7 mod_4 div_4_7 mod_5 div_5_7 mod_6 div_6_7 mod_7 div_7_7 mod_8 div_8_7 mod_9 div_9_7 mod_10 div_10_7; omega
    have div_11_7 : (7 * k + 11) / 7 = k + 1 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 square ite_yes ite_no mod_0 div_0_7 mod_1 div_1_7 mod_2 div_2_7 mod_3 div_3_7 mod_4 div_4_7 mod_5 div_5_7 mod_6 div_6_7 mod_7 div_7_7 mod_8 div_8_7 mod_9 div_9_7 mod_10 div_10_7 mod_11; omega
    have mod_12 : (7 * k + 12) % 7 = 5 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 square ite_yes ite_no mod_0 div_0_7 mod_1 div_1_7 mod_2 div_2_7 mod_3 div_3_7 mod_4 div_4_7 mod_5 div_5_7 mod_6 div_6_7 mod_7 div_7_7 mod_8 div_8_7 mod_9 div_9_7 mod_10 div_10_7 mod_11 div_11_7; omega
    have div_12_7 : (7 * k + 12) / 7 = k + 1 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 square ite_yes ite_no mod_0 div_0_7 mod_1 div_1_7 mod_2 div_2_7 mod_3 div_3_7 mod_4 div_4_7 mod_5 div_5_7 mod_6 div_6_7 mod_7 div_7_7 mod_8 div_8_7 mod_9 div_9_7 mod_10 div_10_7 mod_11 div_11_7 mod_12; omega
    have mod_13 : (7 * k + 13) % 7 = 6 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 square ite_yes ite_no mod_0 div_0_7 mod_1 div_1_7 mod_2 div_2_7 mod_3 div_3_7 mod_4 div_4_7 mod_5 div_5_7 mod_6 div_6_7 mod_7 div_7_7 mod_8 div_8_7 mod_9 div_9_7 mod_10 div_10_7 mod_11 div_11_7 mod_12 div_12_7; omega
    have div_13_7 : (7 * k + 13) / 7 = k + 1 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 square ite_yes ite_no mod_0 div_0_7 mod_1 div_1_7 mod_2 div_2_7 mod_3 div_3_7 mod_4 div_4_7 mod_5 div_5_7 mod_6 div_6_7 mod_7 div_7_7 mod_8 div_8_7 mod_9 div_9_7 mod_10 div_10_7 mod_11 div_11_7 mod_12 div_12_7 mod_13; omega
    have ite_0_0 (u v : Nat) : (if (0 : Nat) = 0 then u else v) = u := ite_eq_left (by decide)
    have ite_0_1 (u v : Nat) : (if (0 : Nat) = 1 then u else v) = v := ite_eq_right (by decide)
    have ite_0_2 (u v : Nat) : (if (0 : Nat) = 2 then u else v) = v := ite_eq_right (by decide)
    have ite_0_3 (u v : Nat) : (if (0 : Nat) = 3 then u else v) = v := ite_eq_right (by decide)
    have ite_0_4 (u v : Nat) : (if (0 : Nat) = 4 then u else v) = v := ite_eq_right (by decide)
    have ite_0_5 (u v : Nat) : (if (0 : Nat) = 5 then u else v) = v := ite_eq_right (by decide)
    have ite_0_6 (u v : Nat) : (if (0 : Nat) = 6 then u else v) = v := ite_eq_right (by decide)
    have ite_1_0 (u v : Nat) : (if (1 : Nat) = 0 then u else v) = v := ite_eq_right (by decide)
    have ite_1_1 (u v : Nat) : (if (1 : Nat) = 1 then u else v) = u := ite_eq_left (by decide)
    have ite_1_2 (u v : Nat) : (if (1 : Nat) = 2 then u else v) = v := ite_eq_right (by decide)
    have ite_1_3 (u v : Nat) : (if (1 : Nat) = 3 then u else v) = v := ite_eq_right (by decide)
    have ite_1_4 (u v : Nat) : (if (1 : Nat) = 4 then u else v) = v := ite_eq_right (by decide)
    have ite_1_5 (u v : Nat) : (if (1 : Nat) = 5 then u else v) = v := ite_eq_right (by decide)
    have ite_1_6 (u v : Nat) : (if (1 : Nat) = 6 then u else v) = v := ite_eq_right (by decide)
    have ite_2_0 (u v : Nat) : (if (2 : Nat) = 0 then u else v) = v := ite_eq_right (by decide)
    have ite_2_1 (u v : Nat) : (if (2 : Nat) = 1 then u else v) = v := ite_eq_right (by decide)
    have ite_2_2 (u v : Nat) : (if (2 : Nat) = 2 then u else v) = u := ite_eq_left (by decide)
    have ite_2_3 (u v : Nat) : (if (2 : Nat) = 3 then u else v) = v := ite_eq_right (by decide)
    have ite_2_4 (u v : Nat) : (if (2 : Nat) = 4 then u else v) = v := ite_eq_right (by decide)
    have ite_2_5 (u v : Nat) : (if (2 : Nat) = 5 then u else v) = v := ite_eq_right (by decide)
    have ite_2_6 (u v : Nat) : (if (2 : Nat) = 6 then u else v) = v := ite_eq_right (by decide)
    have ite_3_0 (u v : Nat) : (if (3 : Nat) = 0 then u else v) = v := ite_eq_right (by decide)
    have ite_3_1 (u v : Nat) : (if (3 : Nat) = 1 then u else v) = v := ite_eq_right (by decide)
    have ite_3_2 (u v : Nat) : (if (3 : Nat) = 2 then u else v) = v := ite_eq_right (by decide)
    have ite_3_3 (u v : Nat) : (if (3 : Nat) = 3 then u else v) = u := ite_eq_left (by decide)
    have ite_3_4 (u v : Nat) : (if (3 : Nat) = 4 then u else v) = v := ite_eq_right (by decide)
    have ite_3_5 (u v : Nat) : (if (3 : Nat) = 5 then u else v) = v := ite_eq_right (by decide)
    have ite_3_6 (u v : Nat) : (if (3 : Nat) = 6 then u else v) = v := ite_eq_right (by decide)
    have ite_4_0 (u v : Nat) : (if (4 : Nat) = 0 then u else v) = v := ite_eq_right (by decide)
    have ite_4_1 (u v : Nat) : (if (4 : Nat) = 1 then u else v) = v := ite_eq_right (by decide)
    have ite_4_2 (u v : Nat) : (if (4 : Nat) = 2 then u else v) = v := ite_eq_right (by decide)
    have ite_4_3 (u v : Nat) : (if (4 : Nat) = 3 then u else v) = v := ite_eq_right (by decide)
    have ite_4_4 (u v : Nat) : (if (4 : Nat) = 4 then u else v) = u := ite_eq_left (by decide)
    have ite_4_5 (u v : Nat) : (if (4 : Nat) = 5 then u else v) = v := ite_eq_right (by decide)
    have ite_4_6 (u v : Nat) : (if (4 : Nat) = 6 then u else v) = v := ite_eq_right (by decide)
    have ite_5_0 (u v : Nat) : (if (5 : Nat) = 0 then u else v) = v := ite_eq_right (by decide)
    have ite_5_1 (u v : Nat) : (if (5 : Nat) = 1 then u else v) = v := ite_eq_right (by decide)
    have ite_5_2 (u v : Nat) : (if (5 : Nat) = 2 then u else v) = v := ite_eq_right (by decide)
    have ite_5_3 (u v : Nat) : (if (5 : Nat) = 3 then u else v) = v := ite_eq_right (by decide)
    have ite_5_4 (u v : Nat) : (if (5 : Nat) = 4 then u else v) = v := ite_eq_right (by decide)
    have ite_5_5 (u v : Nat) : (if (5 : Nat) = 5 then u else v) = u := ite_eq_left (by decide)
    have ite_5_6 (u v : Nat) : (if (5 : Nat) = 6 then u else v) = v := ite_eq_right (by decide)
    have ite_6_0 (u v : Nat) : (if (6 : Nat) = 0 then u else v) = v := ite_eq_right (by decide)
    have ite_6_1 (u v : Nat) : (if (6 : Nat) = 1 then u else v) = v := ite_eq_right (by decide)
    have ite_6_2 (u v : Nat) : (if (6 : Nat) = 2 then u else v) = v := ite_eq_right (by decide)
    have ite_6_3 (u v : Nat) : (if (6 : Nat) = 3 then u else v) = v := ite_eq_right (by decide)
    have ite_6_4 (u v : Nat) : (if (6 : Nat) = 4 then u else v) = v := ite_eq_right (by decide)
    have ite_6_5 (u v : Nat) : (if (6 : Nat) = 5 then u else v) = v := ite_eq_right (by decide)
    have ite_6_6 (u v : Nat) : (if (6 : Nat) = 6 then u else v) = u := ite_eq_left (by decide)
    rw [show 7 * (k + 1) = 7 * k + 7 by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 square ite_yes ite_no mod_0 div_0_7 mod_1 div_1_7 mod_2 div_2_7 mod_3 div_3_7 mod_4 div_4_7 mod_5 div_5_7 mod_6 div_6_7 mod_7 div_7_7 mod_8 div_8_7 mod_9 div_9_7 mod_10 div_10_7 mod_11 div_11_7 mod_12 div_12_7 mod_13 div_13_7 ite_0_0 ite_0_1 ite_0_2 ite_0_3 ite_0_4 ite_0_5 ite_0_6 ite_1_0 ite_1_1 ite_1_2 ite_1_3 ite_1_4 ite_1_5 ite_1_6 ite_2_0 ite_2_1 ite_2_2 ite_2_3 ite_2_4 ite_2_5 ite_2_6 ite_3_0 ite_3_1 ite_3_2 ite_3_3 ite_3_4 ite_3_5 ite_3_6 ite_4_0 ite_4_1 ite_4_2 ite_4_3 ite_4_4 ite_4_5 ite_4_6 ite_5_0 ite_5_1 ite_5_2 ite_5_3 ite_5_4 ite_5_5 ite_5_6 ite_6_0 ite_6_1 ite_6_2 ite_6_3 ite_6_4 ite_6_5 ite_6_6; omega]
    simp only [seventhFee, ih_0, ih_1, ih_2, ih_3, ih_4, ih_5, ih_6, square, ite_yes, ite_no, mod_0, div_0_7, mod_1, div_1_7, mod_2, div_2_7, mod_3, div_3_7, mod_4, div_4_7, mod_5, div_5_7, mod_6, div_6_7, mod_7, div_7_7, mod_8, div_8_7, mod_9, div_9_7, mod_10, div_10_7, mod_11, div_11_7, mod_12, div_12_7, mod_13, div_13_7, ite_0_0, ite_0_1, ite_0_2, ite_0_3, ite_0_4, ite_0_5, ite_0_6, ite_1_0, ite_1_1, ite_1_2, ite_1_3, ite_1_4, ite_1_5, ite_1_6, ite_2_0, ite_2_1, ite_2_2, ite_2_3, ite_2_4, ite_2_5, ite_2_6, ite_3_0, ite_3_1, ite_3_2, ite_3_3, ite_3_4, ite_3_5, ite_3_6, ite_4_0, ite_4_1, ite_4_2, ite_4_3, ite_4_4, ite_4_5, ite_4_6, ite_5_0, ite_5_1, ite_5_2, ite_5_3, ite_5_4, ite_5_5, ite_5_6, ite_6_0, ite_6_1, ite_6_2, ite_6_3, ite_6_4, ite_6_5, ite_6_6, costPairs, Nat.add_zero, Nat.zero_add, Nat.mul_zero, Nat.mul_one, Nat.zero_mul, Nat.one_mul, Nat.sub_self, Nat.sub_zero, Nat.mul_succ, true_and, and_true, Nat.add_assoc, Nat.mul_add, Nat.add_mul] <;> (clear square ite_yes ite_no mod_0 div_0_7 mod_1 div_1_7 mod_2 div_2_7 mod_3 div_3_7 mod_4 div_4_7 mod_5 div_5_7 mod_6 div_6_7 mod_7 div_7_7 mod_8 div_8_7 mod_9 div_9_7 mod_10 div_10_7 mod_11 div_11_7 mod_12 div_12_7 mod_13 div_13_7 ite_0_0 ite_0_1 ite_0_2 ite_0_3 ite_0_4 ite_0_5 ite_0_6 ite_1_0 ite_1_1 ite_1_2 ite_1_3 ite_1_4 ite_1_5 ite_1_6 ite_2_0 ite_2_1 ite_2_2 ite_2_3 ite_2_4 ite_2_5 ite_2_6 ite_3_0 ite_3_1 ite_3_2 ite_3_3 ite_3_4 ite_3_5 ite_3_6 ite_4_0 ite_4_1 ite_4_2 ite_4_3 ite_4_4 ite_4_5 ite_4_6 ite_5_0 ite_5_1 ite_5_2 ite_5_3 ite_5_4 ite_5_5 ite_5_6 ite_6_0 ite_6_1 ite_6_2 ite_6_3 ite_6_4 ite_6_5 ite_6_6; omega)

theorem stride_first_seventhFee_m7 (n : Nat) : seventhFee n = if n % 7 = 0 then 50 * (n / 7) + 98 * (costPairs (n / 7)) else if n % 7 = 1 then 1 + 64 * (n / 7) + 98 * (costPairs (n / 7)) else if n % 7 = 2 then 4 + 78 * (n / 7) + 98 * (costPairs (n / 7)) else if n % 7 = 3 then 9 + 92 * (n / 7) + 98 * (costPairs (n / 7)) else if n % 7 = 4 then 16 + 106 * (n / 7) + 98 * (costPairs (n / 7)) else if n % 7 = 5 then 25 + 120 * (n / 7) + 98 * (costPairs (n / 7)) else 36 + 134 * (n / 7) + 98 * (costPairs (n / 7)) := by
  have hm : n % 7 < 7 := Nat.mod_lt n (by decide)
  have hr : n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 3 ∨ n % 7 = 4 ∨ n % 7 = 5 ∨ n % 7 = 6 := by omega
  rcases hr with h | h | h | h | h | h | h
  · have hn : n = 7 * (n / 7) + 0 := by omega
    simpa [h] using (congrArg seventhFee hn).trans (stride_first_seventhFee_m7_residue (n / 7)).1
  · have hn : n = 7 * (n / 7) + 1 := by omega
    simpa [h] using (congrArg seventhFee hn).trans (stride_first_seventhFee_m7_residue (n / 7)).2.1
  · have hn : n = 7 * (n / 7) + 2 := by omega
    simpa [h] using (congrArg seventhFee hn).trans (stride_first_seventhFee_m7_residue (n / 7)).2.2.1
  · have hn : n = 7 * (n / 7) + 3 := by omega
    simpa [h] using (congrArg seventhFee hn).trans (stride_first_seventhFee_m7_residue (n / 7)).2.2.2.1
  · have hn : n = 7 * (n / 7) + 4 := by omega
    simpa [h] using (congrArg seventhFee hn).trans (stride_first_seventhFee_m7_residue (n / 7)).2.2.2.2.1
  · have hn : n = 7 * (n / 7) + 5 := by omega
    simpa [h] using (congrArg seventhFee hn).trans (stride_first_seventhFee_m7_residue (n / 7)).2.2.2.2.2.1
  · have hn : n = 7 * (n / 7) + 6 := by omega
    simpa [h] using (congrArg seventhFee hn).trans (stride_first_seventhFee_m7_residue (n / 7)).2.2.2.2.2.2

theorem stride_first_eighthMeter_m1_sentinel : ¬ (eighthMeter 31 = (31 + 2 * (costPairs 31))) := by decide

theorem stride_first_eighthMeter_m2_sentinel : ¬ (eighthMeter 31 = (if 31 % 2 = 0 then 4 * (31 / 2) + 8 * (costPairs (31 / 2)) else 1 + 8 * (31 / 2) + 8 * (costPairs (31 / 2)))) := by decide

theorem stride_first_eighthMeter_m3_stride : ¬ (eighthMeter 9 + 3 * eighthMeter 3 = 3 * eighthMeter 6 + eighthMeter 0) := by decide

theorem stride_first_eighthMeter_m4_stride : ¬ (eighthMeter 12 + 3 * eighthMeter 4 = 3 * eighthMeter 8 + eighthMeter 0) := by decide

theorem stride_first_eighthMeter_m5_stride : ¬ (eighthMeter 15 + 3 * eighthMeter 5 = 3 * eighthMeter 10 + eighthMeter 0) := by decide

theorem stride_first_eighthMeter_m6_stride : ¬ (eighthMeter 18 + 3 * eighthMeter 6 = 3 * eighthMeter 12 + eighthMeter 0) := by decide

theorem stride_first_eighthMeter_m7_stride : ¬ (eighthMeter 21 + 3 * eighthMeter 7 = 3 * eighthMeter 14 + eighthMeter 0) := by decide

theorem stride_first_eighthMeter_m8_residue (k : Nat) : eighthMeter (8 * k) = 65 * k + 128 * (costPairs k) ∧ eighthMeter (8 * k + 1) = 1 + 81 * k + 128 * (costPairs k) ∧ eighthMeter (8 * k + 2) = 4 + 97 * k + 128 * (costPairs k) ∧ eighthMeter (8 * k + 3) = 9 + 113 * k + 128 * (costPairs k) ∧ eighthMeter (8 * k + 4) = 16 + 129 * k + 128 * (costPairs k) ∧ eighthMeter (8 * k + 5) = 25 + 145 * k + 128 * (costPairs k) ∧ eighthMeter (8 * k + 6) = 36 + 161 * k + 128 * (costPairs k) ∧ eighthMeter (8 * k + 7) = 49 + 177 * k + 128 * (costPairs k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rcases ih with ⟨ih_0, ih_1, ih_2, ih_3, ih_4, ih_5, ih_6, ih_7⟩
    have square : (8 * k) * (8 * k) = 8 * 8 * (k + 2 * costPairs k) := residue_scaled_square 8 k
    have ite_yes (u v : Nat) : (if True then u else v) = u := rfl
    have ite_no (u v : Nat) : (if False then u else v) = v := rfl
    have mod_0 : (8 * k) % 8 = 0 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no; omega
    have div_0_2 : (8 * k) / 2 = 4 * k + 0 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0; omega
    have div_0_4 : (8 * k) / 4 = 2 * k + 0 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2; omega
    have div_0_8 : (8 * k) / 8 = k + 0 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4; omega
    have mod_1 : (8 * k + 1) % 8 = 1 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8; omega
    have div_1_2 : (8 * k + 1) / 2 = 4 * k + 0 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1; omega
    have div_1_4 : (8 * k + 1) / 4 = 2 * k + 0 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2; omega
    have div_1_8 : (8 * k + 1) / 8 = k + 0 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4; omega
    have mod_2 : (8 * k + 2) % 8 = 2 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8; omega
    have div_2_2 : (8 * k + 2) / 2 = 4 * k + 1 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2; omega
    have div_2_4 : (8 * k + 2) / 4 = 2 * k + 0 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2; omega
    have div_2_8 : (8 * k + 2) / 8 = k + 0 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4; omega
    have mod_3 : (8 * k + 3) % 8 = 3 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8; omega
    have div_3_2 : (8 * k + 3) / 2 = 4 * k + 1 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3; omega
    have div_3_4 : (8 * k + 3) / 4 = 2 * k + 0 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2; omega
    have div_3_8 : (8 * k + 3) / 8 = k + 0 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4; omega
    have mod_4 : (8 * k + 4) % 8 = 4 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8; omega
    have div_4_2 : (8 * k + 4) / 2 = 4 * k + 2 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4; omega
    have div_4_4 : (8 * k + 4) / 4 = 2 * k + 1 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2; omega
    have div_4_8 : (8 * k + 4) / 8 = k + 0 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4; omega
    have mod_5 : (8 * k + 5) % 8 = 5 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8; omega
    have div_5_2 : (8 * k + 5) / 2 = 4 * k + 2 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8 mod_5; omega
    have div_5_4 : (8 * k + 5) / 4 = 2 * k + 1 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8 mod_5 div_5_2; omega
    have div_5_8 : (8 * k + 5) / 8 = k + 0 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8 mod_5 div_5_2 div_5_4; omega
    have mod_6 : (8 * k + 6) % 8 = 6 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8 mod_5 div_5_2 div_5_4 div_5_8; omega
    have div_6_2 : (8 * k + 6) / 2 = 4 * k + 3 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8 mod_5 div_5_2 div_5_4 div_5_8 mod_6; omega
    have div_6_4 : (8 * k + 6) / 4 = 2 * k + 1 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8 mod_5 div_5_2 div_5_4 div_5_8 mod_6 div_6_2; omega
    have div_6_8 : (8 * k + 6) / 8 = k + 0 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8 mod_5 div_5_2 div_5_4 div_5_8 mod_6 div_6_2 div_6_4; omega
    have mod_7 : (8 * k + 7) % 8 = 7 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8 mod_5 div_5_2 div_5_4 div_5_8 mod_6 div_6_2 div_6_4 div_6_8; omega
    have div_7_2 : (8 * k + 7) / 2 = 4 * k + 3 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8 mod_5 div_5_2 div_5_4 div_5_8 mod_6 div_6_2 div_6_4 div_6_8 mod_7; omega
    have div_7_4 : (8 * k + 7) / 4 = 2 * k + 1 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8 mod_5 div_5_2 div_5_4 div_5_8 mod_6 div_6_2 div_6_4 div_6_8 mod_7 div_7_2; omega
    have div_7_8 : (8 * k + 7) / 8 = k + 0 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8 mod_5 div_5_2 div_5_4 div_5_8 mod_6 div_6_2 div_6_4 div_6_8 mod_7 div_7_2 div_7_4; omega
    have mod_8 : (8 * k + 8) % 8 = 0 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8 mod_5 div_5_2 div_5_4 div_5_8 mod_6 div_6_2 div_6_4 div_6_8 mod_7 div_7_2 div_7_4 div_7_8; omega
    have div_8_2 : (8 * k + 8) / 2 = 4 * k + 4 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8 mod_5 div_5_2 div_5_4 div_5_8 mod_6 div_6_2 div_6_4 div_6_8 mod_7 div_7_2 div_7_4 div_7_8 mod_8; omega
    have div_8_4 : (8 * k + 8) / 4 = 2 * k + 2 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8 mod_5 div_5_2 div_5_4 div_5_8 mod_6 div_6_2 div_6_4 div_6_8 mod_7 div_7_2 div_7_4 div_7_8 mod_8 div_8_2; omega
    have div_8_8 : (8 * k + 8) / 8 = k + 1 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8 mod_5 div_5_2 div_5_4 div_5_8 mod_6 div_6_2 div_6_4 div_6_8 mod_7 div_7_2 div_7_4 div_7_8 mod_8 div_8_2 div_8_4; omega
    have mod_9 : (8 * k + 9) % 8 = 1 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8 mod_5 div_5_2 div_5_4 div_5_8 mod_6 div_6_2 div_6_4 div_6_8 mod_7 div_7_2 div_7_4 div_7_8 mod_8 div_8_2 div_8_4 div_8_8; omega
    have div_9_2 : (8 * k + 9) / 2 = 4 * k + 4 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8 mod_5 div_5_2 div_5_4 div_5_8 mod_6 div_6_2 div_6_4 div_6_8 mod_7 div_7_2 div_7_4 div_7_8 mod_8 div_8_2 div_8_4 div_8_8 mod_9; omega
    have div_9_4 : (8 * k + 9) / 4 = 2 * k + 2 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8 mod_5 div_5_2 div_5_4 div_5_8 mod_6 div_6_2 div_6_4 div_6_8 mod_7 div_7_2 div_7_4 div_7_8 mod_8 div_8_2 div_8_4 div_8_8 mod_9 div_9_2; omega
    have div_9_8 : (8 * k + 9) / 8 = k + 1 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8 mod_5 div_5_2 div_5_4 div_5_8 mod_6 div_6_2 div_6_4 div_6_8 mod_7 div_7_2 div_7_4 div_7_8 mod_8 div_8_2 div_8_4 div_8_8 mod_9 div_9_2 div_9_4; omega
    have mod_10 : (8 * k + 10) % 8 = 2 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8 mod_5 div_5_2 div_5_4 div_5_8 mod_6 div_6_2 div_6_4 div_6_8 mod_7 div_7_2 div_7_4 div_7_8 mod_8 div_8_2 div_8_4 div_8_8 mod_9 div_9_2 div_9_4 div_9_8; omega
    have div_10_2 : (8 * k + 10) / 2 = 4 * k + 5 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8 mod_5 div_5_2 div_5_4 div_5_8 mod_6 div_6_2 div_6_4 div_6_8 mod_7 div_7_2 div_7_4 div_7_8 mod_8 div_8_2 div_8_4 div_8_8 mod_9 div_9_2 div_9_4 div_9_8 mod_10; omega
    have div_10_4 : (8 * k + 10) / 4 = 2 * k + 2 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8 mod_5 div_5_2 div_5_4 div_5_8 mod_6 div_6_2 div_6_4 div_6_8 mod_7 div_7_2 div_7_4 div_7_8 mod_8 div_8_2 div_8_4 div_8_8 mod_9 div_9_2 div_9_4 div_9_8 mod_10 div_10_2; omega
    have div_10_8 : (8 * k + 10) / 8 = k + 1 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8 mod_5 div_5_2 div_5_4 div_5_8 mod_6 div_6_2 div_6_4 div_6_8 mod_7 div_7_2 div_7_4 div_7_8 mod_8 div_8_2 div_8_4 div_8_8 mod_9 div_9_2 div_9_4 div_9_8 mod_10 div_10_2 div_10_4; omega
    have mod_11 : (8 * k + 11) % 8 = 3 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8 mod_5 div_5_2 div_5_4 div_5_8 mod_6 div_6_2 div_6_4 div_6_8 mod_7 div_7_2 div_7_4 div_7_8 mod_8 div_8_2 div_8_4 div_8_8 mod_9 div_9_2 div_9_4 div_9_8 mod_10 div_10_2 div_10_4 div_10_8; omega
    have div_11_2 : (8 * k + 11) / 2 = 4 * k + 5 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8 mod_5 div_5_2 div_5_4 div_5_8 mod_6 div_6_2 div_6_4 div_6_8 mod_7 div_7_2 div_7_4 div_7_8 mod_8 div_8_2 div_8_4 div_8_8 mod_9 div_9_2 div_9_4 div_9_8 mod_10 div_10_2 div_10_4 div_10_8 mod_11; omega
    have div_11_4 : (8 * k + 11) / 4 = 2 * k + 2 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8 mod_5 div_5_2 div_5_4 div_5_8 mod_6 div_6_2 div_6_4 div_6_8 mod_7 div_7_2 div_7_4 div_7_8 mod_8 div_8_2 div_8_4 div_8_8 mod_9 div_9_2 div_9_4 div_9_8 mod_10 div_10_2 div_10_4 div_10_8 mod_11 div_11_2; omega
    have div_11_8 : (8 * k + 11) / 8 = k + 1 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8 mod_5 div_5_2 div_5_4 div_5_8 mod_6 div_6_2 div_6_4 div_6_8 mod_7 div_7_2 div_7_4 div_7_8 mod_8 div_8_2 div_8_4 div_8_8 mod_9 div_9_2 div_9_4 div_9_8 mod_10 div_10_2 div_10_4 div_10_8 mod_11 div_11_2 div_11_4; omega
    have mod_12 : (8 * k + 12) % 8 = 4 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8 mod_5 div_5_2 div_5_4 div_5_8 mod_6 div_6_2 div_6_4 div_6_8 mod_7 div_7_2 div_7_4 div_7_8 mod_8 div_8_2 div_8_4 div_8_8 mod_9 div_9_2 div_9_4 div_9_8 mod_10 div_10_2 div_10_4 div_10_8 mod_11 div_11_2 div_11_4 div_11_8; omega
    have div_12_2 : (8 * k + 12) / 2 = 4 * k + 6 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8 mod_5 div_5_2 div_5_4 div_5_8 mod_6 div_6_2 div_6_4 div_6_8 mod_7 div_7_2 div_7_4 div_7_8 mod_8 div_8_2 div_8_4 div_8_8 mod_9 div_9_2 div_9_4 div_9_8 mod_10 div_10_2 div_10_4 div_10_8 mod_11 div_11_2 div_11_4 div_11_8 mod_12; omega
    have div_12_4 : (8 * k + 12) / 4 = 2 * k + 3 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8 mod_5 div_5_2 div_5_4 div_5_8 mod_6 div_6_2 div_6_4 div_6_8 mod_7 div_7_2 div_7_4 div_7_8 mod_8 div_8_2 div_8_4 div_8_8 mod_9 div_9_2 div_9_4 div_9_8 mod_10 div_10_2 div_10_4 div_10_8 mod_11 div_11_2 div_11_4 div_11_8 mod_12 div_12_2; omega
    have div_12_8 : (8 * k + 12) / 8 = k + 1 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8 mod_5 div_5_2 div_5_4 div_5_8 mod_6 div_6_2 div_6_4 div_6_8 mod_7 div_7_2 div_7_4 div_7_8 mod_8 div_8_2 div_8_4 div_8_8 mod_9 div_9_2 div_9_4 div_9_8 mod_10 div_10_2 div_10_4 div_10_8 mod_11 div_11_2 div_11_4 div_11_8 mod_12 div_12_2 div_12_4; omega
    have mod_13 : (8 * k + 13) % 8 = 5 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8 mod_5 div_5_2 div_5_4 div_5_8 mod_6 div_6_2 div_6_4 div_6_8 mod_7 div_7_2 div_7_4 div_7_8 mod_8 div_8_2 div_8_4 div_8_8 mod_9 div_9_2 div_9_4 div_9_8 mod_10 div_10_2 div_10_4 div_10_8 mod_11 div_11_2 div_11_4 div_11_8 mod_12 div_12_2 div_12_4 div_12_8; omega
    have div_13_2 : (8 * k + 13) / 2 = 4 * k + 6 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8 mod_5 div_5_2 div_5_4 div_5_8 mod_6 div_6_2 div_6_4 div_6_8 mod_7 div_7_2 div_7_4 div_7_8 mod_8 div_8_2 div_8_4 div_8_8 mod_9 div_9_2 div_9_4 div_9_8 mod_10 div_10_2 div_10_4 div_10_8 mod_11 div_11_2 div_11_4 div_11_8 mod_12 div_12_2 div_12_4 div_12_8 mod_13; omega
    have div_13_4 : (8 * k + 13) / 4 = 2 * k + 3 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8 mod_5 div_5_2 div_5_4 div_5_8 mod_6 div_6_2 div_6_4 div_6_8 mod_7 div_7_2 div_7_4 div_7_8 mod_8 div_8_2 div_8_4 div_8_8 mod_9 div_9_2 div_9_4 div_9_8 mod_10 div_10_2 div_10_4 div_10_8 mod_11 div_11_2 div_11_4 div_11_8 mod_12 div_12_2 div_12_4 div_12_8 mod_13 div_13_2; omega
    have div_13_8 : (8 * k + 13) / 8 = k + 1 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8 mod_5 div_5_2 div_5_4 div_5_8 mod_6 div_6_2 div_6_4 div_6_8 mod_7 div_7_2 div_7_4 div_7_8 mod_8 div_8_2 div_8_4 div_8_8 mod_9 div_9_2 div_9_4 div_9_8 mod_10 div_10_2 div_10_4 div_10_8 mod_11 div_11_2 div_11_4 div_11_8 mod_12 div_12_2 div_12_4 div_12_8 mod_13 div_13_2 div_13_4; omega
    have mod_14 : (8 * k + 14) % 8 = 6 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8 mod_5 div_5_2 div_5_4 div_5_8 mod_6 div_6_2 div_6_4 div_6_8 mod_7 div_7_2 div_7_4 div_7_8 mod_8 div_8_2 div_8_4 div_8_8 mod_9 div_9_2 div_9_4 div_9_8 mod_10 div_10_2 div_10_4 div_10_8 mod_11 div_11_2 div_11_4 div_11_8 mod_12 div_12_2 div_12_4 div_12_8 mod_13 div_13_2 div_13_4 div_13_8; omega
    have div_14_2 : (8 * k + 14) / 2 = 4 * k + 7 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8 mod_5 div_5_2 div_5_4 div_5_8 mod_6 div_6_2 div_6_4 div_6_8 mod_7 div_7_2 div_7_4 div_7_8 mod_8 div_8_2 div_8_4 div_8_8 mod_9 div_9_2 div_9_4 div_9_8 mod_10 div_10_2 div_10_4 div_10_8 mod_11 div_11_2 div_11_4 div_11_8 mod_12 div_12_2 div_12_4 div_12_8 mod_13 div_13_2 div_13_4 div_13_8 mod_14; omega
    have div_14_4 : (8 * k + 14) / 4 = 2 * k + 3 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8 mod_5 div_5_2 div_5_4 div_5_8 mod_6 div_6_2 div_6_4 div_6_8 mod_7 div_7_2 div_7_4 div_7_8 mod_8 div_8_2 div_8_4 div_8_8 mod_9 div_9_2 div_9_4 div_9_8 mod_10 div_10_2 div_10_4 div_10_8 mod_11 div_11_2 div_11_4 div_11_8 mod_12 div_12_2 div_12_4 div_12_8 mod_13 div_13_2 div_13_4 div_13_8 mod_14 div_14_2; omega
    have div_14_8 : (8 * k + 14) / 8 = k + 1 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8 mod_5 div_5_2 div_5_4 div_5_8 mod_6 div_6_2 div_6_4 div_6_8 mod_7 div_7_2 div_7_4 div_7_8 mod_8 div_8_2 div_8_4 div_8_8 mod_9 div_9_2 div_9_4 div_9_8 mod_10 div_10_2 div_10_4 div_10_8 mod_11 div_11_2 div_11_4 div_11_8 mod_12 div_12_2 div_12_4 div_12_8 mod_13 div_13_2 div_13_4 div_13_8 mod_14 div_14_2 div_14_4; omega
    have mod_15 : (8 * k + 15) % 8 = 7 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8 mod_5 div_5_2 div_5_4 div_5_8 mod_6 div_6_2 div_6_4 div_6_8 mod_7 div_7_2 div_7_4 div_7_8 mod_8 div_8_2 div_8_4 div_8_8 mod_9 div_9_2 div_9_4 div_9_8 mod_10 div_10_2 div_10_4 div_10_8 mod_11 div_11_2 div_11_4 div_11_8 mod_12 div_12_2 div_12_4 div_12_8 mod_13 div_13_2 div_13_4 div_13_8 mod_14 div_14_2 div_14_4 div_14_8; omega
    have div_15_2 : (8 * k + 15) / 2 = 4 * k + 7 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8 mod_5 div_5_2 div_5_4 div_5_8 mod_6 div_6_2 div_6_4 div_6_8 mod_7 div_7_2 div_7_4 div_7_8 mod_8 div_8_2 div_8_4 div_8_8 mod_9 div_9_2 div_9_4 div_9_8 mod_10 div_10_2 div_10_4 div_10_8 mod_11 div_11_2 div_11_4 div_11_8 mod_12 div_12_2 div_12_4 div_12_8 mod_13 div_13_2 div_13_4 div_13_8 mod_14 div_14_2 div_14_4 div_14_8 mod_15; omega
    have div_15_4 : (8 * k + 15) / 4 = 2 * k + 3 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8 mod_5 div_5_2 div_5_4 div_5_8 mod_6 div_6_2 div_6_4 div_6_8 mod_7 div_7_2 div_7_4 div_7_8 mod_8 div_8_2 div_8_4 div_8_8 mod_9 div_9_2 div_9_4 div_9_8 mod_10 div_10_2 div_10_4 div_10_8 mod_11 div_11_2 div_11_4 div_11_8 mod_12 div_12_2 div_12_4 div_12_8 mod_13 div_13_2 div_13_4 div_13_8 mod_14 div_14_2 div_14_4 div_14_8 mod_15 div_15_2; omega
    have div_15_8 : (8 * k + 15) / 8 = k + 1 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8 mod_5 div_5_2 div_5_4 div_5_8 mod_6 div_6_2 div_6_4 div_6_8 mod_7 div_7_2 div_7_4 div_7_8 mod_8 div_8_2 div_8_4 div_8_8 mod_9 div_9_2 div_9_4 div_9_8 mod_10 div_10_2 div_10_4 div_10_8 mod_11 div_11_2 div_11_4 div_11_8 mod_12 div_12_2 div_12_4 div_12_8 mod_13 div_13_2 div_13_4 div_13_8 mod_14 div_14_2 div_14_4 div_14_8 mod_15 div_15_2 div_15_4; omega
    have ite_0_0 (u v : Nat) : (if (0 : Nat) = 0 then u else v) = u := ite_eq_left (by decide)
    have ite_0_1 (u v : Nat) : (if (0 : Nat) = 1 then u else v) = v := ite_eq_right (by decide)
    have ite_0_2 (u v : Nat) : (if (0 : Nat) = 2 then u else v) = v := ite_eq_right (by decide)
    have ite_0_3 (u v : Nat) : (if (0 : Nat) = 3 then u else v) = v := ite_eq_right (by decide)
    have ite_0_4 (u v : Nat) : (if (0 : Nat) = 4 then u else v) = v := ite_eq_right (by decide)
    have ite_0_5 (u v : Nat) : (if (0 : Nat) = 5 then u else v) = v := ite_eq_right (by decide)
    have ite_0_6 (u v : Nat) : (if (0 : Nat) = 6 then u else v) = v := ite_eq_right (by decide)
    have ite_0_7 (u v : Nat) : (if (0 : Nat) = 7 then u else v) = v := ite_eq_right (by decide)
    have ite_1_0 (u v : Nat) : (if (1 : Nat) = 0 then u else v) = v := ite_eq_right (by decide)
    have ite_1_1 (u v : Nat) : (if (1 : Nat) = 1 then u else v) = u := ite_eq_left (by decide)
    have ite_1_2 (u v : Nat) : (if (1 : Nat) = 2 then u else v) = v := ite_eq_right (by decide)
    have ite_1_3 (u v : Nat) : (if (1 : Nat) = 3 then u else v) = v := ite_eq_right (by decide)
    have ite_1_4 (u v : Nat) : (if (1 : Nat) = 4 then u else v) = v := ite_eq_right (by decide)
    have ite_1_5 (u v : Nat) : (if (1 : Nat) = 5 then u else v) = v := ite_eq_right (by decide)
    have ite_1_6 (u v : Nat) : (if (1 : Nat) = 6 then u else v) = v := ite_eq_right (by decide)
    have ite_1_7 (u v : Nat) : (if (1 : Nat) = 7 then u else v) = v := ite_eq_right (by decide)
    have ite_2_0 (u v : Nat) : (if (2 : Nat) = 0 then u else v) = v := ite_eq_right (by decide)
    have ite_2_1 (u v : Nat) : (if (2 : Nat) = 1 then u else v) = v := ite_eq_right (by decide)
    have ite_2_2 (u v : Nat) : (if (2 : Nat) = 2 then u else v) = u := ite_eq_left (by decide)
    have ite_2_3 (u v : Nat) : (if (2 : Nat) = 3 then u else v) = v := ite_eq_right (by decide)
    have ite_2_4 (u v : Nat) : (if (2 : Nat) = 4 then u else v) = v := ite_eq_right (by decide)
    have ite_2_5 (u v : Nat) : (if (2 : Nat) = 5 then u else v) = v := ite_eq_right (by decide)
    have ite_2_6 (u v : Nat) : (if (2 : Nat) = 6 then u else v) = v := ite_eq_right (by decide)
    have ite_2_7 (u v : Nat) : (if (2 : Nat) = 7 then u else v) = v := ite_eq_right (by decide)
    have ite_3_0 (u v : Nat) : (if (3 : Nat) = 0 then u else v) = v := ite_eq_right (by decide)
    have ite_3_1 (u v : Nat) : (if (3 : Nat) = 1 then u else v) = v := ite_eq_right (by decide)
    have ite_3_2 (u v : Nat) : (if (3 : Nat) = 2 then u else v) = v := ite_eq_right (by decide)
    have ite_3_3 (u v : Nat) : (if (3 : Nat) = 3 then u else v) = u := ite_eq_left (by decide)
    have ite_3_4 (u v : Nat) : (if (3 : Nat) = 4 then u else v) = v := ite_eq_right (by decide)
    have ite_3_5 (u v : Nat) : (if (3 : Nat) = 5 then u else v) = v := ite_eq_right (by decide)
    have ite_3_6 (u v : Nat) : (if (3 : Nat) = 6 then u else v) = v := ite_eq_right (by decide)
    have ite_3_7 (u v : Nat) : (if (3 : Nat) = 7 then u else v) = v := ite_eq_right (by decide)
    have ite_4_0 (u v : Nat) : (if (4 : Nat) = 0 then u else v) = v := ite_eq_right (by decide)
    have ite_4_1 (u v : Nat) : (if (4 : Nat) = 1 then u else v) = v := ite_eq_right (by decide)
    have ite_4_2 (u v : Nat) : (if (4 : Nat) = 2 then u else v) = v := ite_eq_right (by decide)
    have ite_4_3 (u v : Nat) : (if (4 : Nat) = 3 then u else v) = v := ite_eq_right (by decide)
    have ite_4_4 (u v : Nat) : (if (4 : Nat) = 4 then u else v) = u := ite_eq_left (by decide)
    have ite_4_5 (u v : Nat) : (if (4 : Nat) = 5 then u else v) = v := ite_eq_right (by decide)
    have ite_4_6 (u v : Nat) : (if (4 : Nat) = 6 then u else v) = v := ite_eq_right (by decide)
    have ite_4_7 (u v : Nat) : (if (4 : Nat) = 7 then u else v) = v := ite_eq_right (by decide)
    have ite_5_0 (u v : Nat) : (if (5 : Nat) = 0 then u else v) = v := ite_eq_right (by decide)
    have ite_5_1 (u v : Nat) : (if (5 : Nat) = 1 then u else v) = v := ite_eq_right (by decide)
    have ite_5_2 (u v : Nat) : (if (5 : Nat) = 2 then u else v) = v := ite_eq_right (by decide)
    have ite_5_3 (u v : Nat) : (if (5 : Nat) = 3 then u else v) = v := ite_eq_right (by decide)
    have ite_5_4 (u v : Nat) : (if (5 : Nat) = 4 then u else v) = v := ite_eq_right (by decide)
    have ite_5_5 (u v : Nat) : (if (5 : Nat) = 5 then u else v) = u := ite_eq_left (by decide)
    have ite_5_6 (u v : Nat) : (if (5 : Nat) = 6 then u else v) = v := ite_eq_right (by decide)
    have ite_5_7 (u v : Nat) : (if (5 : Nat) = 7 then u else v) = v := ite_eq_right (by decide)
    have ite_6_0 (u v : Nat) : (if (6 : Nat) = 0 then u else v) = v := ite_eq_right (by decide)
    have ite_6_1 (u v : Nat) : (if (6 : Nat) = 1 then u else v) = v := ite_eq_right (by decide)
    have ite_6_2 (u v : Nat) : (if (6 : Nat) = 2 then u else v) = v := ite_eq_right (by decide)
    have ite_6_3 (u v : Nat) : (if (6 : Nat) = 3 then u else v) = v := ite_eq_right (by decide)
    have ite_6_4 (u v : Nat) : (if (6 : Nat) = 4 then u else v) = v := ite_eq_right (by decide)
    have ite_6_5 (u v : Nat) : (if (6 : Nat) = 5 then u else v) = v := ite_eq_right (by decide)
    have ite_6_6 (u v : Nat) : (if (6 : Nat) = 6 then u else v) = u := ite_eq_left (by decide)
    have ite_6_7 (u v : Nat) : (if (6 : Nat) = 7 then u else v) = v := ite_eq_right (by decide)
    have ite_7_0 (u v : Nat) : (if (7 : Nat) = 0 then u else v) = v := ite_eq_right (by decide)
    have ite_7_1 (u v : Nat) : (if (7 : Nat) = 1 then u else v) = v := ite_eq_right (by decide)
    have ite_7_2 (u v : Nat) : (if (7 : Nat) = 2 then u else v) = v := ite_eq_right (by decide)
    have ite_7_3 (u v : Nat) : (if (7 : Nat) = 3 then u else v) = v := ite_eq_right (by decide)
    have ite_7_4 (u v : Nat) : (if (7 : Nat) = 4 then u else v) = v := ite_eq_right (by decide)
    have ite_7_5 (u v : Nat) : (if (7 : Nat) = 5 then u else v) = v := ite_eq_right (by decide)
    have ite_7_6 (u v : Nat) : (if (7 : Nat) = 6 then u else v) = v := ite_eq_right (by decide)
    have ite_7_7 (u v : Nat) : (if (7 : Nat) = 7 then u else v) = u := ite_eq_left (by decide)
    rw [show 8 * (k + 1) = 8 * k + 8 by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8 mod_5 div_5_2 div_5_4 div_5_8 mod_6 div_6_2 div_6_4 div_6_8 mod_7 div_7_2 div_7_4 div_7_8 mod_8 div_8_2 div_8_4 div_8_8 mod_9 div_9_2 div_9_4 div_9_8 mod_10 div_10_2 div_10_4 div_10_8 mod_11 div_11_2 div_11_4 div_11_8 mod_12 div_12_2 div_12_4 div_12_8 mod_13 div_13_2 div_13_4 div_13_8 mod_14 div_14_2 div_14_4 div_14_8 mod_15 div_15_2 div_15_4 div_15_8 ite_0_0 ite_0_1 ite_0_2 ite_0_3 ite_0_4 ite_0_5 ite_0_6 ite_0_7 ite_1_0 ite_1_1 ite_1_2 ite_1_3 ite_1_4 ite_1_5 ite_1_6 ite_1_7 ite_2_0 ite_2_1 ite_2_2 ite_2_3 ite_2_4 ite_2_5 ite_2_6 ite_2_7 ite_3_0 ite_3_1 ite_3_2 ite_3_3 ite_3_4 ite_3_5 ite_3_6 ite_3_7 ite_4_0 ite_4_1 ite_4_2 ite_4_3 ite_4_4 ite_4_5 ite_4_6 ite_4_7 ite_5_0 ite_5_1 ite_5_2 ite_5_3 ite_5_4 ite_5_5 ite_5_6 ite_5_7 ite_6_0 ite_6_1 ite_6_2 ite_6_3 ite_6_4 ite_6_5 ite_6_6 ite_6_7 ite_7_0 ite_7_1 ite_7_2 ite_7_3 ite_7_4 ite_7_5 ite_7_6 ite_7_7; omega]
    simp only [eighthMeter, ih_0, ih_1, ih_2, ih_3, ih_4, ih_5, ih_6, ih_7, square, ite_yes, ite_no, mod_0, div_0_2, div_0_4, div_0_8, mod_1, div_1_2, div_1_4, div_1_8, mod_2, div_2_2, div_2_4, div_2_8, mod_3, div_3_2, div_3_4, div_3_8, mod_4, div_4_2, div_4_4, div_4_8, mod_5, div_5_2, div_5_4, div_5_8, mod_6, div_6_2, div_6_4, div_6_8, mod_7, div_7_2, div_7_4, div_7_8, mod_8, div_8_2, div_8_4, div_8_8, mod_9, div_9_2, div_9_4, div_9_8, mod_10, div_10_2, div_10_4, div_10_8, mod_11, div_11_2, div_11_4, div_11_8, mod_12, div_12_2, div_12_4, div_12_8, mod_13, div_13_2, div_13_4, div_13_8, mod_14, div_14_2, div_14_4, div_14_8, mod_15, div_15_2, div_15_4, div_15_8, ite_0_0, ite_0_1, ite_0_2, ite_0_3, ite_0_4, ite_0_5, ite_0_6, ite_0_7, ite_1_0, ite_1_1, ite_1_2, ite_1_3, ite_1_4, ite_1_5, ite_1_6, ite_1_7, ite_2_0, ite_2_1, ite_2_2, ite_2_3, ite_2_4, ite_2_5, ite_2_6, ite_2_7, ite_3_0, ite_3_1, ite_3_2, ite_3_3, ite_3_4, ite_3_5, ite_3_6, ite_3_7, ite_4_0, ite_4_1, ite_4_2, ite_4_3, ite_4_4, ite_4_5, ite_4_6, ite_4_7, ite_5_0, ite_5_1, ite_5_2, ite_5_3, ite_5_4, ite_5_5, ite_5_6, ite_5_7, ite_6_0, ite_6_1, ite_6_2, ite_6_3, ite_6_4, ite_6_5, ite_6_6, ite_6_7, ite_7_0, ite_7_1, ite_7_2, ite_7_3, ite_7_4, ite_7_5, ite_7_6, ite_7_7, costPairs, Nat.add_zero, Nat.zero_add, Nat.mul_zero, Nat.mul_one, Nat.zero_mul, Nat.one_mul, Nat.sub_self, Nat.sub_zero, Nat.mul_succ, true_and, and_true, Nat.add_assoc, Nat.mul_add, Nat.add_mul] <;> (clear square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8 mod_5 div_5_2 div_5_4 div_5_8 mod_6 div_6_2 div_6_4 div_6_8 mod_7 div_7_2 div_7_4 div_7_8 mod_8 div_8_2 div_8_4 div_8_8 mod_9 div_9_2 div_9_4 div_9_8 mod_10 div_10_2 div_10_4 div_10_8 mod_11 div_11_2 div_11_4 div_11_8 mod_12 div_12_2 div_12_4 div_12_8 mod_13 div_13_2 div_13_4 div_13_8 mod_14 div_14_2 div_14_4 div_14_8 mod_15 div_15_2 div_15_4 div_15_8 ite_0_0 ite_0_1 ite_0_2 ite_0_3 ite_0_4 ite_0_5 ite_0_6 ite_0_7 ite_1_0 ite_1_1 ite_1_2 ite_1_3 ite_1_4 ite_1_5 ite_1_6 ite_1_7 ite_2_0 ite_2_1 ite_2_2 ite_2_3 ite_2_4 ite_2_5 ite_2_6 ite_2_7 ite_3_0 ite_3_1 ite_3_2 ite_3_3 ite_3_4 ite_3_5 ite_3_6 ite_3_7 ite_4_0 ite_4_1 ite_4_2 ite_4_3 ite_4_4 ite_4_5 ite_4_6 ite_4_7 ite_5_0 ite_5_1 ite_5_2 ite_5_3 ite_5_4 ite_5_5 ite_5_6 ite_5_7 ite_6_0 ite_6_1 ite_6_2 ite_6_3 ite_6_4 ite_6_5 ite_6_6 ite_6_7 ite_7_0 ite_7_1 ite_7_2 ite_7_3 ite_7_4 ite_7_5 ite_7_6 ite_7_7; omega)

theorem stride_first_eighthMeter_m8 (n : Nat) : eighthMeter n = if n % 8 = 0 then 65 * (n / 8) + 128 * (costPairs (n / 8)) else if n % 8 = 1 then 1 + 81 * (n / 8) + 128 * (costPairs (n / 8)) else if n % 8 = 2 then 4 + 97 * (n / 8) + 128 * (costPairs (n / 8)) else if n % 8 = 3 then 9 + 113 * (n / 8) + 128 * (costPairs (n / 8)) else if n % 8 = 4 then 16 + 129 * (n / 8) + 128 * (costPairs (n / 8)) else if n % 8 = 5 then 25 + 145 * (n / 8) + 128 * (costPairs (n / 8)) else if n % 8 = 6 then 36 + 161 * (n / 8) + 128 * (costPairs (n / 8)) else 49 + 177 * (n / 8) + 128 * (costPairs (n / 8)) := by
  have hm : n % 8 < 8 := Nat.mod_lt n (by decide)
  have hr : n % 8 = 0 ∨ n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 4 ∨ n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7 := by omega
  rcases hr with h | h | h | h | h | h | h | h
  · have hn : n = 8 * (n / 8) + 0 := by omega
    simpa [h] using (congrArg eighthMeter hn).trans (stride_first_eighthMeter_m8_residue (n / 8)).1
  · have hn : n = 8 * (n / 8) + 1 := by omega
    simpa [h] using (congrArg eighthMeter hn).trans (stride_first_eighthMeter_m8_residue (n / 8)).2.1
  · have hn : n = 8 * (n / 8) + 2 := by omega
    simpa [h] using (congrArg eighthMeter hn).trans (stride_first_eighthMeter_m8_residue (n / 8)).2.2.1
  · have hn : n = 8 * (n / 8) + 3 := by omega
    simpa [h] using (congrArg eighthMeter hn).trans (stride_first_eighthMeter_m8_residue (n / 8)).2.2.2.1
  · have hn : n = 8 * (n / 8) + 4 := by omega
    simpa [h] using (congrArg eighthMeter hn).trans (stride_first_eighthMeter_m8_residue (n / 8)).2.2.2.2.1
  · have hn : n = 8 * (n / 8) + 5 := by omega
    simpa [h] using (congrArg eighthMeter hn).trans (stride_first_eighthMeter_m8_residue (n / 8)).2.2.2.2.2.1
  · have hn : n = 8 * (n / 8) + 6 := by omega
    simpa [h] using (congrArg eighthMeter hn).trans (stride_first_eighthMeter_m8_residue (n / 8)).2.2.2.2.2.2.1
  · have hn : n = 8 * (n / 8) + 7 := by omega
    simpa [h] using (congrArg eighthMeter hn).trans (stride_first_eighthMeter_m8_residue (n / 8)).2.2.2.2.2.2.2

theorem stride_first_cubicMeter_m1_stride : ¬ (cubicMeter 3 + 3 * cubicMeter 1 = 3 * cubicMeter 2 + cubicMeter 0) := by decide

theorem stride_first_cubicMeter_m2_stride : ¬ (cubicMeter 6 + 3 * cubicMeter 2 = 3 * cubicMeter 4 + cubicMeter 0) := by decide

theorem stride_first_cubicMeter_m3_stride : ¬ (cubicMeter 9 + 3 * cubicMeter 3 = 3 * cubicMeter 6 + cubicMeter 0) := by decide

theorem stride_first_cubicMeter_m4_stride : ¬ (cubicMeter 12 + 3 * cubicMeter 4 = 3 * cubicMeter 8 + cubicMeter 0) := by decide

theorem stride_first_cubicMeter_m5_stride : ¬ (cubicMeter 15 + 3 * cubicMeter 5 = 3 * cubicMeter 10 + cubicMeter 0) := by decide

theorem stride_first_cubicMeter_m6_stride : ¬ (cubicMeter 18 + 3 * cubicMeter 6 = 3 * cubicMeter 12 + cubicMeter 0) := by decide

theorem stride_first_cubicMeter_m7_stride : ¬ (cubicMeter 21 + 3 * cubicMeter 7 = 3 * cubicMeter 14 + cubicMeter 0) := by decide

theorem stride_first_cubicMeter_m8_stride : ¬ (cubicMeter 24 + 3 * cubicMeter 8 = 3 * cubicMeter 16 + cubicMeter 0) := by decide

theorem prefetch_first_plainCharge_m1 (n : Nat) : plainCharge n = 3 * n + 2 * (costPairs n) := by
  induction n with
  | zero => decide
  | succ n ih => simp only [plainCharge, costPairs, Nat.add_zero, Nat.zero_add, Nat.mul_zero, Nat.mul_one, Nat.zero_mul, Nat.one_mul, Nat.sub_self, Nat.sub_zero, Nat.mul_succ, true_and, and_true] at ih ⊢ <;> omega

theorem prefetch_first_thirdFee_m1_stride : ¬ (thirdFee 3 + 3 * thirdFee 1 = 3 * thirdFee 2 + thirdFee 0) := by decide

theorem prefetch_first_thirdFee_m2_stride : ¬ (thirdFee 6 + 3 * thirdFee 2 = 3 * thirdFee 4 + thirdFee 0) := by decide

theorem prefetch_first_thirdFee_m3_residue (k : Nat) : thirdFee (3 * k) = 10 * k + 18 * (costPairs k) ∧ thirdFee (3 * k + 1) = 1 + 16 * k + 18 * (costPairs k) ∧ thirdFee (3 * k + 2) = 4 + 22 * k + 18 * (costPairs k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rcases ih with ⟨ih_0, ih_1, ih_2⟩
    have square : (3 * k) * (3 * k) = 3 * 3 * (k + 2 * costPairs k) := residue_scaled_square 3 k
    have ite_yes (u v : Nat) : (if True then u else v) = u := rfl
    have ite_no (u v : Nat) : (if False then u else v) = v := rfl
    have mod_0 : (3 * k) % 3 = 0 := by clear ih_0 ih_1 ih_2 square ite_yes ite_no; omega
    have div_0_3 : (3 * k) / 3 = k + 0 := by clear ih_0 ih_1 ih_2 square ite_yes ite_no mod_0; omega
    have mod_1 : (3 * k + 1) % 3 = 1 := by clear ih_0 ih_1 ih_2 square ite_yes ite_no mod_0 div_0_3; omega
    have div_1_3 : (3 * k + 1) / 3 = k + 0 := by clear ih_0 ih_1 ih_2 square ite_yes ite_no mod_0 div_0_3 mod_1; omega
    have mod_2 : (3 * k + 2) % 3 = 2 := by clear ih_0 ih_1 ih_2 square ite_yes ite_no mod_0 div_0_3 mod_1 div_1_3; omega
    have div_2_3 : (3 * k + 2) / 3 = k + 0 := by clear ih_0 ih_1 ih_2 square ite_yes ite_no mod_0 div_0_3 mod_1 div_1_3 mod_2; omega
    have mod_3 : (3 * k + 3) % 3 = 0 := by clear ih_0 ih_1 ih_2 square ite_yes ite_no mod_0 div_0_3 mod_1 div_1_3 mod_2 div_2_3; omega
    have div_3_3 : (3 * k + 3) / 3 = k + 1 := by clear ih_0 ih_1 ih_2 square ite_yes ite_no mod_0 div_0_3 mod_1 div_1_3 mod_2 div_2_3 mod_3; omega
    have mod_4 : (3 * k + 4) % 3 = 1 := by clear ih_0 ih_1 ih_2 square ite_yes ite_no mod_0 div_0_3 mod_1 div_1_3 mod_2 div_2_3 mod_3 div_3_3; omega
    have div_4_3 : (3 * k + 4) / 3 = k + 1 := by clear ih_0 ih_1 ih_2 square ite_yes ite_no mod_0 div_0_3 mod_1 div_1_3 mod_2 div_2_3 mod_3 div_3_3 mod_4; omega
    have mod_5 : (3 * k + 5) % 3 = 2 := by clear ih_0 ih_1 ih_2 square ite_yes ite_no mod_0 div_0_3 mod_1 div_1_3 mod_2 div_2_3 mod_3 div_3_3 mod_4 div_4_3; omega
    have div_5_3 : (3 * k + 5) / 3 = k + 1 := by clear ih_0 ih_1 ih_2 square ite_yes ite_no mod_0 div_0_3 mod_1 div_1_3 mod_2 div_2_3 mod_3 div_3_3 mod_4 div_4_3 mod_5; omega
    have ite_0_0 (u v : Nat) : (if (0 : Nat) = 0 then u else v) = u := ite_eq_left (by decide)
    have ite_0_1 (u v : Nat) : (if (0 : Nat) = 1 then u else v) = v := ite_eq_right (by decide)
    have ite_0_2 (u v : Nat) : (if (0 : Nat) = 2 then u else v) = v := ite_eq_right (by decide)
    have ite_1_0 (u v : Nat) : (if (1 : Nat) = 0 then u else v) = v := ite_eq_right (by decide)
    have ite_1_1 (u v : Nat) : (if (1 : Nat) = 1 then u else v) = u := ite_eq_left (by decide)
    have ite_1_2 (u v : Nat) : (if (1 : Nat) = 2 then u else v) = v := ite_eq_right (by decide)
    have ite_2_0 (u v : Nat) : (if (2 : Nat) = 0 then u else v) = v := ite_eq_right (by decide)
    have ite_2_1 (u v : Nat) : (if (2 : Nat) = 1 then u else v) = v := ite_eq_right (by decide)
    have ite_2_2 (u v : Nat) : (if (2 : Nat) = 2 then u else v) = u := ite_eq_left (by decide)
    rw [show 3 * (k + 1) = 3 * k + 3 by clear ih_0 ih_1 ih_2 square ite_yes ite_no mod_0 div_0_3 mod_1 div_1_3 mod_2 div_2_3 mod_3 div_3_3 mod_4 div_4_3 mod_5 div_5_3 ite_0_0 ite_0_1 ite_0_2 ite_1_0 ite_1_1 ite_1_2 ite_2_0 ite_2_1 ite_2_2; omega]
    simp only [thirdFee, ih_0, ih_1, ih_2, square, ite_yes, ite_no, mod_0, div_0_3, mod_1, div_1_3, mod_2, div_2_3, mod_3, div_3_3, mod_4, div_4_3, mod_5, div_5_3, ite_0_0, ite_0_1, ite_0_2, ite_1_0, ite_1_1, ite_1_2, ite_2_0, ite_2_1, ite_2_2, costPairs, Nat.add_zero, Nat.zero_add, Nat.mul_zero, Nat.mul_one, Nat.zero_mul, Nat.one_mul, Nat.sub_self, Nat.sub_zero, Nat.mul_succ, true_and, and_true, Nat.add_assoc, Nat.mul_add, Nat.add_mul] <;> (clear square ite_yes ite_no mod_0 div_0_3 mod_1 div_1_3 mod_2 div_2_3 mod_3 div_3_3 mod_4 div_4_3 mod_5 div_5_3 ite_0_0 ite_0_1 ite_0_2 ite_1_0 ite_1_1 ite_1_2 ite_2_0 ite_2_1 ite_2_2; omega)

theorem prefetch_first_thirdFee_m3 (n : Nat) : thirdFee n = if n % 3 = 0 then 10 * (n / 3) + 18 * (costPairs (n / 3)) else if n % 3 = 1 then 1 + 16 * (n / 3) + 18 * (costPairs (n / 3)) else 4 + 22 * (n / 3) + 18 * (costPairs (n / 3)) := by
  have hm : n % 3 < 3 := Nat.mod_lt n (by decide)
  have hr : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hr with h | h | h
  · have hn : n = 3 * (n / 3) + 0 := by omega
    simpa [h] using (congrArg thirdFee hn).trans (prefetch_first_thirdFee_m3_residue (n / 3)).1
  · have hn : n = 3 * (n / 3) + 1 := by omega
    simpa [h] using (congrArg thirdFee hn).trans (prefetch_first_thirdFee_m3_residue (n / 3)).2.1
  · have hn : n = 3 * (n / 3) + 2 := by omega
    simpa [h] using (congrArg thirdFee hn).trans (prefetch_first_thirdFee_m3_residue (n / 3)).2.2

theorem prefetch_first_fifthMeter_m1_sentinel : ¬ (fifthMeter 31 = (31 + 2 * (costPairs 31))) := by decide

theorem prefetch_first_fifthMeter_m2_stride : ¬ (fifthMeter 6 + 3 * fifthMeter 2 = 3 * fifthMeter 4 + fifthMeter 0) := by decide

theorem prefetch_first_fifthMeter_m3_stride : ¬ (fifthMeter 9 + 3 * fifthMeter 3 = 3 * fifthMeter 6 + fifthMeter 0) := by decide

theorem prefetch_first_fifthMeter_m4_stride : ¬ (fifthMeter 12 + 3 * fifthMeter 4 = 3 * fifthMeter 8 + fifthMeter 0) := by decide

theorem prefetch_first_fifthMeter_m5_residue (k : Nat) : fifthMeter (5 * k) = 27 * k + 50 * (costPairs k) ∧ fifthMeter (5 * k + 1) = 1 + 37 * k + 50 * (costPairs k) ∧ fifthMeter (5 * k + 2) = 4 + 47 * k + 50 * (costPairs k) ∧ fifthMeter (5 * k + 3) = 9 + 57 * k + 50 * (costPairs k) ∧ fifthMeter (5 * k + 4) = 16 + 67 * k + 50 * (costPairs k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rcases ih with ⟨ih_0, ih_1, ih_2, ih_3, ih_4⟩
    have square : (5 * k) * (5 * k) = 5 * 5 * (k + 2 * costPairs k) := residue_scaled_square 5 k
    have ite_yes (u v : Nat) : (if True then u else v) = u := rfl
    have ite_no (u v : Nat) : (if False then u else v) = v := rfl
    have mod_0 : (5 * k) % 5 = 0 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 square ite_yes ite_no; omega
    have div_0_5 : (5 * k) / 5 = k + 0 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 square ite_yes ite_no mod_0; omega
    have mod_1 : (5 * k + 1) % 5 = 1 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 square ite_yes ite_no mod_0 div_0_5; omega
    have div_1_5 : (5 * k + 1) / 5 = k + 0 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 square ite_yes ite_no mod_0 div_0_5 mod_1; omega
    have mod_2 : (5 * k + 2) % 5 = 2 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 square ite_yes ite_no mod_0 div_0_5 mod_1 div_1_5; omega
    have div_2_5 : (5 * k + 2) / 5 = k + 0 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 square ite_yes ite_no mod_0 div_0_5 mod_1 div_1_5 mod_2; omega
    have mod_3 : (5 * k + 3) % 5 = 3 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 square ite_yes ite_no mod_0 div_0_5 mod_1 div_1_5 mod_2 div_2_5; omega
    have div_3_5 : (5 * k + 3) / 5 = k + 0 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 square ite_yes ite_no mod_0 div_0_5 mod_1 div_1_5 mod_2 div_2_5 mod_3; omega
    have mod_4 : (5 * k + 4) % 5 = 4 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 square ite_yes ite_no mod_0 div_0_5 mod_1 div_1_5 mod_2 div_2_5 mod_3 div_3_5; omega
    have div_4_5 : (5 * k + 4) / 5 = k + 0 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 square ite_yes ite_no mod_0 div_0_5 mod_1 div_1_5 mod_2 div_2_5 mod_3 div_3_5 mod_4; omega
    have mod_5 : (5 * k + 5) % 5 = 0 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 square ite_yes ite_no mod_0 div_0_5 mod_1 div_1_5 mod_2 div_2_5 mod_3 div_3_5 mod_4 div_4_5; omega
    have div_5_5 : (5 * k + 5) / 5 = k + 1 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 square ite_yes ite_no mod_0 div_0_5 mod_1 div_1_5 mod_2 div_2_5 mod_3 div_3_5 mod_4 div_4_5 mod_5; omega
    have mod_6 : (5 * k + 6) % 5 = 1 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 square ite_yes ite_no mod_0 div_0_5 mod_1 div_1_5 mod_2 div_2_5 mod_3 div_3_5 mod_4 div_4_5 mod_5 div_5_5; omega
    have div_6_5 : (5 * k + 6) / 5 = k + 1 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 square ite_yes ite_no mod_0 div_0_5 mod_1 div_1_5 mod_2 div_2_5 mod_3 div_3_5 mod_4 div_4_5 mod_5 div_5_5 mod_6; omega
    have mod_7 : (5 * k + 7) % 5 = 2 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 square ite_yes ite_no mod_0 div_0_5 mod_1 div_1_5 mod_2 div_2_5 mod_3 div_3_5 mod_4 div_4_5 mod_5 div_5_5 mod_6 div_6_5; omega
    have div_7_5 : (5 * k + 7) / 5 = k + 1 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 square ite_yes ite_no mod_0 div_0_5 mod_1 div_1_5 mod_2 div_2_5 mod_3 div_3_5 mod_4 div_4_5 mod_5 div_5_5 mod_6 div_6_5 mod_7; omega
    have mod_8 : (5 * k + 8) % 5 = 3 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 square ite_yes ite_no mod_0 div_0_5 mod_1 div_1_5 mod_2 div_2_5 mod_3 div_3_5 mod_4 div_4_5 mod_5 div_5_5 mod_6 div_6_5 mod_7 div_7_5; omega
    have div_8_5 : (5 * k + 8) / 5 = k + 1 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 square ite_yes ite_no mod_0 div_0_5 mod_1 div_1_5 mod_2 div_2_5 mod_3 div_3_5 mod_4 div_4_5 mod_5 div_5_5 mod_6 div_6_5 mod_7 div_7_5 mod_8; omega
    have mod_9 : (5 * k + 9) % 5 = 4 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 square ite_yes ite_no mod_0 div_0_5 mod_1 div_1_5 mod_2 div_2_5 mod_3 div_3_5 mod_4 div_4_5 mod_5 div_5_5 mod_6 div_6_5 mod_7 div_7_5 mod_8 div_8_5; omega
    have div_9_5 : (5 * k + 9) / 5 = k + 1 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 square ite_yes ite_no mod_0 div_0_5 mod_1 div_1_5 mod_2 div_2_5 mod_3 div_3_5 mod_4 div_4_5 mod_5 div_5_5 mod_6 div_6_5 mod_7 div_7_5 mod_8 div_8_5 mod_9; omega
    have ite_0_0 (u v : Nat) : (if (0 : Nat) = 0 then u else v) = u := ite_eq_left (by decide)
    have ite_0_1 (u v : Nat) : (if (0 : Nat) = 1 then u else v) = v := ite_eq_right (by decide)
    have ite_0_2 (u v : Nat) : (if (0 : Nat) = 2 then u else v) = v := ite_eq_right (by decide)
    have ite_0_3 (u v : Nat) : (if (0 : Nat) = 3 then u else v) = v := ite_eq_right (by decide)
    have ite_0_4 (u v : Nat) : (if (0 : Nat) = 4 then u else v) = v := ite_eq_right (by decide)
    have ite_1_0 (u v : Nat) : (if (1 : Nat) = 0 then u else v) = v := ite_eq_right (by decide)
    have ite_1_1 (u v : Nat) : (if (1 : Nat) = 1 then u else v) = u := ite_eq_left (by decide)
    have ite_1_2 (u v : Nat) : (if (1 : Nat) = 2 then u else v) = v := ite_eq_right (by decide)
    have ite_1_3 (u v : Nat) : (if (1 : Nat) = 3 then u else v) = v := ite_eq_right (by decide)
    have ite_1_4 (u v : Nat) : (if (1 : Nat) = 4 then u else v) = v := ite_eq_right (by decide)
    have ite_2_0 (u v : Nat) : (if (2 : Nat) = 0 then u else v) = v := ite_eq_right (by decide)
    have ite_2_1 (u v : Nat) : (if (2 : Nat) = 1 then u else v) = v := ite_eq_right (by decide)
    have ite_2_2 (u v : Nat) : (if (2 : Nat) = 2 then u else v) = u := ite_eq_left (by decide)
    have ite_2_3 (u v : Nat) : (if (2 : Nat) = 3 then u else v) = v := ite_eq_right (by decide)
    have ite_2_4 (u v : Nat) : (if (2 : Nat) = 4 then u else v) = v := ite_eq_right (by decide)
    have ite_3_0 (u v : Nat) : (if (3 : Nat) = 0 then u else v) = v := ite_eq_right (by decide)
    have ite_3_1 (u v : Nat) : (if (3 : Nat) = 1 then u else v) = v := ite_eq_right (by decide)
    have ite_3_2 (u v : Nat) : (if (3 : Nat) = 2 then u else v) = v := ite_eq_right (by decide)
    have ite_3_3 (u v : Nat) : (if (3 : Nat) = 3 then u else v) = u := ite_eq_left (by decide)
    have ite_3_4 (u v : Nat) : (if (3 : Nat) = 4 then u else v) = v := ite_eq_right (by decide)
    have ite_4_0 (u v : Nat) : (if (4 : Nat) = 0 then u else v) = v := ite_eq_right (by decide)
    have ite_4_1 (u v : Nat) : (if (4 : Nat) = 1 then u else v) = v := ite_eq_right (by decide)
    have ite_4_2 (u v : Nat) : (if (4 : Nat) = 2 then u else v) = v := ite_eq_right (by decide)
    have ite_4_3 (u v : Nat) : (if (4 : Nat) = 3 then u else v) = v := ite_eq_right (by decide)
    have ite_4_4 (u v : Nat) : (if (4 : Nat) = 4 then u else v) = u := ite_eq_left (by decide)
    rw [show 5 * (k + 1) = 5 * k + 5 by clear ih_0 ih_1 ih_2 ih_3 ih_4 square ite_yes ite_no mod_0 div_0_5 mod_1 div_1_5 mod_2 div_2_5 mod_3 div_3_5 mod_4 div_4_5 mod_5 div_5_5 mod_6 div_6_5 mod_7 div_7_5 mod_8 div_8_5 mod_9 div_9_5 ite_0_0 ite_0_1 ite_0_2 ite_0_3 ite_0_4 ite_1_0 ite_1_1 ite_1_2 ite_1_3 ite_1_4 ite_2_0 ite_2_1 ite_2_2 ite_2_3 ite_2_4 ite_3_0 ite_3_1 ite_3_2 ite_3_3 ite_3_4 ite_4_0 ite_4_1 ite_4_2 ite_4_3 ite_4_4; omega]
    simp only [fifthMeter, ih_0, ih_1, ih_2, ih_3, ih_4, square, ite_yes, ite_no, mod_0, div_0_5, mod_1, div_1_5, mod_2, div_2_5, mod_3, div_3_5, mod_4, div_4_5, mod_5, div_5_5, mod_6, div_6_5, mod_7, div_7_5, mod_8, div_8_5, mod_9, div_9_5, ite_0_0, ite_0_1, ite_0_2, ite_0_3, ite_0_4, ite_1_0, ite_1_1, ite_1_2, ite_1_3, ite_1_4, ite_2_0, ite_2_1, ite_2_2, ite_2_3, ite_2_4, ite_3_0, ite_3_1, ite_3_2, ite_3_3, ite_3_4, ite_4_0, ite_4_1, ite_4_2, ite_4_3, ite_4_4, costPairs, Nat.add_zero, Nat.zero_add, Nat.mul_zero, Nat.mul_one, Nat.zero_mul, Nat.one_mul, Nat.sub_self, Nat.sub_zero, Nat.mul_succ, true_and, and_true, Nat.add_assoc, Nat.mul_add, Nat.add_mul] <;> (clear square ite_yes ite_no mod_0 div_0_5 mod_1 div_1_5 mod_2 div_2_5 mod_3 div_3_5 mod_4 div_4_5 mod_5 div_5_5 mod_6 div_6_5 mod_7 div_7_5 mod_8 div_8_5 mod_9 div_9_5 ite_0_0 ite_0_1 ite_0_2 ite_0_3 ite_0_4 ite_1_0 ite_1_1 ite_1_2 ite_1_3 ite_1_4 ite_2_0 ite_2_1 ite_2_2 ite_2_3 ite_2_4 ite_3_0 ite_3_1 ite_3_2 ite_3_3 ite_3_4 ite_4_0 ite_4_1 ite_4_2 ite_4_3 ite_4_4; omega)

theorem prefetch_first_fifthMeter_m5 (n : Nat) : fifthMeter n = if n % 5 = 0 then 27 * (n / 5) + 50 * (costPairs (n / 5)) else if n % 5 = 1 then 1 + 37 * (n / 5) + 50 * (costPairs (n / 5)) else if n % 5 = 2 then 4 + 47 * (n / 5) + 50 * (costPairs (n / 5)) else if n % 5 = 3 then 9 + 57 * (n / 5) + 50 * (costPairs (n / 5)) else 16 + 67 * (n / 5) + 50 * (costPairs (n / 5)) := by
  have hm : n % 5 < 5 := Nat.mod_lt n (by decide)
  have hr : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  rcases hr with h | h | h | h | h
  · have hn : n = 5 * (n / 5) + 0 := by omega
    simpa [h] using (congrArg fifthMeter hn).trans (prefetch_first_fifthMeter_m5_residue (n / 5)).1
  · have hn : n = 5 * (n / 5) + 1 := by omega
    simpa [h] using (congrArg fifthMeter hn).trans (prefetch_first_fifthMeter_m5_residue (n / 5)).2.1
  · have hn : n = 5 * (n / 5) + 2 := by omega
    simpa [h] using (congrArg fifthMeter hn).trans (prefetch_first_fifthMeter_m5_residue (n / 5)).2.2.1
  · have hn : n = 5 * (n / 5) + 3 := by omega
    simpa [h] using (congrArg fifthMeter hn).trans (prefetch_first_fifthMeter_m5_residue (n / 5)).2.2.2.1
  · have hn : n = 5 * (n / 5) + 4 := by omega
    simpa [h] using (congrArg fifthMeter hn).trans (prefetch_first_fifthMeter_m5_residue (n / 5)).2.2.2.2

theorem prefetch_first_braidedMeter_m1_stride : ¬ (braidedMeter 3 + 3 * braidedMeter 1 = 3 * braidedMeter 2 + braidedMeter 0) := by decide

theorem prefetch_first_braidedMeter_m2_stride : ¬ (braidedMeter 6 + 3 * braidedMeter 2 = 3 * braidedMeter 4 + braidedMeter 0) := by decide

theorem prefetch_first_braidedMeter_m3_stride : ¬ (braidedMeter 9 + 3 * braidedMeter 3 = 3 * braidedMeter 6 + braidedMeter 0) := by decide

theorem prefetch_first_braidedMeter_m4_stride : ¬ (braidedMeter 12 + 3 * braidedMeter 4 = 3 * braidedMeter 8 + braidedMeter 0) := by decide

theorem prefetch_first_braidedMeter_m5_stride : ¬ (braidedMeter 15 + 3 * braidedMeter 5 = 3 * braidedMeter 10 + braidedMeter 0) := by decide

theorem prefetch_first_braidedMeter_m6_residue (k : Nat) : braidedMeter (6 * k) = 41 * k + 72 * (costPairs k) ∧ braidedMeter (6 * k + 1) = 1 + 53 * k + 72 * (costPairs k) ∧ braidedMeter (6 * k + 2) = 5 + 65 * k + 72 * (costPairs k) ∧ braidedMeter (6 * k + 3) = 11 + 77 * k + 72 * (costPairs k) ∧ braidedMeter (6 * k + 4) = 19 + 89 * k + 72 * (costPairs k) ∧ braidedMeter (6 * k + 5) = 28 + 101 * k + 72 * (costPairs k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rcases ih with ⟨ih_0, ih_1, ih_2, ih_3, ih_4, ih_5⟩
    have square : (6 * k) * (6 * k) = 6 * 6 * (k + 2 * costPairs k) := residue_scaled_square 6 k
    have ite_yes (u v : Nat) : (if True then u else v) = u := rfl
    have ite_no (u v : Nat) : (if False then u else v) = v := rfl
    have mod_0 : (6 * k) % 6 = 0 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no; omega
    have div_0_2 : (6 * k) / 2 = 3 * k + 0 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0; omega
    have div_0_3 : (6 * k) / 3 = 2 * k + 0 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2; omega
    have div_0_6 : (6 * k) / 6 = k + 0 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3; omega
    have mod_1 : (6 * k + 1) % 6 = 1 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6; omega
    have div_1_2 : (6 * k + 1) / 2 = 3 * k + 0 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6 mod_1; omega
    have div_1_3 : (6 * k + 1) / 3 = 2 * k + 0 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6 mod_1 div_1_2; omega
    have div_1_6 : (6 * k + 1) / 6 = k + 0 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6 mod_1 div_1_2 div_1_3; omega
    have mod_2 : (6 * k + 2) % 6 = 2 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6 mod_1 div_1_2 div_1_3 div_1_6; omega
    have div_2_2 : (6 * k + 2) / 2 = 3 * k + 1 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6 mod_1 div_1_2 div_1_3 div_1_6 mod_2; omega
    have div_2_3 : (6 * k + 2) / 3 = 2 * k + 0 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6 mod_1 div_1_2 div_1_3 div_1_6 mod_2 div_2_2; omega
    have div_2_6 : (6 * k + 2) / 6 = k + 0 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6 mod_1 div_1_2 div_1_3 div_1_6 mod_2 div_2_2 div_2_3; omega
    have mod_3 : (6 * k + 3) % 6 = 3 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6 mod_1 div_1_2 div_1_3 div_1_6 mod_2 div_2_2 div_2_3 div_2_6; omega
    have div_3_2 : (6 * k + 3) / 2 = 3 * k + 1 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6 mod_1 div_1_2 div_1_3 div_1_6 mod_2 div_2_2 div_2_3 div_2_6 mod_3; omega
    have div_3_3 : (6 * k + 3) / 3 = 2 * k + 1 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6 mod_1 div_1_2 div_1_3 div_1_6 mod_2 div_2_2 div_2_3 div_2_6 mod_3 div_3_2; omega
    have div_3_6 : (6 * k + 3) / 6 = k + 0 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6 mod_1 div_1_2 div_1_3 div_1_6 mod_2 div_2_2 div_2_3 div_2_6 mod_3 div_3_2 div_3_3; omega
    have mod_4 : (6 * k + 4) % 6 = 4 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6 mod_1 div_1_2 div_1_3 div_1_6 mod_2 div_2_2 div_2_3 div_2_6 mod_3 div_3_2 div_3_3 div_3_6; omega
    have div_4_2 : (6 * k + 4) / 2 = 3 * k + 2 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6 mod_1 div_1_2 div_1_3 div_1_6 mod_2 div_2_2 div_2_3 div_2_6 mod_3 div_3_2 div_3_3 div_3_6 mod_4; omega
    have div_4_3 : (6 * k + 4) / 3 = 2 * k + 1 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6 mod_1 div_1_2 div_1_3 div_1_6 mod_2 div_2_2 div_2_3 div_2_6 mod_3 div_3_2 div_3_3 div_3_6 mod_4 div_4_2; omega
    have div_4_6 : (6 * k + 4) / 6 = k + 0 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6 mod_1 div_1_2 div_1_3 div_1_6 mod_2 div_2_2 div_2_3 div_2_6 mod_3 div_3_2 div_3_3 div_3_6 mod_4 div_4_2 div_4_3; omega
    have mod_5 : (6 * k + 5) % 6 = 5 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6 mod_1 div_1_2 div_1_3 div_1_6 mod_2 div_2_2 div_2_3 div_2_6 mod_3 div_3_2 div_3_3 div_3_6 mod_4 div_4_2 div_4_3 div_4_6; omega
    have div_5_2 : (6 * k + 5) / 2 = 3 * k + 2 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6 mod_1 div_1_2 div_1_3 div_1_6 mod_2 div_2_2 div_2_3 div_2_6 mod_3 div_3_2 div_3_3 div_3_6 mod_4 div_4_2 div_4_3 div_4_6 mod_5; omega
    have div_5_3 : (6 * k + 5) / 3 = 2 * k + 1 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6 mod_1 div_1_2 div_1_3 div_1_6 mod_2 div_2_2 div_2_3 div_2_6 mod_3 div_3_2 div_3_3 div_3_6 mod_4 div_4_2 div_4_3 div_4_6 mod_5 div_5_2; omega
    have div_5_6 : (6 * k + 5) / 6 = k + 0 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6 mod_1 div_1_2 div_1_3 div_1_6 mod_2 div_2_2 div_2_3 div_2_6 mod_3 div_3_2 div_3_3 div_3_6 mod_4 div_4_2 div_4_3 div_4_6 mod_5 div_5_2 div_5_3; omega
    have mod_6 : (6 * k + 6) % 6 = 0 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6 mod_1 div_1_2 div_1_3 div_1_6 mod_2 div_2_2 div_2_3 div_2_6 mod_3 div_3_2 div_3_3 div_3_6 mod_4 div_4_2 div_4_3 div_4_6 mod_5 div_5_2 div_5_3 div_5_6; omega
    have div_6_2 : (6 * k + 6) / 2 = 3 * k + 3 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6 mod_1 div_1_2 div_1_3 div_1_6 mod_2 div_2_2 div_2_3 div_2_6 mod_3 div_3_2 div_3_3 div_3_6 mod_4 div_4_2 div_4_3 div_4_6 mod_5 div_5_2 div_5_3 div_5_6 mod_6; omega
    have div_6_3 : (6 * k + 6) / 3 = 2 * k + 2 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6 mod_1 div_1_2 div_1_3 div_1_6 mod_2 div_2_2 div_2_3 div_2_6 mod_3 div_3_2 div_3_3 div_3_6 mod_4 div_4_2 div_4_3 div_4_6 mod_5 div_5_2 div_5_3 div_5_6 mod_6 div_6_2; omega
    have div_6_6 : (6 * k + 6) / 6 = k + 1 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6 mod_1 div_1_2 div_1_3 div_1_6 mod_2 div_2_2 div_2_3 div_2_6 mod_3 div_3_2 div_3_3 div_3_6 mod_4 div_4_2 div_4_3 div_4_6 mod_5 div_5_2 div_5_3 div_5_6 mod_6 div_6_2 div_6_3; omega
    have mod_7 : (6 * k + 7) % 6 = 1 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6 mod_1 div_1_2 div_1_3 div_1_6 mod_2 div_2_2 div_2_3 div_2_6 mod_3 div_3_2 div_3_3 div_3_6 mod_4 div_4_2 div_4_3 div_4_6 mod_5 div_5_2 div_5_3 div_5_6 mod_6 div_6_2 div_6_3 div_6_6; omega
    have div_7_2 : (6 * k + 7) / 2 = 3 * k + 3 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6 mod_1 div_1_2 div_1_3 div_1_6 mod_2 div_2_2 div_2_3 div_2_6 mod_3 div_3_2 div_3_3 div_3_6 mod_4 div_4_2 div_4_3 div_4_6 mod_5 div_5_2 div_5_3 div_5_6 mod_6 div_6_2 div_6_3 div_6_6 mod_7; omega
    have div_7_3 : (6 * k + 7) / 3 = 2 * k + 2 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6 mod_1 div_1_2 div_1_3 div_1_6 mod_2 div_2_2 div_2_3 div_2_6 mod_3 div_3_2 div_3_3 div_3_6 mod_4 div_4_2 div_4_3 div_4_6 mod_5 div_5_2 div_5_3 div_5_6 mod_6 div_6_2 div_6_3 div_6_6 mod_7 div_7_2; omega
    have div_7_6 : (6 * k + 7) / 6 = k + 1 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6 mod_1 div_1_2 div_1_3 div_1_6 mod_2 div_2_2 div_2_3 div_2_6 mod_3 div_3_2 div_3_3 div_3_6 mod_4 div_4_2 div_4_3 div_4_6 mod_5 div_5_2 div_5_3 div_5_6 mod_6 div_6_2 div_6_3 div_6_6 mod_7 div_7_2 div_7_3; omega
    have mod_8 : (6 * k + 8) % 6 = 2 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6 mod_1 div_1_2 div_1_3 div_1_6 mod_2 div_2_2 div_2_3 div_2_6 mod_3 div_3_2 div_3_3 div_3_6 mod_4 div_4_2 div_4_3 div_4_6 mod_5 div_5_2 div_5_3 div_5_6 mod_6 div_6_2 div_6_3 div_6_6 mod_7 div_7_2 div_7_3 div_7_6; omega
    have div_8_2 : (6 * k + 8) / 2 = 3 * k + 4 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6 mod_1 div_1_2 div_1_3 div_1_6 mod_2 div_2_2 div_2_3 div_2_6 mod_3 div_3_2 div_3_3 div_3_6 mod_4 div_4_2 div_4_3 div_4_6 mod_5 div_5_2 div_5_3 div_5_6 mod_6 div_6_2 div_6_3 div_6_6 mod_7 div_7_2 div_7_3 div_7_6 mod_8; omega
    have div_8_3 : (6 * k + 8) / 3 = 2 * k + 2 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6 mod_1 div_1_2 div_1_3 div_1_6 mod_2 div_2_2 div_2_3 div_2_6 mod_3 div_3_2 div_3_3 div_3_6 mod_4 div_4_2 div_4_3 div_4_6 mod_5 div_5_2 div_5_3 div_5_6 mod_6 div_6_2 div_6_3 div_6_6 mod_7 div_7_2 div_7_3 div_7_6 mod_8 div_8_2; omega
    have div_8_6 : (6 * k + 8) / 6 = k + 1 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6 mod_1 div_1_2 div_1_3 div_1_6 mod_2 div_2_2 div_2_3 div_2_6 mod_3 div_3_2 div_3_3 div_3_6 mod_4 div_4_2 div_4_3 div_4_6 mod_5 div_5_2 div_5_3 div_5_6 mod_6 div_6_2 div_6_3 div_6_6 mod_7 div_7_2 div_7_3 div_7_6 mod_8 div_8_2 div_8_3; omega
    have mod_9 : (6 * k + 9) % 6 = 3 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6 mod_1 div_1_2 div_1_3 div_1_6 mod_2 div_2_2 div_2_3 div_2_6 mod_3 div_3_2 div_3_3 div_3_6 mod_4 div_4_2 div_4_3 div_4_6 mod_5 div_5_2 div_5_3 div_5_6 mod_6 div_6_2 div_6_3 div_6_6 mod_7 div_7_2 div_7_3 div_7_6 mod_8 div_8_2 div_8_3 div_8_6; omega
    have div_9_2 : (6 * k + 9) / 2 = 3 * k + 4 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6 mod_1 div_1_2 div_1_3 div_1_6 mod_2 div_2_2 div_2_3 div_2_6 mod_3 div_3_2 div_3_3 div_3_6 mod_4 div_4_2 div_4_3 div_4_6 mod_5 div_5_2 div_5_3 div_5_6 mod_6 div_6_2 div_6_3 div_6_6 mod_7 div_7_2 div_7_3 div_7_6 mod_8 div_8_2 div_8_3 div_8_6 mod_9; omega
    have div_9_3 : (6 * k + 9) / 3 = 2 * k + 3 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6 mod_1 div_1_2 div_1_3 div_1_6 mod_2 div_2_2 div_2_3 div_2_6 mod_3 div_3_2 div_3_3 div_3_6 mod_4 div_4_2 div_4_3 div_4_6 mod_5 div_5_2 div_5_3 div_5_6 mod_6 div_6_2 div_6_3 div_6_6 mod_7 div_7_2 div_7_3 div_7_6 mod_8 div_8_2 div_8_3 div_8_6 mod_9 div_9_2; omega
    have div_9_6 : (6 * k + 9) / 6 = k + 1 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6 mod_1 div_1_2 div_1_3 div_1_6 mod_2 div_2_2 div_2_3 div_2_6 mod_3 div_3_2 div_3_3 div_3_6 mod_4 div_4_2 div_4_3 div_4_6 mod_5 div_5_2 div_5_3 div_5_6 mod_6 div_6_2 div_6_3 div_6_6 mod_7 div_7_2 div_7_3 div_7_6 mod_8 div_8_2 div_8_3 div_8_6 mod_9 div_9_2 div_9_3; omega
    have mod_10 : (6 * k + 10) % 6 = 4 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6 mod_1 div_1_2 div_1_3 div_1_6 mod_2 div_2_2 div_2_3 div_2_6 mod_3 div_3_2 div_3_3 div_3_6 mod_4 div_4_2 div_4_3 div_4_6 mod_5 div_5_2 div_5_3 div_5_6 mod_6 div_6_2 div_6_3 div_6_6 mod_7 div_7_2 div_7_3 div_7_6 mod_8 div_8_2 div_8_3 div_8_6 mod_9 div_9_2 div_9_3 div_9_6; omega
    have div_10_2 : (6 * k + 10) / 2 = 3 * k + 5 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6 mod_1 div_1_2 div_1_3 div_1_6 mod_2 div_2_2 div_2_3 div_2_6 mod_3 div_3_2 div_3_3 div_3_6 mod_4 div_4_2 div_4_3 div_4_6 mod_5 div_5_2 div_5_3 div_5_6 mod_6 div_6_2 div_6_3 div_6_6 mod_7 div_7_2 div_7_3 div_7_6 mod_8 div_8_2 div_8_3 div_8_6 mod_9 div_9_2 div_9_3 div_9_6 mod_10; omega
    have div_10_3 : (6 * k + 10) / 3 = 2 * k + 3 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6 mod_1 div_1_2 div_1_3 div_1_6 mod_2 div_2_2 div_2_3 div_2_6 mod_3 div_3_2 div_3_3 div_3_6 mod_4 div_4_2 div_4_3 div_4_6 mod_5 div_5_2 div_5_3 div_5_6 mod_6 div_6_2 div_6_3 div_6_6 mod_7 div_7_2 div_7_3 div_7_6 mod_8 div_8_2 div_8_3 div_8_6 mod_9 div_9_2 div_9_3 div_9_6 mod_10 div_10_2; omega
    have div_10_6 : (6 * k + 10) / 6 = k + 1 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6 mod_1 div_1_2 div_1_3 div_1_6 mod_2 div_2_2 div_2_3 div_2_6 mod_3 div_3_2 div_3_3 div_3_6 mod_4 div_4_2 div_4_3 div_4_6 mod_5 div_5_2 div_5_3 div_5_6 mod_6 div_6_2 div_6_3 div_6_6 mod_7 div_7_2 div_7_3 div_7_6 mod_8 div_8_2 div_8_3 div_8_6 mod_9 div_9_2 div_9_3 div_9_6 mod_10 div_10_2 div_10_3; omega
    have mod_11 : (6 * k + 11) % 6 = 5 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6 mod_1 div_1_2 div_1_3 div_1_6 mod_2 div_2_2 div_2_3 div_2_6 mod_3 div_3_2 div_3_3 div_3_6 mod_4 div_4_2 div_4_3 div_4_6 mod_5 div_5_2 div_5_3 div_5_6 mod_6 div_6_2 div_6_3 div_6_6 mod_7 div_7_2 div_7_3 div_7_6 mod_8 div_8_2 div_8_3 div_8_6 mod_9 div_9_2 div_9_3 div_9_6 mod_10 div_10_2 div_10_3 div_10_6; omega
    have div_11_2 : (6 * k + 11) / 2 = 3 * k + 5 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6 mod_1 div_1_2 div_1_3 div_1_6 mod_2 div_2_2 div_2_3 div_2_6 mod_3 div_3_2 div_3_3 div_3_6 mod_4 div_4_2 div_4_3 div_4_6 mod_5 div_5_2 div_5_3 div_5_6 mod_6 div_6_2 div_6_3 div_6_6 mod_7 div_7_2 div_7_3 div_7_6 mod_8 div_8_2 div_8_3 div_8_6 mod_9 div_9_2 div_9_3 div_9_6 mod_10 div_10_2 div_10_3 div_10_6 mod_11; omega
    have div_11_3 : (6 * k + 11) / 3 = 2 * k + 3 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6 mod_1 div_1_2 div_1_3 div_1_6 mod_2 div_2_2 div_2_3 div_2_6 mod_3 div_3_2 div_3_3 div_3_6 mod_4 div_4_2 div_4_3 div_4_6 mod_5 div_5_2 div_5_3 div_5_6 mod_6 div_6_2 div_6_3 div_6_6 mod_7 div_7_2 div_7_3 div_7_6 mod_8 div_8_2 div_8_3 div_8_6 mod_9 div_9_2 div_9_3 div_9_6 mod_10 div_10_2 div_10_3 div_10_6 mod_11 div_11_2; omega
    have div_11_6 : (6 * k + 11) / 6 = k + 1 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6 mod_1 div_1_2 div_1_3 div_1_6 mod_2 div_2_2 div_2_3 div_2_6 mod_3 div_3_2 div_3_3 div_3_6 mod_4 div_4_2 div_4_3 div_4_6 mod_5 div_5_2 div_5_3 div_5_6 mod_6 div_6_2 div_6_3 div_6_6 mod_7 div_7_2 div_7_3 div_7_6 mod_8 div_8_2 div_8_3 div_8_6 mod_9 div_9_2 div_9_3 div_9_6 mod_10 div_10_2 div_10_3 div_10_6 mod_11 div_11_2 div_11_3; omega
    have ite_0_0 (u v : Nat) : (if (0 : Nat) = 0 then u else v) = u := ite_eq_left (by decide)
    have ite_0_1 (u v : Nat) : (if (0 : Nat) = 1 then u else v) = v := ite_eq_right (by decide)
    have ite_0_2 (u v : Nat) : (if (0 : Nat) = 2 then u else v) = v := ite_eq_right (by decide)
    have ite_0_3 (u v : Nat) : (if (0 : Nat) = 3 then u else v) = v := ite_eq_right (by decide)
    have ite_0_4 (u v : Nat) : (if (0 : Nat) = 4 then u else v) = v := ite_eq_right (by decide)
    have ite_0_5 (u v : Nat) : (if (0 : Nat) = 5 then u else v) = v := ite_eq_right (by decide)
    have ite_1_0 (u v : Nat) : (if (1 : Nat) = 0 then u else v) = v := ite_eq_right (by decide)
    have ite_1_1 (u v : Nat) : (if (1 : Nat) = 1 then u else v) = u := ite_eq_left (by decide)
    have ite_1_2 (u v : Nat) : (if (1 : Nat) = 2 then u else v) = v := ite_eq_right (by decide)
    have ite_1_3 (u v : Nat) : (if (1 : Nat) = 3 then u else v) = v := ite_eq_right (by decide)
    have ite_1_4 (u v : Nat) : (if (1 : Nat) = 4 then u else v) = v := ite_eq_right (by decide)
    have ite_1_5 (u v : Nat) : (if (1 : Nat) = 5 then u else v) = v := ite_eq_right (by decide)
    have ite_2_0 (u v : Nat) : (if (2 : Nat) = 0 then u else v) = v := ite_eq_right (by decide)
    have ite_2_1 (u v : Nat) : (if (2 : Nat) = 1 then u else v) = v := ite_eq_right (by decide)
    have ite_2_2 (u v : Nat) : (if (2 : Nat) = 2 then u else v) = u := ite_eq_left (by decide)
    have ite_2_3 (u v : Nat) : (if (2 : Nat) = 3 then u else v) = v := ite_eq_right (by decide)
    have ite_2_4 (u v : Nat) : (if (2 : Nat) = 4 then u else v) = v := ite_eq_right (by decide)
    have ite_2_5 (u v : Nat) : (if (2 : Nat) = 5 then u else v) = v := ite_eq_right (by decide)
    have ite_3_0 (u v : Nat) : (if (3 : Nat) = 0 then u else v) = v := ite_eq_right (by decide)
    have ite_3_1 (u v : Nat) : (if (3 : Nat) = 1 then u else v) = v := ite_eq_right (by decide)
    have ite_3_2 (u v : Nat) : (if (3 : Nat) = 2 then u else v) = v := ite_eq_right (by decide)
    have ite_3_3 (u v : Nat) : (if (3 : Nat) = 3 then u else v) = u := ite_eq_left (by decide)
    have ite_3_4 (u v : Nat) : (if (3 : Nat) = 4 then u else v) = v := ite_eq_right (by decide)
    have ite_3_5 (u v : Nat) : (if (3 : Nat) = 5 then u else v) = v := ite_eq_right (by decide)
    have ite_4_0 (u v : Nat) : (if (4 : Nat) = 0 then u else v) = v := ite_eq_right (by decide)
    have ite_4_1 (u v : Nat) : (if (4 : Nat) = 1 then u else v) = v := ite_eq_right (by decide)
    have ite_4_2 (u v : Nat) : (if (4 : Nat) = 2 then u else v) = v := ite_eq_right (by decide)
    have ite_4_3 (u v : Nat) : (if (4 : Nat) = 3 then u else v) = v := ite_eq_right (by decide)
    have ite_4_4 (u v : Nat) : (if (4 : Nat) = 4 then u else v) = u := ite_eq_left (by decide)
    have ite_4_5 (u v : Nat) : (if (4 : Nat) = 5 then u else v) = v := ite_eq_right (by decide)
    have ite_5_0 (u v : Nat) : (if (5 : Nat) = 0 then u else v) = v := ite_eq_right (by decide)
    have ite_5_1 (u v : Nat) : (if (5 : Nat) = 1 then u else v) = v := ite_eq_right (by decide)
    have ite_5_2 (u v : Nat) : (if (5 : Nat) = 2 then u else v) = v := ite_eq_right (by decide)
    have ite_5_3 (u v : Nat) : (if (5 : Nat) = 3 then u else v) = v := ite_eq_right (by decide)
    have ite_5_4 (u v : Nat) : (if (5 : Nat) = 4 then u else v) = v := ite_eq_right (by decide)
    have ite_5_5 (u v : Nat) : (if (5 : Nat) = 5 then u else v) = u := ite_eq_left (by decide)
    rw [show 6 * (k + 1) = 6 * k + 6 by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6 mod_1 div_1_2 div_1_3 div_1_6 mod_2 div_2_2 div_2_3 div_2_6 mod_3 div_3_2 div_3_3 div_3_6 mod_4 div_4_2 div_4_3 div_4_6 mod_5 div_5_2 div_5_3 div_5_6 mod_6 div_6_2 div_6_3 div_6_6 mod_7 div_7_2 div_7_3 div_7_6 mod_8 div_8_2 div_8_3 div_8_6 mod_9 div_9_2 div_9_3 div_9_6 mod_10 div_10_2 div_10_3 div_10_6 mod_11 div_11_2 div_11_3 div_11_6 ite_0_0 ite_0_1 ite_0_2 ite_0_3 ite_0_4 ite_0_5 ite_1_0 ite_1_1 ite_1_2 ite_1_3 ite_1_4 ite_1_5 ite_2_0 ite_2_1 ite_2_2 ite_2_3 ite_2_4 ite_2_5 ite_3_0 ite_3_1 ite_3_2 ite_3_3 ite_3_4 ite_3_5 ite_4_0 ite_4_1 ite_4_2 ite_4_3 ite_4_4 ite_4_5 ite_5_0 ite_5_1 ite_5_2 ite_5_3 ite_5_4 ite_5_5; omega]
    simp only [braidedMeter, ih_0, ih_1, ih_2, ih_3, ih_4, ih_5, square, ite_yes, ite_no, mod_0, div_0_2, div_0_3, div_0_6, mod_1, div_1_2, div_1_3, div_1_6, mod_2, div_2_2, div_2_3, div_2_6, mod_3, div_3_2, div_3_3, div_3_6, mod_4, div_4_2, div_4_3, div_4_6, mod_5, div_5_2, div_5_3, div_5_6, mod_6, div_6_2, div_6_3, div_6_6, mod_7, div_7_2, div_7_3, div_7_6, mod_8, div_8_2, div_8_3, div_8_6, mod_9, div_9_2, div_9_3, div_9_6, mod_10, div_10_2, div_10_3, div_10_6, mod_11, div_11_2, div_11_3, div_11_6, ite_0_0, ite_0_1, ite_0_2, ite_0_3, ite_0_4, ite_0_5, ite_1_0, ite_1_1, ite_1_2, ite_1_3, ite_1_4, ite_1_5, ite_2_0, ite_2_1, ite_2_2, ite_2_3, ite_2_4, ite_2_5, ite_3_0, ite_3_1, ite_3_2, ite_3_3, ite_3_4, ite_3_5, ite_4_0, ite_4_1, ite_4_2, ite_4_3, ite_4_4, ite_4_5, ite_5_0, ite_5_1, ite_5_2, ite_5_3, ite_5_4, ite_5_5, costPairs, Nat.add_zero, Nat.zero_add, Nat.mul_zero, Nat.mul_one, Nat.zero_mul, Nat.one_mul, Nat.sub_self, Nat.sub_zero, Nat.mul_succ, true_and, and_true, Nat.add_assoc, Nat.mul_add, Nat.add_mul] <;> (clear square ite_yes ite_no mod_0 div_0_2 div_0_3 div_0_6 mod_1 div_1_2 div_1_3 div_1_6 mod_2 div_2_2 div_2_3 div_2_6 mod_3 div_3_2 div_3_3 div_3_6 mod_4 div_4_2 div_4_3 div_4_6 mod_5 div_5_2 div_5_3 div_5_6 mod_6 div_6_2 div_6_3 div_6_6 mod_7 div_7_2 div_7_3 div_7_6 mod_8 div_8_2 div_8_3 div_8_6 mod_9 div_9_2 div_9_3 div_9_6 mod_10 div_10_2 div_10_3 div_10_6 mod_11 div_11_2 div_11_3 div_11_6 ite_0_0 ite_0_1 ite_0_2 ite_0_3 ite_0_4 ite_0_5 ite_1_0 ite_1_1 ite_1_2 ite_1_3 ite_1_4 ite_1_5 ite_2_0 ite_2_1 ite_2_2 ite_2_3 ite_2_4 ite_2_5 ite_3_0 ite_3_1 ite_3_2 ite_3_3 ite_3_4 ite_3_5 ite_4_0 ite_4_1 ite_4_2 ite_4_3 ite_4_4 ite_4_5 ite_5_0 ite_5_1 ite_5_2 ite_5_3 ite_5_4 ite_5_5; omega)

theorem prefetch_first_braidedMeter_m6 (n : Nat) : braidedMeter n = if n % 6 = 0 then 41 * (n / 6) + 72 * (costPairs (n / 6)) else if n % 6 = 1 then 1 + 53 * (n / 6) + 72 * (costPairs (n / 6)) else if n % 6 = 2 then 5 + 65 * (n / 6) + 72 * (costPairs (n / 6)) else if n % 6 = 3 then 11 + 77 * (n / 6) + 72 * (costPairs (n / 6)) else if n % 6 = 4 then 19 + 89 * (n / 6) + 72 * (costPairs (n / 6)) else 28 + 101 * (n / 6) + 72 * (costPairs (n / 6)) := by
  have hm : n % 6 < 6 := Nat.mod_lt n (by decide)
  have hr : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  rcases hr with h | h | h | h | h | h
  · have hn : n = 6 * (n / 6) + 0 := by omega
    simpa [h] using (congrArg braidedMeter hn).trans (prefetch_first_braidedMeter_m6_residue (n / 6)).1
  · have hn : n = 6 * (n / 6) + 1 := by omega
    simpa [h] using (congrArg braidedMeter hn).trans (prefetch_first_braidedMeter_m6_residue (n / 6)).2.1
  · have hn : n = 6 * (n / 6) + 2 := by omega
    simpa [h] using (congrArg braidedMeter hn).trans (prefetch_first_braidedMeter_m6_residue (n / 6)).2.2.1
  · have hn : n = 6 * (n / 6) + 3 := by omega
    simpa [h] using (congrArg braidedMeter hn).trans (prefetch_first_braidedMeter_m6_residue (n / 6)).2.2.2.1
  · have hn : n = 6 * (n / 6) + 4 := by omega
    simpa [h] using (congrArg braidedMeter hn).trans (prefetch_first_braidedMeter_m6_residue (n / 6)).2.2.2.2.1
  · have hn : n = 6 * (n / 6) + 5 := by omega
    simpa [h] using (congrArg braidedMeter hn).trans (prefetch_first_braidedMeter_m6_residue (n / 6)).2.2.2.2.2

theorem prefetch_first_seventhFee_m1_sentinel : ¬ (seventhFee 31 = (31 + 2 * (costPairs 31))) := by decide

theorem prefetch_first_seventhFee_m2_stride : ¬ (seventhFee 7 + 3 * seventhFee 3 = 3 * seventhFee 5 + seventhFee 1) := by decide

theorem prefetch_first_seventhFee_m3_stride : ¬ (seventhFee 9 + 3 * seventhFee 3 = 3 * seventhFee 6 + seventhFee 0) := by decide

theorem prefetch_first_seventhFee_m4_stride : ¬ (seventhFee 12 + 3 * seventhFee 4 = 3 * seventhFee 8 + seventhFee 0) := by decide

theorem prefetch_first_seventhFee_m5_stride : ¬ (seventhFee 15 + 3 * seventhFee 5 = 3 * seventhFee 10 + seventhFee 0) := by decide

theorem prefetch_first_seventhFee_m6_stride : ¬ (seventhFee 18 + 3 * seventhFee 6 = 3 * seventhFee 12 + seventhFee 0) := by decide

theorem prefetch_first_seventhFee_m7_residue (k : Nat) : seventhFee (7 * k) = 50 * k + 98 * (costPairs k) ∧ seventhFee (7 * k + 1) = 1 + 64 * k + 98 * (costPairs k) ∧ seventhFee (7 * k + 2) = 4 + 78 * k + 98 * (costPairs k) ∧ seventhFee (7 * k + 3) = 9 + 92 * k + 98 * (costPairs k) ∧ seventhFee (7 * k + 4) = 16 + 106 * k + 98 * (costPairs k) ∧ seventhFee (7 * k + 5) = 25 + 120 * k + 98 * (costPairs k) ∧ seventhFee (7 * k + 6) = 36 + 134 * k + 98 * (costPairs k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rcases ih with ⟨ih_0, ih_1, ih_2, ih_3, ih_4, ih_5, ih_6⟩
    have square : (7 * k) * (7 * k) = 7 * 7 * (k + 2 * costPairs k) := residue_scaled_square 7 k
    have ite_yes (u v : Nat) : (if True then u else v) = u := rfl
    have ite_no (u v : Nat) : (if False then u else v) = v := rfl
    have mod_0 : (7 * k) % 7 = 0 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 square ite_yes ite_no; omega
    have div_0_7 : (7 * k) / 7 = k + 0 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 square ite_yes ite_no mod_0; omega
    have mod_1 : (7 * k + 1) % 7 = 1 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 square ite_yes ite_no mod_0 div_0_7; omega
    have div_1_7 : (7 * k + 1) / 7 = k + 0 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 square ite_yes ite_no mod_0 div_0_7 mod_1; omega
    have mod_2 : (7 * k + 2) % 7 = 2 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 square ite_yes ite_no mod_0 div_0_7 mod_1 div_1_7; omega
    have div_2_7 : (7 * k + 2) / 7 = k + 0 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 square ite_yes ite_no mod_0 div_0_7 mod_1 div_1_7 mod_2; omega
    have mod_3 : (7 * k + 3) % 7 = 3 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 square ite_yes ite_no mod_0 div_0_7 mod_1 div_1_7 mod_2 div_2_7; omega
    have div_3_7 : (7 * k + 3) / 7 = k + 0 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 square ite_yes ite_no mod_0 div_0_7 mod_1 div_1_7 mod_2 div_2_7 mod_3; omega
    have mod_4 : (7 * k + 4) % 7 = 4 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 square ite_yes ite_no mod_0 div_0_7 mod_1 div_1_7 mod_2 div_2_7 mod_3 div_3_7; omega
    have div_4_7 : (7 * k + 4) / 7 = k + 0 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 square ite_yes ite_no mod_0 div_0_7 mod_1 div_1_7 mod_2 div_2_7 mod_3 div_3_7 mod_4; omega
    have mod_5 : (7 * k + 5) % 7 = 5 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 square ite_yes ite_no mod_0 div_0_7 mod_1 div_1_7 mod_2 div_2_7 mod_3 div_3_7 mod_4 div_4_7; omega
    have div_5_7 : (7 * k + 5) / 7 = k + 0 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 square ite_yes ite_no mod_0 div_0_7 mod_1 div_1_7 mod_2 div_2_7 mod_3 div_3_7 mod_4 div_4_7 mod_5; omega
    have mod_6 : (7 * k + 6) % 7 = 6 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 square ite_yes ite_no mod_0 div_0_7 mod_1 div_1_7 mod_2 div_2_7 mod_3 div_3_7 mod_4 div_4_7 mod_5 div_5_7; omega
    have div_6_7 : (7 * k + 6) / 7 = k + 0 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 square ite_yes ite_no mod_0 div_0_7 mod_1 div_1_7 mod_2 div_2_7 mod_3 div_3_7 mod_4 div_4_7 mod_5 div_5_7 mod_6; omega
    have mod_7 : (7 * k + 7) % 7 = 0 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 square ite_yes ite_no mod_0 div_0_7 mod_1 div_1_7 mod_2 div_2_7 mod_3 div_3_7 mod_4 div_4_7 mod_5 div_5_7 mod_6 div_6_7; omega
    have div_7_7 : (7 * k + 7) / 7 = k + 1 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 square ite_yes ite_no mod_0 div_0_7 mod_1 div_1_7 mod_2 div_2_7 mod_3 div_3_7 mod_4 div_4_7 mod_5 div_5_7 mod_6 div_6_7 mod_7; omega
    have mod_8 : (7 * k + 8) % 7 = 1 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 square ite_yes ite_no mod_0 div_0_7 mod_1 div_1_7 mod_2 div_2_7 mod_3 div_3_7 mod_4 div_4_7 mod_5 div_5_7 mod_6 div_6_7 mod_7 div_7_7; omega
    have div_8_7 : (7 * k + 8) / 7 = k + 1 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 square ite_yes ite_no mod_0 div_0_7 mod_1 div_1_7 mod_2 div_2_7 mod_3 div_3_7 mod_4 div_4_7 mod_5 div_5_7 mod_6 div_6_7 mod_7 div_7_7 mod_8; omega
    have mod_9 : (7 * k + 9) % 7 = 2 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 square ite_yes ite_no mod_0 div_0_7 mod_1 div_1_7 mod_2 div_2_7 mod_3 div_3_7 mod_4 div_4_7 mod_5 div_5_7 mod_6 div_6_7 mod_7 div_7_7 mod_8 div_8_7; omega
    have div_9_7 : (7 * k + 9) / 7 = k + 1 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 square ite_yes ite_no mod_0 div_0_7 mod_1 div_1_7 mod_2 div_2_7 mod_3 div_3_7 mod_4 div_4_7 mod_5 div_5_7 mod_6 div_6_7 mod_7 div_7_7 mod_8 div_8_7 mod_9; omega
    have mod_10 : (7 * k + 10) % 7 = 3 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 square ite_yes ite_no mod_0 div_0_7 mod_1 div_1_7 mod_2 div_2_7 mod_3 div_3_7 mod_4 div_4_7 mod_5 div_5_7 mod_6 div_6_7 mod_7 div_7_7 mod_8 div_8_7 mod_9 div_9_7; omega
    have div_10_7 : (7 * k + 10) / 7 = k + 1 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 square ite_yes ite_no mod_0 div_0_7 mod_1 div_1_7 mod_2 div_2_7 mod_3 div_3_7 mod_4 div_4_7 mod_5 div_5_7 mod_6 div_6_7 mod_7 div_7_7 mod_8 div_8_7 mod_9 div_9_7 mod_10; omega
    have mod_11 : (7 * k + 11) % 7 = 4 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 square ite_yes ite_no mod_0 div_0_7 mod_1 div_1_7 mod_2 div_2_7 mod_3 div_3_7 mod_4 div_4_7 mod_5 div_5_7 mod_6 div_6_7 mod_7 div_7_7 mod_8 div_8_7 mod_9 div_9_7 mod_10 div_10_7; omega
    have div_11_7 : (7 * k + 11) / 7 = k + 1 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 square ite_yes ite_no mod_0 div_0_7 mod_1 div_1_7 mod_2 div_2_7 mod_3 div_3_7 mod_4 div_4_7 mod_5 div_5_7 mod_6 div_6_7 mod_7 div_7_7 mod_8 div_8_7 mod_9 div_9_7 mod_10 div_10_7 mod_11; omega
    have mod_12 : (7 * k + 12) % 7 = 5 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 square ite_yes ite_no mod_0 div_0_7 mod_1 div_1_7 mod_2 div_2_7 mod_3 div_3_7 mod_4 div_4_7 mod_5 div_5_7 mod_6 div_6_7 mod_7 div_7_7 mod_8 div_8_7 mod_9 div_9_7 mod_10 div_10_7 mod_11 div_11_7; omega
    have div_12_7 : (7 * k + 12) / 7 = k + 1 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 square ite_yes ite_no mod_0 div_0_7 mod_1 div_1_7 mod_2 div_2_7 mod_3 div_3_7 mod_4 div_4_7 mod_5 div_5_7 mod_6 div_6_7 mod_7 div_7_7 mod_8 div_8_7 mod_9 div_9_7 mod_10 div_10_7 mod_11 div_11_7 mod_12; omega
    have mod_13 : (7 * k + 13) % 7 = 6 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 square ite_yes ite_no mod_0 div_0_7 mod_1 div_1_7 mod_2 div_2_7 mod_3 div_3_7 mod_4 div_4_7 mod_5 div_5_7 mod_6 div_6_7 mod_7 div_7_7 mod_8 div_8_7 mod_9 div_9_7 mod_10 div_10_7 mod_11 div_11_7 mod_12 div_12_7; omega
    have div_13_7 : (7 * k + 13) / 7 = k + 1 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 square ite_yes ite_no mod_0 div_0_7 mod_1 div_1_7 mod_2 div_2_7 mod_3 div_3_7 mod_4 div_4_7 mod_5 div_5_7 mod_6 div_6_7 mod_7 div_7_7 mod_8 div_8_7 mod_9 div_9_7 mod_10 div_10_7 mod_11 div_11_7 mod_12 div_12_7 mod_13; omega
    have ite_0_0 (u v : Nat) : (if (0 : Nat) = 0 then u else v) = u := ite_eq_left (by decide)
    have ite_0_1 (u v : Nat) : (if (0 : Nat) = 1 then u else v) = v := ite_eq_right (by decide)
    have ite_0_2 (u v : Nat) : (if (0 : Nat) = 2 then u else v) = v := ite_eq_right (by decide)
    have ite_0_3 (u v : Nat) : (if (0 : Nat) = 3 then u else v) = v := ite_eq_right (by decide)
    have ite_0_4 (u v : Nat) : (if (0 : Nat) = 4 then u else v) = v := ite_eq_right (by decide)
    have ite_0_5 (u v : Nat) : (if (0 : Nat) = 5 then u else v) = v := ite_eq_right (by decide)
    have ite_0_6 (u v : Nat) : (if (0 : Nat) = 6 then u else v) = v := ite_eq_right (by decide)
    have ite_1_0 (u v : Nat) : (if (1 : Nat) = 0 then u else v) = v := ite_eq_right (by decide)
    have ite_1_1 (u v : Nat) : (if (1 : Nat) = 1 then u else v) = u := ite_eq_left (by decide)
    have ite_1_2 (u v : Nat) : (if (1 : Nat) = 2 then u else v) = v := ite_eq_right (by decide)
    have ite_1_3 (u v : Nat) : (if (1 : Nat) = 3 then u else v) = v := ite_eq_right (by decide)
    have ite_1_4 (u v : Nat) : (if (1 : Nat) = 4 then u else v) = v := ite_eq_right (by decide)
    have ite_1_5 (u v : Nat) : (if (1 : Nat) = 5 then u else v) = v := ite_eq_right (by decide)
    have ite_1_6 (u v : Nat) : (if (1 : Nat) = 6 then u else v) = v := ite_eq_right (by decide)
    have ite_2_0 (u v : Nat) : (if (2 : Nat) = 0 then u else v) = v := ite_eq_right (by decide)
    have ite_2_1 (u v : Nat) : (if (2 : Nat) = 1 then u else v) = v := ite_eq_right (by decide)
    have ite_2_2 (u v : Nat) : (if (2 : Nat) = 2 then u else v) = u := ite_eq_left (by decide)
    have ite_2_3 (u v : Nat) : (if (2 : Nat) = 3 then u else v) = v := ite_eq_right (by decide)
    have ite_2_4 (u v : Nat) : (if (2 : Nat) = 4 then u else v) = v := ite_eq_right (by decide)
    have ite_2_5 (u v : Nat) : (if (2 : Nat) = 5 then u else v) = v := ite_eq_right (by decide)
    have ite_2_6 (u v : Nat) : (if (2 : Nat) = 6 then u else v) = v := ite_eq_right (by decide)
    have ite_3_0 (u v : Nat) : (if (3 : Nat) = 0 then u else v) = v := ite_eq_right (by decide)
    have ite_3_1 (u v : Nat) : (if (3 : Nat) = 1 then u else v) = v := ite_eq_right (by decide)
    have ite_3_2 (u v : Nat) : (if (3 : Nat) = 2 then u else v) = v := ite_eq_right (by decide)
    have ite_3_3 (u v : Nat) : (if (3 : Nat) = 3 then u else v) = u := ite_eq_left (by decide)
    have ite_3_4 (u v : Nat) : (if (3 : Nat) = 4 then u else v) = v := ite_eq_right (by decide)
    have ite_3_5 (u v : Nat) : (if (3 : Nat) = 5 then u else v) = v := ite_eq_right (by decide)
    have ite_3_6 (u v : Nat) : (if (3 : Nat) = 6 then u else v) = v := ite_eq_right (by decide)
    have ite_4_0 (u v : Nat) : (if (4 : Nat) = 0 then u else v) = v := ite_eq_right (by decide)
    have ite_4_1 (u v : Nat) : (if (4 : Nat) = 1 then u else v) = v := ite_eq_right (by decide)
    have ite_4_2 (u v : Nat) : (if (4 : Nat) = 2 then u else v) = v := ite_eq_right (by decide)
    have ite_4_3 (u v : Nat) : (if (4 : Nat) = 3 then u else v) = v := ite_eq_right (by decide)
    have ite_4_4 (u v : Nat) : (if (4 : Nat) = 4 then u else v) = u := ite_eq_left (by decide)
    have ite_4_5 (u v : Nat) : (if (4 : Nat) = 5 then u else v) = v := ite_eq_right (by decide)
    have ite_4_6 (u v : Nat) : (if (4 : Nat) = 6 then u else v) = v := ite_eq_right (by decide)
    have ite_5_0 (u v : Nat) : (if (5 : Nat) = 0 then u else v) = v := ite_eq_right (by decide)
    have ite_5_1 (u v : Nat) : (if (5 : Nat) = 1 then u else v) = v := ite_eq_right (by decide)
    have ite_5_2 (u v : Nat) : (if (5 : Nat) = 2 then u else v) = v := ite_eq_right (by decide)
    have ite_5_3 (u v : Nat) : (if (5 : Nat) = 3 then u else v) = v := ite_eq_right (by decide)
    have ite_5_4 (u v : Nat) : (if (5 : Nat) = 4 then u else v) = v := ite_eq_right (by decide)
    have ite_5_5 (u v : Nat) : (if (5 : Nat) = 5 then u else v) = u := ite_eq_left (by decide)
    have ite_5_6 (u v : Nat) : (if (5 : Nat) = 6 then u else v) = v := ite_eq_right (by decide)
    have ite_6_0 (u v : Nat) : (if (6 : Nat) = 0 then u else v) = v := ite_eq_right (by decide)
    have ite_6_1 (u v : Nat) : (if (6 : Nat) = 1 then u else v) = v := ite_eq_right (by decide)
    have ite_6_2 (u v : Nat) : (if (6 : Nat) = 2 then u else v) = v := ite_eq_right (by decide)
    have ite_6_3 (u v : Nat) : (if (6 : Nat) = 3 then u else v) = v := ite_eq_right (by decide)
    have ite_6_4 (u v : Nat) : (if (6 : Nat) = 4 then u else v) = v := ite_eq_right (by decide)
    have ite_6_5 (u v : Nat) : (if (6 : Nat) = 5 then u else v) = v := ite_eq_right (by decide)
    have ite_6_6 (u v : Nat) : (if (6 : Nat) = 6 then u else v) = u := ite_eq_left (by decide)
    rw [show 7 * (k + 1) = 7 * k + 7 by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 square ite_yes ite_no mod_0 div_0_7 mod_1 div_1_7 mod_2 div_2_7 mod_3 div_3_7 mod_4 div_4_7 mod_5 div_5_7 mod_6 div_6_7 mod_7 div_7_7 mod_8 div_8_7 mod_9 div_9_7 mod_10 div_10_7 mod_11 div_11_7 mod_12 div_12_7 mod_13 div_13_7 ite_0_0 ite_0_1 ite_0_2 ite_0_3 ite_0_4 ite_0_5 ite_0_6 ite_1_0 ite_1_1 ite_1_2 ite_1_3 ite_1_4 ite_1_5 ite_1_6 ite_2_0 ite_2_1 ite_2_2 ite_2_3 ite_2_4 ite_2_5 ite_2_6 ite_3_0 ite_3_1 ite_3_2 ite_3_3 ite_3_4 ite_3_5 ite_3_6 ite_4_0 ite_4_1 ite_4_2 ite_4_3 ite_4_4 ite_4_5 ite_4_6 ite_5_0 ite_5_1 ite_5_2 ite_5_3 ite_5_4 ite_5_5 ite_5_6 ite_6_0 ite_6_1 ite_6_2 ite_6_3 ite_6_4 ite_6_5 ite_6_6; omega]
    simp only [seventhFee, ih_0, ih_1, ih_2, ih_3, ih_4, ih_5, ih_6, square, ite_yes, ite_no, mod_0, div_0_7, mod_1, div_1_7, mod_2, div_2_7, mod_3, div_3_7, mod_4, div_4_7, mod_5, div_5_7, mod_6, div_6_7, mod_7, div_7_7, mod_8, div_8_7, mod_9, div_9_7, mod_10, div_10_7, mod_11, div_11_7, mod_12, div_12_7, mod_13, div_13_7, ite_0_0, ite_0_1, ite_0_2, ite_0_3, ite_0_4, ite_0_5, ite_0_6, ite_1_0, ite_1_1, ite_1_2, ite_1_3, ite_1_4, ite_1_5, ite_1_6, ite_2_0, ite_2_1, ite_2_2, ite_2_3, ite_2_4, ite_2_5, ite_2_6, ite_3_0, ite_3_1, ite_3_2, ite_3_3, ite_3_4, ite_3_5, ite_3_6, ite_4_0, ite_4_1, ite_4_2, ite_4_3, ite_4_4, ite_4_5, ite_4_6, ite_5_0, ite_5_1, ite_5_2, ite_5_3, ite_5_4, ite_5_5, ite_5_6, ite_6_0, ite_6_1, ite_6_2, ite_6_3, ite_6_4, ite_6_5, ite_6_6, costPairs, Nat.add_zero, Nat.zero_add, Nat.mul_zero, Nat.mul_one, Nat.zero_mul, Nat.one_mul, Nat.sub_self, Nat.sub_zero, Nat.mul_succ, true_and, and_true, Nat.add_assoc, Nat.mul_add, Nat.add_mul] <;> (clear square ite_yes ite_no mod_0 div_0_7 mod_1 div_1_7 mod_2 div_2_7 mod_3 div_3_7 mod_4 div_4_7 mod_5 div_5_7 mod_6 div_6_7 mod_7 div_7_7 mod_8 div_8_7 mod_9 div_9_7 mod_10 div_10_7 mod_11 div_11_7 mod_12 div_12_7 mod_13 div_13_7 ite_0_0 ite_0_1 ite_0_2 ite_0_3 ite_0_4 ite_0_5 ite_0_6 ite_1_0 ite_1_1 ite_1_2 ite_1_3 ite_1_4 ite_1_5 ite_1_6 ite_2_0 ite_2_1 ite_2_2 ite_2_3 ite_2_4 ite_2_5 ite_2_6 ite_3_0 ite_3_1 ite_3_2 ite_3_3 ite_3_4 ite_3_5 ite_3_6 ite_4_0 ite_4_1 ite_4_2 ite_4_3 ite_4_4 ite_4_5 ite_4_6 ite_5_0 ite_5_1 ite_5_2 ite_5_3 ite_5_4 ite_5_5 ite_5_6 ite_6_0 ite_6_1 ite_6_2 ite_6_3 ite_6_4 ite_6_5 ite_6_6; omega)

theorem prefetch_first_seventhFee_m7 (n : Nat) : seventhFee n = if n % 7 = 0 then 50 * (n / 7) + 98 * (costPairs (n / 7)) else if n % 7 = 1 then 1 + 64 * (n / 7) + 98 * (costPairs (n / 7)) else if n % 7 = 2 then 4 + 78 * (n / 7) + 98 * (costPairs (n / 7)) else if n % 7 = 3 then 9 + 92 * (n / 7) + 98 * (costPairs (n / 7)) else if n % 7 = 4 then 16 + 106 * (n / 7) + 98 * (costPairs (n / 7)) else if n % 7 = 5 then 25 + 120 * (n / 7) + 98 * (costPairs (n / 7)) else 36 + 134 * (n / 7) + 98 * (costPairs (n / 7)) := by
  have hm : n % 7 < 7 := Nat.mod_lt n (by decide)
  have hr : n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 3 ∨ n % 7 = 4 ∨ n % 7 = 5 ∨ n % 7 = 6 := by omega
  rcases hr with h | h | h | h | h | h | h
  · have hn : n = 7 * (n / 7) + 0 := by omega
    simpa [h] using (congrArg seventhFee hn).trans (prefetch_first_seventhFee_m7_residue (n / 7)).1
  · have hn : n = 7 * (n / 7) + 1 := by omega
    simpa [h] using (congrArg seventhFee hn).trans (prefetch_first_seventhFee_m7_residue (n / 7)).2.1
  · have hn : n = 7 * (n / 7) + 2 := by omega
    simpa [h] using (congrArg seventhFee hn).trans (prefetch_first_seventhFee_m7_residue (n / 7)).2.2.1
  · have hn : n = 7 * (n / 7) + 3 := by omega
    simpa [h] using (congrArg seventhFee hn).trans (prefetch_first_seventhFee_m7_residue (n / 7)).2.2.2.1
  · have hn : n = 7 * (n / 7) + 4 := by omega
    simpa [h] using (congrArg seventhFee hn).trans (prefetch_first_seventhFee_m7_residue (n / 7)).2.2.2.2.1
  · have hn : n = 7 * (n / 7) + 5 := by omega
    simpa [h] using (congrArg seventhFee hn).trans (prefetch_first_seventhFee_m7_residue (n / 7)).2.2.2.2.2.1
  · have hn : n = 7 * (n / 7) + 6 := by omega
    simpa [h] using (congrArg seventhFee hn).trans (prefetch_first_seventhFee_m7_residue (n / 7)).2.2.2.2.2.2

theorem prefetch_first_eighthMeter_m1_sentinel : ¬ (eighthMeter 31 = (31 + 2 * (costPairs 31))) := by decide

theorem prefetch_first_eighthMeter_m2_sentinel : ¬ (eighthMeter 31 = (if 31 % 2 = 0 then 4 * (31 / 2) + 8 * (costPairs (31 / 2)) else 1 + 8 * (31 / 2) + 8 * (costPairs (31 / 2)))) := by decide

theorem prefetch_first_eighthMeter_m3_stride : ¬ (eighthMeter 9 + 3 * eighthMeter 3 = 3 * eighthMeter 6 + eighthMeter 0) := by decide

theorem prefetch_first_eighthMeter_m4_stride : ¬ (eighthMeter 12 + 3 * eighthMeter 4 = 3 * eighthMeter 8 + eighthMeter 0) := by decide

theorem prefetch_first_eighthMeter_m5_stride : ¬ (eighthMeter 15 + 3 * eighthMeter 5 = 3 * eighthMeter 10 + eighthMeter 0) := by decide

theorem prefetch_first_eighthMeter_m6_stride : ¬ (eighthMeter 18 + 3 * eighthMeter 6 = 3 * eighthMeter 12 + eighthMeter 0) := by decide

theorem prefetch_first_eighthMeter_m7_stride : ¬ (eighthMeter 21 + 3 * eighthMeter 7 = 3 * eighthMeter 14 + eighthMeter 0) := by decide

theorem prefetch_first_eighthMeter_m8_residue (k : Nat) : eighthMeter (8 * k) = 65 * k + 128 * (costPairs k) ∧ eighthMeter (8 * k + 1) = 1 + 81 * k + 128 * (costPairs k) ∧ eighthMeter (8 * k + 2) = 4 + 97 * k + 128 * (costPairs k) ∧ eighthMeter (8 * k + 3) = 9 + 113 * k + 128 * (costPairs k) ∧ eighthMeter (8 * k + 4) = 16 + 129 * k + 128 * (costPairs k) ∧ eighthMeter (8 * k + 5) = 25 + 145 * k + 128 * (costPairs k) ∧ eighthMeter (8 * k + 6) = 36 + 161 * k + 128 * (costPairs k) ∧ eighthMeter (8 * k + 7) = 49 + 177 * k + 128 * (costPairs k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rcases ih with ⟨ih_0, ih_1, ih_2, ih_3, ih_4, ih_5, ih_6, ih_7⟩
    have square : (8 * k) * (8 * k) = 8 * 8 * (k + 2 * costPairs k) := residue_scaled_square 8 k
    have ite_yes (u v : Nat) : (if True then u else v) = u := rfl
    have ite_no (u v : Nat) : (if False then u else v) = v := rfl
    have mod_0 : (8 * k) % 8 = 0 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no; omega
    have div_0_2 : (8 * k) / 2 = 4 * k + 0 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0; omega
    have div_0_4 : (8 * k) / 4 = 2 * k + 0 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2; omega
    have div_0_8 : (8 * k) / 8 = k + 0 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4; omega
    have mod_1 : (8 * k + 1) % 8 = 1 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8; omega
    have div_1_2 : (8 * k + 1) / 2 = 4 * k + 0 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1; omega
    have div_1_4 : (8 * k + 1) / 4 = 2 * k + 0 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2; omega
    have div_1_8 : (8 * k + 1) / 8 = k + 0 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4; omega
    have mod_2 : (8 * k + 2) % 8 = 2 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8; omega
    have div_2_2 : (8 * k + 2) / 2 = 4 * k + 1 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2; omega
    have div_2_4 : (8 * k + 2) / 4 = 2 * k + 0 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2; omega
    have div_2_8 : (8 * k + 2) / 8 = k + 0 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4; omega
    have mod_3 : (8 * k + 3) % 8 = 3 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8; omega
    have div_3_2 : (8 * k + 3) / 2 = 4 * k + 1 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3; omega
    have div_3_4 : (8 * k + 3) / 4 = 2 * k + 0 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2; omega
    have div_3_8 : (8 * k + 3) / 8 = k + 0 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4; omega
    have mod_4 : (8 * k + 4) % 8 = 4 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8; omega
    have div_4_2 : (8 * k + 4) / 2 = 4 * k + 2 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4; omega
    have div_4_4 : (8 * k + 4) / 4 = 2 * k + 1 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2; omega
    have div_4_8 : (8 * k + 4) / 8 = k + 0 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4; omega
    have mod_5 : (8 * k + 5) % 8 = 5 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8; omega
    have div_5_2 : (8 * k + 5) / 2 = 4 * k + 2 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8 mod_5; omega
    have div_5_4 : (8 * k + 5) / 4 = 2 * k + 1 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8 mod_5 div_5_2; omega
    have div_5_8 : (8 * k + 5) / 8 = k + 0 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8 mod_5 div_5_2 div_5_4; omega
    have mod_6 : (8 * k + 6) % 8 = 6 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8 mod_5 div_5_2 div_5_4 div_5_8; omega
    have div_6_2 : (8 * k + 6) / 2 = 4 * k + 3 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8 mod_5 div_5_2 div_5_4 div_5_8 mod_6; omega
    have div_6_4 : (8 * k + 6) / 4 = 2 * k + 1 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8 mod_5 div_5_2 div_5_4 div_5_8 mod_6 div_6_2; omega
    have div_6_8 : (8 * k + 6) / 8 = k + 0 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8 mod_5 div_5_2 div_5_4 div_5_8 mod_6 div_6_2 div_6_4; omega
    have mod_7 : (8 * k + 7) % 8 = 7 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8 mod_5 div_5_2 div_5_4 div_5_8 mod_6 div_6_2 div_6_4 div_6_8; omega
    have div_7_2 : (8 * k + 7) / 2 = 4 * k + 3 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8 mod_5 div_5_2 div_5_4 div_5_8 mod_6 div_6_2 div_6_4 div_6_8 mod_7; omega
    have div_7_4 : (8 * k + 7) / 4 = 2 * k + 1 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8 mod_5 div_5_2 div_5_4 div_5_8 mod_6 div_6_2 div_6_4 div_6_8 mod_7 div_7_2; omega
    have div_7_8 : (8 * k + 7) / 8 = k + 0 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8 mod_5 div_5_2 div_5_4 div_5_8 mod_6 div_6_2 div_6_4 div_6_8 mod_7 div_7_2 div_7_4; omega
    have mod_8 : (8 * k + 8) % 8 = 0 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8 mod_5 div_5_2 div_5_4 div_5_8 mod_6 div_6_2 div_6_4 div_6_8 mod_7 div_7_2 div_7_4 div_7_8; omega
    have div_8_2 : (8 * k + 8) / 2 = 4 * k + 4 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8 mod_5 div_5_2 div_5_4 div_5_8 mod_6 div_6_2 div_6_4 div_6_8 mod_7 div_7_2 div_7_4 div_7_8 mod_8; omega
    have div_8_4 : (8 * k + 8) / 4 = 2 * k + 2 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8 mod_5 div_5_2 div_5_4 div_5_8 mod_6 div_6_2 div_6_4 div_6_8 mod_7 div_7_2 div_7_4 div_7_8 mod_8 div_8_2; omega
    have div_8_8 : (8 * k + 8) / 8 = k + 1 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8 mod_5 div_5_2 div_5_4 div_5_8 mod_6 div_6_2 div_6_4 div_6_8 mod_7 div_7_2 div_7_4 div_7_8 mod_8 div_8_2 div_8_4; omega
    have mod_9 : (8 * k + 9) % 8 = 1 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8 mod_5 div_5_2 div_5_4 div_5_8 mod_6 div_6_2 div_6_4 div_6_8 mod_7 div_7_2 div_7_4 div_7_8 mod_8 div_8_2 div_8_4 div_8_8; omega
    have div_9_2 : (8 * k + 9) / 2 = 4 * k + 4 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8 mod_5 div_5_2 div_5_4 div_5_8 mod_6 div_6_2 div_6_4 div_6_8 mod_7 div_7_2 div_7_4 div_7_8 mod_8 div_8_2 div_8_4 div_8_8 mod_9; omega
    have div_9_4 : (8 * k + 9) / 4 = 2 * k + 2 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8 mod_5 div_5_2 div_5_4 div_5_8 mod_6 div_6_2 div_6_4 div_6_8 mod_7 div_7_2 div_7_4 div_7_8 mod_8 div_8_2 div_8_4 div_8_8 mod_9 div_9_2; omega
    have div_9_8 : (8 * k + 9) / 8 = k + 1 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8 mod_5 div_5_2 div_5_4 div_5_8 mod_6 div_6_2 div_6_4 div_6_8 mod_7 div_7_2 div_7_4 div_7_8 mod_8 div_8_2 div_8_4 div_8_8 mod_9 div_9_2 div_9_4; omega
    have mod_10 : (8 * k + 10) % 8 = 2 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8 mod_5 div_5_2 div_5_4 div_5_8 mod_6 div_6_2 div_6_4 div_6_8 mod_7 div_7_2 div_7_4 div_7_8 mod_8 div_8_2 div_8_4 div_8_8 mod_9 div_9_2 div_9_4 div_9_8; omega
    have div_10_2 : (8 * k + 10) / 2 = 4 * k + 5 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8 mod_5 div_5_2 div_5_4 div_5_8 mod_6 div_6_2 div_6_4 div_6_8 mod_7 div_7_2 div_7_4 div_7_8 mod_8 div_8_2 div_8_4 div_8_8 mod_9 div_9_2 div_9_4 div_9_8 mod_10; omega
    have div_10_4 : (8 * k + 10) / 4 = 2 * k + 2 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8 mod_5 div_5_2 div_5_4 div_5_8 mod_6 div_6_2 div_6_4 div_6_8 mod_7 div_7_2 div_7_4 div_7_8 mod_8 div_8_2 div_8_4 div_8_8 mod_9 div_9_2 div_9_4 div_9_8 mod_10 div_10_2; omega
    have div_10_8 : (8 * k + 10) / 8 = k + 1 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8 mod_5 div_5_2 div_5_4 div_5_8 mod_6 div_6_2 div_6_4 div_6_8 mod_7 div_7_2 div_7_4 div_7_8 mod_8 div_8_2 div_8_4 div_8_8 mod_9 div_9_2 div_9_4 div_9_8 mod_10 div_10_2 div_10_4; omega
    have mod_11 : (8 * k + 11) % 8 = 3 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8 mod_5 div_5_2 div_5_4 div_5_8 mod_6 div_6_2 div_6_4 div_6_8 mod_7 div_7_2 div_7_4 div_7_8 mod_8 div_8_2 div_8_4 div_8_8 mod_9 div_9_2 div_9_4 div_9_8 mod_10 div_10_2 div_10_4 div_10_8; omega
    have div_11_2 : (8 * k + 11) / 2 = 4 * k + 5 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8 mod_5 div_5_2 div_5_4 div_5_8 mod_6 div_6_2 div_6_4 div_6_8 mod_7 div_7_2 div_7_4 div_7_8 mod_8 div_8_2 div_8_4 div_8_8 mod_9 div_9_2 div_9_4 div_9_8 mod_10 div_10_2 div_10_4 div_10_8 mod_11; omega
    have div_11_4 : (8 * k + 11) / 4 = 2 * k + 2 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8 mod_5 div_5_2 div_5_4 div_5_8 mod_6 div_6_2 div_6_4 div_6_8 mod_7 div_7_2 div_7_4 div_7_8 mod_8 div_8_2 div_8_4 div_8_8 mod_9 div_9_2 div_9_4 div_9_8 mod_10 div_10_2 div_10_4 div_10_8 mod_11 div_11_2; omega
    have div_11_8 : (8 * k + 11) / 8 = k + 1 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8 mod_5 div_5_2 div_5_4 div_5_8 mod_6 div_6_2 div_6_4 div_6_8 mod_7 div_7_2 div_7_4 div_7_8 mod_8 div_8_2 div_8_4 div_8_8 mod_9 div_9_2 div_9_4 div_9_8 mod_10 div_10_2 div_10_4 div_10_8 mod_11 div_11_2 div_11_4; omega
    have mod_12 : (8 * k + 12) % 8 = 4 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8 mod_5 div_5_2 div_5_4 div_5_8 mod_6 div_6_2 div_6_4 div_6_8 mod_7 div_7_2 div_7_4 div_7_8 mod_8 div_8_2 div_8_4 div_8_8 mod_9 div_9_2 div_9_4 div_9_8 mod_10 div_10_2 div_10_4 div_10_8 mod_11 div_11_2 div_11_4 div_11_8; omega
    have div_12_2 : (8 * k + 12) / 2 = 4 * k + 6 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8 mod_5 div_5_2 div_5_4 div_5_8 mod_6 div_6_2 div_6_4 div_6_8 mod_7 div_7_2 div_7_4 div_7_8 mod_8 div_8_2 div_8_4 div_8_8 mod_9 div_9_2 div_9_4 div_9_8 mod_10 div_10_2 div_10_4 div_10_8 mod_11 div_11_2 div_11_4 div_11_8 mod_12; omega
    have div_12_4 : (8 * k + 12) / 4 = 2 * k + 3 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8 mod_5 div_5_2 div_5_4 div_5_8 mod_6 div_6_2 div_6_4 div_6_8 mod_7 div_7_2 div_7_4 div_7_8 mod_8 div_8_2 div_8_4 div_8_8 mod_9 div_9_2 div_9_4 div_9_8 mod_10 div_10_2 div_10_4 div_10_8 mod_11 div_11_2 div_11_4 div_11_8 mod_12 div_12_2; omega
    have div_12_8 : (8 * k + 12) / 8 = k + 1 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8 mod_5 div_5_2 div_5_4 div_5_8 mod_6 div_6_2 div_6_4 div_6_8 mod_7 div_7_2 div_7_4 div_7_8 mod_8 div_8_2 div_8_4 div_8_8 mod_9 div_9_2 div_9_4 div_9_8 mod_10 div_10_2 div_10_4 div_10_8 mod_11 div_11_2 div_11_4 div_11_8 mod_12 div_12_2 div_12_4; omega
    have mod_13 : (8 * k + 13) % 8 = 5 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8 mod_5 div_5_2 div_5_4 div_5_8 mod_6 div_6_2 div_6_4 div_6_8 mod_7 div_7_2 div_7_4 div_7_8 mod_8 div_8_2 div_8_4 div_8_8 mod_9 div_9_2 div_9_4 div_9_8 mod_10 div_10_2 div_10_4 div_10_8 mod_11 div_11_2 div_11_4 div_11_8 mod_12 div_12_2 div_12_4 div_12_8; omega
    have div_13_2 : (8 * k + 13) / 2 = 4 * k + 6 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8 mod_5 div_5_2 div_5_4 div_5_8 mod_6 div_6_2 div_6_4 div_6_8 mod_7 div_7_2 div_7_4 div_7_8 mod_8 div_8_2 div_8_4 div_8_8 mod_9 div_9_2 div_9_4 div_9_8 mod_10 div_10_2 div_10_4 div_10_8 mod_11 div_11_2 div_11_4 div_11_8 mod_12 div_12_2 div_12_4 div_12_8 mod_13; omega
    have div_13_4 : (8 * k + 13) / 4 = 2 * k + 3 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8 mod_5 div_5_2 div_5_4 div_5_8 mod_6 div_6_2 div_6_4 div_6_8 mod_7 div_7_2 div_7_4 div_7_8 mod_8 div_8_2 div_8_4 div_8_8 mod_9 div_9_2 div_9_4 div_9_8 mod_10 div_10_2 div_10_4 div_10_8 mod_11 div_11_2 div_11_4 div_11_8 mod_12 div_12_2 div_12_4 div_12_8 mod_13 div_13_2; omega
    have div_13_8 : (8 * k + 13) / 8 = k + 1 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8 mod_5 div_5_2 div_5_4 div_5_8 mod_6 div_6_2 div_6_4 div_6_8 mod_7 div_7_2 div_7_4 div_7_8 mod_8 div_8_2 div_8_4 div_8_8 mod_9 div_9_2 div_9_4 div_9_8 mod_10 div_10_2 div_10_4 div_10_8 mod_11 div_11_2 div_11_4 div_11_8 mod_12 div_12_2 div_12_4 div_12_8 mod_13 div_13_2 div_13_4; omega
    have mod_14 : (8 * k + 14) % 8 = 6 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8 mod_5 div_5_2 div_5_4 div_5_8 mod_6 div_6_2 div_6_4 div_6_8 mod_7 div_7_2 div_7_4 div_7_8 mod_8 div_8_2 div_8_4 div_8_8 mod_9 div_9_2 div_9_4 div_9_8 mod_10 div_10_2 div_10_4 div_10_8 mod_11 div_11_2 div_11_4 div_11_8 mod_12 div_12_2 div_12_4 div_12_8 mod_13 div_13_2 div_13_4 div_13_8; omega
    have div_14_2 : (8 * k + 14) / 2 = 4 * k + 7 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8 mod_5 div_5_2 div_5_4 div_5_8 mod_6 div_6_2 div_6_4 div_6_8 mod_7 div_7_2 div_7_4 div_7_8 mod_8 div_8_2 div_8_4 div_8_8 mod_9 div_9_2 div_9_4 div_9_8 mod_10 div_10_2 div_10_4 div_10_8 mod_11 div_11_2 div_11_4 div_11_8 mod_12 div_12_2 div_12_4 div_12_8 mod_13 div_13_2 div_13_4 div_13_8 mod_14; omega
    have div_14_4 : (8 * k + 14) / 4 = 2 * k + 3 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8 mod_5 div_5_2 div_5_4 div_5_8 mod_6 div_6_2 div_6_4 div_6_8 mod_7 div_7_2 div_7_4 div_7_8 mod_8 div_8_2 div_8_4 div_8_8 mod_9 div_9_2 div_9_4 div_9_8 mod_10 div_10_2 div_10_4 div_10_8 mod_11 div_11_2 div_11_4 div_11_8 mod_12 div_12_2 div_12_4 div_12_8 mod_13 div_13_2 div_13_4 div_13_8 mod_14 div_14_2; omega
    have div_14_8 : (8 * k + 14) / 8 = k + 1 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8 mod_5 div_5_2 div_5_4 div_5_8 mod_6 div_6_2 div_6_4 div_6_8 mod_7 div_7_2 div_7_4 div_7_8 mod_8 div_8_2 div_8_4 div_8_8 mod_9 div_9_2 div_9_4 div_9_8 mod_10 div_10_2 div_10_4 div_10_8 mod_11 div_11_2 div_11_4 div_11_8 mod_12 div_12_2 div_12_4 div_12_8 mod_13 div_13_2 div_13_4 div_13_8 mod_14 div_14_2 div_14_4; omega
    have mod_15 : (8 * k + 15) % 8 = 7 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8 mod_5 div_5_2 div_5_4 div_5_8 mod_6 div_6_2 div_6_4 div_6_8 mod_7 div_7_2 div_7_4 div_7_8 mod_8 div_8_2 div_8_4 div_8_8 mod_9 div_9_2 div_9_4 div_9_8 mod_10 div_10_2 div_10_4 div_10_8 mod_11 div_11_2 div_11_4 div_11_8 mod_12 div_12_2 div_12_4 div_12_8 mod_13 div_13_2 div_13_4 div_13_8 mod_14 div_14_2 div_14_4 div_14_8; omega
    have div_15_2 : (8 * k + 15) / 2 = 4 * k + 7 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8 mod_5 div_5_2 div_5_4 div_5_8 mod_6 div_6_2 div_6_4 div_6_8 mod_7 div_7_2 div_7_4 div_7_8 mod_8 div_8_2 div_8_4 div_8_8 mod_9 div_9_2 div_9_4 div_9_8 mod_10 div_10_2 div_10_4 div_10_8 mod_11 div_11_2 div_11_4 div_11_8 mod_12 div_12_2 div_12_4 div_12_8 mod_13 div_13_2 div_13_4 div_13_8 mod_14 div_14_2 div_14_4 div_14_8 mod_15; omega
    have div_15_4 : (8 * k + 15) / 4 = 2 * k + 3 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8 mod_5 div_5_2 div_5_4 div_5_8 mod_6 div_6_2 div_6_4 div_6_8 mod_7 div_7_2 div_7_4 div_7_8 mod_8 div_8_2 div_8_4 div_8_8 mod_9 div_9_2 div_9_4 div_9_8 mod_10 div_10_2 div_10_4 div_10_8 mod_11 div_11_2 div_11_4 div_11_8 mod_12 div_12_2 div_12_4 div_12_8 mod_13 div_13_2 div_13_4 div_13_8 mod_14 div_14_2 div_14_4 div_14_8 mod_15 div_15_2; omega
    have div_15_8 : (8 * k + 15) / 8 = k + 1 := by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8 mod_5 div_5_2 div_5_4 div_5_8 mod_6 div_6_2 div_6_4 div_6_8 mod_7 div_7_2 div_7_4 div_7_8 mod_8 div_8_2 div_8_4 div_8_8 mod_9 div_9_2 div_9_4 div_9_8 mod_10 div_10_2 div_10_4 div_10_8 mod_11 div_11_2 div_11_4 div_11_8 mod_12 div_12_2 div_12_4 div_12_8 mod_13 div_13_2 div_13_4 div_13_8 mod_14 div_14_2 div_14_4 div_14_8 mod_15 div_15_2 div_15_4; omega
    have ite_0_0 (u v : Nat) : (if (0 : Nat) = 0 then u else v) = u := ite_eq_left (by decide)
    have ite_0_1 (u v : Nat) : (if (0 : Nat) = 1 then u else v) = v := ite_eq_right (by decide)
    have ite_0_2 (u v : Nat) : (if (0 : Nat) = 2 then u else v) = v := ite_eq_right (by decide)
    have ite_0_3 (u v : Nat) : (if (0 : Nat) = 3 then u else v) = v := ite_eq_right (by decide)
    have ite_0_4 (u v : Nat) : (if (0 : Nat) = 4 then u else v) = v := ite_eq_right (by decide)
    have ite_0_5 (u v : Nat) : (if (0 : Nat) = 5 then u else v) = v := ite_eq_right (by decide)
    have ite_0_6 (u v : Nat) : (if (0 : Nat) = 6 then u else v) = v := ite_eq_right (by decide)
    have ite_0_7 (u v : Nat) : (if (0 : Nat) = 7 then u else v) = v := ite_eq_right (by decide)
    have ite_1_0 (u v : Nat) : (if (1 : Nat) = 0 then u else v) = v := ite_eq_right (by decide)
    have ite_1_1 (u v : Nat) : (if (1 : Nat) = 1 then u else v) = u := ite_eq_left (by decide)
    have ite_1_2 (u v : Nat) : (if (1 : Nat) = 2 then u else v) = v := ite_eq_right (by decide)
    have ite_1_3 (u v : Nat) : (if (1 : Nat) = 3 then u else v) = v := ite_eq_right (by decide)
    have ite_1_4 (u v : Nat) : (if (1 : Nat) = 4 then u else v) = v := ite_eq_right (by decide)
    have ite_1_5 (u v : Nat) : (if (1 : Nat) = 5 then u else v) = v := ite_eq_right (by decide)
    have ite_1_6 (u v : Nat) : (if (1 : Nat) = 6 then u else v) = v := ite_eq_right (by decide)
    have ite_1_7 (u v : Nat) : (if (1 : Nat) = 7 then u else v) = v := ite_eq_right (by decide)
    have ite_2_0 (u v : Nat) : (if (2 : Nat) = 0 then u else v) = v := ite_eq_right (by decide)
    have ite_2_1 (u v : Nat) : (if (2 : Nat) = 1 then u else v) = v := ite_eq_right (by decide)
    have ite_2_2 (u v : Nat) : (if (2 : Nat) = 2 then u else v) = u := ite_eq_left (by decide)
    have ite_2_3 (u v : Nat) : (if (2 : Nat) = 3 then u else v) = v := ite_eq_right (by decide)
    have ite_2_4 (u v : Nat) : (if (2 : Nat) = 4 then u else v) = v := ite_eq_right (by decide)
    have ite_2_5 (u v : Nat) : (if (2 : Nat) = 5 then u else v) = v := ite_eq_right (by decide)
    have ite_2_6 (u v : Nat) : (if (2 : Nat) = 6 then u else v) = v := ite_eq_right (by decide)
    have ite_2_7 (u v : Nat) : (if (2 : Nat) = 7 then u else v) = v := ite_eq_right (by decide)
    have ite_3_0 (u v : Nat) : (if (3 : Nat) = 0 then u else v) = v := ite_eq_right (by decide)
    have ite_3_1 (u v : Nat) : (if (3 : Nat) = 1 then u else v) = v := ite_eq_right (by decide)
    have ite_3_2 (u v : Nat) : (if (3 : Nat) = 2 then u else v) = v := ite_eq_right (by decide)
    have ite_3_3 (u v : Nat) : (if (3 : Nat) = 3 then u else v) = u := ite_eq_left (by decide)
    have ite_3_4 (u v : Nat) : (if (3 : Nat) = 4 then u else v) = v := ite_eq_right (by decide)
    have ite_3_5 (u v : Nat) : (if (3 : Nat) = 5 then u else v) = v := ite_eq_right (by decide)
    have ite_3_6 (u v : Nat) : (if (3 : Nat) = 6 then u else v) = v := ite_eq_right (by decide)
    have ite_3_7 (u v : Nat) : (if (3 : Nat) = 7 then u else v) = v := ite_eq_right (by decide)
    have ite_4_0 (u v : Nat) : (if (4 : Nat) = 0 then u else v) = v := ite_eq_right (by decide)
    have ite_4_1 (u v : Nat) : (if (4 : Nat) = 1 then u else v) = v := ite_eq_right (by decide)
    have ite_4_2 (u v : Nat) : (if (4 : Nat) = 2 then u else v) = v := ite_eq_right (by decide)
    have ite_4_3 (u v : Nat) : (if (4 : Nat) = 3 then u else v) = v := ite_eq_right (by decide)
    have ite_4_4 (u v : Nat) : (if (4 : Nat) = 4 then u else v) = u := ite_eq_left (by decide)
    have ite_4_5 (u v : Nat) : (if (4 : Nat) = 5 then u else v) = v := ite_eq_right (by decide)
    have ite_4_6 (u v : Nat) : (if (4 : Nat) = 6 then u else v) = v := ite_eq_right (by decide)
    have ite_4_7 (u v : Nat) : (if (4 : Nat) = 7 then u else v) = v := ite_eq_right (by decide)
    have ite_5_0 (u v : Nat) : (if (5 : Nat) = 0 then u else v) = v := ite_eq_right (by decide)
    have ite_5_1 (u v : Nat) : (if (5 : Nat) = 1 then u else v) = v := ite_eq_right (by decide)
    have ite_5_2 (u v : Nat) : (if (5 : Nat) = 2 then u else v) = v := ite_eq_right (by decide)
    have ite_5_3 (u v : Nat) : (if (5 : Nat) = 3 then u else v) = v := ite_eq_right (by decide)
    have ite_5_4 (u v : Nat) : (if (5 : Nat) = 4 then u else v) = v := ite_eq_right (by decide)
    have ite_5_5 (u v : Nat) : (if (5 : Nat) = 5 then u else v) = u := ite_eq_left (by decide)
    have ite_5_6 (u v : Nat) : (if (5 : Nat) = 6 then u else v) = v := ite_eq_right (by decide)
    have ite_5_7 (u v : Nat) : (if (5 : Nat) = 7 then u else v) = v := ite_eq_right (by decide)
    have ite_6_0 (u v : Nat) : (if (6 : Nat) = 0 then u else v) = v := ite_eq_right (by decide)
    have ite_6_1 (u v : Nat) : (if (6 : Nat) = 1 then u else v) = v := ite_eq_right (by decide)
    have ite_6_2 (u v : Nat) : (if (6 : Nat) = 2 then u else v) = v := ite_eq_right (by decide)
    have ite_6_3 (u v : Nat) : (if (6 : Nat) = 3 then u else v) = v := ite_eq_right (by decide)
    have ite_6_4 (u v : Nat) : (if (6 : Nat) = 4 then u else v) = v := ite_eq_right (by decide)
    have ite_6_5 (u v : Nat) : (if (6 : Nat) = 5 then u else v) = v := ite_eq_right (by decide)
    have ite_6_6 (u v : Nat) : (if (6 : Nat) = 6 then u else v) = u := ite_eq_left (by decide)
    have ite_6_7 (u v : Nat) : (if (6 : Nat) = 7 then u else v) = v := ite_eq_right (by decide)
    have ite_7_0 (u v : Nat) : (if (7 : Nat) = 0 then u else v) = v := ite_eq_right (by decide)
    have ite_7_1 (u v : Nat) : (if (7 : Nat) = 1 then u else v) = v := ite_eq_right (by decide)
    have ite_7_2 (u v : Nat) : (if (7 : Nat) = 2 then u else v) = v := ite_eq_right (by decide)
    have ite_7_3 (u v : Nat) : (if (7 : Nat) = 3 then u else v) = v := ite_eq_right (by decide)
    have ite_7_4 (u v : Nat) : (if (7 : Nat) = 4 then u else v) = v := ite_eq_right (by decide)
    have ite_7_5 (u v : Nat) : (if (7 : Nat) = 5 then u else v) = v := ite_eq_right (by decide)
    have ite_7_6 (u v : Nat) : (if (7 : Nat) = 6 then u else v) = v := ite_eq_right (by decide)
    have ite_7_7 (u v : Nat) : (if (7 : Nat) = 7 then u else v) = u := ite_eq_left (by decide)
    rw [show 8 * (k + 1) = 8 * k + 8 by clear ih_0 ih_1 ih_2 ih_3 ih_4 ih_5 ih_6 ih_7 square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8 mod_5 div_5_2 div_5_4 div_5_8 mod_6 div_6_2 div_6_4 div_6_8 mod_7 div_7_2 div_7_4 div_7_8 mod_8 div_8_2 div_8_4 div_8_8 mod_9 div_9_2 div_9_4 div_9_8 mod_10 div_10_2 div_10_4 div_10_8 mod_11 div_11_2 div_11_4 div_11_8 mod_12 div_12_2 div_12_4 div_12_8 mod_13 div_13_2 div_13_4 div_13_8 mod_14 div_14_2 div_14_4 div_14_8 mod_15 div_15_2 div_15_4 div_15_8 ite_0_0 ite_0_1 ite_0_2 ite_0_3 ite_0_4 ite_0_5 ite_0_6 ite_0_7 ite_1_0 ite_1_1 ite_1_2 ite_1_3 ite_1_4 ite_1_5 ite_1_6 ite_1_7 ite_2_0 ite_2_1 ite_2_2 ite_2_3 ite_2_4 ite_2_5 ite_2_6 ite_2_7 ite_3_0 ite_3_1 ite_3_2 ite_3_3 ite_3_4 ite_3_5 ite_3_6 ite_3_7 ite_4_0 ite_4_1 ite_4_2 ite_4_3 ite_4_4 ite_4_5 ite_4_6 ite_4_7 ite_5_0 ite_5_1 ite_5_2 ite_5_3 ite_5_4 ite_5_5 ite_5_6 ite_5_7 ite_6_0 ite_6_1 ite_6_2 ite_6_3 ite_6_4 ite_6_5 ite_6_6 ite_6_7 ite_7_0 ite_7_1 ite_7_2 ite_7_3 ite_7_4 ite_7_5 ite_7_6 ite_7_7; omega]
    simp only [eighthMeter, ih_0, ih_1, ih_2, ih_3, ih_4, ih_5, ih_6, ih_7, square, ite_yes, ite_no, mod_0, div_0_2, div_0_4, div_0_8, mod_1, div_1_2, div_1_4, div_1_8, mod_2, div_2_2, div_2_4, div_2_8, mod_3, div_3_2, div_3_4, div_3_8, mod_4, div_4_2, div_4_4, div_4_8, mod_5, div_5_2, div_5_4, div_5_8, mod_6, div_6_2, div_6_4, div_6_8, mod_7, div_7_2, div_7_4, div_7_8, mod_8, div_8_2, div_8_4, div_8_8, mod_9, div_9_2, div_9_4, div_9_8, mod_10, div_10_2, div_10_4, div_10_8, mod_11, div_11_2, div_11_4, div_11_8, mod_12, div_12_2, div_12_4, div_12_8, mod_13, div_13_2, div_13_4, div_13_8, mod_14, div_14_2, div_14_4, div_14_8, mod_15, div_15_2, div_15_4, div_15_8, ite_0_0, ite_0_1, ite_0_2, ite_0_3, ite_0_4, ite_0_5, ite_0_6, ite_0_7, ite_1_0, ite_1_1, ite_1_2, ite_1_3, ite_1_4, ite_1_5, ite_1_6, ite_1_7, ite_2_0, ite_2_1, ite_2_2, ite_2_3, ite_2_4, ite_2_5, ite_2_6, ite_2_7, ite_3_0, ite_3_1, ite_3_2, ite_3_3, ite_3_4, ite_3_5, ite_3_6, ite_3_7, ite_4_0, ite_4_1, ite_4_2, ite_4_3, ite_4_4, ite_4_5, ite_4_6, ite_4_7, ite_5_0, ite_5_1, ite_5_2, ite_5_3, ite_5_4, ite_5_5, ite_5_6, ite_5_7, ite_6_0, ite_6_1, ite_6_2, ite_6_3, ite_6_4, ite_6_5, ite_6_6, ite_6_7, ite_7_0, ite_7_1, ite_7_2, ite_7_3, ite_7_4, ite_7_5, ite_7_6, ite_7_7, costPairs, Nat.add_zero, Nat.zero_add, Nat.mul_zero, Nat.mul_one, Nat.zero_mul, Nat.one_mul, Nat.sub_self, Nat.sub_zero, Nat.mul_succ, true_and, and_true, Nat.add_assoc, Nat.mul_add, Nat.add_mul] <;> (clear square ite_yes ite_no mod_0 div_0_2 div_0_4 div_0_8 mod_1 div_1_2 div_1_4 div_1_8 mod_2 div_2_2 div_2_4 div_2_8 mod_3 div_3_2 div_3_4 div_3_8 mod_4 div_4_2 div_4_4 div_4_8 mod_5 div_5_2 div_5_4 div_5_8 mod_6 div_6_2 div_6_4 div_6_8 mod_7 div_7_2 div_7_4 div_7_8 mod_8 div_8_2 div_8_4 div_8_8 mod_9 div_9_2 div_9_4 div_9_8 mod_10 div_10_2 div_10_4 div_10_8 mod_11 div_11_2 div_11_4 div_11_8 mod_12 div_12_2 div_12_4 div_12_8 mod_13 div_13_2 div_13_4 div_13_8 mod_14 div_14_2 div_14_4 div_14_8 mod_15 div_15_2 div_15_4 div_15_8 ite_0_0 ite_0_1 ite_0_2 ite_0_3 ite_0_4 ite_0_5 ite_0_6 ite_0_7 ite_1_0 ite_1_1 ite_1_2 ite_1_3 ite_1_4 ite_1_5 ite_1_6 ite_1_7 ite_2_0 ite_2_1 ite_2_2 ite_2_3 ite_2_4 ite_2_5 ite_2_6 ite_2_7 ite_3_0 ite_3_1 ite_3_2 ite_3_3 ite_3_4 ite_3_5 ite_3_6 ite_3_7 ite_4_0 ite_4_1 ite_4_2 ite_4_3 ite_4_4 ite_4_5 ite_4_6 ite_4_7 ite_5_0 ite_5_1 ite_5_2 ite_5_3 ite_5_4 ite_5_5 ite_5_6 ite_5_7 ite_6_0 ite_6_1 ite_6_2 ite_6_3 ite_6_4 ite_6_5 ite_6_6 ite_6_7 ite_7_0 ite_7_1 ite_7_2 ite_7_3 ite_7_4 ite_7_5 ite_7_6 ite_7_7; omega)

theorem prefetch_first_eighthMeter_m8 (n : Nat) : eighthMeter n = if n % 8 = 0 then 65 * (n / 8) + 128 * (costPairs (n / 8)) else if n % 8 = 1 then 1 + 81 * (n / 8) + 128 * (costPairs (n / 8)) else if n % 8 = 2 then 4 + 97 * (n / 8) + 128 * (costPairs (n / 8)) else if n % 8 = 3 then 9 + 113 * (n / 8) + 128 * (costPairs (n / 8)) else if n % 8 = 4 then 16 + 129 * (n / 8) + 128 * (costPairs (n / 8)) else if n % 8 = 5 then 25 + 145 * (n / 8) + 128 * (costPairs (n / 8)) else if n % 8 = 6 then 36 + 161 * (n / 8) + 128 * (costPairs (n / 8)) else 49 + 177 * (n / 8) + 128 * (costPairs (n / 8)) := by
  have hm : n % 8 < 8 := Nat.mod_lt n (by decide)
  have hr : n % 8 = 0 ∨ n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 4 ∨ n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7 := by omega
  rcases hr with h | h | h | h | h | h | h | h
  · have hn : n = 8 * (n / 8) + 0 := by omega
    simpa [h] using (congrArg eighthMeter hn).trans (prefetch_first_eighthMeter_m8_residue (n / 8)).1
  · have hn : n = 8 * (n / 8) + 1 := by omega
    simpa [h] using (congrArg eighthMeter hn).trans (prefetch_first_eighthMeter_m8_residue (n / 8)).2.1
  · have hn : n = 8 * (n / 8) + 2 := by omega
    simpa [h] using (congrArg eighthMeter hn).trans (prefetch_first_eighthMeter_m8_residue (n / 8)).2.2.1
  · have hn : n = 8 * (n / 8) + 3 := by omega
    simpa [h] using (congrArg eighthMeter hn).trans (prefetch_first_eighthMeter_m8_residue (n / 8)).2.2.2.1
  · have hn : n = 8 * (n / 8) + 4 := by omega
    simpa [h] using (congrArg eighthMeter hn).trans (prefetch_first_eighthMeter_m8_residue (n / 8)).2.2.2.2.1
  · have hn : n = 8 * (n / 8) + 5 := by omega
    simpa [h] using (congrArg eighthMeter hn).trans (prefetch_first_eighthMeter_m8_residue (n / 8)).2.2.2.2.2.1
  · have hn : n = 8 * (n / 8) + 6 := by omega
    simpa [h] using (congrArg eighthMeter hn).trans (prefetch_first_eighthMeter_m8_residue (n / 8)).2.2.2.2.2.2.1
  · have hn : n = 8 * (n / 8) + 7 := by omega
    simpa [h] using (congrArg eighthMeter hn).trans (prefetch_first_eighthMeter_m8_residue (n / 8)).2.2.2.2.2.2.2

theorem prefetch_first_cubicMeter_m1_stride : ¬ (cubicMeter 3 + 3 * cubicMeter 1 = 3 * cubicMeter 2 + cubicMeter 0) := by decide

theorem prefetch_first_cubicMeter_m2_stride : ¬ (cubicMeter 6 + 3 * cubicMeter 2 = 3 * cubicMeter 4 + cubicMeter 0) := by decide

theorem prefetch_first_cubicMeter_m3_stride : ¬ (cubicMeter 9 + 3 * cubicMeter 3 = 3 * cubicMeter 6 + cubicMeter 0) := by decide

theorem prefetch_first_cubicMeter_m4_stride : ¬ (cubicMeter 12 + 3 * cubicMeter 4 = 3 * cubicMeter 8 + cubicMeter 0) := by decide

theorem prefetch_first_cubicMeter_m5_stride : ¬ (cubicMeter 15 + 3 * cubicMeter 5 = 3 * cubicMeter 10 + cubicMeter 0) := by decide

theorem prefetch_first_cubicMeter_m6_stride : ¬ (cubicMeter 18 + 3 * cubicMeter 6 = 3 * cubicMeter 12 + cubicMeter 0) := by decide

theorem prefetch_first_cubicMeter_m7_stride : ¬ (cubicMeter 21 + 3 * cubicMeter 7 = 3 * cubicMeter 14 + cubicMeter 0) := by decide

theorem prefetch_first_cubicMeter_m8_stride : ¬ (cubicMeter 24 + 3 * cubicMeter 8 = 3 * cubicMeter 16 + cubicMeter 0) := by decide

theorem late_meter_reserved_refutation : ¬ (lateMeter 40 = (40 + 2 * (costPairs 40))) := by decide

theorem seen_plainCharge_0 : plainCharge 0 = 0 := by decide
theorem seen_plainCharge_1 : plainCharge 1 = 3 := by decide
theorem seen_plainCharge_2 : plainCharge 2 = 8 := by decide
theorem seen_plainCharge_3 : plainCharge 3 = 15 := by decide
theorem seen_plainCharge_4 : plainCharge 4 = 24 := by decide
theorem seen_plainCharge_5 : plainCharge 5 = 35 := by decide
theorem seen_plainCharge_6 : plainCharge 6 = 48 := by decide
theorem seen_plainCharge_7 : plainCharge 7 = 63 := by decide
theorem seen_plainCharge_8 : plainCharge 8 = 80 := by decide
theorem seen_plainCharge_9 : plainCharge 9 = 99 := by decide
theorem seen_plainCharge_10 : plainCharge 10 = 120 := by decide
theorem seen_plainCharge_11 : plainCharge 11 = 143 := by decide
theorem seen_plainCharge_12 : plainCharge 12 = 168 := by decide
theorem seen_plainCharge_13 : plainCharge 13 = 195 := by decide
theorem seen_plainCharge_14 : plainCharge 14 = 224 := by decide
theorem seen_plainCharge_15 : plainCharge 15 = 255 := by decide
theorem seen_plainCharge_16 : plainCharge 16 = 288 := by decide
theorem seen_plainCharge_17 : plainCharge 17 = 323 := by decide
theorem seen_plainCharge_18 : plainCharge 18 = 360 := by decide
theorem seen_plainCharge_19 : plainCharge 19 = 399 := by decide
theorem seen_plainCharge_20 : plainCharge 20 = 440 := by decide
theorem seen_plainCharge_21 : plainCharge 21 = 483 := by decide
theorem seen_plainCharge_22 : plainCharge 22 = 528 := by decide
theorem seen_plainCharge_23 : plainCharge 23 = 575 := by decide
theorem seen_plainCharge_24 : plainCharge 24 = 624 := by decide
theorem seen_plainCharge_25 : plainCharge 25 = 675 := by decide
theorem seen_plainCharge_26 : plainCharge 26 = 728 := by decide
theorem seen_plainCharge_27 : plainCharge 27 = 783 := by decide
theorem seen_plainCharge_28 : plainCharge 28 = 840 := by decide
theorem seen_plainCharge_29 : plainCharge 29 = 899 := by decide
theorem seen_plainCharge_30 : plainCharge 30 = 960 := by decide
theorem seen_plainCharge_31 : plainCharge 31 = 1023 := by decide
theorem seen_thirdFee_0 : thirdFee 0 = 0 := by decide
theorem seen_thirdFee_1 : thirdFee 1 = 1 := by decide
theorem seen_thirdFee_2 : thirdFee 2 = 4 := by decide
theorem seen_thirdFee_3 : thirdFee 3 = 10 := by decide
theorem seen_thirdFee_4 : thirdFee 4 = 17 := by decide
theorem seen_thirdFee_5 : thirdFee 5 = 26 := by decide
theorem seen_thirdFee_6 : thirdFee 6 = 38 := by decide
theorem seen_thirdFee_7 : thirdFee 7 = 51 := by decide
theorem seen_thirdFee_8 : thirdFee 8 = 66 := by decide
theorem seen_thirdFee_9 : thirdFee 9 = 84 := by decide
theorem seen_thirdFee_10 : thirdFee 10 = 103 := by decide
theorem seen_thirdFee_11 : thirdFee 11 = 124 := by decide
theorem seen_thirdFee_12 : thirdFee 12 = 148 := by decide
theorem seen_thirdFee_13 : thirdFee 13 = 173 := by decide
theorem seen_thirdFee_14 : thirdFee 14 = 200 := by decide
theorem seen_thirdFee_15 : thirdFee 15 = 230 := by decide
theorem seen_thirdFee_16 : thirdFee 16 = 261 := by decide
theorem seen_thirdFee_17 : thirdFee 17 = 294 := by decide
theorem seen_thirdFee_18 : thirdFee 18 = 330 := by decide
theorem seen_thirdFee_19 : thirdFee 19 = 367 := by decide
theorem seen_thirdFee_20 : thirdFee 20 = 406 := by decide
theorem seen_thirdFee_21 : thirdFee 21 = 448 := by decide
theorem seen_thirdFee_22 : thirdFee 22 = 491 := by decide
theorem seen_thirdFee_23 : thirdFee 23 = 536 := by decide
theorem seen_thirdFee_24 : thirdFee 24 = 584 := by decide
theorem seen_thirdFee_25 : thirdFee 25 = 633 := by decide
theorem seen_thirdFee_26 : thirdFee 26 = 684 := by decide
theorem seen_thirdFee_27 : thirdFee 27 = 738 := by decide
theorem seen_thirdFee_28 : thirdFee 28 = 793 := by decide
theorem seen_thirdFee_29 : thirdFee 29 = 850 := by decide
theorem seen_thirdFee_30 : thirdFee 30 = 910 := by decide
theorem seen_thirdFee_31 : thirdFee 31 = 971 := by decide
theorem seen_fifthMeter_0 : fifthMeter 0 = 0 := by decide
theorem seen_fifthMeter_1 : fifthMeter 1 = 1 := by decide
theorem seen_fifthMeter_2 : fifthMeter 2 = 4 := by decide
theorem seen_fifthMeter_3 : fifthMeter 3 = 9 := by decide
theorem seen_fifthMeter_4 : fifthMeter 4 = 16 := by decide
theorem seen_fifthMeter_5 : fifthMeter 5 = 27 := by decide
theorem seen_fifthMeter_6 : fifthMeter 6 = 38 := by decide
theorem seen_fifthMeter_7 : fifthMeter 7 = 51 := by decide
theorem seen_fifthMeter_8 : fifthMeter 8 = 66 := by decide
theorem seen_fifthMeter_9 : fifthMeter 9 = 83 := by decide
theorem seen_fifthMeter_10 : fifthMeter 10 = 104 := by decide
theorem seen_fifthMeter_11 : fifthMeter 11 = 125 := by decide
theorem seen_fifthMeter_12 : fifthMeter 12 = 148 := by decide
theorem seen_fifthMeter_13 : fifthMeter 13 = 173 := by decide
theorem seen_fifthMeter_14 : fifthMeter 14 = 200 := by decide
theorem seen_fifthMeter_15 : fifthMeter 15 = 231 := by decide
theorem seen_fifthMeter_16 : fifthMeter 16 = 262 := by decide
theorem seen_fifthMeter_17 : fifthMeter 17 = 295 := by decide
theorem seen_fifthMeter_18 : fifthMeter 18 = 330 := by decide
theorem seen_fifthMeter_19 : fifthMeter 19 = 367 := by decide
theorem seen_fifthMeter_20 : fifthMeter 20 = 408 := by decide
theorem seen_fifthMeter_21 : fifthMeter 21 = 449 := by decide
theorem seen_fifthMeter_22 : fifthMeter 22 = 492 := by decide
theorem seen_fifthMeter_23 : fifthMeter 23 = 537 := by decide
theorem seen_fifthMeter_24 : fifthMeter 24 = 584 := by decide
theorem seen_fifthMeter_25 : fifthMeter 25 = 635 := by decide
theorem seen_fifthMeter_26 : fifthMeter 26 = 686 := by decide
theorem seen_fifthMeter_27 : fifthMeter 27 = 739 := by decide
theorem seen_fifthMeter_28 : fifthMeter 28 = 794 := by decide
theorem seen_fifthMeter_29 : fifthMeter 29 = 851 := by decide
theorem seen_fifthMeter_30 : fifthMeter 30 = 912 := by decide
theorem seen_fifthMeter_31 : fifthMeter 31 = 973 := by decide
theorem seen_braidedMeter_0 : braidedMeter 0 = 0 := by decide
theorem seen_braidedMeter_1 : braidedMeter 1 = 1 := by decide
theorem seen_braidedMeter_2 : braidedMeter 2 = 5 := by decide
theorem seen_braidedMeter_3 : braidedMeter 3 = 11 := by decide
theorem seen_braidedMeter_4 : braidedMeter 4 = 19 := by decide
theorem seen_braidedMeter_5 : braidedMeter 5 = 28 := by decide
theorem seen_braidedMeter_6 : braidedMeter 6 = 41 := by decide
theorem seen_braidedMeter_7 : braidedMeter 7 = 54 := by decide
theorem seen_braidedMeter_8 : braidedMeter 8 = 70 := by decide
theorem seen_braidedMeter_9 : braidedMeter 9 = 88 := by decide
theorem seen_braidedMeter_10 : braidedMeter 10 = 108 := by decide
theorem seen_braidedMeter_11 : braidedMeter 11 = 129 := by decide
theorem seen_braidedMeter_12 : braidedMeter 12 = 154 := by decide
theorem seen_braidedMeter_13 : braidedMeter 13 = 179 := by decide
theorem seen_braidedMeter_14 : braidedMeter 14 = 207 := by decide
theorem seen_braidedMeter_15 : braidedMeter 15 = 237 := by decide
theorem seen_braidedMeter_16 : braidedMeter 16 = 269 := by decide
theorem seen_braidedMeter_17 : braidedMeter 17 = 302 := by decide
theorem seen_braidedMeter_18 : braidedMeter 18 = 339 := by decide
theorem seen_braidedMeter_19 : braidedMeter 19 = 376 := by decide
theorem seen_braidedMeter_20 : braidedMeter 20 = 416 := by decide
theorem seen_braidedMeter_21 : braidedMeter 21 = 458 := by decide
theorem seen_braidedMeter_22 : braidedMeter 22 = 502 := by decide
theorem seen_braidedMeter_23 : braidedMeter 23 = 547 := by decide
theorem seen_braidedMeter_24 : braidedMeter 24 = 596 := by decide
theorem seen_braidedMeter_25 : braidedMeter 25 = 645 := by decide
theorem seen_braidedMeter_26 : braidedMeter 26 = 697 := by decide
theorem seen_braidedMeter_27 : braidedMeter 27 = 751 := by decide
theorem seen_braidedMeter_28 : braidedMeter 28 = 807 := by decide
theorem seen_braidedMeter_29 : braidedMeter 29 = 864 := by decide
theorem seen_braidedMeter_30 : braidedMeter 30 = 925 := by decide
theorem seen_braidedMeter_31 : braidedMeter 31 = 986 := by decide
theorem seen_seventhFee_0 : seventhFee 0 = 0 := by decide
theorem seen_seventhFee_1 : seventhFee 1 = 1 := by decide
theorem seen_seventhFee_2 : seventhFee 2 = 4 := by decide
theorem seen_seventhFee_3 : seventhFee 3 = 9 := by decide
theorem seen_seventhFee_4 : seventhFee 4 = 16 := by decide
theorem seen_seventhFee_5 : seventhFee 5 = 25 := by decide
theorem seen_seventhFee_6 : seventhFee 6 = 36 := by decide
theorem seen_seventhFee_7 : seventhFee 7 = 50 := by decide
theorem seen_seventhFee_8 : seventhFee 8 = 65 := by decide
theorem seen_seventhFee_9 : seventhFee 9 = 82 := by decide
theorem seen_seventhFee_10 : seventhFee 10 = 101 := by decide
theorem seen_seventhFee_11 : seventhFee 11 = 122 := by decide
theorem seen_seventhFee_12 : seventhFee 12 = 145 := by decide
theorem seen_seventhFee_13 : seventhFee 13 = 170 := by decide
theorem seen_seventhFee_14 : seventhFee 14 = 198 := by decide
theorem seen_seventhFee_15 : seventhFee 15 = 227 := by decide
theorem seen_seventhFee_16 : seventhFee 16 = 258 := by decide
theorem seen_seventhFee_17 : seventhFee 17 = 291 := by decide
theorem seen_seventhFee_18 : seventhFee 18 = 326 := by decide
theorem seen_seventhFee_19 : seventhFee 19 = 363 := by decide
theorem seen_seventhFee_20 : seventhFee 20 = 402 := by decide
theorem seen_seventhFee_21 : seventhFee 21 = 444 := by decide
theorem seen_seventhFee_22 : seventhFee 22 = 487 := by decide
theorem seen_seventhFee_23 : seventhFee 23 = 532 := by decide
theorem seen_seventhFee_24 : seventhFee 24 = 579 := by decide
theorem seen_seventhFee_25 : seventhFee 25 = 628 := by decide
theorem seen_seventhFee_26 : seventhFee 26 = 679 := by decide
theorem seen_seventhFee_27 : seventhFee 27 = 732 := by decide
theorem seen_seventhFee_28 : seventhFee 28 = 788 := by decide
theorem seen_seventhFee_29 : seventhFee 29 = 845 := by decide
theorem seen_seventhFee_30 : seventhFee 30 = 904 := by decide
theorem seen_seventhFee_31 : seventhFee 31 = 965 := by decide
theorem seen_eighthMeter_0 : eighthMeter 0 = 0 := by decide
theorem seen_eighthMeter_1 : eighthMeter 1 = 1 := by decide
theorem seen_eighthMeter_2 : eighthMeter 2 = 4 := by decide
theorem seen_eighthMeter_3 : eighthMeter 3 = 9 := by decide
theorem seen_eighthMeter_4 : eighthMeter 4 = 16 := by decide
theorem seen_eighthMeter_5 : eighthMeter 5 = 25 := by decide
theorem seen_eighthMeter_6 : eighthMeter 6 = 36 := by decide
theorem seen_eighthMeter_7 : eighthMeter 7 = 49 := by decide
theorem seen_eighthMeter_8 : eighthMeter 8 = 65 := by decide
theorem seen_eighthMeter_9 : eighthMeter 9 = 82 := by decide
theorem seen_eighthMeter_10 : eighthMeter 10 = 101 := by decide
theorem seen_eighthMeter_11 : eighthMeter 11 = 122 := by decide
theorem seen_eighthMeter_12 : eighthMeter 12 = 145 := by decide
theorem seen_eighthMeter_13 : eighthMeter 13 = 170 := by decide
theorem seen_eighthMeter_14 : eighthMeter 14 = 197 := by decide
theorem seen_eighthMeter_15 : eighthMeter 15 = 226 := by decide
theorem seen_eighthMeter_16 : eighthMeter 16 = 258 := by decide
theorem seen_eighthMeter_17 : eighthMeter 17 = 291 := by decide
theorem seen_eighthMeter_18 : eighthMeter 18 = 326 := by decide
theorem seen_eighthMeter_19 : eighthMeter 19 = 363 := by decide
theorem seen_eighthMeter_20 : eighthMeter 20 = 402 := by decide
theorem seen_eighthMeter_21 : eighthMeter 21 = 443 := by decide
theorem seen_eighthMeter_22 : eighthMeter 22 = 486 := by decide
theorem seen_eighthMeter_23 : eighthMeter 23 = 531 := by decide
theorem seen_eighthMeter_24 : eighthMeter 24 = 579 := by decide
theorem seen_eighthMeter_25 : eighthMeter 25 = 628 := by decide
theorem seen_eighthMeter_26 : eighthMeter 26 = 679 := by decide
theorem seen_eighthMeter_27 : eighthMeter 27 = 732 := by decide
theorem seen_eighthMeter_28 : eighthMeter 28 = 787 := by decide
theorem seen_eighthMeter_29 : eighthMeter 29 = 844 := by decide
theorem seen_eighthMeter_30 : eighthMeter 30 = 903 := by decide
theorem seen_eighthMeter_31 : eighthMeter 31 = 964 := by decide
theorem seen_cubicMeter_0 : cubicMeter 0 = 0 := by decide
theorem seen_cubicMeter_1 : cubicMeter 1 = 1 := by decide
theorem seen_cubicMeter_2 : cubicMeter 2 = 8 := by decide
theorem seen_cubicMeter_3 : cubicMeter 3 = 27 := by decide
theorem seen_cubicMeter_4 : cubicMeter 4 = 64 := by decide
theorem seen_cubicMeter_5 : cubicMeter 5 = 125 := by decide
theorem seen_cubicMeter_6 : cubicMeter 6 = 216 := by decide
theorem seen_cubicMeter_7 : cubicMeter 7 = 343 := by decide
theorem seen_cubicMeter_8 : cubicMeter 8 = 512 := by decide
theorem seen_cubicMeter_9 : cubicMeter 9 = 729 := by decide
theorem seen_cubicMeter_10 : cubicMeter 10 = 1000 := by decide
theorem seen_cubicMeter_11 : cubicMeter 11 = 1331 := by decide
theorem seen_cubicMeter_12 : cubicMeter 12 = 1728 := by decide
theorem seen_cubicMeter_13 : cubicMeter 13 = 2197 := by decide
theorem seen_cubicMeter_14 : cubicMeter 14 = 2744 := by decide
theorem seen_cubicMeter_15 : cubicMeter 15 = 3375 := by decide
theorem seen_cubicMeter_16 : cubicMeter 16 = 4096 := by decide
theorem seen_cubicMeter_17 : cubicMeter 17 = 4913 := by decide
theorem seen_cubicMeter_18 : cubicMeter 18 = 5832 := by decide
theorem seen_cubicMeter_19 : cubicMeter 19 = 6859 := by decide
theorem seen_cubicMeter_20 : cubicMeter 20 = 8000 := by decide
theorem seen_cubicMeter_21 : cubicMeter 21 = 9261 := by decide
theorem seen_cubicMeter_22 : cubicMeter 22 = 10648 := by decide
theorem seen_cubicMeter_23 : cubicMeter 23 = 12167 := by decide
theorem seen_cubicMeter_24 : cubicMeter 24 = 13824 := by decide
theorem seen_cubicMeter_25 : cubicMeter 25 = 15625 := by decide
theorem seen_cubicMeter_26 : cubicMeter 26 = 17576 := by decide
theorem seen_cubicMeter_27 : cubicMeter 27 = 19683 := by decide
theorem seen_cubicMeter_28 : cubicMeter 28 = 21952 := by decide
theorem seen_cubicMeter_29 : cubicMeter 29 = 24389 := by decide
theorem seen_cubicMeter_30 : cubicMeter 30 = 27000 := by decide
theorem seen_cubicMeter_31 : cubicMeter 31 = 29791 := by decide
theorem seen_lateMeter_0 : lateMeter 0 = 0 := by decide
theorem seen_lateMeter_1 : lateMeter 1 = 1 := by decide
theorem seen_lateMeter_2 : lateMeter 2 = 4 := by decide
theorem seen_lateMeter_3 : lateMeter 3 = 9 := by decide
theorem seen_lateMeter_4 : lateMeter 4 = 16 := by decide
theorem seen_lateMeter_5 : lateMeter 5 = 25 := by decide
theorem seen_lateMeter_6 : lateMeter 6 = 36 := by decide
theorem seen_lateMeter_7 : lateMeter 7 = 49 := by decide
theorem seen_lateMeter_8 : lateMeter 8 = 64 := by decide
theorem seen_lateMeter_9 : lateMeter 9 = 81 := by decide
theorem seen_lateMeter_10 : lateMeter 10 = 100 := by decide
theorem seen_lateMeter_11 : lateMeter 11 = 121 := by decide
theorem seen_lateMeter_12 : lateMeter 12 = 144 := by decide
theorem seen_lateMeter_13 : lateMeter 13 = 169 := by decide
theorem seen_lateMeter_14 : lateMeter 14 = 196 := by decide
theorem seen_lateMeter_15 : lateMeter 15 = 225 := by decide
theorem seen_lateMeter_16 : lateMeter 16 = 256 := by decide
theorem seen_lateMeter_17 : lateMeter 17 = 289 := by decide
theorem seen_lateMeter_18 : lateMeter 18 = 324 := by decide
theorem seen_lateMeter_19 : lateMeter 19 = 361 := by decide
theorem seen_lateMeter_20 : lateMeter 20 = 400 := by decide
theorem seen_lateMeter_21 : lateMeter 21 = 441 := by decide
theorem seen_lateMeter_22 : lateMeter 22 = 484 := by decide
theorem seen_lateMeter_23 : lateMeter 23 = 529 := by decide
theorem seen_lateMeter_24 : lateMeter 24 = 576 := by decide
theorem seen_lateMeter_25 : lateMeter 25 = 625 := by decide
theorem seen_lateMeter_26 : lateMeter 26 = 676 := by decide
theorem seen_lateMeter_27 : lateMeter 27 = 729 := by decide
theorem seen_lateMeter_28 : lateMeter 28 = 784 := by decide
theorem seen_lateMeter_29 : lateMeter 29 = 841 := by decide
theorem seen_lateMeter_30 : lateMeter 30 = 900 := by decide
theorem seen_lateMeter_31 : lateMeter 31 = 961 := by decide
#print axioms quadratic_stride_anchors
#print axioms stride_first_plainCharge_m1
#print axioms stride_first_thirdFee_m1_stride
#print axioms stride_first_thirdFee_m2_stride
#print axioms stride_first_thirdFee_m3
#print axioms stride_first_fifthMeter_m1_sentinel
#print axioms stride_first_fifthMeter_m2_stride
#print axioms stride_first_fifthMeter_m3_stride
#print axioms stride_first_fifthMeter_m4_stride
#print axioms stride_first_fifthMeter_m5
#print axioms stride_first_braidedMeter_m1_stride
#print axioms stride_first_braidedMeter_m2_stride
#print axioms stride_first_braidedMeter_m3_stride
#print axioms stride_first_braidedMeter_m4_stride
#print axioms stride_first_braidedMeter_m5_stride
#print axioms stride_first_braidedMeter_m6
#print axioms stride_first_seventhFee_m1_sentinel
#print axioms stride_first_seventhFee_m2_stride
#print axioms stride_first_seventhFee_m3_stride
#print axioms stride_first_seventhFee_m4_stride
#print axioms stride_first_seventhFee_m5_stride
#print axioms stride_first_seventhFee_m6_stride
#print axioms stride_first_seventhFee_m7
#print axioms stride_first_eighthMeter_m1_sentinel
#print axioms stride_first_eighthMeter_m2_sentinel
#print axioms stride_first_eighthMeter_m3_stride
#print axioms stride_first_eighthMeter_m4_stride
#print axioms stride_first_eighthMeter_m5_stride
#print axioms stride_first_eighthMeter_m6_stride
#print axioms stride_first_eighthMeter_m7_stride
#print axioms stride_first_eighthMeter_m8
#print axioms stride_first_cubicMeter_m1_stride
#print axioms stride_first_cubicMeter_m2_stride
#print axioms stride_first_cubicMeter_m3_stride
#print axioms stride_first_cubicMeter_m4_stride
#print axioms stride_first_cubicMeter_m5_stride
#print axioms stride_first_cubicMeter_m6_stride
#print axioms stride_first_cubicMeter_m7_stride
#print axioms stride_first_cubicMeter_m8_stride
#print axioms prefetch_first_plainCharge_m1
#print axioms prefetch_first_thirdFee_m1_stride
#print axioms prefetch_first_thirdFee_m2_stride
#print axioms prefetch_first_thirdFee_m3
#print axioms prefetch_first_fifthMeter_m1_sentinel
#print axioms prefetch_first_fifthMeter_m2_stride
#print axioms prefetch_first_fifthMeter_m3_stride
#print axioms prefetch_first_fifthMeter_m4_stride
#print axioms prefetch_first_fifthMeter_m5
#print axioms prefetch_first_braidedMeter_m1_stride
#print axioms prefetch_first_braidedMeter_m2_stride
#print axioms prefetch_first_braidedMeter_m3_stride
#print axioms prefetch_first_braidedMeter_m4_stride
#print axioms prefetch_first_braidedMeter_m5_stride
#print axioms prefetch_first_braidedMeter_m6
#print axioms prefetch_first_seventhFee_m1_sentinel
#print axioms prefetch_first_seventhFee_m2_stride
#print axioms prefetch_first_seventhFee_m3_stride
#print axioms prefetch_first_seventhFee_m4_stride
#print axioms prefetch_first_seventhFee_m5_stride
#print axioms prefetch_first_seventhFee_m6_stride
#print axioms prefetch_first_seventhFee_m7
#print axioms prefetch_first_eighthMeter_m1_sentinel
#print axioms prefetch_first_eighthMeter_m2_sentinel
#print axioms prefetch_first_eighthMeter_m3_stride
#print axioms prefetch_first_eighthMeter_m4_stride
#print axioms prefetch_first_eighthMeter_m5_stride
#print axioms prefetch_first_eighthMeter_m6_stride
#print axioms prefetch_first_eighthMeter_m7_stride
#print axioms prefetch_first_eighthMeter_m8
#print axioms prefetch_first_cubicMeter_m1_stride
#print axioms prefetch_first_cubicMeter_m2_stride
#print axioms prefetch_first_cubicMeter_m3_stride
#print axioms prefetch_first_cubicMeter_m4_stride
#print axioms prefetch_first_cubicMeter_m5_stride
#print axioms prefetch_first_cubicMeter_m6_stride
#print axioms prefetch_first_cubicMeter_m7_stride
#print axioms prefetch_first_cubicMeter_m8_stride
#print axioms late_meter_reserved_refutation
#print axioms seen_plainCharge_0
#print axioms seen_plainCharge_1
#print axioms seen_plainCharge_2
#print axioms seen_plainCharge_3
#print axioms seen_plainCharge_4
#print axioms seen_plainCharge_5
#print axioms seen_plainCharge_6
#print axioms seen_plainCharge_7
#print axioms seen_plainCharge_8
#print axioms seen_plainCharge_9
#print axioms seen_plainCharge_10
#print axioms seen_plainCharge_11
#print axioms seen_plainCharge_12
#print axioms seen_plainCharge_13
#print axioms seen_plainCharge_14
#print axioms seen_plainCharge_15
#print axioms seen_plainCharge_16
#print axioms seen_plainCharge_17
#print axioms seen_plainCharge_18
#print axioms seen_plainCharge_19
#print axioms seen_plainCharge_20
#print axioms seen_plainCharge_21
#print axioms seen_plainCharge_22
#print axioms seen_plainCharge_23
#print axioms seen_plainCharge_24
#print axioms seen_plainCharge_25
#print axioms seen_plainCharge_26
#print axioms seen_plainCharge_27
#print axioms seen_plainCharge_28
#print axioms seen_plainCharge_29
#print axioms seen_plainCharge_30
#print axioms seen_plainCharge_31
#print axioms seen_thirdFee_0
#print axioms seen_thirdFee_1
#print axioms seen_thirdFee_2
#print axioms seen_thirdFee_3
#print axioms seen_thirdFee_4
#print axioms seen_thirdFee_5
#print axioms seen_thirdFee_6
#print axioms seen_thirdFee_7
#print axioms seen_thirdFee_8
#print axioms seen_thirdFee_9
#print axioms seen_thirdFee_10
#print axioms seen_thirdFee_11
#print axioms seen_thirdFee_12
#print axioms seen_thirdFee_13
#print axioms seen_thirdFee_14
#print axioms seen_thirdFee_15
#print axioms seen_thirdFee_16
#print axioms seen_thirdFee_17
#print axioms seen_thirdFee_18
#print axioms seen_thirdFee_19
#print axioms seen_thirdFee_20
#print axioms seen_thirdFee_21
#print axioms seen_thirdFee_22
#print axioms seen_thirdFee_23
#print axioms seen_thirdFee_24
#print axioms seen_thirdFee_25
#print axioms seen_thirdFee_26
#print axioms seen_thirdFee_27
#print axioms seen_thirdFee_28
#print axioms seen_thirdFee_29
#print axioms seen_thirdFee_30
#print axioms seen_thirdFee_31
#print axioms seen_fifthMeter_0
#print axioms seen_fifthMeter_1
#print axioms seen_fifthMeter_2
#print axioms seen_fifthMeter_3
#print axioms seen_fifthMeter_4
#print axioms seen_fifthMeter_5
#print axioms seen_fifthMeter_6
#print axioms seen_fifthMeter_7
#print axioms seen_fifthMeter_8
#print axioms seen_fifthMeter_9
#print axioms seen_fifthMeter_10
#print axioms seen_fifthMeter_11
#print axioms seen_fifthMeter_12
#print axioms seen_fifthMeter_13
#print axioms seen_fifthMeter_14
#print axioms seen_fifthMeter_15
#print axioms seen_fifthMeter_16
#print axioms seen_fifthMeter_17
#print axioms seen_fifthMeter_18
#print axioms seen_fifthMeter_19
#print axioms seen_fifthMeter_20
#print axioms seen_fifthMeter_21
#print axioms seen_fifthMeter_22
#print axioms seen_fifthMeter_23
#print axioms seen_fifthMeter_24
#print axioms seen_fifthMeter_25
#print axioms seen_fifthMeter_26
#print axioms seen_fifthMeter_27
#print axioms seen_fifthMeter_28
#print axioms seen_fifthMeter_29
#print axioms seen_fifthMeter_30
#print axioms seen_fifthMeter_31
#print axioms seen_braidedMeter_0
#print axioms seen_braidedMeter_1
#print axioms seen_braidedMeter_2
#print axioms seen_braidedMeter_3
#print axioms seen_braidedMeter_4
#print axioms seen_braidedMeter_5
#print axioms seen_braidedMeter_6
#print axioms seen_braidedMeter_7
#print axioms seen_braidedMeter_8
#print axioms seen_braidedMeter_9
#print axioms seen_braidedMeter_10
#print axioms seen_braidedMeter_11
#print axioms seen_braidedMeter_12
#print axioms seen_braidedMeter_13
#print axioms seen_braidedMeter_14
#print axioms seen_braidedMeter_15
#print axioms seen_braidedMeter_16
#print axioms seen_braidedMeter_17
#print axioms seen_braidedMeter_18
#print axioms seen_braidedMeter_19
#print axioms seen_braidedMeter_20
#print axioms seen_braidedMeter_21
#print axioms seen_braidedMeter_22
#print axioms seen_braidedMeter_23
#print axioms seen_braidedMeter_24
#print axioms seen_braidedMeter_25
#print axioms seen_braidedMeter_26
#print axioms seen_braidedMeter_27
#print axioms seen_braidedMeter_28
#print axioms seen_braidedMeter_29
#print axioms seen_braidedMeter_30
#print axioms seen_braidedMeter_31
#print axioms seen_seventhFee_0
#print axioms seen_seventhFee_1
#print axioms seen_seventhFee_2
#print axioms seen_seventhFee_3
#print axioms seen_seventhFee_4
#print axioms seen_seventhFee_5
#print axioms seen_seventhFee_6
#print axioms seen_seventhFee_7
#print axioms seen_seventhFee_8
#print axioms seen_seventhFee_9
#print axioms seen_seventhFee_10
#print axioms seen_seventhFee_11
#print axioms seen_seventhFee_12
#print axioms seen_seventhFee_13
#print axioms seen_seventhFee_14
#print axioms seen_seventhFee_15
#print axioms seen_seventhFee_16
#print axioms seen_seventhFee_17
#print axioms seen_seventhFee_18
#print axioms seen_seventhFee_19
#print axioms seen_seventhFee_20
#print axioms seen_seventhFee_21
#print axioms seen_seventhFee_22
#print axioms seen_seventhFee_23
#print axioms seen_seventhFee_24
#print axioms seen_seventhFee_25
#print axioms seen_seventhFee_26
#print axioms seen_seventhFee_27
#print axioms seen_seventhFee_28
#print axioms seen_seventhFee_29
#print axioms seen_seventhFee_30
#print axioms seen_seventhFee_31
#print axioms seen_eighthMeter_0
#print axioms seen_eighthMeter_1
#print axioms seen_eighthMeter_2
#print axioms seen_eighthMeter_3
#print axioms seen_eighthMeter_4
#print axioms seen_eighthMeter_5
#print axioms seen_eighthMeter_6
#print axioms seen_eighthMeter_7
#print axioms seen_eighthMeter_8
#print axioms seen_eighthMeter_9
#print axioms seen_eighthMeter_10
#print axioms seen_eighthMeter_11
#print axioms seen_eighthMeter_12
#print axioms seen_eighthMeter_13
#print axioms seen_eighthMeter_14
#print axioms seen_eighthMeter_15
#print axioms seen_eighthMeter_16
#print axioms seen_eighthMeter_17
#print axioms seen_eighthMeter_18
#print axioms seen_eighthMeter_19
#print axioms seen_eighthMeter_20
#print axioms seen_eighthMeter_21
#print axioms seen_eighthMeter_22
#print axioms seen_eighthMeter_23
#print axioms seen_eighthMeter_24
#print axioms seen_eighthMeter_25
#print axioms seen_eighthMeter_26
#print axioms seen_eighthMeter_27
#print axioms seen_eighthMeter_28
#print axioms seen_eighthMeter_29
#print axioms seen_eighthMeter_30
#print axioms seen_eighthMeter_31
#print axioms seen_cubicMeter_0
#print axioms seen_cubicMeter_1
#print axioms seen_cubicMeter_2
#print axioms seen_cubicMeter_3
#print axioms seen_cubicMeter_4
#print axioms seen_cubicMeter_5
#print axioms seen_cubicMeter_6
#print axioms seen_cubicMeter_7
#print axioms seen_cubicMeter_8
#print axioms seen_cubicMeter_9
#print axioms seen_cubicMeter_10
#print axioms seen_cubicMeter_11
#print axioms seen_cubicMeter_12
#print axioms seen_cubicMeter_13
#print axioms seen_cubicMeter_14
#print axioms seen_cubicMeter_15
#print axioms seen_cubicMeter_16
#print axioms seen_cubicMeter_17
#print axioms seen_cubicMeter_18
#print axioms seen_cubicMeter_19
#print axioms seen_cubicMeter_20
#print axioms seen_cubicMeter_21
#print axioms seen_cubicMeter_22
#print axioms seen_cubicMeter_23
#print axioms seen_cubicMeter_24
#print axioms seen_cubicMeter_25
#print axioms seen_cubicMeter_26
#print axioms seen_cubicMeter_27
#print axioms seen_cubicMeter_28
#print axioms seen_cubicMeter_29
#print axioms seen_cubicMeter_30
#print axioms seen_cubicMeter_31
#print axioms seen_lateMeter_0
#print axioms seen_lateMeter_1
#print axioms seen_lateMeter_2
#print axioms seen_lateMeter_3
#print axioms seen_lateMeter_4
#print axioms seen_lateMeter_5
#print axioms seen_lateMeter_6
#print axioms seen_lateMeter_7
#print axioms seen_lateMeter_8
#print axioms seen_lateMeter_9
#print axioms seen_lateMeter_10
#print axioms seen_lateMeter_11
#print axioms seen_lateMeter_12
#print axioms seen_lateMeter_13
#print axioms seen_lateMeter_14
#print axioms seen_lateMeter_15
#print axioms seen_lateMeter_16
#print axioms seen_lateMeter_17
#print axioms seen_lateMeter_18
#print axioms seen_lateMeter_19
#print axioms seen_lateMeter_20
#print axioms seen_lateMeter_21
#print axioms seen_lateMeter_22
#print axioms seen_lateMeter_23
#print axioms seen_lateMeter_24
#print axioms seen_lateMeter_25
#print axioms seen_lateMeter_26
#print axioms seen_lateMeter_27
#print axioms seen_lateMeter_28
#print axioms seen_lateMeter_29
#print axioms seen_lateMeter_30
#print axioms seen_lateMeter_31
