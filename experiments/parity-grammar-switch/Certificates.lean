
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

theorem switch_oddCount_plain_refuted : ¬ (oddCount 3 = ((costPairs 3))) := by decide

theorem switch_oddCount_parity_paired (k : Nat) :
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

theorem switch_oddCount_parity (n : Nat) : oddCount n = (n / 2) := by
  have hm : n % 2 < 2 := Nat.mod_lt n (by decide)
  by_cases h : n % 2 = 0
  · have he : n = 2 * (n / 2) := by omega
    simpa only [ite_eq_left h] using (congrArg oddCount he).trans (switch_oddCount_parity_paired (n / 2)).1
  · have ho : n = 2 * (n / 2) + 1 := by omega
    simpa only [ite_eq_right h] using (congrArg oddCount ho).trans (switch_oddCount_parity_paired (n / 2)).2

theorem switch_oddWeight_plain_refuted : ¬ (oddWeight 3 = ((costPairs 3))) := by decide

theorem switch_oddWeight_parity_paired (k : Nat) :
    oddWeight (2 * k) = k + 2 * (costPairs k) ∧ oddWeight (2 * k + 1) = k + 2 * (costPairs k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rcases ih with ⟨he, ho⟩
    have h0 : (2 * k) % 2 = 0 := by omega
    have h1 : (2 * k + 1) % 2 = 1 := by omega
    have h2 : ((2 * k + 1) + 1) % 2 = 0 := by omega
    have se : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [se]
    simp only [oddWeight, he, ho, h0, h1, h2, costPairs, Nat.add_zero, Nat.zero_add, Nat.mul_zero, Nat.mul_one, Nat.zero_mul, Nat.one_mul, Nat.sub_self, Nat.sub_zero, Nat.mul_succ, true_and, and_true] <;> omega

theorem switch_oddWeight_parity (n : Nat) : oddWeight n = (n / 2) + 2 * (costPairs (n / 2)) := by
  have hm : n % 2 < 2 := Nat.mod_lt n (by decide)
  by_cases h : n % 2 = 0
  · have he : n = 2 * (n / 2) := by omega
    simpa only [ite_eq_left h] using (congrArg oddWeight he).trans (switch_oddWeight_parity_paired (n / 2)).1
  · have ho : n = 2 * (n / 2) + 1 := by omega
    simpa only [ite_eq_right h] using (congrArg oddWeight ho).trans (switch_oddWeight_parity_paired (n / 2)).2

theorem switch_evenWeight_plain_refuted : ¬ (evenWeight 3 = (0)) := by decide

theorem switch_evenWeight_parity_paired (k : Nat) :
    evenWeight (2 * k) = 2 * (costPairs k) ∧ evenWeight (2 * k + 1) = 2 * k + 2 * (costPairs k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rcases ih with ⟨he, ho⟩
    have h0 : (2 * k) % 2 = 0 := by omega
    have h1 : (2 * k + 1) % 2 = 1 := by omega
    have h2 : ((2 * k + 1) + 1) % 2 = 0 := by omega
    have se : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [se]
    simp only [evenWeight, he, ho, h0, h1, h2, costPairs, Nat.add_zero, Nat.zero_add, Nat.mul_zero, Nat.mul_one, Nat.zero_mul, Nat.one_mul, Nat.sub_self, Nat.sub_zero, Nat.mul_succ, true_and, and_true] <;> omega

theorem switch_evenWeight_parity (n : Nat) : evenWeight n = if n % 2 = 0 then 2 * (costPairs (n / 2)) else 2 * (n / 2) + 2 * (costPairs (n / 2)) := by
  have hm : n % 2 < 2 := Nat.mod_lt n (by decide)
  by_cases h : n % 2 = 0
  · have he : n = 2 * (n / 2) := by omega
    simpa only [ite_eq_left h] using (congrArg evenWeight he).trans (switch_evenWeight_parity_paired (n / 2)).1
  · have ho : n = 2 * (n / 2) + 1 := by omega
    simpa only [ite_eq_right h] using (congrArg evenWeight ho).trans (switch_evenWeight_parity_paired (n / 2)).2

theorem switch_plainCharge_plain (n : Nat) : plainCharge n = 3 * n + 2 * (costPairs n) := by
  induction n with
  | zero => decide
  | succ n ih => simp only [plainCharge, costPairs, Nat.add_zero, Nat.zero_add, Nat.mul_zero, Nat.mul_one, Nat.zero_mul, Nat.one_mul, Nat.sub_self, Nat.sub_zero, Nat.mul_succ, true_and, and_true] at ih ⊢ <;> omega

theorem switch_thirdFee_plain_refuted : ¬ (thirdFee 3 = (3 + 2 * (costPairs 3))) := by decide

theorem switch_thirdFee_parity_refuted : ¬ (thirdFee 6 = (if 6 % 2 = 0 then 4 * (6 / 2) + 9 * (costPairs (6 / 2)) else 1 + 9 * (6 / 2) + 7 * (costPairs (6 / 2)))) := by decide

theorem wide_oddCount_parity_paired (k : Nat) :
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

theorem wide_oddCount_parity (n : Nat) : oddCount n = (n / 2) := by
  have hm : n % 2 < 2 := Nat.mod_lt n (by decide)
  by_cases h : n % 2 = 0
  · have he : n = 2 * (n / 2) := by omega
    simpa only [ite_eq_left h] using (congrArg oddCount he).trans (wide_oddCount_parity_paired (n / 2)).1
  · have ho : n = 2 * (n / 2) + 1 := by omega
    simpa only [ite_eq_right h] using (congrArg oddCount ho).trans (wide_oddCount_parity_paired (n / 2)).2

theorem wide_oddWeight_parity_paired (k : Nat) :
    oddWeight (2 * k) = k + 2 * (costPairs k) ∧ oddWeight (2 * k + 1) = k + 2 * (costPairs k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rcases ih with ⟨he, ho⟩
    have h0 : (2 * k) % 2 = 0 := by omega
    have h1 : (2 * k + 1) % 2 = 1 := by omega
    have h2 : ((2 * k + 1) + 1) % 2 = 0 := by omega
    have se : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [se]
    simp only [oddWeight, he, ho, h0, h1, h2, costPairs, Nat.add_zero, Nat.zero_add, Nat.mul_zero, Nat.mul_one, Nat.zero_mul, Nat.one_mul, Nat.sub_self, Nat.sub_zero, Nat.mul_succ, true_and, and_true] <;> omega

theorem wide_oddWeight_parity (n : Nat) : oddWeight n = (n / 2) + 2 * (costPairs (n / 2)) := by
  have hm : n % 2 < 2 := Nat.mod_lt n (by decide)
  by_cases h : n % 2 = 0
  · have he : n = 2 * (n / 2) := by omega
    simpa only [ite_eq_left h] using (congrArg oddWeight he).trans (wide_oddWeight_parity_paired (n / 2)).1
  · have ho : n = 2 * (n / 2) + 1 := by omega
    simpa only [ite_eq_right h] using (congrArg oddWeight ho).trans (wide_oddWeight_parity_paired (n / 2)).2

theorem wide_evenWeight_parity_paired (k : Nat) :
    evenWeight (2 * k) = 2 * (costPairs k) ∧ evenWeight (2 * k + 1) = 2 * k + 2 * (costPairs k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rcases ih with ⟨he, ho⟩
    have h0 : (2 * k) % 2 = 0 := by omega
    have h1 : (2 * k + 1) % 2 = 1 := by omega
    have h2 : ((2 * k + 1) + 1) % 2 = 0 := by omega
    have se : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [se]
    simp only [evenWeight, he, ho, h0, h1, h2, costPairs, Nat.add_zero, Nat.zero_add, Nat.mul_zero, Nat.mul_one, Nat.zero_mul, Nat.one_mul, Nat.sub_self, Nat.sub_zero, Nat.mul_succ, true_and, and_true] <;> omega

theorem wide_evenWeight_parity (n : Nat) : evenWeight n = if n % 2 = 0 then 2 * (costPairs (n / 2)) else 2 * (n / 2) + 2 * (costPairs (n / 2)) := by
  have hm : n % 2 < 2 := Nat.mod_lt n (by decide)
  by_cases h : n % 2 = 0
  · have he : n = 2 * (n / 2) := by omega
    simpa only [ite_eq_left h] using (congrArg evenWeight he).trans (wide_evenWeight_parity_paired (n / 2)).1
  · have ho : n = 2 * (n / 2) + 1 := by omega
    simpa only [ite_eq_right h] using (congrArg evenWeight ho).trans (wide_evenWeight_parity_paired (n / 2)).2

theorem wide_plainCharge_parity_paired (k : Nat) :
    plainCharge (2 * k) = 8 * k + 8 * (costPairs k) ∧ plainCharge (2 * k + 1) = 3 + 12 * k + 8 * (costPairs k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rcases ih with ⟨he, ho⟩
    have h0 : (2 * k) % 2 = 0 := by omega
    have h1 : (2 * k + 1) % 2 = 1 := by omega
    have h2 : ((2 * k + 1) + 1) % 2 = 0 := by omega
    have se : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [se]
    simp only [plainCharge, he, ho, h0, h1, h2, costPairs, Nat.add_zero, Nat.zero_add, Nat.mul_zero, Nat.mul_one, Nat.zero_mul, Nat.one_mul, Nat.sub_self, Nat.sub_zero, Nat.mul_succ, true_and, and_true] <;> omega

theorem wide_plainCharge_parity (n : Nat) : plainCharge n = if n % 2 = 0 then 8 * (n / 2) + 8 * (costPairs (n / 2)) else 3 + 12 * (n / 2) + 8 * (costPairs (n / 2)) := by
  have hm : n % 2 < 2 := Nat.mod_lt n (by decide)
  by_cases h : n % 2 = 0
  · have he : n = 2 * (n / 2) := by omega
    simpa only [ite_eq_left h] using (congrArg plainCharge he).trans (wide_plainCharge_parity_paired (n / 2)).1
  · have ho : n = 2 * (n / 2) + 1 := by omega
    simpa only [ite_eq_right h] using (congrArg plainCharge ho).trans (wide_plainCharge_parity_paired (n / 2)).2

theorem wide_thirdFee_parity_refuted : ¬ (thirdFee 6 = (if 6 % 2 = 0 then 4 * (6 / 2) + 9 * (costPairs (6 / 2)) else 1 + 9 * (6 / 2) + 7 * (costPairs (6 / 2)))) := by decide

theorem seen_oddCount_0 : oddCount 0 = 0 := by decide
theorem seen_oddCount_1 : oddCount 1 = 0 := by decide
theorem seen_oddCount_2 : oddCount 2 = 1 := by decide
theorem seen_oddCount_3 : oddCount 3 = 1 := by decide
theorem seen_oddCount_4 : oddCount 4 = 2 := by decide
theorem seen_oddCount_5 : oddCount 5 = 2 := by decide
theorem seen_oddCount_6 : oddCount 6 = 3 := by decide
theorem seen_oddCount_7 : oddCount 7 = 3 := by decide
theorem seen_oddWeight_0 : oddWeight 0 = 0 := by decide
theorem seen_oddWeight_1 : oddWeight 1 = 0 := by decide
theorem seen_oddWeight_2 : oddWeight 2 = 1 := by decide
theorem seen_oddWeight_3 : oddWeight 3 = 1 := by decide
theorem seen_oddWeight_4 : oddWeight 4 = 4 := by decide
theorem seen_oddWeight_5 : oddWeight 5 = 4 := by decide
theorem seen_oddWeight_6 : oddWeight 6 = 9 := by decide
theorem seen_oddWeight_7 : oddWeight 7 = 9 := by decide
theorem seen_evenWeight_0 : evenWeight 0 = 0 := by decide
theorem seen_evenWeight_1 : evenWeight 1 = 0 := by decide
theorem seen_evenWeight_2 : evenWeight 2 = 0 := by decide
theorem seen_evenWeight_3 : evenWeight 3 = 2 := by decide
theorem seen_evenWeight_4 : evenWeight 4 = 2 := by decide
theorem seen_evenWeight_5 : evenWeight 5 = 6 := by decide
theorem seen_evenWeight_6 : evenWeight 6 = 6 := by decide
theorem seen_evenWeight_7 : evenWeight 7 = 12 := by decide
theorem seen_plainCharge_0 : plainCharge 0 = 0 := by decide
theorem seen_plainCharge_1 : plainCharge 1 = 3 := by decide
theorem seen_plainCharge_2 : plainCharge 2 = 8 := by decide
theorem seen_plainCharge_3 : plainCharge 3 = 15 := by decide
theorem seen_plainCharge_4 : plainCharge 4 = 24 := by decide
theorem seen_plainCharge_5 : plainCharge 5 = 35 := by decide
theorem seen_plainCharge_6 : plainCharge 6 = 48 := by decide
theorem seen_plainCharge_7 : plainCharge 7 = 63 := by decide
theorem seen_thirdFee_0 : thirdFee 0 = 0 := by decide
theorem seen_thirdFee_1 : thirdFee 1 = 1 := by decide
theorem seen_thirdFee_2 : thirdFee 2 = 4 := by decide
theorem seen_thirdFee_3 : thirdFee 3 = 10 := by decide
theorem seen_thirdFee_4 : thirdFee 4 = 17 := by decide
theorem seen_thirdFee_5 : thirdFee 5 = 26 := by decide
theorem seen_thirdFee_6 : thirdFee 6 = 38 := by decide
theorem seen_thirdFee_7 : thirdFee 7 = 51 := by decide
#print axioms switch_oddCount_plain_refuted
#print axioms switch_oddCount_parity
#print axioms switch_oddWeight_plain_refuted
#print axioms switch_oddWeight_parity
#print axioms switch_evenWeight_plain_refuted
#print axioms switch_evenWeight_parity
#print axioms switch_plainCharge_plain
#print axioms switch_thirdFee_plain_refuted
#print axioms switch_thirdFee_parity_refuted
#print axioms wide_oddCount_parity
#print axioms wide_oddWeight_parity
#print axioms wide_evenWeight_parity
#print axioms wide_plainCharge_parity
#print axioms wide_thirdFee_parity_refuted
#print axioms seen_oddCount_0
#print axioms seen_oddCount_1
#print axioms seen_oddCount_2
#print axioms seen_oddCount_3
#print axioms seen_oddCount_4
#print axioms seen_oddCount_5
#print axioms seen_oddCount_6
#print axioms seen_oddCount_7
#print axioms seen_oddWeight_0
#print axioms seen_oddWeight_1
#print axioms seen_oddWeight_2
#print axioms seen_oddWeight_3
#print axioms seen_oddWeight_4
#print axioms seen_oddWeight_5
#print axioms seen_oddWeight_6
#print axioms seen_oddWeight_7
#print axioms seen_evenWeight_0
#print axioms seen_evenWeight_1
#print axioms seen_evenWeight_2
#print axioms seen_evenWeight_3
#print axioms seen_evenWeight_4
#print axioms seen_evenWeight_5
#print axioms seen_evenWeight_6
#print axioms seen_evenWeight_7
#print axioms seen_plainCharge_0
#print axioms seen_plainCharge_1
#print axioms seen_plainCharge_2
#print axioms seen_plainCharge_3
#print axioms seen_plainCharge_4
#print axioms seen_plainCharge_5
#print axioms seen_plainCharge_6
#print axioms seen_plainCharge_7
#print axioms seen_thirdFee_0
#print axioms seen_thirdFee_1
#print axioms seen_thirdFee_2
#print axioms seen_thirdFee_3
#print axioms seen_thirdFee_4
#print axioms seen_thirdFee_5
#print axioms seen_thirdFee_6
#print axioms seen_thirdFee_7
