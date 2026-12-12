
import Lean

set_option linter.unusedSimpArgs false

def costPairs : Nat → Nat
  | 0 => 0
  | n + 1 => costPairs n + n

def constantWork : Nat → Nat
  | 0 => 0
  | n + 1 => constantWork n + 5

def oddWork : Nat → Nat
  | 0 => 0
  | n + 1 => oddWork n + (2 * n + 1)

def strideWork : Nat → Nat
  | 0 => 0
  | n + 1 => strideWork n + (List.replicate (3 * n + 2) ()).length + 1

def rectangleWork (n : Nat) : Nat := (List.replicate n (n + 2)).sum

def squareWork : Nat → Nat
  | 0 => 0
  | n + 1 => squareWork n + n * n

def delayedWork (n : Nat) : Nat := 2 * n + (if n < 8 then 0 else 1)

theorem constantWork_candidate (n : Nat) : constantWork n = 5 * n := by
  induction n with
  | zero => decide
  | succ n ih => simp only [constantWork, oddWork, strideWork, rectangleWork, squareWork, delayedWork, costPairs, List.length_replicate, Nat.succ_mul, Nat.mul_succ, Nat.add_mul, Nat.mul_add] at ih ⊢ <;> omega

theorem oddWork_linear_refuted : ¬ (oddWork 2 = 2) := by decide

theorem oddWork_candidate (n : Nat) : oddWork n = n + 2 * (costPairs n) := by
  induction n with
  | zero => decide
  | succ n ih => simp only [constantWork, oddWork, strideWork, rectangleWork, squareWork, delayedWork, costPairs, List.length_replicate, Nat.succ_mul, Nat.mul_succ, Nat.add_mul, Nat.mul_add] at ih ⊢ <;> omega

theorem strideWork_linear_refuted : ¬ (strideWork 2 = 3 * 2) := by decide

theorem strideWork_candidate (n : Nat) : strideWork n = 3 * n + 3 * (costPairs n) := by
  induction n with
  | zero => decide
  | succ n ih => simp only [constantWork, oddWork, strideWork, rectangleWork, squareWork, delayedWork, costPairs, List.length_replicate, Nat.succ_mul, Nat.mul_succ, Nat.add_mul, Nat.mul_add] at ih ⊢ <;> omega

theorem rectangleWork_linear_refuted : ¬ (rectangleWork 2 = 3 * 2) := by decide

theorem squareWork_linear_refuted : ¬ (squareWork 2 = 0) := by decide

theorem squareWork_revised_refuted : ¬ (squareWork 3 = (costPairs 3)) := by decide

theorem delayedWork_late_refutation : ¬ (delayedWork 8 = 2 * 8) := by decide


theorem reference_replicate_sum (m v : Nat) : (List.replicate m v).sum = m * v := by
  induction m with
  | zero => simp
  | succ m ih => simp only [List.replicate_succ, List.sum_cons, ih, Nat.succ_mul] <;> omega
theorem rectangle_reference (n : Nat) : rectangleWork n = 3 * n + 2 * (costPairs n) := by
  rw [rectangleWork, reference_replicate_sum]
  induction n with
  | zero => decide
  | succ n ih => simp only [costPairs, Nat.succ_mul, Nat.mul_succ, Nat.add_mul, Nat.mul_add] at ih ⊢ <;> omega

theorem observed_constantWork_0 : constantWork 0 = 0 := by decide
theorem observed_constantWork_1 : constantWork 1 = 5 := by decide
theorem observed_constantWork_2 : constantWork 2 = 10 := by decide
theorem observed_constantWork_3 : constantWork 3 = 15 := by decide
theorem observed_oddWork_0 : oddWork 0 = 0 := by decide
theorem observed_oddWork_1 : oddWork 1 = 1 := by decide
theorem observed_oddWork_2 : oddWork 2 = 4 := by decide
theorem observed_oddWork_3 : oddWork 3 = 9 := by decide
theorem observed_strideWork_0 : strideWork 0 = 0 := by decide
theorem observed_strideWork_1 : strideWork 1 = 3 := by decide
theorem observed_strideWork_2 : strideWork 2 = 9 := by decide
theorem observed_strideWork_3 : strideWork 3 = 18 := by decide
theorem observed_rectangleWork_0 : rectangleWork 0 = 0 := by decide
theorem observed_rectangleWork_1 : rectangleWork 1 = 3 := by decide
theorem observed_rectangleWork_2 : rectangleWork 2 = 8 := by decide
theorem observed_rectangleWork_3 : rectangleWork 3 = 15 := by decide
theorem observed_squareWork_0 : squareWork 0 = 0 := by decide
theorem observed_squareWork_1 : squareWork 1 = 0 := by decide
theorem observed_squareWork_2 : squareWork 2 = 1 := by decide
theorem observed_squareWork_3 : squareWork 3 = 5 := by decide
theorem observed_delayedWork_0 : delayedWork 0 = 0 := by decide
theorem observed_delayedWork_1 : delayedWork 1 = 2 := by decide
theorem observed_delayedWork_2 : delayedWork 2 = 4 := by decide
theorem observed_delayedWork_3 : delayedWork 3 = 6 := by decide
theorem observed_constantWork_4 : constantWork 4 = 20 := by decide
theorem observed_constantWork_7 : constantWork 7 = 35 := by decide
theorem observed_constantWork_8 : constantWork 8 = 40 := by decide
theorem observed_constantWork_13 : constantWork 13 = 65 := by decide
theorem observed_oddWork_4 : oddWork 4 = 16 := by decide
theorem observed_oddWork_7 : oddWork 7 = 49 := by decide
theorem observed_oddWork_8 : oddWork 8 = 64 := by decide
theorem observed_oddWork_13 : oddWork 13 = 169 := by decide
theorem observed_strideWork_4 : strideWork 4 = 30 := by decide
theorem observed_strideWork_7 : strideWork 7 = 84 := by decide
theorem observed_strideWork_8 : strideWork 8 = 108 := by decide
theorem observed_strideWork_13 : strideWork 13 = 273 := by decide
theorem observed_rectangleWork_4 : rectangleWork 4 = 24 := by decide
theorem observed_rectangleWork_7 : rectangleWork 7 = 63 := by decide
theorem observed_rectangleWork_8 : rectangleWork 8 = 80 := by decide
theorem observed_rectangleWork_13 : rectangleWork 13 = 195 := by decide
theorem observed_squareWork_4 : squareWork 4 = 14 := by decide
theorem observed_squareWork_7 : squareWork 7 = 91 := by decide
theorem observed_squareWork_8 : squareWork 8 = 140 := by decide
theorem observed_squareWork_13 : squareWork 13 = 650 := by decide
theorem observed_delayedWork_4 : delayedWork 4 = 8 := by decide
theorem observed_delayedWork_7 : delayedWork 7 = 14 := by decide
theorem observed_delayedWork_8 : delayedWork 8 = 17 := by decide
theorem observed_delayedWork_13 : delayedWork 13 = 27 := by decide
#print axioms constantWork_candidate
#print axioms oddWork_linear_refuted
#print axioms oddWork_candidate
#print axioms strideWork_linear_refuted
#print axioms strideWork_candidate
#print axioms rectangleWork_linear_refuted
#print axioms squareWork_linear_refuted
#print axioms squareWork_revised_refuted
#print axioms delayedWork_late_refutation
#print axioms rectangle_reference
#print axioms observed_constantWork_0
#print axioms observed_constantWork_1
#print axioms observed_constantWork_2
#print axioms observed_constantWork_3
#print axioms observed_constantWork_4
#print axioms observed_constantWork_7
#print axioms observed_constantWork_8
#print axioms observed_constantWork_13
#print axioms observed_oddWork_0
#print axioms observed_oddWork_1
#print axioms observed_oddWork_2
#print axioms observed_oddWork_3
#print axioms observed_oddWork_4
#print axioms observed_oddWork_7
#print axioms observed_oddWork_8
#print axioms observed_oddWork_13
#print axioms observed_strideWork_0
#print axioms observed_strideWork_1
#print axioms observed_strideWork_2
#print axioms observed_strideWork_3
#print axioms observed_strideWork_4
#print axioms observed_strideWork_7
#print axioms observed_strideWork_8
#print axioms observed_strideWork_13
#print axioms observed_rectangleWork_0
#print axioms observed_rectangleWork_1
#print axioms observed_rectangleWork_2
#print axioms observed_rectangleWork_3
#print axioms observed_rectangleWork_4
#print axioms observed_rectangleWork_7
#print axioms observed_rectangleWork_8
#print axioms observed_rectangleWork_13
#print axioms observed_squareWork_0
#print axioms observed_squareWork_1
#print axioms observed_squareWork_2
#print axioms observed_squareWork_3
#print axioms observed_squareWork_4
#print axioms observed_squareWork_7
#print axioms observed_squareWork_8
#print axioms observed_squareWork_13
#print axioms observed_delayedWork_0
#print axioms observed_delayedWork_1
#print axioms observed_delayedWork_2
#print axioms observed_delayedWork_3
#print axioms observed_delayedWork_4
#print axioms observed_delayedWork_7
#print axioms observed_delayedWork_8
#print axioms observed_delayedWork_13
