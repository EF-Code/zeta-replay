import Lean
import Std.Tactic.BVDecide
set_option maxHeartbeats 150000
set_option linter.unusedVariables false
local notation "ℕ" => Nat
local notation "ℤ" => Int
namespace ZetaReplay.Modular

theorem add {a b x y m : Int} (ha : a % m = x % m) (hb : b % m = y % m) :
    (a + b) % m = (x + y) % m := by
  calc
    _ = (a % m + b % m) % m := Int.add_emod a b m
    _ = (x % m + y % m) % m := by rw [ha, hb]
    _ = _ := (Int.add_emod x y m).symm

theorem sub {a b x y m : Int} (ha : a % m = x % m) (hb : b % m = y % m) :
    (a - b) % m = (x - y) % m := by
  calc
    _ = (a % m - b % m) % m := Int.sub_emod a b m
    _ = (x % m - y % m) % m := by rw [ha, hb]
    _ = _ := (Int.sub_emod x y m).symm

theorem mul {a b x y m : Int} (ha : a % m = x % m) (hb : b % m = y % m) :
    (a * b) % m = (x * y) % m := by
  calc
    _ = (a % m * (b % m)) % m := Int.mul_emod a b m
    _ = (x % m * (y % m)) % m := by rw [ha, hb]
    _ = _ := (Int.mul_emod x y m).symm

theorem pow {a x m : Int} (h : a % m = x % m) (n : Nat) :
    a ^ n % m = x ^ n % m := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Int.pow_succ]
    exact mul ih h

end ZetaReplay.Modular

theorem case_1_1_2_114_modular (x y : ℤ) : 1 * x ^ 2 + 1 * y ^ 2 ≠ 114 := by
  intro zr_claim
  have zr_lo_x : 0 ≤ x % 9 := Int.emod_nonneg _ (by decide)
  have zr_hi_x : x % 9 < 9 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_x : Fin 9 := ⟨(x % 9).toNat, by omega⟩
  have zr_eq_x : x % 9 = (zr_r_x.val : Int) % 9 := by
    change x % 9 = ((x % 9).toNat : Int) % 9
    rw [Int.toNat_of_nonneg zr_lo_x, Int.emod_emod]
  have zr_lo_y : 0 ≤ y % 9 := Int.emod_nonneg _ (by decide)
  have zr_hi_y : y % 9 < 9 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_y : Fin 9 := ⟨(y % 9).toNat, by omega⟩
  have zr_eq_y : y % 9 = (zr_r_y.val : Int) % 9 := by
    change y % 9 = ((y % 9).toNat : Int) % 9
    rw [Int.toNat_of_nonneg zr_lo_y, Int.emod_emod]
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 9), (((1 : Int) * ((zr_r_x.val : Int) ^ 2)) + ((1 : Int) * ((zr_r_y.val : Int) ^ 2))) % 9 ≠ (114 : Int) % 9 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (1 : Int) % 9 = (1 : Int) % 9 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (show (1 : Int) % 9 = (1 : Int) % 9 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 9) zr_claim).trans (show (114 : Int) % 9 = (114 : Int) % 9 from rfl)))

#print axioms case_1_1_2_114_modular

theorem case_1_1_2_89_refutation : ¬ (∀ x y : ℤ, 1 * x ^ 2 + 1 * y ^ 2 ≠ 89) := by
  intro h
  exact h (-8) (-5) (by decide)

#print axioms case_1_1_2_89_refutation

theorem case_1_1_2_32_refutation : ¬ (∀ x y : ℤ, 1 * x ^ 2 + 1 * y ^ 2 ≠ 32) := by
  intro h
  exact h (-4) (-4) (by decide)

#print axioms case_1_1_2_32_refutation

theorem case_1_1_2_38_modular (x y : ℤ) : 1 * x ^ 2 + 1 * y ^ 2 ≠ 38 := by
  intro zr_claim
  have zr_lo_x : 0 ≤ x % 8 := Int.emod_nonneg _ (by decide)
  have zr_hi_x : x % 8 < 8 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_x : Fin 8 := ⟨(x % 8).toNat, by omega⟩
  have zr_eq_x : x % 8 = (zr_r_x.val : Int) % 8 := by
    change x % 8 = ((x % 8).toNat : Int) % 8
    rw [Int.toNat_of_nonneg zr_lo_x, Int.emod_emod]
  have zr_lo_y : 0 ≤ y % 8 := Int.emod_nonneg _ (by decide)
  have zr_hi_y : y % 8 < 8 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_y : Fin 8 := ⟨(y % 8).toNat, by omega⟩
  have zr_eq_y : y % 8 = (zr_r_y.val : Int) % 8 := by
    change y % 8 = ((y % 8).toNat : Int) % 8
    rw [Int.toNat_of_nonneg zr_lo_y, Int.emod_emod]
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 8), (((1 : Int) * ((zr_r_x.val : Int) ^ 2)) + ((1 : Int) * ((zr_r_y.val : Int) ^ 2))) % 8 ≠ (38 : Int) % 8 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (1 : Int) % 8 = (1 : Int) % 8 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (show (1 : Int) % 8 = (1 : Int) % 8 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 8) zr_claim).trans (show (38 : Int) % 8 = (38 : Int) % 8 from rfl)))

#print axioms case_1_1_2_38_modular

theorem case_1_1_2_111_modular (x y : ℤ) : 1 * x ^ 2 + 1 * y ^ 2 ≠ 111 := by
  intro zr_claim
  have zr_lo_x : 0 ≤ x % 4 := Int.emod_nonneg _ (by decide)
  have zr_hi_x : x % 4 < 4 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_x : Fin 4 := ⟨(x % 4).toNat, by omega⟩
  have zr_eq_x : x % 4 = (zr_r_x.val : Int) % 4 := by
    change x % 4 = ((x % 4).toNat : Int) % 4
    rw [Int.toNat_of_nonneg zr_lo_x, Int.emod_emod]
  have zr_lo_y : 0 ≤ y % 4 := Int.emod_nonneg _ (by decide)
  have zr_hi_y : y % 4 < 4 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_y : Fin 4 := ⟨(y % 4).toNat, by omega⟩
  have zr_eq_y : y % 4 = (zr_r_y.val : Int) % 4 := by
    change y % 4 = ((y % 4).toNat : Int) % 4
    rw [Int.toNat_of_nonneg zr_lo_y, Int.emod_emod]
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 4), (((1 : Int) * ((zr_r_x.val : Int) ^ 2)) + ((1 : Int) * ((zr_r_y.val : Int) ^ 2))) % 4 ≠ (111 : Int) % 4 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (1 : Int) % 4 = (1 : Int) % 4 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (show (1 : Int) % 4 = (1 : Int) % 4 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 4) zr_claim).trans (show (111 : Int) % 4 = (111 : Int) % 4 from rfl)))

#print axioms case_1_1_2_111_modular

theorem case_1_1_2_143_modular (x y : ℤ) : 1 * x ^ 2 + 1 * y ^ 2 ≠ 143 := by
  intro zr_claim
  have zr_lo_x : 0 ≤ x % 4 := Int.emod_nonneg _ (by decide)
  have zr_hi_x : x % 4 < 4 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_x : Fin 4 := ⟨(x % 4).toNat, by omega⟩
  have zr_eq_x : x % 4 = (zr_r_x.val : Int) % 4 := by
    change x % 4 = ((x % 4).toNat : Int) % 4
    rw [Int.toNat_of_nonneg zr_lo_x, Int.emod_emod]
  have zr_lo_y : 0 ≤ y % 4 := Int.emod_nonneg _ (by decide)
  have zr_hi_y : y % 4 < 4 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_y : Fin 4 := ⟨(y % 4).toNat, by omega⟩
  have zr_eq_y : y % 4 = (zr_r_y.val : Int) % 4 := by
    change y % 4 = ((y % 4).toNat : Int) % 4
    rw [Int.toNat_of_nonneg zr_lo_y, Int.emod_emod]
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 4), (((1 : Int) * ((zr_r_x.val : Int) ^ 2)) + ((1 : Int) * ((zr_r_y.val : Int) ^ 2))) % 4 ≠ (143 : Int) % 4 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (1 : Int) % 4 = (1 : Int) % 4 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (show (1 : Int) % 4 = (1 : Int) % 4 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 4) zr_claim).trans (show (143 : Int) % 4 = (143 : Int) % 4 from rfl)))

#print axioms case_1_1_2_143_modular

theorem case_1_1_2_147_modular (x y : ℤ) : 1 * x ^ 2 + 1 * y ^ 2 ≠ 147 := by
  intro zr_claim
  have zr_lo_x : 0 ≤ x % 4 := Int.emod_nonneg _ (by decide)
  have zr_hi_x : x % 4 < 4 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_x : Fin 4 := ⟨(x % 4).toNat, by omega⟩
  have zr_eq_x : x % 4 = (zr_r_x.val : Int) % 4 := by
    change x % 4 = ((x % 4).toNat : Int) % 4
    rw [Int.toNat_of_nonneg zr_lo_x, Int.emod_emod]
  have zr_lo_y : 0 ≤ y % 4 := Int.emod_nonneg _ (by decide)
  have zr_hi_y : y % 4 < 4 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_y : Fin 4 := ⟨(y % 4).toNat, by omega⟩
  have zr_eq_y : y % 4 = (zr_r_y.val : Int) % 4 := by
    change y % 4 = ((y % 4).toNat : Int) % 4
    rw [Int.toNat_of_nonneg zr_lo_y, Int.emod_emod]
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 4), (((1 : Int) * ((zr_r_x.val : Int) ^ 2)) + ((1 : Int) * ((zr_r_y.val : Int) ^ 2))) % 4 ≠ (147 : Int) % 4 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (1 : Int) % 4 = (1 : Int) % 4 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (show (1 : Int) % 4 = (1 : Int) % 4 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 4) zr_claim).trans (show (147 : Int) % 4 = (147 : Int) % 4 from rfl)))

#print axioms case_1_1_2_147_modular

theorem case_1_1_2_121_refutation : ¬ (∀ x y : ℤ, 1 * x ^ 2 + 1 * y ^ 2 ≠ 121) := by
  intro h
  exact h (-11) (0) (by decide)

#print axioms case_1_1_2_121_refutation

theorem case_1_1_2_131_modular (x y : ℤ) : 1 * x ^ 2 + 1 * y ^ 2 ≠ 131 := by
  intro zr_claim
  have zr_lo_x : 0 ≤ x % 4 := Int.emod_nonneg _ (by decide)
  have zr_hi_x : x % 4 < 4 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_x : Fin 4 := ⟨(x % 4).toNat, by omega⟩
  have zr_eq_x : x % 4 = (zr_r_x.val : Int) % 4 := by
    change x % 4 = ((x % 4).toNat : Int) % 4
    rw [Int.toNat_of_nonneg zr_lo_x, Int.emod_emod]
  have zr_lo_y : 0 ≤ y % 4 := Int.emod_nonneg _ (by decide)
  have zr_hi_y : y % 4 < 4 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_y : Fin 4 := ⟨(y % 4).toNat, by omega⟩
  have zr_eq_y : y % 4 = (zr_r_y.val : Int) % 4 := by
    change y % 4 = ((y % 4).toNat : Int) % 4
    rw [Int.toNat_of_nonneg zr_lo_y, Int.emod_emod]
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 4), (((1 : Int) * ((zr_r_x.val : Int) ^ 2)) + ((1 : Int) * ((zr_r_y.val : Int) ^ 2))) % 4 ≠ (131 : Int) % 4 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (1 : Int) % 4 = (1 : Int) % 4 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (show (1 : Int) % 4 = (1 : Int) % 4 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 4) zr_claim).trans (show (131 : Int) % 4 = (131 : Int) % 4 from rfl)))

#print axioms case_1_1_2_131_modular

theorem case_1_1_2_70_modular (x y : ℤ) : 1 * x ^ 2 + 1 * y ^ 2 ≠ 70 := by
  intro zr_claim
  have zr_lo_x : 0 ≤ x % 8 := Int.emod_nonneg _ (by decide)
  have zr_hi_x : x % 8 < 8 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_x : Fin 8 := ⟨(x % 8).toNat, by omega⟩
  have zr_eq_x : x % 8 = (zr_r_x.val : Int) % 8 := by
    change x % 8 = ((x % 8).toNat : Int) % 8
    rw [Int.toNat_of_nonneg zr_lo_x, Int.emod_emod]
  have zr_lo_y : 0 ≤ y % 8 := Int.emod_nonneg _ (by decide)
  have zr_hi_y : y % 8 < 8 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_y : Fin 8 := ⟨(y % 8).toNat, by omega⟩
  have zr_eq_y : y % 8 = (zr_r_y.val : Int) % 8 := by
    change y % 8 = ((y % 8).toNat : Int) % 8
    rw [Int.toNat_of_nonneg zr_lo_y, Int.emod_emod]
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 8), (((1 : Int) * ((zr_r_x.val : Int) ^ 2)) + ((1 : Int) * ((zr_r_y.val : Int) ^ 2))) % 8 ≠ (70 : Int) % 8 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (1 : Int) % 8 = (1 : Int) % 8 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (show (1 : Int) % 8 = (1 : Int) % 8 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 8) zr_claim).trans (show (70 : Int) % 8 = (70 : Int) % 8 from rfl)))

#print axioms case_1_1_2_70_modular

theorem case_1_1_2_48_modular (x y : ℤ) : 1 * x ^ 2 + 1 * y ^ 2 ≠ 48 := by
  intro zr_claim
  have zr_lo_x : 0 ≤ x % 9 := Int.emod_nonneg _ (by decide)
  have zr_hi_x : x % 9 < 9 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_x : Fin 9 := ⟨(x % 9).toNat, by omega⟩
  have zr_eq_x : x % 9 = (zr_r_x.val : Int) % 9 := by
    change x % 9 = ((x % 9).toNat : Int) % 9
    rw [Int.toNat_of_nonneg zr_lo_x, Int.emod_emod]
  have zr_lo_y : 0 ≤ y % 9 := Int.emod_nonneg _ (by decide)
  have zr_hi_y : y % 9 < 9 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_y : Fin 9 := ⟨(y % 9).toNat, by omega⟩
  have zr_eq_y : y % 9 = (zr_r_y.val : Int) % 9 := by
    change y % 9 = ((y % 9).toNat : Int) % 9
    rw [Int.toNat_of_nonneg zr_lo_y, Int.emod_emod]
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 9), (((1 : Int) * ((zr_r_x.val : Int) ^ 2)) + ((1 : Int) * ((zr_r_y.val : Int) ^ 2))) % 9 ≠ (48 : Int) % 9 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (1 : Int) % 9 = (1 : Int) % 9 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (show (1 : Int) % 9 = (1 : Int) % 9 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 9) zr_claim).trans (show (48 : Int) % 9 = (48 : Int) % 9 from rfl)))

#print axioms case_1_1_2_48_modular

theorem case_1_1_2_23_modular (x y : ℤ) : 1 * x ^ 2 + 1 * y ^ 2 ≠ 23 := by
  intro zr_claim
  have zr_lo_x : 0 ≤ x % 4 := Int.emod_nonneg _ (by decide)
  have zr_hi_x : x % 4 < 4 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_x : Fin 4 := ⟨(x % 4).toNat, by omega⟩
  have zr_eq_x : x % 4 = (zr_r_x.val : Int) % 4 := by
    change x % 4 = ((x % 4).toNat : Int) % 4
    rw [Int.toNat_of_nonneg zr_lo_x, Int.emod_emod]
  have zr_lo_y : 0 ≤ y % 4 := Int.emod_nonneg _ (by decide)
  have zr_hi_y : y % 4 < 4 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_y : Fin 4 := ⟨(y % 4).toNat, by omega⟩
  have zr_eq_y : y % 4 = (zr_r_y.val : Int) % 4 := by
    change y % 4 = ((y % 4).toNat : Int) % 4
    rw [Int.toNat_of_nonneg zr_lo_y, Int.emod_emod]
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 4), (((1 : Int) * ((zr_r_x.val : Int) ^ 2)) + ((1 : Int) * ((zr_r_y.val : Int) ^ 2))) % 4 ≠ (23 : Int) % 4 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (1 : Int) % 4 = (1 : Int) % 4 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (show (1 : Int) % 4 = (1 : Int) % 4 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 4) zr_claim).trans (show (23 : Int) % 4 = (23 : Int) % 4 from rfl)))

#print axioms case_1_1_2_23_modular

theorem case_1_2_2_90_modular (x y : ℤ) : 1 * x ^ 2 + 2 * y ^ 2 ≠ 90 := by
  intro zr_claim
  have zr_lo_x : 0 ≤ x % 16 := Int.emod_nonneg _ (by decide)
  have zr_hi_x : x % 16 < 16 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_x : Fin 16 := ⟨(x % 16).toNat, by omega⟩
  have zr_eq_x : x % 16 = (zr_r_x.val : Int) % 16 := by
    change x % 16 = ((x % 16).toNat : Int) % 16
    rw [Int.toNat_of_nonneg zr_lo_x, Int.emod_emod]
  have zr_lo_y : 0 ≤ y % 16 := Int.emod_nonneg _ (by decide)
  have zr_hi_y : y % 16 < 16 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_y : Fin 16 := ⟨(y % 16).toNat, by omega⟩
  have zr_eq_y : y % 16 = (zr_r_y.val : Int) % 16 := by
    change y % 16 = ((y % 16).toNat : Int) % 16
    rw [Int.toNat_of_nonneg zr_lo_y, Int.emod_emod]
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 16), (((1 : Int) * ((zr_r_x.val : Int) ^ 2)) + ((2 : Int) * ((zr_r_y.val : Int) ^ 2))) % 16 ≠ (90 : Int) % 16 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (1 : Int) % 16 = (1 : Int) % 16 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (show (2 : Int) % 16 = (2 : Int) % 16 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 16) zr_claim).trans (show (90 : Int) % 16 = (90 : Int) % 16 from rfl)))

#print axioms case_1_2_2_90_modular

theorem case_1_2_2_63_modular (x y : ℤ) : 1 * x ^ 2 + 2 * y ^ 2 ≠ 63 := by
  intro zr_claim
  have zr_lo_x : 0 ≤ x % 8 := Int.emod_nonneg _ (by decide)
  have zr_hi_x : x % 8 < 8 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_x : Fin 8 := ⟨(x % 8).toNat, by omega⟩
  have zr_eq_x : x % 8 = (zr_r_x.val : Int) % 8 := by
    change x % 8 = ((x % 8).toNat : Int) % 8
    rw [Int.toNat_of_nonneg zr_lo_x, Int.emod_emod]
  have zr_lo_y : 0 ≤ y % 8 := Int.emod_nonneg _ (by decide)
  have zr_hi_y : y % 8 < 8 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_y : Fin 8 := ⟨(y % 8).toNat, by omega⟩
  have zr_eq_y : y % 8 = (zr_r_y.val : Int) % 8 := by
    change y % 8 = ((y % 8).toNat : Int) % 8
    rw [Int.toNat_of_nonneg zr_lo_y, Int.emod_emod]
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 8), (((1 : Int) * ((zr_r_x.val : Int) ^ 2)) + ((2 : Int) * ((zr_r_y.val : Int) ^ 2))) % 8 ≠ (63 : Int) % 8 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (1 : Int) % 8 = (1 : Int) % 8 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (show (2 : Int) % 8 = (2 : Int) % 8 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 8) zr_claim).trans (show (63 : Int) % 8 = (63 : Int) % 8 from rfl)))

#print axioms case_1_2_2_63_modular

theorem case_1_2_2_96_refutation : ¬ (∀ x y : ℤ, 1 * x ^ 2 + 2 * y ^ 2 ≠ 96) := by
  intro h
  exact h (-8) (-4) (by decide)

#print axioms case_1_2_2_96_refutation

theorem case_1_2_2_122_modular (x y : ℤ) : 1 * x ^ 2 + 2 * y ^ 2 ≠ 122 := by
  intro zr_claim
  have zr_lo_x : 0 ≤ x % 16 := Int.emod_nonneg _ (by decide)
  have zr_hi_x : x % 16 < 16 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_x : Fin 16 := ⟨(x % 16).toNat, by omega⟩
  have zr_eq_x : x % 16 = (zr_r_x.val : Int) % 16 := by
    change x % 16 = ((x % 16).toNat : Int) % 16
    rw [Int.toNat_of_nonneg zr_lo_x, Int.emod_emod]
  have zr_lo_y : 0 ≤ y % 16 := Int.emod_nonneg _ (by decide)
  have zr_hi_y : y % 16 < 16 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_y : Fin 16 := ⟨(y % 16).toNat, by omega⟩
  have zr_eq_y : y % 16 = (zr_r_y.val : Int) % 16 := by
    change y % 16 = ((y % 16).toNat : Int) % 16
    rw [Int.toNat_of_nonneg zr_lo_y, Int.emod_emod]
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 16), (((1 : Int) * ((zr_r_x.val : Int) ^ 2)) + ((2 : Int) * ((zr_r_y.val : Int) ^ 2))) % 16 ≠ (122 : Int) % 16 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (1 : Int) % 16 = (1 : Int) % 16 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (show (2 : Int) % 16 = (2 : Int) % 16 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 16) zr_claim).trans (show (122 : Int) % 16 = (122 : Int) % 16 from rfl)))

#print axioms case_1_2_2_122_modular

theorem case_1_2_2_31_modular (x y : ℤ) : 1 * x ^ 2 + 2 * y ^ 2 ≠ 31 := by
  intro zr_claim
  have zr_lo_x : 0 ≤ x % 8 := Int.emod_nonneg _ (by decide)
  have zr_hi_x : x % 8 < 8 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_x : Fin 8 := ⟨(x % 8).toNat, by omega⟩
  have zr_eq_x : x % 8 = (zr_r_x.val : Int) % 8 := by
    change x % 8 = ((x % 8).toNat : Int) % 8
    rw [Int.toNat_of_nonneg zr_lo_x, Int.emod_emod]
  have zr_lo_y : 0 ≤ y % 8 := Int.emod_nonneg _ (by decide)
  have zr_hi_y : y % 8 < 8 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_y : Fin 8 := ⟨(y % 8).toNat, by omega⟩
  have zr_eq_y : y % 8 = (zr_r_y.val : Int) % 8 := by
    change y % 8 = ((y % 8).toNat : Int) % 8
    rw [Int.toNat_of_nonneg zr_lo_y, Int.emod_emod]
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 8), (((1 : Int) * ((zr_r_x.val : Int) ^ 2)) + ((2 : Int) * ((zr_r_y.val : Int) ^ 2))) % 8 ≠ (31 : Int) % 8 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (1 : Int) % 8 = (1 : Int) % 8 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (show (2 : Int) % 8 = (2 : Int) % 8 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 8) zr_claim).trans (show (31 : Int) % 8 = (31 : Int) % 8 from rfl)))

#print axioms case_1_2_2_31_modular

theorem case_1_2_2_145_modular (x y : ℤ) : 1 * x ^ 2 + 2 * y ^ 2 ≠ 145 := by
  intro zr_claim
  have zr_lo_x : 0 ≤ x % 25 := Int.emod_nonneg _ (by decide)
  have zr_hi_x : x % 25 < 25 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_x : Fin 25 := ⟨(x % 25).toNat, by omega⟩
  have zr_eq_x : x % 25 = (zr_r_x.val : Int) % 25 := by
    change x % 25 = ((x % 25).toNat : Int) % 25
    rw [Int.toNat_of_nonneg zr_lo_x, Int.emod_emod]
  have zr_lo_y : 0 ≤ y % 25 := Int.emod_nonneg _ (by decide)
  have zr_hi_y : y % 25 < 25 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_y : Fin 25 := ⟨(y % 25).toNat, by omega⟩
  have zr_eq_y : y % 25 = (zr_r_y.val : Int) % 25 := by
    change y % 25 = ((y % 25).toNat : Int) % 25
    rw [Int.toNat_of_nonneg zr_lo_y, Int.emod_emod]
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 25), (((1 : Int) * ((zr_r_x.val : Int) ^ 2)) + ((2 : Int) * ((zr_r_y.val : Int) ^ 2))) % 25 ≠ (145 : Int) % 25 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (1 : Int) % 25 = (1 : Int) % 25 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (show (2 : Int) % 25 = (2 : Int) % 25 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 25) zr_claim).trans (show (145 : Int) % 25 = (145 : Int) % 25 from rfl)))

#print axioms case_1_2_2_145_modular

theorem case_1_2_2_127_modular (x y : ℤ) : 1 * x ^ 2 + 2 * y ^ 2 ≠ 127 := by
  intro zr_claim
  have zr_lo_x : 0 ≤ x % 8 := Int.emod_nonneg _ (by decide)
  have zr_hi_x : x % 8 < 8 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_x : Fin 8 := ⟨(x % 8).toNat, by omega⟩
  have zr_eq_x : x % 8 = (zr_r_x.val : Int) % 8 := by
    change x % 8 = ((x % 8).toNat : Int) % 8
    rw [Int.toNat_of_nonneg zr_lo_x, Int.emod_emod]
  have zr_lo_y : 0 ≤ y % 8 := Int.emod_nonneg _ (by decide)
  have zr_hi_y : y % 8 < 8 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_y : Fin 8 := ⟨(y % 8).toNat, by omega⟩
  have zr_eq_y : y % 8 = (zr_r_y.val : Int) % 8 := by
    change y % 8 = ((y % 8).toNat : Int) % 8
    rw [Int.toNat_of_nonneg zr_lo_y, Int.emod_emod]
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 8), (((1 : Int) * ((zr_r_x.val : Int) ^ 2)) + ((2 : Int) * ((zr_r_y.val : Int) ^ 2))) % 8 ≠ (127 : Int) % 8 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (1 : Int) % 8 = (1 : Int) % 8 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (show (2 : Int) % 8 = (2 : Int) % 8 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 8) zr_claim).trans (show (127 : Int) % 8 = (127 : Int) % 8 from rfl)))

#print axioms case_1_2_2_127_modular

theorem case_1_2_2_53_modular (x y : ℤ) : 1 * x ^ 2 + 2 * y ^ 2 ≠ 53 := by
  intro zr_claim
  have zr_lo_x : 0 ≤ x % 8 := Int.emod_nonneg _ (by decide)
  have zr_hi_x : x % 8 < 8 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_x : Fin 8 := ⟨(x % 8).toNat, by omega⟩
  have zr_eq_x : x % 8 = (zr_r_x.val : Int) % 8 := by
    change x % 8 = ((x % 8).toNat : Int) % 8
    rw [Int.toNat_of_nonneg zr_lo_x, Int.emod_emod]
  have zr_lo_y : 0 ≤ y % 8 := Int.emod_nonneg _ (by decide)
  have zr_hi_y : y % 8 < 8 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_y : Fin 8 := ⟨(y % 8).toNat, by omega⟩
  have zr_eq_y : y % 8 = (zr_r_y.val : Int) % 8 := by
    change y % 8 = ((y % 8).toNat : Int) % 8
    rw [Int.toNat_of_nonneg zr_lo_y, Int.emod_emod]
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 8), (((1 : Int) * ((zr_r_x.val : Int) ^ 2)) + ((2 : Int) * ((zr_r_y.val : Int) ^ 2))) % 8 ≠ (53 : Int) % 8 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (1 : Int) % 8 = (1 : Int) % 8 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (show (2 : Int) % 8 = (2 : Int) % 8 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 8) zr_claim).trans (show (53 : Int) % 8 = (53 : Int) % 8 from rfl)))

#print axioms case_1_2_2_53_modular

theorem case_1_2_2_76_refutation : ¬ (∀ x y : ℤ, 1 * x ^ 2 + 2 * y ^ 2 ≠ 76) := by
  intro h
  exact h (-2) (-6) (by decide)

#print axioms case_1_2_2_76_refutation

theorem case_1_2_2_98_refutation : ¬ (∀ x y : ℤ, 1 * x ^ 2 + 2 * y ^ 2 ≠ 98) := by
  intro h
  exact h (0) (-7) (by decide)

#print axioms case_1_2_2_98_refutation

theorem case_1_3_2_90_modular (x y : ℤ) : 1 * x ^ 2 + 3 * y ^ 2 ≠ 90 := by
  intro zr_claim
  have zr_lo_x : 0 ≤ x % 4 := Int.emod_nonneg _ (by decide)
  have zr_hi_x : x % 4 < 4 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_x : Fin 4 := ⟨(x % 4).toNat, by omega⟩
  have zr_eq_x : x % 4 = (zr_r_x.val : Int) % 4 := by
    change x % 4 = ((x % 4).toNat : Int) % 4
    rw [Int.toNat_of_nonneg zr_lo_x, Int.emod_emod]
  have zr_lo_y : 0 ≤ y % 4 := Int.emod_nonneg _ (by decide)
  have zr_hi_y : y % 4 < 4 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_y : Fin 4 := ⟨(y % 4).toNat, by omega⟩
  have zr_eq_y : y % 4 = (zr_r_y.val : Int) % 4 := by
    change y % 4 = ((y % 4).toNat : Int) % 4
    rw [Int.toNat_of_nonneg zr_lo_y, Int.emod_emod]
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 4), (((1 : Int) * ((zr_r_x.val : Int) ^ 2)) + ((3 : Int) * ((zr_r_y.val : Int) ^ 2))) % 4 ≠ (90 : Int) % 4 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (1 : Int) % 4 = (1 : Int) % 4 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (show (3 : Int) % 4 = (3 : Int) % 4 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 4) zr_claim).trans (show (90 : Int) % 4 = (90 : Int) % 4 from rfl)))

#print axioms case_1_3_2_90_modular

theorem case_1_3_2_144_refutation : ¬ (∀ x y : ℤ, 1 * x ^ 2 + 3 * y ^ 2 ≠ 144) := by
  intro h
  exact h (-12) (0) (by decide)

#print axioms case_1_3_2_144_refutation

theorem case_1_3_2_79_refutation : ¬ (∀ x y : ℤ, 1 * x ^ 2 + 3 * y ^ 2 ≠ 79) := by
  intro h
  exact h (-2) (-5) (by decide)

#print axioms case_1_3_2_79_refutation

theorem case_1_3_2_58_modular (x y : ℤ) : 1 * x ^ 2 + 3 * y ^ 2 ≠ 58 := by
  intro zr_claim
  have zr_lo_x : 0 ≤ x % 4 := Int.emod_nonneg _ (by decide)
  have zr_hi_x : x % 4 < 4 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_x : Fin 4 := ⟨(x % 4).toNat, by omega⟩
  have zr_eq_x : x % 4 = (zr_r_x.val : Int) % 4 := by
    change x % 4 = ((x % 4).toNat : Int) % 4
    rw [Int.toNat_of_nonneg zr_lo_x, Int.emod_emod]
  have zr_lo_y : 0 ≤ y % 4 := Int.emod_nonneg _ (by decide)
  have zr_hi_y : y % 4 < 4 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_y : Fin 4 := ⟨(y % 4).toNat, by omega⟩
  have zr_eq_y : y % 4 = (zr_r_y.val : Int) % 4 := by
    change y % 4 = ((y % 4).toNat : Int) % 4
    rw [Int.toNat_of_nonneg zr_lo_y, Int.emod_emod]
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 4), (((1 : Int) * ((zr_r_x.val : Int) ^ 2)) + ((3 : Int) * ((zr_r_y.val : Int) ^ 2))) % 4 ≠ (58 : Int) % 4 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (1 : Int) % 4 = (1 : Int) % 4 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (show (3 : Int) % 4 = (3 : Int) % 4 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 4) zr_claim).trans (show (58 : Int) % 4 = (58 : Int) % 4 from rfl)))

#print axioms case_1_3_2_58_modular

theorem case_1_3_2_68_modular (x y : ℤ) : 1 * x ^ 2 + 3 * y ^ 2 ≠ 68 := by
  intro zr_claim
  have zr_lo_x : 0 ≤ x % 3 := Int.emod_nonneg _ (by decide)
  have zr_hi_x : x % 3 < 3 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_x : Fin 3 := ⟨(x % 3).toNat, by omega⟩
  have zr_eq_x : x % 3 = (zr_r_x.val : Int) % 3 := by
    change x % 3 = ((x % 3).toNat : Int) % 3
    rw [Int.toNat_of_nonneg zr_lo_x, Int.emod_emod]
  have zr_lo_y : 0 ≤ y % 3 := Int.emod_nonneg _ (by decide)
  have zr_hi_y : y % 3 < 3 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_y : Fin 3 := ⟨(y % 3).toNat, by omega⟩
  have zr_eq_y : y % 3 = (zr_r_y.val : Int) % 3 := by
    change y % 3 = ((y % 3).toNat : Int) % 3
    rw [Int.toNat_of_nonneg zr_lo_y, Int.emod_emod]
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 3), (((1 : Int) * ((zr_r_x.val : Int) ^ 2)) + ((3 : Int) * ((zr_r_y.val : Int) ^ 2))) % 3 ≠ (68 : Int) % 3 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (1 : Int) % 3 = (1 : Int) % 3 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (show (3 : Int) % 3 = (3 : Int) % 3 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 3) zr_claim).trans (show (68 : Int) % 3 = (68 : Int) % 3 from rfl)))

#print axioms case_1_3_2_68_modular

theorem case_1_3_2_33_modular (x y : ℤ) : 1 * x ^ 2 + 3 * y ^ 2 ≠ 33 := by
  intro zr_claim
  have zr_lo_x : 0 ≤ x % 9 := Int.emod_nonneg _ (by decide)
  have zr_hi_x : x % 9 < 9 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_x : Fin 9 := ⟨(x % 9).toNat, by omega⟩
  have zr_eq_x : x % 9 = (zr_r_x.val : Int) % 9 := by
    change x % 9 = ((x % 9).toNat : Int) % 9
    rw [Int.toNat_of_nonneg zr_lo_x, Int.emod_emod]
  have zr_lo_y : 0 ≤ y % 9 := Int.emod_nonneg _ (by decide)
  have zr_hi_y : y % 9 < 9 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_y : Fin 9 := ⟨(y % 9).toNat, by omega⟩
  have zr_eq_y : y % 9 = (zr_r_y.val : Int) % 9 := by
    change y % 9 = ((y % 9).toNat : Int) % 9
    rw [Int.toNat_of_nonneg zr_lo_y, Int.emod_emod]
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 9), (((1 : Int) * ((zr_r_x.val : Int) ^ 2)) + ((3 : Int) * ((zr_r_y.val : Int) ^ 2))) % 9 ≠ (33 : Int) % 9 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (1 : Int) % 9 = (1 : Int) % 9 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (show (3 : Int) % 9 = (3 : Int) % 9 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 9) zr_claim).trans (show (33 : Int) % 9 = (33 : Int) % 9 from rfl)))

#print axioms case_1_3_2_33_modular

theorem case_1_3_2_118_modular (x y : ℤ) : 1 * x ^ 2 + 3 * y ^ 2 ≠ 118 := by
  intro zr_claim
  have zr_lo_x : 0 ≤ x % 4 := Int.emod_nonneg _ (by decide)
  have zr_hi_x : x % 4 < 4 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_x : Fin 4 := ⟨(x % 4).toNat, by omega⟩
  have zr_eq_x : x % 4 = (zr_r_x.val : Int) % 4 := by
    change x % 4 = ((x % 4).toNat : Int) % 4
    rw [Int.toNat_of_nonneg zr_lo_x, Int.emod_emod]
  have zr_lo_y : 0 ≤ y % 4 := Int.emod_nonneg _ (by decide)
  have zr_hi_y : y % 4 < 4 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_y : Fin 4 := ⟨(y % 4).toNat, by omega⟩
  have zr_eq_y : y % 4 = (zr_r_y.val : Int) % 4 := by
    change y % 4 = ((y % 4).toNat : Int) % 4
    rw [Int.toNat_of_nonneg zr_lo_y, Int.emod_emod]
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 4), (((1 : Int) * ((zr_r_x.val : Int) ^ 2)) + ((3 : Int) * ((zr_r_y.val : Int) ^ 2))) % 4 ≠ (118 : Int) % 4 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (1 : Int) % 4 = (1 : Int) % 4 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (show (3 : Int) % 4 = (3 : Int) % 4 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 4) zr_claim).trans (show (118 : Int) % 4 = (118 : Int) % 4 from rfl)))

#print axioms case_1_3_2_118_modular

theorem case_1_3_2_43_refutation : ¬ (∀ x y : ℤ, 1 * x ^ 2 + 3 * y ^ 2 ≠ 43) := by
  intro h
  exact h (-4) (-3) (by decide)

#print axioms case_1_3_2_43_refutation

theorem case_1_3_2_132_modular (x y : ℤ) : 1 * x ^ 2 + 3 * y ^ 2 ≠ 132 := by
  intro zr_claim
  have zr_lo_x : 0 ≤ x % 9 := Int.emod_nonneg _ (by decide)
  have zr_hi_x : x % 9 < 9 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_x : Fin 9 := ⟨(x % 9).toNat, by omega⟩
  have zr_eq_x : x % 9 = (zr_r_x.val : Int) % 9 := by
    change x % 9 = ((x % 9).toNat : Int) % 9
    rw [Int.toNat_of_nonneg zr_lo_x, Int.emod_emod]
  have zr_lo_y : 0 ≤ y % 9 := Int.emod_nonneg _ (by decide)
  have zr_hi_y : y % 9 < 9 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_y : Fin 9 := ⟨(y % 9).toNat, by omega⟩
  have zr_eq_y : y % 9 = (zr_r_y.val : Int) % 9 := by
    change y % 9 = ((y % 9).toNat : Int) % 9
    rw [Int.toNat_of_nonneg zr_lo_y, Int.emod_emod]
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 9), (((1 : Int) * ((zr_r_x.val : Int) ^ 2)) + ((3 : Int) * ((zr_r_y.val : Int) ^ 2))) % 9 ≠ (132 : Int) % 9 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (1 : Int) % 9 = (1 : Int) % 9 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (show (3 : Int) % 9 = (3 : Int) % 9 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 9) zr_claim).trans (show (132 : Int) % 9 = (132 : Int) % 9 from rfl)))

#print axioms case_1_3_2_132_modular

theorem case_1_3_2_150_modular (x y : ℤ) : 1 * x ^ 2 + 3 * y ^ 2 ≠ 150 := by
  intro zr_claim
  have zr_lo_x : 0 ≤ x % 4 := Int.emod_nonneg _ (by decide)
  have zr_hi_x : x % 4 < 4 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_x : Fin 4 := ⟨(x % 4).toNat, by omega⟩
  have zr_eq_x : x % 4 = (zr_r_x.val : Int) % 4 := by
    change x % 4 = ((x % 4).toNat : Int) % 4
    rw [Int.toNat_of_nonneg zr_lo_x, Int.emod_emod]
  have zr_lo_y : 0 ≤ y % 4 := Int.emod_nonneg _ (by decide)
  have zr_hi_y : y % 4 < 4 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_y : Fin 4 := ⟨(y % 4).toNat, by omega⟩
  have zr_eq_y : y % 4 = (zr_r_y.val : Int) % 4 := by
    change y % 4 = ((y % 4).toNat : Int) % 4
    rw [Int.toNat_of_nonneg zr_lo_y, Int.emod_emod]
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 4), (((1 : Int) * ((zr_r_x.val : Int) ^ 2)) + ((3 : Int) * ((zr_r_y.val : Int) ^ 2))) % 4 ≠ (150 : Int) % 4 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (1 : Int) % 4 = (1 : Int) % 4 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (show (3 : Int) % 4 = (3 : Int) % 4 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 4) zr_claim).trans (show (150 : Int) % 4 = (150 : Int) % 4 from rfl)))

#print axioms case_1_3_2_150_modular

theorem case_1_3_2_32_modular (x y : ℤ) : 1 * x ^ 2 + 3 * y ^ 2 ≠ 32 := by
  intro zr_claim
  have zr_lo_x : 0 ≤ x % 3 := Int.emod_nonneg _ (by decide)
  have zr_hi_x : x % 3 < 3 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_x : Fin 3 := ⟨(x % 3).toNat, by omega⟩
  have zr_eq_x : x % 3 = (zr_r_x.val : Int) % 3 := by
    change x % 3 = ((x % 3).toNat : Int) % 3
    rw [Int.toNat_of_nonneg zr_lo_x, Int.emod_emod]
  have zr_lo_y : 0 ≤ y % 3 := Int.emod_nonneg _ (by decide)
  have zr_hi_y : y % 3 < 3 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_y : Fin 3 := ⟨(y % 3).toNat, by omega⟩
  have zr_eq_y : y % 3 = (zr_r_y.val : Int) % 3 := by
    change y % 3 = ((y % 3).toNat : Int) % 3
    rw [Int.toNat_of_nonneg zr_lo_y, Int.emod_emod]
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 3), (((1 : Int) * ((zr_r_x.val : Int) ^ 2)) + ((3 : Int) * ((zr_r_y.val : Int) ^ 2))) % 3 ≠ (32 : Int) % 3 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (1 : Int) % 3 = (1 : Int) % 3 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (show (3 : Int) % 3 = (3 : Int) % 3 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 3) zr_claim).trans (show (32 : Int) % 3 = (32 : Int) % 3 from rfl)))

#print axioms case_1_3_2_32_modular

theorem case_1_3_2_135_modular (x y : ℤ) : 1 * x ^ 2 + 3 * y ^ 2 ≠ 135 := by
  intro zr_claim
  have zr_lo_x : 0 ≤ x % 25 := Int.emod_nonneg _ (by decide)
  have zr_hi_x : x % 25 < 25 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_x : Fin 25 := ⟨(x % 25).toNat, by omega⟩
  have zr_eq_x : x % 25 = (zr_r_x.val : Int) % 25 := by
    change x % 25 = ((x % 25).toNat : Int) % 25
    rw [Int.toNat_of_nonneg zr_lo_x, Int.emod_emod]
  have zr_lo_y : 0 ≤ y % 25 := Int.emod_nonneg _ (by decide)
  have zr_hi_y : y % 25 < 25 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_y : Fin 25 := ⟨(y % 25).toNat, by omega⟩
  have zr_eq_y : y % 25 = (zr_r_y.val : Int) % 25 := by
    change y % 25 = ((y % 25).toNat : Int) % 25
    rw [Int.toNat_of_nonneg zr_lo_y, Int.emod_emod]
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 25), (((1 : Int) * ((zr_r_x.val : Int) ^ 2)) + ((3 : Int) * ((zr_r_y.val : Int) ^ 2))) % 25 ≠ (135 : Int) % 25 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (1 : Int) % 25 = (1 : Int) % 25 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (show (3 : Int) % 25 = (3 : Int) % 25 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 25) zr_claim).trans (show (135 : Int) % 25 = (135 : Int) % 25 from rfl)))

#print axioms case_1_3_2_135_modular

theorem case_2_3_2_37_modular (x y : ℤ) : 2 * x ^ 2 + 3 * y ^ 2 ≠ 37 := by
  intro zr_claim
  have zr_lo_x : 0 ≤ x % 3 := Int.emod_nonneg _ (by decide)
  have zr_hi_x : x % 3 < 3 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_x : Fin 3 := ⟨(x % 3).toNat, by omega⟩
  have zr_eq_x : x % 3 = (zr_r_x.val : Int) % 3 := by
    change x % 3 = ((x % 3).toNat : Int) % 3
    rw [Int.toNat_of_nonneg zr_lo_x, Int.emod_emod]
  have zr_lo_y : 0 ≤ y % 3 := Int.emod_nonneg _ (by decide)
  have zr_hi_y : y % 3 < 3 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_y : Fin 3 := ⟨(y % 3).toNat, by omega⟩
  have zr_eq_y : y % 3 = (zr_r_y.val : Int) % 3 := by
    change y % 3 = ((y % 3).toNat : Int) % 3
    rw [Int.toNat_of_nonneg zr_lo_y, Int.emod_emod]
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 3), (((2 : Int) * ((zr_r_x.val : Int) ^ 2)) + ((3 : Int) * ((zr_r_y.val : Int) ^ 2))) % 3 ≠ (37 : Int) % 3 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (2 : Int) % 3 = (2 : Int) % 3 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (show (3 : Int) % 3 = (3 : Int) % 3 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 3) zr_claim).trans (show (37 : Int) % 3 = (37 : Int) % 3 from rfl)))

#print axioms case_2_3_2_37_modular

theorem case_2_3_2_73_modular (x y : ℤ) : 2 * x ^ 2 + 3 * y ^ 2 ≠ 73 := by
  intro zr_claim
  have zr_lo_x : 0 ≤ x % 3 := Int.emod_nonneg _ (by decide)
  have zr_hi_x : x % 3 < 3 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_x : Fin 3 := ⟨(x % 3).toNat, by omega⟩
  have zr_eq_x : x % 3 = (zr_r_x.val : Int) % 3 := by
    change x % 3 = ((x % 3).toNat : Int) % 3
    rw [Int.toNat_of_nonneg zr_lo_x, Int.emod_emod]
  have zr_lo_y : 0 ≤ y % 3 := Int.emod_nonneg _ (by decide)
  have zr_hi_y : y % 3 < 3 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_y : Fin 3 := ⟨(y % 3).toNat, by omega⟩
  have zr_eq_y : y % 3 = (zr_r_y.val : Int) % 3 := by
    change y % 3 = ((y % 3).toNat : Int) % 3
    rw [Int.toNat_of_nonneg zr_lo_y, Int.emod_emod]
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 3), (((2 : Int) * ((zr_r_x.val : Int) ^ 2)) + ((3 : Int) * ((zr_r_y.val : Int) ^ 2))) % 3 ≠ (73 : Int) % 3 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (2 : Int) % 3 = (2 : Int) % 3 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (show (3 : Int) % 3 = (3 : Int) % 3 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 3) zr_claim).trans (show (73 : Int) % 3 = (73 : Int) % 3 from rfl)))

#print axioms case_2_3_2_73_modular

theorem case_2_3_2_111_modular (x y : ℤ) : 2 * x ^ 2 + 3 * y ^ 2 ≠ 111 := by
  intro zr_claim
  have zr_lo_x : 0 ≤ x % 8 := Int.emod_nonneg _ (by decide)
  have zr_hi_x : x % 8 < 8 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_x : Fin 8 := ⟨(x % 8).toNat, by omega⟩
  have zr_eq_x : x % 8 = (zr_r_x.val : Int) % 8 := by
    change x % 8 = ((x % 8).toNat : Int) % 8
    rw [Int.toNat_of_nonneg zr_lo_x, Int.emod_emod]
  have zr_lo_y : 0 ≤ y % 8 := Int.emod_nonneg _ (by decide)
  have zr_hi_y : y % 8 < 8 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_y : Fin 8 := ⟨(y % 8).toNat, by omega⟩
  have zr_eq_y : y % 8 = (zr_r_y.val : Int) % 8 := by
    change y % 8 = ((y % 8).toNat : Int) % 8
    rw [Int.toNat_of_nonneg zr_lo_y, Int.emod_emod]
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 8), (((2 : Int) * ((zr_r_x.val : Int) ^ 2)) + ((3 : Int) * ((zr_r_y.val : Int) ^ 2))) % 8 ≠ (111 : Int) % 8 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (2 : Int) % 8 = (2 : Int) % 8 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (show (3 : Int) % 8 = (3 : Int) % 8 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 8) zr_claim).trans (show (111 : Int) % 8 = (111 : Int) % 8 from rfl)))

#print axioms case_2_3_2_111_modular

theorem case_2_3_2_40_modular (x y : ℤ) : 2 * x ^ 2 + 3 * y ^ 2 ≠ 40 := by
  intro zr_claim
  have zr_lo_x : 0 ≤ x % 3 := Int.emod_nonneg _ (by decide)
  have zr_hi_x : x % 3 < 3 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_x : Fin 3 := ⟨(x % 3).toNat, by omega⟩
  have zr_eq_x : x % 3 = (zr_r_x.val : Int) % 3 := by
    change x % 3 = ((x % 3).toNat : Int) % 3
    rw [Int.toNat_of_nonneg zr_lo_x, Int.emod_emod]
  have zr_lo_y : 0 ≤ y % 3 := Int.emod_nonneg _ (by decide)
  have zr_hi_y : y % 3 < 3 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_y : Fin 3 := ⟨(y % 3).toNat, by omega⟩
  have zr_eq_y : y % 3 = (zr_r_y.val : Int) % 3 := by
    change y % 3 = ((y % 3).toNat : Int) % 3
    rw [Int.toNat_of_nonneg zr_lo_y, Int.emod_emod]
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 3), (((2 : Int) * ((zr_r_x.val : Int) ^ 2)) + ((3 : Int) * ((zr_r_y.val : Int) ^ 2))) % 3 ≠ (40 : Int) % 3 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (2 : Int) % 3 = (2 : Int) % 3 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (show (3 : Int) % 3 = (3 : Int) % 3 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 3) zr_claim).trans (show (40 : Int) % 3 = (40 : Int) % 3 from rfl)))

#print axioms case_2_3_2_40_modular

theorem case_2_3_2_81_modular (x y : ℤ) : 2 * x ^ 2 + 3 * y ^ 2 ≠ 81 := by
  intro zr_claim
  have zr_lo_x : 0 ≤ x % 8 := Int.emod_nonneg _ (by decide)
  have zr_hi_x : x % 8 < 8 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_x : Fin 8 := ⟨(x % 8).toNat, by omega⟩
  have zr_eq_x : x % 8 = (zr_r_x.val : Int) % 8 := by
    change x % 8 = ((x % 8).toNat : Int) % 8
    rw [Int.toNat_of_nonneg zr_lo_x, Int.emod_emod]
  have zr_lo_y : 0 ≤ y % 8 := Int.emod_nonneg _ (by decide)
  have zr_hi_y : y % 8 < 8 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_y : Fin 8 := ⟨(y % 8).toNat, by omega⟩
  have zr_eq_y : y % 8 = (zr_r_y.val : Int) % 8 := by
    change y % 8 = ((y % 8).toNat : Int) % 8
    rw [Int.toNat_of_nonneg zr_lo_y, Int.emod_emod]
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 8), (((2 : Int) * ((zr_r_x.val : Int) ^ 2)) + ((3 : Int) * ((zr_r_y.val : Int) ^ 2))) % 8 ≠ (81 : Int) % 8 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (2 : Int) % 8 = (2 : Int) % 8 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (show (3 : Int) % 8 = (3 : Int) % 8 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 8) zr_claim).trans (show (81 : Int) % 8 = (81 : Int) % 8 from rfl)))

#print axioms case_2_3_2_81_modular

theorem case_2_3_2_58_modular (x y : ℤ) : 2 * x ^ 2 + 3 * y ^ 2 ≠ 58 := by
  intro zr_claim
  have zr_lo_x : 0 ≤ x % 3 := Int.emod_nonneg _ (by decide)
  have zr_hi_x : x % 3 < 3 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_x : Fin 3 := ⟨(x % 3).toNat, by omega⟩
  have zr_eq_x : x % 3 = (zr_r_x.val : Int) % 3 := by
    change x % 3 = ((x % 3).toNat : Int) % 3
    rw [Int.toNat_of_nonneg zr_lo_x, Int.emod_emod]
  have zr_lo_y : 0 ≤ y % 3 := Int.emod_nonneg _ (by decide)
  have zr_hi_y : y % 3 < 3 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_y : Fin 3 := ⟨(y % 3).toNat, by omega⟩
  have zr_eq_y : y % 3 = (zr_r_y.val : Int) % 3 := by
    change y % 3 = ((y % 3).toNat : Int) % 3
    rw [Int.toNat_of_nonneg zr_lo_y, Int.emod_emod]
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 3), (((2 : Int) * ((zr_r_x.val : Int) ^ 2)) + ((3 : Int) * ((zr_r_y.val : Int) ^ 2))) % 3 ≠ (58 : Int) % 3 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (2 : Int) % 3 = (2 : Int) % 3 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (show (3 : Int) % 3 = (3 : Int) % 3 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 3) zr_claim).trans (show (58 : Int) % 3 = (58 : Int) % 3 from rfl)))

#print axioms case_2_3_2_58_modular

theorem case_2_3_2_49_modular (x y : ℤ) : 2 * x ^ 2 + 3 * y ^ 2 ≠ 49 := by
  intro zr_claim
  have zr_lo_x : 0 ≤ x % 3 := Int.emod_nonneg _ (by decide)
  have zr_hi_x : x % 3 < 3 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_x : Fin 3 := ⟨(x % 3).toNat, by omega⟩
  have zr_eq_x : x % 3 = (zr_r_x.val : Int) % 3 := by
    change x % 3 = ((x % 3).toNat : Int) % 3
    rw [Int.toNat_of_nonneg zr_lo_x, Int.emod_emod]
  have zr_lo_y : 0 ≤ y % 3 := Int.emod_nonneg _ (by decide)
  have zr_hi_y : y % 3 < 3 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_y : Fin 3 := ⟨(y % 3).toNat, by omega⟩
  have zr_eq_y : y % 3 = (zr_r_y.val : Int) % 3 := by
    change y % 3 = ((y % 3).toNat : Int) % 3
    rw [Int.toNat_of_nonneg zr_lo_y, Int.emod_emod]
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 3), (((2 : Int) * ((zr_r_x.val : Int) ^ 2)) + ((3 : Int) * ((zr_r_y.val : Int) ^ 2))) % 3 ≠ (49 : Int) % 3 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (2 : Int) % 3 = (2 : Int) % 3 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (show (3 : Int) % 3 = (3 : Int) % 3 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 3) zr_claim).trans (show (49 : Int) % 3 = (49 : Int) % 3 from rfl)))

#print axioms case_2_3_2_49_modular

theorem case_2_3_2_77_refutation : ¬ (∀ x y : ℤ, 2 * x ^ 2 + 3 * y ^ 2 ≠ 77) := by
  intro h
  exact h (-5) (-3) (by decide)

#print axioms case_2_3_2_77_refutation

theorem case_2_3_2_48_refutation : ¬ (∀ x y : ℤ, 2 * x ^ 2 + 3 * y ^ 2 ≠ 48) := by
  intro h
  exact h (0) (-4) (by decide)

#print axioms case_2_3_2_48_refutation

theorem case_2_3_2_134_modular (x y : ℤ) : 2 * x ^ 2 + 3 * y ^ 2 ≠ 134 := by
  intro zr_claim
  have zr_lo_x : 0 ≤ x % 16 := Int.emod_nonneg _ (by decide)
  have zr_hi_x : x % 16 < 16 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_x : Fin 16 := ⟨(x % 16).toNat, by omega⟩
  have zr_eq_x : x % 16 = (zr_r_x.val : Int) % 16 := by
    change x % 16 = ((x % 16).toNat : Int) % 16
    rw [Int.toNat_of_nonneg zr_lo_x, Int.emod_emod]
  have zr_lo_y : 0 ≤ y % 16 := Int.emod_nonneg _ (by decide)
  have zr_hi_y : y % 16 < 16 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_y : Fin 16 := ⟨(y % 16).toNat, by omega⟩
  have zr_eq_y : y % 16 = (zr_r_y.val : Int) % 16 := by
    change y % 16 = ((y % 16).toNat : Int) % 16
    rw [Int.toNat_of_nonneg zr_lo_y, Int.emod_emod]
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 16), (((2 : Int) * ((zr_r_x.val : Int) ^ 2)) + ((3 : Int) * ((zr_r_y.val : Int) ^ 2))) % 16 ≠ (134 : Int) % 16 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (2 : Int) % 16 = (2 : Int) % 16 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (show (3 : Int) % 16 = (3 : Int) % 16 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 16) zr_claim).trans (show (134 : Int) % 16 = (134 : Int) % 16 from rfl)))

#print axioms case_2_3_2_134_modular

theorem case_2_3_2_43_modular (x y : ℤ) : 2 * x ^ 2 + 3 * y ^ 2 ≠ 43 := by
  intro zr_claim
  have zr_lo_x : 0 ≤ x % 3 := Int.emod_nonneg _ (by decide)
  have zr_hi_x : x % 3 < 3 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_x : Fin 3 := ⟨(x % 3).toNat, by omega⟩
  have zr_eq_x : x % 3 = (zr_r_x.val : Int) % 3 := by
    change x % 3 = ((x % 3).toNat : Int) % 3
    rw [Int.toNat_of_nonneg zr_lo_x, Int.emod_emod]
  have zr_lo_y : 0 ≤ y % 3 := Int.emod_nonneg _ (by decide)
  have zr_hi_y : y % 3 < 3 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_y : Fin 3 := ⟨(y % 3).toNat, by omega⟩
  have zr_eq_y : y % 3 = (zr_r_y.val : Int) % 3 := by
    change y % 3 = ((y % 3).toNat : Int) % 3
    rw [Int.toNat_of_nonneg zr_lo_y, Int.emod_emod]
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 3), (((2 : Int) * ((zr_r_x.val : Int) ^ 2)) + ((3 : Int) * ((zr_r_y.val : Int) ^ 2))) % 3 ≠ (43 : Int) % 3 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (2 : Int) % 3 = (2 : Int) % 3 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (show (3 : Int) % 3 = (3 : Int) % 3 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 3) zr_claim).trans (show (43 : Int) % 3 = (43 : Int) % 3 from rfl)))

#print axioms case_2_3_2_43_modular

theorem case_1_2_3_64_refutation : ¬ (∀ x y : ℤ, 1 * x ^ 3 + 2 * y ^ 3 ≠ 64) := by
  intro h
  exact h (-4) (4) (by decide)

#print axioms case_1_2_3_64_refutation

theorem case_1_2_3_132_modular (x y : ℤ) : 1 * x ^ 3 + 2 * y ^ 3 ≠ 132 := by
  intro zr_claim
  have zr_lo_x : 0 ≤ x % 8 := Int.emod_nonneg _ (by decide)
  have zr_hi_x : x % 8 < 8 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_x : Fin 8 := ⟨(x % 8).toNat, by omega⟩
  have zr_eq_x : x % 8 = (zr_r_x.val : Int) % 8 := by
    change x % 8 = ((x % 8).toNat : Int) % 8
    rw [Int.toNat_of_nonneg zr_lo_x, Int.emod_emod]
  have zr_lo_y : 0 ≤ y % 8 := Int.emod_nonneg _ (by decide)
  have zr_hi_y : y % 8 < 8 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_y : Fin 8 := ⟨(y % 8).toNat, by omega⟩
  have zr_eq_y : y % 8 = (zr_r_y.val : Int) % 8 := by
    change y % 8 = ((y % 8).toNat : Int) % 8
    rw [Int.toNat_of_nonneg zr_lo_y, Int.emod_emod]
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 8), (((1 : Int) * ((zr_r_x.val : Int) ^ 3)) + ((2 : Int) * ((zr_r_y.val : Int) ^ 3))) % 8 ≠ (132 : Int) % 8 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (1 : Int) % 8 = (1 : Int) % 8 from rfl) (ZetaReplay.Modular.pow zr_eq_x 3)) (ZetaReplay.Modular.mul (show (2 : Int) % 8 = (2 : Int) % 8 from rfl) (ZetaReplay.Modular.pow zr_eq_y 3))).symm.trans ((congrArg (fun t : Int => t % 8) zr_claim).trans (show (132 : Int) % 8 = (132 : Int) % 8 from rfl)))

#print axioms case_1_2_3_132_modular

theorem case_1_2_3_63_modular (x y : ℤ) : 1 * x ^ 3 + 2 * y ^ 3 ≠ 63 := by
  intro zr_claim
  have zr_lo_x : 0 ≤ x % 27 := Int.emod_nonneg _ (by decide)
  have zr_hi_x : x % 27 < 27 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_x : Fin 27 := ⟨(x % 27).toNat, by omega⟩
  have zr_eq_x : x % 27 = (zr_r_x.val : Int) % 27 := by
    change x % 27 = ((x % 27).toNat : Int) % 27
    rw [Int.toNat_of_nonneg zr_lo_x, Int.emod_emod]
  have zr_lo_y : 0 ≤ y % 27 := Int.emod_nonneg _ (by decide)
  have zr_hi_y : y % 27 < 27 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_y : Fin 27 := ⟨(y % 27).toNat, by omega⟩
  have zr_eq_y : y % 27 = (zr_r_y.val : Int) % 27 := by
    change y % 27 = ((y % 27).toNat : Int) % 27
    rw [Int.toNat_of_nonneg zr_lo_y, Int.emod_emod]
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 27), (((1 : Int) * ((zr_r_x.val : Int) ^ 3)) + ((2 : Int) * ((zr_r_y.val : Int) ^ 3))) % 27 ≠ (63 : Int) % 27 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (1 : Int) % 27 = (1 : Int) % 27 from rfl) (ZetaReplay.Modular.pow zr_eq_x 3)) (ZetaReplay.Modular.mul (show (2 : Int) % 27 = (2 : Int) % 27 from rfl) (ZetaReplay.Modular.pow zr_eq_y 3))).symm.trans ((congrArg (fun t : Int => t % 27) zr_claim).trans (show (63 : Int) % 27 = (63 : Int) % 27 from rfl)))

#print axioms case_1_2_3_63_modular

theorem case_1_2_3_141_refutation : ¬ (∀ x y : ℤ, 1 * x ^ 3 + 2 * y ^ 3 ≠ 141) := by
  intro h
  exact h (5) (2) (by decide)

#print axioms case_1_2_3_141_refutation

theorem case_1_2_3_129_refutation : ¬ (∀ x y : ℤ, 1 * x ^ 3 + 2 * y ^ 3 ≠ 129) := by
  intro h
  exact h (1) (4) (by decide)

#print axioms case_1_2_3_129_refutation

theorem case_1_2_3_82_refutation : ¬ (∀ x y : ℤ, 1 * x ^ 3 + 2 * y ^ 3 ≠ 82) := by
  intro h
  exact h (14) (-11) (by decide)

#print axioms case_1_2_3_82_refutation

theorem case_1_2_3_80_refutation : ¬ (∀ x y : ℤ, 1 * x ^ 3 + 2 * y ^ 3 ≠ 80) := by
  intro h
  exact h (4) (2) (by decide)

#print axioms case_1_2_3_80_refutation

theorem case_1_2_3_139_modular (x y : ℤ) : 1 * x ^ 3 + 2 * y ^ 3 ≠ 139 := by
  intro zr_claim
  have zr_lo_x : 0 ≤ x % 9 := Int.emod_nonneg _ (by decide)
  have zr_hi_x : x % 9 < 9 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_x : Fin 9 := ⟨(x % 9).toNat, by omega⟩
  have zr_eq_x : x % 9 = (zr_r_x.val : Int) % 9 := by
    change x % 9 = ((x % 9).toNat : Int) % 9
    rw [Int.toNat_of_nonneg zr_lo_x, Int.emod_emod]
  have zr_lo_y : 0 ≤ y % 9 := Int.emod_nonneg _ (by decide)
  have zr_hi_y : y % 9 < 9 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_y : Fin 9 := ⟨(y % 9).toNat, by omega⟩
  have zr_eq_y : y % 9 = (zr_r_y.val : Int) % 9 := by
    change y % 9 = ((y % 9).toNat : Int) % 9
    rw [Int.toNat_of_nonneg zr_lo_y, Int.emod_emod]
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 9), (((1 : Int) * ((zr_r_x.val : Int) ^ 3)) + ((2 : Int) * ((zr_r_y.val : Int) ^ 3))) % 9 ≠ (139 : Int) % 9 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (1 : Int) % 9 = (1 : Int) % 9 from rfl) (ZetaReplay.Modular.pow zr_eq_x 3)) (ZetaReplay.Modular.mul (show (2 : Int) % 9 = (2 : Int) % 9 from rfl) (ZetaReplay.Modular.pow zr_eq_y 3))).symm.trans ((congrArg (fun t : Int => t % 9) zr_claim).trans (show (139 : Int) % 9 = (139 : Int) % 9 from rfl)))

#print axioms case_1_2_3_139_modular

theorem case_1_2_3_113_modular (x y : ℤ) : 1 * x ^ 3 + 2 * y ^ 3 ≠ 113 := by
  intro zr_claim
  have zr_lo_x : 0 ≤ x % 9 := Int.emod_nonneg _ (by decide)
  have zr_hi_x : x % 9 < 9 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_x : Fin 9 := ⟨(x % 9).toNat, by omega⟩
  have zr_eq_x : x % 9 = (zr_r_x.val : Int) % 9 := by
    change x % 9 = ((x % 9).toNat : Int) % 9
    rw [Int.toNat_of_nonneg zr_lo_x, Int.emod_emod]
  have zr_lo_y : 0 ≤ y % 9 := Int.emod_nonneg _ (by decide)
  have zr_hi_y : y % 9 < 9 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_y : Fin 9 := ⟨(y % 9).toNat, by omega⟩
  have zr_eq_y : y % 9 = (zr_r_y.val : Int) % 9 := by
    change y % 9 = ((y % 9).toNat : Int) % 9
    rw [Int.toNat_of_nonneg zr_lo_y, Int.emod_emod]
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 9), (((1 : Int) * ((zr_r_x.val : Int) ^ 3)) + ((2 : Int) * ((zr_r_y.val : Int) ^ 3))) % 9 ≠ (113 : Int) % 9 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (1 : Int) % 9 = (1 : Int) % 9 from rfl) (ZetaReplay.Modular.pow zr_eq_x 3)) (ZetaReplay.Modular.mul (show (2 : Int) % 9 = (2 : Int) % 9 from rfl) (ZetaReplay.Modular.pow zr_eq_y 3))).symm.trans ((congrArg (fun t : Int => t % 9) zr_claim).trans (show (113 : Int) % 9 = (113 : Int) % 9 from rfl)))

#print axioms case_1_2_3_113_modular

theorem case_1_2_3_14_modular (x y : ℤ) : 1 * x ^ 3 + 2 * y ^ 3 ≠ 14 := by
  intro zr_claim
  have zr_lo_x : 0 ≤ x % 9 := Int.emod_nonneg _ (by decide)
  have zr_hi_x : x % 9 < 9 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_x : Fin 9 := ⟨(x % 9).toNat, by omega⟩
  have zr_eq_x : x % 9 = (zr_r_x.val : Int) % 9 := by
    change x % 9 = ((x % 9).toNat : Int) % 9
    rw [Int.toNat_of_nonneg zr_lo_x, Int.emod_emod]
  have zr_lo_y : 0 ≤ y % 9 := Int.emod_nonneg _ (by decide)
  have zr_hi_y : y % 9 < 9 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_y : Fin 9 := ⟨(y % 9).toNat, by omega⟩
  have zr_eq_y : y % 9 = (zr_r_y.val : Int) % 9 := by
    change y % 9 = ((y % 9).toNat : Int) % 9
    rw [Int.toNat_of_nonneg zr_lo_y, Int.emod_emod]
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 9), (((1 : Int) * ((zr_r_x.val : Int) ^ 3)) + ((2 : Int) * ((zr_r_y.val : Int) ^ 3))) % 9 ≠ (14 : Int) % 9 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (1 : Int) % 9 = (1 : Int) % 9 from rfl) (ZetaReplay.Modular.pow zr_eq_x 3)) (ZetaReplay.Modular.mul (show (2 : Int) % 9 = (2 : Int) % 9 from rfl) (ZetaReplay.Modular.pow zr_eq_y 3))).symm.trans ((congrArg (fun t : Int => t % 9) zr_claim).trans (show (14 : Int) % 9 = (14 : Int) % 9 from rfl)))

#print axioms case_1_2_3_14_modular

theorem case_2_5_3_100_modular (x y : ℤ) : 2 * x ^ 3 + 5 * y ^ 3 ≠ 100 := by
  intro zr_claim
  have zr_lo_x : 0 ≤ x % 8 := Int.emod_nonneg _ (by decide)
  have zr_hi_x : x % 8 < 8 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_x : Fin 8 := ⟨(x % 8).toNat, by omega⟩
  have zr_eq_x : x % 8 = (zr_r_x.val : Int) % 8 := by
    change x % 8 = ((x % 8).toNat : Int) % 8
    rw [Int.toNat_of_nonneg zr_lo_x, Int.emod_emod]
  have zr_lo_y : 0 ≤ y % 8 := Int.emod_nonneg _ (by decide)
  have zr_hi_y : y % 8 < 8 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_y : Fin 8 := ⟨(y % 8).toNat, by omega⟩
  have zr_eq_y : y % 8 = (zr_r_y.val : Int) % 8 := by
    change y % 8 = ((y % 8).toNat : Int) % 8
    rw [Int.toNat_of_nonneg zr_lo_y, Int.emod_emod]
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 8), (((2 : Int) * ((zr_r_x.val : Int) ^ 3)) + ((5 : Int) * ((zr_r_y.val : Int) ^ 3))) % 8 ≠ (100 : Int) % 8 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (2 : Int) % 8 = (2 : Int) % 8 from rfl) (ZetaReplay.Modular.pow zr_eq_x 3)) (ZetaReplay.Modular.mul (show (5 : Int) % 8 = (5 : Int) % 8 from rfl) (ZetaReplay.Modular.pow zr_eq_y 3))).symm.trans ((congrArg (fun t : Int => t % 8) zr_claim).trans (show (100 : Int) % 8 = (100 : Int) % 8 from rfl)))

#print axioms case_2_5_3_100_modular

theorem case_2_5_3_81_refutation : ¬ (∀ x y : ℤ, 2 * x ^ 3 + 5 * y ^ 3 ≠ 81) := by
  intro h
  exact h (-3) (3) (by decide)

#print axioms case_2_5_3_81_refutation

theorem case_2_5_3_18_modular (x y : ℤ) : 2 * x ^ 3 + 5 * y ^ 3 ≠ 18 := by
  intro zr_claim
  have zr_lo_x : 0 ≤ x % 27 := Int.emod_nonneg _ (by decide)
  have zr_hi_x : x % 27 < 27 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_x : Fin 27 := ⟨(x % 27).toNat, by omega⟩
  have zr_eq_x : x % 27 = (zr_r_x.val : Int) % 27 := by
    change x % 27 = ((x % 27).toNat : Int) % 27
    rw [Int.toNat_of_nonneg zr_lo_x, Int.emod_emod]
  have zr_lo_y : 0 ≤ y % 27 := Int.emod_nonneg _ (by decide)
  have zr_hi_y : y % 27 < 27 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_y : Fin 27 := ⟨(y % 27).toNat, by omega⟩
  have zr_eq_y : y % 27 = (zr_r_y.val : Int) % 27 := by
    change y % 27 = ((y % 27).toNat : Int) % 27
    rw [Int.toNat_of_nonneg zr_lo_y, Int.emod_emod]
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 27), (((2 : Int) * ((zr_r_x.val : Int) ^ 3)) + ((5 : Int) * ((zr_r_y.val : Int) ^ 3))) % 27 ≠ (18 : Int) % 27 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (2 : Int) % 27 = (2 : Int) % 27 from rfl) (ZetaReplay.Modular.pow zr_eq_x 3)) (ZetaReplay.Modular.mul (show (5 : Int) % 27 = (5 : Int) % 27 from rfl) (ZetaReplay.Modular.pow zr_eq_y 3))).symm.trans ((congrArg (fun t : Int => t % 27) zr_claim).trans (show (18 : Int) % 27 = (18 : Int) % 27 from rfl)))

#print axioms case_2_5_3_18_modular

theorem case_2_5_3_104_modular (x y : ℤ) : 2 * x ^ 3 + 5 * y ^ 3 ≠ 104 := by
  intro zr_claim
  have zr_lo_x : 0 ≤ x % 7 := Int.emod_nonneg _ (by decide)
  have zr_hi_x : x % 7 < 7 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_x : Fin 7 := ⟨(x % 7).toNat, by omega⟩
  have zr_eq_x : x % 7 = (zr_r_x.val : Int) % 7 := by
    change x % 7 = ((x % 7).toNat : Int) % 7
    rw [Int.toNat_of_nonneg zr_lo_x, Int.emod_emod]
  have zr_lo_y : 0 ≤ y % 7 := Int.emod_nonneg _ (by decide)
  have zr_hi_y : y % 7 < 7 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_y : Fin 7 := ⟨(y % 7).toNat, by omega⟩
  have zr_eq_y : y % 7 = (zr_r_y.val : Int) % 7 := by
    change y % 7 = ((y % 7).toNat : Int) % 7
    rw [Int.toNat_of_nonneg zr_lo_y, Int.emod_emod]
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 7), (((2 : Int) * ((zr_r_x.val : Int) ^ 3)) + ((5 : Int) * ((zr_r_y.val : Int) ^ 3))) % 7 ≠ (104 : Int) % 7 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (2 : Int) % 7 = (2 : Int) % 7 from rfl) (ZetaReplay.Modular.pow zr_eq_x 3)) (ZetaReplay.Modular.mul (show (5 : Int) % 7 = (5 : Int) % 7 from rfl) (ZetaReplay.Modular.pow zr_eq_y 3))).symm.trans ((congrArg (fun t : Int => t % 7) zr_claim).trans (show (104 : Int) % 7 = (104 : Int) % 7 from rfl)))

#print axioms case_2_5_3_104_modular

theorem case_2_5_3_115_refutation : ¬ (∀ x y : ℤ, 2 * x ^ 3 + 5 * y ^ 3 ≠ 115) := by
  intro h
  exact h (5) (-3) (by decide)

#print axioms case_2_5_3_115_refutation

theorem case_2_5_3_37_modular (x y : ℤ) : 2 * x ^ 3 + 5 * y ^ 3 ≠ 37 := by
  intro zr_claim
  have zr_lo_x : 0 ≤ x % 9 := Int.emod_nonneg _ (by decide)
  have zr_hi_x : x % 9 < 9 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_x : Fin 9 := ⟨(x % 9).toNat, by omega⟩
  have zr_eq_x : x % 9 = (zr_r_x.val : Int) % 9 := by
    change x % 9 = ((x % 9).toNat : Int) % 9
    rw [Int.toNat_of_nonneg zr_lo_x, Int.emod_emod]
  have zr_lo_y : 0 ≤ y % 9 := Int.emod_nonneg _ (by decide)
  have zr_hi_y : y % 9 < 9 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_y : Fin 9 := ⟨(y % 9).toNat, by omega⟩
  have zr_eq_y : y % 9 = (zr_r_y.val : Int) % 9 := by
    change y % 9 = ((y % 9).toNat : Int) % 9
    rw [Int.toNat_of_nonneg zr_lo_y, Int.emod_emod]
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 9), (((2 : Int) * ((zr_r_x.val : Int) ^ 3)) + ((5 : Int) * ((zr_r_y.val : Int) ^ 3))) % 9 ≠ (37 : Int) % 9 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (2 : Int) % 9 = (2 : Int) % 9 from rfl) (ZetaReplay.Modular.pow zr_eq_x 3)) (ZetaReplay.Modular.mul (show (5 : Int) % 9 = (5 : Int) % 9 from rfl) (ZetaReplay.Modular.pow zr_eq_y 3))).symm.trans ((congrArg (fun t : Int => t % 9) zr_claim).trans (show (37 : Int) % 9 = (37 : Int) % 9 from rfl)))

#print axioms case_2_5_3_37_modular

theorem case_2_5_3_63_modular (x y : ℤ) : 2 * x ^ 3 + 5 * y ^ 3 ≠ 63 := by
  intro zr_claim
  have zr_lo_x : 0 ≤ x % 27 := Int.emod_nonneg _ (by decide)
  have zr_hi_x : x % 27 < 27 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_x : Fin 27 := ⟨(x % 27).toNat, by omega⟩
  have zr_eq_x : x % 27 = (zr_r_x.val : Int) % 27 := by
    change x % 27 = ((x % 27).toNat : Int) % 27
    rw [Int.toNat_of_nonneg zr_lo_x, Int.emod_emod]
  have zr_lo_y : 0 ≤ y % 27 := Int.emod_nonneg _ (by decide)
  have zr_hi_y : y % 27 < 27 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_y : Fin 27 := ⟨(y % 27).toNat, by omega⟩
  have zr_eq_y : y % 27 = (zr_r_y.val : Int) % 27 := by
    change y % 27 = ((y % 27).toNat : Int) % 27
    rw [Int.toNat_of_nonneg zr_lo_y, Int.emod_emod]
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 27), (((2 : Int) * ((zr_r_x.val : Int) ^ 3)) + ((5 : Int) * ((zr_r_y.val : Int) ^ 3))) % 27 ≠ (63 : Int) % 27 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (2 : Int) % 27 = (2 : Int) % 27 from rfl) (ZetaReplay.Modular.pow zr_eq_x 3)) (ZetaReplay.Modular.mul (show (5 : Int) % 27 = (5 : Int) % 27 from rfl) (ZetaReplay.Modular.pow zr_eq_y 3))).symm.trans ((congrArg (fun t : Int => t % 27) zr_claim).trans (show (63 : Int) % 27 = (63 : Int) % 27 from rfl)))

#print axioms case_2_5_3_63_modular

theorem case_2_5_3_112_refutation : ¬ (∀ x y : ℤ, 2 * x ^ 3 + 5 * y ^ 3 ≠ 112) := by
  intro h
  exact h (6) (-4) (by decide)

#print axioms case_2_5_3_112_refutation

theorem case_2_5_3_120_modular (x y : ℤ) : 2 * x ^ 3 + 5 * y ^ 3 ≠ 120 := by
  intro zr_claim
  have zr_lo_x : 0 ≤ x % 7 := Int.emod_nonneg _ (by decide)
  have zr_hi_x : x % 7 < 7 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_x : Fin 7 := ⟨(x % 7).toNat, by omega⟩
  have zr_eq_x : x % 7 = (zr_r_x.val : Int) % 7 := by
    change x % 7 = ((x % 7).toNat : Int) % 7
    rw [Int.toNat_of_nonneg zr_lo_x, Int.emod_emod]
  have zr_lo_y : 0 ≤ y % 7 := Int.emod_nonneg _ (by decide)
  have zr_hi_y : y % 7 < 7 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_y : Fin 7 := ⟨(y % 7).toNat, by omega⟩
  have zr_eq_y : y % 7 = (zr_r_y.val : Int) % 7 := by
    change y % 7 = ((y % 7).toNat : Int) % 7
    rw [Int.toNat_of_nonneg zr_lo_y, Int.emod_emod]
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 7), (((2 : Int) * ((zr_r_x.val : Int) ^ 3)) + ((5 : Int) * ((zr_r_y.val : Int) ^ 3))) % 7 ≠ (120 : Int) % 7 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (2 : Int) % 7 = (2 : Int) % 7 from rfl) (ZetaReplay.Modular.pow zr_eq_x 3)) (ZetaReplay.Modular.mul (show (5 : Int) % 7 = (5 : Int) % 7 from rfl) (ZetaReplay.Modular.pow zr_eq_y 3))).symm.trans ((congrArg (fun t : Int => t % 7) zr_claim).trans (show (120 : Int) % 7 = (120 : Int) % 7 from rfl)))

#print axioms case_2_5_3_120_modular
