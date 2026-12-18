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

theorem case_1_2_3_119_wide_modulus (x y : ℤ) : 1 * x ^ 3 + 2 * y ^ 3 ≠ 119 := by
  intro zr_claim
  have zr_lo_x : 0 ≤ x % 49 := Int.emod_nonneg _ (by decide)
  have zr_hi_x : x % 49 < 49 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_x : Fin 49 := ⟨(x % 49).toNat, by omega⟩
  have zr_eq_x : x % 49 = (zr_r_x.val : Int) % 49 := by
    change x % 49 = ((x % 49).toNat : Int) % 49
    rw [Int.toNat_of_nonneg zr_lo_x, Int.emod_emod]
  have zr_lo_y : 0 ≤ y % 49 := Int.emod_nonneg _ (by decide)
  have zr_hi_y : y % 49 < 49 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_y : Fin 49 := ⟨(y % 49).toNat, by omega⟩
  have zr_eq_y : y % 49 = (zr_r_y.val : Int) % 49 := by
    change y % 49 = ((y % 49).toNat : Int) % 49
    rw [Int.toNat_of_nonneg zr_lo_y, Int.emod_emod]
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 49), (((1 : Int) * ((zr_r_x.val : Int) ^ 3)) + ((2 : Int) * ((zr_r_y.val : Int) ^ 3))) % 49 ≠ (119 : Int) % 49 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (1 : Int) % 49 = (1 : Int) % 49 from rfl) (ZetaReplay.Modular.pow zr_eq_x 3)) (ZetaReplay.Modular.mul (show (2 : Int) % 49 = (2 : Int) % 49 from rfl) (ZetaReplay.Modular.pow zr_eq_y 3))).symm.trans ((congrArg (fun t : Int => t % 49) zr_claim).trans (show (119 : Int) % 49 = (119 : Int) % 49 from rfl)))

#print axioms case_1_2_3_119_wide_modulus

theorem case_1_2_3_56_wide_modulus (x y : ℤ) : 1 * x ^ 3 + 2 * y ^ 3 ≠ 56 := by
  intro zr_claim
  have zr_lo_x : 0 ≤ x % 49 := Int.emod_nonneg _ (by decide)
  have zr_hi_x : x % 49 < 49 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_x : Fin 49 := ⟨(x % 49).toNat, by omega⟩
  have zr_eq_x : x % 49 = (zr_r_x.val : Int) % 49 := by
    change x % 49 = ((x % 49).toNat : Int) % 49
    rw [Int.toNat_of_nonneg zr_lo_x, Int.emod_emod]
  have zr_lo_y : 0 ≤ y % 49 := Int.emod_nonneg _ (by decide)
  have zr_hi_y : y % 49 < 49 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_y : Fin 49 := ⟨(y % 49).toNat, by omega⟩
  have zr_eq_y : y % 49 = (zr_r_y.val : Int) % 49 := by
    change y % 49 = ((y % 49).toNat : Int) % 49
    rw [Int.toNat_of_nonneg zr_lo_y, Int.emod_emod]
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 49), (((1 : Int) * ((zr_r_x.val : Int) ^ 3)) + ((2 : Int) * ((zr_r_y.val : Int) ^ 3))) % 49 ≠ (56 : Int) % 49 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (1 : Int) % 49 = (1 : Int) % 49 from rfl) (ZetaReplay.Modular.pow zr_eq_x 3)) (ZetaReplay.Modular.mul (show (2 : Int) % 49 = (2 : Int) % 49 from rfl) (ZetaReplay.Modular.pow zr_eq_y 3))).symm.trans ((congrArg (fun t : Int => t % 49) zr_claim).trans (show (56 : Int) % 49 = (56 : Int) % 49 from rfl)))

#print axioms case_1_2_3_56_wide_modulus

theorem case_2_5_3_96_wide_modulus (x y : ℤ) : 2 * x ^ 3 + 5 * y ^ 3 ≠ 96 := by
  intro zr_claim
  have zr_lo_x : 0 ≤ x % 64 := Int.emod_nonneg _ (by decide)
  have zr_hi_x : x % 64 < 64 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_x : Fin 64 := ⟨(x % 64).toNat, by omega⟩
  have zr_eq_x : x % 64 = (zr_r_x.val : Int) % 64 := by
    change x % 64 = ((x % 64).toNat : Int) % 64
    rw [Int.toNat_of_nonneg zr_lo_x, Int.emod_emod]
  have zr_lo_y : 0 ≤ y % 64 := Int.emod_nonneg _ (by decide)
  have zr_hi_y : y % 64 < 64 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_y : Fin 64 := ⟨(y % 64).toNat, by omega⟩
  have zr_eq_y : y % 64 = (zr_r_y.val : Int) % 64 := by
    change y % 64 = ((y % 64).toNat : Int) % 64
    rw [Int.toNat_of_nonneg zr_lo_y, Int.emod_emod]
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 64), (((2 : Int) * ((zr_r_x.val : Int) ^ 3)) + ((5 : Int) * ((zr_r_y.val : Int) ^ 3))) % 64 ≠ (96 : Int) % 64 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (2 : Int) % 64 = (2 : Int) % 64 from rfl) (ZetaReplay.Modular.pow zr_eq_x 3)) (ZetaReplay.Modular.mul (show (5 : Int) % 64 = (5 : Int) % 64 from rfl) (ZetaReplay.Modular.pow zr_eq_y 3))).symm.trans ((congrArg (fun t : Int => t % 64) zr_claim).trans (show (96 : Int) % 64 = (96 : Int) % 64 from rfl)))

#print axioms case_2_5_3_96_wide_modulus
