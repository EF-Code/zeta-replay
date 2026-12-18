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

theorem case_mixed_2_p1_3_371_wide (x y : ℤ) : 2 * x ^ 2 + 1 * x * y + 3 * y ^ 2 ≠ 371 := by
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
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 49), ((((2 : Int) * ((zr_r_x.val : Int) ^ 2)) + (((1 : Int) * (zr_r_x.val : Int)) * (zr_r_y.val : Int))) + ((3 : Int) * ((zr_r_y.val : Int) ^ 2))) % 49 ≠ (371 : Int) % 49 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (2 : Int) % 49 = (2 : Int) % 49 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (ZetaReplay.Modular.mul (show (1 : Int) % 49 = (1 : Int) % 49 from rfl) zr_eq_x) zr_eq_y)) (ZetaReplay.Modular.mul (show (3 : Int) % 49 = (3 : Int) % 49 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 49) zr_claim).trans (show (371 : Int) % 49 = (371 : Int) % 49 from rfl)))

#print axioms case_mixed_2_p1_3_371_wide


theorem case_mixed_3_m5_7_443_wide (x y : ℤ) : 3 * x ^ 2 - 5 * x * y + 7 * y ^ 2 ≠ 443 := by
  intro zr_claim
  have zr_lo_x : 0 ≤ x % 59 := Int.emod_nonneg _ (by decide)
  have zr_hi_x : x % 59 < 59 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_x : Fin 59 := ⟨(x % 59).toNat, by omega⟩
  have zr_eq_x : x % 59 = (zr_r_x.val : Int) % 59 := by
    change x % 59 = ((x % 59).toNat : Int) % 59
    rw [Int.toNat_of_nonneg zr_lo_x, Int.emod_emod]
  have zr_lo_y : 0 ≤ y % 59 := Int.emod_nonneg _ (by decide)
  have zr_hi_y : y % 59 < 59 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_y : Fin 59 := ⟨(y % 59).toNat, by omega⟩
  have zr_eq_y : y % 59 = (zr_r_y.val : Int) % 59 := by
    change y % 59 = ((y % 59).toNat : Int) % 59
    rw [Int.toNat_of_nonneg zr_lo_y, Int.emod_emod]
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 59), ((((3 : Int) * ((zr_r_x.val : Int) ^ 2)) - (((5 : Int) * (zr_r_x.val : Int)) * (zr_r_y.val : Int))) + ((7 : Int) * ((zr_r_y.val : Int) ^ 2))) % 59 ≠ (443 : Int) % 59 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.sub (ZetaReplay.Modular.mul (show (3 : Int) % 59 = (3 : Int) % 59 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (ZetaReplay.Modular.mul (show (5 : Int) % 59 = (5 : Int) % 59 from rfl) zr_eq_x) zr_eq_y)) (ZetaReplay.Modular.mul (show (7 : Int) % 59 = (7 : Int) % 59 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 59) zr_claim).trans (show (443 : Int) % 59 = (443 : Int) % 59 from rfl)))

#print axioms case_mixed_3_m5_7_443_wide


theorem case_mixed_3_m5_7_351_wide (x y : ℤ) : 3 * x ^ 2 - 5 * x * y + 7 * y ^ 2 ≠ 351 := by
  intro zr_claim
  have zr_lo_x : 0 ≤ x % 59 := Int.emod_nonneg _ (by decide)
  have zr_hi_x : x % 59 < 59 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_x : Fin 59 := ⟨(x % 59).toNat, by omega⟩
  have zr_eq_x : x % 59 = (zr_r_x.val : Int) % 59 := by
    change x % 59 = ((x % 59).toNat : Int) % 59
    rw [Int.toNat_of_nonneg zr_lo_x, Int.emod_emod]
  have zr_lo_y : 0 ≤ y % 59 := Int.emod_nonneg _ (by decide)
  have zr_hi_y : y % 59 < 59 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_y : Fin 59 := ⟨(y % 59).toNat, by omega⟩
  have zr_eq_y : y % 59 = (zr_r_y.val : Int) % 59 := by
    change y % 59 = ((y % 59).toNat : Int) % 59
    rw [Int.toNat_of_nonneg zr_lo_y, Int.emod_emod]
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 59), ((((3 : Int) * ((zr_r_x.val : Int) ^ 2)) - (((5 : Int) * (zr_r_x.val : Int)) * (zr_r_y.val : Int))) + ((7 : Int) * ((zr_r_y.val : Int) ^ 2))) % 59 ≠ (351 : Int) % 59 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.sub (ZetaReplay.Modular.mul (show (3 : Int) % 59 = (3 : Int) % 59 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (ZetaReplay.Modular.mul (show (5 : Int) % 59 = (5 : Int) % 59 from rfl) zr_eq_x) zr_eq_y)) (ZetaReplay.Modular.mul (show (7 : Int) % 59 = (7 : Int) % 59 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 59) zr_claim).trans (show (351 : Int) % 59 = (351 : Int) % 59 from rfl)))

#print axioms case_mixed_3_m5_7_351_wide


theorem case_mixed_3_m5_7_460_wide (x y : ℤ) : 3 * x ^ 2 - 5 * x * y + 7 * y ^ 2 ≠ 460 := by
  intro zr_claim
  have zr_lo_x : 0 ≤ x % 59 := Int.emod_nonneg _ (by decide)
  have zr_hi_x : x % 59 < 59 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_x : Fin 59 := ⟨(x % 59).toNat, by omega⟩
  have zr_eq_x : x % 59 = (zr_r_x.val : Int) % 59 := by
    change x % 59 = ((x % 59).toNat : Int) % 59
    rw [Int.toNat_of_nonneg zr_lo_x, Int.emod_emod]
  have zr_lo_y : 0 ≤ y % 59 := Int.emod_nonneg _ (by decide)
  have zr_hi_y : y % 59 < 59 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_y : Fin 59 := ⟨(y % 59).toNat, by omega⟩
  have zr_eq_y : y % 59 = (zr_r_y.val : Int) % 59 := by
    change y % 59 = ((y % 59).toNat : Int) % 59
    rw [Int.toNat_of_nonneg zr_lo_y, Int.emod_emod]
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 59), ((((3 : Int) * ((zr_r_x.val : Int) ^ 2)) - (((5 : Int) * (zr_r_x.val : Int)) * (zr_r_y.val : Int))) + ((7 : Int) * ((zr_r_y.val : Int) ^ 2))) % 59 ≠ (460 : Int) % 59 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.sub (ZetaReplay.Modular.mul (show (3 : Int) % 59 = (3 : Int) % 59 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (ZetaReplay.Modular.mul (show (5 : Int) % 59 = (5 : Int) % 59 from rfl) zr_eq_x) zr_eq_y)) (ZetaReplay.Modular.mul (show (7 : Int) % 59 = (7 : Int) % 59 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 59) zr_claim).trans (show (460 : Int) % 59 = (460 : Int) % 59 from rfl)))

#print axioms case_mixed_3_m5_7_460_wide


theorem case_mixed_3_m5_7_437_wide (x y : ℤ) : 3 * x ^ 2 - 5 * x * y + 7 * y ^ 2 ≠ 437 := by
  intro zr_claim
  have zr_lo_x : 0 ≤ x % 59 := Int.emod_nonneg _ (by decide)
  have zr_hi_x : x % 59 < 59 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_x : Fin 59 := ⟨(x % 59).toNat, by omega⟩
  have zr_eq_x : x % 59 = (zr_r_x.val : Int) % 59 := by
    change x % 59 = ((x % 59).toNat : Int) % 59
    rw [Int.toNat_of_nonneg zr_lo_x, Int.emod_emod]
  have zr_lo_y : 0 ≤ y % 59 := Int.emod_nonneg _ (by decide)
  have zr_hi_y : y % 59 < 59 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_y : Fin 59 := ⟨(y % 59).toNat, by omega⟩
  have zr_eq_y : y % 59 = (zr_r_y.val : Int) % 59 := by
    change y % 59 = ((y % 59).toNat : Int) % 59
    rw [Int.toNat_of_nonneg zr_lo_y, Int.emod_emod]
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 59), ((((3 : Int) * ((zr_r_x.val : Int) ^ 2)) - (((5 : Int) * (zr_r_x.val : Int)) * (zr_r_y.val : Int))) + ((7 : Int) * ((zr_r_y.val : Int) ^ 2))) % 59 ≠ (437 : Int) % 59 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.sub (ZetaReplay.Modular.mul (show (3 : Int) % 59 = (3 : Int) % 59 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (ZetaReplay.Modular.mul (show (5 : Int) % 59 = (5 : Int) % 59 from rfl) zr_eq_x) zr_eq_y)) (ZetaReplay.Modular.mul (show (7 : Int) % 59 = (7 : Int) % 59 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 59) zr_claim).trans (show (437 : Int) % 59 = (437 : Int) % 59 from rfl)))

#print axioms case_mixed_3_m5_7_437_wide


theorem case_mixed_3_m5_7_341_wide (x y : ℤ) : 3 * x ^ 2 - 5 * x * y + 7 * y ^ 2 ≠ 341 := by
  intro zr_claim
  have zr_lo_x : 0 ≤ x % 121 := Int.emod_nonneg _ (by decide)
  have zr_hi_x : x % 121 < 121 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_x : Fin 121 := ⟨(x % 121).toNat, by omega⟩
  have zr_eq_x : x % 121 = (zr_r_x.val : Int) % 121 := by
    change x % 121 = ((x % 121).toNat : Int) % 121
    rw [Int.toNat_of_nonneg zr_lo_x, Int.emod_emod]
  have zr_lo_y : 0 ≤ y % 121 := Int.emod_nonneg _ (by decide)
  have zr_hi_y : y % 121 < 121 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_y : Fin 121 := ⟨(y % 121).toNat, by omega⟩
  have zr_eq_y : y % 121 = (zr_r_y.val : Int) % 121 := by
    change y % 121 = ((y % 121).toNat : Int) % 121
    rw [Int.toNat_of_nonneg zr_lo_y, Int.emod_emod]
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 121), ((((3 : Int) * ((zr_r_x.val : Int) ^ 2)) - (((5 : Int) * (zr_r_x.val : Int)) * (zr_r_y.val : Int))) + ((7 : Int) * ((zr_r_y.val : Int) ^ 2))) % 121 ≠ (341 : Int) % 121 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.sub (ZetaReplay.Modular.mul (show (3 : Int) % 121 = (3 : Int) % 121 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (ZetaReplay.Modular.mul (show (5 : Int) % 121 = (5 : Int) % 121 from rfl) zr_eq_x) zr_eq_y)) (ZetaReplay.Modular.mul (show (7 : Int) % 121 = (7 : Int) % 121 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 121) zr_claim).trans (show (341 : Int) % 121 = (341 : Int) % 121 from rfl)))

#print axioms case_mixed_3_m5_7_341_wide


theorem case_mixed_3_m5_7_445_wide (x y : ℤ) : 3 * x ^ 2 - 5 * x * y + 7 * y ^ 2 ≠ 445 := by
  intro zr_claim
  have zr_lo_x : 0 ≤ x % 59 := Int.emod_nonneg _ (by decide)
  have zr_hi_x : x % 59 < 59 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_x : Fin 59 := ⟨(x % 59).toNat, by omega⟩
  have zr_eq_x : x % 59 = (zr_r_x.val : Int) % 59 := by
    change x % 59 = ((x % 59).toNat : Int) % 59
    rw [Int.toNat_of_nonneg zr_lo_x, Int.emod_emod]
  have zr_lo_y : 0 ≤ y % 59 := Int.emod_nonneg _ (by decide)
  have zr_hi_y : y % 59 < 59 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_y : Fin 59 := ⟨(y % 59).toNat, by omega⟩
  have zr_eq_y : y % 59 = (zr_r_y.val : Int) % 59 := by
    change y % 59 = ((y % 59).toNat : Int) % 59
    rw [Int.toNat_of_nonneg zr_lo_y, Int.emod_emod]
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 59), ((((3 : Int) * ((zr_r_x.val : Int) ^ 2)) - (((5 : Int) * (zr_r_x.val : Int)) * (zr_r_y.val : Int))) + ((7 : Int) * ((zr_r_y.val : Int) ^ 2))) % 59 ≠ (445 : Int) % 59 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.sub (ZetaReplay.Modular.mul (show (3 : Int) % 59 = (3 : Int) % 59 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (ZetaReplay.Modular.mul (show (5 : Int) % 59 = (5 : Int) % 59 from rfl) zr_eq_x) zr_eq_y)) (ZetaReplay.Modular.mul (show (7 : Int) % 59 = (7 : Int) % 59 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 59) zr_claim).trans (show (445 : Int) % 59 = (445 : Int) % 59 from rfl)))

#print axioms case_mixed_3_m5_7_445_wide


theorem case_mixed_3_m5_7_337_wide (x y : ℤ) : 3 * x ^ 2 - 5 * x * y + 7 * y ^ 2 ≠ 337 := by
  intro zr_claim
  have zr_lo_x : 0 ≤ x % 59 := Int.emod_nonneg _ (by decide)
  have zr_hi_x : x % 59 < 59 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_x : Fin 59 := ⟨(x % 59).toNat, by omega⟩
  have zr_eq_x : x % 59 = (zr_r_x.val : Int) % 59 := by
    change x % 59 = ((x % 59).toNat : Int) % 59
    rw [Int.toNat_of_nonneg zr_lo_x, Int.emod_emod]
  have zr_lo_y : 0 ≤ y % 59 := Int.emod_nonneg _ (by decide)
  have zr_hi_y : y % 59 < 59 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_y : Fin 59 := ⟨(y % 59).toNat, by omega⟩
  have zr_eq_y : y % 59 = (zr_r_y.val : Int) % 59 := by
    change y % 59 = ((y % 59).toNat : Int) % 59
    rw [Int.toNat_of_nonneg zr_lo_y, Int.emod_emod]
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 59), ((((3 : Int) * ((zr_r_x.val : Int) ^ 2)) - (((5 : Int) * (zr_r_x.val : Int)) * (zr_r_y.val : Int))) + ((7 : Int) * ((zr_r_y.val : Int) ^ 2))) % 59 ≠ (337 : Int) % 59 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.sub (ZetaReplay.Modular.mul (show (3 : Int) % 59 = (3 : Int) % 59 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (ZetaReplay.Modular.mul (show (5 : Int) % 59 = (5 : Int) % 59 from rfl) zr_eq_x) zr_eq_y)) (ZetaReplay.Modular.mul (show (7 : Int) % 59 = (7 : Int) % 59 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 59) zr_claim).trans (show (337 : Int) % 59 = (337 : Int) % 59 from rfl)))

#print axioms case_mixed_3_m5_7_337_wide


theorem case_mixed_3_m5_7_473_wide (x y : ℤ) : 3 * x ^ 2 - 5 * x * y + 7 * y ^ 2 ≠ 473 := by
  intro zr_claim
  have zr_lo_x : 0 ≤ x % 121 := Int.emod_nonneg _ (by decide)
  have zr_hi_x : x % 121 < 121 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_x : Fin 121 := ⟨(x % 121).toNat, by omega⟩
  have zr_eq_x : x % 121 = (zr_r_x.val : Int) % 121 := by
    change x % 121 = ((x % 121).toNat : Int) % 121
    rw [Int.toNat_of_nonneg zr_lo_x, Int.emod_emod]
  have zr_lo_y : 0 ≤ y % 121 := Int.emod_nonneg _ (by decide)
  have zr_hi_y : y % 121 < 121 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_y : Fin 121 := ⟨(y % 121).toNat, by omega⟩
  have zr_eq_y : y % 121 = (zr_r_y.val : Int) % 121 := by
    change y % 121 = ((y % 121).toNat : Int) % 121
    rw [Int.toNat_of_nonneg zr_lo_y, Int.emod_emod]
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 121), ((((3 : Int) * ((zr_r_x.val : Int) ^ 2)) - (((5 : Int) * (zr_r_x.val : Int)) * (zr_r_y.val : Int))) + ((7 : Int) * ((zr_r_y.val : Int) ^ 2))) % 121 ≠ (473 : Int) % 121 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.sub (ZetaReplay.Modular.mul (show (3 : Int) % 121 = (3 : Int) % 121 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (ZetaReplay.Modular.mul (show (5 : Int) % 121 = (5 : Int) % 121 from rfl) zr_eq_x) zr_eq_y)) (ZetaReplay.Modular.mul (show (7 : Int) % 121 = (7 : Int) % 121 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 121) zr_claim).trans (show (473 : Int) % 121 = (473 : Int) % 121 from rfl)))

#print axioms case_mixed_3_m5_7_473_wide
