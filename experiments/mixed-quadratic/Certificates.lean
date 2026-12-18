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

theorem zr_box_bound (z k : Int) (hk : 0 ≤ k) (h : z^2 < k^2) : -k ≤ z ∧ z ≤ k := by
  constructor
  · apply Classical.byContradiction
    intro hn
    have hp : 0 ≤ (z+k)*(z-k) := Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    have hid : z^2 = (z+k)*(z-k)+k^2 := by grind
    omega
  · apply Classical.byContradiction
    intro hn
    have hp : 0 ≤ (z+k)*(z-k) := Int.mul_nonneg (by omega) (by omega)
    have hid : z^2 = (z+k)*(z-k)+k^2 := by grind
    omega

theorem case_mixed_2_p1_3_347_box (x y : ℤ) : 2 * x ^ 2 + 1 * x * y + 3 * y ^ 2 ≠ 347 := by
  intro h
  have hxid : 23 * x^2 + (2*3*y+(1)*x)^2 = 4*3 * (2 * x ^ 2 + 1 * x * y + 3 * y ^ 2) := by grind
  have hyid : 23 * y^2 + (2*2*x+(1)*y)^2 = 4*2 * (2 * x ^ 2 + 1 * x * y + 3 * y ^ 2) := by grind
  have hnx := Int.sq_nonneg (2*3*y+(1)*x)
  have hny := Int.sq_nonneg (2*2*x+(1)*y)
  rw [h] at hxid hyid
  have hx := zr_box_bound x 14 (by decide) (by omega)
  have hy := zr_box_bound y 11 (by decide) (by omega)
  let i : Fin 29 := ⟨(x+14).toNat, by omega⟩
  let j : Fin 23 := ⟨(y+11).toNat, by omega⟩
  have hi : (i.val : Int) - 14 = x := by dsimp [i]; omega
  have hj : (j.val : Int) - 11 = y := by dsimp [j]; omega
  have ht : ∀ (i : Fin 29) (j : Fin 23), 2 * ((i.val : Int)-14) ^ 2 + 1 * ((i.val : Int)-14) * ((j.val : Int)-11) + 3 * ((j.val : Int)-11) ^ 2 ≠ 347 := by decide +kernel
  exact ht i j (by rw [hi,hj]; exact h)

#print axioms case_mixed_2_p1_3_347_box


theorem case_mixed_2_p1_3_330_modular (x y : ℤ) : 2 * x ^ 2 + 1 * x * y + 3 * y ^ 2 ≠ 330 := by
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
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 25), ((((2 : Int) * ((zr_r_x.val : Int) ^ 2)) + (((1 : Int) * (zr_r_x.val : Int)) * (zr_r_y.val : Int))) + ((3 : Int) * ((zr_r_y.val : Int) ^ 2))) % 25 ≠ (330 : Int) % 25 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (2 : Int) % 25 = (2 : Int) % 25 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (ZetaReplay.Modular.mul (show (1 : Int) % 25 = (1 : Int) % 25 from rfl) zr_eq_x) zr_eq_y)) (ZetaReplay.Modular.mul (show (3 : Int) % 25 = (3 : Int) % 25 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 25) zr_claim).trans (show (330 : Int) % 25 = (330 : Int) % 25 from rfl)))

#print axioms case_mixed_2_p1_3_330_modular


theorem case_mixed_2_p1_3_388_modular (x y : ℤ) : 2 * x ^ 2 + 1 * x * y + 3 * y ^ 2 ≠ 388 := by
  intro zr_claim
  have zr_lo_x : 0 ≤ x % 23 := Int.emod_nonneg _ (by decide)
  have zr_hi_x : x % 23 < 23 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_x : Fin 23 := ⟨(x % 23).toNat, by omega⟩
  have zr_eq_x : x % 23 = (zr_r_x.val : Int) % 23 := by
    change x % 23 = ((x % 23).toNat : Int) % 23
    rw [Int.toNat_of_nonneg zr_lo_x, Int.emod_emod]
  have zr_lo_y : 0 ≤ y % 23 := Int.emod_nonneg _ (by decide)
  have zr_hi_y : y % 23 < 23 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_y : Fin 23 := ⟨(y % 23).toNat, by omega⟩
  have zr_eq_y : y % 23 = (zr_r_y.val : Int) % 23 := by
    change y % 23 = ((y % 23).toNat : Int) % 23
    rw [Int.toNat_of_nonneg zr_lo_y, Int.emod_emod]
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 23), ((((2 : Int) * ((zr_r_x.val : Int) ^ 2)) + (((1 : Int) * (zr_r_x.val : Int)) * (zr_r_y.val : Int))) + ((3 : Int) * ((zr_r_y.val : Int) ^ 2))) % 23 ≠ (388 : Int) % 23 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (2 : Int) % 23 = (2 : Int) % 23 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (ZetaReplay.Modular.mul (show (1 : Int) % 23 = (1 : Int) % 23 from rfl) zr_eq_x) zr_eq_y)) (ZetaReplay.Modular.mul (show (3 : Int) % 23 = (3 : Int) % 23 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 23) zr_claim).trans (show (388 : Int) % 23 = (388 : Int) % 23 from rfl)))

#print axioms case_mixed_2_p1_3_388_modular


theorem case_mixed_2_p1_3_371_box (x y : ℤ) : 2 * x ^ 2 + 1 * x * y + 3 * y ^ 2 ≠ 371 := by
  intro h
  have hxid : 23 * x^2 + (2*3*y+(1)*x)^2 = 4*3 * (2 * x ^ 2 + 1 * x * y + 3 * y ^ 2) := by grind
  have hyid : 23 * y^2 + (2*2*x+(1)*y)^2 = 4*2 * (2 * x ^ 2 + 1 * x * y + 3 * y ^ 2) := by grind
  have hnx := Int.sq_nonneg (2*3*y+(1)*x)
  have hny := Int.sq_nonneg (2*2*x+(1)*y)
  rw [h] at hxid hyid
  have hx := zr_box_bound x 14 (by decide) (by omega)
  have hy := zr_box_bound y 12 (by decide) (by omega)
  let i : Fin 29 := ⟨(x+14).toNat, by omega⟩
  let j : Fin 25 := ⟨(y+12).toNat, by omega⟩
  have hi : (i.val : Int) - 14 = x := by dsimp [i]; omega
  have hj : (j.val : Int) - 12 = y := by dsimp [j]; omega
  have ht : ∀ (i : Fin 29) (j : Fin 25), 2 * ((i.val : Int)-14) ^ 2 + 1 * ((i.val : Int)-14) * ((j.val : Int)-12) + 3 * ((j.val : Int)-12) ^ 2 ≠ 371 := by decide +kernel
  exact ht i j (by rw [hi,hj]; exact h)

#print axioms case_mixed_2_p1_3_371_box


theorem case_mixed_2_p1_3_420_modular (x y : ℤ) : 2 * x ^ 2 + 1 * x * y + 3 * y ^ 2 ≠ 420 := by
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
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 25), ((((2 : Int) * ((zr_r_x.val : Int) ^ 2)) + (((1 : Int) * (zr_r_x.val : Int)) * (zr_r_y.val : Int))) + ((3 : Int) * ((zr_r_y.val : Int) ^ 2))) % 25 ≠ (420 : Int) % 25 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (2 : Int) % 25 = (2 : Int) % 25 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (ZetaReplay.Modular.mul (show (1 : Int) % 25 = (1 : Int) % 25 from rfl) zr_eq_x) zr_eq_y)) (ZetaReplay.Modular.mul (show (3 : Int) % 25 = (3 : Int) % 25 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 25) zr_claim).trans (show (420 : Int) % 25 = (420 : Int) % 25 from rfl)))

#print axioms case_mixed_2_p1_3_420_modular


theorem case_mixed_2_p1_3_342_modular (x y : ℤ) : 2 * x ^ 2 + 1 * x * y + 3 * y ^ 2 ≠ 342 := by
  intro zr_claim
  have zr_lo_x : 0 ≤ x % 23 := Int.emod_nonneg _ (by decide)
  have zr_hi_x : x % 23 < 23 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_x : Fin 23 := ⟨(x % 23).toNat, by omega⟩
  have zr_eq_x : x % 23 = (zr_r_x.val : Int) % 23 := by
    change x % 23 = ((x % 23).toNat : Int) % 23
    rw [Int.toNat_of_nonneg zr_lo_x, Int.emod_emod]
  have zr_lo_y : 0 ≤ y % 23 := Int.emod_nonneg _ (by decide)
  have zr_hi_y : y % 23 < 23 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_y : Fin 23 := ⟨(y % 23).toNat, by omega⟩
  have zr_eq_y : y % 23 = (zr_r_y.val : Int) % 23 := by
    change y % 23 = ((y % 23).toNat : Int) % 23
    rw [Int.toNat_of_nonneg zr_lo_y, Int.emod_emod]
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 23), ((((2 : Int) * ((zr_r_x.val : Int) ^ 2)) + (((1 : Int) * (zr_r_x.val : Int)) * (zr_r_y.val : Int))) + ((3 : Int) * ((zr_r_y.val : Int) ^ 2))) % 23 ≠ (342 : Int) % 23 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (2 : Int) % 23 = (2 : Int) % 23 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (ZetaReplay.Modular.mul (show (1 : Int) % 23 = (1 : Int) % 23 from rfl) zr_eq_x) zr_eq_y)) (ZetaReplay.Modular.mul (show (3 : Int) % 23 = (3 : Int) % 23 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 23) zr_claim).trans (show (342 : Int) % 23 = (342 : Int) % 23 from rfl)))

#print axioms case_mixed_2_p1_3_342_modular


theorem case_mixed_2_p1_3_430_modular (x y : ℤ) : 2 * x ^ 2 + 1 * x * y + 3 * y ^ 2 ≠ 430 := by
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
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 25), ((((2 : Int) * ((zr_r_x.val : Int) ^ 2)) + (((1 : Int) * (zr_r_x.val : Int)) * (zr_r_y.val : Int))) + ((3 : Int) * ((zr_r_y.val : Int) ^ 2))) % 25 ≠ (430 : Int) % 25 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (2 : Int) % 25 = (2 : Int) % 25 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (ZetaReplay.Modular.mul (show (1 : Int) % 25 = (1 : Int) % 25 from rfl) zr_eq_x) zr_eq_y)) (ZetaReplay.Modular.mul (show (3 : Int) % 25 = (3 : Int) % 25 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 25) zr_claim).trans (show (430 : Int) % 25 = (430 : Int) % 25 from rfl)))

#print axioms case_mixed_2_p1_3_430_modular


theorem case_mixed_2_p1_3_411_modular (x y : ℤ) : 2 * x ^ 2 + 1 * x * y + 3 * y ^ 2 ≠ 411 := by
  intro zr_claim
  have zr_lo_x : 0 ≤ x % 23 := Int.emod_nonneg _ (by decide)
  have zr_hi_x : x % 23 < 23 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_x : Fin 23 := ⟨(x % 23).toNat, by omega⟩
  have zr_eq_x : x % 23 = (zr_r_x.val : Int) % 23 := by
    change x % 23 = ((x % 23).toNat : Int) % 23
    rw [Int.toNat_of_nonneg zr_lo_x, Int.emod_emod]
  have zr_lo_y : 0 ≤ y % 23 := Int.emod_nonneg _ (by decide)
  have zr_hi_y : y % 23 < 23 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_y : Fin 23 := ⟨(y % 23).toNat, by omega⟩
  have zr_eq_y : y % 23 = (zr_r_y.val : Int) % 23 := by
    change y % 23 = ((y % 23).toNat : Int) % 23
    rw [Int.toNat_of_nonneg zr_lo_y, Int.emod_emod]
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 23), ((((2 : Int) * ((zr_r_x.val : Int) ^ 2)) + (((1 : Int) * (zr_r_x.val : Int)) * (zr_r_y.val : Int))) + ((3 : Int) * ((zr_r_y.val : Int) ^ 2))) % 23 ≠ (411 : Int) % 23 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (2 : Int) % 23 = (2 : Int) % 23 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (ZetaReplay.Modular.mul (show (1 : Int) % 23 = (1 : Int) % 23 from rfl) zr_eq_x) zr_eq_y)) (ZetaReplay.Modular.mul (show (3 : Int) % 23 = (3 : Int) % 23 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 23) zr_claim).trans (show (411 : Int) % 23 = (411 : Int) % 23 from rfl)))

#print axioms case_mixed_2_p1_3_411_modular


theorem case_mixed_2_p1_3_397_refutation : ¬ (∀ x y : ℤ, 2 * x ^ 2 + 1 * x * y + 3 * y ^ 2 ≠ 397) := by
  intro h
  exact h (-14) (5) (by decide)

#print axioms case_mixed_2_p1_3_397_refutation


theorem case_mixed_2_p1_3_471_modular (x y : ℤ) : 2 * x ^ 2 + 1 * x * y + 3 * y ^ 2 ≠ 471 := by
  intro zr_claim
  have zr_lo_x : 0 ≤ x % 23 := Int.emod_nonneg _ (by decide)
  have zr_hi_x : x % 23 < 23 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_x : Fin 23 := ⟨(x % 23).toNat, by omega⟩
  have zr_eq_x : x % 23 = (zr_r_x.val : Int) % 23 := by
    change x % 23 = ((x % 23).toNat : Int) % 23
    rw [Int.toNat_of_nonneg zr_lo_x, Int.emod_emod]
  have zr_lo_y : 0 ≤ y % 23 := Int.emod_nonneg _ (by decide)
  have zr_hi_y : y % 23 < 23 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_y : Fin 23 := ⟨(y % 23).toNat, by omega⟩
  have zr_eq_y : y % 23 = (zr_r_y.val : Int) % 23 := by
    change y % 23 = ((y % 23).toNat : Int) % 23
    rw [Int.toNat_of_nonneg zr_lo_y, Int.emod_emod]
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 23), ((((2 : Int) * ((zr_r_x.val : Int) ^ 2)) + (((1 : Int) * (zr_r_x.val : Int)) * (zr_r_y.val : Int))) + ((3 : Int) * ((zr_r_y.val : Int) ^ 2))) % 23 ≠ (471 : Int) % 23 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (2 : Int) % 23 = (2 : Int) % 23 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (ZetaReplay.Modular.mul (show (1 : Int) % 23 = (1 : Int) % 23 from rfl) zr_eq_x) zr_eq_y)) (ZetaReplay.Modular.mul (show (3 : Int) % 23 = (3 : Int) % 23 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 23) zr_claim).trans (show (471 : Int) % 23 = (471 : Int) % 23 from rfl)))

#print axioms case_mixed_2_p1_3_471_modular


theorem case_mixed_2_p1_3_470_modular (x y : ℤ) : 2 * x ^ 2 + 1 * x * y + 3 * y ^ 2 ≠ 470 := by
  intro zr_claim
  have zr_lo_x : 0 ≤ x % 23 := Int.emod_nonneg _ (by decide)
  have zr_hi_x : x % 23 < 23 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_x : Fin 23 := ⟨(x % 23).toNat, by omega⟩
  have zr_eq_x : x % 23 = (zr_r_x.val : Int) % 23 := by
    change x % 23 = ((x % 23).toNat : Int) % 23
    rw [Int.toNat_of_nonneg zr_lo_x, Int.emod_emod]
  have zr_lo_y : 0 ≤ y % 23 := Int.emod_nonneg _ (by decide)
  have zr_hi_y : y % 23 < 23 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_y : Fin 23 := ⟨(y % 23).toNat, by omega⟩
  have zr_eq_y : y % 23 = (zr_r_y.val : Int) % 23 := by
    change y % 23 = ((y % 23).toNat : Int) % 23
    rw [Int.toNat_of_nonneg zr_lo_y, Int.emod_emod]
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 23), ((((2 : Int) * ((zr_r_x.val : Int) ^ 2)) + (((1 : Int) * (zr_r_x.val : Int)) * (zr_r_y.val : Int))) + ((3 : Int) * ((zr_r_y.val : Int) ^ 2))) % 23 ≠ (470 : Int) % 23 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (2 : Int) % 23 = (2 : Int) % 23 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (ZetaReplay.Modular.mul (show (1 : Int) % 23 = (1 : Int) % 23 from rfl) zr_eq_x) zr_eq_y)) (ZetaReplay.Modular.mul (show (3 : Int) % 23 = (3 : Int) % 23 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 23) zr_claim).trans (show (470 : Int) % 23 = (470 : Int) % 23 from rfl)))

#print axioms case_mixed_2_p1_3_470_modular


theorem case_mixed_2_p1_3_355_modular (x y : ℤ) : 2 * x ^ 2 + 1 * x * y + 3 * y ^ 2 ≠ 355 := by
  intro zr_claim
  have zr_lo_x : 0 ≤ x % 23 := Int.emod_nonneg _ (by decide)
  have zr_hi_x : x % 23 < 23 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_x : Fin 23 := ⟨(x % 23).toNat, by omega⟩
  have zr_eq_x : x % 23 = (zr_r_x.val : Int) % 23 := by
    change x % 23 = ((x % 23).toNat : Int) % 23
    rw [Int.toNat_of_nonneg zr_lo_x, Int.emod_emod]
  have zr_lo_y : 0 ≤ y % 23 := Int.emod_nonneg _ (by decide)
  have zr_hi_y : y % 23 < 23 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_y : Fin 23 := ⟨(y % 23).toNat, by omega⟩
  have zr_eq_y : y % 23 = (zr_r_y.val : Int) % 23 := by
    change y % 23 = ((y % 23).toNat : Int) % 23
    rw [Int.toNat_of_nonneg zr_lo_y, Int.emod_emod]
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 23), ((((2 : Int) * ((zr_r_x.val : Int) ^ 2)) + (((1 : Int) * (zr_r_x.val : Int)) * (zr_r_y.val : Int))) + ((3 : Int) * ((zr_r_y.val : Int) ^ 2))) % 23 ≠ (355 : Int) % 23 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (2 : Int) % 23 = (2 : Int) % 23 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (ZetaReplay.Modular.mul (show (1 : Int) % 23 = (1 : Int) % 23 from rfl) zr_eq_x) zr_eq_y)) (ZetaReplay.Modular.mul (show (3 : Int) % 23 = (3 : Int) % 23 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 23) zr_claim).trans (show (355 : Int) % 23 = (355 : Int) % 23 from rfl)))

#print axioms case_mixed_2_p1_3_355_modular


theorem case_mixed_2_m3_5_403_box (x y : ℤ) : 2 * x ^ 2 - 3 * x * y + 5 * y ^ 2 ≠ 403 := by
  intro h
  have hxid : 31 * x^2 + (2*5*y+(-3)*x)^2 = 4*5 * (2 * x ^ 2 - 3 * x * y + 5 * y ^ 2) := by grind
  have hyid : 31 * y^2 + (2*2*x+(-3)*y)^2 = 4*2 * (2 * x ^ 2 - 3 * x * y + 5 * y ^ 2) := by grind
  have hnx := Int.sq_nonneg (2*5*y+(-3)*x)
  have hny := Int.sq_nonneg (2*2*x+(-3)*y)
  rw [h] at hxid hyid
  have hx := zr_box_bound x 17 (by decide) (by omega)
  have hy := zr_box_bound y 11 (by decide) (by omega)
  let i : Fin 35 := ⟨(x+17).toNat, by omega⟩
  let j : Fin 23 := ⟨(y+11).toNat, by omega⟩
  have hi : (i.val : Int) - 17 = x := by dsimp [i]; omega
  have hj : (j.val : Int) - 11 = y := by dsimp [j]; omega
  have ht : ∀ (i : Fin 35) (j : Fin 23), 2 * ((i.val : Int)-17) ^ 2 - 3 * ((i.val : Int)-17) * ((j.val : Int)-11) + 5 * ((j.val : Int)-11) ^ 2 ≠ 403 := by decide +kernel
  exact ht i j (by rw [hi,hj]; exact h)

#print axioms case_mixed_2_m3_5_403_box


theorem case_mixed_2_m3_5_383_modular (x y : ℤ) : 2 * x ^ 2 - 3 * x * y + 5 * y ^ 2 ≠ 383 := by
  intro zr_claim
  have zr_lo_x : 0 ≤ x % 31 := Int.emod_nonneg _ (by decide)
  have zr_hi_x : x % 31 < 31 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_x : Fin 31 := ⟨(x % 31).toNat, by omega⟩
  have zr_eq_x : x % 31 = (zr_r_x.val : Int) % 31 := by
    change x % 31 = ((x % 31).toNat : Int) % 31
    rw [Int.toNat_of_nonneg zr_lo_x, Int.emod_emod]
  have zr_lo_y : 0 ≤ y % 31 := Int.emod_nonneg _ (by decide)
  have zr_hi_y : y % 31 < 31 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_y : Fin 31 := ⟨(y % 31).toNat, by omega⟩
  have zr_eq_y : y % 31 = (zr_r_y.val : Int) % 31 := by
    change y % 31 = ((y % 31).toNat : Int) % 31
    rw [Int.toNat_of_nonneg zr_lo_y, Int.emod_emod]
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 31), ((((2 : Int) * ((zr_r_x.val : Int) ^ 2)) - (((3 : Int) * (zr_r_x.val : Int)) * (zr_r_y.val : Int))) + ((5 : Int) * ((zr_r_y.val : Int) ^ 2))) % 31 ≠ (383 : Int) % 31 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.sub (ZetaReplay.Modular.mul (show (2 : Int) % 31 = (2 : Int) % 31 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (ZetaReplay.Modular.mul (show (3 : Int) % 31 = (3 : Int) % 31 from rfl) zr_eq_x) zr_eq_y)) (ZetaReplay.Modular.mul (show (5 : Int) % 31 = (5 : Int) % 31 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 31) zr_claim).trans (show (383 : Int) % 31 = (383 : Int) % 31 from rfl)))

#print axioms case_mixed_2_m3_5_383_modular


theorem case_mixed_2_m3_5_398_modular (x y : ℤ) : 2 * x ^ 2 - 3 * x * y + 5 * y ^ 2 ≠ 398 := by
  intro zr_claim
  have zr_lo_x : 0 ≤ x % 31 := Int.emod_nonneg _ (by decide)
  have zr_hi_x : x % 31 < 31 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_x : Fin 31 := ⟨(x % 31).toNat, by omega⟩
  have zr_eq_x : x % 31 = (zr_r_x.val : Int) % 31 := by
    change x % 31 = ((x % 31).toNat : Int) % 31
    rw [Int.toNat_of_nonneg zr_lo_x, Int.emod_emod]
  have zr_lo_y : 0 ≤ y % 31 := Int.emod_nonneg _ (by decide)
  have zr_hi_y : y % 31 < 31 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_y : Fin 31 := ⟨(y % 31).toNat, by omega⟩
  have zr_eq_y : y % 31 = (zr_r_y.val : Int) % 31 := by
    change y % 31 = ((y % 31).toNat : Int) % 31
    rw [Int.toNat_of_nonneg zr_lo_y, Int.emod_emod]
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 31), ((((2 : Int) * ((zr_r_x.val : Int) ^ 2)) - (((3 : Int) * (zr_r_x.val : Int)) * (zr_r_y.val : Int))) + ((5 : Int) * ((zr_r_y.val : Int) ^ 2))) % 31 ≠ (398 : Int) % 31 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.sub (ZetaReplay.Modular.mul (show (2 : Int) % 31 = (2 : Int) % 31 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (ZetaReplay.Modular.mul (show (3 : Int) % 31 = (3 : Int) % 31 from rfl) zr_eq_x) zr_eq_y)) (ZetaReplay.Modular.mul (show (5 : Int) % 31 = (5 : Int) % 31 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 31) zr_claim).trans (show (398 : Int) % 31 = (398 : Int) % 31 from rfl)))

#print axioms case_mixed_2_m3_5_398_modular


theorem case_mixed_2_m3_5_360_refutation : ¬ (∀ x y : ℤ, 2 * x ^ 2 - 3 * x * y + 5 * y ^ 2 ≠ 360) := by
  intro h
  exact h (-15) (-6) (by decide)

#print axioms case_mixed_2_m3_5_360_refutation


theorem case_mixed_2_m3_5_406_modular (x y : ℤ) : 2 * x ^ 2 - 3 * x * y + 5 * y ^ 2 ≠ 406 := by
  intro zr_claim
  have zr_lo_x : 0 ≤ x % 31 := Int.emod_nonneg _ (by decide)
  have zr_hi_x : x % 31 < 31 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_x : Fin 31 := ⟨(x % 31).toNat, by omega⟩
  have zr_eq_x : x % 31 = (zr_r_x.val : Int) % 31 := by
    change x % 31 = ((x % 31).toNat : Int) % 31
    rw [Int.toNat_of_nonneg zr_lo_x, Int.emod_emod]
  have zr_lo_y : 0 ≤ y % 31 := Int.emod_nonneg _ (by decide)
  have zr_hi_y : y % 31 < 31 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_y : Fin 31 := ⟨(y % 31).toNat, by omega⟩
  have zr_eq_y : y % 31 = (zr_r_y.val : Int) % 31 := by
    change y % 31 = ((y % 31).toNat : Int) % 31
    rw [Int.toNat_of_nonneg zr_lo_y, Int.emod_emod]
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 31), ((((2 : Int) * ((zr_r_x.val : Int) ^ 2)) - (((3 : Int) * (zr_r_x.val : Int)) * (zr_r_y.val : Int))) + ((5 : Int) * ((zr_r_y.val : Int) ^ 2))) % 31 ≠ (406 : Int) % 31 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.sub (ZetaReplay.Modular.mul (show (2 : Int) % 31 = (2 : Int) % 31 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (ZetaReplay.Modular.mul (show (3 : Int) % 31 = (3 : Int) % 31 from rfl) zr_eq_x) zr_eq_y)) (ZetaReplay.Modular.mul (show (5 : Int) % 31 = (5 : Int) % 31 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 31) zr_claim).trans (show (406 : Int) % 31 = (406 : Int) % 31 from rfl)))

#print axioms case_mixed_2_m3_5_406_modular


theorem case_mixed_2_m3_5_332_modular (x y : ℤ) : 2 * x ^ 2 - 3 * x * y + 5 * y ^ 2 ≠ 332 := by
  intro zr_claim
  have zr_lo_x : 0 ≤ x % 31 := Int.emod_nonneg _ (by decide)
  have zr_hi_x : x % 31 < 31 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_x : Fin 31 := ⟨(x % 31).toNat, by omega⟩
  have zr_eq_x : x % 31 = (zr_r_x.val : Int) % 31 := by
    change x % 31 = ((x % 31).toNat : Int) % 31
    rw [Int.toNat_of_nonneg zr_lo_x, Int.emod_emod]
  have zr_lo_y : 0 ≤ y % 31 := Int.emod_nonneg _ (by decide)
  have zr_hi_y : y % 31 < 31 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_y : Fin 31 := ⟨(y % 31).toNat, by omega⟩
  have zr_eq_y : y % 31 = (zr_r_y.val : Int) % 31 := by
    change y % 31 = ((y % 31).toNat : Int) % 31
    rw [Int.toNat_of_nonneg zr_lo_y, Int.emod_emod]
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 31), ((((2 : Int) * ((zr_r_x.val : Int) ^ 2)) - (((3 : Int) * (zr_r_x.val : Int)) * (zr_r_y.val : Int))) + ((5 : Int) * ((zr_r_y.val : Int) ^ 2))) % 31 ≠ (332 : Int) % 31 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.sub (ZetaReplay.Modular.mul (show (2 : Int) % 31 = (2 : Int) % 31 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (ZetaReplay.Modular.mul (show (3 : Int) % 31 = (3 : Int) % 31 from rfl) zr_eq_x) zr_eq_y)) (ZetaReplay.Modular.mul (show (5 : Int) % 31 = (5 : Int) % 31 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 31) zr_claim).trans (show (332 : Int) % 31 = (332 : Int) % 31 from rfl)))

#print axioms case_mixed_2_m3_5_332_modular


theorem case_mixed_2_m3_5_313_modular (x y : ℤ) : 2 * x ^ 2 - 3 * x * y + 5 * y ^ 2 ≠ 313 := by
  intro zr_claim
  have zr_lo_x : 0 ≤ x % 31 := Int.emod_nonneg _ (by decide)
  have zr_hi_x : x % 31 < 31 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_x : Fin 31 := ⟨(x % 31).toNat, by omega⟩
  have zr_eq_x : x % 31 = (zr_r_x.val : Int) % 31 := by
    change x % 31 = ((x % 31).toNat : Int) % 31
    rw [Int.toNat_of_nonneg zr_lo_x, Int.emod_emod]
  have zr_lo_y : 0 ≤ y % 31 := Int.emod_nonneg _ (by decide)
  have zr_hi_y : y % 31 < 31 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_y : Fin 31 := ⟨(y % 31).toNat, by omega⟩
  have zr_eq_y : y % 31 = (zr_r_y.val : Int) % 31 := by
    change y % 31 = ((y % 31).toNat : Int) % 31
    rw [Int.toNat_of_nonneg zr_lo_y, Int.emod_emod]
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 31), ((((2 : Int) * ((zr_r_x.val : Int) ^ 2)) - (((3 : Int) * (zr_r_x.val : Int)) * (zr_r_y.val : Int))) + ((5 : Int) * ((zr_r_y.val : Int) ^ 2))) % 31 ≠ (313 : Int) % 31 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.sub (ZetaReplay.Modular.mul (show (2 : Int) % 31 = (2 : Int) % 31 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (ZetaReplay.Modular.mul (show (3 : Int) % 31 = (3 : Int) % 31 from rfl) zr_eq_x) zr_eq_y)) (ZetaReplay.Modular.mul (show (5 : Int) % 31 = (5 : Int) % 31 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 31) zr_claim).trans (show (313 : Int) % 31 = (313 : Int) % 31 from rfl)))

#print axioms case_mixed_2_m3_5_313_modular


theorem case_mixed_2_m3_5_423_box (x y : ℤ) : 2 * x ^ 2 - 3 * x * y + 5 * y ^ 2 ≠ 423 := by
  intro h
  have hxid : 31 * x^2 + (2*5*y+(-3)*x)^2 = 4*5 * (2 * x ^ 2 - 3 * x * y + 5 * y ^ 2) := by grind
  have hyid : 31 * y^2 + (2*2*x+(-3)*y)^2 = 4*2 * (2 * x ^ 2 - 3 * x * y + 5 * y ^ 2) := by grind
  have hnx := Int.sq_nonneg (2*5*y+(-3)*x)
  have hny := Int.sq_nonneg (2*2*x+(-3)*y)
  rw [h] at hxid hyid
  have hx := zr_box_bound x 17 (by decide) (by omega)
  have hy := zr_box_bound y 11 (by decide) (by omega)
  let i : Fin 35 := ⟨(x+17).toNat, by omega⟩
  let j : Fin 23 := ⟨(y+11).toNat, by omega⟩
  have hi : (i.val : Int) - 17 = x := by dsimp [i]; omega
  have hj : (j.val : Int) - 11 = y := by dsimp [j]; omega
  have ht : ∀ (i : Fin 35) (j : Fin 23), 2 * ((i.val : Int)-17) ^ 2 - 3 * ((i.val : Int)-17) * ((j.val : Int)-11) + 5 * ((j.val : Int)-11) ^ 2 ≠ 423 := by decide +kernel
  exact ht i j (by rw [hi,hj]; exact h)

#print axioms case_mixed_2_m3_5_423_box


theorem case_mixed_2_m3_5_415_modular (x y : ℤ) : 2 * x ^ 2 - 3 * x * y + 5 * y ^ 2 ≠ 415 := by
  intro zr_claim
  have zr_lo_x : 0 ≤ x % 31 := Int.emod_nonneg _ (by decide)
  have zr_hi_x : x % 31 < 31 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_x : Fin 31 := ⟨(x % 31).toNat, by omega⟩
  have zr_eq_x : x % 31 = (zr_r_x.val : Int) % 31 := by
    change x % 31 = ((x % 31).toNat : Int) % 31
    rw [Int.toNat_of_nonneg zr_lo_x, Int.emod_emod]
  have zr_lo_y : 0 ≤ y % 31 := Int.emod_nonneg _ (by decide)
  have zr_hi_y : y % 31 < 31 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_y : Fin 31 := ⟨(y % 31).toNat, by omega⟩
  have zr_eq_y : y % 31 = (zr_r_y.val : Int) % 31 := by
    change y % 31 = ((y % 31).toNat : Int) % 31
    rw [Int.toNat_of_nonneg zr_lo_y, Int.emod_emod]
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 31), ((((2 : Int) * ((zr_r_x.val : Int) ^ 2)) - (((3 : Int) * (zr_r_x.val : Int)) * (zr_r_y.val : Int))) + ((5 : Int) * ((zr_r_y.val : Int) ^ 2))) % 31 ≠ (415 : Int) % 31 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.sub (ZetaReplay.Modular.mul (show (2 : Int) % 31 = (2 : Int) % 31 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (ZetaReplay.Modular.mul (show (3 : Int) % 31 = (3 : Int) % 31 from rfl) zr_eq_x) zr_eq_y)) (ZetaReplay.Modular.mul (show (5 : Int) % 31 = (5 : Int) % 31 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 31) zr_claim).trans (show (415 : Int) % 31 = (415 : Int) % 31 from rfl)))

#print axioms case_mixed_2_m3_5_415_modular


theorem case_mixed_2_m3_5_454_refutation : ¬ (∀ x y : ℤ, 2 * x ^ 2 - 3 * x * y + 5 * y ^ 2 ≠ 454) := by
  intro h
  exact h (-17) (-4) (by decide)

#print axioms case_mixed_2_m3_5_454_refutation


theorem case_mixed_2_m3_5_315_refutation : ¬ (∀ x y : ℤ, 2 * x ^ 2 - 3 * x * y + 5 * y ^ 2 ≠ 315) := by
  intro h
  exact h (-6) (-9) (by decide)

#print axioms case_mixed_2_m3_5_315_refutation


theorem case_mixed_2_m3_5_329_refutation : ¬ (∀ x y : ℤ, 2 * x ^ 2 - 3 * x * y + 5 * y ^ 2 ≠ 329) := by
  intro h
  exact h (-12) (1) (by decide)

#print axioms case_mixed_2_m3_5_329_refutation


theorem case_mixed_3_p4_5_428_modular (x y : ℤ) : 3 * x ^ 2 + 4 * x * y + 5 * y ^ 2 ≠ 428 := by
  intro zr_claim
  have zr_lo_x : 0 ≤ x % 11 := Int.emod_nonneg _ (by decide)
  have zr_hi_x : x % 11 < 11 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_x : Fin 11 := ⟨(x % 11).toNat, by omega⟩
  have zr_eq_x : x % 11 = (zr_r_x.val : Int) % 11 := by
    change x % 11 = ((x % 11).toNat : Int) % 11
    rw [Int.toNat_of_nonneg zr_lo_x, Int.emod_emod]
  have zr_lo_y : 0 ≤ y % 11 := Int.emod_nonneg _ (by decide)
  have zr_hi_y : y % 11 < 11 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_y : Fin 11 := ⟨(y % 11).toNat, by omega⟩
  have zr_eq_y : y % 11 = (zr_r_y.val : Int) % 11 := by
    change y % 11 = ((y % 11).toNat : Int) % 11
    rw [Int.toNat_of_nonneg zr_lo_y, Int.emod_emod]
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 11), ((((3 : Int) * ((zr_r_x.val : Int) ^ 2)) + (((4 : Int) * (zr_r_x.val : Int)) * (zr_r_y.val : Int))) + ((5 : Int) * ((zr_r_y.val : Int) ^ 2))) % 11 ≠ (428 : Int) % 11 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (3 : Int) % 11 = (3 : Int) % 11 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (ZetaReplay.Modular.mul (show (4 : Int) % 11 = (4 : Int) % 11 from rfl) zr_eq_x) zr_eq_y)) (ZetaReplay.Modular.mul (show (5 : Int) % 11 = (5 : Int) % 11 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 11) zr_claim).trans (show (428 : Int) % 11 = (428 : Int) % 11 from rfl)))

#print axioms case_mixed_3_p4_5_428_modular


theorem case_mixed_3_p4_5_381_modular (x y : ℤ) : 3 * x ^ 2 + 4 * x * y + 5 * y ^ 2 ≠ 381 := by
  intro zr_claim
  have zr_lo_x : 0 ≤ x % 11 := Int.emod_nonneg _ (by decide)
  have zr_hi_x : x % 11 < 11 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_x : Fin 11 := ⟨(x % 11).toNat, by omega⟩
  have zr_eq_x : x % 11 = (zr_r_x.val : Int) % 11 := by
    change x % 11 = ((x % 11).toNat : Int) % 11
    rw [Int.toNat_of_nonneg zr_lo_x, Int.emod_emod]
  have zr_lo_y : 0 ≤ y % 11 := Int.emod_nonneg _ (by decide)
  have zr_hi_y : y % 11 < 11 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_y : Fin 11 := ⟨(y % 11).toNat, by omega⟩
  have zr_eq_y : y % 11 = (zr_r_y.val : Int) % 11 := by
    change y % 11 = ((y % 11).toNat : Int) % 11
    rw [Int.toNat_of_nonneg zr_lo_y, Int.emod_emod]
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 11), ((((3 : Int) * ((zr_r_x.val : Int) ^ 2)) + (((4 : Int) * (zr_r_x.val : Int)) * (zr_r_y.val : Int))) + ((5 : Int) * ((zr_r_y.val : Int) ^ 2))) % 11 ≠ (381 : Int) % 11 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (3 : Int) % 11 = (3 : Int) % 11 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (ZetaReplay.Modular.mul (show (4 : Int) % 11 = (4 : Int) % 11 from rfl) zr_eq_x) zr_eq_y)) (ZetaReplay.Modular.mul (show (5 : Int) % 11 = (5 : Int) % 11 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 11) zr_claim).trans (show (381 : Int) % 11 = (381 : Int) % 11 from rfl)))

#print axioms case_mixed_3_p4_5_381_modular


theorem case_mixed_3_p4_5_402_modular (x y : ℤ) : 3 * x ^ 2 + 4 * x * y + 5 * y ^ 2 ≠ 402 := by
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
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 4), ((((3 : Int) * ((zr_r_x.val : Int) ^ 2)) + (((4 : Int) * (zr_r_x.val : Int)) * (zr_r_y.val : Int))) + ((5 : Int) * ((zr_r_y.val : Int) ^ 2))) % 4 ≠ (402 : Int) % 4 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (3 : Int) % 4 = (3 : Int) % 4 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (ZetaReplay.Modular.mul (show (4 : Int) % 4 = (4 : Int) % 4 from rfl) zr_eq_x) zr_eq_y)) (ZetaReplay.Modular.mul (show (5 : Int) % 4 = (5 : Int) % 4 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 4) zr_claim).trans (show (402 : Int) % 4 = (402 : Int) % 4 from rfl)))

#print axioms case_mixed_3_p4_5_402_modular


theorem case_mixed_3_p4_5_356_refutation : ¬ (∀ x y : ℤ, 3 * x ^ 2 + 4 * x * y + 5 * y ^ 2 ≠ 356) := by
  intro h
  exact h (-12) (2) (by decide)

#print axioms case_mixed_3_p4_5_356_refutation


theorem case_mixed_3_p4_5_463_refutation : ¬ (∀ x y : ℤ, 3 * x ^ 2 + 4 * x * y + 5 * y ^ 2 ≠ 463) := by
  intro h
  exact h (-1) (10) (by decide)

#print axioms case_mixed_3_p4_5_463_refutation


theorem case_mixed_3_p4_5_355_refutation : ¬ (∀ x y : ℤ, 3 * x ^ 2 + 4 * x * y + 5 * y ^ 2 ≠ 355) := by
  intro h
  exact h (-1) (-8) (by decide)

#print axioms case_mixed_3_p4_5_355_refutation


theorem case_mixed_3_p4_5_479_modular (x y : ℤ) : 3 * x ^ 2 + 4 * x * y + 5 * y ^ 2 ≠ 479 := by
  intro zr_claim
  have zr_lo_x : 0 ≤ x % 11 := Int.emod_nonneg _ (by decide)
  have zr_hi_x : x % 11 < 11 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_x : Fin 11 := ⟨(x % 11).toNat, by omega⟩
  have zr_eq_x : x % 11 = (zr_r_x.val : Int) % 11 := by
    change x % 11 = ((x % 11).toNat : Int) % 11
    rw [Int.toNat_of_nonneg zr_lo_x, Int.emod_emod]
  have zr_lo_y : 0 ≤ y % 11 := Int.emod_nonneg _ (by decide)
  have zr_hi_y : y % 11 < 11 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_y : Fin 11 := ⟨(y % 11).toNat, by omega⟩
  have zr_eq_y : y % 11 = (zr_r_y.val : Int) % 11 := by
    change y % 11 = ((y % 11).toNat : Int) % 11
    rw [Int.toNat_of_nonneg zr_lo_y, Int.emod_emod]
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 11), ((((3 : Int) * ((zr_r_x.val : Int) ^ 2)) + (((4 : Int) * (zr_r_x.val : Int)) * (zr_r_y.val : Int))) + ((5 : Int) * ((zr_r_y.val : Int) ^ 2))) % 11 ≠ (479 : Int) % 11 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (3 : Int) % 11 = (3 : Int) % 11 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (ZetaReplay.Modular.mul (show (4 : Int) % 11 = (4 : Int) % 11 from rfl) zr_eq_x) zr_eq_y)) (ZetaReplay.Modular.mul (show (5 : Int) % 11 = (5 : Int) % 11 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 11) zr_claim).trans (show (479 : Int) % 11 = (479 : Int) % 11 from rfl)))

#print axioms case_mixed_3_p4_5_479_modular


theorem case_mixed_3_p4_5_384_modular (x y : ℤ) : 3 * x ^ 2 + 4 * x * y + 5 * y ^ 2 ≠ 384 := by
  intro zr_claim
  have zr_lo_x : 0 ≤ x % 11 := Int.emod_nonneg _ (by decide)
  have zr_hi_x : x % 11 < 11 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_x : Fin 11 := ⟨(x % 11).toNat, by omega⟩
  have zr_eq_x : x % 11 = (zr_r_x.val : Int) % 11 := by
    change x % 11 = ((x % 11).toNat : Int) % 11
    rw [Int.toNat_of_nonneg zr_lo_x, Int.emod_emod]
  have zr_lo_y : 0 ≤ y % 11 := Int.emod_nonneg _ (by decide)
  have zr_hi_y : y % 11 < 11 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_y : Fin 11 := ⟨(y % 11).toNat, by omega⟩
  have zr_eq_y : y % 11 = (zr_r_y.val : Int) % 11 := by
    change y % 11 = ((y % 11).toNat : Int) % 11
    rw [Int.toNat_of_nonneg zr_lo_y, Int.emod_emod]
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 11), ((((3 : Int) * ((zr_r_x.val : Int) ^ 2)) + (((4 : Int) * (zr_r_x.val : Int)) * (zr_r_y.val : Int))) + ((5 : Int) * ((zr_r_y.val : Int) ^ 2))) % 11 ≠ (384 : Int) % 11 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (3 : Int) % 11 = (3 : Int) % 11 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (ZetaReplay.Modular.mul (show (4 : Int) % 11 = (4 : Int) % 11 from rfl) zr_eq_x) zr_eq_y)) (ZetaReplay.Modular.mul (show (5 : Int) % 11 = (5 : Int) % 11 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 11) zr_claim).trans (show (384 : Int) % 11 = (384 : Int) % 11 from rfl)))

#print axioms case_mixed_3_p4_5_384_modular


theorem case_mixed_3_p4_5_362_modular (x y : ℤ) : 3 * x ^ 2 + 4 * x * y + 5 * y ^ 2 ≠ 362 := by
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
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 4), ((((3 : Int) * ((zr_r_x.val : Int) ^ 2)) + (((4 : Int) * (zr_r_x.val : Int)) * (zr_r_y.val : Int))) + ((5 : Int) * ((zr_r_y.val : Int) ^ 2))) % 4 ≠ (362 : Int) % 4 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (3 : Int) % 4 = (3 : Int) % 4 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (ZetaReplay.Modular.mul (show (4 : Int) % 4 = (4 : Int) % 4 from rfl) zr_eq_x) zr_eq_y)) (ZetaReplay.Modular.mul (show (5 : Int) % 4 = (5 : Int) % 4 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 4) zr_claim).trans (show (362 : Int) % 4 = (362 : Int) % 4 from rfl)))

#print axioms case_mixed_3_p4_5_362_modular


theorem case_mixed_3_p4_5_481_modular (x y : ℤ) : 3 * x ^ 2 + 4 * x * y + 5 * y ^ 2 ≠ 481 := by
  intro zr_claim
  have zr_lo_x : 0 ≤ x % 11 := Int.emod_nonneg _ (by decide)
  have zr_hi_x : x % 11 < 11 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_x : Fin 11 := ⟨(x % 11).toNat, by omega⟩
  have zr_eq_x : x % 11 = (zr_r_x.val : Int) % 11 := by
    change x % 11 = ((x % 11).toNat : Int) % 11
    rw [Int.toNat_of_nonneg zr_lo_x, Int.emod_emod]
  have zr_lo_y : 0 ≤ y % 11 := Int.emod_nonneg _ (by decide)
  have zr_hi_y : y % 11 < 11 := Int.emod_lt_of_pos _ (by decide)
  let zr_r_y : Fin 11 := ⟨(y % 11).toNat, by omega⟩
  have zr_eq_y : y % 11 = (zr_r_y.val : Int) % 11 := by
    change y % 11 = ((y % 11).toNat : Int) % 11
    rw [Int.toNat_of_nonneg zr_lo_y, Int.emod_emod]
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 11), ((((3 : Int) * ((zr_r_x.val : Int) ^ 2)) + (((4 : Int) * (zr_r_x.val : Int)) * (zr_r_y.val : Int))) + ((5 : Int) * ((zr_r_y.val : Int) ^ 2))) % 11 ≠ (481 : Int) % 11 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (3 : Int) % 11 = (3 : Int) % 11 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (ZetaReplay.Modular.mul (show (4 : Int) % 11 = (4 : Int) % 11 from rfl) zr_eq_x) zr_eq_y)) (ZetaReplay.Modular.mul (show (5 : Int) % 11 = (5 : Int) % 11 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 11) zr_claim).trans (show (481 : Int) % 11 = (481 : Int) % 11 from rfl)))

#print axioms case_mixed_3_p4_5_481_modular


theorem case_mixed_3_p4_5_405_refutation : ¬ (∀ x y : ℤ, 3 * x ^ 2 + 4 * x * y + 5 * y ^ 2 ≠ 405) := by
  intro h
  exact h (-12) (9) (by decide)

#print axioms case_mixed_3_p4_5_405_refutation


theorem case_mixed_3_p4_5_338_modular (x y : ℤ) : 3 * x ^ 2 + 4 * x * y + 5 * y ^ 2 ≠ 338 := by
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
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 4), ((((3 : Int) * ((zr_r_x.val : Int) ^ 2)) + (((4 : Int) * (zr_r_x.val : Int)) * (zr_r_y.val : Int))) + ((5 : Int) * ((zr_r_y.val : Int) ^ 2))) % 4 ≠ (338 : Int) % 4 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (3 : Int) % 4 = (3 : Int) % 4 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (ZetaReplay.Modular.mul (show (4 : Int) % 4 = (4 : Int) % 4 from rfl) zr_eq_x) zr_eq_y)) (ZetaReplay.Modular.mul (show (5 : Int) % 4 = (5 : Int) % 4 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 4) zr_claim).trans (show (338 : Int) % 4 = (338 : Int) % 4 from rfl)))

#print axioms case_mixed_3_p4_5_338_modular


theorem case_mixed_3_m5_7_443_box (x y : ℤ) : 3 * x ^ 2 - 5 * x * y + 7 * y ^ 2 ≠ 443 := by
  intro h
  have hxid : 59 * x^2 + (2*7*y+(-5)*x)^2 = 4*7 * (3 * x ^ 2 - 5 * x * y + 7 * y ^ 2) := by grind
  have hyid : 59 * y^2 + (2*3*x+(-5)*y)^2 = 4*3 * (3 * x ^ 2 - 5 * x * y + 7 * y ^ 2) := by grind
  have hnx := Int.sq_nonneg (2*7*y+(-5)*x)
  have hny := Int.sq_nonneg (2*3*x+(-5)*y)
  rw [h] at hxid hyid
  have hx := zr_box_bound x 15 (by decide) (by omega)
  have hy := zr_box_bound y 10 (by decide) (by omega)
  let i : Fin 31 := ⟨(x+15).toNat, by omega⟩
  let j : Fin 21 := ⟨(y+10).toNat, by omega⟩
  have hi : (i.val : Int) - 15 = x := by dsimp [i]; omega
  have hj : (j.val : Int) - 10 = y := by dsimp [j]; omega
  have ht : ∀ (i : Fin 31) (j : Fin 21), 3 * ((i.val : Int)-15) ^ 2 - 5 * ((i.val : Int)-15) * ((j.val : Int)-10) + 7 * ((j.val : Int)-10) ^ 2 ≠ 443 := by decide +kernel
  exact ht i j (by rw [hi,hj]; exact h)

#print axioms case_mixed_3_m5_7_443_box


theorem case_mixed_3_m5_7_351_box (x y : ℤ) : 3 * x ^ 2 - 5 * x * y + 7 * y ^ 2 ≠ 351 := by
  intro h
  have hxid : 59 * x^2 + (2*7*y+(-5)*x)^2 = 4*7 * (3 * x ^ 2 - 5 * x * y + 7 * y ^ 2) := by grind
  have hyid : 59 * y^2 + (2*3*x+(-5)*y)^2 = 4*3 * (3 * x ^ 2 - 5 * x * y + 7 * y ^ 2) := by grind
  have hnx := Int.sq_nonneg (2*7*y+(-5)*x)
  have hny := Int.sq_nonneg (2*3*x+(-5)*y)
  rw [h] at hxid hyid
  have hx := zr_box_bound x 13 (by decide) (by omega)
  have hy := zr_box_bound y 9 (by decide) (by omega)
  let i : Fin 27 := ⟨(x+13).toNat, by omega⟩
  let j : Fin 19 := ⟨(y+9).toNat, by omega⟩
  have hi : (i.val : Int) - 13 = x := by dsimp [i]; omega
  have hj : (j.val : Int) - 9 = y := by dsimp [j]; omega
  have ht : ∀ (i : Fin 27) (j : Fin 19), 3 * ((i.val : Int)-13) ^ 2 - 5 * ((i.val : Int)-13) * ((j.val : Int)-9) + 7 * ((j.val : Int)-9) ^ 2 ≠ 351 := by decide +kernel
  exact ht i j (by rw [hi,hj]; exact h)

#print axioms case_mixed_3_m5_7_351_box


theorem case_mixed_3_m5_7_363_refutation : ¬ (∀ x y : ℤ, 3 * x ^ 2 - 5 * x * y + 7 * y ^ 2 ≠ 363) := by
  intro h
  exact h (-11) (0) (by decide)

#print axioms case_mixed_3_m5_7_363_refutation


theorem case_mixed_3_m5_7_460_box (x y : ℤ) : 3 * x ^ 2 - 5 * x * y + 7 * y ^ 2 ≠ 460 := by
  intro h
  have hxid : 59 * x^2 + (2*7*y+(-5)*x)^2 = 4*7 * (3 * x ^ 2 - 5 * x * y + 7 * y ^ 2) := by grind
  have hyid : 59 * y^2 + (2*3*x+(-5)*y)^2 = 4*3 * (3 * x ^ 2 - 5 * x * y + 7 * y ^ 2) := by grind
  have hnx := Int.sq_nonneg (2*7*y+(-5)*x)
  have hny := Int.sq_nonneg (2*3*x+(-5)*y)
  rw [h] at hxid hyid
  have hx := zr_box_bound x 15 (by decide) (by omega)
  have hy := zr_box_bound y 10 (by decide) (by omega)
  let i : Fin 31 := ⟨(x+15).toNat, by omega⟩
  let j : Fin 21 := ⟨(y+10).toNat, by omega⟩
  have hi : (i.val : Int) - 15 = x := by dsimp [i]; omega
  have hj : (j.val : Int) - 10 = y := by dsimp [j]; omega
  have ht : ∀ (i : Fin 31) (j : Fin 21), 3 * ((i.val : Int)-15) ^ 2 - 5 * ((i.val : Int)-15) * ((j.val : Int)-10) + 7 * ((j.val : Int)-10) ^ 2 ≠ 460 := by decide +kernel
  exact ht i j (by rw [hi,hj]; exact h)

#print axioms case_mixed_3_m5_7_460_box


theorem case_mixed_3_m5_7_438_modular (x y : ℤ) : 3 * x ^ 2 - 5 * x * y + 7 * y ^ 2 ≠ 438 := by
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
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 4), ((((3 : Int) * ((zr_r_x.val : Int) ^ 2)) - (((5 : Int) * (zr_r_x.val : Int)) * (zr_r_y.val : Int))) + ((7 : Int) * ((zr_r_y.val : Int) ^ 2))) % 4 ≠ (438 : Int) % 4 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.sub (ZetaReplay.Modular.mul (show (3 : Int) % 4 = (3 : Int) % 4 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (ZetaReplay.Modular.mul (show (5 : Int) % 4 = (5 : Int) % 4 from rfl) zr_eq_x) zr_eq_y)) (ZetaReplay.Modular.mul (show (7 : Int) % 4 = (7 : Int) % 4 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 4) zr_claim).trans (show (438 : Int) % 4 = (438 : Int) % 4 from rfl)))

#print axioms case_mixed_3_m5_7_438_modular


theorem case_mixed_3_m5_7_386_modular (x y : ℤ) : 3 * x ^ 2 - 5 * x * y + 7 * y ^ 2 ≠ 386 := by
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
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 4), ((((3 : Int) * ((zr_r_x.val : Int) ^ 2)) - (((5 : Int) * (zr_r_x.val : Int)) * (zr_r_y.val : Int))) + ((7 : Int) * ((zr_r_y.val : Int) ^ 2))) % 4 ≠ (386 : Int) % 4 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.sub (ZetaReplay.Modular.mul (show (3 : Int) % 4 = (3 : Int) % 4 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (ZetaReplay.Modular.mul (show (5 : Int) % 4 = (5 : Int) % 4 from rfl) zr_eq_x) zr_eq_y)) (ZetaReplay.Modular.mul (show (7 : Int) % 4 = (7 : Int) % 4 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 4) zr_claim).trans (show (386 : Int) % 4 = (386 : Int) % 4 from rfl)))

#print axioms case_mixed_3_m5_7_386_modular


theorem case_mixed_3_m5_7_437_box (x y : ℤ) : 3 * x ^ 2 - 5 * x * y + 7 * y ^ 2 ≠ 437 := by
  intro h
  have hxid : 59 * x^2 + (2*7*y+(-5)*x)^2 = 4*7 * (3 * x ^ 2 - 5 * x * y + 7 * y ^ 2) := by grind
  have hyid : 59 * y^2 + (2*3*x+(-5)*y)^2 = 4*3 * (3 * x ^ 2 - 5 * x * y + 7 * y ^ 2) := by grind
  have hnx := Int.sq_nonneg (2*7*y+(-5)*x)
  have hny := Int.sq_nonneg (2*3*x+(-5)*y)
  rw [h] at hxid hyid
  have hx := zr_box_bound x 15 (by decide) (by omega)
  have hy := zr_box_bound y 10 (by decide) (by omega)
  let i : Fin 31 := ⟨(x+15).toNat, by omega⟩
  let j : Fin 21 := ⟨(y+10).toNat, by omega⟩
  have hi : (i.val : Int) - 15 = x := by dsimp [i]; omega
  have hj : (j.val : Int) - 10 = y := by dsimp [j]; omega
  have ht : ∀ (i : Fin 31) (j : Fin 21), 3 * ((i.val : Int)-15) ^ 2 - 5 * ((i.val : Int)-15) * ((j.val : Int)-10) + 7 * ((j.val : Int)-10) ^ 2 ≠ 437 := by decide +kernel
  exact ht i j (by rw [hi,hj]; exact h)

#print axioms case_mixed_3_m5_7_437_box


theorem case_mixed_3_m5_7_341_box (x y : ℤ) : 3 * x ^ 2 - 5 * x * y + 7 * y ^ 2 ≠ 341 := by
  intro h
  have hxid : 59 * x^2 + (2*7*y+(-5)*x)^2 = 4*7 * (3 * x ^ 2 - 5 * x * y + 7 * y ^ 2) := by grind
  have hyid : 59 * y^2 + (2*3*x+(-5)*y)^2 = 4*3 * (3 * x ^ 2 - 5 * x * y + 7 * y ^ 2) := by grind
  have hnx := Int.sq_nonneg (2*7*y+(-5)*x)
  have hny := Int.sq_nonneg (2*3*x+(-5)*y)
  rw [h] at hxid hyid
  have hx := zr_box_bound x 13 (by decide) (by omega)
  have hy := zr_box_bound y 9 (by decide) (by omega)
  let i : Fin 27 := ⟨(x+13).toNat, by omega⟩
  let j : Fin 19 := ⟨(y+9).toNat, by omega⟩
  have hi : (i.val : Int) - 13 = x := by dsimp [i]; omega
  have hj : (j.val : Int) - 9 = y := by dsimp [j]; omega
  have ht : ∀ (i : Fin 27) (j : Fin 19), 3 * ((i.val : Int)-13) ^ 2 - 5 * ((i.val : Int)-13) * ((j.val : Int)-9) + 7 * ((j.val : Int)-9) ^ 2 ≠ 341 := by decide +kernel
  exact ht i j (by rw [hi,hj]; exact h)

#print axioms case_mixed_3_m5_7_341_box


theorem case_mixed_3_m5_7_445_box (x y : ℤ) : 3 * x ^ 2 - 5 * x * y + 7 * y ^ 2 ≠ 445 := by
  intro h
  have hxid : 59 * x^2 + (2*7*y+(-5)*x)^2 = 4*7 * (3 * x ^ 2 - 5 * x * y + 7 * y ^ 2) := by grind
  have hyid : 59 * y^2 + (2*3*x+(-5)*y)^2 = 4*3 * (3 * x ^ 2 - 5 * x * y + 7 * y ^ 2) := by grind
  have hnx := Int.sq_nonneg (2*7*y+(-5)*x)
  have hny := Int.sq_nonneg (2*3*x+(-5)*y)
  rw [h] at hxid hyid
  have hx := zr_box_bound x 15 (by decide) (by omega)
  have hy := zr_box_bound y 10 (by decide) (by omega)
  let i : Fin 31 := ⟨(x+15).toNat, by omega⟩
  let j : Fin 21 := ⟨(y+10).toNat, by omega⟩
  have hi : (i.val : Int) - 15 = x := by dsimp [i]; omega
  have hj : (j.val : Int) - 10 = y := by dsimp [j]; omega
  have ht : ∀ (i : Fin 31) (j : Fin 21), 3 * ((i.val : Int)-15) ^ 2 - 5 * ((i.val : Int)-15) * ((j.val : Int)-10) + 7 * ((j.val : Int)-10) ^ 2 ≠ 445 := by decide +kernel
  exact ht i j (by rw [hi,hj]; exact h)

#print axioms case_mixed_3_m5_7_445_box


theorem case_mixed_3_m5_7_420_refutation : ¬ (∀ x y : ℤ, 3 * x ^ 2 - 5 * x * y + 7 * y ^ 2 ≠ 420) := by
  intro h
  exact h (-14) (-6) (by decide)

#print axioms case_mixed_3_m5_7_420_refutation


theorem case_mixed_3_m5_7_337_box (x y : ℤ) : 3 * x ^ 2 - 5 * x * y + 7 * y ^ 2 ≠ 337 := by
  intro h
  have hxid : 59 * x^2 + (2*7*y+(-5)*x)^2 = 4*7 * (3 * x ^ 2 - 5 * x * y + 7 * y ^ 2) := by grind
  have hyid : 59 * y^2 + (2*3*x+(-5)*y)^2 = 4*3 * (3 * x ^ 2 - 5 * x * y + 7 * y ^ 2) := by grind
  have hnx := Int.sq_nonneg (2*7*y+(-5)*x)
  have hny := Int.sq_nonneg (2*3*x+(-5)*y)
  rw [h] at hxid hyid
  have hx := zr_box_bound x 13 (by decide) (by omega)
  have hy := zr_box_bound y 9 (by decide) (by omega)
  let i : Fin 27 := ⟨(x+13).toNat, by omega⟩
  let j : Fin 19 := ⟨(y+9).toNat, by omega⟩
  have hi : (i.val : Int) - 13 = x := by dsimp [i]; omega
  have hj : (j.val : Int) - 9 = y := by dsimp [j]; omega
  have ht : ∀ (i : Fin 27) (j : Fin 19), 3 * ((i.val : Int)-13) ^ 2 - 5 * ((i.val : Int)-13) * ((j.val : Int)-9) + 7 * ((j.val : Int)-9) ^ 2 ≠ 337 := by decide +kernel
  exact ht i j (by rw [hi,hj]; exact h)

#print axioms case_mixed_3_m5_7_337_box


theorem case_mixed_3_m5_7_473_box (x y : ℤ) : 3 * x ^ 2 - 5 * x * y + 7 * y ^ 2 ≠ 473 := by
  intro h
  have hxid : 59 * x^2 + (2*7*y+(-5)*x)^2 = 4*7 * (3 * x ^ 2 - 5 * x * y + 7 * y ^ 2) := by grind
  have hyid : 59 * y^2 + (2*3*x+(-5)*y)^2 = 4*3 * (3 * x ^ 2 - 5 * x * y + 7 * y ^ 2) := by grind
  have hnx := Int.sq_nonneg (2*7*y+(-5)*x)
  have hny := Int.sq_nonneg (2*3*x+(-5)*y)
  rw [h] at hxid hyid
  have hx := zr_box_bound x 15 (by decide) (by omega)
  have hy := zr_box_bound y 10 (by decide) (by omega)
  let i : Fin 31 := ⟨(x+15).toNat, by omega⟩
  let j : Fin 21 := ⟨(y+10).toNat, by omega⟩
  have hi : (i.val : Int) - 15 = x := by dsimp [i]; omega
  have hj : (j.val : Int) - 10 = y := by dsimp [j]; omega
  have ht : ∀ (i : Fin 31) (j : Fin 21), 3 * ((i.val : Int)-15) ^ 2 - 5 * ((i.val : Int)-15) * ((j.val : Int)-10) + 7 * ((j.val : Int)-10) ^ 2 ≠ 473 := by decide +kernel
  exact ht i j (by rw [hi,hj]; exact h)

#print axioms case_mixed_3_m5_7_473_box
