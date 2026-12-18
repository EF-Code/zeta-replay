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

theorem case_1_2_2_112_box (x y : ℤ) : 1 * x ^ 2 + 2 * y ^ 2 ≠ 112 := by
  intro h
  have hx0 : 0 ≤ x^2 := Int.sq_nonneg x
  have hy0 : 0 ≤ y^2 := Int.sq_nonneg y
  have hx := zr_box_bound x 11 (by decide) (by omega)
  have hy := zr_box_bound y 11 (by decide) (by omega)
  let i : Fin 23 := ⟨(x+11).toNat, by omega⟩
  let j : Fin 23 := ⟨(y+11).toNat, by omega⟩
  have hi : (i.val : Int) - 11 = x := by dsimp [i]; omega
  have hj : (j.val : Int) - 11 = y := by dsimp [j]; omega
  have ht : ∀ i j : Fin 23, 1 * ((i.val : Int)-11)^2 + 2 * ((j.val : Int)-11)^2 ≠ 112 := by decide +kernel
  exact ht i j (by rw [hi,hj]; exact h)

#print axioms case_1_2_2_112_box

theorem case_1_2_2_92_box (x y : ℤ) : 1 * x ^ 2 + 2 * y ^ 2 ≠ 92 := by
  intro h
  have hx0 : 0 ≤ x^2 := Int.sq_nonneg x
  have hy0 : 0 ≤ y^2 := Int.sq_nonneg y
  have hx := zr_box_bound x 10 (by decide) (by omega)
  have hy := zr_box_bound y 10 (by decide) (by omega)
  let i : Fin 21 := ⟨(x+10).toNat, by omega⟩
  let j : Fin 21 := ⟨(y+10).toNat, by omega⟩
  have hi : (i.val : Int) - 10 = x := by dsimp [i]; omega
  have hj : (j.val : Int) - 10 = y := by dsimp [j]; omega
  have ht : ∀ i j : Fin 21, 1 * ((i.val : Int)-10)^2 + 2 * ((j.val : Int)-10)^2 ≠ 92 := by decide +kernel
  exact ht i j (by rw [hi,hj]; exact h)

#print axioms case_1_2_2_92_box

theorem case_2_3_2_68_box (x y : ℤ) : 2 * x ^ 2 + 3 * y ^ 2 ≠ 68 := by
  intro h
  have hx0 : 0 ≤ x^2 := Int.sq_nonneg x
  have hy0 : 0 ≤ y^2 := Int.sq_nonneg y
  have hx := zr_box_bound x 9 (by decide) (by omega)
  have hy := zr_box_bound y 9 (by decide) (by omega)
  let i : Fin 19 := ⟨(x+9).toNat, by omega⟩
  let j : Fin 19 := ⟨(y+9).toNat, by omega⟩
  have hi : (i.val : Int) - 9 = x := by dsimp [i]; omega
  have hj : (j.val : Int) - 9 = y := by dsimp [j]; omega
  have ht : ∀ i j : Fin 19, 2 * ((i.val : Int)-9)^2 + 3 * ((j.val : Int)-9)^2 ≠ 68 := by decide +kernel
  exact ht i j (by rw [hi,hj]; exact h)

#print axioms case_2_3_2_68_box

theorem case_holdout_1_1_176_box (x y : ℤ) : 1 * x ^ 2 + 1 * y ^ 2 ≠ 176 := by
  intro h
  have hx0 : 0 ≤ x^2 := Int.sq_nonneg x
  have hy0 : 0 ≤ y^2 := Int.sq_nonneg y
  have hx := zr_box_bound x 14 (by decide) (by omega)
  have hy := zr_box_bound y 14 (by decide) (by omega)
  let i : Fin 29 := ⟨(x+14).toNat, by omega⟩
  let j : Fin 29 := ⟨(y+14).toNat, by omega⟩
  have hi : (i.val : Int) - 14 = x := by dsimp [i]; omega
  have hj : (j.val : Int) - 14 = y := by dsimp [j]; omega
  have ht : ∀ i j : Fin 29, 1 * ((i.val : Int)-14)^2 + 1 * ((j.val : Int)-14)^2 ≠ 176 := by decide +kernel
  exact ht i j (by rw [hi,hj]; exact h)

#print axioms case_holdout_1_1_176_box

theorem case_holdout_1_1_253_box (x y : ℤ) : 1 * x ^ 2 + 1 * y ^ 2 ≠ 253 := by
  intro h
  have hx0 : 0 ≤ x^2 := Int.sq_nonneg x
  have hy0 : 0 ≤ y^2 := Int.sq_nonneg y
  have hx := zr_box_bound x 16 (by decide) (by omega)
  have hy := zr_box_bound y 16 (by decide) (by omega)
  let i : Fin 33 := ⟨(x+16).toNat, by omega⟩
  let j : Fin 33 := ⟨(y+16).toNat, by omega⟩
  have hi : (i.val : Int) - 16 = x := by dsimp [i]; omega
  have hj : (j.val : Int) - 16 = y := by dsimp [j]; omega
  have ht : ∀ i j : Fin 33, 1 * ((i.val : Int)-16)^2 + 1 * ((j.val : Int)-16)^2 ≠ 253 := by decide +kernel
  exact ht i j (by rw [hi,hj]; exact h)

#print axioms case_holdout_1_1_253_box

theorem case_holdout_1_1_184_box (x y : ℤ) : 1 * x ^ 2 + 1 * y ^ 2 ≠ 184 := by
  intro h
  have hx0 : 0 ≤ x^2 := Int.sq_nonneg x
  have hy0 : 0 ≤ y^2 := Int.sq_nonneg y
  have hx := zr_box_bound x 14 (by decide) (by omega)
  have hy := zr_box_bound y 14 (by decide) (by omega)
  let i : Fin 29 := ⟨(x+14).toNat, by omega⟩
  let j : Fin 29 := ⟨(y+14).toNat, by omega⟩
  have hi : (i.val : Int) - 14 = x := by dsimp [i]; omega
  have hj : (j.val : Int) - 14 = y := by dsimp [j]; omega
  have ht : ∀ i j : Fin 29, 1 * ((i.val : Int)-14)^2 + 1 * ((j.val : Int)-14)^2 ≠ 184 := by decide +kernel
  exact ht i j (by rw [hi,hj]; exact h)

#print axioms case_holdout_1_1_184_box

theorem case_holdout_1_2_224_box (x y : ℤ) : 1 * x ^ 2 + 2 * y ^ 2 ≠ 224 := by
  intro h
  have hx0 : 0 ≤ x^2 := Int.sq_nonneg x
  have hy0 : 0 ≤ y^2 := Int.sq_nonneg y
  have hx := zr_box_bound x 15 (by decide) (by omega)
  have hy := zr_box_bound y 15 (by decide) (by omega)
  let i : Fin 31 := ⟨(x+15).toNat, by omega⟩
  let j : Fin 31 := ⟨(y+15).toNat, by omega⟩
  have hi : (i.val : Int) - 15 = x := by dsimp [i]; omega
  have hj : (j.val : Int) - 15 = y := by dsimp [j]; omega
  have ht : ∀ i j : Fin 31, 1 * ((i.val : Int)-15)^2 + 2 * ((j.val : Int)-15)^2 ≠ 224 := by decide +kernel
  exact ht i j (by rw [hi,hj]; exact h)

#print axioms case_holdout_1_2_224_box

theorem case_holdout_2_3_152_box (x y : ℤ) : 2 * x ^ 2 + 3 * y ^ 2 ≠ 152 := by
  intro h
  have hx0 : 0 ≤ x^2 := Int.sq_nonneg x
  have hy0 : 0 ≤ y^2 := Int.sq_nonneg y
  have hx := zr_box_bound x 13 (by decide) (by omega)
  have hy := zr_box_bound y 13 (by decide) (by omega)
  let i : Fin 27 := ⟨(x+13).toNat, by omega⟩
  let j : Fin 27 := ⟨(y+13).toNat, by omega⟩
  have hi : (i.val : Int) - 13 = x := by dsimp [i]; omega
  have hj : (j.val : Int) - 13 = y := by dsimp [j]; omega
  have ht : ∀ i j : Fin 27, 2 * ((i.val : Int)-13)^2 + 3 * ((j.val : Int)-13)^2 ≠ 152 := by decide +kernel
  exact ht i j (by rw [hi,hj]; exact h)

#print axioms case_holdout_2_3_152_box

theorem case_holdout_1_1_246_modular (x y : ℤ) : 1 * x ^ 2 + 1 * y ^ 2 ≠ 246 := by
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
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 8), (((1 : Int) * ((zr_r_x.val : Int) ^ 2)) + ((1 : Int) * ((zr_r_y.val : Int) ^ 2))) % 8 ≠ (246 : Int) % 8 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (1 : Int) % 8 = (1 : Int) % 8 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (show (1 : Int) % 8 = (1 : Int) % 8 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 8) zr_claim).trans (show (246 : Int) % 8 = (246 : Int) % 8 from rfl)))

#print axioms case_holdout_1_1_246_modular

theorem case_holdout_1_1_267_modular (x y : ℤ) : 1 * x ^ 2 + 1 * y ^ 2 ≠ 267 := by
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
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 4), (((1 : Int) * ((zr_r_x.val : Int) ^ 2)) + ((1 : Int) * ((zr_r_y.val : Int) ^ 2))) % 4 ≠ (267 : Int) % 4 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (1 : Int) % 4 = (1 : Int) % 4 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (show (1 : Int) % 4 = (1 : Int) % 4 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 4) zr_claim).trans (show (267 : Int) % 4 = (267 : Int) % 4 from rfl)))

#print axioms case_holdout_1_1_267_modular

theorem case_holdout_1_1_281_refutation : ¬ (∀ x y : ℤ, 1 * x ^ 2 + 1 * y ^ 2 ≠ 281) := by
  intro h
  exact h (-16) (-5) (by decide)

#print axioms case_holdout_1_1_281_refutation

theorem case_holdout_1_1_168_modular (x y : ℤ) : 1 * x ^ 2 + 1 * y ^ 2 ≠ 168 := by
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
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 9), (((1 : Int) * ((zr_r_x.val : Int) ^ 2)) + ((1 : Int) * ((zr_r_y.val : Int) ^ 2))) % 9 ≠ (168 : Int) % 9 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (1 : Int) % 9 = (1 : Int) % 9 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (show (1 : Int) % 9 = (1 : Int) % 9 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 9) zr_claim).trans (show (168 : Int) % 9 = (168 : Int) % 9 from rfl)))

#print axioms case_holdout_1_1_168_modular

theorem case_holdout_1_1_175_modular (x y : ℤ) : 1 * x ^ 2 + 1 * y ^ 2 ≠ 175 := by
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
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 4), (((1 : Int) * ((zr_r_x.val : Int) ^ 2)) + ((1 : Int) * ((zr_r_y.val : Int) ^ 2))) % 4 ≠ (175 : Int) % 4 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (1 : Int) % 4 = (1 : Int) % 4 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (show (1 : Int) % 4 = (1 : Int) % 4 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 4) zr_claim).trans (show (175 : Int) % 4 = (175 : Int) % 4 from rfl)))

#print axioms case_holdout_1_1_175_modular

theorem case_holdout_1_1_163_modular (x y : ℤ) : 1 * x ^ 2 + 1 * y ^ 2 ≠ 163 := by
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
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 4), (((1 : Int) * ((zr_r_x.val : Int) ^ 2)) + ((1 : Int) * ((zr_r_y.val : Int) ^ 2))) % 4 ≠ (163 : Int) % 4 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (1 : Int) % 4 = (1 : Int) % 4 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (show (1 : Int) % 4 = (1 : Int) % 4 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 4) zr_claim).trans (show (163 : Int) % 4 = (163 : Int) % 4 from rfl)))

#print axioms case_holdout_1_1_163_modular

theorem case_holdout_1_1_228_modular (x y : ℤ) : 1 * x ^ 2 + 1 * y ^ 2 ≠ 228 := by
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
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 9), (((1 : Int) * ((zr_r_x.val : Int) ^ 2)) + ((1 : Int) * ((zr_r_y.val : Int) ^ 2))) % 9 ≠ (228 : Int) % 9 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (1 : Int) % 9 = (1 : Int) % 9 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (show (1 : Int) % 9 = (1 : Int) % 9 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 9) zr_claim).trans (show (228 : Int) % 9 = (228 : Int) % 9 from rfl)))

#print axioms case_holdout_1_1_228_modular

theorem case_holdout_1_1_198_modular (x y : ℤ) : 1 * x ^ 2 + 1 * y ^ 2 ≠ 198 := by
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
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 8), (((1 : Int) * ((zr_r_x.val : Int) ^ 2)) + ((1 : Int) * ((zr_r_y.val : Int) ^ 2))) % 8 ≠ (198 : Int) % 8 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (1 : Int) % 8 = (1 : Int) % 8 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (show (1 : Int) % 8 = (1 : Int) % 8 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 8) zr_claim).trans (show (198 : Int) % 8 = (198 : Int) % 8 from rfl)))

#print axioms case_holdout_1_1_198_modular

theorem case_holdout_1_1_273_modular (x y : ℤ) : 1 * x ^ 2 + 1 * y ^ 2 ≠ 273 := by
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
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 9), (((1 : Int) * ((zr_r_x.val : Int) ^ 2)) + ((1 : Int) * ((zr_r_y.val : Int) ^ 2))) % 9 ≠ (273 : Int) % 9 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (1 : Int) % 9 = (1 : Int) % 9 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (show (1 : Int) % 9 = (1 : Int) % 9 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 9) zr_claim).trans (show (273 : Int) % 9 = (273 : Int) % 9 from rfl)))

#print axioms case_holdout_1_1_273_modular

theorem case_holdout_1_2_233_refutation : ¬ (∀ x y : ℤ, 1 * x ^ 2 + 2 * y ^ 2 ≠ 233) := by
  intro h
  exact h (-15) (-2) (by decide)

#print axioms case_holdout_1_2_233_refutation

theorem case_holdout_1_2_221_modular (x y : ℤ) : 1 * x ^ 2 + 2 * y ^ 2 ≠ 221 := by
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
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 8), (((1 : Int) * ((zr_r_x.val : Int) ^ 2)) + ((2 : Int) * ((zr_r_y.val : Int) ^ 2))) % 8 ≠ (221 : Int) % 8 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (1 : Int) % 8 = (1 : Int) % 8 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (show (2 : Int) % 8 = (2 : Int) % 8 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 8) zr_claim).trans (show (221 : Int) % 8 = (221 : Int) % 8 from rfl)))

#print axioms case_holdout_1_2_221_modular

theorem case_holdout_1_2_196_refutation : ¬ (∀ x y : ℤ, 1 * x ^ 2 + 2 * y ^ 2 ≠ 196) := by
  intro h
  exact h (-14) (0) (by decide)

#print axioms case_holdout_1_2_196_refutation

theorem case_holdout_1_2_238_modular (x y : ℤ) : 1 * x ^ 2 + 2 * y ^ 2 ≠ 238 := by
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
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 16), (((1 : Int) * ((zr_r_x.val : Int) ^ 2)) + ((2 : Int) * ((zr_r_y.val : Int) ^ 2))) % 16 ≠ (238 : Int) % 16 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (1 : Int) % 16 = (1 : Int) % 16 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (show (2 : Int) % 16 = (2 : Int) % 16 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 16) zr_claim).trans (show (238 : Int) % 16 = (238 : Int) % 16 from rfl)))

#print axioms case_holdout_1_2_238_modular

theorem case_holdout_1_2_236_refutation : ¬ (∀ x y : ℤ, 1 * x ^ 2 + 2 * y ^ 2 ≠ 236) := by
  intro h
  exact h (-6) (-10) (by decide)

#print axioms case_holdout_1_2_236_refutation

theorem case_holdout_1_2_261_modular (x y : ℤ) : 1 * x ^ 2 + 2 * y ^ 2 ≠ 261 := by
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
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 8), (((1 : Int) * ((zr_r_x.val : Int) ^ 2)) + ((2 : Int) * ((zr_r_y.val : Int) ^ 2))) % 8 ≠ (261 : Int) % 8 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (1 : Int) % 8 = (1 : Int) % 8 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (show (2 : Int) % 8 = (2 : Int) % 8 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 8) zr_claim).trans (show (261 : Int) % 8 = (261 : Int) % 8 from rfl)))

#print axioms case_holdout_1_2_261_modular

theorem case_holdout_1_2_193_refutation : ¬ (∀ x y : ℤ, 1 * x ^ 2 + 2 * y ^ 2 ≠ 193) := by
  intro h
  exact h (-11) (-6) (by decide)

#print axioms case_holdout_1_2_193_refutation

theorem case_holdout_1_2_181_modular (x y : ℤ) : 1 * x ^ 2 + 2 * y ^ 2 ≠ 181 := by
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
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 8), (((1 : Int) * ((zr_r_x.val : Int) ^ 2)) + ((2 : Int) * ((zr_r_y.val : Int) ^ 2))) % 8 ≠ (181 : Int) % 8 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (1 : Int) % 8 = (1 : Int) % 8 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (show (2 : Int) % 8 = (2 : Int) % 8 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 8) zr_claim).trans (show (181 : Int) % 8 = (181 : Int) % 8 from rfl)))

#print axioms case_holdout_1_2_181_modular

theorem case_holdout_1_2_175_modular (x y : ℤ) : 1 * x ^ 2 + 2 * y ^ 2 ≠ 175 := by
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
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 8), (((1 : Int) * ((zr_r_x.val : Int) ^ 2)) + ((2 : Int) * ((zr_r_y.val : Int) ^ 2))) % 8 ≠ (175 : Int) % 8 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (1 : Int) % 8 = (1 : Int) % 8 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (show (2 : Int) % 8 = (2 : Int) % 8 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 8) zr_claim).trans (show (175 : Int) % 8 = (175 : Int) % 8 from rfl)))

#print axioms case_holdout_1_2_175_modular

theorem case_holdout_1_2_172_refutation : ¬ (∀ x y : ℤ, 1 * x ^ 2 + 2 * y ^ 2 ≠ 172) := by
  intro h
  exact h (-10) (-6) (by decide)

#print axioms case_holdout_1_2_172_refutation

theorem case_holdout_1_2_243_refutation : ¬ (∀ x y : ℤ, 1 * x ^ 2 + 2 * y ^ 2 ≠ 243) := by
  intro h
  exact h (-15) (-3) (by decide)

#print axioms case_holdout_1_2_243_refutation

theorem case_holdout_1_3_293_modular (x y : ℤ) : 1 * x ^ 2 + 3 * y ^ 2 ≠ 293 := by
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
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 3), (((1 : Int) * ((zr_r_x.val : Int) ^ 2)) + ((3 : Int) * ((zr_r_y.val : Int) ^ 2))) % 3 ≠ (293 : Int) % 3 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (1 : Int) % 3 = (1 : Int) % 3 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (show (3 : Int) % 3 = (3 : Int) % 3 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 3) zr_claim).trans (show (293 : Int) % 3 = (293 : Int) % 3 from rfl)))

#print axioms case_holdout_1_3_293_modular

theorem case_holdout_1_3_157_refutation : ¬ (∀ x y : ℤ, 1 * x ^ 2 + 3 * y ^ 2 ≠ 157) := by
  intro h
  exact h (-7) (-6) (by decide)

#print axioms case_holdout_1_3_157_refutation

theorem case_holdout_1_3_287_modular (x y : ℤ) : 1 * x ^ 2 + 3 * y ^ 2 ≠ 287 := by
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
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 3), (((1 : Int) * ((zr_r_x.val : Int) ^ 2)) + ((3 : Int) * ((zr_r_y.val : Int) ^ 2))) % 3 ≠ (287 : Int) % 3 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (1 : Int) % 3 = (1 : Int) % 3 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (show (3 : Int) % 3 = (3 : Int) % 3 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 3) zr_claim).trans (show (287 : Int) % 3 = (287 : Int) % 3 from rfl)))

#print axioms case_holdout_1_3_287_modular

theorem case_holdout_1_3_168_modular (x y : ℤ) : 1 * x ^ 2 + 3 * y ^ 2 ≠ 168 := by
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
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 9), (((1 : Int) * ((zr_r_x.val : Int) ^ 2)) + ((3 : Int) * ((zr_r_y.val : Int) ^ 2))) % 9 ≠ (168 : Int) % 9 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (1 : Int) % 9 = (1 : Int) % 9 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (show (3 : Int) % 9 = (3 : Int) % 9 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 9) zr_claim).trans (show (168 : Int) % 9 = (168 : Int) % 9 from rfl)))

#print axioms case_holdout_1_3_168_modular

theorem case_holdout_1_3_158_modular (x y : ℤ) : 1 * x ^ 2 + 3 * y ^ 2 ≠ 158 := by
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
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 3), (((1 : Int) * ((zr_r_x.val : Int) ^ 2)) + ((3 : Int) * ((zr_r_y.val : Int) ^ 2))) % 3 ≠ (158 : Int) % 3 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (1 : Int) % 3 = (1 : Int) % 3 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (show (3 : Int) % 3 = (3 : Int) % 3 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 3) zr_claim).trans (show (158 : Int) % 3 = (158 : Int) % 3 from rfl)))

#print axioms case_holdout_1_3_158_modular

theorem case_holdout_1_3_257_modular (x y : ℤ) : 1 * x ^ 2 + 3 * y ^ 2 ≠ 257 := by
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
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 3), (((1 : Int) * ((zr_r_x.val : Int) ^ 2)) + ((3 : Int) * ((zr_r_y.val : Int) ^ 2))) % 3 ≠ (257 : Int) % 3 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (1 : Int) % 3 = (1 : Int) % 3 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (show (3 : Int) % 3 = (3 : Int) % 3 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 3) zr_claim).trans (show (257 : Int) % 3 = (257 : Int) % 3 from rfl)))

#print axioms case_holdout_1_3_257_modular

theorem case_holdout_1_3_255_modular (x y : ℤ) : 1 * x ^ 2 + 3 * y ^ 2 ≠ 255 := by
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
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 25), (((1 : Int) * ((zr_r_x.val : Int) ^ 2)) + ((3 : Int) * ((zr_r_y.val : Int) ^ 2))) % 25 ≠ (255 : Int) % 25 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (1 : Int) % 25 = (1 : Int) % 25 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (show (3 : Int) % 25 = (3 : Int) % 25 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 25) zr_claim).trans (show (255 : Int) % 25 = (255 : Int) % 25 from rfl)))

#print axioms case_holdout_1_3_255_modular

theorem case_holdout_1_3_212_modular (x y : ℤ) : 1 * x ^ 2 + 3 * y ^ 2 ≠ 212 := by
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
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 3), (((1 : Int) * ((zr_r_x.val : Int) ^ 2)) + ((3 : Int) * ((zr_r_y.val : Int) ^ 2))) % 3 ≠ (212 : Int) % 3 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (1 : Int) % 3 = (1 : Int) % 3 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (show (3 : Int) % 3 = (3 : Int) % 3 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 3) zr_claim).trans (show (212 : Int) % 3 = (212 : Int) % 3 from rfl)))

#print axioms case_holdout_1_3_212_modular

theorem case_holdout_1_3_170_modular (x y : ℤ) : 1 * x ^ 2 + 3 * y ^ 2 ≠ 170 := by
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
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 3), (((1 : Int) * ((zr_r_x.val : Int) ^ 2)) + ((3 : Int) * ((zr_r_y.val : Int) ^ 2))) % 3 ≠ (170 : Int) % 3 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (1 : Int) % 3 = (1 : Int) % 3 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (show (3 : Int) % 3 = (3 : Int) % 3 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 3) zr_claim).trans (show (170 : Int) % 3 = (170 : Int) % 3 from rfl)))

#print axioms case_holdout_1_3_170_modular

theorem case_holdout_1_3_246_modular (x y : ℤ) : 1 * x ^ 2 + 3 * y ^ 2 ≠ 246 := by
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
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 4), (((1 : Int) * ((zr_r_x.val : Int) ^ 2)) + ((3 : Int) * ((zr_r_y.val : Int) ^ 2))) % 4 ≠ (246 : Int) % 4 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (1 : Int) % 4 = (1 : Int) % 4 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (show (3 : Int) % 4 = (3 : Int) % 4 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 4) zr_claim).trans (show (246 : Int) % 4 = (246 : Int) % 4 from rfl)))

#print axioms case_holdout_1_3_246_modular

theorem case_holdout_1_3_285_modular (x y : ℤ) : 1 * x ^ 2 + 3 * y ^ 2 ≠ 285 := by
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
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 9), (((1 : Int) * ((zr_r_x.val : Int) ^ 2)) + ((3 : Int) * ((zr_r_y.val : Int) ^ 2))) % 9 ≠ (285 : Int) % 9 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (1 : Int) % 9 = (1 : Int) % 9 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (show (3 : Int) % 9 = (3 : Int) % 9 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 9) zr_claim).trans (show (285 : Int) % 9 = (285 : Int) % 9 from rfl)))

#print axioms case_holdout_1_3_285_modular

theorem case_holdout_1_3_247_refutation : ¬ (∀ x y : ℤ, 1 * x ^ 2 + 3 * y ^ 2 ≠ 247) := by
  intro h
  exact h (-10) (-7) (by decide)

#print axioms case_holdout_1_3_247_refutation

theorem case_holdout_2_3_162_refutation : ¬ (∀ x y : ℤ, 2 * x ^ 2 + 3 * y ^ 2 ≠ 162) := by
  intro h
  exact h (-9) (0) (by decide)

#print axioms case_holdout_2_3_162_refutation

theorem case_holdout_2_3_250_modular (x y : ℤ) : 2 * x ^ 2 + 3 * y ^ 2 ≠ 250 := by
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
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 3), (((2 : Int) * ((zr_r_x.val : Int) ^ 2)) + ((3 : Int) * ((zr_r_y.val : Int) ^ 2))) % 3 ≠ (250 : Int) % 3 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (2 : Int) % 3 = (2 : Int) % 3 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (show (3 : Int) % 3 = (3 : Int) % 3 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 3) zr_claim).trans (show (250 : Int) % 3 = (250 : Int) % 3 from rfl)))

#print axioms case_holdout_2_3_250_modular

theorem case_holdout_2_3_213_modular (x y : ℤ) : 2 * x ^ 2 + 3 * y ^ 2 ≠ 213 := by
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
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 9), (((2 : Int) * ((zr_r_x.val : Int) ^ 2)) + ((3 : Int) * ((zr_r_y.val : Int) ^ 2))) % 9 ≠ (213 : Int) % 9 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (2 : Int) % 9 = (2 : Int) % 9 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (show (3 : Int) % 9 = (3 : Int) % 9 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 9) zr_claim).trans (show (213 : Int) % 9 = (213 : Int) % 9 from rfl)))

#print axioms case_holdout_2_3_213_modular

theorem case_holdout_2_3_173_refutation : ¬ (∀ x y : ℤ, 2 * x ^ 2 + 3 * y ^ 2 ≠ 173) := by
  intro h
  exact h (-7) (-5) (by decide)

#print axioms case_holdout_2_3_173_refutation

theorem case_holdout_2_3_222_modular (x y : ℤ) : 2 * x ^ 2 + 3 * y ^ 2 ≠ 222 := by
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
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 9), (((2 : Int) * ((zr_r_x.val : Int) ^ 2)) + ((3 : Int) * ((zr_r_y.val : Int) ^ 2))) % 9 ≠ (222 : Int) % 9 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (2 : Int) % 9 = (2 : Int) % 9 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (show (3 : Int) % 9 = (3 : Int) % 9 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 9) zr_claim).trans (show (222 : Int) % 9 = (222 : Int) % 9 from rfl)))

#print axioms case_holdout_2_3_222_modular

theorem case_holdout_2_3_280_modular (x y : ℤ) : 2 * x ^ 2 + 3 * y ^ 2 ≠ 280 := by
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
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 3), (((2 : Int) * ((zr_r_x.val : Int) ^ 2)) + ((3 : Int) * ((zr_r_y.val : Int) ^ 2))) % 3 ≠ (280 : Int) % 3 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (2 : Int) % 3 = (2 : Int) % 3 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (show (3 : Int) % 3 = (3 : Int) % 3 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 3) zr_claim).trans (show (280 : Int) % 3 = (280 : Int) % 3 from rfl)))

#print axioms case_holdout_2_3_280_modular

theorem case_holdout_2_3_277_modular (x y : ℤ) : 2 * x ^ 2 + 3 * y ^ 2 ≠ 277 := by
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
  have zr_obstruction : ∀ (zr_r_x zr_r_y : Fin 3), (((2 : Int) * ((zr_r_x.val : Int) ^ 2)) + ((3 : Int) * ((zr_r_y.val : Int) ^ 2))) % 3 ≠ (277 : Int) % 3 := by decide +kernel
  exact zr_obstruction zr_r_x zr_r_y ((ZetaReplay.Modular.add (ZetaReplay.Modular.mul (show (2 : Int) % 3 = (2 : Int) % 3 from rfl) (ZetaReplay.Modular.pow zr_eq_x 2)) (ZetaReplay.Modular.mul (show (3 : Int) % 3 = (3 : Int) % 3 from rfl) (ZetaReplay.Modular.pow zr_eq_y 2))).symm.trans ((congrArg (fun t : Int => t % 3) zr_claim).trans (show (277 : Int) % 3 = (277 : Int) % 3 from rfl)))

#print axioms case_holdout_2_3_277_modular

theorem case_holdout_2_3_210_refutation : ¬ (∀ x y : ℤ, 2 * x ^ 2 + 3 * y ^ 2 ≠ 210) := by
  intro h
  exact h (-9) (-4) (by decide)

#print axioms case_holdout_2_3_210_refutation

theorem case_holdout_2_3_248_refutation : ¬ (∀ x y : ℤ, 2 * x ^ 2 + 3 * y ^ 2 ≠ 248) := by
  intro h
  exact h (-10) (-4) (by decide)

#print axioms case_holdout_2_3_248_refutation

theorem case_holdout_2_3_227_refutation : ¬ (∀ x y : ℤ, 2 * x ^ 2 + 3 * y ^ 2 ≠ 227) := by
  intro h
  exact h (-10) (-3) (by decide)

#print axioms case_holdout_2_3_227_refutation

theorem case_holdout_2_3_179_refutation : ¬ (∀ x y : ℤ, 2 * x ^ 2 + 3 * y ^ 2 ≠ 179) := by
  intro h
  exact h (-4) (-7) (by decide)

#print axioms case_holdout_2_3_179_refutation
