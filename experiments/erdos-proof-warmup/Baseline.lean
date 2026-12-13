import Lean
set_option maxHeartbeats 150000
set_option linter.unusedSimpArgs false

-- Least-significant d places, each occupied by a digit in {0,1}.
-- A list is used so length counts words, not necessarily distinct values.
def zrDigits (base : Nat) : Nat → List Nat
  | 0 => [0]
  | d + 1 => zrDigits base d ++ (zrDigits base d).map (fun x => x + base ^ d)

def zrSums (xs ys : List Nat) : List Nat :=
  xs.flatMap (fun x => ys.map (fun y => x + y))

def zrMixed (m n : Nat) : List Nat :=
  zrSums (zrDigits 3 m) (zrDigits 4 n)

theorem baseline_word_count : ∀ (d b : Nat), (zrDigits b d).length = 2 ^ d := by
  intro d; induction d <;> simp_all [zrDigits, Nat.pow_succ, Nat.mul_two]

theorem baseline_zero_word : ∀ (d b : Nat), 0 ∈ zrDigits b d := by
  intro d; induction d <;> simp_all [zrDigits, Nat.pow_succ, Nat.mul_two]

theorem baseline_sum_elim : ∀ (xs ys : List Nat) (z : Nat), z ∈ zrSums xs ys → ∃ x ∈ xs, ∃ y ∈ ys, z = x + y := by
  intros; simp_all [zrSums, List.mem_flatMap, List.mem_map, eq_comm]

theorem baseline_finite_cover : ∀ x : Fin 35, x.val ∈ zrMixed 3 3 := by
  decide

theorem baseline_finite_gap : 62 ∉ zrMixed 4 4 := by
  decide

#print axioms baseline_word_count
#print axioms baseline_zero_word
#print axioms baseline_sum_elim
#print axioms baseline_finite_cover
#print axioms baseline_finite_gap
