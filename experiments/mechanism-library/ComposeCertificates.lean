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

-- A reusable proof library for digit-set truncation. These are authored
-- lemmas, not outputs of a learned policy.
theorem zrPrefix (b : Nat) {j k x : Nat} (hj : j ≤ k)
    (hx : x ∈ zrDigits b j) : x ∈ zrDigits b k := by
  induction k with
  | zero =>
    have e : j = 0 := by omega
    simpa only [e] using hx
  | succ k ih =>
    by_cases h : j ≤ k
    · exact List.mem_append_left _ (ih h)
    · have e : j = k + 1 := by omega
      simpa only [e] using hx

theorem zrTruncate (b k : Nat) (hb : 0 < b) :
    ∀ (d x : Nat), x < b ^ k → x ∈ zrDigits b d → x ∈ zrDigits b k := by
  intro d
  induction d with
  | zero =>
    intro x _ hm
    exact zrPrefix b (Nat.zero_le k) hm
  | succ d ih =>
    intro x hsmall hm
    by_cases h : d + 1 ≤ k
    · exact zrPrefix b h hm
    · have hp : b ^ k ≤ b ^ d := Nat.pow_le_pow_right hb (by omega)
      simp only [zrDigits, List.mem_append, List.mem_map] at hm
      rcases hm with old | ⟨y, _, he⟩
      · exact ih x hsmall old
      · omega

theorem zrPairTruncate {b c k l m n z : Nat}
    (hb : 0 < b) (hc : 0 < c) (hbk : z < b ^ k) (hcl : z < c ^ l)
    (hm : z ∈ zrSums (zrDigits b m) (zrDigits c n)) :
    z ∈ zrSums (zrDigits b k) (zrDigits c l) := by
  simp only [zrSums, List.mem_flatMap, List.mem_map] at hm ⊢
  obtain ⟨x, hx, y, hy, he⟩ := hm
  exact ⟨x, zrTruncate b k hb m x (by omega) hx,
         y, zrTruncate c l hc n y (by omega) hy, he⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 150000
theorem finite_arity3_0_gap : ¬ (38 ∈ (zrSums (zrSums (zrDigits 8 2) (zrDigits 13 2)) (zrDigits 21 2))) := by
  decide
#print axioms finite_arity3_0_gap

theorem cert_arity3_0_gap : ∀ (d0 d1 d2 : Nat), 38 ∉ (zrSums (zrSums (zrDigits 8 d0) (zrDigits 13 d1)) (zrDigits 21 d2)) := by
  intro d0 d1 d2 hm
  have absence : 38 ∉ (zrSums (zrSums (zrDigits 8 2) (zrDigits 13 2)) (zrDigits 21 2)) := by decide
  apply absence
  have lift3 : ∀ x : Nat, x ≤ 38 → x ∈ (zrDigits 8 d0) → x ∈ (zrDigits 8 2) := by
    intro x hx old
    have hpow : 38 < 8^2 := by decide
    exact zrTruncate 8 2 (by decide) d0 x (by omega) old
  have lift4 : ∀ x : Nat, x ≤ 38 → x ∈ (zrDigits 13 d1) → x ∈ (zrDigits 13 2) := by
    intro x hx old
    have hpow : 38 < 13^2 := by decide
    exact zrTruncate 13 2 (by decide) d1 x (by omega) old
  have lift2 : ∀ z' : Nat, z' ≤ 38 → z' ∈ (zrSums (zrDigits 8 d0) (zrDigits 13 d1)) → z' ∈ (zrSums (zrDigits 8 2) (zrDigits 13 2)) := by
    intro z' hz hm
    rw [zrSums, List.mem_flatMap] at hm ⊢
    obtain ⟨x, hx, hmap⟩ := hm
    rw [List.mem_map] at hmap
    obtain ⟨y, hy, he⟩ := hmap
    refine ⟨x, lift3 x (by omega) hx, ?_⟩
    rw [List.mem_map]
    exact ⟨y, lift4 y (by omega) hy, he⟩
  have lift5 : ∀ x : Nat, x ≤ 38 → x ∈ (zrDigits 21 d2) → x ∈ (zrDigits 21 2) := by
    intro x hx old
    have hpow : 38 < 21^2 := by decide
    exact zrTruncate 21 2 (by decide) d2 x (by omega) old
  have lift1 : ∀ z' : Nat, z' ≤ 38 → z' ∈ (zrSums (zrSums (zrDigits 8 d0) (zrDigits 13 d1)) (zrDigits 21 d2)) → z' ∈ (zrSums (zrSums (zrDigits 8 2) (zrDigits 13 2)) (zrDigits 21 2)) := by
    intro z' hz hm
    rw [zrSums, List.mem_flatMap] at hm ⊢
    obtain ⟨x, hx, hmap⟩ := hm
    rw [List.mem_map] at hmap
    obtain ⟨y, hy, he⟩ := hmap
    refine ⟨x, lift2 x (by omega) hx, ?_⟩
    rw [List.mem_map]
    exact ⟨y, lift5 y (by omega) hy, he⟩
  exact lift1 38 (by decide) hm
#print axioms cert_arity3_0_gap

theorem finite_arity3_0_present : (67 ∈ (zrSums (zrSums (zrDigits 8 3) (zrDigits 13 2)) (zrDigits 21 2))) := by
  decide
#print axioms finite_arity3_0_present

theorem finite_arity3_1_gap : ¬ (51 ∈ (zrSums (zrDigits 9 2) (zrSums (zrDigits 16 2) (zrDigits 27 2)))) := by
  decide
#print axioms finite_arity3_1_gap

theorem cert_arity3_1_gap : ∀ (d0 d1 d2 : Nat), 51 ∉ (zrSums (zrDigits 9 d0) (zrSums (zrDigits 16 d1) (zrDigits 27 d2))) := by
  intro d0 d1 d2 hm
  have absence : 51 ∉ (zrSums (zrDigits 9 2) (zrSums (zrDigits 16 2) (zrDigits 27 2))) := by decide
  apply absence
  have lift2 : ∀ x : Nat, x ≤ 51 → x ∈ (zrDigits 9 d0) → x ∈ (zrDigits 9 2) := by
    intro x hx old
    have hpow : 51 < 9^2 := by decide
    exact zrTruncate 9 2 (by decide) d0 x (by omega) old
  have lift4 : ∀ x : Nat, x ≤ 51 → x ∈ (zrDigits 16 d1) → x ∈ (zrDigits 16 2) := by
    intro x hx old
    have hpow : 51 < 16^2 := by decide
    exact zrTruncate 16 2 (by decide) d1 x (by omega) old
  have lift5 : ∀ x : Nat, x ≤ 51 → x ∈ (zrDigits 27 d2) → x ∈ (zrDigits 27 2) := by
    intro x hx old
    have hpow : 51 < 27^2 := by decide
    exact zrTruncate 27 2 (by decide) d2 x (by omega) old
  have lift3 : ∀ z' : Nat, z' ≤ 51 → z' ∈ (zrSums (zrDigits 16 d1) (zrDigits 27 d2)) → z' ∈ (zrSums (zrDigits 16 2) (zrDigits 27 2)) := by
    intro z' hz hm
    rw [zrSums, List.mem_flatMap] at hm ⊢
    obtain ⟨x, hx, hmap⟩ := hm
    rw [List.mem_map] at hmap
    obtain ⟨y, hy, he⟩ := hmap
    refine ⟨x, lift4 x (by omega) hx, ?_⟩
    rw [List.mem_map]
    exact ⟨y, lift5 y (by omega) hy, he⟩
  have lift1 : ∀ z' : Nat, z' ≤ 51 → z' ∈ (zrSums (zrDigits 9 d0) (zrSums (zrDigits 16 d1) (zrDigits 27 d2))) → z' ∈ (zrSums (zrDigits 9 2) (zrSums (zrDigits 16 2) (zrDigits 27 2))) := by
    intro z' hz hm
    rw [zrSums, List.mem_flatMap] at hm ⊢
    obtain ⟨x, hx, hmap⟩ := hm
    rw [List.mem_map] at hmap
    obtain ⟨y, hy, he⟩ := hmap
    refine ⟨x, lift2 x (by omega) hx, ?_⟩
    rw [List.mem_map]
    exact ⟨y, lift3 y (by omega) hy, he⟩
  exact lift1 51 (by decide) hm
#print axioms cert_arity3_1_gap

theorem finite_arity3_2_gap : ¬ (65 ∈ (zrSums (zrDigits 11 2) (zrSums (zrDigits 19 2) (zrDigits 31 2)))) := by
  decide
#print axioms finite_arity3_2_gap

theorem cert_arity3_2_gap : ∀ (d0 d1 d2 : Nat), 65 ∉ (zrSums (zrDigits 11 d0) (zrSums (zrDigits 19 d1) (zrDigits 31 d2))) := by
  intro d0 d1 d2 hm
  have absence : 65 ∉ (zrSums (zrDigits 11 2) (zrSums (zrDigits 19 2) (zrDigits 31 2))) := by decide
  apply absence
  have lift2 : ∀ x : Nat, x ≤ 65 → x ∈ (zrDigits 11 d0) → x ∈ (zrDigits 11 2) := by
    intro x hx old
    have hpow : 65 < 11^2 := by decide
    exact zrTruncate 11 2 (by decide) d0 x (by omega) old
  have lift4 : ∀ x : Nat, x ≤ 65 → x ∈ (zrDigits 19 d1) → x ∈ (zrDigits 19 2) := by
    intro x hx old
    have hpow : 65 < 19^2 := by decide
    exact zrTruncate 19 2 (by decide) d1 x (by omega) old
  have lift5 : ∀ x : Nat, x ≤ 65 → x ∈ (zrDigits 31 d2) → x ∈ (zrDigits 31 2) := by
    intro x hx old
    have hpow : 65 < 31^2 := by decide
    exact zrTruncate 31 2 (by decide) d2 x (by omega) old
  have lift3 : ∀ z' : Nat, z' ≤ 65 → z' ∈ (zrSums (zrDigits 19 d1) (zrDigits 31 d2)) → z' ∈ (zrSums (zrDigits 19 2) (zrDigits 31 2)) := by
    intro z' hz hm
    rw [zrSums, List.mem_flatMap] at hm ⊢
    obtain ⟨x, hx, hmap⟩ := hm
    rw [List.mem_map] at hmap
    obtain ⟨y, hy, he⟩ := hmap
    refine ⟨x, lift4 x (by omega) hx, ?_⟩
    rw [List.mem_map]
    exact ⟨y, lift5 y (by omega) hy, he⟩
  have lift1 : ∀ z' : Nat, z' ≤ 65 → z' ∈ (zrSums (zrDigits 11 d0) (zrSums (zrDigits 19 d1) (zrDigits 31 d2))) → z' ∈ (zrSums (zrDigits 11 2) (zrSums (zrDigits 19 2) (zrDigits 31 2))) := by
    intro z' hz hm
    rw [zrSums, List.mem_flatMap] at hm ⊢
    obtain ⟨x, hx, hmap⟩ := hm
    rw [List.mem_map] at hmap
    obtain ⟨y, hy, he⟩ := hmap
    refine ⟨x, lift2 x (by omega) hx, ?_⟩
    rw [List.mem_map]
    exact ⟨y, lift3 y (by omega) hy, he⟩
  exact lift1 65 (by decide) hm
#print axioms cert_arity3_2_gap

theorem finite_arity3_3_gap : ¬ (85 ∈ (zrSums (zrSums (zrDigits 13 2) (zrDigits 22 2)) (zrDigits 37 2))) := by
  decide
#print axioms finite_arity3_3_gap

theorem cert_arity3_3_gap : ∀ (d0 d1 d2 : Nat), 85 ∉ (zrSums (zrSums (zrDigits 13 d0) (zrDigits 22 d1)) (zrDigits 37 d2)) := by
  intro d0 d1 d2 hm
  have absence : 85 ∉ (zrSums (zrSums (zrDigits 13 2) (zrDigits 22 2)) (zrDigits 37 2)) := by decide
  apply absence
  have lift3 : ∀ x : Nat, x ≤ 85 → x ∈ (zrDigits 13 d0) → x ∈ (zrDigits 13 2) := by
    intro x hx old
    have hpow : 85 < 13^2 := by decide
    exact zrTruncate 13 2 (by decide) d0 x (by omega) old
  have lift4 : ∀ x : Nat, x ≤ 85 → x ∈ (zrDigits 22 d1) → x ∈ (zrDigits 22 2) := by
    intro x hx old
    have hpow : 85 < 22^2 := by decide
    exact zrTruncate 22 2 (by decide) d1 x (by omega) old
  have lift2 : ∀ z' : Nat, z' ≤ 85 → z' ∈ (zrSums (zrDigits 13 d0) (zrDigits 22 d1)) → z' ∈ (zrSums (zrDigits 13 2) (zrDigits 22 2)) := by
    intro z' hz hm
    rw [zrSums, List.mem_flatMap] at hm ⊢
    obtain ⟨x, hx, hmap⟩ := hm
    rw [List.mem_map] at hmap
    obtain ⟨y, hy, he⟩ := hmap
    refine ⟨x, lift3 x (by omega) hx, ?_⟩
    rw [List.mem_map]
    exact ⟨y, lift4 y (by omega) hy, he⟩
  have lift5 : ∀ x : Nat, x ≤ 85 → x ∈ (zrDigits 37 d2) → x ∈ (zrDigits 37 2) := by
    intro x hx old
    have hpow : 85 < 37^2 := by decide
    exact zrTruncate 37 2 (by decide) d2 x (by omega) old
  have lift1 : ∀ z' : Nat, z' ≤ 85 → z' ∈ (zrSums (zrSums (zrDigits 13 d0) (zrDigits 22 d1)) (zrDigits 37 d2)) → z' ∈ (zrSums (zrSums (zrDigits 13 2) (zrDigits 22 2)) (zrDigits 37 2)) := by
    intro z' hz hm
    rw [zrSums, List.mem_flatMap] at hm ⊢
    obtain ⟨x, hx, hmap⟩ := hm
    rw [List.mem_map] at hmap
    obtain ⟨y, hy, he⟩ := hmap
    refine ⟨x, lift2 x (by omega) hx, ?_⟩
    rw [List.mem_map]
    exact ⟨y, lift5 y (by omega) hy, he⟩
  exact lift1 85 (by decide) hm
#print axioms cert_arity3_3_gap

theorem finite_arity3_3_present : (40 ∈ (zrSums (zrSums (zrDigits 13 2) (zrDigits 22 2)) (zrDigits 37 2))) := by
  decide
#print axioms finite_arity3_3_present

theorem finite_arity4_4_gap : ¬ (81 ∈ (zrSums (zrSums (zrDigits 13 2) (zrDigits 23 2)) (zrSums (zrDigits 37 2) (zrDigits 53 2)))) := by
  decide
#print axioms finite_arity4_4_gap

theorem cert_arity4_4_gap : ∀ (d0 d1 d2 d3 : Nat), 81 ∉ (zrSums (zrSums (zrDigits 13 d0) (zrDigits 23 d1)) (zrSums (zrDigits 37 d2) (zrDigits 53 d3))) := by
  intro d0 d1 d2 d3 hm
  have absence : 81 ∉ (zrSums (zrSums (zrDigits 13 2) (zrDigits 23 2)) (zrSums (zrDigits 37 2) (zrDigits 53 2))) := by decide
  apply absence
  have lift3 : ∀ x : Nat, x ≤ 81 → x ∈ (zrDigits 13 d0) → x ∈ (zrDigits 13 2) := by
    intro x hx old
    have hpow : 81 < 13^2 := by decide
    exact zrTruncate 13 2 (by decide) d0 x (by omega) old
  have lift4 : ∀ x : Nat, x ≤ 81 → x ∈ (zrDigits 23 d1) → x ∈ (zrDigits 23 2) := by
    intro x hx old
    have hpow : 81 < 23^2 := by decide
    exact zrTruncate 23 2 (by decide) d1 x (by omega) old
  have lift2 : ∀ z' : Nat, z' ≤ 81 → z' ∈ (zrSums (zrDigits 13 d0) (zrDigits 23 d1)) → z' ∈ (zrSums (zrDigits 13 2) (zrDigits 23 2)) := by
    intro z' hz hm
    rw [zrSums, List.mem_flatMap] at hm ⊢
    obtain ⟨x, hx, hmap⟩ := hm
    rw [List.mem_map] at hmap
    obtain ⟨y, hy, he⟩ := hmap
    refine ⟨x, lift3 x (by omega) hx, ?_⟩
    rw [List.mem_map]
    exact ⟨y, lift4 y (by omega) hy, he⟩
  have lift6 : ∀ x : Nat, x ≤ 81 → x ∈ (zrDigits 37 d2) → x ∈ (zrDigits 37 2) := by
    intro x hx old
    have hpow : 81 < 37^2 := by decide
    exact zrTruncate 37 2 (by decide) d2 x (by omega) old
  have lift7 : ∀ x : Nat, x ≤ 81 → x ∈ (zrDigits 53 d3) → x ∈ (zrDigits 53 2) := by
    intro x hx old
    have hpow : 81 < 53^2 := by decide
    exact zrTruncate 53 2 (by decide) d3 x (by omega) old
  have lift5 : ∀ z' : Nat, z' ≤ 81 → z' ∈ (zrSums (zrDigits 37 d2) (zrDigits 53 d3)) → z' ∈ (zrSums (zrDigits 37 2) (zrDigits 53 2)) := by
    intro z' hz hm
    rw [zrSums, List.mem_flatMap] at hm ⊢
    obtain ⟨x, hx, hmap⟩ := hm
    rw [List.mem_map] at hmap
    obtain ⟨y, hy, he⟩ := hmap
    refine ⟨x, lift6 x (by omega) hx, ?_⟩
    rw [List.mem_map]
    exact ⟨y, lift7 y (by omega) hy, he⟩
  have lift1 : ∀ z' : Nat, z' ≤ 81 → z' ∈ (zrSums (zrSums (zrDigits 13 d0) (zrDigits 23 d1)) (zrSums (zrDigits 37 d2) (zrDigits 53 d3))) → z' ∈ (zrSums (zrSums (zrDigits 13 2) (zrDigits 23 2)) (zrSums (zrDigits 37 2) (zrDigits 53 2))) := by
    intro z' hz hm
    rw [zrSums, List.mem_flatMap] at hm ⊢
    obtain ⟨x, hx, hmap⟩ := hm
    rw [List.mem_map] at hmap
    obtain ⟨y, hy, he⟩ := hmap
    refine ⟨x, lift2 x (by omega) hx, ?_⟩
    rw [List.mem_map]
    exact ⟨y, lift5 y (by omega) hy, he⟩
  exact lift1 81 (by decide) hm
#print axioms cert_arity4_4_gap

theorem finite_arity4_5_gap : ¬ (98 ∈ (zrSums (zrSums (zrSums (zrDigits 14 2) (zrDigits 24 2)) (zrDigits 38 2)) (zrDigits 54 2))) := by
  decide
#print axioms finite_arity4_5_gap

theorem cert_arity4_5_gap : ∀ (d0 d1 d2 d3 : Nat), 98 ∉ (zrSums (zrSums (zrSums (zrDigits 14 d0) (zrDigits 24 d1)) (zrDigits 38 d2)) (zrDigits 54 d3)) := by
  intro d0 d1 d2 d3 hm
  have absence : 98 ∉ (zrSums (zrSums (zrSums (zrDigits 14 2) (zrDigits 24 2)) (zrDigits 38 2)) (zrDigits 54 2)) := by decide
  apply absence
  have lift4 : ∀ x : Nat, x ≤ 98 → x ∈ (zrDigits 14 d0) → x ∈ (zrDigits 14 2) := by
    intro x hx old
    have hpow : 98 < 14^2 := by decide
    exact zrTruncate 14 2 (by decide) d0 x (by omega) old
  have lift5 : ∀ x : Nat, x ≤ 98 → x ∈ (zrDigits 24 d1) → x ∈ (zrDigits 24 2) := by
    intro x hx old
    have hpow : 98 < 24^2 := by decide
    exact zrTruncate 24 2 (by decide) d1 x (by omega) old
  have lift3 : ∀ z' : Nat, z' ≤ 98 → z' ∈ (zrSums (zrDigits 14 d0) (zrDigits 24 d1)) → z' ∈ (zrSums (zrDigits 14 2) (zrDigits 24 2)) := by
    intro z' hz hm
    rw [zrSums, List.mem_flatMap] at hm ⊢
    obtain ⟨x, hx, hmap⟩ := hm
    rw [List.mem_map] at hmap
    obtain ⟨y, hy, he⟩ := hmap
    refine ⟨x, lift4 x (by omega) hx, ?_⟩
    rw [List.mem_map]
    exact ⟨y, lift5 y (by omega) hy, he⟩
  have lift6 : ∀ x : Nat, x ≤ 98 → x ∈ (zrDigits 38 d2) → x ∈ (zrDigits 38 2) := by
    intro x hx old
    have hpow : 98 < 38^2 := by decide
    exact zrTruncate 38 2 (by decide) d2 x (by omega) old
  have lift2 : ∀ z' : Nat, z' ≤ 98 → z' ∈ (zrSums (zrSums (zrDigits 14 d0) (zrDigits 24 d1)) (zrDigits 38 d2)) → z' ∈ (zrSums (zrSums (zrDigits 14 2) (zrDigits 24 2)) (zrDigits 38 2)) := by
    intro z' hz hm
    rw [zrSums, List.mem_flatMap] at hm ⊢
    obtain ⟨x, hx, hmap⟩ := hm
    rw [List.mem_map] at hmap
    obtain ⟨y, hy, he⟩ := hmap
    refine ⟨x, lift3 x (by omega) hx, ?_⟩
    rw [List.mem_map]
    exact ⟨y, lift6 y (by omega) hy, he⟩
  have lift7 : ∀ x : Nat, x ≤ 98 → x ∈ (zrDigits 54 d3) → x ∈ (zrDigits 54 2) := by
    intro x hx old
    have hpow : 98 < 54^2 := by decide
    exact zrTruncate 54 2 (by decide) d3 x (by omega) old
  have lift1 : ∀ z' : Nat, z' ≤ 98 → z' ∈ (zrSums (zrSums (zrSums (zrDigits 14 d0) (zrDigits 24 d1)) (zrDigits 38 d2)) (zrDigits 54 d3)) → z' ∈ (zrSums (zrSums (zrSums (zrDigits 14 2) (zrDigits 24 2)) (zrDigits 38 2)) (zrDigits 54 2)) := by
    intro z' hz hm
    rw [zrSums, List.mem_flatMap] at hm ⊢
    obtain ⟨x, hx, hmap⟩ := hm
    rw [List.mem_map] at hmap
    obtain ⟨y, hy, he⟩ := hmap
    refine ⟨x, lift2 x (by omega) hx, ?_⟩
    rw [List.mem_map]
    exact ⟨y, lift7 y (by omega) hy, he⟩
  exact lift1 98 (by decide) hm
#print axioms cert_arity4_5_gap

theorem finite_arity4_6_gap : ¬ (85 ∈ (zrSums (zrDigits 17 2) (zrSums (zrDigits 29 2) (zrSums (zrDigits 43 2) (zrDigits 71 2))))) := by
  decide
#print axioms finite_arity4_6_gap

theorem cert_arity4_6_gap : ∀ (d0 d1 d2 d3 : Nat), 85 ∉ (zrSums (zrDigits 17 d0) (zrSums (zrDigits 29 d1) (zrSums (zrDigits 43 d2) (zrDigits 71 d3)))) := by
  intro d0 d1 d2 d3 hm
  have absence : 85 ∉ (zrSums (zrDigits 17 2) (zrSums (zrDigits 29 2) (zrSums (zrDigits 43 2) (zrDigits 71 2)))) := by decide
  apply absence
  have lift2 : ∀ x : Nat, x ≤ 85 → x ∈ (zrDigits 17 d0) → x ∈ (zrDigits 17 2) := by
    intro x hx old
    have hpow : 85 < 17^2 := by decide
    exact zrTruncate 17 2 (by decide) d0 x (by omega) old
  have lift4 : ∀ x : Nat, x ≤ 85 → x ∈ (zrDigits 29 d1) → x ∈ (zrDigits 29 2) := by
    intro x hx old
    have hpow : 85 < 29^2 := by decide
    exact zrTruncate 29 2 (by decide) d1 x (by omega) old
  have lift6 : ∀ x : Nat, x ≤ 85 → x ∈ (zrDigits 43 d2) → x ∈ (zrDigits 43 2) := by
    intro x hx old
    have hpow : 85 < 43^2 := by decide
    exact zrTruncate 43 2 (by decide) d2 x (by omega) old
  have lift7 : ∀ x : Nat, x ≤ 85 → x ∈ (zrDigits 71 d3) → x ∈ (zrDigits 71 2) := by
    intro x hx old
    have hpow : 85 < 71^2 := by decide
    exact zrTruncate 71 2 (by decide) d3 x (by omega) old
  have lift5 : ∀ z' : Nat, z' ≤ 85 → z' ∈ (zrSums (zrDigits 43 d2) (zrDigits 71 d3)) → z' ∈ (zrSums (zrDigits 43 2) (zrDigits 71 2)) := by
    intro z' hz hm
    rw [zrSums, List.mem_flatMap] at hm ⊢
    obtain ⟨x, hx, hmap⟩ := hm
    rw [List.mem_map] at hmap
    obtain ⟨y, hy, he⟩ := hmap
    refine ⟨x, lift6 x (by omega) hx, ?_⟩
    rw [List.mem_map]
    exact ⟨y, lift7 y (by omega) hy, he⟩
  have lift3 : ∀ z' : Nat, z' ≤ 85 → z' ∈ (zrSums (zrDigits 29 d1) (zrSums (zrDigits 43 d2) (zrDigits 71 d3))) → z' ∈ (zrSums (zrDigits 29 2) (zrSums (zrDigits 43 2) (zrDigits 71 2))) := by
    intro z' hz hm
    rw [zrSums, List.mem_flatMap] at hm ⊢
    obtain ⟨x, hx, hmap⟩ := hm
    rw [List.mem_map] at hmap
    obtain ⟨y, hy, he⟩ := hmap
    refine ⟨x, lift4 x (by omega) hx, ?_⟩
    rw [List.mem_map]
    exact ⟨y, lift5 y (by omega) hy, he⟩
  have lift1 : ∀ z' : Nat, z' ≤ 85 → z' ∈ (zrSums (zrDigits 17 d0) (zrSums (zrDigits 29 d1) (zrSums (zrDigits 43 d2) (zrDigits 71 d3)))) → z' ∈ (zrSums (zrDigits 17 2) (zrSums (zrDigits 29 2) (zrSums (zrDigits 43 2) (zrDigits 71 2)))) := by
    intro z' hz hm
    rw [zrSums, List.mem_flatMap] at hm ⊢
    obtain ⟨x, hx, hmap⟩ := hm
    rw [List.mem_map] at hmap
    obtain ⟨y, hy, he⟩ := hmap
    refine ⟨x, lift2 x (by omega) hx, ?_⟩
    rw [List.mem_map]
    exact ⟨y, lift3 y (by omega) hy, he⟩
  exact lift1 85 (by decide) hm
#print axioms cert_arity4_6_gap

theorem finite_arity4_6_present : (74 ∈ (zrSums (zrDigits 17 2) (zrSums (zrDigits 29 2) (zrSums (zrDigits 43 2) (zrDigits 71 2))))) := by
  decide
#print axioms finite_arity4_6_present

theorem finite_arity4_7_gap : ¬ (89 ∈ (zrSums (zrSums (zrDigits 19 2) (zrDigits 32 2)) (zrSums (zrDigits 47 2) (zrDigits 73 2)))) := by
  decide
#print axioms finite_arity4_7_gap

theorem cert_arity4_7_gap : ∀ (d0 d1 d2 d3 : Nat), 89 ∉ (zrSums (zrSums (zrDigits 19 d0) (zrDigits 32 d1)) (zrSums (zrDigits 47 d2) (zrDigits 73 d3))) := by
  intro d0 d1 d2 d3 hm
  have absence : 89 ∉ (zrSums (zrSums (zrDigits 19 2) (zrDigits 32 2)) (zrSums (zrDigits 47 2) (zrDigits 73 2))) := by decide
  apply absence
  have lift3 : ∀ x : Nat, x ≤ 89 → x ∈ (zrDigits 19 d0) → x ∈ (zrDigits 19 2) := by
    intro x hx old
    have hpow : 89 < 19^2 := by decide
    exact zrTruncate 19 2 (by decide) d0 x (by omega) old
  have lift4 : ∀ x : Nat, x ≤ 89 → x ∈ (zrDigits 32 d1) → x ∈ (zrDigits 32 2) := by
    intro x hx old
    have hpow : 89 < 32^2 := by decide
    exact zrTruncate 32 2 (by decide) d1 x (by omega) old
  have lift2 : ∀ z' : Nat, z' ≤ 89 → z' ∈ (zrSums (zrDigits 19 d0) (zrDigits 32 d1)) → z' ∈ (zrSums (zrDigits 19 2) (zrDigits 32 2)) := by
    intro z' hz hm
    rw [zrSums, List.mem_flatMap] at hm ⊢
    obtain ⟨x, hx, hmap⟩ := hm
    rw [List.mem_map] at hmap
    obtain ⟨y, hy, he⟩ := hmap
    refine ⟨x, lift3 x (by omega) hx, ?_⟩
    rw [List.mem_map]
    exact ⟨y, lift4 y (by omega) hy, he⟩
  have lift6 : ∀ x : Nat, x ≤ 89 → x ∈ (zrDigits 47 d2) → x ∈ (zrDigits 47 2) := by
    intro x hx old
    have hpow : 89 < 47^2 := by decide
    exact zrTruncate 47 2 (by decide) d2 x (by omega) old
  have lift7 : ∀ x : Nat, x ≤ 89 → x ∈ (zrDigits 73 d3) → x ∈ (zrDigits 73 2) := by
    intro x hx old
    have hpow : 89 < 73^2 := by decide
    exact zrTruncate 73 2 (by decide) d3 x (by omega) old
  have lift5 : ∀ z' : Nat, z' ≤ 89 → z' ∈ (zrSums (zrDigits 47 d2) (zrDigits 73 d3)) → z' ∈ (zrSums (zrDigits 47 2) (zrDigits 73 2)) := by
    intro z' hz hm
    rw [zrSums, List.mem_flatMap] at hm ⊢
    obtain ⟨x, hx, hmap⟩ := hm
    rw [List.mem_map] at hmap
    obtain ⟨y, hy, he⟩ := hmap
    refine ⟨x, lift6 x (by omega) hx, ?_⟩
    rw [List.mem_map]
    exact ⟨y, lift7 y (by omega) hy, he⟩
  have lift1 : ∀ z' : Nat, z' ≤ 89 → z' ∈ (zrSums (zrSums (zrDigits 19 d0) (zrDigits 32 d1)) (zrSums (zrDigits 47 d2) (zrDigits 73 d3))) → z' ∈ (zrSums (zrSums (zrDigits 19 2) (zrDigits 32 2)) (zrSums (zrDigits 47 2) (zrDigits 73 2))) := by
    intro z' hz hm
    rw [zrSums, List.mem_flatMap] at hm ⊢
    obtain ⟨x, hx, hmap⟩ := hm
    rw [List.mem_map] at hmap
    obtain ⟨y, hy, he⟩ := hmap
    refine ⟨x, lift2 x (by omega) hx, ?_⟩
    rw [List.mem_map]
    exact ⟨y, lift5 y (by omega) hy, he⟩
  exact lift1 89 (by decide) hm
#print axioms cert_arity4_7_gap

theorem finite_arity5_8_gap : ¬ (132 ∈ (zrSums (zrSums (zrDigits 19 2) (zrDigits 31 2)) (zrSums (zrDigits 47 2) (zrSums (zrDigits 67 2) (zrDigits 89 2))))) := by
  decide
#print axioms finite_arity5_8_gap

theorem cert_arity5_8_gap : ∀ (d0 d1 d2 d3 d4 : Nat), 132 ∉ (zrSums (zrSums (zrDigits 19 d0) (zrDigits 31 d1)) (zrSums (zrDigits 47 d2) (zrSums (zrDigits 67 d3) (zrDigits 89 d4)))) := by
  intro d0 d1 d2 d3 d4 hm
  have absence : 132 ∉ (zrSums (zrSums (zrDigits 19 2) (zrDigits 31 2)) (zrSums (zrDigits 47 2) (zrSums (zrDigits 67 2) (zrDigits 89 2)))) := by decide
  apply absence
  have lift3 : ∀ x : Nat, x ≤ 132 → x ∈ (zrDigits 19 d0) → x ∈ (zrDigits 19 2) := by
    intro x hx old
    have hpow : 132 < 19^2 := by decide
    exact zrTruncate 19 2 (by decide) d0 x (by omega) old
  have lift4 : ∀ x : Nat, x ≤ 132 → x ∈ (zrDigits 31 d1) → x ∈ (zrDigits 31 2) := by
    intro x hx old
    have hpow : 132 < 31^2 := by decide
    exact zrTruncate 31 2 (by decide) d1 x (by omega) old
  have lift2 : ∀ z' : Nat, z' ≤ 132 → z' ∈ (zrSums (zrDigits 19 d0) (zrDigits 31 d1)) → z' ∈ (zrSums (zrDigits 19 2) (zrDigits 31 2)) := by
    intro z' hz hm
    rw [zrSums, List.mem_flatMap] at hm ⊢
    obtain ⟨x, hx, hmap⟩ := hm
    rw [List.mem_map] at hmap
    obtain ⟨y, hy, he⟩ := hmap
    refine ⟨x, lift3 x (by omega) hx, ?_⟩
    rw [List.mem_map]
    exact ⟨y, lift4 y (by omega) hy, he⟩
  have lift6 : ∀ x : Nat, x ≤ 132 → x ∈ (zrDigits 47 d2) → x ∈ (zrDigits 47 2) := by
    intro x hx old
    have hpow : 132 < 47^2 := by decide
    exact zrTruncate 47 2 (by decide) d2 x (by omega) old
  have lift8 : ∀ x : Nat, x ≤ 132 → x ∈ (zrDigits 67 d3) → x ∈ (zrDigits 67 2) := by
    intro x hx old
    have hpow : 132 < 67^2 := by decide
    exact zrTruncate 67 2 (by decide) d3 x (by omega) old
  have lift9 : ∀ x : Nat, x ≤ 132 → x ∈ (zrDigits 89 d4) → x ∈ (zrDigits 89 2) := by
    intro x hx old
    have hpow : 132 < 89^2 := by decide
    exact zrTruncate 89 2 (by decide) d4 x (by omega) old
  have lift7 : ∀ z' : Nat, z' ≤ 132 → z' ∈ (zrSums (zrDigits 67 d3) (zrDigits 89 d4)) → z' ∈ (zrSums (zrDigits 67 2) (zrDigits 89 2)) := by
    intro z' hz hm
    rw [zrSums, List.mem_flatMap] at hm ⊢
    obtain ⟨x, hx, hmap⟩ := hm
    rw [List.mem_map] at hmap
    obtain ⟨y, hy, he⟩ := hmap
    refine ⟨x, lift8 x (by omega) hx, ?_⟩
    rw [List.mem_map]
    exact ⟨y, lift9 y (by omega) hy, he⟩
  have lift5 : ∀ z' : Nat, z' ≤ 132 → z' ∈ (zrSums (zrDigits 47 d2) (zrSums (zrDigits 67 d3) (zrDigits 89 d4))) → z' ∈ (zrSums (zrDigits 47 2) (zrSums (zrDigits 67 2) (zrDigits 89 2))) := by
    intro z' hz hm
    rw [zrSums, List.mem_flatMap] at hm ⊢
    obtain ⟨x, hx, hmap⟩ := hm
    rw [List.mem_map] at hmap
    obtain ⟨y, hy, he⟩ := hmap
    refine ⟨x, lift6 x (by omega) hx, ?_⟩
    rw [List.mem_map]
    exact ⟨y, lift7 y (by omega) hy, he⟩
  have lift1 : ∀ z' : Nat, z' ≤ 132 → z' ∈ (zrSums (zrSums (zrDigits 19 d0) (zrDigits 31 d1)) (zrSums (zrDigits 47 d2) (zrSums (zrDigits 67 d3) (zrDigits 89 d4)))) → z' ∈ (zrSums (zrSums (zrDigits 19 2) (zrDigits 31 2)) (zrSums (zrDigits 47 2) (zrSums (zrDigits 67 2) (zrDigits 89 2)))) := by
    intro z' hz hm
    rw [zrSums, List.mem_flatMap] at hm ⊢
    obtain ⟨x, hx, hmap⟩ := hm
    rw [List.mem_map] at hmap
    obtain ⟨y, hy, he⟩ := hmap
    refine ⟨x, lift2 x (by omega) hx, ?_⟩
    rw [List.mem_map]
    exact ⟨y, lift5 y (by omega) hy, he⟩
  exact lift1 132 (by decide) hm
#print axioms cert_arity5_8_gap

theorem finite_arity5_9_gap : ¬ (103 ∈ (zrSums (zrSums (zrSums (zrSums (zrDigits 20 2) (zrDigits 34 2)) (zrDigits 51 2)) (zrDigits 73 2)) (zrDigits 97 2))) := by
  decide
#print axioms finite_arity5_9_gap

theorem cert_arity5_9_gap : ∀ (d0 d1 d2 d3 d4 : Nat), 103 ∉ (zrSums (zrSums (zrSums (zrSums (zrDigits 20 d0) (zrDigits 34 d1)) (zrDigits 51 d2)) (zrDigits 73 d3)) (zrDigits 97 d4)) := by
  intro d0 d1 d2 d3 d4 hm
  have absence : 103 ∉ (zrSums (zrSums (zrSums (zrSums (zrDigits 20 2) (zrDigits 34 2)) (zrDigits 51 2)) (zrDigits 73 2)) (zrDigits 97 2)) := by decide
  apply absence
  have lift5 : ∀ x : Nat, x ≤ 103 → x ∈ (zrDigits 20 d0) → x ∈ (zrDigits 20 2) := by
    intro x hx old
    have hpow : 103 < 20^2 := by decide
    exact zrTruncate 20 2 (by decide) d0 x (by omega) old
  have lift6 : ∀ x : Nat, x ≤ 103 → x ∈ (zrDigits 34 d1) → x ∈ (zrDigits 34 2) := by
    intro x hx old
    have hpow : 103 < 34^2 := by decide
    exact zrTruncate 34 2 (by decide) d1 x (by omega) old
  have lift4 : ∀ z' : Nat, z' ≤ 103 → z' ∈ (zrSums (zrDigits 20 d0) (zrDigits 34 d1)) → z' ∈ (zrSums (zrDigits 20 2) (zrDigits 34 2)) := by
    intro z' hz hm
    rw [zrSums, List.mem_flatMap] at hm ⊢
    obtain ⟨x, hx, hmap⟩ := hm
    rw [List.mem_map] at hmap
    obtain ⟨y, hy, he⟩ := hmap
    refine ⟨x, lift5 x (by omega) hx, ?_⟩
    rw [List.mem_map]
    exact ⟨y, lift6 y (by omega) hy, he⟩
  have lift7 : ∀ x : Nat, x ≤ 103 → x ∈ (zrDigits 51 d2) → x ∈ (zrDigits 51 2) := by
    intro x hx old
    have hpow : 103 < 51^2 := by decide
    exact zrTruncate 51 2 (by decide) d2 x (by omega) old
  have lift3 : ∀ z' : Nat, z' ≤ 103 → z' ∈ (zrSums (zrSums (zrDigits 20 d0) (zrDigits 34 d1)) (zrDigits 51 d2)) → z' ∈ (zrSums (zrSums (zrDigits 20 2) (zrDigits 34 2)) (zrDigits 51 2)) := by
    intro z' hz hm
    rw [zrSums, List.mem_flatMap] at hm ⊢
    obtain ⟨x, hx, hmap⟩ := hm
    rw [List.mem_map] at hmap
    obtain ⟨y, hy, he⟩ := hmap
    refine ⟨x, lift4 x (by omega) hx, ?_⟩
    rw [List.mem_map]
    exact ⟨y, lift7 y (by omega) hy, he⟩
  have lift8 : ∀ x : Nat, x ≤ 103 → x ∈ (zrDigits 73 d3) → x ∈ (zrDigits 73 2) := by
    intro x hx old
    have hpow : 103 < 73^2 := by decide
    exact zrTruncate 73 2 (by decide) d3 x (by omega) old
  have lift2 : ∀ z' : Nat, z' ≤ 103 → z' ∈ (zrSums (zrSums (zrSums (zrDigits 20 d0) (zrDigits 34 d1)) (zrDigits 51 d2)) (zrDigits 73 d3)) → z' ∈ (zrSums (zrSums (zrSums (zrDigits 20 2) (zrDigits 34 2)) (zrDigits 51 2)) (zrDigits 73 2)) := by
    intro z' hz hm
    rw [zrSums, List.mem_flatMap] at hm ⊢
    obtain ⟨x, hx, hmap⟩ := hm
    rw [List.mem_map] at hmap
    obtain ⟨y, hy, he⟩ := hmap
    refine ⟨x, lift3 x (by omega) hx, ?_⟩
    rw [List.mem_map]
    exact ⟨y, lift8 y (by omega) hy, he⟩
  have lift9 : ∀ x : Nat, x ≤ 103 → x ∈ (zrDigits 97 d4) → x ∈ (zrDigits 97 2) := by
    intro x hx old
    have hpow : 103 < 97^2 := by decide
    exact zrTruncate 97 2 (by decide) d4 x (by omega) old
  have lift1 : ∀ z' : Nat, z' ≤ 103 → z' ∈ (zrSums (zrSums (zrSums (zrSums (zrDigits 20 d0) (zrDigits 34 d1)) (zrDigits 51 d2)) (zrDigits 73 d3)) (zrDigits 97 d4)) → z' ∈ (zrSums (zrSums (zrSums (zrSums (zrDigits 20 2) (zrDigits 34 2)) (zrDigits 51 2)) (zrDigits 73 2)) (zrDigits 97 2)) := by
    intro z' hz hm
    rw [zrSums, List.mem_flatMap] at hm ⊢
    obtain ⟨x, hx, hmap⟩ := hm
    rw [List.mem_map] at hmap
    obtain ⟨y, hy, he⟩ := hmap
    refine ⟨x, lift2 x (by omega) hx, ?_⟩
    rw [List.mem_map]
    exact ⟨y, lift9 y (by omega) hy, he⟩
  exact lift1 103 (by decide) hm
#print axioms cert_arity5_9_gap

theorem finite_arity5_9_present : (128 ∈ (zrSums (zrSums (zrSums (zrSums (zrDigits 20 2) (zrDigits 34 2)) (zrDigits 51 2)) (zrDigits 73 2)) (zrDigits 97 2))) := by
  decide
#print axioms finite_arity5_9_present

theorem finite_arity5_10_gap : ¬ (140 ∈ (zrSums (zrDigits 23 2) (zrSums (zrDigits 37 2) (zrSums (zrDigits 59 2) (zrSums (zrDigits 83 2) (zrDigits 107 2)))))) := by
  decide
#print axioms finite_arity5_10_gap

theorem cert_arity5_10_gap : ∀ (d0 d1 d2 d3 d4 : Nat), 140 ∉ (zrSums (zrDigits 23 d0) (zrSums (zrDigits 37 d1) (zrSums (zrDigits 59 d2) (zrSums (zrDigits 83 d3) (zrDigits 107 d4))))) := by
  intro d0 d1 d2 d3 d4 hm
  have absence : 140 ∉ (zrSums (zrDigits 23 2) (zrSums (zrDigits 37 2) (zrSums (zrDigits 59 2) (zrSums (zrDigits 83 2) (zrDigits 107 2))))) := by decide
  apply absence
  have lift2 : ∀ x : Nat, x ≤ 140 → x ∈ (zrDigits 23 d0) → x ∈ (zrDigits 23 2) := by
    intro x hx old
    have hpow : 140 < 23^2 := by decide
    exact zrTruncate 23 2 (by decide) d0 x (by omega) old
  have lift4 : ∀ x : Nat, x ≤ 140 → x ∈ (zrDigits 37 d1) → x ∈ (zrDigits 37 2) := by
    intro x hx old
    have hpow : 140 < 37^2 := by decide
    exact zrTruncate 37 2 (by decide) d1 x (by omega) old
  have lift6 : ∀ x : Nat, x ≤ 140 → x ∈ (zrDigits 59 d2) → x ∈ (zrDigits 59 2) := by
    intro x hx old
    have hpow : 140 < 59^2 := by decide
    exact zrTruncate 59 2 (by decide) d2 x (by omega) old
  have lift8 : ∀ x : Nat, x ≤ 140 → x ∈ (zrDigits 83 d3) → x ∈ (zrDigits 83 2) := by
    intro x hx old
    have hpow : 140 < 83^2 := by decide
    exact zrTruncate 83 2 (by decide) d3 x (by omega) old
  have lift9 : ∀ x : Nat, x ≤ 140 → x ∈ (zrDigits 107 d4) → x ∈ (zrDigits 107 2) := by
    intro x hx old
    have hpow : 140 < 107^2 := by decide
    exact zrTruncate 107 2 (by decide) d4 x (by omega) old
  have lift7 : ∀ z' : Nat, z' ≤ 140 → z' ∈ (zrSums (zrDigits 83 d3) (zrDigits 107 d4)) → z' ∈ (zrSums (zrDigits 83 2) (zrDigits 107 2)) := by
    intro z' hz hm
    rw [zrSums, List.mem_flatMap] at hm ⊢
    obtain ⟨x, hx, hmap⟩ := hm
    rw [List.mem_map] at hmap
    obtain ⟨y, hy, he⟩ := hmap
    refine ⟨x, lift8 x (by omega) hx, ?_⟩
    rw [List.mem_map]
    exact ⟨y, lift9 y (by omega) hy, he⟩
  have lift5 : ∀ z' : Nat, z' ≤ 140 → z' ∈ (zrSums (zrDigits 59 d2) (zrSums (zrDigits 83 d3) (zrDigits 107 d4))) → z' ∈ (zrSums (zrDigits 59 2) (zrSums (zrDigits 83 2) (zrDigits 107 2))) := by
    intro z' hz hm
    rw [zrSums, List.mem_flatMap] at hm ⊢
    obtain ⟨x, hx, hmap⟩ := hm
    rw [List.mem_map] at hmap
    obtain ⟨y, hy, he⟩ := hmap
    refine ⟨x, lift6 x (by omega) hx, ?_⟩
    rw [List.mem_map]
    exact ⟨y, lift7 y (by omega) hy, he⟩
  have lift3 : ∀ z' : Nat, z' ≤ 140 → z' ∈ (zrSums (zrDigits 37 d1) (zrSums (zrDigits 59 d2) (zrSums (zrDigits 83 d3) (zrDigits 107 d4)))) → z' ∈ (zrSums (zrDigits 37 2) (zrSums (zrDigits 59 2) (zrSums (zrDigits 83 2) (zrDigits 107 2)))) := by
    intro z' hz hm
    rw [zrSums, List.mem_flatMap] at hm ⊢
    obtain ⟨x, hx, hmap⟩ := hm
    rw [List.mem_map] at hmap
    obtain ⟨y, hy, he⟩ := hmap
    refine ⟨x, lift4 x (by omega) hx, ?_⟩
    rw [List.mem_map]
    exact ⟨y, lift5 y (by omega) hy, he⟩
  have lift1 : ∀ z' : Nat, z' ≤ 140 → z' ∈ (zrSums (zrDigits 23 d0) (zrSums (zrDigits 37 d1) (zrSums (zrDigits 59 d2) (zrSums (zrDigits 83 d3) (zrDigits 107 d4))))) → z' ∈ (zrSums (zrDigits 23 2) (zrSums (zrDigits 37 2) (zrSums (zrDigits 59 2) (zrSums (zrDigits 83 2) (zrDigits 107 2))))) := by
    intro z' hz hm
    rw [zrSums, List.mem_flatMap] at hm ⊢
    obtain ⟨x, hx, hmap⟩ := hm
    rw [List.mem_map] at hmap
    obtain ⟨y, hy, he⟩ := hmap
    refine ⟨x, lift2 x (by omega) hx, ?_⟩
    rw [List.mem_map]
    exact ⟨y, lift3 y (by omega) hy, he⟩
  exact lift1 140 (by decide) hm
#print axioms cert_arity5_10_gap

theorem finite_arity5_11_gap : ¬ (148 ∈ (zrSums (zrSums (zrDigits 29 2) (zrDigits 41 2)) (zrSums (zrDigits 61 2) (zrSums (zrDigits 89 2) (zrDigits 113 2))))) := by
  decide
#print axioms finite_arity5_11_gap

theorem cert_arity5_11_gap : ∀ (d0 d1 d2 d3 d4 : Nat), 148 ∉ (zrSums (zrSums (zrDigits 29 d0) (zrDigits 41 d1)) (zrSums (zrDigits 61 d2) (zrSums (zrDigits 89 d3) (zrDigits 113 d4)))) := by
  intro d0 d1 d2 d3 d4 hm
  have absence : 148 ∉ (zrSums (zrSums (zrDigits 29 2) (zrDigits 41 2)) (zrSums (zrDigits 61 2) (zrSums (zrDigits 89 2) (zrDigits 113 2)))) := by decide
  apply absence
  have lift3 : ∀ x : Nat, x ≤ 148 → x ∈ (zrDigits 29 d0) → x ∈ (zrDigits 29 2) := by
    intro x hx old
    have hpow : 148 < 29^2 := by decide
    exact zrTruncate 29 2 (by decide) d0 x (by omega) old
  have lift4 : ∀ x : Nat, x ≤ 148 → x ∈ (zrDigits 41 d1) → x ∈ (zrDigits 41 2) := by
    intro x hx old
    have hpow : 148 < 41^2 := by decide
    exact zrTruncate 41 2 (by decide) d1 x (by omega) old
  have lift2 : ∀ z' : Nat, z' ≤ 148 → z' ∈ (zrSums (zrDigits 29 d0) (zrDigits 41 d1)) → z' ∈ (zrSums (zrDigits 29 2) (zrDigits 41 2)) := by
    intro z' hz hm
    rw [zrSums, List.mem_flatMap] at hm ⊢
    obtain ⟨x, hx, hmap⟩ := hm
    rw [List.mem_map] at hmap
    obtain ⟨y, hy, he⟩ := hmap
    refine ⟨x, lift3 x (by omega) hx, ?_⟩
    rw [List.mem_map]
    exact ⟨y, lift4 y (by omega) hy, he⟩
  have lift6 : ∀ x : Nat, x ≤ 148 → x ∈ (zrDigits 61 d2) → x ∈ (zrDigits 61 2) := by
    intro x hx old
    have hpow : 148 < 61^2 := by decide
    exact zrTruncate 61 2 (by decide) d2 x (by omega) old
  have lift8 : ∀ x : Nat, x ≤ 148 → x ∈ (zrDigits 89 d3) → x ∈ (zrDigits 89 2) := by
    intro x hx old
    have hpow : 148 < 89^2 := by decide
    exact zrTruncate 89 2 (by decide) d3 x (by omega) old
  have lift9 : ∀ x : Nat, x ≤ 148 → x ∈ (zrDigits 113 d4) → x ∈ (zrDigits 113 2) := by
    intro x hx old
    have hpow : 148 < 113^2 := by decide
    exact zrTruncate 113 2 (by decide) d4 x (by omega) old
  have lift7 : ∀ z' : Nat, z' ≤ 148 → z' ∈ (zrSums (zrDigits 89 d3) (zrDigits 113 d4)) → z' ∈ (zrSums (zrDigits 89 2) (zrDigits 113 2)) := by
    intro z' hz hm
    rw [zrSums, List.mem_flatMap] at hm ⊢
    obtain ⟨x, hx, hmap⟩ := hm
    rw [List.mem_map] at hmap
    obtain ⟨y, hy, he⟩ := hmap
    refine ⟨x, lift8 x (by omega) hx, ?_⟩
    rw [List.mem_map]
    exact ⟨y, lift9 y (by omega) hy, he⟩
  have lift5 : ∀ z' : Nat, z' ≤ 148 → z' ∈ (zrSums (zrDigits 61 d2) (zrSums (zrDigits 89 d3) (zrDigits 113 d4))) → z' ∈ (zrSums (zrDigits 61 2) (zrSums (zrDigits 89 2) (zrDigits 113 2))) := by
    intro z' hz hm
    rw [zrSums, List.mem_flatMap] at hm ⊢
    obtain ⟨x, hx, hmap⟩ := hm
    rw [List.mem_map] at hmap
    obtain ⟨y, hy, he⟩ := hmap
    refine ⟨x, lift6 x (by omega) hx, ?_⟩
    rw [List.mem_map]
    exact ⟨y, lift7 y (by omega) hy, he⟩
  have lift1 : ∀ z' : Nat, z' ≤ 148 → z' ∈ (zrSums (zrSums (zrDigits 29 d0) (zrDigits 41 d1)) (zrSums (zrDigits 61 d2) (zrSums (zrDigits 89 d3) (zrDigits 113 d4)))) → z' ∈ (zrSums (zrSums (zrDigits 29 2) (zrDigits 41 2)) (zrSums (zrDigits 61 2) (zrSums (zrDigits 89 2) (zrDigits 113 2)))) := by
    intro z' hz hm
    rw [zrSums, List.mem_flatMap] at hm ⊢
    obtain ⟨x, hx, hmap⟩ := hm
    rw [List.mem_map] at hmap
    obtain ⟨y, hy, he⟩ := hmap
    refine ⟨x, lift2 x (by omega) hx, ?_⟩
    rw [List.mem_map]
    exact ⟨y, lift5 y (by omega) hy, he⟩
  exact lift1 148 (by decide) hm
#print axioms cert_arity5_11_gap

