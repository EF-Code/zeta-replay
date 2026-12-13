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

theorem composition_warmup_62 : ∀ (m n : Nat), 62 ∉ zrSums (zrDigits 3 m) (zrDigits 4 n) := by
  intro m n h
  have hf : 62 ∉ zrSums (zrDigits 3 4) (zrDigits 4 3) := by decide
  apply hf
  exact zrPairTruncate (by decide) (by decide) (by decide) (by decide) h

theorem composition_next_gap_63 : ∀ (m n : Nat), 63 ∉ zrSums (zrDigits 3 m) (zrDigits 4 n) := by
  intro m n h
  have hf : 63 ∉ zrSums (zrDigits 3 4) (zrDigits 4 3) := by decide
  apply hf
  exact zrPairTruncate (by decide) (by decide) (by decide) (by decide) h

theorem composition_gap_35 : ∀ (m n : Nat), 35 ∉ zrSums (zrDigits 4 m) (zrDigits 4 n) := by
  intro m n h
  have hf : 35 ∉ zrSums (zrDigits 4 3) (zrDigits 4 3) := by decide
  apply hf
  exact zrPairTruncate (by decide) (by decide) (by decide) (by decide) h

theorem composition_gap_47 : ∀ (m n : Nat), 47 ∉ zrSums (zrDigits 3 m) (zrDigits 5 n) := by
  intro m n h
  have hf : 47 ∉ zrSums (zrDigits 3 4) (zrDigits 5 3) := by decide
  apply hf
  exact zrPairTruncate (by decide) (by decide) (by decide) (by decide) h

theorem composition_gap_72 : ∀ (m n : Nat), 72 ∉ zrSums (zrDigits 3 m) (zrDigits 5 n) := by
  intro m n h
  have hf : 72 ∉ zrSums (zrDigits 3 4) (zrDigits 5 3) := by decide
  apply hf
  exact zrPairTruncate (by decide) (by decide) (by decide) (by decide) h

theorem witness_at_power_27 : ∃ m n : Nat, 27 ∈ zrSums (zrDigits 3 m) (zrDigits 4 n) := by
  exact ⟨4, 3, by decide⟩

theorem witness_adjacent_61 : ∃ m n : Nat, 61 ∈ zrSums (zrDigits 3 m) (zrDigits 4 n) := by
  exact ⟨4, 3, by decide⟩

theorem witness_present_46 : ∃ m n : Nat, 46 ∈ zrSums (zrDigits 3 m) (zrDigits 5 n) := by
  exact ⟨4, 3, by decide⟩

#print axioms zrPrefix
#print axioms zrTruncate
#print axioms zrPairTruncate
#print axioms composition_warmup_62
#print axioms composition_next_gap_63
#print axioms composition_gap_35
#print axioms composition_gap_47
#print axioms composition_gap_72
#print axioms witness_at_power_27
#print axioms witness_adjacent_61
#print axioms witness_present_46
