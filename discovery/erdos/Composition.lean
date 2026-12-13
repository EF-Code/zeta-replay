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
