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

-- Trusted reference pass only; the bounded prover never imports this file.
theorem ref_word_count : ∀ (d b : Nat), (zrDigits b d).length = 2 ^ d := by
  intro d
  induction d with
  | zero => intro b; rfl
  | succ d ih => intro b; simp [zrDigits, ih, Nat.pow_succ, Nat.mul_two]

theorem ref_zero_word : ∀ (d b : Nat), 0 ∈ zrDigits b d := by
  intro d
  induction d with
  | zero => intro b; simp [zrDigits]
  | succ d ih =>
    intro b
    simp only [zrDigits, List.mem_append]
    exact Or.inl (ih b)

theorem ref_sum_intro :
    ∀ (xs ys : List Nat) (x y : Nat), x ∈ xs → y ∈ ys → x + y ∈ zrSums xs ys := by
  intro xs ys x y hx hy
  simpa only [zrSums, List.mem_flatMap, List.mem_map] using
    (show ∃ a ∈ xs, ∃ b ∈ ys, a + b = x + y from ⟨x, hx, y, hy, rfl⟩)

theorem ref_sum_elim :
    ∀ (xs ys : List Nat) (z : Nat), z ∈ zrSums xs ys → ∃ x ∈ xs, ∃ y ∈ ys, z = x + y := by
  intro xs ys z hz
  simp only [zrSums, List.mem_flatMap, List.mem_map] at hz
  obtain ⟨x, hx, y, hy, heq⟩ := hz
  exact ⟨x, hx, y, hy, heq.symm⟩

theorem ref_ternary_bound : ∀ (d x : Nat), x ∈ zrDigits 3 d → x < 3 ^ d := by
  intro d
  induction d with
  | zero =>
    intro x hx
    simp [zrDigits] at hx
    simp [hx]
  | succ d ih =>
    intro x hx
    simp only [zrDigits, List.mem_append, List.mem_map] at hx
    simp only [Nat.pow_succ]
    rcases hx with h | ⟨y, hy, rfl⟩
    · have q := ih x h
      omega
    · have q := ih y hy
      omega

theorem ref_finite_cover : ∀ x : Fin 35, x.val ∈ zrMixed 3 3 := by decide

theorem ref_finite_gap : 62 ∉ zrMixed 4 4 := by decide

theorem ref_mono (b : Nat) :
    ∀ (k j x : Nat), j ≤ k → x ∈ zrDigits b j → x ∈ zrDigits b k := by
  intro k
  induction k with
  | zero =>
    intro j x h hx
    have e : j = 0 := by omega
    simpa [e] using hx
  | succ k ih =>
    intro j x hj hx
    by_cases h : j ≤ k
    · simp only [zrDigits, List.mem_append]
      exact Or.inl (ih j x h hx)
    · have e : j = k + 1 := by omega
      simpa only [e] using hx

theorem ref_low_stability :
    ∀ (d k b x : Nat), 1 ≤ b → x < b ^ k → x ∈ zrDigits b d → x ∈ zrDigits b k := by
  intro d
  induction d with
  | zero =>
    intro k b x hb hx hm
    simp [zrDigits] at hm
    simpa only [hm] using (ref_zero_word k b)
  | succ d ih =>
    intro k b x hb hx hm
    by_cases h : k ≤ d
    · simp only [zrDigits, List.mem_append, List.mem_map] at hm
      rcases hm with ha | ⟨y, hy, he⟩
      · exact ih k b x hb hx ha
      · have le_pow : b ^ k ≤ b ^ d := Nat.pow_le_pow_right (by omega) h
        omega
    · exact ref_mono b k (d+1) x (by omega) hm

theorem ref_all_depth_gap : ∀ (m n : Nat), 62 ∉ zrMixed m n := by
  intro m n h
  unfold zrMixed at h
  obtain ⟨x, hx, y, hy, he⟩ := ref_sum_elim _ _ _ h
  have h3 : (3 : Nat) ^ 4 = 81 := by decide
  have h4 : (4 : Nat) ^ 4 = 256 := by decide
  have hx4 : x ∈ zrDigits 3 4 := ref_low_stability m 4 3 x (by decide) (by omega) hx
  have hy4 : y ∈ zrDigits 4 4 := ref_low_stability n 4 4 y (by decide) (by omega) hy
  exact ref_finite_gap (he.symm ▸ ref_sum_intro _ _ _ _ hx4 hy4)

theorem ref_false_gap_reversal : ¬ (62 ∈ zrMixed 4 4) := ref_finite_gap

theorem exact_statement_word_count : ∀ (d b : Nat), (zrDigits b d).length = 2 ^ d := ref_word_count

theorem exact_statement_zero_word : ∀ (d b : Nat), 0 ∈ zrDigits b d := ref_zero_word

theorem exact_statement_sum_intro : ∀ (xs ys : List Nat) (x y : Nat), x ∈ xs → y ∈ ys → x + y ∈ zrSums xs ys := ref_sum_intro

theorem exact_statement_sum_elim : ∀ (xs ys : List Nat) (z : Nat), z ∈ zrSums xs ys → ∃ x ∈ xs, ∃ y ∈ ys, z = x + y := ref_sum_elim

theorem exact_statement_ternary_bound : ∀ (d x : Nat), x ∈ zrDigits 3 d → x < 3 ^ d := ref_ternary_bound

theorem exact_statement_finite_cover : ∀ x : Fin 35, x.val ∈ zrMixed 3 3 := ref_finite_cover

theorem exact_statement_finite_gap : 62 ∉ zrMixed 4 4 := ref_finite_gap

theorem exact_statement_low_stability : ∀ (d k b x : Nat), 1 ≤ b → x < b ^ k → x ∈ zrDigits b d → x ∈ zrDigits b k := ref_low_stability

theorem exact_statement_all_depth_gap : ∀ (m n : Nat), 62 ∉ zrMixed m n := ref_all_depth_gap

theorem exact_statement_false_gap_reversal : ¬ (62 ∈ zrMixed 4 4) := ref_false_gap_reversal

#print axioms exact_statement_word_count
#print axioms exact_statement_zero_word
#print axioms exact_statement_sum_intro
#print axioms exact_statement_sum_elim
#print axioms exact_statement_ternary_bound
#print axioms exact_statement_finite_cover
#print axioms exact_statement_finite_gap
#print axioms exact_statement_low_stability
#print axioms exact_statement_all_depth_gap
#print axioms exact_statement_false_gap_reversal
