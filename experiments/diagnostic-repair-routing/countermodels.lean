import Lean

-- Negations of the exact eight false control signatures, by concrete
-- specialization (independent of the repair-ranking candidate slate).
theorem neg01 : ¬ (∀ (α : Type) (x y z : α) (h : x = y), z = x) := by
  intro bad
  have h := bad Bool true true false rfl
  cases h

theorem neg02 : ¬ (∀ (a b c : Nat) (h : a = b), c = b) := by
  intro bad
  have h := bad 0 0 1 rfl
  cases h

theorem neg03 : ¬ (∀ (P Q R : Prop) (h : P ∧ Q), R) := by
  intro bad
  exact bad True True False ⟨True.intro, True.intro⟩

theorem neg04 : ¬ (∀ (P Q : Prop) (h : P ∧ Q), False) := by
  intro bad
  exact bad True True ⟨True.intro, True.intro⟩

theorem neg05 : ¬ (∀ (P Q : Prop) (h : P → Q), Q) := by
  intro bad
  exact bad False False (fun h => h)

theorem neg06 : ¬ (∀ (P Q R : Prop) (h : P → Q → R) (hp : P), R) := by
  intro bad
  exact bad True False False (fun _ h => h) True.intro

theorem neg07 : ¬ (∀ (α : Type) (P : α → Prop) (x y z : α) (h : x = y) (hp : P x), P z) := by
  intro bad
  have h := bad Bool (fun x => x = false) false false true rfl rfl
  cases h

theorem neg08 : ¬ (∀ (P : Nat → Prop) (a b : Nat) (h : a = b) (hp : P a), P (b + 1)) := by
  intro bad
  have h := bad (fun x => x = 0) 0 0 rfl rfl
  cases h

#print axioms neg01
#print axioms neg02
#print axioms neg03
#print axioms neg04
#print axioms neg05
#print axioms neg06
#print axioms neg07
#print axioms neg08
