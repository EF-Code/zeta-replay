import ForwardApply

namespace ForwardApplicationTest

opaque Link : Nat → Prop := fun n => n = 0
opaque Mark : Nat → Prop := fun n => n = 0

theorem putFact (P : Nat → Prop) (n : Nat) (h : P n) :
    ∃ k, k = n ∧ P k := ⟨n, rfl, h⟩

-- Both local premises match. The second closed specialization has to be
-- preserved even if the first also succeeds at producing a proposition.
example (x y : Nat) (hx : Mark x) (_hy : Mark y) : ∃ k, k = x ∧ Mark k := by
  zr_forward putFact as fact candidate 1
  exact fact

theorem reflectMark {α : Type} [Nonempty α] {x : α} {P : α → Prop}
    (h : P x) : ∃ y : α, P y := ⟨x, h⟩

example {α : Type} [Nonempty α] (x : α) (Q : α → Prop) (h : Q x) :
    ∃ y : α, Q y := by
  zr_forward reflectMark as fact candidate 0
  exact fact

theorem transPremise {x y z : Nat} (h₁ : x = y) (h₂ : y = z) : x = z :=
  Eq.trans h₁ h₂

example (a b c : Nat) (h₁ : a = b) (h₂ : b = c) : a = c := by
  zr_forward transPremise as fact candidate 0
  exact fact

-- The tactic must fail without manufacturing either a missing proof
-- argument or an instance.
theorem needsMark (n : Nat) (h : Mark n) : ∃ k, Mark k := ⟨n, h⟩

example (n : Nat) (_ : Link n) : True := by
  fail_if_success zr_forward needsMark as fact candidate 0
  trivial

end ForwardApplicationTest
