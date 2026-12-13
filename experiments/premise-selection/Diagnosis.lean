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

theorem premise_01 : ∀ (a b : Nat), a < b → a + 1 ≤ b := by
  omega
theorem premise_19 : ∀ (a b : Bool), Bool.not (Bool.and a b) = Bool.or (Bool.not a) (Bool.not b) := by
  intro a b; cases a <;> cases b <;> rfl
theorem premise_20 : ∀ (a b : Bool), Bool.not (Bool.or a b) = Bool.and (Bool.not a) (Bool.not b) := by
  intro a b; cases a <;> cases b <;> rfl
theorem premise_21 : ∀ (a : Bool), Bool.not (Bool.not a) = a := by
  intro a; cases a <;> rfl

theorem diagnosis_order_1 : ∀ (x y : Nat), x < y → 1 + x ≤ y := by
  intro x y h; simpa only [Nat.add_comm] using (premise_01 x y h)
theorem diagnosis_boolean_1 : ∀ (a b : Bool), Bool.not (Bool.and (Bool.not a) b) = Bool.or (Bool.not (Bool.not a)) (Bool.not b) := by
  intros; apply premise_19 <;> assumption
theorem diagnosis_boolean_2 : ∀ (a b : Bool), Bool.not (Bool.or a (Bool.not b)) = Bool.and (Bool.not a) (Bool.not (Bool.not b)) := by
  intros; apply premise_20 <;> assumption
theorem diagnosis_boolean_3 : ∀ (a b : Bool), Bool.not (Bool.not (Bool.or a b)) = Bool.or a b := by
  intros; apply premise_21 <;> assumption

#print axioms diagnosis_order_1
#print axioms diagnosis_boolean_1
#print axioms diagnosis_boolean_2
#print axioms diagnosis_boolean_3
