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
theorem premise_02 : ∀ (a b : Nat), a ≤ b → a < b + 1 := by
  omega
theorem premise_03 : ∀ (a b k : Nat), a + k ≤ b + k → a ≤ b := by
  omega
theorem premise_04 : ∀ (a b : Nat), a + 1 ≤ b → a < b := by
  omega
theorem premise_05 : ∀ (a b : Nat), a < b + 1 → a ≤ b := by
  omega
theorem premise_06 : ∀ (a b k : Nat), a ≤ b → a + k ≤ b + k := by
  omega
theorem premise_07 : ∀ (f : Nat → Nat) (xs ys : List Nat), List.map f (xs ++ ys) = List.map f xs ++ List.map f ys := by
  intros; simp
theorem premise_08 : ∀ (xs ys : List Nat), List.reverse (xs ++ ys) = List.reverse ys ++ List.reverse xs := by
  intros; simp
theorem premise_09 : ∀ (xs ys : List Nat), List.length (xs ++ ys) = List.length xs + List.length ys := by
  intros; simp
theorem premise_10 : ∀ (f : Nat → Nat) (xs ys : List Nat), List.map f xs ++ List.map f ys = List.map f (xs ++ ys) := by
  intros; simp
theorem premise_11 : ∀ (xs ys : List Nat), List.reverse ys ++ List.reverse xs = List.reverse (xs ++ ys) := by
  intros; simp
theorem premise_12 : ∀ (xs ys : List Nat), List.length xs + List.length ys = List.length (xs ++ ys) := by
  intros; simp
theorem premise_13 : ∀ (f : Nat → Nat) (x : Nat), Option.map f (some x) = some (f x) := by
  intros; rfl
theorem premise_14 : ∀ (f : Nat → Option Nat) (x : Nat), Option.bind (some x) f = f x := by
  intros; rfl
theorem premise_15 : ∀ (f : Nat → Nat), Option.map f (none : Option Nat) = none := by
  intro f; rfl
theorem premise_16 : ∀ (f : Nat → Nat) (x : Nat), some (f x) = Option.map f (some x) := by
  intros; rfl
theorem premise_17 : ∀ (f : Nat → Option Nat) (x : Nat), f x = Option.bind (some x) f := by
  intros; rfl
theorem premise_18 : ∀ (f : Nat → Option Nat), Option.bind (none : Option Nat) f = none := by
  intros; rfl
theorem premise_19 : ∀ (a b : Bool), Bool.not (Bool.and a b) = Bool.or (Bool.not a) (Bool.not b) := by
  intro a b; cases a <;> cases b <;> rfl
theorem premise_20 : ∀ (a b : Bool), Bool.not (Bool.or a b) = Bool.and (Bool.not a) (Bool.not b) := by
  intro a b; cases a <;> cases b <;> rfl
theorem premise_21 : ∀ (a : Bool), Bool.not (Bool.not a) = a := by
  intro a; cases a <;> rfl
theorem premise_22 : ∀ (a b : Bool), Bool.or (Bool.not a) (Bool.not b) = Bool.not (Bool.and a b) := by
  intro a b; cases a <;> cases b <;> rfl
theorem premise_23 : ∀ (a b : Bool), Bool.and (Bool.not a) (Bool.not b) = Bool.not (Bool.or a b) := by
  intro a b; cases a <;> cases b <;> rfl
theorem premise_24 : ∀ (a b : Bool), Bool.or a b = Bool.or b a := by
  intro a b; cases a <;> cases b <;> rfl
theorem proof_order_2_premise_02 : ∀ (x y : Nat), (x + 2) ≤ y → x + 2 < y + 1 := by
  intros; apply premise_02 <;> assumption
theorem proof_order_3_premise_03 : ∀ (x y : Nat), x + 7 ≤ y + 7 → x ≤ y := by
  intros; apply premise_03 <;> assumption
theorem proof_list_1_premise_07 : ∀ (g : Nat → Nat) (xs : List Nat), List.map g (xs ++ [4, 6]) = List.map g xs ++ List.map g [4, 6] := by
  intros; apply premise_07 <;> assumption
theorem proof_list_2_premise_08 : ∀ (xs : List Nat), List.reverse ([1, 4] ++ xs) = List.reverse xs ++ List.reverse [1, 4] := by
  intros; apply premise_08 <;> assumption
theorem proof_list_3_premise_09 : ∀ (xs : List Nat), List.length (xs ++ [5]) = List.length xs + 1 := by
  intros; apply premise_09 <;> assumption
theorem proof_option_1_premise_14 : ∀ (g : Nat → Nat) (x : Nat), Option.map g (some (x + 4)) = some (g (x + 4)) := by
  intros; apply premise_14 <;> assumption
theorem proof_option_1_premise_13 : ∀ (g : Nat → Nat) (x : Nat), Option.map g (some (x + 4)) = some (g (x + 4)) := by
  intros; apply premise_13 <;> assumption
theorem proof_option_2_premise_14 : ∀ (g : Nat → Option Nat), Option.bind (some 42) g = g 42 := by
  intros; apply premise_14 <;> assumption
theorem proof_option_3_premise_15 : ∀ (a : Nat), Option.map (fun x : Nat => x + a) (none : Option Nat) = none := by
  intros; apply premise_15 <;> assumption
theorem proof_boolean_1_premise_19 : ∀ (a b : Bool), Bool.not (Bool.and (Bool.not a) b) = Bool.or (Bool.not (Bool.not a)) (Bool.not b) := by
  intros; apply premise_19 <;> assumption

#print axioms premise_01
#print axioms premise_02
#print axioms premise_03
#print axioms premise_04
#print axioms premise_05
#print axioms premise_06
#print axioms premise_07
#print axioms premise_08
#print axioms premise_09
#print axioms premise_10
#print axioms premise_11
#print axioms premise_12
#print axioms premise_13
#print axioms premise_14
#print axioms premise_15
#print axioms premise_16
#print axioms premise_17
#print axioms premise_18
#print axioms premise_19
#print axioms premise_20
#print axioms premise_21
#print axioms premise_22
#print axioms premise_23
#print axioms premise_24
#print axioms proof_order_2_premise_02
#print axioms proof_order_3_premise_03
#print axioms proof_list_1_premise_07
#print axioms proof_list_2_premise_08
#print axioms proof_list_3_premise_09
#print axioms proof_option_1_premise_14
#print axioms proof_option_1_premise_13
#print axioms proof_option_2_premise_14
#print axioms proof_option_3_premise_15
#print axioms proof_boolean_1_premise_19
