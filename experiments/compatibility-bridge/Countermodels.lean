import Lean
set_option warningAsError true
set_option linter.unusedVariables false
def L2 {G : Type} (op : G → G → G) : Prop := ∀ x y : G, x = y
def L3 {G : Type} (op : G → G → G) : Prop := ∀ x : G, x = (op x x)
def L4 {G : Type} (op : G → G → G) : Prop := ∀ x y : G, x = (op x y)
def L5 {G : Type} (op : G → G → G) : Prop := ∀ x y : G, x = (op y x)
def L6 {G : Type} (op : G → G → G) : Prop := ∀ x y : G, x = (op y y)
def L7 {G : Type} (op : G → G → G) : Prop := ∀ x y z : G, x = (op y z)
def L8 {G : Type} (op : G → G → G) : Prop := ∀ x : G, x = (op x (op x x))
def L14 {G : Type} (op : G → G → G) : Prop := ∀ x y : G, x = (op y (op x y))
def L16 {G : Type} (op : G → G → G) : Prop := ∀ x y : G, x = (op y (op y x))
def L23 {G : Type} (op : G → G → G) : Prop := ∀ x : G, x = (op (op x x) x)
def L29 {G : Type} (op : G → G → G) : Prop := ∀ x y : G, x = (op (op y x) y)
def L38 {G : Type} (op : G → G → G) : Prop := ∀ x y : G, (op x x) = (op x y)
def L39 {G : Type} (op : G → G → G) : Prop := ∀ x y : G, (op x x) = (op y x)
def L40 {G : Type} (op : G → G → G) : Prop := ∀ x y : G, (op x x) = (op y y)
def L41 {G : Type} (op : G → G → G) : Prop := ∀ x y z : G, (op x x) = (op y z)
def L42 {G : Type} (op : G → G → G) : Prop := ∀ x y z : G, (op x y) = (op x z)
def L43 {G : Type} (op : G → G → G) : Prop := ∀ x y : G, (op x y) = (op y x)
def L45 {G : Type} (op : G → G → G) : Prop := ∀ x y z : G, (op x y) = (op z y)
def L46 {G : Type} (op : G → G → G) : Prop := ∀ w x y z : G, (op x y) = (op z w)
def L168 {G : Type} (op : G → G → G) : Prop := ∀ x y z : G, x = (op (op y x) (op x z))
def L381 {G : Type} (op : G → G → G) : Prop := ∀ x y z : G, (op x y) = (op (op x z) y)
def L387 {G : Type} (op : G → G → G) : Prop := ∀ x y : G, (op x y) = (op (op y y) x)
def L953 {G : Type} (op : G → G → G) : Prop := ∀ x y z : G, x = (op y (op (op z x) (op z z)))
def L1571 {G : Type} (op : G → G → G) : Prop := ∀ x y z : G, x = (op (op y z) (op y (op x z)))
def L1689 {G : Type} (op : G → G → G) : Prop := ∀ x y z : G, x = (op (op y x) (op (op x z) z))
def L2662 {G : Type} (op : G → G → G) : Prop := ∀ x y : G, x = (op (op (op x y) (op x y)) x)
def L3722 {G : Type} (op : G → G → G) : Prop := ∀ x y : G, (op x y) = (op (op x y) (op x y))
def L3744 {G : Type} (op : G → G → G) : Prop := ∀ w x y z : G, (op x y) = (op (op x z) (op w y))
def L4512 {G : Type} (op : G → G → G) : Prop := ∀ x y z : G, (op x (op y z)) = (op (op x y) z)
def L4513 {G : Type} (op : G → G → G) : Prop := ∀ w x y z : G, (op x (op y z)) = (op (op x y) w)
def L4522 {G : Type} (op : G → G → G) : Prop := ∀ u w x y z : G, (op x (op y z)) = (op (op x w) u)
def L4564 {G : Type} (op : G → G → G) : Prop := ∀ w x y z : G, (op x (op y z)) = (op (op w y) z)
def L4579 {G : Type} (op : G → G → G) : Prop := ∀ u w x y z : G, (op x (op y z)) = (op (op w u) z)
def L4582 {G : Type} (op : G → G → G) : Prop := ∀ u v w x y z : G, (op x (op y z)) = (op (op w u) v)
def op0 (a b : Fin 2) : Fin 2 := (#[0, 0, 0, 1] : Array (Fin 2))[(a.val * 2 + b.val)]!
theorem negative_0 : L23 op0 ∧ ¬ L39 op0 := by
  unfold L23 L39
  decide
#print axioms negative_0
def op1 (a b : Fin 2) : Fin 2 := (#[0, 0, 0, 0] : Array (Fin 2))[(a.val * 2 + b.val)]!
theorem negative_1 : L46 op1 ∧ ¬ L3 op1 := by
  unfold L46 L3
  decide
#print axioms negative_1
def op2 (a b : Fin 2) : Fin 2 := (#[1, 0, 0, 0] : Array (Fin 2))[(a.val * 2 + b.val)]!
theorem negative_2 : L43 op2 ∧ ¬ L4512 op2 := by
  unfold L43 L4512
  decide
#print axioms negative_2
def op3 (a b : Fin 2) : Fin 2 := (#[0, 0, 0, 1] : Array (Fin 2))[(a.val * 2 + b.val)]!
theorem negative_3 : L23 op3 ∧ ¬ L14 op3 := by
  unfold L23 L14
  decide
#print axioms negative_3
def op4 (a b : Fin 3) : Fin 3 := (#[0, 0, 0, 0, 0, 0, 0, 0, 1] : Array (Fin 3))[(a.val * 3 + b.val)]!
theorem negative_4 : L4582 op4 ∧ ¬ L40 op4 := by
  unfold L4582 L40
  decide
#print axioms negative_4
def op5 (a b : Fin 2) : Fin 2 := (#[0, 0, 0, 1] : Array (Fin 2))[(a.val * 2 + b.val)]!
theorem negative_5 : L43 op5 ∧ ¬ L42 op5 := by
  unfold L43 L42
  decide
#print axioms negative_5
def op6 (a b : Fin 2) : Fin 2 := (#[0, 0, 0, 1] : Array (Fin 2))[(a.val * 2 + b.val)]!
theorem negative_6 : L387 op6 ∧ ¬ L39 op6 := by
  unfold L387 L39
  decide
#print axioms negative_6
def op7 (a b : Fin 2) : Fin 2 := (#[0, 0, 1, 0] : Array (Fin 2))[(a.val * 2 + b.val)]!
theorem negative_7 : L8 op7 ∧ ¬ L3 op7 := by
  unfold L8 L3
  decide
#print axioms negative_7
def op8 (a b : Fin 2) : Fin 2 := (#[0, 0, 0, 1] : Array (Fin 2))[(a.val * 2 + b.val)]!
theorem negative_8 : L43 op8 ∧ ¬ L39 op8 := by
  unfold L43 L39
  decide
#print axioms negative_8
def op9 (a b : Fin 2) : Fin 2 := (#[1, 0, 1, 0] : Array (Fin 2))[(a.val * 2 + b.val)]!
theorem negative_9 : L39 op9 ∧ ¬ L4512 op9 := by
  unfold L39 L4512
  decide
#print axioms negative_9
