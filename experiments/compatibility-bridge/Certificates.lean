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

set_option maxHeartbeats 20000 in
theorem bridge_2_5 {G : Type} (op : G → G → G) (h : L2 op) : L5 op := by
  unfold L2 at h
  unfold L5
  intro x y
  first | exact h _ _ | exact h _ | exact h _ _ _ | exact h _ _ _ _ | exact h _ _ _ _ _ | exact (h _ _).symm | exact (h _).symm | grind only
#print axioms bridge_2_5

set_option maxHeartbeats 20000 in
theorem bridge_2_6 {G : Type} (op : G → G → G) (h : L2 op) : L6 op := by
  unfold L2 at h
  unfold L6
  intro x y
  first | exact h _ _ | exact h _ | exact h _ _ _ | exact h _ _ _ _ | exact h _ _ _ _ _ | exact (h _ _).symm | exact (h _).symm | grind only
#print axioms bridge_2_6

set_option maxHeartbeats 20000 in
theorem bridge_2_8 {G : Type} (op : G → G → G) (h : L2 op) : L8 op := by
  unfold L2 at h
  unfold L8
  intro x
  first | exact h _ _ | exact h _ | exact h _ _ _ | exact h _ _ _ _ | exact h _ _ _ _ _ | exact (h _ _).symm | exact (h _).symm | grind only
#print axioms bridge_2_8

set_option maxHeartbeats 20000 in
theorem bridge_2_40 {G : Type} (op : G → G → G) (h : L2 op) : L40 op := by
  unfold L2 at h
  unfold L40
  intro x y
  first | exact h _ _ | exact h _ | exact h _ _ _ | exact h _ _ _ _ | exact h _ _ _ _ _ | exact (h _ _).symm | exact (h _).symm | grind only
#print axioms bridge_2_40

set_option maxHeartbeats 20000 in
theorem bridge_2_41 {G : Type} (op : G → G → G) (h : L2 op) : L41 op := by
  unfold L2 at h
  unfold L41
  intro x y z
  first | exact h _ _ | exact h _ | exact h _ _ _ | exact h _ _ _ _ | exact h _ _ _ _ _ | exact (h _ _).symm | exact (h _).symm | grind only
#print axioms bridge_2_41

set_option maxHeartbeats 20000 in
theorem bridge_2_168 {G : Type} (op : G → G → G) (h : L2 op) : L168 op := by
  unfold L2 at h
  unfold L168
  intro x y z
  first | exact h _ _ | exact h _ | exact h _ _ _ | exact h _ _ _ _ | exact h _ _ _ _ _ | exact (h _ _).symm | exact (h _).symm | grind only
#print axioms bridge_2_168

set_option maxHeartbeats 20000 in
theorem bridge_2_3722 {G : Type} (op : G → G → G) (h : L2 op) : L3722 op := by
  unfold L2 at h
  unfold L3722
  intro x y
  first | exact h _ _ | exact h _ | exact h _ _ _ | exact h _ _ _ _ | exact h _ _ _ _ _ | exact (h _ _).symm | exact (h _).symm | grind only
#print axioms bridge_2_3722

set_option maxHeartbeats 20000 in
theorem bridge_2_4512 {G : Type} (op : G → G → G) (h : L2 op) : L4512 op := by
  unfold L2 at h
  unfold L4512
  intro x y z
  first | exact h _ _ | exact h _ | exact h _ _ _ | exact h _ _ _ _ | exact h _ _ _ _ _ | exact (h _ _).symm | exact (h _).symm | grind only
#print axioms bridge_2_4512

set_option maxHeartbeats 20000 in
theorem bridge_2_4513 {G : Type} (op : G → G → G) (h : L2 op) : L4513 op := by
  unfold L2 at h
  unfold L4513
  intro w x y z
  first | exact h _ _ | exact h _ | exact h _ _ _ | exact h _ _ _ _ | exact h _ _ _ _ _ | exact (h _ _).symm | exact (h _).symm | grind only
#print axioms bridge_2_4513

set_option maxHeartbeats 20000 in
theorem bridge_3_23 {G : Type} (op : G → G → G) (h : L3 op) : L23 op := by
  unfold L3 at h
  unfold L23
  intro x
  first | exact h _ _ | exact h _ | exact h _ _ _ | exact h _ _ _ _ | exact h _ _ _ _ _ | exact (h _ _).symm | exact (h _).symm | grind only
#print axioms bridge_3_23

set_option maxHeartbeats 20000 in
theorem bridge_4_3 {G : Type} (op : G → G → G) (h : L4 op) : L3 op := by
  unfold L4 at h
  unfold L3
  intro x
  first | exact h _ _ | exact h _ | exact h _ _ _ | exact h _ _ _ _ | exact h _ _ _ _ _ | exact (h _ _).symm | exact (h _).symm | grind only
#print axioms bridge_4_3

set_option maxHeartbeats 20000 in
theorem bridge_4_8 {G : Type} (op : G → G → G) (h : L4 op) : L8 op := by
  unfold L4 at h
  unfold L8
  intro x
  first | exact h _ _ | exact h _ | exact h _ _ _ | exact h _ _ _ _ | exact h _ _ _ _ _ | exact (h _ _).symm | exact (h _).symm | grind only
#print axioms bridge_4_8

set_option maxHeartbeats 20000 in
theorem bridge_4_23 {G : Type} (op : G → G → G) (h : L4 op) : L23 op := by
  unfold L4 at h
  unfold L23
  intro x
  first | exact h _ _ | exact h _ | exact h _ _ _ | exact h _ _ _ _ | exact h _ _ _ _ _ | exact (h _ _).symm | exact (h _).symm | grind only
#print axioms bridge_4_23

set_option maxHeartbeats 20000 in
theorem bridge_4_42 {G : Type} (op : G → G → G) (h : L4 op) : L42 op := by
  unfold L4 at h
  unfold L42
  intro x y z
  first | exact h _ _ | exact h _ | exact h _ _ _ | exact h _ _ _ _ | exact h _ _ _ _ _ | exact (h _ _).symm | exact (h _).symm | grind only
#print axioms bridge_4_42

set_option maxHeartbeats 20000 in
theorem bridge_4_3722 {G : Type} (op : G → G → G) (h : L4 op) : L3722 op := by
  unfold L4 at h
  unfold L3722
  intro x y
  first | exact h _ _ | exact h _ | exact h _ _ _ | exact h _ _ _ _ | exact h _ _ _ _ _ | exact (h _ _).symm | exact (h _).symm | grind only
#print axioms bridge_4_3722

set_option maxHeartbeats 20000 in
theorem bridge_4_3744 {G : Type} (op : G → G → G) (h : L4 op) : L3744 op := by
  unfold L4 at h
  unfold L3744
  intro w x y z
  first | exact h _ _ | exact h _ | exact h _ _ _ | exact h _ _ _ _ | exact h _ _ _ _ _ | exact (h _ _).symm | exact (h _).symm | grind only
#print axioms bridge_4_3744

set_option maxHeartbeats 20000 in
theorem bridge_4_4522 {G : Type} (op : G → G → G) (h : L4 op) : L4522 op := by
  unfold L4 at h
  unfold L4522
  intro u w x y z
  first | exact h _ _ | exact h _ | exact h _ _ _ | exact h _ _ _ _ | exact h _ _ _ _ _ | exact (h _ _).symm | exact (h _).symm | grind only
#print axioms bridge_4_4522

set_option maxHeartbeats 20000 in
theorem bridge_5_23 {G : Type} (op : G → G → G) (h : L5 op) : L23 op := by
  unfold L5 at h
  unfold L23
  intro x
  first | exact h _ _ | exact h _ | exact h _ _ _ | exact h _ _ _ _ | exact h _ _ _ _ _ | exact (h _ _).symm | exact (h _).symm | grind only
#print axioms bridge_5_23

set_option maxHeartbeats 20000 in
theorem bridge_5_3744 {G : Type} (op : G → G → G) (h : L5 op) : L3744 op := by
  unfold L5 at h
  unfold L3744
  intro w x y z
  first | exact h _ _ | exact h _ | exact h _ _ _ | exact h _ _ _ _ | exact h _ _ _ _ _ | exact (h _ _).symm | exact (h _).symm | grind only
#print axioms bridge_5_3744

set_option maxHeartbeats 20000 in
theorem bridge_5_4512 {G : Type} (op : G → G → G) (h : L5 op) : L4512 op := by
  unfold L5 at h
  unfold L4512
  intro x y z
  first | exact h _ _ | exact h _ | exact h _ _ _ | exact h _ _ _ _ | exact h _ _ _ _ _ | exact (h _ _).symm | exact (h _).symm | grind only
#print axioms bridge_5_4512

set_option maxHeartbeats 20000 in
theorem bridge_5_4564 {G : Type} (op : G → G → G) (h : L5 op) : L4564 op := by
  unfold L5 at h
  unfold L4564
  intro w x y z
  first | exact h _ _ | exact h _ | exact h _ _ _ | exact h _ _ _ _ | exact h _ _ _ _ _ | exact (h _ _).symm | exact (h _).symm | grind only
#print axioms bridge_5_4564

set_option maxHeartbeats 20000 in
theorem bridge_5_4579 {G : Type} (op : G → G → G) (h : L5 op) : L4579 op := by
  unfold L5 at h
  unfold L4579
  intro u w x y z
  first | exact h _ _ | exact h _ | exact h _ _ _ | exact h _ _ _ _ | exact h _ _ _ _ _ | exact (h _ _).symm | exact (h _).symm | grind only
#print axioms bridge_5_4579

set_option maxHeartbeats 20000 in
theorem bridge_6_3 {G : Type} (op : G → G → G) (h : L6 op) : L3 op := by
  unfold L6 at h
  unfold L3
  intro x
  first | exact h _ _ | exact h _ | exact h _ _ _ | exact h _ _ _ _ | exact h _ _ _ _ _ | exact (h _ _).symm | exact (h _).symm | grind only
#print axioms bridge_6_3

set_option maxHeartbeats 20000 in
theorem bridge_7_41 {G : Type} (op : G → G → G) (h : L7 op) : L41 op := by
  unfold L7 at h
  unfold L41
  intro x y z
  first | exact h _ _ | exact h _ | exact h _ _ _ | exact h _ _ _ _ | exact h _ _ _ _ _ | exact (h _ _).symm | exact (h _).symm | grind only
#print axioms bridge_7_41

set_option maxHeartbeats 20000 in
theorem bridge_14_8 {G : Type} (op : G → G → G) (h : L14 op) : L8 op := by
  unfold L14 at h
  unfold L8
  intro x
  first | exact h _ _ | exact h _ | exact h _ _ _ | exact h _ _ _ _ | exact h _ _ _ _ _ | exact (h _ _).symm | exact (h _).symm | grind only
#print axioms bridge_14_8

set_option maxHeartbeats 20000 in
theorem bridge_14_23 {G : Type} (op : G → G → G) (h : L14 op) : L23 op := by
  unfold L14 at h
  unfold L23
  intro x
  first | exact h _ _ | exact h _ | exact h _ _ _ | exact h _ _ _ _ | exact h _ _ _ _ _ | exact (h _ _).symm | exact (h _).symm | grind only
#print axioms bridge_14_23

set_option maxHeartbeats 20000 in
theorem bridge_29_14 {G : Type} (op : G → G → G) (h : L29 op) : L14 op := by
  unfold L29 at h
  unfold L14
  intro x y
  first | exact h _ _ | exact h _ | exact h _ _ _ | exact h _ _ _ _ | exact h _ _ _ _ _ | exact (h _ _).symm | exact (h _).symm | grind only
#print axioms bridge_29_14

set_option maxHeartbeats 20000 in
theorem bridge_38_42 {G : Type} (op : G → G → G) (h : L38 op) : L42 op := by
  unfold L38 at h
  unfold L42
  intro x y z
  first | exact h _ _ | exact h _ | exact h _ _ _ | exact h _ _ _ _ | exact h _ _ _ _ _ | exact (h _ _).symm | exact (h _).symm | grind only
#print axioms bridge_38_42

set_option maxHeartbeats 20000 in
theorem bridge_39_45 {G : Type} (op : G → G → G) (h : L39 op) : L45 op := by
  unfold L39 at h
  unfold L45
  intro x y z
  first | exact h _ _ | exact h _ | exact h _ _ _ | exact h _ _ _ _ | exact h _ _ _ _ _ | exact (h _ _).symm | exact (h _).symm | grind only
#print axioms bridge_39_45

set_option maxHeartbeats 20000 in
theorem bridge_41_3722 {G : Type} (op : G → G → G) (h : L41 op) : L3722 op := by
  unfold L41 at h
  unfold L3722
  intro x y
  first | exact h _ _ | exact h _ | exact h _ _ _ | exact h _ _ _ _ | exact h _ _ _ _ _ | exact (h _ _).symm | exact (h _).symm | grind only
#print axioms bridge_41_3722

set_option maxHeartbeats 20000 in
theorem bridge_46_41 {G : Type} (op : G → G → G) (h : L46 op) : L41 op := by
  unfold L46 at h
  unfold L41
  intro x y z
  first | exact h _ _ | exact h _ | exact h _ _ _ | exact h _ _ _ _ | exact h _ _ _ _ _ | exact (h _ _).symm | exact (h _).symm | grind only
#print axioms bridge_46_41

set_option maxHeartbeats 20000 in
theorem bridge_46_42 {G : Type} (op : G → G → G) (h : L46 op) : L42 op := by
  unfold L46 at h
  unfold L42
  intro x y z
  first | exact h _ _ | exact h _ | exact h _ _ _ | exact h _ _ _ _ | exact h _ _ _ _ _ | exact (h _ _).symm | exact (h _).symm | grind only
#print axioms bridge_46_42

set_option maxHeartbeats 20000 in
theorem bridge_46_3722 {G : Type} (op : G → G → G) (h : L46 op) : L3722 op := by
  unfold L46 at h
  unfold L3722
  intro x y
  first | exact h _ _ | exact h _ | exact h _ _ _ | exact h _ _ _ _ | exact h _ _ _ _ _ | exact (h _ _).symm | exact (h _).symm | grind only
#print axioms bridge_46_3722

set_option maxHeartbeats 20000 in
theorem bridge_46_3744 {G : Type} (op : G → G → G) (h : L46 op) : L3744 op := by
  unfold L46 at h
  unfold L3744
  intro w x y z
  first | exact h _ _ | exact h _ | exact h _ _ _ | exact h _ _ _ _ | exact h _ _ _ _ _ | exact (h _ _).symm | exact (h _).symm | grind only
#print axioms bridge_46_3744

set_option maxHeartbeats 20000 in
theorem bridge_46_4582 {G : Type} (op : G → G → G) (h : L46 op) : L4582 op := by
  unfold L46 at h
  unfold L4582
  intro u v w x y z
  first | exact h _ _ | exact h _ | exact h _ _ _ | exact h _ _ _ _ | exact h _ _ _ _ _ | exact (h _ _).symm | exact (h _).symm | grind only
#print axioms bridge_46_4582

set_option maxHeartbeats 20000 in
theorem bridge_1571_23 {G : Type} (op : G → G → G) (h : L1571 op) : L23 op := by
  unfold L1571 at h
  unfold L23
  intro x
  first | exact h _ _ | exact h _ | exact h _ _ _ | exact h _ _ _ _ | exact h _ _ _ _ _ | exact (h _ _).symm | exact (h _).symm | grind only
#print axioms bridge_1571_23

set_option maxHeartbeats 20000 in
theorem bridge_1571_4512 {G : Type} (op : G → G → G) (h : L1571 op) : L4512 op := by
  unfold L1571 at h
  unfold L4512
  intro x y z
  first | exact h _ _ | exact h _ | exact h _ _ _ | exact h _ _ _ _ | exact h _ _ _ _ _ | exact (h _ _).symm | exact (h _).symm | grind only
#print axioms bridge_1571_4512

set_option maxHeartbeats 20000 in
theorem bridge_3744_3722 {G : Type} (op : G → G → G) (h : L3744 op) : L3722 op := by
  unfold L3744 at h
  unfold L3722
  intro x y
  first | exact h _ _ | exact h _ | exact h _ _ _ | exact h _ _ _ _ | exact h _ _ _ _ _ | exact (h _ _).symm | exact (h _).symm | grind only
#print axioms bridge_3744_3722

set_option maxHeartbeats 20000 in
theorem bridge_4513_4512 {G : Type} (op : G → G → G) (h : L4513 op) : L4512 op := by
  unfold L4513 at h
  unfold L4512
  intro x y z
  first | exact h _ _ | exact h _ | exact h _ _ _ | exact h _ _ _ _ | exact h _ _ _ _ _ | exact (h _ _).symm | exact (h _).symm | grind only
#print axioms bridge_4513_4512

set_option maxHeartbeats 20000 in
theorem bridge_4522_4513 {G : Type} (op : G → G → G) (h : L4522 op) : L4513 op := by
  unfold L4522 at h
  unfold L4513
  intro w x y z
  first | exact h _ _ | exact h _ | exact h _ _ _ | exact h _ _ _ _ | exact h _ _ _ _ _ | exact (h _ _).symm | exact (h _).symm | grind only
#print axioms bridge_4522_4513

set_option maxHeartbeats 20000 in
theorem bridge_4579_4512 {G : Type} (op : G → G → G) (h : L4579 op) : L4512 op := by
  unfold L4579 at h
  unfold L4512
  intro x y z
  first | exact h _ _ | exact h _ | exact h _ _ _ | exact h _ _ _ _ | exact h _ _ _ _ _ | exact (h _ _).symm | exact (h _).symm | grind only
#print axioms bridge_4579_4512

set_option maxHeartbeats 20000 in
theorem bridge_4582_4564 {G : Type} (op : G → G → G) (h : L4582 op) : L4564 op := by
  unfold L4582 at h
  unfold L4564
  intro w x y z
  first | exact h _ _ | exact h _ | exact h _ _ _ | exact h _ _ _ _ | exact h _ _ _ _ _ | exact (h _ _).symm | exact (h _).symm | grind only
#print axioms bridge_4582_4564

set_option maxHeartbeats 20000 in
theorem bridge_4582_4579 {G : Type} (op : G → G → G) (h : L4582 op) : L4579 op := by
  unfold L4582 at h
  unfold L4579
  intro u w x y z
  first | exact h _ _ | exact h _ | exact h _ _ _ | exact h _ _ _ _ | exact h _ _ _ _ _ | exact (h _ _).symm | exact (h _).symm | grind only
#print axioms bridge_4582_4579

set_option maxHeartbeats 20000 in
theorem test_0_0 {G : Type} (op : G → G → G) (h : L2 op) : L3 op := by
  unfold L2 at h
  unfold L3
  intro x
  first | exact h _ _ | exact h _ | exact h _ _ _ | exact h _ _ _ _ | exact h _ _ _ _ _ | exact (h _ _).symm | exact (h _).symm | grind only
#print axioms test_0_0

set_option maxHeartbeats 20000 in
theorem test_10_79 {G : Type} (op : G → G → G) (h : L2 op) : L381 op := by
  unfold L2 at h
  unfold L381
  intro x y z
  first | exact h _ _ | exact h _ | exact h _ _ _ | exact h _ _ _ _ | exact h _ _ _ _ _ | exact (h _ _).symm | exact (h _).symm | grind only
#print axioms test_10_79

set_option maxHeartbeats 20000 in
theorem test_11_86 {G : Type} (op : G → G → G) (h : L2 op) : L387 op := by
  unfold L2 at h
  unfold L387
  intro x y
  first | exact h _ _ | exact h _ | exact h _ _ _ | exact h _ _ _ _ | exact h _ _ _ _ _ | exact (h _ _).symm | exact (h _).symm | grind only
#print axioms test_11_86

set_option maxHeartbeats 20000 in
theorem test_12_94 {G : Type} (op : G → G → G) (h : L2 op) : L1689 op := by
  unfold L2 at h
  unfold L1689
  intro x y z
  first | exact h _ _ | exact h _ | exact h _ _ _ | exact h _ _ _ _ | exact h _ _ _ _ _ | exact (h _ _).symm | exact (h _).symm | grind only
#print axioms test_12_94

set_option maxHeartbeats 20000 in
theorem test_13_101 {G : Type} (op : G → G → G) (h : L2 op) : L3744 op := by
  unfold L2 at h
  unfold L3744
  intro w x y z
  first | exact h _ _ | exact h _ | exact h _ _ _ | exact h _ _ _ _ | exact h _ _ _ _ _ | exact (h _ _).symm | exact (h _).symm | grind only
#print axioms test_13_101

set_option maxHeartbeats 20000 in
theorem test_14_108 {G : Type} (op : G → G → G) (h : L2 op) : L4522 op := by
  unfold L2 at h
  unfold L4522
  intro u w x y z
  first | exact h _ _ | exact h _ | exact h _ _ _ | exact h _ _ _ _ | exact h _ _ _ _ _ | exact (h _ _).symm | exact (h _).symm | grind only
#print axioms test_14_108

set_option maxHeartbeats 20000 in
theorem test_15_115 {G : Type} (op : G → G → G) (h : L2 op) : L4582 op := by
  unfold L2 at h
  unfold L4582
  intro u v w x y z
  first | exact h _ _ | exact h _ | exact h _ _ _ | exact h _ _ _ _ | exact h _ _ _ _ _ | exact (h _ _).symm | exact (h _).symm | grind only
#print axioms test_15_115

set_option maxHeartbeats 20000 in
theorem test_16_122 {G : Type} (op : G → G → G) (h : L3 op) : L8 op := by
  unfold L3 at h
  unfold L8
  intro x
  first | exact h _ _ | exact h _ | exact h _ _ _ | exact h _ _ _ _ | exact h _ _ _ _ _ | exact (h _ _).symm | exact (h _).symm | grind only
#print axioms test_16_122

set_option maxHeartbeats 20000 in
theorem test_17_128 {G : Type} (op : G → G → G) (h : L3 op) : L3722 op := by
  unfold L3 at h
  unfold L3722
  intro x y
  first | exact h _ _ | exact h _ | exact h _ _ _ | exact h _ _ _ _ | exact h _ _ _ _ _ | exact (h _ _).symm | exact (h _).symm | grind only
#print axioms test_17_128

set_option maxHeartbeats 20000 in
theorem test_18_134 {G : Type} (op : G → G → G) (h : L4 op) : L381 op := by
  unfold L4 at h
  unfold L381
  intro x y z
  first | exact h _ _ | exact h _ | exact h _ _ _ | exact h _ _ _ _ | exact h _ _ _ _ _ | exact (h _ _).symm | exact (h _).symm | grind only
#print axioms test_18_134

set_option maxHeartbeats 20000 in
theorem test_19_143 {G : Type} (op : G → G → G) (h : L5 op) : L3 op := by
  unfold L5 at h
  unfold L3
  intro x
  first | exact h _ _ | exact h _ | exact h _ _ _ | exact h _ _ _ _ | exact h _ _ _ _ _ | exact (h _ _).symm | exact (h _).symm | grind only
#print axioms test_19_143

set_option maxHeartbeats 20000 in
theorem test_1_7 {G : Type} (op : G → G → G) (h : L2 op) : L4 op := by
  unfold L2 at h
  unfold L4
  intro x y
  first | exact h _ _ | exact h _ | exact h _ _ _ | exact h _ _ _ _ | exact h _ _ _ _ _ | exact (h _ _).symm | exact (h _).symm | grind only
#print axioms test_1_7

set_option maxHeartbeats 20000 in
theorem test_20_152 {G : Type} (op : G → G → G) (h : L5 op) : L8 op := by
  unfold L5 at h
  unfold L8
  intro x
  first | exact h _ _ | exact h _ | exact h _ _ _ | exact h _ _ _ _ | exact h _ _ _ _ _ | exact (h _ _).symm | exact (h _).symm | grind only
#print axioms test_20_152

set_option maxHeartbeats 20000 in
theorem test_21_161 {G : Type} (op : G → G → G) (h : L5 op) : L39 op := by
  unfold L5 at h
  unfold L39
  intro x y
  first | exact h _ _ | exact h _ | exact h _ _ _ | exact h _ _ _ _ | exact h _ _ _ _ _ | exact (h _ _).symm | exact (h _).symm | grind only
#print axioms test_21_161

set_option maxHeartbeats 20000 in
theorem test_22_170 {G : Type} (op : G → G → G) (h : L5 op) : L381 op := by
  unfold L5 at h
  unfold L381
  intro x y z
  first | exact h _ _ | exact h _ | exact h _ _ _ | exact h _ _ _ _ | exact h _ _ _ _ _ | exact (h _ _).symm | exact (h _).symm | grind only
#print axioms test_22_170

set_option maxHeartbeats 20000 in
theorem test_23_179 {G : Type} (op : G → G → G) (h : L5 op) : L3722 op := by
  unfold L5 at h
  unfold L3722
  intro x y
  first | exact h _ _ | exact h _ | exact h _ _ _ | exact h _ _ _ _ | exact h _ _ _ _ _ | exact (h _ _).symm | exact (h _).symm | grind only
#print axioms test_23_179

set_option maxHeartbeats 20000 in
theorem test_24_186 {G : Type} (op : G → G → G) (h : L7 op) : L3 op := by
  unfold L7 at h
  unfold L3
  intro x
  first | exact h _ _ | exact h _ | exact h _ _ _ | exact h _ _ _ _ | exact h _ _ _ _ _ | exact (h _ _).symm | exact (h _).symm | grind only
#print axioms test_24_186

set_option maxHeartbeats 20000 in
theorem test_25_194 {G : Type} (op : G → G → G) (h : L14 op) : L29 op := by
  unfold L14 at h
  unfold L29
  intro x y
  first | exact h _ _ | exact h _ | exact h _ _ _ | exact h _ _ _ _ | exact h _ _ _ _ _ | exact (h _ _).symm | exact (h _).symm | grind only
#print axioms test_25_194

set_option maxHeartbeats 20000 in
theorem test_26_202 {G : Type} (op : G → G → G) (h : L39 op) : L381 op := by
  unfold L39 at h
  unfold L381
  intro x y z
  first | exact h _ _ | exact h _ | exact h _ _ _ | exact h _ _ _ _ | exact h _ _ _ _ _ | exact (h _ _).symm | exact (h _).symm | grind only
#print axioms test_26_202

set_option maxHeartbeats 20000 in
theorem test_27_208 {G : Type} (op : G → G → G) (h : L41 op) : L39 op := by
  unfold L41 at h
  unfold L39
  intro x y
  first | exact h _ _ | exact h _ | exact h _ _ _ | exact h _ _ _ _ | exact h _ _ _ _ _ | exact (h _ _).symm | exact (h _).symm | grind only
#print axioms test_27_208

set_option maxHeartbeats 20000 in
theorem test_28_214 {G : Type} (op : G → G → G) (h : L41 op) : L40 op := by
  unfold L41 at h
  unfold L40
  intro x y
  first | exact h _ _ | exact h _ | exact h _ _ _ | exact h _ _ _ _ | exact h _ _ _ _ _ | exact (h _ _).symm | exact (h _).symm | grind only
#print axioms test_28_214

set_option maxHeartbeats 20000 in
theorem test_29_225 {G : Type} (op : G → G → G) (h : L41 op) : L381 op := by
  have aux0_0 : L3722 op := bridge_41_3722 op h
  unfold L3722 at aux0_0
  unfold L41 at h
  unfold L381
  intro x y z
  first | exact h _ _ | exact h _ | exact h _ _ _ | exact h _ _ _ _ | exact h _ _ _ _ _ | exact (h _ _).symm | exact (h _).symm | grind only
#print axioms test_29_225

set_option maxHeartbeats 20000 in
theorem test_2_14 {G : Type} (op : G → G → G) (h : L2 op) : L7 op := by
  unfold L2 at h
  unfold L7
  intro x y z
  first | exact h _ _ | exact h _ | exact h _ _ _ | exact h _ _ _ _ | exact h _ _ _ _ _ | exact (h _ _).symm | exact (h _).symm | grind only
#print axioms test_2_14

set_option maxHeartbeats 20000 in
theorem test_30_226 {G : Type} (op : G → G → G) (h : L42 op) : L38 op := by
  unfold L42 at h
  unfold L38
  intro x y
  first | exact h _ _ | exact h _ | exact h _ _ _ | exact h _ _ _ _ | exact h _ _ _ _ _ | exact (h _ _).symm | exact (h _).symm | grind only
#print axioms test_30_226

set_option maxHeartbeats 20000 in
theorem test_31_231 {G : Type} (op : G → G → G) (h : L45 op) : L39 op := by
  unfold L45 at h
  unfold L39
  intro x y
  first | exact h _ _ | exact h _ | exact h _ _ _ | exact h _ _ _ _ | exact h _ _ _ _ _ | exact (h _ _).symm | exact (h _).symm | grind only
#print axioms test_31_231

set_option maxHeartbeats 20000 in
theorem test_32_236 {G : Type} (op : G → G → G) (h : L45 op) : L381 op := by
  unfold L45 at h
  unfold L381
  intro x y z
  first | exact h _ _ | exact h _ | exact h _ _ _ | exact h _ _ _ _ | exact h _ _ _ _ _ | exact (h _ _).symm | exact (h _).symm | grind only
#print axioms test_32_236

set_option maxHeartbeats 20000 in
theorem test_33_241 {G : Type} (op : G → G → G) (h : L46 op) : L39 op := by
  unfold L46 at h
  unfold L39
  intro x y
  first | exact h _ _ | exact h _ | exact h _ _ _ | exact h _ _ _ _ | exact h _ _ _ _ _ | exact (h _ _).symm | exact (h _).symm | grind only
#print axioms test_33_241

set_option maxHeartbeats 20000 in
theorem test_34_250 {G : Type} (op : G → G → G) (h : L46 op) : L40 op := by
  unfold L46 at h
  unfold L40
  intro x y
  first | exact h _ _ | exact h _ | exact h _ _ _ | exact h _ _ _ _ | exact h _ _ _ _ _ | exact (h _ _).symm | exact (h _).symm | grind only
#print axioms test_34_250

set_option maxHeartbeats 20000 in
theorem test_35_259 {G : Type} (op : G → G → G) (h : L46 op) : L381 op := by
  unfold L46 at h
  unfold L381
  intro x y z
  first | exact h _ _ | exact h _ | exact h _ _ _ | exact h _ _ _ _ | exact h _ _ _ _ _ | exact (h _ _).symm | exact (h _).symm | grind only
#print axioms test_35_259

set_option maxHeartbeats 20000 in
theorem test_36_268 {G : Type} (op : G → G → G) (h : L46 op) : L387 op := by
  unfold L46 at h
  unfold L387
  intro x y
  first | exact h _ _ | exact h _ | exact h _ _ _ | exact h _ _ _ _ | exact h _ _ _ _ _ | exact (h _ _).symm | exact (h _).symm | grind only
#print axioms test_36_268

set_option maxHeartbeats 20000 in
theorem test_37_277 {G : Type} (op : G → G → G) (h : L387 op) : L43 op := by
  unfold L387 at h
  unfold L43
  intro x y
  first | exact h _ _ | exact h _ | exact h _ _ _ | exact h _ _ _ _ | exact h _ _ _ _ _ | exact (h _ _).symm | exact (h _).symm | grind only
#print axioms test_37_277

set_option maxHeartbeats 20000 in
theorem test_39_287 {G : Type} (op : G → G → G) (h : L1571 op) : L8 op := by
  unfold L1571 at h
  unfold L8
  intro x
  first | exact h _ _ | exact h _ | exact h _ _ _ | exact h _ _ _ _ | exact h _ _ _ _ _ | exact (h _ _).symm | exact (h _).symm | grind only
#print axioms test_39_287

set_option maxHeartbeats 20000 in
theorem test_3_21 {G : Type} (op : G → G → G) (h : L2 op) : L14 op := by
  unfold L2 at h
  unfold L14
  intro x y
  first | exact h _ _ | exact h _ | exact h _ _ _ | exact h _ _ _ _ | exact h _ _ _ _ _ | exact (h _ _).symm | exact (h _).symm | grind only
#print axioms test_3_21

set_option maxHeartbeats 20000 in
theorem test_40_295 {G : Type} (op : G → G → G) (h : L1571 op) : L43 op := by
  unfold L1571 at h
  unfold L43
  intro x y
  first | exact h _ _ | exact h _ | exact h _ _ _ | exact h _ _ _ _ | exact h _ _ _ _ _ | exact (h _ _).symm | exact (h _).symm | grind only
#print axioms test_40_295

set_option maxHeartbeats 20000 in
theorem test_41_303 {G : Type} (op : G → G → G) (h : L1571 op) : L2662 op := by
  unfold L1571 at h
  unfold L2662
  intro x y
  first | exact h _ _ | exact h _ | exact h _ _ _ | exact h _ _ _ _ | exact h _ _ _ _ _ | exact (h _ _).symm | exact (h _).symm | grind only
#print axioms test_41_303

set_option maxHeartbeats 20000 in
theorem test_42_316 {G : Type} (op : G → G → G) (h : L3744 op) : L381 op := by
  have aux0_0 : L3722 op := bridge_3744_3722 op h
  unfold L3722 at aux0_0
  unfold L3744 at h
  unfold L381
  intro x y z
  first | exact h _ _ | exact h _ | exact h _ _ _ | exact h _ _ _ _ | exact h _ _ _ _ _ | exact (h _ _).symm | exact (h _).symm | grind only
#print axioms test_42_316

set_option maxHeartbeats 20000 in
theorem test_43_322 {G : Type} (op : G → G → G) (h : L3744 op) : L4512 op := by
  have aux0_0 : L3722 op := bridge_3744_3722 op h
  unfold L3722 at aux0_0
  unfold L3744 at h
  unfold L4512
  intro x y z
  first | exact h _ _ | exact h _ | exact h _ _ _ | exact h _ _ _ _ | exact h _ _ _ _ _ | exact (h _ _).symm | exact (h _).symm | grind only
#print axioms test_43_322

set_option maxHeartbeats 20000 in
theorem test_44_323 {G : Type} (op : G → G → G) (h : L4564 op) : L4512 op := by
  unfold L4564 at h
  unfold L4512
  intro x y z
  first | exact h _ _ | exact h _ | exact h _ _ _ | exact h _ _ _ _ | exact h _ _ _ _ _ | exact (h _ _).symm | exact (h _).symm | grind only
#print axioms test_44_323

set_option maxHeartbeats 20000 in
theorem test_45_328 {G : Type} (op : G → G → G) (h : L4579 op) : L4564 op := by
  unfold L4579 at h
  unfold L4564
  intro w x y z
  first | exact h _ _ | exact h _ | exact h _ _ _ | exact h _ _ _ _ | exact h _ _ _ _ _ | exact (h _ _).symm | exact (h _).symm | grind only
#print axioms test_45_328

set_option maxHeartbeats 20000 in
theorem test_46_334 {G : Type} (op : G → G → G) (h : L4582 op) : L4522 op := by
  unfold L4582 at h
  unfold L4522
  intro u w x y z
  first | exact h _ _ | exact h _ | exact h _ _ _ | exact h _ _ _ _ | exact h _ _ _ _ _ | exact (h _ _).symm | exact (h _).symm | grind only
#print axioms test_46_334

set_option maxHeartbeats 20000 in
theorem test_4_29 {G : Type} (op : G → G → G) (h : L2 op) : L23 op := by
  unfold L2 at h
  unfold L23
  intro x
  first | exact h _ _ | exact h _ | exact h _ _ _ | exact h _ _ _ _ | exact h _ _ _ _ _ | exact (h _ _).symm | exact (h _).symm | grind only
#print axioms test_4_29

set_option maxHeartbeats 20000 in
theorem test_5_36 {G : Type} (op : G → G → G) (h : L2 op) : L38 op := by
  unfold L2 at h
  unfold L38
  intro x y
  first | exact h _ _ | exact h _ | exact h _ _ _ | exact h _ _ _ _ | exact h _ _ _ _ _ | exact (h _ _).symm | exact (h _).symm | grind only
#print axioms test_5_36

set_option maxHeartbeats 20000 in
theorem test_6_44 {G : Type} (op : G → G → G) (h : L2 op) : L39 op := by
  unfold L2 at h
  unfold L39
  intro x y
  first | exact h _ _ | exact h _ | exact h _ _ _ | exact h _ _ _ _ | exact h _ _ _ _ _ | exact (h _ _).symm | exact (h _).symm | grind only
#print axioms test_6_44

set_option maxHeartbeats 20000 in
theorem test_7_52 {G : Type} (op : G → G → G) (h : L2 op) : L42 op := by
  unfold L2 at h
  unfold L42
  intro x y z
  first | exact h _ _ | exact h _ | exact h _ _ _ | exact h _ _ _ _ | exact h _ _ _ _ _ | exact (h _ _).symm | exact (h _).symm | grind only
#print axioms test_7_52

set_option maxHeartbeats 20000 in
theorem test_8_61 {G : Type} (op : G → G → G) (h : L2 op) : L43 op := by
  unfold L2 at h
  unfold L43
  intro x y
  first | exact h _ _ | exact h _ | exact h _ _ _ | exact h _ _ _ _ | exact h _ _ _ _ _ | exact (h _ _).symm | exact (h _).symm | grind only
#print axioms test_8_61

set_option maxHeartbeats 20000 in
theorem test_9_70 {G : Type} (op : G → G → G) (h : L2 op) : L46 op := by
  unfold L2 at h
  unfold L46
  intro w x y z
  first | exact h _ _ | exact h _ | exact h _ _ _ | exact h _ _ _ _ | exact h _ _ _ _ _ | exact (h _ _).symm | exact (h _).symm | grind only
#print axioms test_9_70
