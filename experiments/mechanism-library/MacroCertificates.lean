import Lean
set_option maxHeartbeats 150000
set_option linter.unusedSimpArgs false

namespace ZR_recurrences
def zrMeter : Nat → Nat
  | 0 => 0
  | n+1 => zrMeter n + 7
def zrTriangle : Nat → Nat
  | 0 => 0
  | n+1 => zrTriangle n + n
def zrRamp : Nat → Nat
  | 0 => 0
  | n+1 => zrRamp n + (3*n+4)
def zrAfter : Nat → Nat
  | 0 => 0
  | n+1 => zrAfter n + (n+1)
theorem cert_meter (n : Nat) : zrMeter n = 7*n := by
  induction n <;> simp_all only [zrMeter, zrTriangle, zrRamp, zrAfter, List.cons_append, List.length_replicate, Nat.add_mul, Nat.mul_add, Nat.mul_succ, Nat.succ_mul, Nat.zero_add, Nat.zero_mul] <;> omega
#print axioms cert_meter

theorem cert_ramp (n : Nat) : zrRamp n = 3*zrTriangle n + 4*n := by
  induction n <;> simp_all only [zrMeter, zrTriangle, zrRamp, zrAfter, List.cons_append, List.length_replicate, Nat.add_mul, Nat.mul_add, Nat.mul_succ, Nat.succ_mul, Nat.zero_add, Nat.zero_mul] <;> omega
#print axioms cert_ramp

theorem cert_after (n : Nat) : zrAfter n = zrTriangle n+n := by
  induction n <;> simp_all only [zrMeter, zrTriangle, zrRamp, zrAfter, List.cons_append, List.length_replicate, Nat.add_mul, Nat.mul_add, Nat.mul_succ, Nat.succ_mul, Nat.zero_add, Nat.zero_mul] <;> omega
#print axioms cert_after

theorem cert_meter_double (n : Nat) : zrMeter n + zrMeter n = 14*n := by
  induction n <;> simp_all only [zrMeter, zrTriangle, zrRamp, zrAfter, List.cons_append, List.length_replicate, Nat.add_mul, Nat.mul_add, Nat.mul_succ, Nat.succ_mul, Nat.zero_add, Nat.zero_mul] <;> omega
#print axioms cert_meter_double

theorem cert_ramp_offset (n : Nat) : zrRamp (n+1) = zrRamp n+3*n+4 := by
  induction n <;> simp_all only [zrMeter, zrTriangle, zrRamp, zrAfter, List.cons_append, List.length_replicate, Nat.add_mul, Nat.mul_add, Nat.mul_succ, Nat.succ_mul, Nat.zero_add, Nat.zero_mul] <;> omega
#print axioms cert_ramp_offset

theorem refutation : ¬ (zrMeter 1 = 6*1) := by
  decide
#print axioms refutation

end ZR_recurrences

namespace ZR_instruction_lists
inductive ZrInstr where
  | read
  | write
  | idle
open ZrInstr
def zrCharge : List ZrInstr → Nat
  | [] => 0
  | ZrInstr.read :: xs => zrCharge xs + 2
  | ZrInstr.write :: xs => zrCharge xs + 5
  | ZrInstr.idle :: xs => zrCharge xs
def zrStrip : List ZrInstr → List ZrInstr
  | [] => []
  | ZrInstr.idle :: xs => zrStrip xs
  | ZrInstr.read :: xs => ZrInstr.read :: zrStrip xs
  | ZrInstr.write :: xs => ZrInstr.write :: zrStrip xs
def zrDuplicate : List ZrInstr → List ZrInstr
  | [] => []
  | x :: xs => x :: x :: zrDuplicate xs
def zrFlip : List ZrInstr → List ZrInstr
  | [] => []
  | ZrInstr.read :: xs => ZrInstr.write :: zrFlip xs
  | ZrInstr.write :: xs => ZrInstr.read :: zrFlip xs
  | ZrInstr.idle :: xs => idle :: zrFlip xs
def zrActive : List ZrInstr → Nat
  | [] => 0
  | ZrInstr.idle :: xs => zrActive xs
  | ZrInstr.read :: xs => zrActive xs + 1
  | ZrInstr.write :: xs => zrActive xs + 1
theorem aux_strip_charge (xs ys : List ZrInstr) : zrCharge (xs ++ ys) = zrCharge xs + zrCharge ys := by
  induction xs with
  | nil => simp_all only [zrCharge, zrStrip, zrDuplicate, zrFlip, zrActive, List.cons_append, List.length_replicate, Nat.add_mul, Nat.mul_add, Nat.mul_succ, Nat.succ_mul, Nat.zero_add, Nat.zero_mul, List.nil_append]
  | cons x xs ih => cases x <;> simp_all only [zrCharge, zrStrip, zrDuplicate, zrFlip, zrActive, List.cons_append, List.length_replicate, Nat.add_mul, Nat.mul_add, Nat.mul_succ, Nat.succ_mul, Nat.zero_add, Nat.zero_mul, List.cons_append] <;> omega

theorem cert_strip_charge (xs : List ZrInstr) : zrCharge (zrStrip xs) = zrCharge xs := by
  induction xs with
  | nil => simp_all only [zrCharge, zrStrip, zrDuplicate, zrFlip, zrActive, aux_strip_charge, List.cons_append, List.length_replicate, Nat.add_mul, Nat.mul_add, Nat.mul_succ, Nat.succ_mul, Nat.zero_add, Nat.zero_mul]
  | cons x xs ih => cases x <;> simp_all only [zrCharge, zrStrip, zrDuplicate, zrFlip, zrActive, aux_strip_charge, List.cons_append, List.length_replicate, Nat.add_mul, Nat.mul_add, Nat.mul_succ, Nat.succ_mul, Nat.zero_add, Nat.zero_mul] <;> omega
#print axioms cert_strip_charge

theorem aux_dup_charge (xs ys : List ZrInstr) : zrCharge (xs ++ ys) = zrCharge xs + zrCharge ys := by
  induction xs with
  | nil => simp_all only [zrCharge, zrStrip, zrDuplicate, zrFlip, zrActive, List.cons_append, List.length_replicate, Nat.add_mul, Nat.mul_add, Nat.mul_succ, Nat.succ_mul, Nat.zero_add, Nat.zero_mul, List.nil_append]
  | cons x xs ih => cases x <;> simp_all only [zrCharge, zrStrip, zrDuplicate, zrFlip, zrActive, List.cons_append, List.length_replicate, Nat.add_mul, Nat.mul_add, Nat.mul_succ, Nat.succ_mul, Nat.zero_add, Nat.zero_mul, List.cons_append] <;> omega

theorem cert_dup_charge (xs : List ZrInstr) : zrCharge (zrDuplicate xs) = 2*zrCharge xs := by
  induction xs with
  | nil => simp_all only [zrCharge, zrStrip, zrDuplicate, zrFlip, zrActive, aux_dup_charge, List.cons_append, List.length_replicate, Nat.add_mul, Nat.mul_add, Nat.mul_succ, Nat.succ_mul, Nat.zero_add, Nat.zero_mul]
  | cons x xs ih => cases x <;> simp_all only [zrCharge, zrStrip, zrDuplicate, zrFlip, zrActive, aux_dup_charge, List.cons_append, List.length_replicate, Nat.add_mul, Nat.mul_add, Nat.mul_succ, Nat.succ_mul, Nat.zero_add, Nat.zero_mul] <;> omega
#print axioms cert_dup_charge

theorem cert_flip_twice (xs : List ZrInstr) : zrFlip (zrFlip xs) = xs := by
  induction xs with
  | nil => simp_all only [zrCharge, zrStrip, zrDuplicate, zrFlip, zrActive, List.cons_append, List.length_replicate, Nat.add_mul, Nat.mul_add, Nat.mul_succ, Nat.succ_mul, Nat.zero_add, Nat.zero_mul]
  | cons x xs ih => cases x <;> simp_all only [zrCharge, zrStrip, zrDuplicate, zrFlip, zrActive, List.cons_append, List.length_replicate, Nat.add_mul, Nat.mul_add, Nat.mul_succ, Nat.succ_mul, Nat.zero_add, Nat.zero_mul] <;> omega
#print axioms cert_flip_twice

theorem aux_flip_sum (xs ys : List ZrInstr) : zrCharge (xs ++ ys) = zrCharge xs + zrCharge ys := by
  induction xs with
  | nil => simp_all only [zrCharge, zrStrip, zrDuplicate, zrFlip, zrActive, List.cons_append, List.length_replicate, Nat.add_mul, Nat.mul_add, Nat.mul_succ, Nat.succ_mul, Nat.zero_add, Nat.zero_mul, List.nil_append]
  | cons x xs ih => cases x <;> simp_all only [zrCharge, zrStrip, zrDuplicate, zrFlip, zrActive, List.cons_append, List.length_replicate, Nat.add_mul, Nat.mul_add, Nat.mul_succ, Nat.succ_mul, Nat.zero_add, Nat.zero_mul, List.cons_append] <;> omega

theorem cert_flip_sum (xs : List ZrInstr) : zrCharge (zrFlip xs)+zrCharge xs = 7*zrActive xs := by
  induction xs with
  | nil => simp_all only [zrCharge, zrStrip, zrDuplicate, zrFlip, zrActive, aux_flip_sum, List.cons_append, List.length_replicate, Nat.add_mul, Nat.mul_add, Nat.mul_succ, Nat.succ_mul, Nat.zero_add, Nat.zero_mul]
  | cons x xs ih => cases x <;> simp_all only [zrCharge, zrStrip, zrDuplicate, zrFlip, zrActive, aux_flip_sum, List.cons_append, List.length_replicate, Nat.add_mul, Nat.mul_add, Nat.mul_succ, Nat.succ_mul, Nat.zero_add, Nat.zero_mul] <;> omega
#print axioms cert_flip_sum

theorem aux_strip_active (xs ys : List ZrInstr) : zrActive (xs ++ ys) = zrActive xs + zrActive ys := by
  induction xs with
  | nil => simp_all only [zrCharge, zrStrip, zrDuplicate, zrFlip, zrActive, List.cons_append, List.length_replicate, Nat.add_mul, Nat.mul_add, Nat.mul_succ, Nat.succ_mul, Nat.zero_add, Nat.zero_mul, List.nil_append]
  | cons x xs ih => cases x <;> simp_all only [zrCharge, zrStrip, zrDuplicate, zrFlip, zrActive, List.cons_append, List.length_replicate, Nat.add_mul, Nat.mul_add, Nat.mul_succ, Nat.succ_mul, Nat.zero_add, Nat.zero_mul, List.cons_append] <;> omega

theorem cert_strip_active (xs : List ZrInstr) : zrActive (zrStrip xs) = zrActive xs := by
  induction xs with
  | nil => simp_all only [zrCharge, zrStrip, zrDuplicate, zrFlip, zrActive, aux_strip_active, List.cons_append, List.length_replicate, Nat.add_mul, Nat.mul_add, Nat.mul_succ, Nat.succ_mul, Nat.zero_add, Nat.zero_mul]
  | cons x xs ih => cases x <;> simp_all only [zrCharge, zrStrip, zrDuplicate, zrFlip, zrActive, aux_strip_active, List.cons_append, List.length_replicate, Nat.add_mul, Nat.mul_add, Nat.mul_succ, Nat.succ_mul, Nat.zero_add, Nat.zero_mul] <;> omega
#print axioms cert_strip_active

theorem refutation : ¬ (zrCharge (zrFlip [ZrInstr.read]) = zrCharge [ZrInstr.read]) := by
  decide
#print axioms refutation

end ZR_instruction_lists

namespace ZR_branching_trees
inductive ZrTree where
  | leaf (n : Nat)
  | fork (l r : ZrTree)
open ZrTree
def zrWeight : ZrTree → Nat
  | leaf n => n
  | fork l r => zrWeight l + zrWeight r
def zrLeaves : ZrTree → Nat
  | leaf _ => 1
  | fork l r => zrLeaves l + zrLeaves r
def zrNodes : ZrTree → Nat
  | leaf _ => 1
  | fork l r => zrNodes l + zrNodes r + 1
def zrMirror : ZrTree → ZrTree
  | leaf n => leaf n
  | fork l r => fork (zrMirror r) (zrMirror l)
def zrBump : ZrTree → ZrTree
  | leaf n => leaf (n+1)
  | fork l r => fork (zrBump l) (zrBump r)
theorem cert_mirror_weight (t : ZrTree) : zrWeight (zrMirror t) = zrWeight t := by
  induction t <;> simp_all only [zrWeight, zrLeaves, zrNodes, zrMirror, zrBump, List.cons_append, List.length_replicate, Nat.add_mul, Nat.mul_add, Nat.mul_succ, Nat.succ_mul, Nat.zero_add, Nat.zero_mul] <;> omega
#print axioms cert_mirror_weight

theorem cert_nodes_leaves (t : ZrTree) : zrNodes t + 1 = 2*zrLeaves t := by
  induction t <;> simp_all only [zrWeight, zrLeaves, zrNodes, zrMirror, zrBump, List.cons_append, List.length_replicate, Nat.add_mul, Nat.mul_add, Nat.mul_succ, Nat.succ_mul, Nat.zero_add, Nat.zero_mul] <;> omega
#print axioms cert_nodes_leaves

theorem cert_mirror_involution (t : ZrTree) : zrMirror (zrMirror t) = t := by
  induction t <;> simp_all only [zrWeight, zrLeaves, zrNodes, zrMirror, zrBump, List.cons_append, List.length_replicate, Nat.add_mul, Nat.mul_add, Nat.mul_succ, Nat.succ_mul, Nat.zero_add, Nat.zero_mul] <;> omega
#print axioms cert_mirror_involution

theorem cert_bump_weight (t : ZrTree) : zrWeight (zrBump t) = zrWeight t+zrLeaves t := by
  induction t <;> simp_all only [zrWeight, zrLeaves, zrNodes, zrMirror, zrBump, List.cons_append, List.length_replicate, Nat.add_mul, Nat.mul_add, Nat.mul_succ, Nat.succ_mul, Nat.zero_add, Nat.zero_mul] <;> omega
#print axioms cert_bump_weight

theorem cert_bump_leaves (t : ZrTree) : zrLeaves (zrBump t) = zrLeaves t := by
  induction t <;> simp_all only [zrWeight, zrLeaves, zrNodes, zrMirror, zrBump, List.cons_append, List.length_replicate, Nat.add_mul, Nat.mul_add, Nat.mul_succ, Nat.succ_mul, Nat.zero_add, Nat.zero_mul] <;> omega
#print axioms cert_bump_leaves

theorem refutation : ¬ (zrNodes (ZrTree.fork (ZrTree.leaf 0) (ZrTree.leaf 1)) = zrLeaves (ZrTree.fork (ZrTree.leaf 0) (ZrTree.leaf 1))) := by
  decide
#print axioms refutation

end ZR_branching_trees

namespace ZR_composition
inductive ZrToken where
  | low
  | high
  | skip
open ZrToken
def zrFee : List ZrToken → Nat
  | [] => 0
  | low :: xs => zrFee xs + 3
  | high :: xs => zrFee xs + 8
  | skip :: xs => zrFee xs
def zrNonzero : List ZrToken → Nat
  | [] => 0
  | low :: xs => zrNonzero xs + 1
  | high :: xs => zrNonzero xs + 1
  | skip :: xs => zrNonzero xs
def zrJoin (xs ys : List ZrToken) : List ZrToken := xs ++ ys
def zrTrip (xs : List ZrToken) := zrJoin (zrJoin xs xs) xs
def zrSandwich (xs ys : List ZrToken) := zrJoin (zrJoin xs ys) xs
theorem aux_fee_trip (xs ys : List ZrToken) : zrFee (xs ++ ys) = zrFee xs + zrFee ys := by
  induction xs with
  | nil => simp_all only [zrFee, zrNonzero, zrJoin, zrTrip, zrSandwich, List.cons_append, List.length_replicate, Nat.add_mul, Nat.mul_add, Nat.mul_succ, Nat.succ_mul, Nat.zero_add, Nat.zero_mul, List.nil_append]
  | cons x xs ih => cases x <;> simp_all only [zrFee, zrNonzero, zrJoin, zrTrip, zrSandwich, List.cons_append, List.length_replicate, Nat.add_mul, Nat.mul_add, Nat.mul_succ, Nat.succ_mul, Nat.zero_add, Nat.zero_mul, List.cons_append] <;> omega

theorem cert_fee_trip (xs : List ZrToken) : zrFee (zrTrip xs) = 3*zrFee xs := by
  simp only [zrFee, zrNonzero, zrJoin, zrTrip, zrSandwich, aux_fee_trip] <;> omega
#print axioms cert_fee_trip

theorem aux_fee_sandwich (xs ys : List ZrToken) : zrFee (xs ++ ys) = zrFee xs + zrFee ys := by
  induction xs with
  | nil => simp_all only [zrFee, zrNonzero, zrJoin, zrTrip, zrSandwich, List.cons_append, List.length_replicate, Nat.add_mul, Nat.mul_add, Nat.mul_succ, Nat.succ_mul, Nat.zero_add, Nat.zero_mul, List.nil_append]
  | cons x xs ih => cases x <;> simp_all only [zrFee, zrNonzero, zrJoin, zrTrip, zrSandwich, List.cons_append, List.length_replicate, Nat.add_mul, Nat.mul_add, Nat.mul_succ, Nat.succ_mul, Nat.zero_add, Nat.zero_mul, List.cons_append] <;> omega

theorem cert_fee_sandwich (xs ys : List ZrToken) : zrFee (zrSandwich xs ys) = 2*zrFee xs+zrFee ys := by
  simp only [zrFee, zrNonzero, zrJoin, zrTrip, zrSandwich, aux_fee_sandwich] <;> omega
#print axioms cert_fee_sandwich

theorem aux_nonzero_trip (xs ys : List ZrToken) : zrNonzero (xs ++ ys) = zrNonzero xs + zrNonzero ys := by
  induction xs with
  | nil => simp_all only [zrFee, zrNonzero, zrJoin, zrTrip, zrSandwich, List.cons_append, List.length_replicate, Nat.add_mul, Nat.mul_add, Nat.mul_succ, Nat.succ_mul, Nat.zero_add, Nat.zero_mul, List.nil_append]
  | cons x xs ih => cases x <;> simp_all only [zrFee, zrNonzero, zrJoin, zrTrip, zrSandwich, List.cons_append, List.length_replicate, Nat.add_mul, Nat.mul_add, Nat.mul_succ, Nat.succ_mul, Nat.zero_add, Nat.zero_mul, List.cons_append] <;> omega

theorem cert_nonzero_trip (xs : List ZrToken) : zrNonzero (zrTrip xs) = 3*zrNonzero xs := by
  simp only [zrFee, zrNonzero, zrJoin, zrTrip, zrSandwich, aux_nonzero_trip] <;> omega
#print axioms cert_nonzero_trip

theorem aux_nonzero_sandwich (xs ys : List ZrToken) : zrNonzero (xs ++ ys) = zrNonzero xs + zrNonzero ys := by
  induction xs with
  | nil => simp_all only [zrFee, zrNonzero, zrJoin, zrTrip, zrSandwich, List.cons_append, List.length_replicate, Nat.add_mul, Nat.mul_add, Nat.mul_succ, Nat.succ_mul, Nat.zero_add, Nat.zero_mul, List.nil_append]
  | cons x xs ih => cases x <;> simp_all only [zrFee, zrNonzero, zrJoin, zrTrip, zrSandwich, List.cons_append, List.length_replicate, Nat.add_mul, Nat.mul_add, Nat.mul_succ, Nat.succ_mul, Nat.zero_add, Nat.zero_mul, List.cons_append] <;> omega

theorem cert_nonzero_sandwich (xs ys : List ZrToken) : zrNonzero (zrSandwich xs ys) = 2*zrNonzero xs+zrNonzero ys := by
  simp only [zrFee, zrNonzero, zrJoin, zrTrip, zrSandwich, aux_nonzero_sandwich] <;> omega
#print axioms cert_nonzero_sandwich

theorem aux_join_swap (xs ys : List ZrToken) : zrFee (xs ++ ys) = zrFee xs + zrFee ys := by
  induction xs with
  | nil => simp_all only [zrFee, zrNonzero, zrJoin, zrTrip, zrSandwich, List.cons_append, List.length_replicate, Nat.add_mul, Nat.mul_add, Nat.mul_succ, Nat.succ_mul, Nat.zero_add, Nat.zero_mul, List.nil_append]
  | cons x xs ih => cases x <;> simp_all only [zrFee, zrNonzero, zrJoin, zrTrip, zrSandwich, List.cons_append, List.length_replicate, Nat.add_mul, Nat.mul_add, Nat.mul_succ, Nat.succ_mul, Nat.zero_add, Nat.zero_mul, List.cons_append] <;> omega

theorem cert_join_swap (xs ys : List ZrToken) : zrFee (zrJoin xs ys) = zrFee (zrJoin ys xs) := by
  simp only [zrFee, zrNonzero, zrJoin, zrTrip, zrSandwich, aux_join_swap] <;> omega
#print axioms cert_join_swap

theorem refutation : ¬ (zrFee (zrTrip [ZrToken.low]) = 2*zrFee [ZrToken.low]) := by
  decide
#print axioms refutation

end ZR_composition

#print axioms ZR_recurrences.cert_meter
#print axioms ZR_recurrences.cert_ramp
#print axioms ZR_recurrences.cert_after
#print axioms ZR_recurrences.cert_meter_double
#print axioms ZR_recurrences.cert_ramp_offset
#print axioms ZR_recurrences.refutation
#print axioms ZR_instruction_lists.cert_strip_charge
#print axioms ZR_instruction_lists.cert_dup_charge
#print axioms ZR_instruction_lists.cert_flip_twice
#print axioms ZR_instruction_lists.cert_flip_sum
#print axioms ZR_instruction_lists.cert_strip_active
#print axioms ZR_instruction_lists.refutation
#print axioms ZR_branching_trees.cert_mirror_weight
#print axioms ZR_branching_trees.cert_nodes_leaves
#print axioms ZR_branching_trees.cert_mirror_involution
#print axioms ZR_branching_trees.cert_bump_weight
#print axioms ZR_branching_trees.cert_bump_leaves
#print axioms ZR_branching_trees.refutation
#print axioms ZR_composition.cert_fee_trip
#print axioms ZR_composition.cert_fee_sandwich
#print axioms ZR_composition.cert_nonzero_trip
#print axioms ZR_composition.cert_nonzero_sandwich
#print axioms ZR_composition.cert_join_swap
#print axioms ZR_composition.refutation
