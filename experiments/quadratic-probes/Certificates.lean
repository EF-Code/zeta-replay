import Lean

namespace ZetaDiscovery

inductive Step where
  | down
  | right

open Step

def rights : List Step → Nat
  | [] => 0
  | right :: xs => rights xs + 1
  | down :: xs => rights xs

def downs : List Step → Nat
  | [] => 0
  | down :: xs => downs xs + 1
  | right :: xs => downs xs

-- The number of right-before-down pairs.
def area : List Step → Nat
  | [] => 0
  | down :: xs => area xs
  | right :: xs => area xs + downs xs

def swapSteps : List Step → List Step
  | [] => []
  | down :: xs => right :: swapSteps xs
  | right :: xs => down :: swapSteps xs

end ZetaDiscovery

namespace ZetaDiscovery
open Step

def reversePath : List Step → List Step
  | [] => []
  | s :: xs => reversePath xs ++ [s]

def doubleSteps : List Step → List Step
  | [] => []
  | s :: xs => s :: s :: doubleSteps xs

-- Fixed lemmas for the prover. None mentions either target transformation.
theorem rights_append_step (xs : List Step) (s : Step) :
    rights (xs ++ [s]) = rights xs + (match s with | right => 1 | down => 0) := by
  induction xs with
  | nil => cases s <;> decide
  | cons x xs ih =>
      cases x <;> simp only [List.cons_append, rights, ih] <;> omega

theorem downs_append_step (xs : List Step) (s : Step) :
    downs (xs ++ [s]) = downs xs + (match s with | down => 1 | right => 0) := by
  induction xs with
  | nil => cases s <;> decide
  | cons x xs ih =>
      cases x <;> simp only [List.cons_append, downs, ih] <;> omega

theorem area_append_step (xs : List Step) (s : Step) :
    area (xs ++ [s]) = area xs + (match s with | down => rights xs | right => 0) := by
  induction xs with
  | nil => cases s <;> decide
  | cons x xs ih =>
      cases x <;> cases s <;> simp only [List.cons_append, area, rights, ih, downs_append_step] <;> omega

end ZetaDiscovery

open ZetaDiscovery ZetaDiscovery.Step
set_option linter.unusedSimpArgs false
namespace ZetaDiscovery
open Step

def qRepeat (xs : List Step) := xs ++ xs
def qMirror (xs : List Step) := xs ++ reversePath xs
def qSwapTail (xs : List Step) := xs ++ swapSteps xs
def qSwapHead (xs : List Step) := swapSteps xs ++ xs
def qTriple (xs : List Step) := (xs ++ xs) ++ xs

theorem qRightsAppend (xs ys : List Step) :
    rights (xs ++ ys) = rights xs + rights ys := by
  induction xs with
  | nil => simp [rights]
  | cons s xs ih => cases s <;> simp only [List.cons_append, rights, ih] <;> omega

theorem qDownsAppend (xs ys : List Step) :
    downs (xs ++ ys) = downs xs + downs ys := by
  induction xs with
  | nil => simp [downs]
  | cons s xs ih => cases s <;> simp only [List.cons_append, downs, ih] <;> omega

theorem qAreaAppend (xs ys : List Step) :
    area (xs ++ ys) = area xs + area ys + rights xs * downs ys := by
  induction xs with
  | nil => simp [area, rights]
  | cons s xs ih =>
    cases s <;> simp only [List.cons_append, area, rights, qDownsAppend, ih, Nat.succ_mul] <;> omega

theorem qReverseRights (xs : List Step) : rights (reversePath xs) = rights xs := by
  induction xs with
  | nil => decide
  | cons s xs ih =>
    cases s <;> simp only [reversePath, rights, rights_append_step, ih] <;> omega

theorem qReverseDowns (xs : List Step) : downs (reversePath xs) = downs xs := by
  induction xs with
  | nil => decide
  | cons s xs ih =>
    cases s <;> simp only [reversePath, downs, downs_append_step, ih] <;> omega

theorem qReverseArea (xs : List Step) :
    area (reversePath xs) + area xs = rights xs * downs xs := by
  induction xs with
  | nil => decide
  | cons s xs ih =>
    cases s <;>
      simp only [reversePath, area, rights, downs, area_append_step, qReverseRights,
                 Nat.succ_mul, Nat.mul_succ] at ih ⊢ <;> omega

theorem qSwapRights (xs : List Step) : rights (swapSteps xs) = downs xs := by
  induction xs with
  | nil => decide
  | cons s xs ih => cases s <;> simp only [swapSteps, rights, downs, ih]

theorem qSwapDowns (xs : List Step) : downs (swapSteps xs) = rights xs := by
  induction xs with
  | nil => decide
  | cons s xs ih => cases s <;> simp only [swapSteps, rights, downs, ih]

theorem qSwapArea (xs : List Step) :
    area (swapSteps xs) + area xs = rights xs * downs xs := by
  induction xs with
  | nil => decide
  | cons s xs ih =>
    cases s <;> simp only [swapSteps, rights, downs, area, qSwapDowns,
                          Nat.succ_mul, Nat.mul_succ] at ih ⊢ <;> omega

def qSignal (k rr rd dd a b c rights downs inv : Nat) : Nat :=
  k * inv + rr * (rights * rights) + rd * (rights * downs) +
  dd * (downs * downs) + a * rights + b * downs + c

theorem qBasisIdentifies (k rr rd dd a b c k' rr' rd' dd' a' b' c' : Nat)
    (h0 : qSignal k rr rd dd a b c 0 0 0 = qSignal k' rr' rd' dd' a' b' c' 0 0 0)
    (hD : qSignal k rr rd dd a b c 0 1 0 = qSignal k' rr' rd' dd' a' b' c' 0 1 0)
    (hR : qSignal k rr rd dd a b c 1 0 0 = qSignal k' rr' rd' dd' a' b' c' 1 0 0)
    (hDD : qSignal k rr rd dd a b c 0 2 0 = qSignal k' rr' rd' dd' a' b' c' 0 2 0)
    (hRR : qSignal k rr rd dd a b c 2 0 0 = qSignal k' rr' rd' dd' a' b' c' 2 0 0)
    (hDR : qSignal k rr rd dd a b c 1 1 0 = qSignal k' rr' rd' dd' a' b' c' 1 1 0)
    (hRD : qSignal k rr rd dd a b c 1 1 1 = qSignal k' rr' rd' dd' a' b' c' 1 1 1) :
    k=k' ∧ rr=rr' ∧ rd=rd' ∧ dd=dd' ∧ a=a' ∧ b=b' ∧ c=c' := by
  simp only [qSignal, Nat.mul_zero, Nat.mul_one, Nat.zero_mul,
             Nat.add_zero, Nat.zero_add] at *
  omega

theorem qTripleOutsideGrammar (xs : List Step) :
    area (qTriple xs) = 3 * area xs + 3 * (rights xs * downs xs) := by
  simp only [qTriple, qAreaAppend, qRightsAppend, Nat.add_mul] <;> omega

end ZetaDiscovery

theorem law_qRepeat_0_0_0_0_0_0_0 : ¬ (area (qRepeat ([down, right] : List Step)) = 0) := by decide

theorem law_qMirror_0_0_0_0_0_0_0 : ¬ (area (qMirror ([down, right] : List Step)) = 0) := by decide

theorem law_qSwapTail_0_0_0_0_1_0_0 : ¬ (area (qSwapTail ([down, right] : List Step)) = rights ([down, right] : List Step)) := by decide

theorem law_qSwapHead_0_0_0_0_0_1_0 : ¬ (area (qSwapHead ([down, down] : List Step)) = downs ([down, down] : List Step)) := by decide

theorem law_qTriple_0_0_0_0_0_0_0 : ¬ (area (qTriple ([down, right] : List Step)) = 0) := by decide

theorem law_qRepeat_0_0_1_0_0_0_0 : ¬ (area (qRepeat ([right, down] : List Step)) = (rights ([right, down] : List Step) * downs ([right, down] : List Step))) := by decide

theorem law_qMirror_0_0_2_0_0_0_0 (xs : List Step) : area (qMirror xs) = 2 * (rights xs * downs xs) := by
  simp only [qMirror, qAreaAppend, qReverseDowns, qSwapDowns, qSwapRights]
  try have hRev := qReverseArea xs
  try have hSwap := qSwapArea xs
  omega

theorem law_qSwapTail_0_1_1_0_0_0_0 (xs : List Step) : area (qSwapTail xs) = (rights xs * rights xs) + (rights xs * downs xs) := by
  simp only [qSwapTail, qAreaAppend, qReverseDowns, qSwapDowns, qSwapRights]
  try have hRev := qReverseArea xs
  try have hSwap := qSwapArea xs
  omega

theorem law_qSwapHead_0_0_1_1_0_0_0 (xs : List Step) : area (qSwapHead xs) = (rights xs * downs xs) + (downs xs * downs xs) := by
  simp only [qSwapHead, qAreaAppend, qReverseDowns, qSwapDowns, qSwapRights]
  try have hRev := qReverseArea xs
  try have hSwap := qSwapArea xs
  omega

theorem law_qRepeat_2_0_1_0_0_0_0 (xs : List Step) : area (qRepeat xs) = 2 * area xs + (rights xs * downs xs) := by
  simp only [qRepeat, qAreaAppend, qReverseDowns, qSwapDowns, qSwapRights]
  try have hRev := qReverseArea xs
  try have hSwap := qSwapArea xs
  omega

theorem law_qTriple_1_0_2_0_2_0_0 : ¬ (area (qTriple ([right] : List Step)) = area ([right] : List Step) + 2 * (rights ([right] : List Step) * downs ([right] : List Step)) + 2 * rights ([right] : List Step)) := by decide

#print axioms ZetaDiscovery.qRightsAppend
#print axioms ZetaDiscovery.qDownsAppend
#print axioms ZetaDiscovery.qAreaAppend
#print axioms ZetaDiscovery.qReverseRights
#print axioms ZetaDiscovery.qReverseDowns
#print axioms ZetaDiscovery.qReverseArea
#print axioms ZetaDiscovery.qSwapRights
#print axioms ZetaDiscovery.qSwapDowns
#print axioms ZetaDiscovery.qSwapArea
#print axioms ZetaDiscovery.qBasisIdentifies
#print axioms ZetaDiscovery.qTripleOutsideGrammar
#print axioms law_qRepeat_0_0_0_0_0_0_0
#print axioms law_qMirror_0_0_0_0_0_0_0
#print axioms law_qSwapTail_0_0_0_0_1_0_0
#print axioms law_qSwapHead_0_0_0_0_0_1_0
#print axioms law_qTriple_0_0_0_0_0_0_0
#print axioms law_qRepeat_0_0_1_0_0_0_0
#print axioms law_qMirror_0_0_2_0_0_0_0
#print axioms law_qSwapTail_0_1_1_0_0_0_0
#print axioms law_qSwapHead_0_0_1_1_0_0_0
#print axioms law_qRepeat_2_0_1_0_0_0_0
#print axioms law_qTriple_1_0_2_0_2_0_0
