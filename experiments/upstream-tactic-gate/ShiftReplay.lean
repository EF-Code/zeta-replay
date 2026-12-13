import Lean

set_option maxHeartbeats 150000

-- Post-run diagnostic: use existing library proofs, not native evaluation.
macro "zr_shift" : tactic => `(tactic|
  first
  | (simp only [BitVec.le_def, BitVec.toNat_ushiftRight]; exact Nat.shiftRight_le _ _)
  | (apply BitVec.eq_of_getElem_eq; intro i hi
     rw [BitVec.getElem_sshiftRight, BitVec.getElem_allOnes]
     split
     · apply BitVec.getElem_allOnes
     · rw [BitVec.msb_allOnes (by omega)]))

theorem replay_unsigned (x : BitVec 16) (n : Nat) : x >>> n ≤ x := by zr_shift
theorem replay_signed (n : Nat) : (BitVec.allOnes 16).sshiftRight n = BitVec.allOnes 16 := by zr_shift

theorem replay_unsigned_general (x : BitVec w) (n : Nat) : x >>> n ≤ x := by zr_shift
theorem replay_signed_general (w n : Nat) : (BitVec.allOnes w).sshiftRight n = BitVec.allOnes w := by zr_shift

-- The reverse inequality and a zero-fill assertion for signed shifting
-- all ones fail at concrete inputs. Ordinary kernel decide checks witnesses.
theorem reverse_order_counterexample : ¬ ((1 : BitVec 8) ≤ (1 : BitVec 8) >>> (1 : Nat)) := by decide
theorem zero_fill_counterexample : (BitVec.allOnes 8).sshiftRight 1 ≠ 0 := by decide

#print axioms replay_unsigned
#print axioms replay_signed
#print axioms replay_unsigned_general
#print axioms replay_signed_general
#print axioms reverse_order_counterexample
#print axioms zero_fill_counterexample
