import Lean
import Std.Tactic.BVDecide
set_option maxHeartbeats 150000
set_option linter.unusedVariables false


theorem diagnosis_array_isEqvAux_57 : #[0, 1, 2].allDiff = true := by
  decide +kernel

#print axioms diagnosis_array_isEqvAux_57



theorem diagnosis_int_toBitVec_28 (a b c d e : USize) (h : System.Platform.numBits = 64) : ((a + (b * c)) < (b - d / e)) ↔ (a.toBitVec64 h + b.toBitVec64 h * c.toBitVec64 h < b.toBitVec64 h - d.toBitVec64 h / e.toBitVec64 h) := by
  simp only [int_toBitVec_meta, h]

#print axioms diagnosis_int_toBitVec_28



theorem diagnosis_int_toBitVec_43 (a b c d e : USize) (h : System.Platform.numBits = 64) : ((a + (b * c)) ≤ (b - d / e)) ↔ (a.toBitVec64 h + b.toBitVec64 h * c.toBitVec64 h ≤ b.toBitVec64 h - d.toBitVec64 h / e.toBitVec64 h) := by
  simp only [int_toBitVec_meta, h]

#print axioms diagnosis_int_toBitVec_43
