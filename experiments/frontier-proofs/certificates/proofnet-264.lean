import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Separation.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Convert
import Mathlib.GroupTheory.Sylow
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Bases
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Ideal.Basic

open Fintype Set Real Ideal Polynomial
open scoped BigOperators
set_option maxHeartbeats 200000
theorem zr_textbook_test {G : Type*} [Group G] {G' : Type*} [Group G']
    (φ : G →* G') (hφ : Function.Surjective φ) (N : Subgroup G) [N.Normal] :
    (Subgroup.map φ N).Normal := by
  exact Subgroup.Normal.map (inferInstance : N.Normal) φ hφ
#print axioms zr_textbook_test
