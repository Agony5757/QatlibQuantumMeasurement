module

public import Mathlib.Algebra.Star.UnitaryStarAlgAut
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup

@[expose] public section

open scoped Matrix

namespace QatlibQuantumMeasurement.Concepts.OverlapLaws

/-- Changing coordinates by a unitary basis matrix preserves trace. -/
theorem trace_conj_unitary {I : Type*} [Fintype I] [DecidableEq I]
    (V : Matrix.unitaryGroup I ℂ) (A : Matrix I I ℂ) :
    Matrix.trace (Unitary.conjStarAlgAut ℂ _ V A) = Matrix.trace A := by
  rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul]

/-- The squared complex entries in a row of a unitary matrix sum to one. -/
theorem sum_normSq_row {I : Type*} [Fintype I] [DecidableEq I]
    (U : Matrix I I ℂ) (hU : U ∈ Matrix.unitaryGroup I ℂ) (i : I) :
    ∑ j, Complex.normSq (U i j) = 1 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_one]
  have h := congrArg (fun A : Matrix I I ℂ => A i i) (Matrix.mem_unitaryGroup_iff.mp hU)
  simpa only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.star_def, Complex.mul_conj, Matrix.one_apply_eq] using h

/-- The squared complex entries in a column of a unitary matrix sum to one. -/
theorem sum_normSq_col {I : Type*} [Fintype I] [DecidableEq I]
    (U : Matrix I I ℂ) (hU : U ∈ Matrix.unitaryGroup I ℂ) (j : I) :
    ∑ i, Complex.normSq (U i j) = 1 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_one]
  have h := congrArg (fun A : Matrix I I ℂ => A j j) (Matrix.mem_unitaryGroup_iff'.mp hU)
  simpa only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Matrix.one_apply_eq] using h

end QatlibQuantumMeasurement.Concepts.OverlapLaws
