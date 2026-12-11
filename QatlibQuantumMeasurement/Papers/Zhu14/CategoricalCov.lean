module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.Zhu14

open Matrix

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The single-shot categorical covariance in the orthonormal readout
coordinates in arXiv:1404.3453v2. -/
def categoricalCov (p : I → ℝ) : Matrix I I ℝ :=
  Matrix.diagonal p - Matrix.vecMulVec p p

/-- The scaled mean-squared error for the readout coordinates is the
trace of the categorical covariance, as in Eq. (19). -/
theorem categorical_covariance_trace (p : I → ℝ) (hp : ∑ i, p i = 1) :
    (categoricalCov p).trace = 1 - ∑ i, (p i) ^ 2 := by
  simp [categoricalCov, Matrix.trace, Matrix.diag_apply,
    Matrix.vecMulVec_apply, hp, pow_two]

end QatlibQuantumMeasurement.Papers.Zhu14
