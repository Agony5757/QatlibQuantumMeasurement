module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.Kalev16

open Matrix
open scoped ComplexOrder

variable {I E : Type*} [NormedAddCommGroup E]

/-- The noiseless least-residual part of Corollary 1 of arXiv:1511.01433v2.
If the measurements identify the true state among positive semidefinite
matrices, every positive semidefinite minimizer recovers it. -/
theorem strict_measurement_exact_fit (measure : Matrix I I ℂ → E)
    {truth fit : Matrix I I ℂ} {data : E} (ht : truth.PosSemidef) (hf : fit.PosSemidef)
    (hdata : measure truth = data)
    (hstrict : ∀ X : Matrix I I ℂ, X.PosSemidef → measure X = measure truth → X = truth)
    (hfit : ∀ X : Matrix I I ℂ, X.PosSemidef → ‖measure fit - data‖ ≤ ‖measure X - data‖) :
    fit = truth := by
  apply hstrict fit hf
  have hz : ‖measure fit - data‖ ≤ 0 := by simpa [hdata] using hfit truth ht
  have he := norm_eq_zero.mp (le_antisymm hz (norm_nonneg _))
  exact (sub_eq_zero.mp he).trans hdata.symm

/-- Any two fits feasible for the noisy constraint in Eq. (6) have
predicted measurement data within twice the noise radius. -/
theorem feasible_measurements_close (measure : Matrix I I ℂ → E)
    {truth fit : Matrix I I ℂ} {data : E} {ε : ℝ}
    (ht : ‖measure truth - data‖ ≤ ε) (hf : ‖measure fit - data‖ ≤ ε) :
    ‖measure fit - measure truth‖ ≤ 2 * ε := by
  rw [two_mul]
  rw [← sub_sub_sub_cancel_right (measure fit) (measure truth) data]
  exact norm_sub_le_of_le hf ht

end QatlibQuantumMeasurement.Papers.Kalev16
