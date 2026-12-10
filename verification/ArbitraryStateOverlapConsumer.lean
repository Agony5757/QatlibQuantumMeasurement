module

import QatlibQuantumMeasurement.Papers.NussCher09.GeneralProjection

open scoped Matrix ComplexOrder

/-- With a test that always predicts the first hypothesis, the finite bound follows
from the trace of the second positive semidefinite matrix. -/
example {I : Type*} [Fintype I] [DecidableEq I] (ρ σ : Matrix I I ℂ)
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    let U : Matrix I I ℂ := star (hρ.isHermitian.eigenvectorUnitary : Matrix I I ℂ) *
      (hσ.isHermitian.eigenvectorUnitary : Matrix I I ℂ)
    (1 / 4 : ℝ) * (∑ i, ∑ j,
      min (hρ.isHermitian.eigenvalues i * Complex.normSq (U i j))
          (hσ.isHermitian.eigenvalues j * Complex.normSq (U i j))) ≤
    (1 / 2 : ℝ) * (Matrix.trace σ).re := by
  simpa only [mul_zero, Matrix.trace_zero, Complex.zero_re, sub_zero, mul_one, zero_add] using
    QatlibQuantumMeasurement.Papers.NussCher09.error_ge_spectral_overlap
      ρ σ (0 : Matrix I I ℂ) hρ hσ Matrix.conjTranspose_zero (zero_mul 0)
