module

import QatlibQuantumMeasurement.Papers.NussCher09.TensorOverlap

open scoped Matrix ComplexOrder
open QatlibQuantumMeasurement.Papers.NussCher09

example {I : Type*} [Fintype I] [DecidableEq I]
    (ρ σ : Matrix I I ℂ) (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (n : ℕ) :
    let U : Matrix I I ℂ := star (hρ.isHermitian.eigenvectorUnitary : Matrix I I ℂ) *
      (hσ.isHermitian.eigenvectorUnitary : Matrix I I ℂ)
    (1 / 4 : ℝ) * (∑ k : CopyIndex (I × I) n,
      min (copyWeight (fun ij => hρ.isHermitian.eigenvalues ij.1 * Complex.normSq (U ij.1 ij.2)) n k)
        (copyWeight (fun ij => hσ.isHermitian.eigenvalues ij.2 * Complex.normSq (U ij.1 ij.2)) n k)) ≤
      (1 / 2 : ℝ) * (Matrix.trace (tensorCopies σ n)).re := by
  have h := projection_error_ge_product_overlap ρ σ hρ hσ n 0
    (Matrix.conjTranspose_zero) (Matrix.mul_zero 0)
  simpa using h
