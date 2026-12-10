module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section

open scoped Matrix

namespace QatlibQuantumMeasurement.Papers.NussCher09

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The trace of two real diagonal spectra in different orthonormal coordinates is
the sum of their pairwise spectral weights times the squared overlaps. -/
theorem trace_spectral_overlap (a b : I → ℝ) (U : Matrix I I ℂ) :
    Matrix.trace (Matrix.diagonal (fun i => (a i : ℂ)) *
      (U * Matrix.diagonal (fun j => (b j : ℂ)) * Uᴴ)) =
      ((∑ i, ∑ j, a i * b j * Complex.normSq (U i j) : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Complex.star_def,
    Complex.ofReal_mul, Complex.ofReal_mul]
  calc
    (a i : ℂ) * (U i j * (b j : ℂ) * (starRingEnd ℂ) (U i j))
        = (a i : ℂ) * (b j : ℂ) * (U i j * (starRingEnd ℂ) (U i j)) := by ac_rfl
    _ = (a i : ℂ) * (b j : ℂ) * (Complex.normSq (U i j) : ℂ) := by rw [Complex.mul_conj]

/-- The classical moment of the two spectral overlap laws equals the trace moment
in eigenbasis coordinates, with the zero-power convention from Theorem 2.1. -/
theorem chernoff_moment_eq_trace (a b : I → ℝ) (U : Matrix I I ℂ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) (s : ℝ) (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) :
    ((∑ i, ∑ j, (a i * Complex.normSq (U i j)) ^ (1 - s) *
      (b j * Complex.normSq (U i j)) ^ s : ℝ) : ℂ) =
    Matrix.trace (Matrix.diagonal (fun i => ((a i ^ (1 - s) : ℝ) : ℂ)) *
      (U * Matrix.diagonal (fun j => ((b j ^ s : ℝ) : ℂ)) * Uᴴ)) := by
  rw [trace_spectral_overlap]
  apply congrArg (fun x : ℝ => (x : ℂ))
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  let k := Complex.normSq (U i j)
  have hk : 0 ≤ k := Complex.normSq_nonneg _
  change (a i * k) ^ (1 - s) * (b j * k) ^ s = a i ^ (1 - s) * b j ^ s * k
  rw [Real.mul_rpow (ha i) hk, Real.mul_rpow (hb j) hk]
  calc
    _ = a i ^ (1 - s) * b j ^ s * (k ^ (1 - s) * k ^ s) := by ac_rfl
    _ = _ := by rw [← Real.rpow_add_of_nonneg hk (sub_nonneg.mpr hs₁) hs₀,
      sub_add_cancel, Real.rpow_one]

end QatlibQuantumMeasurement.Papers.NussCher09
