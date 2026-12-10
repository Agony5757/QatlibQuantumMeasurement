module

import QatlibQuantumMeasurement.Papers.NussCher09.SpectralNormalization
import QatlibQuantumMeasurement.Papers.NussCher09.SpectralProjections

open QatlibQuantumMeasurement.Papers.NussCher09
open scoped Matrix

/-- The left law of two density matrices in spectral coordinates has unit total mass. -/
example {I : Type*} [Fintype I] [DecidableEq I] (U : Matrix I I ℂ)
    (hU : U ∈ Matrix.unitaryGroup I ℂ) (a b : I → ℝ)
    (ha : ∑ i, a i = 1) (hb : ∑ j, b j = 1)
    (ha_nonneg : ∀ i, 0 ≤ a i) (hb_nonneg : ∀ j, 0 ≤ b j) :
    (∑ i, ∑ j, a i * Complex.normSq (U i j)) = 1 :=
  (overlap_laws_are_probabilities U hU a b ha hb ha_nonneg hb_nonneg).1

/-- In a test that always predicts the first hypothesis, the overlap bound reduces
to the probability of the second hypothesis, here multiplied by the second trace. -/
example {I : Type*} [Fintype I] [DecidableEq I] (a b : I → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (U : Matrix I I ℂ) (hU : U ∈ Matrix.unitaryGroup I ℂ) :
    (1 / 4 : ℝ) * (∑ i, ∑ j, min (a i * Complex.normSq (U i j))
      (b j * Complex.normSq (U i j))) ≤
    (1 / 2 : ℝ) * (Matrix.trace (U * Matrix.diagonal (fun j => (b j : ℂ)) * Uᴴ)).re := by
  simpa only [Matrix.conjTranspose_zero, mul_zero, Matrix.trace_zero, Complex.zero_re,
    zero_mul, sub_zero, mul_one, zero_add] using
    projection_error_ge_classical_overlap a b ha hb (0 : Matrix I I ℂ) U hU
      Matrix.conjTranspose_zero (zero_mul 0)
