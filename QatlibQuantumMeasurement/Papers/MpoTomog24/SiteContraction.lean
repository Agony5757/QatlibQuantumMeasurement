module

public import QatlibQuantumMeasurement.Papers.MpoTomog24.FactorCover
import Mathlib.Tactic.Linarith

/-! Frobenius control for multiplying by a left unfolding. -/

public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.MpoTomog24

open scoped Matrix.Norms.Frobenius in
/-- Squared Frobenius norm is the sum of the squared Euclidean column norms. -/
theorem frobeniusUnfold_sq_columns {l r : Type*} [Fintype l] [Fintype r] (A : Matrix l r ℂ) :
    frobeniusUnfold A ^ 2 =
      ∑ j, ‖WithLp.toLp 2 (fun i => A i j)‖ ^ 2 := by
  have hs : 0 ≤ ∑ i, ∑ j, ‖A i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Real.rpow_nonneg (norm_nonneg _) _
  rw [frobeniusUnfold, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt hs]
  simp only [Real.rpow_two, EuclideanSpace.norm_sq_eq]
  exact Finset.sum_comm

open scoped Matrix.Norms.L2Operator in
/-- The spectral norm of a left unfolding controls the Frobenius norm after
contracting one bond with any matrix of suffix columns. -/
theorem frobeniusUnfold_mul_le {l m r : Type*} [Fintype l] [Fintype m] [Fintype r]
    [DecidableEq m] (A : Matrix l m ℂ) (B : Matrix m r ℂ) :
    frobeniusUnfold (A * B) ≤ spectralUnfold A * frobeniusUnfold B := by
  have hA : 0 ≤ spectralUnfold A := norm_nonneg _
  have hB : 0 ≤ frobeniusUnfold B := by
    exact @norm_nonneg _ (Matrix.frobeniusSeminormedAddCommGroup (m := m) (n := r)).toSeminormedAddGroup B
  have hAB : 0 ≤ frobeniusUnfold (A * B) := by
    exact @norm_nonneg _ (Matrix.frobeniusSeminormedAddCommGroup (m := l) (n := r)).toSeminormedAddGroup _
  apply (sq_le_sq₀ hAB (mul_nonneg hA hB)).mp
  rw [mul_pow, frobeniusUnfold_sq_columns, frobeniusUnfold_sq_columns, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← mul_pow]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hA (norm_nonneg _))).mpr
  have h := A.l2_opNorm_mulVec (WithLp.toLp 2 (fun i => B i j))
  change ‖WithLp.toLp 2 (Matrix.mulVec A (fun i => B i j))‖ ≤ _ at h
  exact h

end QatlibQuantumMeasurement.Papers.MpoTomog24
