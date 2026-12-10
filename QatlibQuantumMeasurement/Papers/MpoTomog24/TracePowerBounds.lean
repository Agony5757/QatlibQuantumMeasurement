module

public import QatlibQuantumMeasurement.Papers.MpoTomog24.MatrixScore
public import Mathlib.Analysis.Matrix.PosDef

/-! Frobenius control of the traces contributed by individual permutation cycles. -/

public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.MpoTomog24

open scoped Matrix.Norms.Frobenius ComplexOrder
open Matrix

variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem trace_power_weighted_diagonal (X R : Matrix I I ℂ) (hX : X.IsHermitian)
    (m : ℕ) :
    (X^m * R).trace = ∑ i, (hX.eigenvalues i : ℂ)^m *
      ((star hX.eigenvectorUnitary : Matrix I I ℂ) * R * (hX.eigenvectorUnitary : Matrix I I ℂ)) i i := by
  let U := hX.eigenvectorUnitary
  let D := Matrix.diagonal (fun i => (hX.eigenvalues i : ℂ))
  have hpow : X^m = (U : Matrix I I ℂ) * D^m * (star U : Matrix I I ℂ) := by
    conv_lhs => rw [hX.spectral_theorem]
    rw [← map_pow, Unitary.conjStarAlgAut_apply]
    rfl
  rw [hpow, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm (U : Matrix I I ℂ)]
  rw [Matrix.diagonal_pow, ← Matrix.mul_assoc]
  simp [U, Matrix.trace, Matrix.diag, Matrix.mul_assoc]

private theorem trace_power_diagonal (X : Matrix I I ℂ) (hX : X.IsHermitian) (m : ℕ) :
    (X^m).trace = ∑ i, (hX.eigenvalues i : ℂ)^m := by
  simpa [Unitary.coe_star_mul_self] using trace_power_weighted_diagonal X 1 hX m

private theorem trace_power_frobenius (X : Matrix I I ℂ) (hX : X.IsHermitian) :
    ∑ i, (hX.eigenvalues i)^2 = ‖X‖^2 := by
  have h := congrArg Complex.re (trace_power_diagonal X hX 2)
  rw [pow_two, trace_square_re_eq_frobeniusSq X hX, frobeniusSq_eq_norm_sq] at h
  symm
  simpa only [Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re] using h

private theorem abs_eigenvalue_le_one {X : Matrix I I ℂ} (hX : X.IsHermitian)
    (hnorm : ‖X‖ ≤ 1) (i : I) : |hX.eigenvalues i| ≤ 1 := by
  have h := Finset.single_le_sum (f := fun i => (hX.eigenvalues i)^2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  rw [trace_power_frobenius X hX] at h
  exact (abs_le_of_sq_le_sq h (norm_nonneg _)).trans hnorm

/-- In a normalized traceless direction, every nonempty cycle containing
only that direction contributes a trace of magnitude at most one. -/
theorem norm_trace_power_le_one (X : Matrix I I ℂ) (hX : X.IsHermitian)
    (htr : X.trace = 0) (hnorm : ‖X‖ ≤ 1) {m : ℕ} (hm : 0 < m) :
    ‖(X^m).trace‖ ≤ 1 := by
  by_cases h₁ : m = 1
  · simp [h₁, htr]
  have hm₂ : 2 ≤ m := by omega
  rw [trace_power_diagonal X hX m]
  calc
    _ ≤ ∑ i, ‖(hX.eigenvalues i : ℂ)^m‖ := norm_sum_le _ _
    _ ≤ ∑ i, (hX.eigenvalues i)^2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, ← sq_abs]
      exact pow_le_pow_of_le_one (abs_nonneg _) (abs_eigenvalue_le_one hX hnorm i) hm₂
    _ ≤ _ := by
      rw [trace_power_frobenius X hX]
      exact pow_le_one₀ (norm_nonneg _) hnorm

private theorem weighted_diagonal_nonneg (X R : Matrix I I ℂ) (hX : X.IsHermitian)
    (hR : R.PosSemidef) (i : I) :
    0 ≤ ((star hX.eigenvectorUnitary : Matrix I I ℂ) * R *
      (hX.eigenvectorUnitary : Matrix I I ℂ)) i i := by
  simpa only [Matrix.mul_assoc, Matrix.star_eq_conjTranspose] using
    (hR.conjTranspose_mul_mul_same (hX.eigenvectorUnitary : Matrix I I ℂ)).diag_nonneg (i := i)

/-- A cycle containing a positive trace-one truth matrix also has trace
magnitude at most one when its other factors are the unit direction. -/
theorem norm_trace_power_mul_state_le_one (X R : Matrix I I ℂ)
    (hX : X.IsHermitian) (hnorm : ‖X‖ ≤ 1) (hR : R.PosSemidef) (htr : R.trace = 1)
    (m : ℕ) : ‖(X^m * R).trace‖ ≤ 1 := by
  let B := (star hX.eigenvectorUnitary : Matrix I I ℂ) * R * (hX.eigenvectorUnitary : Matrix I I ℂ)
  have hB (i : I) : 0 ≤ B i i := weighted_diagonal_nonneg X R hX hR i
  have hsum : (∑ i, B i i) = 1 := by
    change B.trace = 1
    dsimp [B]
    rw [Matrix.trace_mul_cycle, ← Unitary.coe_star, Unitary.coe_mul_star_self, one_mul, htr]
  rw [trace_power_weighted_diagonal X R hX m]
  change ‖∑ i, (hX.eigenvalues i : ℂ)^m * B i i‖ ≤ _
  calc
    _ ≤ ∑ i, ‖(hX.eigenvalues i : ℂ)^m * B i i‖ := norm_sum_le _ _
    _ ≤ ∑ i, (B i i).re := by
      apply Finset.sum_le_sum
      intro i _
      have hreal : ((B i i).re : ℂ) = B i i :=
        Complex.ext rfl (Complex.nonneg_iff.mp (hB i)).2
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, ← hreal,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Complex.nonneg_iff.mp (hB i)).1]
      exact mul_le_of_le_one_left (Complex.nonneg_iff.mp (hB i)).1
        (pow_le_one₀ (abs_nonneg _) (abs_eigenvalue_le_one hX hnorm i))
    _ = _ := by rw [← Complex.re_sum, hsum, Complex.one_re]

/-- The variance correction from a positive truth matrix is nonnegative. -/
theorem trace_square_mul_state_nonneg (X R : Matrix I I ℂ)
    (hX : X.IsHermitian) (hR : R.PosSemidef) : 0 ≤ (X^2 * R).trace.re := by
  rw [trace_power_weighted_diagonal X R hX 2, Complex.re_sum]
  apply Finset.sum_nonneg
  intro i _
  rw [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_nonneg (sq_nonneg _) (Complex.nonneg_iff.mp (weighted_diagonal_nonneg X R hX hR i)).1


/-- The Born score of two positive semidefinite matrices is nonnegative. -/
theorem born_nonneg_of_posSemidef (A R : Matrix I I ℂ)
    (hA : A.PosSemidef) (hR : R.PosSemidef) : 0 ≤ born A R := by
  rw [born, ← pow_one A, trace_power_weighted_diagonal A R hA.1 1, Complex.re_sum]
  apply Finset.sum_nonneg
  intro i _
  simp only [pow_one, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_nonneg (hA.eigenvalues_nonneg i)
    (Complex.nonneg_iff.mp (weighted_diagonal_nonneg A R hA.1 hR i)).1

end QatlibQuantumMeasurement.Papers.MpoTomog24
