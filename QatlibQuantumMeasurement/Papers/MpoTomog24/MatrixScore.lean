module

public import QatlibQuantumMeasurement.Papers.MpoTomog24.FiniteScoreControl
public import QatlibQuantumMeasurement.Papers.MpoTomog24.MeasurementIsometry
public import Mathlib.LinearAlgebra.Matrix.Bilinear
public import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The empirical measurement score is real-linear and insensitive to the
anti-Hermitian and identity components in Appendix C, Eqs. (48)–(49). -/

public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.MpoTomog24

variable {I J : Type*} [Fintype I] [Fintype J]

/-- The Born functional as a real-linear map on complex matrices. -/
@[expose] noncomputable def bornLinear (A : Matrix I I ℂ) : Matrix I I ℂ →ₗ[ℝ] ℝ :=
  (Complex.reLm.comp (Matrix.traceLinearMap I ℝ ℂ)).comp (mulLeftLinearMap I ℝ A)

/-- A real-linear aggregation of Born measurements with real outcome weights. -/
@[expose] noncomputable def bornScore (A : J → Matrix I I ℂ) (η : J → ℝ) :
    Matrix I I ℂ →ₗ[ℝ] ℝ :=
  ∑ k, η k • bornLinear (A k)

/-- Evaluation of the linear empirical score in its scalar sum form. -/
theorem bornScore_apply (A : J → Matrix I I ℂ) (η : J → ℝ) (X : Matrix I I ℂ) :
    bornScore A η X = ∑ k, η k * born (A k) X := by
  rw [bornScore, LinearMap.sum_apply]
  rfl

/-- Frequency errors add to zero when the true categorical probabilities do. -/
theorem empiricalResidual_sum_zero [DecidableEq J] (p : J → ℝ) (hp₁ : ∑ i, p i = 1)
    {n : ℕ} (hn : 0 < n) (x : Fin n → J) : (∑ i, empiricalResidual p x i) = 0 := by
  have h := weighted_counts_eq_scores (fun _ : J => (1 : ℝ)) x
  simp only [one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  simp only [empiricalResidual]
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, h, hp₁, div_self (by exact_mod_cast hn.ne'), sub_self]

/-- The Hermitian part of a complex matrix. -/
@[expose] noncomputable def hermitianPart (X : Matrix I I ℂ) : Matrix I I ℂ :=
  (1/2 : ℝ) • (X + X.conjTranspose)

omit [Fintype I] in
/-- Hermitian projection produces a Hermitian matrix. -/
theorem isHermitian_part (X : Matrix I I ℂ) : (hermitianPart X).IsHermitian := by
  rw [Matrix.IsHermitian, hermitianPart, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    Matrix.conjTranspose_conjTranspose, add_comm X.conjTranspose X]
  rfl

private theorem born_conjTranspose_of_hermitian (A X : Matrix I I ℂ) (hA : A.IsHermitian) :
    born A X.conjTranspose = born A X := by
  have h : (X.conjTranspose * A).trace = star (A * X).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq]
  rw [born, Matrix.trace_mul_comm A X.conjTranspose, h]
  rfl

/-- Taking the Hermitian part preserves the real Born score of a Hermitian effect. -/
theorem born_hermitianPart (A X : Matrix I I ℂ) (hA : A.IsHermitian) :
    born A (hermitianPart X) = born A X := by
  change bornLinear A ((1/2 : ℝ) • (X + X.conjTranspose)) = bornLinear A X
  rw [map_smul, map_add, smul_eq_mul]
  change (1/2 : ℝ) * (born A X + born A X.conjTranspose) = born A X
  rw [born_conjTranspose_of_hermitian A X hA]
  ring

variable [DecidableEq I]

/-- Remove the scalar identity component from the Hermitian part. -/
@[expose] noncomputable def centeredHermitian (X : Matrix I I ℂ) : Matrix I I ℂ :=
  hermitianPart X - ((hermitianPart X).trace.re / Fintype.card I : ℝ) • 1

/-- Uniform effect traces and zero-sum frequency errors remove the identity
component from every categorical empirical score. -/
theorem bornScore_centered (A : J → Matrix I I ℂ) (η : J → ℝ) (X : Matrix I I ℂ)
    (hA : ∀ k, (A k).IsHermitian) (hη : ∑ k, η k = 0)
    (c : ℝ) (hc : ∀ k, (A k).trace.re = c) :
    bornScore A η (centeredHermitian X) = bornScore A η X := by
  have hH : bornScore A η (hermitianPart X) = bornScore A η X := by
    simp only [bornScore_apply, fun k => born_hermitianPart (A k) X (hA k)]
  have hI : bornScore A η 1 = 0 := by
    simp only [bornScore_apply, born, mul_one, hc, ← Finset.sum_mul, hη, zero_mul]
  rw [centeredHermitian, map_sub, map_smul, hH, hI, smul_zero, sub_zero]

open scoped Matrix.Norms.Frobenius

/-- The coordinate expression in the design identity is the square of
Mathlib's Frobenius norm. -/
theorem frobeniusSq_eq_norm_sq (X : Matrix I I ℂ) : frobeniusSq X = ‖X‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp only [frobeniusSq, Real.rpow_two, Complex.sq_norm]

/-- The centered Hermitian projection has real-diagonal self-adjoint output. -/
theorem centeredHermitian_isHermitian (X : Matrix I I ℂ) : (centeredHermitian X).IsHermitian :=
  (isHermitian_part X).sub (Matrix.isHermitian_one.smul (by rfl))

/-- For positive dimension, removing the real scalar identity component
leaves a traceless matrix. -/
theorem centeredHermitian_trace [Nonempty I] (X : Matrix I I ℂ) :
    (centeredHermitian X).trace = 0 := by
  let H := hermitianPart X
  have hstar : star H.trace = H.trace := by
    rw [← Matrix.trace_conjTranspose, (isHermitian_part X).eq]
  have hIm := congrArg Complex.im hstar
  change -H.trace.im = H.trace.im at hIm
  have him : H.trace.im = 0 := by linarith only [hIm]
  change (H - (H.trace.re / (Fintype.card I : ℝ)) • 1).trace = 0
  apply Complex.ext
  · simp [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one]
  · simp [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, him]

private theorem frobeniusSq_sub_scalar (X : Matrix I I ℂ) (c : ℝ) :
    frobeniusSq (X - c • 1) =
      frobeniusSq X - 2 * c * X.trace.re + (Fintype.card I : ℝ) * c^2 := by
  have hentry (i j : I) :
      Complex.normSq ((X - c • 1) i j) = Complex.normSq (X i j) +
        (if i = j then -2 * c * (X i i).re + c^2 else 0) := by
    by_cases h : i = j
    · subst j
      simp [Matrix.sub_apply, Matrix.smul_apply, Complex.normSq_apply]
      ring
    · simp [Matrix.sub_apply, Matrix.smul_apply, h]
  simp only [frobeniusSq, hentry, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, Matrix.trace, Matrix.diag, Complex.re_sum, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- The Hermitian and traceless reductions do not increase Frobenius norm. -/
theorem centeredHermitian_norm_le [Nonempty I] (X : Matrix I I ℂ) :
    ‖centeredHermitian X‖ ≤ ‖X‖ := by
  let H := hermitianPart X
  let D := (Fintype.card I : ℝ)
  have hD : 0 < D := by
    change (0 : ℝ) < Fintype.card I
    exact_mod_cast (Fintype.card_pos (α := I))
  have hH : ‖H‖ ≤ ‖X‖ := by
    change ‖(1 / 2 : ℝ) • (X + X.conjTranspose)‖ ≤ ‖X‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
    have h := norm_add_le X X.conjTranspose
    rw [Matrix.frobenius_norm_conjTranspose] at h
    linarith only [h]
  have hcalc : frobeniusSq (centeredHermitian X) = frobeniusSq H - H.trace.re^2 / D := by
    change frobeniusSq (H - (H.trace.re / D) • 1) = _
    rw [frobeniusSq_sub_scalar]
    change frobeniusSq H - 2 * (H.trace.re / D) * H.trace.re +
      D * (H.trace.re / D)^2 = _
    field_simp [hD.ne']
    ring
  rw [frobeniusSq_eq_norm_sq, frobeniusSq_eq_norm_sq] at hcalc
  have hc : ‖centeredHermitian X‖ ≤ ‖H‖ := by
    have h := div_nonneg (sq_nonneg H.trace.re) hD.le
    nlinarith only [h, hcalc, norm_nonneg (centeredHermitian X), norm_nonneg H]
  exact hc.trans hH

/-- Normalize the centered Hermitian direction, with the zero direction
mapped to zero. -/
@[expose] noncomputable def unitCentered (X : Matrix I I ℂ) : Matrix I I ℂ :=
  ‖centeredHermitian X‖⁻¹ • centeredHermitian X

/-- At a nonzero centered projection the direction has unit Frobenius norm. -/
theorem unitCentered_norm (X : Matrix I I ℂ) (hX : centeredHermitian X ≠ 0) :
    ‖unitCentered X‖ = 1 := by
  have h : 0 < ‖centeredHermitian X‖ := norm_pos_iff.mpr hX
  rw [unitCentered, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr h.le),
    inv_mul_cancel₀ h.ne']

/-- For a centered empirical score on any matrix, the normalized direction
recovers its score up to the actual Frobenius scale. -/
theorem bornScore_eq_scaled_unit (A : J → Matrix I I ℂ) (η : J → ℝ) (X : Matrix I I ℂ)
    (hA : ∀ k, (A k).IsHermitian) (hη : ∑ k, η k = 0)
    (c : ℝ) (hc : ∀ k, (A k).trace.re = c) :
    bornScore A η X = ‖centeredHermitian X‖ * bornScore A η (unitCentered X) := by
  have h : ‖centeredHermitian X‖ • unitCentered X = centeredHermitian X := by
    by_cases hX : centeredHermitian X = 0
    · simp [unitCentered, hX]
    · rw [unitCentered, smul_smul, mul_inv_cancel₀ (norm_pos_iff.mpr hX).ne', one_smul]
  rw [← smul_eq_mul, ← map_smul, h, bornScore_centered A η X hA hη c hc]

end QatlibQuantumMeasurement.Papers.MpoTomog24
