module

public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section

/-!
# One-mode covariance sums in the Siegel disk

The determinant and inverse trace of the two pure covariance matrices from
arXiv:2607.12983v1, Section 2.4, Eq. (5) and the single-copy Poisson kernel.
-/

namespace QatlibQuantumMeasurement.Papers.GaussJam26

open Matrix

/-- In the measurement seed's eigenbasis, the source covariance is a rotated
pure covariance with eigenvalues `l` and `l⁻¹`. -/
public noncomputable def rotatedCovariance (l θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let R : Matrix (Fin 2) (Fin 2) ℝ :=
    !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ]
  R * Matrix.diagonal ![l, l⁻¹] * Rᵀ

/-- The pure measurement seed in its own eigenbasis. -/
public noncomputable def seedCovariance (m : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![m, m⁻¹]

/-- The scalar modulus of the coordinate in Eq. (5). -/
public noncomputable def diskRadius (l : ℝ) : ℝ := (l - 1) / (l + 1)

private theorem expanded (l m θ : ℝ) :
    rotatedCovariance l θ + seedCovariance m =
      !![l * Real.cos θ ^ 2 + l⁻¹ * Real.sin θ ^ 2 + m,
         (l - l⁻¹) * Real.cos θ * Real.sin θ;
         (l - l⁻¹) * Real.cos θ * Real.sin θ,
         l * Real.sin θ ^ 2 + l⁻¹ * Real.cos θ ^ 2 + m⁻¹] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [rotatedCovariance, seedCovariance, Matrix.add_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.diagonal_apply, Fin.sum_univ_two] <;> simp <;> ring

private theorem trace_covariances (l m θ : ℝ) :
    (rotatedCovariance l θ + seedCovariance m).trace = l + l⁻¹ + m + m⁻¹ := by
  rw [expanded]
  simp [Matrix.trace, Fin.sum_univ_two]
  linear_combination (l + l⁻¹) * Real.sin_sq_add_cos_sq θ

/-- The determinant is a convex interpolation between the two axis alignments. -/
public theorem det_covariance_sum {l m : ℝ} (hl : 0 < l) (hm : 0 < m) (θ : ℝ) :
    (rotatedCovariance l θ + seedCovariance m).det = 2 +
      (l * m + l⁻¹ * m⁻¹) * Real.sin θ ^ 2 +
      (l * m⁻¹ + l⁻¹ * m) * Real.cos θ ^ 2 := by
  rw [expanded, Matrix.det_fin_two]
  simp
  have hs := Real.sin_sq_add_cos_sq θ
  have hinv_l := mul_inv_cancel₀ (ne_of_gt hl)
  have hinv_m := mul_inv_cancel₀ (ne_of_gt hm)
  linear_combination
    (l * l⁻¹ * (Real.sin θ ^ 2 + Real.cos θ ^ 2 + 1)) * hs + hinv_l + hinv_m

private theorem trace_inverse (A : Matrix (Fin 2) (Fin 2) ℝ) :
    A⁻¹.trace = A.trace / A.det := by
  rw [Matrix.inv_def, Matrix.trace_smul, Ring.inverse_eq_inv, smul_eq_mul, div_eq_mul_inv, mul_comm]
  congr 1
  rw [Matrix.adjugate_fin_two]
  simp [Matrix.trace, Fin.sum_univ_two, add_comm]

/-- The inverse trace of, and Poisson-kernel argument for, the true summed
one-mode covariances in Section 2.4, with the seed axes as coordinates. -/
public theorem trace_inverse_covariance_sum {l m : ℝ} (hl : 0 < l) (hm : 0 < m) (θ : ℝ) :
    (rotatedCovariance l θ + seedCovariance m)⁻¹.trace =
      (1 - (diskRadius l * diskRadius m) ^ 2) /
        (1 - 2 * (diskRadius l * diskRadius m) * Real.cos (2 * θ) +
          (diskRadius l * diskRadius m) ^ 2) := by
  rw [trace_inverse, trace_covariances, det_covariance_sum hl hm, Real.cos_two_mul, diskRadius, diskRadius]
  have hls : l + 1 ≠ 0 := by positivity
  have hms : m + 1 ≠ 0 := by positivity
  have ld := ne_of_gt hl
  have md := ne_of_gt hm
  have detpos : 0 < 2 + (l * m + l⁻¹ * m⁻¹) * Real.sin θ ^ 2 +
      (l * m⁻¹ + l⁻¹ * m) * Real.cos θ ^ 2 := by positivity
  have den : 0 < 1 - 2 * ((l - 1) / (l + 1) * ((m - 1) / (m + 1))) *
      (2 * Real.cos θ ^ 2 - 1) + ((l - 1) / (l + 1) * ((m - 1) / (m + 1))) ^ 2 := by
    have heq :
        1 - 2 * ((l - 1) / (l + 1) * ((m - 1) / (m + 1))) *
          (2 * Real.cos θ ^ 2 - 1) + ((l - 1) / (l + 1) * ((m - 1) / (m + 1))) ^ 2 =
        (4 * l * m / ((l + 1)^2 * (m + 1)^2)) *
          (2 + (l * m + l⁻¹ * m⁻¹) * Real.sin θ ^ 2 +
            (l * m⁻¹ + l⁻¹ * m) * Real.cos θ ^ 2) := by
      field_simp [hls, hms, ld, md]
      linear_combination (-4 * (l ^ 2 * m ^ 2 + 1)) * Real.sin_sq_add_cos_sq θ
    rw [heq]
    exact mul_pos (by positivity) detpos
  apply (div_eq_div_iff (ne_of_gt detpos) (ne_of_gt den)).2
  field_simp [hls, hms, ld, md]
  linear_combination
    ((l + m) * (l * m + 1) * (-4 * l ^ 2 * m ^ 2 - 4)) * Real.sin_sq_add_cos_sq θ

private theorem adjugate_pairing (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    ((A + B).adjugate * A).trace = (A + B).det + A.det - B.det := by
  rw [Matrix.adjugate_fin_two]
  simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.det_fin_two, Matrix.add_apply]
  simp
  ring

/-- Two pure one-mode covariances have unit determinant. The inverse of their
sum paired with the source covariance has trace one, as used before Eq. (5). -/
public theorem trace_inverse_mul_source {l m : ℝ} (hl : 0 < l) (hm : 0 < m) (θ : ℝ) :
    ((rotatedCovariance l θ + seedCovariance m)⁻¹ * rotatedCovariance l θ).trace = 1 := by
  have hseed : (seedCovariance m).det = 1 := by
    simp [seedCovariance, Fin.prod_univ_two, ne_of_gt hm]
  have hsource : (rotatedCovariance l θ).det = 1 := by
    have hR : (!![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ] :
        Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
      rw [Matrix.det_fin_two_of]
      nlinarith [Real.sin_sq_add_cos_sq θ]
    simp only [rotatedCovariance, Matrix.det_mul, Matrix.det_transpose, hR,
      Matrix.det_diagonal, Fin.prod_univ_two]
    simp [ne_of_gt hl]
  have hdet : 0 < (rotatedCovariance l θ + seedCovariance m).det := by
    rw [det_covariance_sum hl hm]
    positivity
  rw [Matrix.inv_def, Matrix.smul_mul, Matrix.trace_smul, Ring.inverse_eq_inv, smul_eq_mul,
    adjugate_pairing, hsource, hseed, add_sub_cancel_right, inv_mul_cancel₀ (ne_of_gt hdet)]

private theorem abs_diskRadius_lt_one {l : ℝ} (hl : 0 < l) : |diskRadius l| < 1 := by
  rw [diskRadius, abs_lt]
  have h : 0 < l + 1 := by positivity
  constructor
  · exact (lt_div_iff₀ h).2 (by nlinarith)
  · exact (div_lt_iff₀ h).2 (by nlinarith)

private theorem evaluated_kernel (r t : ℝ) :
    poissonKernel 0 (r : ℂ) (circleMap 0 1 t) =
      (1 - r ^ 2) / (1 - 2 * r * Real.cos t + r ^ 2) := by
  have hz : ‖circleMap 0 1 t‖ = 1 := by simp
  have hnorm : Complex.normSq (circleMap 0 1 t) = 1 := by
    simp only [Complex.normSq_eq_norm_sq, hz, one_pow]
  have hre : (circleMap 0 1 t).re = Real.cos t := by
    simp only [circleMap_zero_re, one_mul]
  have hden : Complex.normSq (circleMap 0 1 t - (r : ℂ)) =
      1 - 2 * r * Real.cos t + r ^ 2 := by
    rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, sub_zero, hre]
    rw [Complex.normSq_apply, hre] at hnorm
    linear_combination hnorm
  rw [poissonKernel_def]
  simp only [sub_zero, hz, one_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    ← Complex.normSq_eq_norm_sq, hden]

/-- Averaging over the physical uniform relative angle on one period gives
one, as in the single-copy Poisson calculation of Section 2.4. -/
public theorem average_trace_inverse_covariance_sum {l m : ℝ} (hl : 0 < l) (hm : 0 < m) :
    Real.pi⁻¹ *
      (∫ θ in (0 : ℝ)..Real.pi, (rotatedCovariance l θ + seedCovariance m)⁻¹.trace) = 1 := by
  let r := diskRadius l * diskRadius m
  have hr : |r| < 1 := by
    dsimp only [r]
    rw [abs_mul]
    calc
      _ ≤ |diskRadius l| * 1 :=
        mul_le_mul_of_nonneg_left (abs_diskRadius_lt_one hm).le (abs_nonneg _)
      _ < 1 := by simpa only [mul_one] using abs_diskRadius_lt_one hl
  have hball : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    simpa only [Metric.mem_ball, dist_eq_norm, sub_zero, Complex.norm_real, Real.norm_eq_abs] using hr
  have hf : InnerProductSpace.HarmonicOnNhd (fun _ : ℂ => (1 : ℝ))
      (Metric.closedBall 0 1) := InnerProductSpace.harmonicOnNhd_const 1
  have hreal : Real.circleAverage (poissonKernel 0 (r : ℂ)) 0 1 = 1 := by
    have h := hf.circleAverage_poissonKernel_smul hball
    have heq : poissonKernel 0 (r : ℂ) • (fun _ : ℂ => (1 : ℝ)) =
        poissonKernel 0 (r : ℂ) := by
      funext z
      change poissonKernel 0 (r : ℂ) z * 1 = poissonKernel 0 (r : ℂ) z
      exact mul_one _
    rwa [heq] at h
  have hp (θ : ℝ) :
      (rotatedCovariance l θ + seedCovariance m)⁻¹.trace =
        poissonKernel 0 (r : ℂ) (circleMap 0 1 (θ * 2)) := by
    rw [trace_inverse_covariance_sum hl hm, evaluated_kernel, mul_comm θ (2 : ℝ)]
  simp_rw [hp]
  rw [intervalIntegral.integral_comp_mul_right
    (fun t => poissonKernel 0 (r : ℂ) (circleMap 0 1 t)) (by norm_num : (2 : ℝ) ≠ 0)]
  rw [Real.circleAverage_def] at hreal
  rw [zero_mul, mul_comm Real.pi (2 : ℝ), smul_eq_mul, ← mul_assoc, ← _root_.mul_inv_rev]
  exact hreal

end QatlibQuantumMeasurement.Papers.GaussJam26
