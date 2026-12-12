module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.AmplifiedPos18

open Filter
open scoped Topology

/-- The mean gain of the anti-squeezed quadrature in Eq. (6). -/
noncomputable def meanGain (χ γ τ : ℝ) : ℝ := Real.exp ((χ - γ) / 2 * τ)

/-- The inverse of the mean gain, used to refer the detected record to
the initial quadrature. Its square is the exponential in Eq. (8). -/
noncomputable def inverseGain (χ γ τ : ℝ) : ℝ := Real.exp (-(χ - γ) / 2 * τ)

/-- The diffusion term of the thermal bath in Eq. (5). -/
noncomputable def thermalDiffusion (γ nth : ℝ) : ℝ := γ * (1 + 2 * nth) / 2

/-- The excess noise of the imperfect heterodyne measurement preceding Eq. (8). -/
noncomputable def heterodyneNoise (η : ℝ) : ℝ := (2 - η) / (2 * η)

/-- The time-integrated gain for diffusion, with the linear branch at
the oscillation threshold χ = γ. -/
noncomputable def integratedGain (k τ : ℝ) : ℝ :=
  if k = 0 then τ else (Real.exp (k * τ) - 1) / k

/-- The variance before heterodyne detection, Eq. (7) at nonzero net gain. -/
noncomputable def amplifiedVariance (χ γ nth initial τ : ℝ) : ℝ :=
  initial * Real.exp ((χ - γ) * τ) + thermalDiffusion γ nth * integratedGain (χ - γ) τ

/-- The variance referred back to the initial coherent-state quadrature.
The measured variance includes the independent heterodyne noise. -/
noncomputable def estimateVariance (χ γ nth η τ : ℝ) : ℝ :=
  (inverseGain χ γ τ) ^ 2 * (amplifiedVariance χ γ nth (1 / 2) τ + heterodyneNoise η)

/-- Inverse calibration exactly cancels the mean gain. -/
theorem inverseGain_mul_meanGain (χ γ τ : ℝ) :
    inverseGain χ γ τ * meanGain χ γ τ = 1 := by
  rw [inverseGain, meanGain, ← Real.exp_add, show -(χ - γ) / 2 * τ + (χ - γ) / 2 * τ = 0 by ring,
    Real.exp_zero]

/-- The square of the calibration has the full exponent used in the
variance equation. -/
theorem inverseGain_squared (χ γ τ : ℝ) :
    inverseGain χ γ τ ^ 2 = Real.exp (-(χ - γ) * τ) := by
  rw [inverseGain, pow_two, ← Real.exp_add]
  congr 1
  ring

private theorem exp_linear_derivative (k τ : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (k * t)) (k * Real.exp (k * τ)) τ := by
  simpa only [id_eq, mul_one, mul_comm] using ((hasDerivAt_id τ).const_mul k).exp

/-- The source's amplified mean solves Eq. (4). -/
theorem meanGain_solves (χ γ y₀ τ : ℝ) :
    HasDerivAt (fun t => y₀ * meanGain χ γ t)
      ((χ - γ) / 2 * (y₀ * meanGain χ γ τ)) τ := by
  have hd := (exp_linear_derivative ((χ - γ) / 2) τ).const_mul y₀
  change HasDerivAt (fun t => y₀ * Real.exp ((χ - γ) / 2 * t)) _ τ
  convert hd using 1
  unfold meanGain
  ring

/-- The source's amplified variance solves Eq. (5), including the
oscillation threshold where the diffusion contribution grows linearly. -/
theorem amplifiedVariance_solves (χ γ nth initial τ : ℝ) :
    HasDerivAt (amplifiedVariance χ γ nth initial)
      ((χ - γ) * amplifiedVariance χ γ nth initial τ + thermalDiffusion γ nth) τ := by
  unfold amplifiedVariance
  by_cases h : χ - γ = 0
  · simpa [integratedGain, h] using
      ((hasDerivAt_id τ).const_mul (thermalDiffusion γ nth)).const_add initial
  · let k := χ - γ
    let b := thermalDiffusion γ nth
    have hd := ((exp_linear_derivative k τ).const_mul initial).add
      ((((exp_linear_derivative k τ).sub_const 1).div_const k).const_mul b)
    simp only [integratedGain, ite_eq_right h]
    change HasDerivAt (fun t => initial * Real.exp (k * t) + b * ((Real.exp (k * t) - 1) / k))
      (k * (initial * Real.exp (k * τ) + b * ((Real.exp (k * τ) - 1) / k)) + b) τ
    convert hd using 1
    field_simp [show k ≠ 0 from h]
    ring

/-- Source Eq. (8), obtained from the dynamics, the heterodyne noise and
the squared inverse mean gain. -/
theorem estimateVariance_eq (χ γ nth η τ : ℝ) (hGain : χ ≠ γ) :
    estimateVariance χ γ nth η τ =
      (χ + 2 * γ * nth) / (2 * (χ - γ)) + Real.exp (-(χ - γ) * τ) *
        ((2 - η) / (2 * η) - γ * (1 + 2 * nth) / (2 * (χ - γ))) := by
  have hk : χ - γ ≠ 0 := sub_ne_zero.mpr hGain
  rw [estimateVariance, inverseGain_squared, amplifiedVariance, integratedGain, ite_eq_right hk,
    heterodyneNoise, thermalDiffusion]
  have he : Real.exp (-(χ - γ) * τ) * Real.exp ((χ - γ) * τ) = 1 := by
    rw [← Real.exp_add, show -(χ - γ) * τ + (χ - γ) * τ = 0 by ring, Real.exp_zero]
  rw [show Real.exp (-(χ - γ) * τ) *
      (1 / 2 * Real.exp ((χ - γ) * τ) +
        γ * (1 + 2 * nth) / 2 * ((Real.exp ((χ - γ) * τ) - 1) / (χ - γ)) +
        (2 - η) / (2 * η)) =
    1 / 2 * (Real.exp (-(χ - γ) * τ) * Real.exp ((χ - γ) * τ)) +
    γ * (1 + 2 * nth) / 2 *
      ((Real.exp (-(χ - γ) * τ) * Real.exp ((χ - γ) * τ) -
        Real.exp (-(χ - γ) * τ)) / (χ - γ)) +
    Real.exp (-(χ - γ) * τ) * ((2 - η) / (2 * η)) by ring, he]
  field_simp [hk]
  ring

/-- At χ = γ there is no exponential gain, and the referred variance
is the heterodyne variance plus the linear thermal diffusion. -/
theorem estimateVariance_at_threshold (γ nth η τ : ℝ) (hη : η ≠ 0) :
    estimateVariance γ γ nth η τ = 1 / η + thermalDiffusion γ nth * τ := by
  simp [estimateVariance, inverseGain, amplifiedVariance, integratedGain, heterodyneNoise]
  field_simp
  ring

/-- Without preamplification time the source reduces exactly to inefficient
heterodyne variance 1/η. -/
theorem estimateVariance_at_zero (χ γ nth η : ℝ) (hη : η ≠ 0) :
    estimateVariance χ γ nth η 0 = 1 / η := by
  simp [estimateVariance, inverseGain, amplifiedVariance, integratedGain, heterodyneNoise]
  field_simp
  ring

/-- The delay threshold of Eq. (9) for temporarily postponing detection
to amplify the anti-squeezed quadrature. -/
noncomputable def delayThreshold (γ nth η : ℝ) : ℝ := 2 * γ * (1 + nth * η) / (2 - η)

/-- At any positive squeezing duration above the oscillation threshold,
pre-amplification improves the initial estimate exactly above χ_del. -/
theorem estimateVariance_delay_iff (χ γ nth η τ : ℝ) (hk : γ < χ)
    (hη : 0 < η) (hη₁ : η ≤ 1) (hτ : 0 < τ) :
    estimateVariance χ γ nth η τ < 1 / η ↔ delayThreshold γ nth η < χ := by
  let E := Real.exp (-(χ - γ) * τ)
  let b := γ * (1 + 2 * nth) / (2 * (χ - γ))
  let r := heterodyneNoise η
  have hE : 0 < 1 - E := by
    apply sub_pos.mpr
    apply Real.exp_lt_one_iff.mpr
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (sub_pos.mpr hk)) hτ
  have hBase : 1 / η = 1 / 2 + r := by
    dsimp [r, heterodyneNoise]
    field_simp
    ring
  have hCoeff : (χ + 2 * γ * nth) / (2 * (χ - γ)) = 1 / 2 + b := by
    dsimp [b]
    field_simp [sub_ne_zero.mpr (ne_of_gt hk)]
    ring
  have hDiff : estimateVariance χ γ nth η τ - 1 / η = (1 - E) * (b - r) := by
    rw [estimateVariance_eq χ γ nth η τ (ne_of_gt hk), hCoeff]
    change (1 / 2 + b) + E * (r - b) - 1 / η = _
    rw [hBase]
    ring
  have hb : b < r ↔ delayThreshold γ nth η < χ := by
    dsimp [b, r, heterodyneNoise, delayThreshold]
    have hp : 0 < 2 - η := by linarith
    rw [div_lt_div_iff₀ (mul_pos zero_lt_two (sub_pos.mpr hk)) (mul_pos zero_lt_two hη),
      div_lt_iff₀ hp]
    constructor <;> intro h <;> linarith
  rw [← sub_neg, hDiff]
  have hSign : (1 - E) * (b - r) < 0 ↔ b < r := by
    rw [mul_neg_iff]
    have hNotNeg : ¬ (1 - E < 0) := not_lt_of_ge (le_of_lt hE)
    simp only [hE, hNotNeg, true_and, false_and, or_false, sub_neg]
  exact hSign.trans hb

/-- Above the oscillation threshold, the thermal floor is the long-time
limit of Eq. (8). The detector contribution decays out of this limit. -/
theorem estimateVariance_long_time (χ γ nth η : ℝ) (hk : γ < χ) :
    Tendsto (estimateVariance χ γ nth η) atTop (𝓝 ((χ + 2 * γ * nth) / (2 * (χ - γ)))) := by
  have hneg : -(χ - γ) < 0 := neg_neg_of_pos (sub_pos.mpr hk)
  have he : Tendsto (fun τ : ℝ => Real.exp (-(χ - γ) * τ)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hneg)
  have hFormula : estimateVariance χ γ nth η = fun τ =>
      (χ + 2 * γ * nth) / (2 * (χ - γ)) + Real.exp (-(χ - γ) * τ) *
        ((2 - η) / (2 * η) - γ * (1 + 2 * nth) / (2 * (χ - γ))) :=
    funext fun τ => estimateVariance_eq χ γ nth η τ (ne_of_gt hk)
  rw [hFormula]
  simpa using tendsto_const_nhds.add
    (he.mul_const ((2 - η) / (2 * η) - γ * (1 + 2 * nth) / (2 * (χ - γ))))

/-- The long-time variance beats ideal heterodyne precisely above the
higher drive threshold χ_het in Eq. (9). -/
theorem thermalFloor_lt_heterodyne_iff (χ γ nth : ℝ) (hk : γ < χ) :
    (χ + 2 * γ * nth) / (2 * (χ - γ)) < 1 ↔ 2 * γ * (1 + nth) < χ := by
  rw [div_lt_iff₀ (mul_pos zero_lt_two (sub_pos.mpr hk))]
  constructor <;> intro h <;> linarith

/-- The ordered limit of long amplification followed by strong drive gives
the coherent-state homodyne variance stated after Eq. (9). -/
theorem thermalFloor_large_drive (γ nth : ℝ) :
    Tendsto (fun χ : ℝ => (χ + 2 * γ * nth) / (2 * (χ - γ))) atTop (𝓝 (1 / 2)) := by
  have hShift : Tendsto (fun χ : ℝ => χ - γ) atTop atTop :=
    tendsto_atTop_add_const_right _ (-γ) tendsto_id
  have hDecay : Tendsto (fun χ : ℝ => thermalDiffusion γ nth / (χ - γ)) atTop (𝓝 0) :=
    hShift.const_div_atTop (thermalDiffusion γ nth)
  have hLimit : Tendsto (fun χ : ℝ => 1 / 2 + thermalDiffusion γ nth / (χ - γ))
      atTop (𝓝 (1 / 2)) := by
    simpa only [add_zero] using hDecay.const_add (1 / 2)
  apply hLimit.congr'
  filter_upwards [eventually_gt_atTop γ] with χ hχ
  rw [thermalDiffusion]
  field_simp [sub_ne_zero.mpr (ne_of_gt hχ)]
  ring

end QatlibQuantumMeasurement.Papers.AmplifiedPos18
