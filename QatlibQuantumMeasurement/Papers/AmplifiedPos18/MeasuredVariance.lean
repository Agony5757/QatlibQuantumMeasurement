module

public import QatlibQuantumMeasurement.Papers.AmplifiedPos18.ParametricGain
public import Mathlib.Probability.Moments.Variance

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.AmplifiedPos18

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The measured heterodyne record, consisting of the amplified quadrature
and added noise, calibrated back to the original quadrature units. -/
noncomputable def estimateFromRecord (χ γ τ : ℝ) (Y noise : Ω → ℝ) (ω : Ω) : ℝ :=
  inverseGain χ γ τ * (Y ω + noise ω)

/-- Gain calibration is unbiased when the noisy detector contribution
is centered and the amplified mean obeys Eq. (6). -/
theorem estimateFromRecord_mean (μ : Measure Ω) (χ γ τ y₀ : ℝ) (Y noise : Ω → ℝ)
    (hY : Integrable Y μ) (hNoise : Integrable noise μ)
    (hAmplified : (∫ ω, Y ω ∂μ) = meanGain χ γ τ * y₀)
    (hDetector : (∫ ω, noise ω ∂μ) = 0) :
    (∫ ω, estimateFromRecord χ γ τ Y noise ω ∂μ) = y₀ := by
  change (∫ ω, inverseGain χ γ τ * (Y ω + noise ω) ∂μ) = y₀
  rw [integral_const_mul, integral_add hY hNoise, hAmplified, hDetector, add_zero, ← mul_assoc,
    inverseGain_mul_meanGain, one_mul]

/-- Actual variance of the calibrated measured variable for independent
heterodyne noise and an amplified coherent-state quadrature. -/
theorem estimateFromRecord_variance (μ : Measure Ω) [IsProbabilityMeasure μ]
    (χ γ nth η τ : ℝ) (Y noise : Ω → ℝ) (hY : MemLp Y 2 μ) (hNoise : MemLp noise 2 μ)
    (hIndependent : IndepFun Y noise μ)
    (hAmplified : Var[Y; μ] = amplifiedVariance χ γ nth (1 / 2) τ)
    (hDetector : Var[noise; μ] = heterodyneNoise η) :
    Var[estimateFromRecord χ γ τ Y noise; μ] = estimateVariance χ γ nth η τ := by
  rw [show estimateFromRecord χ γ τ Y noise =
      fun ω => inverseGain χ γ τ * (Y + noise) ω from rfl, variance_const_mul,
    hIndependent.variance_add hY hNoise, hAmplified, hDetector, estimateVariance]

/-- The stated Eq. (8) is the variance of the actually rescaled noisy
record given the supplied two-step model and a nonsingular gain parameter. -/
theorem estimateFromRecord_variance_eq (μ : Measure Ω) [IsProbabilityMeasure μ]
    (χ γ nth η τ : ℝ) (Y noise : Ω → ℝ) (hY : MemLp Y 2 μ) (hNoise : MemLp noise 2 μ)
    (hIndependent : IndepFun Y noise μ)
    (hAmplified : Var[Y; μ] = amplifiedVariance χ γ nth (1 / 2) τ)
    (hDetector : Var[noise; μ] = heterodyneNoise η) (hGain : χ ≠ γ) :
    Var[estimateFromRecord χ γ τ Y noise; μ] =
      (χ + 2 * γ * nth) / (2 * (χ - γ)) + Real.exp (-(χ - γ) * τ) *
        ((2 - η) / (2 * η) - γ * (1 + 2 * nth) / (2 * (χ - γ))) := by
  rw [estimateFromRecord_variance μ χ γ nth η τ Y noise hY hNoise hIndependent hAmplified hDetector,
    estimateVariance_eq χ γ nth η τ hGain]

end QatlibQuantumMeasurement.Papers.AmplifiedPos18
