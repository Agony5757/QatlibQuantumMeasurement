module

public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.Ring

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.AubryHomodyne08

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- The noise variance in source Eq. (7). -/
noncomputable def noiseVariance (η : ℝ) : ℝ≥0 := ((1 - η) / 2).toNNReal

/-- The fixed-angle noisy quadrature law, using the Gaussian convolution
in Section 1.2. Zero variance at η = 1 gives the point mass at zero. -/
noncomputable def noisyLaw (η : ℝ) (μ : Measure ℝ) : Measure ℝ :=
  (μ.map (Real.sqrt η * ·)) ∗ gaussianReal 0 (noiseVariance η)

/-- The law of the rescaled quadrature Y/√η used in Eq. (28). -/
noncomputable def rescaledLaw (η : ℝ) (μ : Measure ℝ) : Measure ℝ :=
  (noisyLaw η μ).map ((Real.sqrt η)⁻¹ * ·)

/-- The exponent coefficient in the corrected pattern functions (26)–(27). -/
noncomputable def gamma (η : ℝ) : ℝ := (1 - η) / (4 * η)

/-- The Gaussian deconvolution multiplier from Eq. (26). -/
noncomputable def multiplier (η t : ℝ) : ℂ := Complex.exp ((gamma η : ℂ) * (t : ℂ) ^ 2)

private theorem variance_coe (η : ℝ) (hη : η ≤ 1) : (noiseVariance η : ℝ) = (1 - η) / 2 :=
  Real.coe_toNNReal _ (div_nonneg (sub_nonneg.mpr hη) (by norm_num))

/-- Eq. (7) with independent standard Gaussian noise has exactly the
convolution law used in the source, including the ideal endpoint. -/
theorem noisy_law_eq7 (η : ℝ) (hη : η ≤ 1) (μ : Measure ℝ) :
    noisyLaw η μ = (μ.prod (gaussianReal 0 1)).map
      (fun p : ℝ × ℝ => Real.sqrt η * p.1 + Real.sqrt ((1 - η) / 2) * p.2) := by
  have hG : (gaussianReal 0 1).map (Real.sqrt ((1 - η) / 2) * ·) = gaussianReal 0 (noiseVariance η) := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    apply NNReal.eq
    simpa [variance_coe η hη] using Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hη) (by norm_num) :
      0 ≤ (1 - η) / 2)
  rw [noisyLaw, Measure.conv, ← hG, Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- In the Fourier domain the actual Gaussian noise multiplies the clean
characteristic function at √η t by exp(−(1−η)t²/4), as in Eq. (8). -/
theorem noisy_char_eq8 (η : ℝ) (hη : η ≤ 1) (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    charFun (noisyLaw η μ) t = charFun μ (Real.sqrt η * t) *
      Complex.exp (-((1 - (η : ℂ)) * (t : ℂ) ^ 2 / 4)) := by
  rw [noisyLaw, charFun_conv, charFun_map_mul, charFun_gaussianReal]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
  have hv : ((noiseVariance η : ℝ≥0) : ℂ) = (1 - (η : ℂ)) / 2 := by
    exact_mod_cast variance_coe η hη
  rw [hv]
  congr 2
  ring

/-- Dividing the observed quadrature by √η cancels the frequency scaling
and leaves only the Gaussian attenuation with exponent γ. -/
theorem rescaled_char (η : ℝ) (hη₀ : 0 < η) (hη₁ : η ≤ 1) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (t : ℝ) : charFun (rescaledLaw η μ) t = charFun μ t *
      Complex.exp (-((gamma η : ℂ) * (t : ℂ) ^ 2)) := by
  rw [rescaledLaw, charFun_map_mul, noisy_char_eq8 η hη₁]
  have hs : Real.sqrt η ≠ 0 := (Real.sqrt_pos.mpr hη₀).ne'
  rw [show Real.sqrt η * ((Real.sqrt η)⁻¹ * t) = t by rw [← mul_assoc, mul_inv_cancel₀ hs, one_mul]]
  have hsq : ((Real.sqrt η : ℝ) : ℂ) ^ 2 = (η : ℂ) := by exact_mod_cast Real.sq_sqrt hη₀.le
  have hηc : (η : ℂ) ≠ 0 := by exact_mod_cast hη₀.ne'
  congr 2
  unfold gamma
  push_cast
  rw [mul_pow, inv_pow, hsq]
  field_simp [hηc]

/-- The multiplier in (26) exactly cancels the Gaussian attenuation
at each frequency after the prescribed rescaling. -/
theorem corrected_char (η : ℝ) (hη₀ : 0 < η) (hη₁ : η ≤ 1) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (t : ℝ) : multiplier η t * charFun (rescaledLaw η μ) t = charFun μ t := by
  rw [rescaled_char η hη₀ hη₁, multiplier, mul_left_comm, ← Complex.exp_add, add_neg_cancel,
    Complex.exp_zero, mul_one]

/-- At positive efficiency, exact noisy quadrature laws at a fixed angle
identify the clean finite measure. -/
theorem noisy_law_injective (η : ℝ) (hη₀ : 0 < η) (hη₁ : η ≤ 1)
    (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hdata : noisyLaw η μ = noisyLaw η ν) :
    μ = ν := by
  apply Measure.ext_of_charFun
  funext t
  rw [← corrected_char η hη₀ hη₁ μ t, ← corrected_char η hη₀ hη₁ ν t, rescaledLaw, rescaledLaw, hdata]

/-- The oscillatory fixed-angle test with a corrected frequency kernel.
Any Fourier normalization constants can be included in `K`. -/
noncomputable def correctedTest (η : ℝ) (K : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ t, (K t * multiplier η t) * Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)

/-- The frequency cutoff in Eq. (27). -/
noncomputable def truncate (δ : ℝ) (K : ℝ → ℂ) (t : ℝ) : ℂ :=
  if |t| ≤ δ⁻¹ then K t else 0

/-- With integrable joint Fourier test, one noisy shot gives the exact
clean Fourier pairing of its frequency kernel. This also applies to the
cutoff kernel in Eq. (27), which targets the cutoff clean pairing. -/
theorem corrected_test_expectation (η : ℝ) (hη₀ : 0 < η) (hη₁ : η ≤ 1)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (K : ℝ → ℂ)
    (hint : Integrable (fun p : ℝ × ℝ => (K p.2 * multiplier η p.2) *
      Complex.exp ((p.2 : ℂ) * (p.1 : ℂ) * Complex.I)) ((rescaledLaw η μ).prod volume)) :
    (∫ x, correctedTest η K x ∂(rescaledLaw η μ)) = ∫ t, K t * charFun μ t := by
  let : IsFiniteMeasure (rescaledLaw η μ) := by unfold rescaledLaw noisyLaw; infer_instance
  unfold correctedTest
  rw [integral_integral_swap hint]
  apply integral_congr_ae
  filter_upwards with t
  rw [integral_const_mul, ← charFun_apply_real, mul_assoc, corrected_char η hη₀ hη₁]

/-- With the frequency cutoff of Eq. (27), the expectation is the same
clean Fourier pairing restricted to the retained frequencies. -/
theorem truncated_test_expectation (η : ℝ) (hη₀ : 0 < η) (hη₁ : η ≤ 1)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (δ : ℝ) (K : ℝ → ℂ)
    (hint : Integrable (fun p : ℝ × ℝ => (truncate δ K p.2 * multiplier η p.2) *
      Complex.exp ((p.2 : ℂ) * (p.1 : ℂ) * Complex.I)) ((rescaledLaw η μ).prod volume)) :
    (∫ x, correctedTest η (truncate δ K) x ∂(rescaledLaw η μ)) =
      ∫ t in {t : ℝ | |t| ≤ δ⁻¹}, K t * charFun μ t := by
  rw [corrected_test_expectation η hη₀ hη₁ μ (truncate δ K) hint]
  have hmeas : MeasurableSet {t : ℝ | |t| ≤ δ⁻¹} := measurableSet_le continuous_abs.measurable measurable_const
  rw [← integral_indicator hmeas]
  apply integral_congr_ae
  filter_upwards with t
  by_cases h : |t| ≤ δ⁻¹ <;> simp [truncate, Set.indicator, h]

end QatlibQuantumMeasurement.Papers.AubryHomodyne08
