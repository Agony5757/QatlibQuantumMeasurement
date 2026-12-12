module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.CharacteristicFunction

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.WignerMin05

open MeasureTheory ProbabilityTheory

/-- Gaussian damping exponent of the efficiency-corrected homodyne coordinate. -/
noncomputable def noiseExponent (η : ℝ) : ℝ := (1 - η) / (4 * η)

/-- Eq. (15): a quadrature reading after loss, with standard Gaussian input `ξ`. -/
noncomputable def noisyReading (η x ξ : ℝ) : ℝ :=
  Real.sqrt η * x + Real.sqrt ((1 - η) / 2) * ξ

private theorem noiseExponent_pos {η : ℝ} (hη : 0 < η) (hη₁ : η < 1) :
    0 < noiseExponent η := by
  unfold noiseExponent
  positivity

private theorem noisyReading_div_sqrt {η : ℝ} (hη : 0 < η) (x ξ : ℝ) :
    noisyReading η x ξ / Real.sqrt η =
      x + (Real.sqrt ((1 - η) / 2) / Real.sqrt η) * ξ := by
  have hs := Real.sqrt_ne_zero'.2 hη
  unfold noisyReading
  field_simp

/-- After scaling the reading in Eq. (15) by `η⁻¹ᐟ²`, its characteristic function factors
into that of the ideal quadrature and the damping `exp(-γ t²)`. -/
theorem charFun_corrected_reading {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X ξ : Ω → ℝ} (hX : Measurable X) (hξ : HasLaw ξ (gaussianReal 0 1) μ)
    (hind : X ⟂ᵢ[μ] ξ) {η : ℝ} (hη : 0 < η) (hη₁ : η < 1) (t : ℝ) :
    charFun (μ.map (fun ω => noisyReading η (X ω) (ξ ω) / Real.sqrt η)) t =
      charFun (μ.map X) t * (Real.exp (-noiseExponent η * t ^ 2) : ℂ) := by
  let := hξ.isProbabilityMeasure
  let c := Real.sqrt ((1 - η) / 2) / Real.sqrt η
  let Z : Ω → ℝ := fun ω => c * ξ ω
  let v : NNReal := NNReal.mk (c ^ 2) (sq_nonneg c)
  have hZ : HasLaw Z (gaussianReal 0 v) μ := by
    simpa [Z, v] using gaussianReal_const_mul hξ c
  have hXZ : X ⟂ᵢ[μ] Z := by
    change (id ∘ X) ⟂ᵢ[μ] ((fun x : ℝ => c * x) ∘ ξ)
    exact hind.comp measurable_id (by fun_prop)
  simp_rw [noisyReading_div_sqrt hη]
  change charFun (μ.map (fun ω => X ω + Z ω)) t = _
  rw [hXZ.charFun_map_fun_add_eq_mul hX.aemeasurable hZ.aemeasurable, Pi.mul_apply,
    hZ.map_eq, charFun_gaussianReal]
  congr 1
  have hc : c ^ 2 = 2 * noiseExponent η := by
    dsimp [c, noiseExponent]
    rw [div_pow, Real.sq_sqrt (by linarith : 0 ≤ (1 - η) / 2),
      Real.sq_sqrt hη.le]
    field_simp
    ring
  rw [Complex.ofReal_exp]
  change Complex.exp ((t : ℂ) * 0 * Complex.I - ((c ^ 2 : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2) = _
  rw [hc]
  congr 1
  push_cast
  ring

/-- Positive-frequency cosine form of the deconvolution kernel in Eq. (17). The factor
`1/(2π)` comes from the symmetric cutoff of the source integral with prefactor `1/(4π)`. -/
noncomputable def kernel (η h u : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ t in 0..h⁻¹, Real.cos (u * t) * (t * Real.exp (noiseExponent η * t ^ 2))

private theorem integral_ramp_exp (γ b : ℝ) (hγ : γ ≠ 0) :
    (∫ t in 0..b, t * Real.exp (γ * t ^ 2)) = (Real.exp (γ * b ^ 2) - 1) / (2 * γ) := by
  let F : ℝ → ℝ := fun t => Real.exp (γ * t ^ 2) / (2 * γ)
  have hderiv (t : ℝ) : HasDerivAt F (t * Real.exp (γ * t ^ 2)) t := by
    have he := ((((hasDerivAt_id t).pow 2).const_mul γ).exp).div_const (2 * γ)
    convert he using 1
    · rfl
    · change t * Real.exp (γ * t ^ 2) =
        Real.exp (γ * t ^ 2) * (γ * (2 * t ^ 1 * 1)) / (2 * γ)
      field_simp
  have hi : IntervalIntegrable (fun t : ℝ => t * Real.exp (γ * t ^ 2)) volume 0 b :=
    Continuous.intervalIntegrable (by fun_prop) ..
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t) hi]
  simp [F, sub_div]

/-- Folding the negative frequencies of the symmetric cutoff gives precisely the
real kernel above, with the Gaussian denominator of Eq. (17) already evaluated. -/
theorem ofReal_kernel_eq_fourier (η u : ℝ) {h : ℝ} (hh : 0 < h) :
    (kernel η h u : ℂ) = (4 * (Real.pi : ℂ))⁻¹ *
      ∫ t in -(h⁻¹)..h⁻¹, Complex.exp ((-u * t : ℝ) * Complex.I) *
        (|t| * Real.exp (noiseExponent η * t ^ 2) : ℝ) := by
  let b := h⁻¹
  let f : ℝ → ℂ := fun t => Complex.exp ((-u * t : ℝ) * Complex.I) *
    (|t| * Real.exp (noiseExponent η * t ^ 2) : ℝ)
  let g : ℝ → ℝ := fun t => Real.cos (u * t) * (t * Real.exp (noiseExponent η * t ^ 2))
  have hf : Continuous f := by fun_prop
  have hfneg : Continuous (fun t => f (-t)) := hf.comp continuous_neg
  have hneg : (∫ t in -b..0, f t) = ∫ t in 0..b, f (-t) := by
    simpa only [neg_zero] using
      (intervalIntegral.integral_comp_neg (a := 0) (b := b) (f := f)).symm
  have hfold : (∫ t in -b..b, f t) = (2 : ℂ) * (∫ t in 0..b, g t : ℝ) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (-b) 0) (hf.intervalIntegrable 0 b), hneg,
      ← intervalIntegral.integral_add (hfneg.intervalIntegrable 0 b)
        (hf.intervalIntegrable 0 b), ← intervalIntegral.integral_ofReal,
      ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le (inv_nonneg.mpr hh.le)]
    intro t ht
    dsimp [f, g]
    rw [show -u * -t = u * t by ring, show -u * t = -(u * t) by ring,
      neg_sq, abs_neg, abs_of_nonneg ht.1, Complex.exp_mul_I, Complex.exp_mul_I,
      Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos]
    push_cast
    ring
  change (((2 * Real.pi)⁻¹ * (∫ t in 0..b, g t : ℝ) : ℝ) : ℂ) =
    (4 * (Real.pi : ℂ))⁻¹ * ∫ t in -b..b, f t
  rw [hfold]
  push_cast
  field_simp [show (Real.pi : ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero]
  ring

/-- At zero offset the Eq. (17) kernel evaluates exactly, at every positive bandwidth. -/
theorem kernel_zero {η h : ℝ} (hη : 0 < η) (hη₁ : η < 1) :
    kernel η h 0 = (Real.exp (noiseExponent η / h ^ 2) - 1) /
      (4 * Real.pi * noiseExponent η) := by
  have hγ := noiseExponent_pos hη hη₁
  unfold kernel
  simp only [zero_mul, Real.cos_zero, one_mul]
  rw [integral_ramp_exp _ _ hγ.ne', inv_pow, ← div_eq_mul_inv]
  field_simp [Real.pi_ne_zero, hγ.ne']
  ring

/-- The modulus of the kernel at a real offset is bounded by its value at zero.
In particular the bound is attained at zero. -/
theorem abs_kernel_le_kernel_zero (u : ℝ) {η h : ℝ} (hh : 0 < h) :
    |kernel η h u| ≤ kernel η h 0 := by
  let f : ℝ → ℝ := fun t => t * Real.exp (noiseExponent η * t ^ 2)
  have hi : IntervalIntegrable f volume 0 h⁻¹ := Continuous.intervalIntegrable (by fun_prop) ..
  have hb : (0 : ℝ) ≤ h⁻¹ := inv_nonneg.mpr hh.le
  rw [kernel, kernel, abs_mul, abs_of_pos (by positivity : 0 < (2 * Real.pi)⁻¹)]
  simp only [zero_mul, Real.cos_zero, one_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le hb _ hi
  filter_upwards with t ht
  have ht' : 0 ≤ t := ht.1.le
  have hf : 0 ≤ f t := mul_nonneg ht' (Real.exp_pos _).le
  change ‖Real.cos (u * t) * f t‖ ≤ f t
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hf]
  exact mul_le_of_le_one_left hf (Real.abs_cos_le_one _)

private theorem continuous_kernel (η h : ℝ) : Continuous (kernel η h) := by
  unfold kernel
  apply Continuous.const_mul _ _
  let f : ℝ → ℝ := fun t => t * Real.exp (noiseExponent η * t ^ 2)
  apply intervalIntegral.continuous_of_dominated_interval (bound := fun t => |f t|)
  · intro u
    exact Continuous.aestronglyMeasurable (by fun_prop)
  · intro u
    filter_upwards with t _
    change ‖Real.cos (u * t) * f t‖ ≤ |f t|
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)
  · exact Continuous.intervalIntegrable (by fun_prop) ..
  · filter_upwards with t _
    fun_prop

/-- A term in the Wigner estimator of Eq. (16) at a given point `(q,p)`. -/
noncomputable def kernelScore (η h q p : ℝ) (reading : ℝ × ℝ) : ℝ :=
  kernel η h (q * Real.cos reading.2 + p * Real.sin reading.2 - reading.1 / Real.sqrt η)

/-- The Eq. (16) Wigner estimator from `n` noisy quadrature-and-angle pairs. -/
noncomputable def estimate (η h q p : ℝ) {n : ℕ} (sample : Fin n → ℝ × ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, kernelScore η h q p (sample i)

/-- A finite-sample bound for the variance part of Proposition 1. Independent measured
pairs suffice because the same pointwise kernel bound holds at every quadrature and angle. -/
theorem variance_estimate_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n) (sample : Fin n → Ω → ℝ × ℝ)
    (hobs : ∀ i, Measurable (sample i)) (hind : iIndepFun sample μ)
    {η h : ℝ} (hh : 0 < h) (q p : ℝ) :
    variance (fun ω => estimate η h q p (fun i => sample i ω)) μ ≤
      kernel η h 0 ^ 2 / n := by
  let M := kernel η h 0
  let X : Fin n → Ω → ℝ := fun i => kernelScore η h q p ∘ sample i
  have hscore : Measurable (kernelScore η h q p) :=
    (continuous_kernel η h).measurable.comp (by fun_prop)
  have hX (i : Fin n) : Measurable (X i) := hscore.comp (hobs i)
  have hbound (i : Fin n) : ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (-M) M := by
    filter_upwards with ω
    exact abs_le.mp (abs_kernel_le_kernel_zero _ hh)
  have hindX : iIndepFun X μ := hind.comp (fun _ => kernelScore η h q p) (fun _ => hscore)
  have hsum : variance (∑ i, X i) μ = ∑ i, variance (X i) μ :=
    IndepFun.variance_sum (fun i _ => memLp_of_bounded (hbound i) (hX i).aestronglyMeasurable 2)
      (fun _ _ _ _ hij => hindX.indepFun hij)
  have hvar (i : Fin n) : variance (X i) μ ≤ M ^ 2 := by
    convert variance_le_sq_of_bounded (hbound i) (hX i).aemeasurable using 1
    ring
  have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  change variance (fun ω => (n : ℝ)⁻¹ * ∑ i, X i ω) μ ≤ M ^ 2 / n
  have hpoint (ω : Ω) : (∑ i, X i ω) = (∑ i, X i) ω := by simp
  simp_rw [hpoint]
  rw [variance_const_mul, hsum]
  calc
    _ ≤ (n : ℝ)⁻¹ ^ 2 * ∑ _ : Fin n, M ^ 2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => hvar i)) (sq_nonneg _)
    _ = M ^ 2 / n := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp

/-- An explicit finite-sample bound under the physical efficiency and bandwidth assumptions. -/
theorem variance_estimate_le_explicit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n) (sample : Fin n → Ω → ℝ × ℝ)
    (hobs : ∀ i, Measurable (sample i)) (hind : iIndepFun sample μ)
    {η h : ℝ} (hη : 0 < η) (hη₁ : η < 1) (hh : 0 < h) (q p : ℝ) :
    variance (fun ω => estimate η h q p (fun i => sample i ω)) μ ≤
      ((Real.exp (noiseExponent η / h ^ 2) - 1) / (4 * Real.pi * noiseExponent η)) ^ 2 / n := by
  simpa only [kernel_zero hη hη₁] using variance_estimate_le hn sample hobs hind (η := η) hh q p

/-- The variance constant in Proposition 1 holds for the Eq. (16) estimator at each
positive bandwidth and positive sample size. -/
theorem variance_estimate_le_proposition_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n) (sample : Fin n → Ω → ℝ × ℝ)
    (hobs : ∀ i, Measurable (sample i)) (hind : iIndepFun sample μ)
    {η h : ℝ} (hη : 0 < η) (hη₁ : η < 1) (hh : 0 < h) (q p : ℝ) :
    variance (fun ω => estimate η h q p (fun i => sample i ω)) μ ≤
      Real.exp (2 * noiseExponent η / h ^ 2) / (8 * noiseExponent η ^ 2 * n) := by
  have hγ := noiseExponent_pos hη hη₁
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let γ := noiseExponent η
  let a := γ / h ^ 2
  have ha : 0 ≤ a := div_nonneg hγ.le (sq_nonneg h)
  have hexp : 0 ≤ Real.exp a - 1 := sub_nonneg.mpr (Real.one_le_exp ha)
  have hπ : (8 : ℝ) ≤ (4 * Real.pi) ^ 2 := by
    nlinarith [Real.two_le_pi, sq_nonneg (Real.pi - 2)]
  calc
    _ ≤ ((Real.exp a - 1) / (4 * Real.pi * γ)) ^ 2 / n :=
      variance_estimate_le_explicit hn sample hobs hind hη hη₁ hh q p
    _ ≤ (Real.exp a / (4 * Real.pi * γ)) ^ 2 / n := by
      gcongr
      linarith
    _ = Real.exp (2 * a) / ((4 * Real.pi * γ) ^ 2 * n) := by
      rw [div_pow, div_div, ← Real.exp_nat_mul]
      norm_num
    _ ≤ _ := by
      rw [show 2 * noiseExponent η / h ^ 2 = 2 * a by dsimp [a, γ]; ring, mul_pow]
      apply div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity)
      gcongr

end QatlibQuantumMeasurement.Papers.WignerMin05
