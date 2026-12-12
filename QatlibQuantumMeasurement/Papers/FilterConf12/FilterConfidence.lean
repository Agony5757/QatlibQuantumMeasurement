module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-!
# Confidence and backaction in the quantum filter equation

Algebraic core of Cui, Lambert, Ota, Lu, Xiang, You and Nori,
*Confidence and Backaction in the Quantum Filter Equation* (arXiv:1207.3942v1).

The file records the normalization of the Bayesian filter update, the variance
and confidence-interval bounds attached to the measurement record, and the
measurement-strength/backaction trade-off discussed around Eqs. (14)-(16).
States are represented in the population--coherence sector; the full matrix
stochastic calculus is left to future work.
-/

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.FilterConf12

/-! ## Two-level states and the confidence/backaction distances -/

/-- A two-level state in the population--coherence sector: `pL` and `pR` are
the populations of the two dots and `coh` is the real coherence. -/
public structure QubitState where
  pL : ℝ
  pR : ℝ
  coh : ℝ

/-- Normalization of a two-level state, `pL + pR = 1`. -/
public def QubitState.IsNormalized (s : QubitState) : Prop :=
  s.pL + s.pR = 1

/-- Eq. (13): the expectation of `σ_z`, `Tr[σ_z ρ] = pL - pR`. -/
public def blochZ (s : QubitState) : ℝ :=
  s.pL - s.pR

/-- Eq. (1): the confidence `C = D[ρ_E, ρ_R]` in the population--coherence
coordinates. -/
public def confidence (sE sR : QubitState) : ℝ :=
  |sE.pL - sR.pL| + |sE.coh - sR.coh|

/-- Eq. (2): the backaction `B = D[ρ_I, ρ_R]` in the population--coherence
coordinates. -/
public def backaction (sI sR : QubitState) : ℝ :=
  |sI.pL - sR.pL| + |sI.coh - sR.coh|

/-- Eq. (1): the confidence distance is nonnegative. -/
public theorem confidence_nonneg (sE sR : QubitState) : 0 ≤ confidence sE sR := by
  unfold confidence
  exact add_nonneg (abs_nonneg _) (abs_nonneg _)

/-- Eq. (2): the backaction distance is nonnegative. -/
public theorem backaction_nonneg (sI sR : QubitState) : 0 ≤ backaction sI sR := by
  simpa [backaction, confidence] using confidence_nonneg sI sR

/-- Eq. (1): `C = 0` if and only if the estimate and the actual state have the
same population and coherence (with normalization, `ρ_E = ρ_R`). -/
public theorem confidence_eq_zero_iff (sE sR : QubitState) :
    confidence sE sR = 0 ↔ sE.pL = sR.pL ∧ sE.coh = sR.coh := by
  unfold confidence
  constructor
  · intro h
    have hp : 0 ≤ |sE.pL - sR.pL| := abs_nonneg _
    have hc : 0 ≤ |sE.coh - sR.coh| := abs_nonneg _
    have h1 : |sE.pL - sR.pL| = 0 := by linarith
    have h2 : |sE.coh - sR.coh| = 0 := by linarith
    exact ⟨sub_eq_zero.mp (abs_eq_zero.mp h1), sub_eq_zero.mp (abs_eq_zero.mp h2)⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    simp

/-- Eq. (2): `B = 0` if and only if the ideal and actual states have the same
population and coherence, i.e. there is no backaction. -/
public theorem backaction_eq_zero_iff (sI sR : QubitState) :
    backaction sI sR = 0 ↔ sI.pL = sR.pL ∧ sI.coh = sR.coh := by
  simpa [backaction, confidence] using confidence_eq_zero_iff sI sR

/-- Eqs. (1)-(2) and Fig. 1(b): the confidence is bounded by the
estimator-to-ideal distance plus the backaction,
`C(ρ_E, ρ_R) ≤ D(ρ_E, ρ_I) + B(ρ_I, ρ_R)`. -/
public theorem confidence_le_confidence_add_backaction (sE sI sR : QubitState) :
    confidence sE sR ≤ confidence sE sI + backaction sI sR := by
  unfold confidence backaction
  have h1 : |sE.pL - sR.pL| ≤ |sE.pL - sI.pL| + |sI.pL - sR.pL| := by
    rw [abs_le]
    constructor
    · have ha := neg_le_abs (sE.pL - sI.pL)
      have hb := neg_le_abs (sI.pL - sR.pL)
      linarith
    · have ha := le_abs_self (sE.pL - sI.pL)
      have hb := le_abs_self (sI.pL - sR.pL)
      linarith
  have h2 : |sE.coh - sR.coh| ≤ |sE.coh - sI.coh| + |sI.coh - sR.coh| := by
    rw [abs_le]
    constructor
    · have ha := neg_le_abs (sE.coh - sI.coh)
      have hb := neg_le_abs (sI.coh - sR.coh)
      linarith
    · have ha := le_abs_self (sE.coh - sI.coh)
      have hb := le_abs_self (sI.coh - sR.coh)
      linarith
  linarith

/-! ## Bayesian update normalization -/

/-- Posterior probability of the first outcome for prior `p` and likelihoods
`lL`, `lR`, the discrete Bayesian update used by the filter. -/
public noncomputable def bayesPosterior (p lL lR : ℝ) : ℝ :=
  p * lL / (p * lL + (1 - p) * lR)

/-- Eq. (15) (Bayesian step): the posterior probabilities of the two outcomes
sum to one, the normalization underlying the filter update. -/
public theorem bayesPosterior_add_compl {p lL lR : ℝ}
    (hden : p * lL + (1 - p) * lR ≠ 0) :
    bayesPosterior p lL lR + bayesPosterior (1 - p) lR lL = 1 := by
  unfold bayesPosterior
  rw [show (1 - (1 - p)) = p by ring]
  rw [show (1 - p) * lR + p * lL = p * lL + (1 - p) * lR by ring]
  rw [← add_div]
  exact div_self hden

/-- Eqs. (1) and (15) (Bayesian step): a nonnegative prior and nonnegative
likelihoods give a nonnegative posterior. -/
public theorem bayesPosterior_nonneg {p lL lR : ℝ}
    (hp0 : 0 ≤ p) (_hp1 : p ≤ 1) (hlL : 0 ≤ lL) (_hlR : 0 ≤ lR)
    (hden : 0 < p * lL + (1 - p) * lR) :
    0 ≤ bayesPosterior p lL lR := by
  unfold bayesPosterior
  exact div_nonneg (mul_nonneg hp0 hlL) (le_of_lt hden)

/-- Eqs. (1) and (15) (Bayesian step): a nonnegative prior and nonnegative
likelihoods give a posterior no larger than one. -/
public theorem bayesPosterior_le_one {p lL lR : ℝ}
    (_hp0 : 0 ≤ p) (hp1 : p ≤ 1) (_hlL : 0 ≤ lL) (hlR : 0 ≤ lR)
    (hden : 0 < p * lL + (1 - p) * lR) :
    bayesPosterior p lL lR ≤ 1 := by
  unfold bayesPosterior
  rw [div_le_iff₀ hden]
  have hcompl : 0 ≤ (1 - p) * lR := mul_nonneg (by linarith) hlR
  linarith

/-! ## Relative entropy as a confidence measure -/

/-- Eq. (5): the relative entropy `S(σ‖ρ)` of two Bernoulli states. -/
public noncomputable def relativeEntropy (p q : ℝ) : ℝ :=
  p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q))

/-- Eq. (5): the relative entropy of a state with itself vanishes. -/
public theorem relativeEntropy_self {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    relativeEntropy p p = 0 := by
  unfold relativeEntropy
  have hp : p ≠ 0 := ne_of_gt hp0
  have h1p : (1 - p) ≠ 0 := by linarith
  rw [div_self hp, div_self h1p, Real.log_one]
  ring

/-- Eq. (5): the relative entropy of two Bernoulli states is nonnegative, so
`C = S(ρ_R‖ρ_E)` and `B = S(ρ_I‖ρ_R)` in Eq. (4) are nonnegative. -/
public theorem relativeEntropy_nonneg {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < q) (hq1 : q < 1) : 0 ≤ relativeEntropy p q := by
  unfold relativeEntropy
  have hp : p ≠ 0 := ne_of_gt hp0
  have h1p : (1 - p) ≠ 0 := by linarith
  have hq : q ≠ 0 := ne_of_gt hq0
  have h1q : (1 - q) ≠ 0 := by linarith
  have hlog1 : Real.log (q / p) ≤ q / p - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hq0 hp0)
  have hsplit1 : Real.log (q / p) = -Real.log (p / q) := by
    rw [Real.log_div hq hp, Real.log_div hp hq]
    ring
  have hlow1 : 1 - q / p ≤ Real.log (p / q) := by linarith
  have hlog2 : Real.log ((1 - q) / (1 - p)) ≤ (1 - q) / (1 - p) - 1 :=
    Real.log_le_sub_one_of_pos
      (div_pos (by linarith : (0:ℝ) < 1 - q) (by linarith : (0:ℝ) < 1 - p))
  have hsplit2 : Real.log ((1 - q) / (1 - p)) =
      -Real.log ((1 - p) / (1 - q)) := by
    rw [Real.log_div h1q h1p, Real.log_div h1p h1q]
    ring
  have hlow2 : 1 - (1 - q) / (1 - p) ≤ Real.log ((1 - p) / (1 - q)) := by
    linarith
  have hm1 : p * (1 - q / p) ≤ p * Real.log (p / q) :=
    mul_le_mul_of_nonneg_left hlow1 hp0.le
  have hm2 : (1 - p) * (1 - (1 - q) / (1 - p)) ≤
      (1 - p) * Real.log ((1 - p) / (1 - q)) :=
    mul_le_mul_of_nonneg_left hlow2 (by linarith : (0:ℝ) ≤ 1 - p)
  have hsum : p * (1 - q / p) + (1 - p) * (1 - (1 - q) / (1 - p)) = 0 := by
    field_simp [hp, h1p]
    ring
  linarith

/-! ## Double-quantum-dot frequency, Eq. (6) -/

/-- Eq. (6): `ω0 = sqrt(ε² + 4|Ω|²)`. -/
public noncomputable def dqdFrequency (Omega eps : ℝ) : ℝ :=
  Real.sqrt (eps ^ 2 + 4 * Omega ^ 2)

/-- Eq. (6): the squared frequency `ω0² = ε² + 4|Ω|²`. -/
public theorem dqdFrequency_sq (Omega eps : ℝ) :
    dqdFrequency Omega eps ^ 2 = eps ^ 2 + 4 * Omega ^ 2 := by
  unfold dqdFrequency
  exact Real.sq_sqrt (by positivity)

/-- Eq. (6): the frequency is nonnegative. -/
public theorem dqdFrequency_nonneg (Omega eps : ℝ) :
    0 ≤ dqdFrequency Omega eps := by
  unfold dqdFrequency
  exact Real.sqrt_nonneg _

/-- Eq. (6): the frequency is at least the level splitting `|ε|`. -/
public theorem abs_eps_le_dqdFrequency (Omega eps : ℝ) :
    |eps| ≤ dqdFrequency Omega eps := by
  unfold dqdFrequency
  have h : Real.sqrt (eps ^ 2) ≤ Real.sqrt (eps ^ 2 + 4 * Omega ^ 2) := by
    apply Real.sqrt_le_sqrt
    have h4 : 0 ≤ 4 * Omega ^ 2 := by positivity
    linarith
  rwa [Real.sqrt_sq_eq_abs] at h

/-! ## Noise spectral density, Eq. (7) -/

/-- Eq. (7) in the zero-frequency, zero-temperature limit:
`J(0) = D(1-D) eV / R_K`. -/
public noncomputable def noiseSpectralDensity (D e V Rk : ℝ) : ℝ :=
  D * (1 - D) * e * V / Rk

/-- Eq. (7): the zero-frequency spectral density is nonnegative for a
transparency `0 ≤ D ≤ 1` and nonnegative bias and resistance. -/
public theorem noiseSpectralDensity_nonneg {D e V Rk : ℝ}
    (hD0 : 0 ≤ D) (hD1 : D ≤ 1) (he : 0 ≤ e) (hV : 0 ≤ V) (hRk : 0 < Rk) :
    0 ≤ noiseSpectralDensity D e V Rk := by
  unfold noiseSpectralDensity
  apply div_nonneg
  · exact mul_nonneg (mul_nonneg (mul_nonneg hD0 (by linarith)) he) hV
  · exact le_of_lt hRk

/-! ## Measurement strength, Eq. (8) -/

/-- Eq. (8): `κ = (ΔI)² / (16 J(0))`. -/
public noncomputable def measurementStrength (dI J0 : ℝ) : ℝ :=
  dI ^ 2 / (16 * J0)

/-- Eq. (8): the measurement strength is nonnegative for positive `J(0)`. -/
public theorem measurementStrength_nonneg {dI J0 : ℝ} (hJ : 0 < J0) :
    0 ≤ measurementStrength dI J0 := by
  unfold measurementStrength
  exact div_nonneg (sq_nonneg dI) (by linarith)

/-- Eq. (8): a nonzero current difference gives a strictly positive
measurement strength. -/
public theorem measurementStrength_pos {dI J0 : ℝ} (hdI : dI ≠ 0)
    (hJ : 0 < J0) : 0 < measurementStrength dI J0 := by
  unfold measurementStrength
  apply div_pos
  · exact sq_pos_of_ne_zero hdI
  · linarith

/-! ## Shot-noise resolution, Eq. (14) -/

/-- Eq. (14): the number of electrons `N ≥ I0²/ΔI²` needed to resolve the two
currents. -/
public noncomputable def requiredElectrons (I0 dI : ℝ) : ℝ :=
  I0 ^ 2 / dI ^ 2

/-- Eq. (14): if `N ≥ (I0/ΔI)²` then `I0² ≤ N (ΔI)²`, the shot-noise
resolution condition. -/
public theorem shotNoiseResolution {I0 dI N : ℝ} (hdI : 0 < dI)
    (hN : requiredElectrons I0 dI ≤ N) : I0 ^ 2 ≤ N * dI ^ 2 := by
  unfold requiredElectrons at hN
  have hdI2 : 0 < dI ^ 2 := pow_pos hdI 2
  rwa [div_le_iff₀ hdI2] at hN

/-- Eq. (13): for a normalized state with nonnegative populations, the
expectation of `σ_z` lies in `[-1, 1]`. -/
public theorem blochZ_abs_le_one {s : QubitState} (hs : s.pL + s.pR = 1)
    (hpL : 0 ≤ s.pL) (hpR : 0 ≤ s.pR) : |blochZ s| ≤ 1 := by
  unfold blochZ
  rw [abs_le]
  constructor <;> linarith

/-! ## Dissipator and innovation: filter-update normalization -/

/-- Eq. (11) in the population--coherence sector: the dissipator `D[σ_z]`
leaves the populations unchanged and damps the coherence by `1 - 2 dt`. -/
public def dephasingStep (s : QubitState) (dt : ℝ) : QubitState where
  pL := s.pL
  pR := s.pR
  coh := s.coh * (1 - 2 * dt)

/-- Eq. (11): the dissipator `D[σ_z]` preserves the trace `pL + pR`. -/
public theorem dephasingStep_trace (s : QubitState) (dt : ℝ) :
    (dephasingStep s dt).pL + (dephasingStep s dt).pR = s.pL + s.pR := by
  simp [dephasingStep]

/-- Eq. (10) in the population--coherence sector: the innovation term
`H[σ_z]ρ` is trace-free on normalized states; `dy` is the measurement-record
increment. -/
public def innovationStep (s : QubitState) (dy : ℝ) : QubitState where
  pL := s.pL + 2 * s.pL * (1 - (s.pL - s.pR)) * dy
  pR := s.pR - 2 * s.pR * (1 + (s.pL - s.pR)) * dy
  coh := s.coh - 2 * (s.pL - s.pR) * s.coh * dy

/-- Eqs. (10) and (15): one innovation step preserves the trace of a
normalized state. -/
public theorem innovationStep_trace {s : QubitState} (hs : s.pL + s.pR = 1)
    (dy : ℝ) :
    (innovationStep s dy).pL + (innovationStep s dy).pR = s.pL + s.pR := by
  have hpR : s.pR = 1 - s.pL := by linarith
  simp only [innovationStep]
  rw [hpR]
  ring

/-- Eq. (15): composing the dissipator and innovation steps preserves the
trace of a normalized state. -/
public def filterStep (s : QubitState) (dt dy : ℝ) : QubitState :=
  innovationStep (dephasingStep s dt) dy

/-- Eq. (15): the one-step quantum filter preserves the trace
`pL + pR` of a normalized estimate. -/
public theorem filterStep_trace {s : QubitState} (hs : s.pL + s.pR = 1)
    (dt dy : ℝ) :
    (filterStep s dt dy).pL + (filterStep s dt dy).pR = s.pL + s.pR := by
  have h1 : (dephasingStep s dt).pL + (dephasingStep s dt).pR = 1 := by
    simpa [dephasingStep] using hs
  simp only [filterStep]
  rw [innovationStep_trace h1 dy]
  exact dephasingStep_trace s dt

/-! ## Variance and confidence-interval bounds -/

/-- The variance of the mean of `N` independent shot-noise samples of size
`sigma`. -/
public noncomputable def meanVariance (sigma : ℝ) (N : ℕ) : ℝ :=
  sigma ^ 2 / N

/-- Eq. (14) (shot-noise statistics): the variance of the sample mean is
nonnegative. -/
public theorem meanVariance_nonneg {sigma : ℝ} (N : ℕ) :
    0 ≤ meanVariance sigma N := by
  unfold meanVariance
  exact div_nonneg (sq_nonneg sigma) (Nat.cast_nonneg N)

/-- Eq. (14) (shot-noise statistics): the half-width of the confidence
interval shrinks with the number of samples. -/
public noncomputable def confidenceHalfWidth (z sigma : ℝ) (N : ℕ) : ℝ :=
  z * sigma / Real.sqrt N

/-- Eq. (14) (shot-noise statistics): the confidence half-width is
nonnegative for nonnegative confidence factor and noise. -/
public theorem confidenceHalfWidth_nonneg {z sigma : ℝ} (hz : 0 ≤ z)
    (hs : 0 ≤ sigma) (N : ℕ) : 0 ≤ confidenceHalfWidth z sigma N := by
  unfold confidenceHalfWidth
  exact div_nonneg (mul_nonneg hz hs) (Real.sqrt_nonneg _)

/-- Eq. (14) (shot-noise statistics): increasing the number of samples does
not increase the confidence half-width. -/
public theorem confidenceHalfWidth_antitone {z sigma : ℝ} (hz : 0 ≤ z)
    (hs : 0 ≤ sigma) {N M : ℕ} (hN : 0 < N) (hNM : N ≤ M) :
    confidenceHalfWidth z sigma M ≤ confidenceHalfWidth z sigma N := by
  unfold confidenceHalfWidth
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hMpos : (0 : ℝ) < M := lt_of_lt_of_le hNpos (by exact_mod_cast hNM)
  have hsqrt : Real.sqrt (N : ℝ) ≤ Real.sqrt (M : ℝ) := by
    apply Real.sqrt_le_sqrt
    exact_mod_cast hNM
  have hsqrtN : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos_of_pos hNpos
  have hsqrtM : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos_of_pos hMpos
  have hnum : 0 ≤ z * sigma := mul_nonneg hz hs
  rw [div_le_div_iff₀ hsqrtM hsqrtN]
  exact mul_le_mul_of_nonneg_left hsqrt hnum

/-! ## Measurement strength versus backaction, Eqs. (3) and (16) -/

/-- Eq. (3): the posterior overlap plays the role of the fidelity `F`, and the
filter confidence is `C = 1 - F`. -/
public noncomputable def posteriorVariance (kappa t : ℝ) : ℝ :=
  1 / (1 + 8 * kappa * t)

/-- Eq. (3): the confidence gain `C = 1 - F` for the Gaussian filter model. -/
public noncomputable def confidenceGain (kappa t : ℝ) : ℝ :=
  1 - posteriorVariance kappa t

/-- Eq. (16): the backaction accumulated at measurement strength `kappa` over
time `t`. -/
public def backactionCost (kappa t : ℝ) : ℝ :=
  2 * kappa * t

/-- Eq. (3): confidence and fidelity are complementary,
`C + F = 1`. -/
public theorem confidenceGain_add_posteriorVariance (kappa t : ℝ) :
    confidenceGain kappa t + posteriorVariance kappa t = 1 := by
  unfold confidenceGain
  ring

/-- Eq. (3): the confidence gain is nonnegative for nonnegative measurement
strength and time. -/
public theorem confidenceGain_nonneg {kappa t : ℝ} (hk : 0 ≤ kappa)
    (ht : 0 ≤ t) : 0 ≤ confidenceGain kappa t := by
  unfold confidenceGain posteriorVariance
  have hx : 0 ≤ 8 * kappa * t := mul_nonneg (by linarith) ht
  have hden : 0 < 1 + 8 * kappa * t := by linarith
  rw [sub_nonneg]
  rw [div_le_iff₀ hden]
  linarith

/-- Eq. (16) and the discussion of Fig. 3: increasing the measurement strength
increases the confidence gain. -/
public theorem confidenceGain_mono {kappa1 kappa2 t : ℝ} (hk0 : 0 ≤ kappa1)
    (hk : kappa1 ≤ kappa2) (ht : 0 ≤ t) :
    confidenceGain kappa1 t ≤ confidenceGain kappa2 t := by
  unfold confidenceGain posteriorVariance
  have hk2 : 0 ≤ kappa2 := le_trans hk0 hk
  have hx : 8 * kappa1 * t ≤ 8 * kappa2 * t := by
    have h := mul_le_mul_of_nonneg_right hk (by linarith : (0:ℝ) ≤ 8 * t)
    linarith
  have h1 : 0 ≤ 8 * kappa1 * t := mul_nonneg (by linarith) ht
  have h2 : 0 ≤ 8 * kappa2 * t := mul_nonneg (by linarith) ht
  have hden1 : 0 < 1 + 8 * kappa1 * t := by linarith
  have hden2 : 0 < 1 + 8 * kappa2 * t := by linarith
  have hle : 1 / (1 + 8 * kappa2 * t) ≤ 1 / (1 + 8 * kappa1 * t) := by
    rw [div_le_div_iff₀ hden2 hden1]
    linarith
  linarith

/-- Eq. (16): increasing the measurement strength increases the backaction. -/
public theorem backactionCost_mono {kappa1 kappa2 t : ℝ} (hk : kappa1 ≤ kappa2)
    (ht : 0 ≤ t) : backactionCost kappa1 t ≤ backactionCost kappa2 t := by
  unfold backactionCost
  have h := mul_le_mul_of_nonneg_right hk (by linarith : (0:ℝ) ≤ 2 * t)
  linarith

/-- Eq. (16) and Fig. 2: reaching confidence `c` costs backaction at least
`c / (4 (1 - c))`, so the backaction diverges as `c → 1`. -/
public theorem backactionCost_tradeoff {kappa t c : ℝ} (hk : 0 ≤ kappa)
    (ht : 0 ≤ t) (_hc0 : 0 ≤ c) (hc1 : c < 1)
    (hconf : c ≤ confidenceGain kappa t) :
    c / (4 * (1 - c)) ≤ backactionCost kappa t := by
  have hc_le : c ≤ 1 - 1 / (1 + 8 * kappa * t) := by
    simpa [confidenceGain, posteriorVariance] using hconf
  have hx : 0 ≤ 8 * kappa * t := mul_nonneg (by linarith) ht
  have hden : 0 < 1 + 8 * kappa * t := by linarith
  have h2 : c ≤ ((1 + 8 * kappa * t) - 1) / (1 + 8 * kappa * t) := by
    have heq : 1 - 1 / (1 + 8 * kappa * t) =
        ((1 + 8 * kappa * t) - 1) / (1 + 8 * kappa * t) := by
      rw [sub_div, div_self (ne_of_gt hden)]
    linarith
  rw [le_div_iff₀ hden] at h2
  have h3 : c + c * (8 * kappa * t) ≤ 8 * kappa * t := by
    have h2' : c * (1 + 8 * kappa * t) ≤ 8 * kappa * t := by linarith
    rw [mul_add, mul_one] at h2'
    exact h2'
  have h4 : c ≤ 8 * kappa * t * (1 - c) := by
    have hcomm : c * (8 * kappa * t) = (8 * kappa * t) * c := mul_comm _ _
    have h5 : c ≤ 8 * kappa * t - (8 * kappa * t) * c := by linarith
    calc
      c ≤ 8 * kappa * t - (8 * kappa * t) * c := h5
      _ = 8 * kappa * t * (1 - c) := by ring
  have hpos : 0 < 4 * (1 - c) := by linarith
  rw [div_le_iff₀ hpos]
  unfold backactionCost
  rw [show 2 * kappa * t * (4 * (1 - c)) = 8 * kappa * t * (1 - c) by ring]
  exact h4

end QatlibQuantumMeasurement.Papers.FilterConf12
