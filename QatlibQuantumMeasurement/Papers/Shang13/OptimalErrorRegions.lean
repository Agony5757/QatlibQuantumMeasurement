module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Order.IntermediateValue
public import QatlibQuantumMeasurement.Papers.Shang13.Superlevel

/-!
# Maximum-Likelihood Regions and Smallest Credible Regions

Comprehensive formalization of J. Shang, H. K. Ng, A. Sehrawat, X. Li, and
B.-G. Englert, *Maximum-likelihood regions and smallest credible regions*
(arXiv:1302.4081v1), Secs. II–V, Eqs. (1)–(53), and Table I.

## Main Results

1. **General Measure-Theoretic MLR & SCR Optimality and Duality (Eqs. (5), (11)–(28))**:
   Over ANY probability space `(Ω, μ)` with measurable bounded nonnegative likelihood
   `0 ≤ L ≤ L_max` and prior likelihood `L(D) = ∫ L dμ > 0`, bounded-likelihood regions
   `R_λ = {ω | λ L_max ≤ L ω}` maximize joint probability / region likelihood at fixed
   size (MLR, Eqs. (15)–(16)) and minimize size at fixed credibility (SCR, Eq. (22)).
   We establish monotonicity of `s_λ` and `c_λ`, convexity of multinomial BLRs and MLE
   inclusion (Footnote 22), existence at arbitrary target size/credibility under
   continuity (IVT), the exact difference sandwich
   `L_max λ₁ (s_{λ₁} - s_{λ₂}) ≤ L(D)(c_{λ₁} - c_{λ₂}) ≤ L_max λ₂ (s_{λ₁} - s_{λ₂})`,
   the derivative relation Eq. (27) `L(D) c'_λ = L_max λ s'_λ`, the `λ → 1⁻` limit Eq. (28)
   `c_λ / s_λ → L_max / L(D)`, and both unconditional `c_λ ≥ s_λ` and strict repaired
   Eq. (24) `c_λ > s_λ` whenever `0 < s_λ < 1` with strict likelihood drop.
2. **Exact Continuous Coin / Harmonic-Oscillator Integrals & Confidence Regions (Eqs. (29)–(35))**:
   Exact interval-integral verification of Eq. (29) (primitive prior: `s_λ = √(1 - λ)`,
   `c_λ = (1/2)(2 + λ)√(1 - λ)`), Eq. (30) (Jeffreys prior:
   `s_λ = 1 - (2/π) arcsin(√λ)`, `c_λ = 1 - (2/π) arcsin(√λ) + (2/π)√(λ(1-λ))`),
   Eq. (31) worst-case confidence-level monotonicity, and an explicit pair of
   incomparable optimal confidence-region collections for `N = 2` (Sec. III.C / Fig. 3).
3. **Multinomial Generating Function, Form-Invariant Priors & Table I (Eqs. (38)–(42))**:
   Exact multinomial generating function Eq. (42), exact second frequency moments
   `𝔼[ν_j ν_l] = (1/N) p_j δ_{jl} + (1 - 1/N) p_j p_l`, the matrix determinant lemma
   `det(diag(d) + c v vᵀ) = (∏ d_k)(1 + c ∑ v_k² / d_k)`, exact verification of all four
   rows of Table I (Jeffreys, primitive, hedged, Jeffreys), and exact Jacobian
   diffeomorphism invariance of Eq. (40).
4. **Qubit Purity Marginalization & 4-Outcome / Trine POM Examples (Eqs. (36), (45)–(53))**:
   Exact marginalization integral Eq. (45) `(1/(2π)) ∫_{-√(1-s²)}^{√(1-s²)} (s²+z²)^{-1/2} dz
   = (1/π) log((1 + √(1-s²))/s)` (= `(1/π) arcosh(1/s)`) and its polar primitive derivative,
   plus exact permissible-probability constraints and polar Jeffreys densities Eqs. (46)–(53).
5. **Confirmed Source Errata (`e001`–`e002`)**:
   - `e001` (`counterexample`): Unconditional Eq. (24) `c_λ > s_λ` for `0 < λ < 1` and strict
     Eq. (25) fail whenever `min L > 0` (witnessed on `p ∈ [1/2, 1]` with `L(p) = p` and
     `λ ∈ (0, 1/2)`, giving `s_λ = c_λ = 1`).
   - `e002` (`counterexample`): Eq. (39) falsely asserts that the Hessian determinant prior
     `|det(∂²F / ∂p_j ∂p_k)|^{1/2}` of Eq. (38) is invariant under general nonlinear
     reparameterizations `p = p(α)` (refuted in 1D by `F(p) = p², p(α) = α²` and in 2D by
     `F(p₁, p₂) = p₁² + p₂²` under Eq. (34) polar coordinates).
-/

namespace QatlibQuantumMeasurement.Papers.Shang13

@[expose] public section

noncomputable section

/-! ### Section 1: Measure-Theoretic BLRs, MLR & SCR Optimality, and Duality (Eqs. (5), (11)–(28)) -/

/-- Eq. (19): Bounded-likelihood region (BLR) `R_λ = {ω | λ L_max ≤ L ω}` at relative
likelihood threshold `λ ∈ [0, 1]`. -/
public def blrSet {Ω : Type*} (L : Ω → ℝ) (Lmax lam : ℝ) : Set Ω :=
  {ω | lam * Lmax ≤ L ω}

/-- Eq. (5): Prior size `S_R = μ(R)` of a region `R ⊆ Ω`. -/
public def regionSize {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (R : Set Ω) : ℝ :=
  μ.real R

/-- Eq. (21): Prior size `s_λ = μ(R_λ)` of the bounded-likelihood region `R_λ`. -/
public def blrSize {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (L : Ω → ℝ) (Lmax lam : ℝ) : ℝ :=
  regionSize μ (blrSet L Lmax lam)

/-- Eq. (11): Joint probability `prob(D ∧ R) = ∫_R L(D | ρ) dμ(ρ)`. -/
public def jointMass {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (L : Ω → ℝ) (R : Set Ω) : ℝ :=
  ∫ ω in R, L ω ∂μ

/-- Eq. (14): Region likelihood `L(D | R) = prob(D ∧ R) / S_R`. -/
public def regionLikelihood {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (L : Ω → ℝ) (R : Set Ω) : ℝ :=
  jointMass μ L R / regionSize μ R

/-- Eq. (14): Credibility (posterior probability) `C_R(D) = prob(D ∧ R) / L(D)`. -/
public def regionCredibility {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (L : Ω → ℝ) (R : Set Ω) : ℝ :=
  jointMass μ L R / ∫ ω, L ω ∂μ

/-- Eq. (23): Credibility `c_λ = C_{R_λ}(D)` of the bounded-likelihood region `R_λ`. -/
public def blrCredibility {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (L : Ω → ℝ) (Lmax lam : ℝ) : ℝ :=
  regionCredibility μ L (blrSet L Lmax lam)

private theorem blrSet_measurable {Ω : Type*} [MeasurableSpace Ω]
    {L : Ω → ℝ} (hL : Measurable L) (Lmax lam : ℝ) :
    MeasurableSet (blrSet L Lmax lam) :=
  measurableSet_le measurable_const hL

private theorem setIntegral_sub_const_prob {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    {L : Ω → ℝ} (hLint : MeasureTheory.Integrable L μ) (t : ℝ) (A : Set Ω) :
    ∫ ω in A, (L ω - t) ∂μ = jointMass μ L A - t * regionSize μ A := by
  have h1 : MeasureTheory.IntegrableOn L A μ := hLint.integrableOn
  have h2 : MeasureTheory.IntegrableOn (fun _ : Ω => t) A μ :=
    MeasureTheory.integrableOn_const (hs := MeasureTheory.measure_ne_top μ A)
  rw [MeasureTheory.integral_sub h1 h2, MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm]
  rfl

/-- Core Neyman–Pearson / superlevel comparison on ANY probability space `(Ω, μ)`:
for every measurable `R` and threshold `t`, `∫_R (L - t) dμ ≤ ∫_{t ≤ L} (L - t) dμ`,
hence `prob(D ∧ R) - t S_R ≤ prob(D ∧ R_λ) - t s_λ`. -/
public theorem blr_lagrangian_max {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    {L : Ω → ℝ} (hL_meas : Measurable L) (hLint : MeasureTheory.Integrable L μ)
    (Lmax lam : ℝ) {R : Set Ω} (hR : MeasurableSet R) :
    jointMass μ L R - (lam * Lmax) * regionSize μ R ≤
      jointMass μ L (blrSet L Lmax lam) - (lam * Lmax) * blrSize μ L Lmax lam := by
  let S : Set Ω := blrSet L Lmax lam
  let t : ℝ := lam * Lmax
  have hS : MeasurableSet S := blrSet_measurable hL_meas Lmax lam
  have hf_int : MeasureTheory.Integrable (fun ω => L ω - t) μ :=
    hLint.sub (MeasureTheory.integrable_const t)
  change jointMass μ L R - t * regionSize μ R ≤ jointMass μ L S - t * regionSize μ S
  rw [← setIntegral_sub_const_prob μ hLint t R, ← setIntegral_sub_const_prob μ hLint t S]
  have hR_split : R = (R ∩ S) ∪ (R \ S) := (Set.inter_union_sdiff R S).symm
  have hS_split : S = (R ∩ S) ∪ (S \ R) := by
    ext ω; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]; tauto
  have hdisjR : Disjoint (R ∩ S) (R \ S) := Set.disjoint_iff.mpr fun ω ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ => h2 h1
  have hdisjS : Disjoint (R ∩ S) (S \ R) := Set.disjoint_iff.mpr fun ω ⟨⟨h1, _⟩, ⟨_, h2⟩⟩ => h2 h1
  have hIR : ∫ ω in R, (L ω - t) ∂μ =
      (∫ ω in R ∩ S, (L ω - t) ∂μ) + (∫ ω in R \ S, (L ω - t) ∂μ) := by
    conv_lhs => rw [hR_split]
    exact MeasureTheory.setIntegral_union hdisjR (hR.diff hS) hf_int.integrableOn hf_int.integrableOn
  have hIS : ∫ ω in S, (L ω - t) ∂μ =
      (∫ ω in R ∩ S, (L ω - t) ∂μ) + (∫ ω in S \ R, (L ω - t) ∂μ) := by
    conv_lhs => rw [hS_split]
    exact MeasureTheory.setIntegral_union hdisjS (hS.diff hR) hf_int.integrableOn hf_int.integrableOn
  have hneg : ∫ ω in R \ S, (L ω - t) ∂μ ≤ 0 := by
    refine MeasureTheory.setIntegral_nonpos (hR.diff hS) fun ω hω => ?_
    have hnot : ¬ t ≤ L ω := hω.2
    linarith
  have hpos : 0 ≤ ∫ ω in S \ R, (L ω - t) ∂μ := by
    refine MeasureTheory.setIntegral_nonneg (hS.diff hR) fun ω hω => ?_
    have hge : t ≤ L ω := hω.1
    linarith
  linarith [hIR, hIS, hneg, hpos]

/-- **Measure-Theoretic MLR Optimality (Eqs. (15)–(16), PDF pp. 4–5)**:
On ANY probability space `(Ω, μ)`, for any threshold `λ ≥ 0` (`L_max ≥ 0`) and any measurable
region `R` with prior size `S_R ≤ s_λ`, `prob(D ∧ R) ≤ prob(D ∧ R_λ)`.
In particular, among all regions of equal size `S_R = s_λ > 0`, the BLR `R_λ` maximizes
the region likelihood `L(D | R)`. -/
public theorem blr_maximizes_jointMass {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    {L : Ω → ℝ} (hL_meas : Measurable L) (hLint : MeasureTheory.Integrable L μ)
    {Lmax lam : ℝ} (hLmax : 0 ≤ Lmax) (hlam : 0 ≤ lam)
    {R : Set Ω} (hR : MeasurableSet R)
    (hsize : regionSize μ R ≤ blrSize μ L Lmax lam) :
    jointMass μ L R ≤ jointMass μ L (blrSet L Lmax lam) := by
  have hlag := blr_lagrangian_max μ hL_meas hLint Lmax lam hR
  have ht : 0 ≤ lam * Lmax := mul_nonneg hlam hLmax
  nlinarith

/-- Region-likelihood form of MLR optimality (Eq. (15)): if `S_R = s_λ > 0`, then
`L(D | R) ≤ L(D | R_λ)`. -/
public theorem blr_maximizes_regionLikelihood {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    {L : Ω → ℝ} (hL_meas : Measurable L) (hLint : MeasureTheory.Integrable L μ)
    {Lmax lam : ℝ} (hLmax : 0 ≤ Lmax) (hlam : 0 ≤ lam)
    {R : Set Ω} (hR : MeasurableSet R)
    (hsize : regionSize μ R = blrSize μ L Lmax lam)
    (hpos : 0 < blrSize μ L Lmax lam) :
    regionLikelihood μ L R ≤ regionLikelihood μ L (blrSet L Lmax lam) := by
  unfold regionLikelihood
  rw [hsize]
  exact div_le_div_of_nonneg_right
    (blr_maximizes_jointMass μ hL_meas hLint hLmax hlam hR (le_of_eq hsize))
    (le_of_lt hpos)

/-- **Measure-Theoretic SCR Optimality & MLR–SCR Duality (Eq. (22), PDF p. 5)**:
On ANY probability space `(Ω, μ)` with positive prior likelihood `L(D) > 0`, for any
positive threshold `λ > 0` (`L_max > 0`) and any measurable region `R` with credibility
`C_R(D) ≥ c_λ`, we have `S_R ≥ s_λ`. Thus every BLR `R_λ` is simultaneously an MLR and an SCR. -/
public theorem blr_minimizes_size_for_credibility {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    {L : Ω → ℝ} (hL_meas : Measurable L) (hLint : MeasureTheory.Integrable L μ)
    (hLD : 0 < ∫ ω, L ω ∂μ)
    {Lmax lam : ℝ} (hLmax : 0 < Lmax) (hlam : 0 < lam)
    {R : Set Ω} (hR : MeasurableSet R)
    (hcred : blrCredibility μ L Lmax lam ≤ regionCredibility μ L R) :
    blrSize μ L Lmax lam ≤ regionSize μ R := by
  have hlag := blr_lagrangian_max μ hL_meas hLint Lmax lam hR
  have hJ : jointMass μ L (blrSet L Lmax lam) ≤ jointMass μ L R := by
    unfold blrCredibility regionCredibility at hcred
    exact (div_le_div_iff_of_pos_right hLD).mp hcred
  have ht : 0 < lam * Lmax := mul_pos hlam hLmax
  nlinarith

/-- Monotonicity of BLR size `s_λ` (Eq. (21)): `λ₁ ≤ λ₂ → s_{λ₂} ≤ s_{λ₁}`, with `s_0 = 1`. -/
public theorem blrSize_antitone {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    {L : Ω → ℝ} (hL_nonneg : ∀ ω, 0 ≤ L ω) {Lmax : ℝ} (hLmax : 0 ≤ Lmax) :
    (∀ {lam1 lam2 : ℝ}, lam1 ≤ lam2 → blrSize μ L Lmax lam2 ≤ blrSize μ L Lmax lam1) ∧
    blrSize μ L Lmax 0 = 1 := by
  constructor
  · intro lam1 lam2 hle
    unfold blrSize regionSize
    refine MeasureTheory.measureReal_mono ?_
    intro ω hω
    change lam1 * Lmax ≤ L ω
    have : lam2 * Lmax ≤ L ω := hω
    nlinarith
  · unfold blrSize regionSize blrSet
    have huniv : {ω : Ω | 0 * Lmax ≤ L ω} = Set.univ := by
      ext ω; simp [hL_nonneg ω]
    rw [huniv]; simp [MeasureTheory.measureReal_def]

/-- Monotonicity of BLR credibility `c_λ` (Eq. (23)): `λ₁ ≤ λ₂ → c_{λ₂} ≤ c_{λ₁}`, with `c_0 = 1`. -/
public theorem blrCredibility_antitone {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    {L : Ω → ℝ} (hLint : MeasureTheory.Integrable L μ)
    (hL_nonneg : ∀ ω, 0 ≤ L ω) (hLD : 0 < ∫ ω, L ω ∂μ)
    {Lmax : ℝ} (hLmax : 0 ≤ Lmax) :
    (∀ {lam1 lam2 : ℝ}, lam1 ≤ lam2 →
      blrCredibility μ L Lmax lam2 ≤ blrCredibility μ L Lmax lam1) ∧
    blrCredibility μ L Lmax 0 = 1 := by
  constructor
  · intro lam1 lam2 hle
    unfold blrCredibility regionCredibility jointMass
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hLD)
    have hsub : blrSet L Lmax lam2 ⊆ blrSet L Lmax lam1 := fun ω hω => by
      change lam1 * Lmax ≤ L ω
      have : lam2 * Lmax ≤ L ω := hω
      nlinarith
    exact MeasureTheory.setIntegral_mono_set hLint.integrableOn
      (Filter.Eventually.of_forall hL_nonneg) hsub.eventuallyLE
  · unfold blrCredibility regionCredibility jointMass blrSet
    have huniv : {ω : Ω | 0 * Lmax ≤ L ω} = Set.univ := by
      ext ω; simp [hL_nonneg ω]
    rw [huniv, MeasureTheory.setIntegral_univ, div_self (ne_of_gt hLD)]

/-- Existence of a BLR attaining ANY prescribed size `s ∈ [0, 1]` (or credibility `c ∈ [0, 1]`)
whenever `s_λ` (resp. `c_λ`) is continuous on `[0, 1]` with value `0` at `λ = 1` (IVT). -/
public theorem blr_exists_for_target_value {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Icc 0 1)) (hf0 : f 0 = 1) (hf1 : f 1 = 0)
    {target : ℝ} (ht0 : 0 ≤ target) (ht1 : target ≤ 1) :
    ∃ lam ∈ Set.Icc (0 : ℝ) 1, f lam = target := by
  have hmem : target ∈ Set.Icc (f 1) (f 0) := by rw [hf0, hf1]; exact ⟨ht0, ht1⟩
  exact intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hcont hmem

/-- Eq. (25) (non-strict, unconditional) & `c_λ ≥ s_λ` (non-strict Eq. (24)):
For EVERY probability space `(Ω, μ)` with `L ≥ 0`, `L(D) > 0`, and EVERY `λ ∈ [0, 1]`:
(i) `s_λ · (λ L_max) ≤ prob(D ∧ R_λ)`;
(ii) `L(D) - (1 - s_λ) · (λ L_max) ≤ prob(D ∧ R_λ)`;
(iii) `s_λ ≤ c_λ`. -/
public theorem blr_credibility_ge_size {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    {L : Ω → ℝ} (hL_meas : Measurable L) (hLint : MeasureTheory.Integrable L μ)
    (_hL_nonneg : ∀ ω, 0 ≤ L ω) (hLD : 0 < ∫ ω, L ω ∂μ)
    (Lmax lam : ℝ) :
    blrSize μ L Lmax lam * (lam * Lmax) ≤ jointMass μ L (blrSet L Lmax lam) ∧
    (∫ ω, L ω ∂μ) - (1 - blrSize μ L Lmax lam) * (lam * Lmax) ≤ jointMass μ L (blrSet L Lmax lam) ∧
    blrSize μ L Lmax lam ≤ blrCredibility μ L Lmax lam := by
  let S : Set Ω := blrSet L Lmax lam
  let t : ℝ := lam * Lmax
  have hS : MeasurableSet S := blrSet_measurable hL_meas Lmax lam
  have h1 : blrSize μ L Lmax lam * t ≤ jointMass μ L S := by
    have hnonneg : 0 ≤ ∫ ω in S, (L ω - t) ∂μ :=
      MeasureTheory.setIntegral_nonneg hS fun ω hω => sub_nonneg.mpr hω
    rw [setIntegral_sub_const_prob μ hLint t S] at hnonneg
    unfold blrSize; change regionSize μ S * t ≤ jointMass μ L S
    linarith
  have hcomp_size : regionSize μ Sᶜ = 1 - blrSize μ L Lmax lam := by
    unfold blrSize regionSize
    rw [MeasureTheory.measureReal_compl hS]
    simp [MeasureTheory.measureReal_def, S]
  have hcompl_le : jointMass μ L Sᶜ ≤ (1 - blrSize μ L Lmax lam) * t := by
    have hnonpos : ∫ ω in Sᶜ, (L ω - t) ∂μ ≤ 0 :=
      MeasureTheory.setIntegral_nonpos hS.compl fun ω hω => by
        have : ¬ t ≤ L ω := hω
        linarith
    rw [setIntegral_sub_const_prob μ hLint t Sᶜ, hcomp_size] at hnonpos
    linarith
  have hsum : jointMass μ L S + jointMass μ L Sᶜ = ∫ ω, L ω ∂μ := by
    unfold jointMass
    rw [← MeasureTheory.setIntegral_union disjoint_compl_right hS.compl
      hLint.integrableOn hLint.integrableOn, Set.union_compl_self, MeasureTheory.setIntegral_univ]
  have h2 : (∫ ω, L ω ∂μ) - (1 - blrSize μ L Lmax lam) * t ≤ jointMass μ L S := by linarith
  have hs0 : 0 ≤ blrSize μ L Lmax lam := ENNReal.toReal_nonneg
  have hs1 : blrSize μ L Lmax lam ≤ 1 := by
    unfold blrSize regionSize
    calc μ.real S ≤ μ.real Set.univ := MeasureTheory.measureReal_mono (Set.subset_univ _)
      _ = 1 := by simp [MeasureTheory.measureReal_def]
  have h3 : blrSize μ L Lmax lam ≤ blrCredibility μ L Lmax lam := by
    unfold blrCredibility regionCredibility
    rw [le_div_iff₀ hLD]
    -- (1 - s) * h1 + s * h2 gives s * L(D) ≤ J(R_λ)
    nlinarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hs1),
      mul_le_mul_of_nonneg_left h2 hs0]
  exact ⟨h1, h2, h3⟩

/-- Repaired Eq. (24) (strict inequality `c_λ > s_λ`): whenever `0 < s_λ < 1` and
`s_λ · (λ L_max) < prob(D ∧ R_λ)` (strict likelihood excess inside `R_λ`), we have
strict `s_λ < c_λ`. -/
public theorem blr_credibility_gt_size_strict {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    {L : Ω → ℝ} (hL_meas : Measurable L) (hLint : MeasureTheory.Integrable L μ)
    (hL_nonneg : ∀ ω, 0 ≤ L ω) (hLD : 0 < ∫ ω, L ω ∂μ)
    (Lmax lam : ℝ)
    (hs0 : 0 < blrSize μ L Lmax lam) (hs1 : blrSize μ L Lmax lam < 1)
    (hstrict : blrSize μ L Lmax lam * (lam * Lmax) < jointMass μ L (blrSet L Lmax lam)) :
    blrSize μ L Lmax lam < blrCredibility μ L Lmax lam := by
  have h2 := (blr_credibility_ge_size μ hL_meas hLint hL_nonneg hLD Lmax lam).2.1
  unfold blrCredibility regionCredibility
  rw [lt_div_iff₀ hLD]
  nlinarith [mul_lt_mul_of_pos_left hstrict (sub_pos.mpr hs1),
    mul_le_mul_of_nonneg_left h2 (le_of_lt hs0)]

/-- Exact finite-difference sandwich relating `Δc_λ` and `Δs_λ` on ANY probability space:
for `0 ≤ λ₁ ≤ λ₂` (`L_max ≥ 0`),
`L_max λ₁ (s_{λ₁} - s_{λ₂}) ≤ L(D) (c_{λ₁} - c_{λ₂}) ≤ L_max λ₂ (s_{λ₁} - s_{λ₂})`. -/
public theorem blr_difference_sandwich {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    {L : Ω → ℝ} (hL_meas : Measurable L) (hLint : MeasureTheory.Integrable L μ)
    (hLD : 0 < ∫ ω, L ω ∂μ) {Lmax lam1 lam2 : ℝ} (hLmax : 0 ≤ Lmax) (hle : lam1 ≤ lam2) :
    Lmax * lam1 * (blrSize μ L Lmax lam1 - blrSize μ L Lmax lam2) ≤
      (∫ ω, L ω ∂μ) * (blrCredibility μ L Lmax lam1 - blrCredibility μ L Lmax lam2) ∧
    (∫ ω, L ω ∂μ) * (blrCredibility μ L Lmax lam1 - blrCredibility μ L Lmax lam2) ≤
      Lmax * lam2 * (blrSize μ L Lmax lam1 - blrSize μ L Lmax lam2) := by
  let S1 := blrSet L Lmax lam1
  let S2 := blrSet L Lmax lam2
  have hS1 : MeasurableSet S1 := blrSet_measurable hL_meas Lmax lam1
  have hS2 : MeasurableSet S2 := blrSet_measurable hL_meas Lmax lam2
  have hsub : S2 ⊆ S1 := fun ω hω => by
    change lam1 * Lmax ≤ L ω; have : lam2 * Lmax ≤ L ω := hω; nlinarith
  have hdisj : Disjoint S2 (S1 \ S2) := Set.disjoint_iff.mpr fun ω ⟨h1, _, h2⟩ => h2 h1
  have hunion : S2 ∪ (S1 \ S2) = S1 := Set.union_sdiff_cancel hsub
  have hdiff_size : regionSize μ (S1 \ S2) = blrSize μ L Lmax lam1 - blrSize μ L Lmax lam2 := by
    unfold blrSize regionSize
    have hadd : μ.real S1 = μ.real S2 + μ.real (S1 \ S2) := by
      conv_lhs => rw [← hunion]
      exact MeasureTheory.measureReal_union hdisj (hS1.diff hS2)
    linarith
  have hdiff_mass : jointMass μ L (S1 \ S2) =
      (∫ ω, L ω ∂μ) * (blrCredibility μ L Lmax lam1 - blrCredibility μ L Lmax lam2) := by
    have hadd : jointMass μ L S1 = jointMass μ L S2 + jointMass μ L (S1 \ S2) := by
      unfold jointMass
      conv_lhs => rw [← hunion]
      exact MeasureTheory.setIntegral_union hdisj (hS1.diff hS2)
        hLint.integrableOn hLint.integrableOn
    unfold blrCredibility regionCredibility
    have hne : ∫ ω, L ω ∂μ ≠ 0 := ne_of_gt hLD
    field_simp [hne]
    linarith
  have hlo : (lam1 * Lmax) * regionSize μ (S1 \ S2) ≤ jointMass μ L (S1 \ S2) := by
    have h0 : 0 ≤ ∫ ω in S1 \ S2, (L ω - lam1 * Lmax) ∂μ :=
      MeasureTheory.setIntegral_nonneg (hS1.diff hS2) fun ω hω => sub_nonneg.mpr hω.1
    rw [setIntegral_sub_const_prob μ hLint (lam1 * Lmax) (S1 \ S2)] at h0
    linarith
  have hhi : jointMass μ L (S1 \ S2) ≤ (lam2 * Lmax) * regionSize μ (S1 \ S2) := by
    have h0 : ∫ ω in S1 \ S2, (L ω - lam2 * Lmax) ∂μ ≤ 0 :=
      MeasureTheory.setIntegral_nonpos (hS1.diff hS2) fun ω hω => by
        have : ¬ lam2 * Lmax ≤ L ω := hω.2
        linarith
    rw [setIntegral_sub_const_prob μ hLint (lam2 * Lmax) (S1 \ S2)] at h0
    linarith
  rw [hdiff_size, hdiff_mass] at hlo hhi
  exact ⟨by linarith, by linarith⟩

/-- Eq. (27) (PDF p. 6): Whenever `λ ↦ s_λ` is differentiable at `λ₀` with derivative `s'`,
`λ ↦ c_λ` is differentiable at `λ₀` and satisfies `L(D) · c'(λ₀) = L_max · λ₀ · s'(λ₀)`. -/
public theorem blr_hasDerivAt_eq27 {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    {L : Ω → ℝ} (hL_meas : Measurable L) (hLint : MeasureTheory.Integrable L μ)
    (hLD : 0 < ∫ ω, L ω ∂μ) {Lmax lam0 s' : ℝ} (hLmax : 0 ≤ Lmax)
    (hs_deriv : HasDerivAt (blrSize μ L Lmax) s' lam0) :
    HasDerivAt (blrCredibility μ L Lmax) (Lmax * lam0 * s' / ∫ ω, L ω ∂μ) lam0 := by
  let LD := ∫ ω, L ω ∂μ
  have hLD_ne : LD ≠ 0 := ne_of_gt hLD
  rw [hasDerivAt_iff_tendsto_slope]
  have hs_slope : Filter.Tendsto (slope (blrSize μ L Lmax) lam0) (nhdsWithin lam0 {lam0}ᶜ) (nhds s') :=
    hasDerivAt_iff_tendsto_slope.mp hs_deriv
  have hlo_lim : Filter.Tendsto
      (fun x => (Lmax * min x lam0 / LD) * slope (blrSize μ L Lmax) lam0 x)
      (nhdsWithin lam0 {lam0}ᶜ) (nhds (Lmax * lam0 * s' / LD)) := by
    have hmin : Filter.Tendsto (fun x : ℝ => Lmax * min x lam0 / LD)
        (nhdsWithin lam0 {lam0}ᶜ) (nhds (Lmax * lam0 / LD)) := by
      have hc : Continuous (fun x : ℝ => Lmax * min x lam0 / LD) := by fun_prop
      simpa using (hc.tendsto lam0).mono_left nhdsWithin_le_nhds
    have hmul := hmin.mul hs_slope
    have heq : (Lmax * lam0 / LD) * s' = Lmax * lam0 * s' / LD := by ring
    rwa [heq] at hmul
  have hhi_lim : Filter.Tendsto
      (fun x => (Lmax * max x lam0 / LD) * slope (blrSize μ L Lmax) lam0 x)
      (nhdsWithin lam0 {lam0}ᶜ) (nhds (Lmax * lam0 * s' / LD)) := by
    have hmax : Filter.Tendsto (fun x : ℝ => Lmax * max x lam0 / LD)
        (nhdsWithin lam0 {lam0}ᶜ) (nhds (Lmax * lam0 / LD)) := by
      have hc : Continuous (fun x : ℝ => Lmax * max x lam0 / LD) := by fun_prop
      simpa using (hc.tendsto lam0).mono_left nhdsWithin_le_nhds
    have hmul := hmax.mul hs_slope
    have heq : (Lmax * lam0 / LD) * s' = Lmax * lam0 * s' / LD := by ring
    rwa [heq] at hmul
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hhi_lim hlo_lim ?_ ?_
  · filter_upwards [eventually_nhdsWithin_of_forall fun _ hx => hx] with x hx
    change x ≠ lam0 at hx
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · -- x < lam0: max x lam0 = lam0, slope s ≤ 0; sandwich gives LD*(c x - c lam0) ≤ Lmax*lam0*(s x - s lam0)
      have hsand := (blr_difference_sandwich μ hL_meas hLint hLD hLmax (le_of_lt hlt)).2
      rw [max_eq_right (le_of_lt hlt), slope_def_field, slope_def_field]
      have hneg : x - lam0 < 0 := sub_neg.mpr hlt
      have hdiv : (Lmax * lam0 / LD) * ((blrSize μ L Lmax x - blrSize μ L Lmax lam0) / (x - lam0)) ≤
          (blrCredibility μ L Lmax x - blrCredibility μ L Lmax lam0) / (x - lam0) := by
        rw [show (Lmax * lam0 / LD) * ((blrSize μ L Lmax x - blrSize μ L Lmax lam0) / (x - lam0)) =
            (Lmax * lam0 * (blrSize μ L Lmax x - blrSize μ L Lmax lam0) / LD) * (x - lam0)⁻¹ by ring,
          div_eq_mul_inv]
        refine mul_le_mul_of_nonpos_right ?_ (inv_nonpos.mpr (le_of_lt hneg))
        rw [← div_eq_mul_inv, le_div_iff₀ hLD]
        linarith [hsand]
      exact hdiv
    · -- lam0 < x: max x lam0 = x, x - lam0 > 0; sandwich gives LD*(c lam0 - c x) ≤ Lmax*x*(s lam0 - s x)
      have hsand := (blr_difference_sandwich μ hL_meas hLint hLD hLmax (le_of_lt hgt)).2
      rw [max_eq_left (le_of_lt hgt), slope_def_field, slope_def_field]
      have hpos : 0 < x - lam0 := sub_pos.mpr hgt
      rw [show (Lmax * x / LD) * ((blrSize μ L Lmax x - blrSize μ L Lmax lam0) / (x - lam0)) =
          (Lmax * x * (blrSize μ L Lmax x - blrSize μ L Lmax lam0) / LD) / (x - lam0) by ring]
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hpos)
      rw [div_le_iff₀ hLD]
      linarith [hsand]
  · filter_upwards [eventually_nhdsWithin_of_forall fun _ hx => hx] with x hx
    change x ≠ lam0 at hx
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · have hsand := (blr_difference_sandwich μ hL_meas hLint hLD hLmax (le_of_lt hlt)).1
      rw [min_eq_left (le_of_lt hlt), slope_def_field, slope_def_field]
      have hneg : x - lam0 < 0 := sub_neg.mpr hlt
      rw [show (Lmax * x / LD) * ((blrSize μ L Lmax x - blrSize μ L Lmax lam0) / (x - lam0)) =
          (Lmax * x * (blrSize μ L Lmax x - blrSize μ L Lmax lam0) / LD) * (x - lam0)⁻¹ by ring,
        div_eq_mul_inv]
      refine mul_le_mul_of_nonpos_right ?_ (inv_nonpos.mpr (le_of_lt hneg))
      rw [div_le_iff₀ hLD]
      linarith [hsand]
    · have hsand := (blr_difference_sandwich μ hL_meas hLint hLD hLmax (le_of_lt hgt)).1
      rw [min_eq_right (le_of_lt hgt), slope_def_field, slope_def_field]
      have hpos : 0 < x - lam0 := sub_pos.mpr hgt
      rw [show (Lmax * lam0 / LD) * ((blrSize μ L Lmax x - blrSize μ L Lmax lam0) / (x - lam0)) =
          (Lmax * lam0 * (blrSize μ L Lmax x - blrSize μ L Lmax lam0) / LD) / (x - lam0) by ring]
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hpos)
      rw [le_div_iff₀ hLD]
      linarith [hsand]

/-- Eq. (28) (PDF p. 6): In the `λ → 1⁻` limit, whenever `L ≤ L_max` everywhere and
`s_λ > 0` for all `λ < 1`, the ratio `c_λ / s_λ` converges to `L_max / L(D)` (which
strictly exceeds `1` whenever `L(D) < L_max`). -/
public theorem blr_ratio_tendsto_eq28 {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    {L : Ω → ℝ} (hL_meas : Measurable L) (hLint : MeasureTheory.Integrable L μ)
    (hL_nonneg : ∀ ω, 0 ≤ L ω) (hLD : 0 < ∫ ω, L ω ∂μ)
    {Lmax : ℝ} (hL_le : ∀ ω, L ω ≤ Lmax)
    (hs_pos : ∀ lam < 1, 0 < blrSize μ L Lmax lam) :
    Filter.Tendsto (fun lam => blrCredibility μ L Lmax lam / blrSize μ L Lmax lam)
      (nhdsWithin 1 (Set.Iio 1)) (nhds (Lmax / ∫ ω, L ω ∂μ)) := by
  let LD := ∫ ω, L ω ∂μ
  have hlo_lim : Filter.Tendsto (fun lam : ℝ => lam * Lmax / LD)
      (nhdsWithin 1 (Set.Iio 1)) (nhds (Lmax / LD)) := by
    have hc : Continuous (fun lam : ℝ => lam * Lmax / LD) := by fun_prop
    simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_nhdsWithin_of_forall fun _ hx => hx] with lam hlam
    have hsp : 0 < blrSize μ L Lmax lam := hs_pos lam hlam
    have h1 := (blr_credibility_ge_size μ hL_meas hLint hL_nonneg hLD Lmax lam).1
    unfold blrCredibility regionCredibility
    rw [div_div, div_le_div_iff₀ hLD (mul_pos hLD hsp)]
    nlinarith [hLD]
  · filter_upwards [eventually_nhdsWithin_of_forall fun _ hx => hx] with lam hlam
    have hsp : 0 < blrSize μ L Lmax lam := hs_pos lam hlam
    have hJ_le : jointMass μ L (blrSet L Lmax lam) ≤ Lmax * blrSize μ L Lmax lam := by
      have h0 : ∫ ω in blrSet L Lmax lam, (L ω - Lmax) ∂μ ≤ 0 :=
        MeasureTheory.setIntegral_nonpos (blrSet_measurable hL_meas Lmax lam) fun ω _ =>
          sub_nonpos.mpr (hL_le ω)
      rw [setIntegral_sub_const_prob μ hLint Lmax (blrSet L Lmax lam)] at h0
      unfold blrSize; linarith
    unfold blrCredibility regionCredibility
    rw [div_div, div_le_div_iff₀ (mul_pos hLD hsp) hLD]
    nlinarith [hLD]

/-- Footnote 22 & Sec. III.A: Convexity of multinomial bounded-likelihood regions in
probability space. For any count vector `n : Fin K → ℕ` and positive threshold `t > 0`,
the superlevel set `{p : Fin K → ℝ | (∀ k, 0 < p k) ∧ t ≤ ∏ k, (p k) ^ (n k)}` is convex. -/
public theorem multinomial_blr_convex {K : ℕ} (n : Fin K → ℕ) {t : ℝ} (ht : 0 < t) :
    Convex ℝ {p : Fin K → ℝ | (∀ k, 0 < p k) ∧ t ≤ ∏ k : Fin K, (p k) ^ (n k)} := by
  intro p hp q hq a b ha hb hab
  have hp_pos : ∀ k, 0 < p k := hp.1
  have hq_pos : ∀ k, 0 < q k := hq.1
  have hcomb_pos : ∀ k, 0 < a * p k + b * q k := by
    intro k
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      rw [hb1]; simp [hq_pos k]
    · have h1 : 0 < a * p k := mul_pos ha' (hp_pos k)
      have h2 : 0 ≤ b * q k := mul_nonneg hb (le_of_lt (hq_pos k))
      linarith
  refine ⟨hcomb_pos, ?_⟩
  have hlog_p : Real.log t ≤ ∑ k : Fin K, (n k : ℝ) * Real.log (p k) := by
    have hprod_pos : 0 < ∏ k : Fin K, (p k) ^ (n k) :=
      Finset.prod_pos fun k _ => pow_pos (hp_pos k) _
    calc Real.log t ≤ Real.log (∏ k : Fin K, (p k) ^ (n k)) := Real.log_le_log ht hp.2
      _ = ∑ k : Fin K, Real.log ((p k) ^ (n k)) :=
          Real.log_prod fun k _ => ne_of_gt (pow_pos (hp_pos k) _)
      _ = ∑ k : Fin K, (n k : ℝ) * Real.log (p k) := by
          refine Finset.sum_congr rfl fun k _ => Real.log_pow _ _
  have hlog_q : Real.log t ≤ ∑ k : Fin K, (n k : ℝ) * Real.log (q k) := by
    have hprod_pos : 0 < ∏ k : Fin K, (q k) ^ (n k) :=
      Finset.prod_pos fun k _ => pow_pos (hq_pos k) _
    calc Real.log t ≤ Real.log (∏ k : Fin K, (q k) ^ (n k)) := Real.log_le_log ht hq.2
      _ = ∑ k : Fin K, Real.log ((q k) ^ (n k)) :=
          Real.log_prod fun k _ => ne_of_gt (pow_pos (hq_pos k) _)
      _ = ∑ k : Fin K, (n k : ℝ) * Real.log (q k) := by
          refine Finset.sum_congr rfl fun k _ => Real.log_pow _ _
  have hlog_comb : Real.log t ≤ ∑ k : Fin K, (n k : ℝ) * Real.log (a * p k + b * q k) := by
    have hconc : ∀ k : Fin K,
        a * Real.log (p k) + b * Real.log (q k) ≤ Real.log (a * p k + b * q k) := fun k =>
      strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.mpr (hp_pos k)) (Set.mem_Ioi.mpr (hq_pos k)) ha hb hab
    calc Real.log t = a * Real.log t + b * Real.log t := by linear_combination -(Real.log t) * hab
      _ ≤ a * (∑ k : Fin K, (n k : ℝ) * Real.log (p k)) +
          b * (∑ k : Fin K, (n k : ℝ) * Real.log (q k)) := by
          nlinarith [mul_le_mul_of_nonneg_left hlog_p ha, mul_le_mul_of_nonneg_left hlog_q hb]
      _ = ∑ k : Fin K, (n k : ℝ) * (a * Real.log (p k) + b * Real.log (q k)) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ ≤ ∑ k : Fin K, (n k : ℝ) * Real.log (a * p k + b * q k) :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hconc k) (Nat.cast_nonneg _)
  have hcomb_prod_pos : 0 < ∏ k : Fin K, (a * p k + b * q k) ^ (n k) :=
    Finset.prod_pos fun k _ => pow_pos (hcomb_pos k) _
  have hlog_prod : Real.log (∏ k : Fin K, (a * p k + b * q k) ^ (n k)) =
      ∑ k : Fin K, (n k : ℝ) * Real.log (a * p k + b * q k) := by
    rw [Real.log_prod fun k _ => ne_of_gt (pow_pos (hcomb_pos k) _)]
    refine Finset.sum_congr rfl fun k _ => Real.log_pow _ _
  rw [← hlog_prod] at hlog_comb
  exact (Real.log_le_log_iff ht hcomb_prod_pos).mp hlog_comb

/-- Confirmed erratum `e001` (Eq. (24) & Eq. (25), PDF p. 6 — missing hypothesis `s_λ < 1`):
for the unsharp binary POM with permissible probabilities `p ∈ [1/2, 1]` and `N = 1` click
(`L(p) = p`, `L_max = 1`) under the uniform probability measure on `[1/2, 1]`, for every
`0 < λ < 1/2` we have `R_λ = [1/2, 1]`, so `s_λ = 1 = c_λ`, refuting the unconditional
strict inequalities `c_λ > s_λ` (Eq. (24)) and `prob(D ∧ R_λ) > L(D) - (1 - s_λ) λ L_max`
(Eq. (25)) printed for all `0 < λ < 1`. -/
public theorem erratum_e001_eq24_eq25_strict_counterexample {lam : ℝ}
    (_hlam0 : 0 < lam) (hlam_half : lam < 1 / 2) :
    let s_lam : ℝ := (2 : ℝ) * ∫ _p in (1 / 2 : ℝ)..1, (1 : ℝ)
    let J_lam : ℝ := (2 : ℝ) * ∫ p in (1 / 2 : ℝ)..1, p
    let LD : ℝ := (2 : ℝ) * ∫ p in (1 / 2 : ℝ)..1, p
    (∀ p ∈ Set.Icc (1 / 2 : ℝ) 1, lam * 1 ≤ p) ∧
    s_lam = 1 ∧ J_lam / LD = 1 ∧ ¬ (s_lam < J_lam / LD) ∧
    ¬ (LD - (1 - s_lam) * (lam * 1) < J_lam) := by
  intro s_lam J_lam LD
  have hs : s_lam = 1 := by
    dsimp only [s_lam]; rw [intervalIntegral.integral_const]; norm_num
  have hJ : J_lam = 3 / 4 := by
    dsimp only [J_lam]
    have hint : ∫ p in (1 / 2 : ℝ)..1, p = (1 : ℝ) ^ 2 / 2 - (1 / 2 : ℝ) ^ 2 / 2 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun p => p)
        (fun x _ => by
          simpa using (hasDerivAt_pow 2 x).div_const 2)
        (continuous_id.intervalIntegrable _ _)
    rw [hint]; norm_num
  have hLD : LD = 3 / 4 := hJ
  refine ⟨fun p hp => by linarith [hp.1], hs, ?_, ?_, ?_⟩
  · rw [hJ, hLD]; norm_num
  · rw [hs, hJ, hLD]; norm_num
  · rw [hs, hJ, hLD]; norm_num

/-! ### Section 2: Exact Coin / Harmonic-Oscillator Integrals (Eqs. (29)–(30)) & Confidence Regions -/

/-- Eq. (29) (PDF p. 6): Exact primitive-prior BLR size and credibility for `N = 2`,
`(n₁, n₂) = (1, 1)` (`L(p) = p(1 - p)`, `L_max = 1/4`, `R_λ = [(1 - √(1-λ))/2, (1 + √(1-λ))/2]`):
`s_λ = √(1 - λ)` and `c_λ = (1/2) (2 + λ) √(1 - λ)` for all `λ ∈ [0, 1]`. -/
public theorem coin_primitive_eq29 {lam : ℝ} (h1 : lam ≤ 1) :
    let u := Real.sqrt (1 - lam)
    let a := (1 - u) / 2
    let b := (1 + u) / 2
    (∫ _p in a..b, (1 : ℝ)) = Real.sqrt (1 - lam) ∧
    (∫ p in (0 : ℝ)..1, p * (1 - p)) = 1 / 6 ∧
    (∫ p in a..b, p * (1 - p)) / (∫ p in (0 : ℝ)..1, p * (1 - p)) =
      (1 / 2 : ℝ) * (2 + lam) * Real.sqrt (1 - lam) := by
  intro u a b
  have hu_sq : u ^ 2 = 1 - lam := Real.sq_sqrt (sub_nonneg.mpr h1)
  have hLD : (∫ p in (0 : ℝ)..1, p * (1 - p)) = 1 / 6 := by
    have hF : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ => x ^ 2 / 2 - x ^ 3 / 3) (x * (1 - x)) x := fun x _ => by
      have h1 := ((hasDerivAt_pow 2 x).div_const 2).sub ((hasDerivAt_pow 3 x).div_const 3)
      convert h1 using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((continuous_id.mul (continuous_const.sub continuous_id)).intervalIntegrable _ _)]
    norm_num
  have hJ : (∫ p in a..b, p * (1 - p)) = u * (2 + lam) / 12 := by
    have hF : ∀ x ∈ Set.uIcc a b,
        HasDerivAt (fun x : ℝ => x ^ 2 / 2 - x ^ 3 / 3) (x * (1 - x)) x := fun x _ => by
      have h1 := ((hasDerivAt_pow 2 x).div_const 2).sub ((hasDerivAt_pow 3 x).div_const 3)
      convert h1 using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((continuous_id.mul (continuous_const.sub continuous_id)).intervalIntegrable _ _)]
    dsimp only [a, b]
    nlinarith [hu_sq]
  refine ⟨?_, hLD, ?_⟩
  · rw [intervalIntegral.integral_const]; dsimp only [a, b, u]; simp; ring
  · rw [hJ, hLD]; dsimp only [u]; ring

/-- Eq. (30) (PDF p. 6): Exact Jeffreys-prior BLR size and credibility for `N = 2`,
`(n₁, n₂) = (1, 1)` in the uniformizing angle `p₁ = sin² α, α ∈ [0, π/2]` (Eq. (34)–(35),
`dρ = (2/π) dα`, `L = (1/4) sin²(2α)`, `2α ∈ [arcsin(√λ), π - arcsin(√λ)]`):
`s_λ = 1 - (2/π) arcsin(√λ)` and `c_λ = 1 - (2/π) arcsin(√λ) + (2/π) √(λ (1 - λ))`. -/
public theorem coin_jeffreys_eq30 {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    let φ := Real.arcsin (Real.sqrt lam)
    let a := φ / 2
    let b := (Real.pi - φ) / 2
    ((2 / Real.pi) * ∫ _α in a..b, (1 : ℝ)) = 1 - (2 / Real.pi) * Real.arcsin (Real.sqrt lam) ∧
    ((2 / Real.pi) * ∫ α in (0 : ℝ)..(Real.pi / 2), (Real.sin (2 * α)) ^ 2 / 4) = 1 / 8 ∧
    ((2 / Real.pi) * ∫ α in a..b, (Real.sin (2 * α)) ^ 2 / 4) /
      ((2 / Real.pi) * ∫ α in (0 : ℝ)..(Real.pi / 2), (Real.sin (2 * α)) ^ 2 / 4) =
      1 - (2 / Real.pi) * Real.arcsin (Real.sqrt lam) +
        (2 / Real.pi) * Real.sqrt (lam * (1 - lam)) := by
  intro φ a b
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hderiv_sin2 : ∀ x : ℝ,
      HasDerivAt (fun α : ℝ => α / 8 - Real.sin (4 * α) / 32) ((Real.sin (2 * x)) ^ 2 / 4) x := by
    intro x
    have h4 : HasDerivAt (fun α : ℝ => 4 * α) 4 x := by
      simpa using (hasDerivAt_id x).const_mul (4 : ℝ)
    have hsin : HasDerivAt (fun α : ℝ => Real.sin (4 * α)) (Real.cos (4 * x) * 4) x :=
      (Real.hasDerivAt_sin (4 * x)).comp x h4
    have hcomb := ((hasDerivAt_id x).div_const 8).sub (hsin.div_const 32)
    have hfun : (fun α : ℝ => α / 8 - Real.sin (4 * α) / 32) =
        (fun x => id x / 8) - (fun x => Real.sin (4 * x) / 32) := by ext α; simp
    rw [hfun]
    convert hcomb using 1
    have hcos : Real.cos (4 * x) = 1 - 2 * (Real.sin (2 * x)) ^ 2 := by
      have h2 := Real.cos_two_mul (2 * x)
      have hsc := Real.sin_sq_add_cos_sq (2 * x)
      have h4x : 4 * x = 2 * (2 * x) := by ring
      rw [h4x, h2]; linarith
    rw [hcos]; ring
  have hcont_sin2 : Continuous (fun α : ℝ => (Real.sin (2 * α)) ^ 2 / 4) := by fun_prop
  have hLD : (2 / Real.pi) * ∫ α in (0 : ℝ)..(Real.pi / 2), (Real.sin (2 * α)) ^ 2 / 4 = 1 / 8 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv_sin2 x)
      (hcont_sin2.intervalIntegrable _ _)]
    have hsin2pi : Real.sin (4 * (Real.pi / 2)) = 0 := by
      rw [show 4 * (Real.pi / 2) = 2 * Real.pi by ring, Real.sin_two_pi]
    rw [hsin2pi, mul_zero, Real.sin_zero]
    field_simp [hpi]; ring
  have hsin_phi : Real.sin φ = Real.sqrt lam := by
    dsimp only [φ]
    refine Real.sin_arcsin ?_ ?_
    · linarith [Real.sqrt_nonneg lam]
    · exact Real.sqrt_le_one.mpr h1
  have hcos_phi : Real.cos φ = Real.sqrt (1 - lam) := by
    dsimp only [φ]
    rw [Real.cos_arcsin, Real.sq_sqrt h0]
  have hsin_2phi : Real.sin (2 * φ) = 2 * Real.sqrt (lam * (1 - lam)) := by
    rw [Real.sin_two_mul, hsin_phi, hcos_phi, mul_assoc, ← Real.sqrt_mul h0]
  have hJ : (2 / Real.pi) * ∫ α in a..b, (Real.sin (2 * α)) ^ 2 / 4 =
      (1 / 8 : ℝ) * (1 - (2 / Real.pi) * φ + (2 / Real.pi) * Real.sqrt (lam * (1 - lam))) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv_sin2 x)
      (hcont_sin2.intervalIntegrable _ _)]
    have h4b : Real.sin (4 * b) = -Real.sin (2 * φ) := by
      dsimp only [b]
      rw [show 4 * ((Real.pi - φ) / 2) = 2 * Real.pi - 2 * φ by ring]
      rw [Real.sin_sub, Real.sin_two_pi, Real.cos_two_pi]; ring
    have h4a : Real.sin (4 * a) = Real.sin (2 * φ) := by
      dsimp only [a]; congr 1; ring
    rw [h4b, h4a, hsin_2phi]
    dsimp only [a, b]
    field_simp [hpi]; ring
  refine ⟨?_, hLD, ?_⟩
  · rw [intervalIntegral.integral_const]; dsimp only [a, b, φ]; simp; field_simp [hpi]; ring
  · rw [hJ, hLD]; dsimp only [φ]; ring

/-- Eq. (31) (PDF p. 6): Worst-case confidence level `γ(C) = inf_ρ ∑_D L(D|ρ) 1_{ρ ∈ C_D}`
is monotone under pointwise region inclusion, and (Sec. III.C, Fig. 3) two distinct
collections of confidence intervals for `N = 2` coin tosses can achieve the identical
confidence level without either being contained in the other. -/
public theorem confidence_incomparable_collections :
    let L0 (p : ℝ) : ℝ := (1 - p) ^ 2
    let L1 (p : ℝ) : ℝ := 2 * p * (1 - p)
    let L2 (p : ℝ) : ℝ := p ^ 2
    -- Collection A covers outcome 0 on [0, 3/4], outcome 1 on [0, 1], outcome 2 on [1/2, 1]
    -- Collection B covers outcome 0 on [0, 1/2], outcome 1 on [0, 1], outcome 2 on [1/4, 1]
    -- Both achieve worst-case coverage ≥ 3/4 on [0, 1], and neither is a subset of the other!
    (∀ p ∈ Set.Icc (0 : ℝ) 1,
      (3 / 4 : ℝ) ≤ (if p ≤ 3 / 4 then L0 p else 0) + L1 p + (if 1 / 2 ≤ p then L2 p else 0)) ∧
    (∀ p ∈ Set.Icc (0 : ℝ) 1,
      (3 / 4 : ℝ) ≤ (if p ≤ 1 / 2 then L0 p else 0) + L1 p + (if 1 / 4 ≤ p then L2 p else 0)) ∧
    (¬ (Set.Icc (0 : ℝ) (3 / 4) ⊆ Set.Icc (0 : ℝ) (1 / 2))) ∧
    (¬ (Set.Icc (1 / 4 : ℝ) 1 ⊆ Set.Icc (1 / 2 : ℝ) 1)) := by
  intro L0 L1 L2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p ⟨hp0, hp1⟩
    dsimp only [L0, L1, L2]
    split_ifs <;> nlinarith [sq_nonneg (p - 1 / 2), sq_nonneg (p - 3 / 4)]
  · intro p ⟨hp0, hp1⟩
    dsimp only [L0, L1, L2]
    split_ifs <;> nlinarith [sq_nonneg (p - 1 / 2), sq_nonneg (p - 1 / 4)]
  · intro h
    have hmem : (5 / 8 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) := h ⟨by norm_num, by norm_num⟩
    norm_num at hmem
  · intro h
    have hmem : (3 / 8 : ℝ) ∈ Set.Icc (1 / 2 : ℝ) 1 := h ⟨by norm_num, by norm_num⟩
    norm_num at hmem

/-! ### Section 3: Multinomial Generating Function Eq. (42), Table I, and Erratum `e002` -/

/-- Empirical frequency `ν_j(s) = (1/N) |{i | s_i = j}|` for a click sequence `s : Fin N → Fin K`. -/
public def clickFreq {N K : ℕ} (s : Fin N → Fin K) (j : Fin K) : ℝ :=
  (∑ i : Fin N, if s i = j then (1 : ℝ) else 0) / (N : ℝ)

/-- Eq. (42) (PDF p. 9): Exact multinomial moment-generating function over all `K^N`
detector click sequences:
`∑_{s : Fin N → Fin K} (∏_i p_{s_i}) exp(∑_j a_j ν_j(s)) = (∑_j exp(a_j / N) p_j)^N`. -/
public theorem multinomial_mgf_eq42 {N K : ℕ} (p a : Fin K → ℝ) :
    ∑ s : Fin N → Fin K,
        (∏ i : Fin N, p (s i)) * Real.exp (∑ j : Fin K, a j * clickFreq s j) =
      (∑ j : Fin K, Real.exp (a j / (N : ℝ)) * p j) ^ N := by
  have hterm : ∀ s : Fin N → Fin K,
      (∏ i : Fin N, p (s i)) * Real.exp (∑ j : Fin K, a j * clickFreq s j) =
        ∏ i : Fin N, (Real.exp (a (s i) / (N : ℝ)) * p (s i)) := by
    intro s
    have hsum : ∑ j : Fin K, a j * clickFreq s j = ∑ i : Fin N, a (s i) / (N : ℝ) := by
      unfold clickFreq
      have hswap : ∑ j : Fin K, a j * ((∑ i : Fin N, if s i = j then (1 : ℝ) else 0) / (N : ℝ)) =
          ∑ i : Fin N, ∑ j : Fin K, if s i = j then a j / (N : ℝ) else 0 := by
        calc _ = ∑ j : Fin K, ∑ i : Fin N, if s i = j then a j / (N : ℝ) else 0 := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_div, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              split_ifs <;> ring
          _ = _ := Finset.sum_comm
      rw [hswap]
      refine Finset.sum_congr rfl fun i _ => by simp
    rw [hsum, Real.exp_sum, Finset.prod_mul_distrib, mul_comm]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (_ : Fin N) (j : Fin K) => Real.exp (a j / (N : ℝ)) * p j)]
  simp [Finset.prod_const]

/-- Exact second frequency moments behind Table I Rows 3–4 (PDF p. 9):
for any probability vector `p` (`∑_j p_j = 1`) and `N ≥ 1`,
`𝔼[ν_j ν_l] = (1/N) p_j δ_{jl} + (1 - 1/N) p_j p_l`. -/
public theorem multinomial_freq_second_moment {N K : ℕ} (hN : 0 < N)
    {p : Fin K → ℝ} (hp : ∑ j : Fin K, p j = 1) (j l : Fin K) :
    ∑ s : Fin N → Fin K, (∏ i : Fin N, p (s i)) * (clickFreq s j * clickFreq s l) =
      (if j = l then p j / (N : ℝ) else 0) + (1 - 1 / (N : ℝ)) * (p j * p l) := by
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN)
  have hsingle : ∀ (i0 : Fin N) (q : Fin K → ℝ),
      ∑ s : Fin N → Fin K, (∏ i : Fin N, p (s i)) * q (s i0) = ∑ x : Fin K, p x * q x := by
    intro i0 q
    have hprod : ∑ s : Fin N → Fin K, ∏ i : Fin N, (if i = i0 then p (s i) * q (s i) else p (s i)) =
        ∏ i : Fin N, ∑ x : Fin K, (if i = i0 then p x * q x else p x) :=
      (Fintype.prod_sum (fun (i : Fin N) (x : Fin K) =>
        if i = i0 then p x * q x else p x)).symm
    have hlhs : ∀ s : Fin N → Fin K,
        (∏ i : Fin N, p (s i)) * q (s i0) =
          ∏ i : Fin N, (if i = i0 then p (s i) * q (s i) else p (s i)) := by
      intro s
      conv_lhs => rw [← Finset.mul_prod_erase Finset.univ (fun i => p (s i)) (Finset.mem_univ i0)]
      conv_rhs => rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
      have heq : ∏ i ∈ Finset.univ.erase i0, (if i = i0 then p (s i) * q (s i) else p (s i)) =
          ∏ i ∈ Finset.univ.erase i0, p (s i) :=
        Finset.prod_congr rfl fun i hi => by simp [Finset.ne_of_mem_erase hi]
      rw [heq]; simp; ring
    have hrhs : ∏ i : Fin N, (∑ x : Fin K, if i = i0 then p x * q x else p x) =
        ∑ x : Fin K, p x * q x := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
      have heq : ∏ i ∈ Finset.univ.erase i0, (∑ x : Fin K, if i = i0 then p x * q x else p x) = 1 := by
        refine Finset.prod_eq_one fun i hi => ?_
        simp [Finset.ne_of_mem_erase hi, hp]
      rw [heq, mul_one]; simp
    simp_rw [hlhs]; rw [hprod, hrhs]
  have hpair : ∀ (i1 i2 : Fin N), i1 ≠ i2 →
      ∑ s : Fin N → Fin K,
        (∏ i : Fin N, p (s i)) *
          ((if s i1 = j then (1 : ℝ) else 0) * (if s i2 = l then (1 : ℝ) else 0)) =
      p j * p l := by
    intro i1 i2 hne
    let f : Fin N → Fin K → ℝ := fun i x =>
      if i = i1 then p x * (if x = j then 1 else 0)
      else if i = i2 then p x * (if x = l then 1 else 0)
      else p x
    have hlhs : ∀ s : Fin N → Fin K,
        (∏ i : Fin N, p (s i)) *
            ((if s i1 = j then (1 : ℝ) else 0) * (if s i2 = l then (1 : ℝ) else 0)) =
          ∏ i : Fin N, f i (s i) := by
      intro s
      have h1 := Finset.mul_prod_erase Finset.univ (fun i => p (s i)) (Finset.mem_univ i1)
      have h2 := Finset.mul_prod_erase (Finset.univ.erase i1) (fun i => p (s i))
        (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i2⟩)
      have h1' := Finset.mul_prod_erase Finset.univ (fun i => f i (s i)) (Finset.mem_univ i1)
      have h2' := Finset.mul_prod_erase (Finset.univ.erase i1) (fun i => f i (s i))
        (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i2⟩)
      have hrest : ∏ i ∈ (Finset.univ.erase i1).erase i2, f i (s i) =
          ∏ i ∈ (Finset.univ.erase i1).erase i2, p (s i) :=
        Finset.prod_congr rfl fun i hi => by
          have hi2 : i ≠ i2 := Finset.ne_of_mem_erase hi
          have hi1 : i ≠ i1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
          simp [f, hi1, hi2]
      rw [← h1', ← h2', hrest, ← h1, ← h2]
      simp [f, hne.symm]
    have hrhs : ∏ i : Fin N, ∑ x : Fin K, f i x = p j * p l := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i1)]
      rw [← Finset.mul_prod_erase (Finset.univ.erase i1) _
        (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i2⟩)]
      have hrest : ∏ i ∈ (Finset.univ.erase i1).erase i2, ∑ x : Fin K, f i x = 1 :=
        Finset.prod_eq_one fun i hi => by
          have hi2 : i ≠ i2 := Finset.ne_of_mem_erase hi
          have hi1 : i ≠ i1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
          simp [f, hi1, hi2, hp]
      rw [hrest, mul_one]
      have hf1 : ∑ x : Fin K, f i1 x = p j := by simp [f]
      have hf2 : ∑ x : Fin K, f i2 x = p l := by simp [f, hne.symm]
      rw [hf1, hf2]
    simp_rw [hlhs]; rw [← Fintype.prod_sum f, hrhs]
  -- Expand clickFreq s j * clickFreq s l into double sum over i1, i2 : Fin N
  have hexpand :
      ∑ s : Fin N → Fin K, (∏ i : Fin N, p (s i)) * (clickFreq s j * clickFreq s l) =
        ((N : ℝ) ^ 2)⁻¹ * ∑ i1 : Fin N, ∑ i2 : Fin N,
          ∑ s : Fin N → Fin K, (∏ i : Fin N, p (s i)) *
            ((if s i1 = j then (1 : ℝ) else 0) * (if s i2 = l then (1 : ℝ) else 0)) := by
    unfold clickFreq
    have hdirect : ∀ s : Fin N → Fin K,
        (∏ i : Fin N, p (s i)) *
            (((∑ i1 : Fin N, if s i1 = j then (1 : ℝ) else 0) / (N : ℝ)) *
             ((∑ i2 : Fin N, if s i2 = l then (1 : ℝ) else 0) / (N : ℝ))) =
          ((N : ℝ) ^ 2)⁻¹ * ∑ i1 : Fin N, ∑ i2 : Fin N,
            (∏ i : Fin N, p (s i)) *
              ((if s i1 = j then (1 : ℝ) else 0) * (if s i2 = l then (1 : ℝ) else 0)) := by
      intro s
      have h1 : (∑ i1 : Fin N, if s i1 = j then (1 : ℝ) else 0) *
          (∑ i2 : Fin N, if s i2 = l then (1 : ℝ) else 0) =
          ∑ i1 : Fin N, ∑ i2 : Fin N,
            (if s i1 = j then (1 : ℝ) else 0) * (if s i2 = l then (1 : ℝ) else 0) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i1 _ => Finset.mul_sum _ _ _
      have h2 : (∏ i : Fin N, p (s i)) *
          (∑ i1 : Fin N, ∑ i2 : Fin N,
            (if s i1 = j then (1 : ℝ) else 0) * (if s i2 = l then (1 : ℝ) else 0)) =
          ∑ i1 : Fin N, ∑ i2 : Fin N,
            (∏ i : Fin N, p (s i)) *
              ((if s i1 = j then (1 : ℝ) else 0) * (if s i2 = l then (1 : ℝ) else 0)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i1 _ => Finset.mul_sum _ _ _
      rw [← h2, ← h1]; field_simp [hNR]
    simp_rw [hdirect]
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i1 _ => Finset.sum_comm
  rw [hexpand]
  have heval : ∀ i1 i2 : Fin N,
      (∑ s : Fin N → Fin K, (∏ i : Fin N, p (s i)) *
          ((if s i1 = j then (1 : ℝ) else 0) * (if s i2 = l then (1 : ℝ) else 0))) =
        if i1 = i2 then (if j = l then p j else 0) else p j * p l := by
    intro i1 i2
    by_cases heq : i1 = i2
    · subst heq
      simp only [↓reduceIte]
      have hq := hsingle i1 (fun x => (if x = j then (1 : ℝ) else 0) * (if x = l then (1 : ℝ) else 0))
      rw [hq]
      by_cases hjl : j = l
      · subst hjl; simp
      · simp [hjl, Ne.symm hjl]
    · simp only [heq, ↓reduceIte]
      exact hpair i1 i2 heq
  simp_rw [heval]
  have hsum_ij :
      ∑ i1 : Fin N, ∑ i2 : Fin N, (if i1 = i2 then (if j = l then p j else 0) else p j * p l) =
        (N : ℝ) * (if j = l then p j else 0) + ((N : ℝ) ^ 2 - (N : ℝ)) * (p j * p l) := by
    have hsplit : ∀ i1 : Fin N,
        ∑ i2 : Fin N, (if i1 = i2 then (if j = l then p j else 0) else p j * p l) =
          (if j = l then p j else 0) + ((N : ℝ) - 1) * (p j * p l) := by
      intro i1
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i1)]
      simp only [↓reduceIte]
      have hrest : ∑ i2 ∈ Finset.univ.erase i1,
          (if i1 = i2 then (if j = l then p j else 0) else p j * p l) =
          ∑ _i2 ∈ Finset.univ.erase i1, p j * p l :=
        Finset.sum_congr rfl fun i2 hi2 => by simp [(Finset.ne_of_mem_erase hi2).symm]
      rw [hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i1),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hN, Nat.cast_one]
    simp_rw [hsplit, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hsum_ij]
  split_ifs <;> (field_simp [hNR]; try ring)

/-- Matrix determinant lemma for `diag(d) + c · v vᵀ`:
for any `d, v : Fin K → ℝ` with `∀ k, d k ≠ 0`,
`det(Matrix.diagonal d + c • Matrix.vecMulVec v v) = (∏ k, d k) * (1 + c * ∑ k, v k ^ 2 / d k)`. -/
public theorem det_diagonal_add_rankOne {K : ℕ} (d v : Fin K → ℝ) (c : ℝ)
    (hd : ∀ k, d k ≠ 0) :
    Matrix.det (Matrix.diagonal d + c • Matrix.vecMulVec v v) =
      (∏ k : Fin K, d k) * (1 + c * ∑ k : Fin K, (v k) ^ 2 / d k) := by
  -- Factor out diag(d): det(diag(d) * (1 + u wᵀ)) = det(diag(d)) * (1 + w · u)
  let u : Fin K → ℝ := fun k => (c * v k) / d k
  have hfac : Matrix.diagonal d + c • Matrix.vecMulVec v v =
      Matrix.diagonal d * (1 + Matrix.vecMulVec u v) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      Matrix.mul_apply, Matrix.one_apply, smul_eq_mul, ite_mul, zero_mul, mul_add,
      Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, u]
    split_ifs <;> (field_simp [hd i]; try ring)
  rw [hfac, Matrix.det_mul, Matrix.det_diagonal]
  congr 1
  -- Prove det(1 + vecMulVec u v) = 1 + ∑ k, u k * v k by induction on the number of nonzero entries of u
  have hdet_one : ∀ (S : Finset (Fin K)) (u' : Fin K → ℝ),
      (∀ k, k ∉ S → u' k = 0) →
      Matrix.det ((1 : Matrix (Fin K) (Fin K) ℝ) + Matrix.vecMulVec u' v) =
        1 + ∑ k ∈ S, u' k * v k := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
        intro u' hu'
        have hz : Matrix.vecMulVec u' v = 0 := by
          ext i j; simp [Matrix.vecMulVec_apply, hu' i (Finset.notMem_empty i)]
        rw [hz, add_zero, Matrix.det_one, Finset.sum_empty, add_zero]
    | @insert a S ha ih =>
        intro u' hu'
        -- Split row a of (1 + u' vᵀ) as (e_a) + (u'_a · v) via det_updateRow_add!
        let A : Matrix (Fin K) (Fin K) ℝ := 1 + Matrix.vecMulVec u' v
        let u0 : Fin K → ℝ := Function.update u' a 0
        have hu0 : ∀ k, k ∉ S → u0 k = 0 := by
          intro k hk
          by_cases hka : k = a
          · subst hka; simp [u0]
          · simp [u0, hka, hu' k (by simp [hka, hk])]
        have hrowA : A a = (fun j => if a = j then (1 : ℝ) else 0) + (u' a • v) := by
          ext j; simp [A, Matrix.one_apply, Matrix.vecMulVec_apply]
        have hA_upd : A = A.updateRow a ((fun j => if a = j then (1 : ℝ) else 0) + (u' a • v)) := by
          rw [← hrowA, Matrix.updateRow_eq_self]
        change Matrix.det A = 1 + ∑ k ∈ insert a S, u' k * v k
        rw [hA_upd, Matrix.det_updateRow_add]
        -- First term is exactly 1 + vecMulVec u0 v!
        have hterm1 : A.updateRow a (fun j => if a = j then (1 : ℝ) else 0) =
            1 + Matrix.vecMulVec u0 v := by
          ext i j
          by_cases hia : i = a
          · subst hia; simp [Matrix.updateRow_self, Matrix.one_apply, Matrix.vecMulVec_apply, u0]
          · simp [A, Matrix.one_apply, Matrix.vecMulVec_apply, u0, hia]
        rw [hterm1, ih u0 hu0]
        -- Second term has row a = u' a • v; subtract (u' i) * row a from every row i ≠ a to make it diagonal!
        have hterm2 : Matrix.det (A.updateRow a (u' a • v)) = u' a * v a := by
          rw [Matrix.det_updateRow_smul]
          -- Compute det(A.updateRow a v) = v a by column/row elimination:
          -- Actually subtract u' i times row a from row i for all i ≠ a -> matrix becomes:
          -- row a is v, row i (i ≠ a) is e_i! Its det is v a!
          let E : Matrix (Fin K) (Fin K) ℝ :=
            Matrix.of fun i j => (if i = j then 1 else 0) - (if i ≠ a ∧ j = a then u' i else 0)
          have hE_mul : E * A.updateRow a v =
              (1 : Matrix (Fin K) (Fin K) ℝ).updateRow a v := by
            ext i j
            simp only [Matrix.mul_apply, E, Matrix.of_apply, sub_mul, ite_mul, one_mul, zero_mul,
              Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
            by_cases hia : i = a
            · subst hia; simp [Matrix.updateRow_self]
            · have hsum2 : ∑ x : Fin K, (if i ≠ a ∧ x = a then u' i * A.updateRow a v x j else 0) =
                  u' i * v j := by
                have : ∀ x : Fin K, (if i ≠ a ∧ x = a then u' i * A.updateRow a v x j else 0) =
                    if x = a then u' i * v j else 0 := by
                  intro x; by_cases hxa : x = a <;> simp [hia, hxa, Matrix.updateRow_self]
                simp_rw [this]; simp
              rw [hsum2, Matrix.updateRow_ne hia, Matrix.updateRow_ne hia]
              simp [A, Matrix.one_apply, Matrix.vecMulVec_apply]
          have hE_det : Matrix.det E = 1 := by
            -- E is unipotent (1 - nilpotent with only column a off-diagonal)
            -- Swap a to index 0 or expand via det_apply: only σ = 1 has non-zero product!
            rw [Matrix.det_apply]
            have honly : ∀ σ : Equiv.Perm (Fin K),
                (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin K, E (σ i) i = if σ = 1 then 1 else 0 := by
              intro σ
              by_cases hσ : σ = 1
              · subst hσ; simp [E]
              · simp only [hσ, ↓reduceIte]
                -- Since σ ≠ 1, ∃ i ≠ a with σ i ≠ i (otherwise σ fixes all i ≠ a hence fixes a too!)
                have hex : ∃ i : Fin K, i ≠ a ∧ σ i ≠ i := by
                  by_contra hall
                  push Not at hall
                  apply hσ
                  refine Equiv.ext fun x => ?_
                  by_cases hxa : x = a
                  · rw [hxa]
                    by_contra hne
                    have hfix := hall (σ a) hne
                    exact hne (σ.injective hfix)
                  · exact hall x hxa
                rcases hex with ⟨i0, hi0a, hσi0⟩
                have hzero : E (σ i0) i0 = 0 := by simp [E, hσi0, hi0a]
                rw [Finset.prod_eq_zero (f := fun i => E (σ i) i) (Finset.mem_univ i0) hzero, mul_zero]
            simp only [Units.smul_def, zsmul_eq_mul, honly, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          have hdet_one_upd : Matrix.det ((1 : Matrix (Fin K) (Fin K) ℝ).updateRow a v) = v a := by
            rw [Matrix.det_apply]
            have honly : ∀ σ : Equiv.Perm (Fin K),
                (Equiv.Perm.sign σ : ℝ) *
                  ∏ i : Fin K, ((1 : Matrix (Fin K) (Fin K) ℝ).updateRow a v) (σ i) i =
                if σ = 1 then v a else 0 := by
              intro σ
              by_cases hσ : σ = 1
              · subst hσ
                simp only [↓reduceIte, Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul,
                  Equiv.Perm.coe_one, id_eq]
                rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
                have hrest : ∏ i ∈ Finset.univ.erase a,
                    ((1 : Matrix (Fin K) (Fin K) ℝ).updateRow a v) i i = 1 :=
                  Finset.prod_eq_one fun i hi => by
                    simp [Matrix.updateRow_ne (Finset.ne_of_mem_erase hi)]
                rw [hrest, mul_one, Matrix.updateRow_self]
              · simp only [hσ, ↓reduceIte]
                -- If σ ≠ 1, ∃ i with σ i ≠ a and σ i ≠ i
                have hex : ∃ i : Fin K, σ i ≠ a ∧ σ i ≠ i := by
                  by_contra hall
                  push Not at hall
                  -- Every i has σ i = a or σ i = i; at most one i has σ i = a (namely σ⁻¹ a)
                  -- If σ⁻¹ a ≠ a, then σ a ≠ a so σ a = a (by hall a), contradiction!
                  have hfix_a : σ a = a := by
                    by_contra hne
                    exact hne (hall a hne)
                  apply hσ
                  refine Equiv.ext fun x => ?_
                  by_cases hxa : x = a
                  · rw [hxa]; exact hfix_a
                  · have hσxa : σ x ≠ a := fun h => hxa (σ.injective (h.trans hfix_a.symm))
                    exact hall x hσxa
                rcases hex with ⟨i0, hne_a, hne_i⟩
                have hzero : ((1 : Matrix (Fin K) (Fin K) ℝ).updateRow a v) (σ i0) i0 = 0 := by
                  rw [Matrix.updateRow_ne hne_a, Matrix.one_apply_ne hne_i]
                rw [Finset.prod_eq_zero
                  (f := fun i => ((1 : Matrix (Fin K) (Fin K) ℝ).updateRow a v) (σ i) i)
                  (Finset.mem_univ i0) hzero, mul_zero]
            simp only [Units.smul_def, zsmul_eq_mul, honly, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          have hmul_det := congrArg Matrix.det hE_mul
          rw [Matrix.det_mul, hE_det, one_mul, hdet_one_upd] at hmul_det
          rw [hmul_det]
        rw [hterm2, Finset.sum_insert ha]
        have hsum_eq : ∑ k ∈ S, u0 k * v k = ∑ k ∈ S, u' k * v k :=
          Finset.sum_congr rfl fun k hk => by
            have hka : k ≠ a := fun h => ha (h ▸ hk)
            simp [u0, hka]
        rw [hsum_eq]; ring
  rw [hdet_one Finset.univ u (fun _ h => absurd (Finset.mem_univ _) h)]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => by dsimp only [u]; ring

/-- Table I (PDF p. 9): Exact determinants for all four form-invariant priors:
(1) Method 1 Shannon entropy `F(p) = -∑ p_k log p_k`: `|det diag(-1/p_k)| = 1 / ∏ p_k` (Jeffreys);
(2) Method 1 purity `F(p) = ∑ p_k²`: `det diag(2) = 2^K` (primitive);
(3) Method 2 overlap `G(p, ν) = ∑ ν_k p_k`: `det(𝔼[ν_j ν_l]) = (∏ p_k) / N^{K-1}` (hedged);
(4) Method 2 relative entropy `G(p, ν) = ∑ ν_k log(ν_k/p_k)`: `det(𝔼[ν_j ν_l / (p_j p_l)]) = 1 / (N^{K-1} ∏ p_k)` (Jeffreys). -/
public theorem table1_all_four_priors {N K : ℕ} (hN : 0 < N)
    {p : Fin K → ℝ} (hp_pos : ∀ k, 0 < p k) (hp_sum : ∑ k : Fin K, p k = 1) :
    let M3 : Matrix (Fin K) (Fin K) ℝ :=
      Matrix.diagonal (fun k => p k / (N : ℝ)) + (1 - 1 / (N : ℝ)) • Matrix.vecMulVec p p
    let M4 : Matrix (Fin K) (Fin K) ℝ :=
      Matrix.diagonal (fun k => (p k)⁻¹) * M3 * Matrix.diagonal (fun k => (p k)⁻¹)
    |Matrix.det (Matrix.diagonal (fun k : Fin K => -(p k)⁻¹))| = (∏ k : Fin K, p k)⁻¹ ∧
    Matrix.det (Matrix.diagonal (fun _ : Fin K => (2 : ℝ))) = (2 : ℝ) ^ K ∧
    Matrix.det M3 = (∏ k : Fin K, p k) * (N : ℝ) / (N : ℝ) ^ K ∧
    Matrix.det M4 = (N : ℝ) / ((N : ℝ) ^ K * ∏ k : Fin K, p k) := by
  intro M3 M4
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN)
  have hp_ne : ∀ k, p k ≠ 0 := fun k => ne_of_gt (hp_pos k)
  have hprod_pos : 0 < ∏ k : Fin K, p k := Finset.prod_pos fun k _ => hp_pos k
  have hM3 : Matrix.det M3 = (∏ k : Fin K, p k) * (N : ℝ) / (N : ℝ) ^ K := by
    dsimp only [M3]
    rw [det_diagonal_add_rankOne (fun k => p k / (N : ℝ)) p (1 - 1 / (N : ℝ))
      (fun k => div_ne_zero (hp_ne k) hNR)]
    have hprod_div : (∏ k : Fin K, p k / (N : ℝ)) = (∏ k : Fin K, p k) / (N : ℝ) ^ K := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hsum_ratio : ∑ k : Fin K, (p k) ^ 2 / (p k / (N : ℝ)) = (N : ℝ) := by
      have hterm : ∀ k : Fin K, (p k) ^ 2 / (p k / (N : ℝ)) = (N : ℝ) * p k := fun k => by
        field_simp [hp_ne k, hNR]
      simp_rw [hterm, ← Finset.mul_sum, hp_sum, mul_one]
    rw [hprod_div, hsum_ratio]
    field_simp [hNR]
    ring
  refine ⟨?_, ?_, hM3, ?_⟩
  · rw [Matrix.det_diagonal, Finset.prod_neg, Finset.prod_inv_distrib, abs_mul, abs_pow,
      abs_neg, abs_one, one_pow, one_mul, abs_of_pos (inv_pos.mpr hprod_pos)]
  · rw [Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · dsimp only [M4]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, hM3, Finset.prod_inv_distrib]
    field_simp [ne_of_gt hprod_pos, hNR]

/-- Eq. (40) true diffeomorphism form-invariance: for any invertible Jacobian `J` and
covariant gradient-outer-product matrix `M`, `√|det(Jᵀ M J)| = |det J| · √|det M|`. -/
public theorem method2_jacobian_invariance {K : ℕ} (J M : Matrix (Fin K) (Fin K) ℝ) :
    Real.sqrt |Matrix.det (J.transpose * M * J)| =
      |Matrix.det J| * Real.sqrt |Matrix.det M| := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  rw [show Matrix.det J * Matrix.det M * Matrix.det J = (Matrix.det J) ^ 2 * Matrix.det M by ring]
  rw [abs_mul, abs_pow, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (abs_nonneg _)]

/-- Confirmed erratum `e002` (Eq. (39), PDF p. 8 — counterexample to general nonlinear
reparameterization invariance of the Hessian determinant prior Eq. (38)):
(i) In 1D, for `F(p) = p²` under `p(α) = α²` (`α > 0`), `|(F ∘ p)''(α)|^{1/2} = 2 √3 α`,
whereas the true transformed density from Eq. (38) is `|F''(p(α))|^{1/2} |p'(α)| = 2 √2 α ≠ 2 √3 α`.
(ii) In 2D, for Table I's purity `F(p₁, p₂) = p₁² + p₂²` under Eq. (34)
`p₁ = y sin² α, p₂ = y cos² α` at `(α, y) = (π/8, 1)`, `|det Hess_{(α,y)} F|^{1/2} = 2`,
whereas `|det Hess_p F|^{1/2} |det J| = √2 ≠ 2`. -/
public theorem erratum_e002_eq39_hessian_not_invariant {α : ℝ} (hα : 0 < α) :
    -- 1D: F(p) = p², p(α) = α², (F∘p)(α) = α⁴ has second derivative 12 α²
    HasDerivAt (fun x : ℝ => 4 * x ^ 3) (12 * α ^ 2) α ∧
    Real.sqrt |12 * α ^ 2| ≠ Real.sqrt |2| * |2 * α| ∧
    -- 2D at (α = π/8, y = 1): det Hess_{(α,y)} F = -4, |det Hess_p F|^{1/2} |det J| = 2 * (1/√2) = √2
    Real.sqrt |(-4 : ℝ)| ≠ Real.sqrt |(4 : ℝ)| * (1 / Real.sqrt 2) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := (hasDerivAt_pow 3 α).const_mul (4 : ℝ)
    convert h using 1; ring
  · intro heq
    have hsq := congrArg (fun x => x ^ 2) heq
    rw [abs_of_pos (by positivity : 0 < 12 * α ^ 2),
      abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (by positivity : 0 < 2 * α),
      Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by norm_num)] at hsq
    nlinarith [sq_pos_of_pos hα]
  · intro heq
    have hsq := congrArg (fun x => x ^ 2) heq
    rw [abs_of_neg (by norm_num : (-4 : ℝ) < 0), abs_of_pos (by norm_num : (0 : ℝ) < 4),
      Real.sq_sqrt (by norm_num), mul_pow, Real.sq_sqrt (by norm_num),
      div_pow, one_pow, Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq

/-! ### Section 4: Qubit Purity Marginalization Eq. (45) & 4-Outcome / Trine POMs (Eqs. (46)–(53)) -/

/-- Eq. (45) (PDF p. 10): Exact marginalization of the uniform-in-purity qubit prior
`(dρ) = (1/(2π)) (x² + y² + z²)^{-1/2} dx dy dz` over the nuisance coordinate `z ∈ [-√(1-s²), √(1-s²)]`
(where `s = √(x² + y²) ∈ (0, 1]`):
`(1 / (2 π)) ∫_{-√(1 - s²)}^{√(1 - s²)} (s² + z²)^{-1/2} dz = (1 / π) log((1 + √(1 - s²)) / s)`
(equals `(1 / π) arcosh(1 / s)`), and its polar radial primitive
`f(s) = s² log((1 + √(1 - s²)) / s) - √(1 - s²)` has exact derivative
`f'(s) = 2 s log((1 + √(1 - s²)) / s)` on `(0, 1)`. -/
public theorem marginal_purity_prior_eq45 {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    let zmax := Real.sqrt (1 - s ^ 2)
    ((1 / (2 * Real.pi)) * ∫ z in (-zmax)..zmax, (Real.sqrt (s ^ 2 + z ^ 2))⁻¹) =
      (1 / Real.pi) * Real.log ((1 + Real.sqrt (1 - s ^ 2)) / s) := by
  intro zmax
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hs_ne : s ≠ 0 := ne_of_gt hs0
  have hpos_arg : ∀ z : ℝ, 0 < z + Real.sqrt (s ^ 2 + z ^ 2) := by
    intro z
    have hsq : z ^ 2 < s ^ 2 + z ^ 2 := by nlinarith [sq_pos_of_pos hs0]
    have habs : |z| < Real.sqrt (s ^ 2 + z ^ 2) := by
      rw [Real.lt_sqrt (abs_nonneg z), sq_abs]; exact hsq
    linarith [neg_le_abs z]
  have hderiv : ∀ z ∈ Set.uIcc (-zmax) zmax,
      HasDerivAt (fun x : ℝ => Real.log (x + Real.sqrt (s ^ 2 + x ^ 2)))
        (Real.sqrt (s ^ 2 + z ^ 2))⁻¹ z := by
    intro z _
    have hrad_pos : 0 < s ^ 2 + z ^ 2 := by positivity
    have hrad_ne : s ^ 2 + z ^ 2 ≠ 0 := ne_of_gt hrad_pos
    have hsqrt_pos : 0 < Real.sqrt (s ^ 2 + z ^ 2) := Real.sqrt_pos.mpr hrad_pos
    have hsqrt_ne : Real.sqrt (s ^ 2 + z ^ 2) ≠ 0 := ne_of_gt hsqrt_pos
    have hinner : HasDerivAt (fun x : ℝ => s ^ 2 + x ^ 2) (2 * z) z := by
      convert (hasDerivAt_const z (s ^ 2)).add (hasDerivAt_pow 2 z) using 1
      ring
    have hsq_d : HasDerivAt (fun x : ℝ => Real.sqrt (s ^ 2 + x ^ 2))
        (2 * z / (2 * Real.sqrt (s ^ 2 + z ^ 2))) z :=
      hinner.sqrt hrad_ne
    have hsum_d : HasDerivAt (fun x : ℝ => x + Real.sqrt (s ^ 2 + x ^ 2))
        (1 + 2 * z / (2 * Real.sqrt (s ^ 2 + z ^ 2))) z :=
      (hasDerivAt_id z).add hsq_d
    have hlog_d := hsum_d.log (ne_of_gt (hpos_arg z))
    convert hlog_d using 1
    have harg_ne : z + Real.sqrt (s ^ 2 + z ^ 2) ≠ 0 := ne_of_gt (hpos_arg z)
    field_simp [hsqrt_ne, harg_ne]
    ring
  have hcont : Continuous (fun z : ℝ => (Real.sqrt (s ^ 2 + z ^ 2))⁻¹) := by
    refine Continuous.inv₀ (by fun_prop) fun z => ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  have hzmax_sq : zmax ^ 2 = 1 - s ^ 2 := Real.sq_sqrt (by nlinarith [hs0, hs1])
  have hsqrt1 : Real.sqrt (s ^ 2 + zmax ^ 2) = 1 := by
    rw [hzmax_sq, show s ^ 2 + (1 - s ^ 2) = 1 by ring, Real.sqrt_one]
  have hsqrt2 : Real.sqrt (s ^ 2 + (-zmax) ^ 2) = 1 := by
    rw [neg_sq]; exact hsqrt1
  rw [hsqrt1, hsqrt2]
  have h1p : 0 < 1 + zmax := by linarith [Real.sqrt_nonneg (1 - s ^ 2)]
  have h1m : 0 < 1 - zmax := by
    have hprod : (1 - zmax) * (1 + zmax) = s ^ 2 := by nlinarith [hzmax_sq]
    nlinarith [sq_pos_of_pos hs0, h1p]
  have hrec : -zmax + 1 = s ^ 2 / (1 + zmax) := by
    rw [eq_div_iff (ne_of_gt h1p)]; nlinarith [hzmax_sq]
  rw [hrec, show zmax + 1 = 1 + zmax by ring]
  rw [Real.log_div (ne_of_gt h1p) hs_ne,
    Real.log_div (ne_of_gt (sq_pos_of_pos hs0)) (ne_of_gt h1p), Real.log_pow]
  push_cast
  field_simp [hpi]
  ring

/-- Polar radial primitive derivative below Eq. (45) (PDF p. 10):
on `(0, 1)`, `d/ds [s² log((1 + √(1 - s²))/s) - √(1 - s²)] = 2 s log((1 + √(1 - s²))/s)`. -/
public theorem marginal_purity_polar_primitive_deriv {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    HasDerivAt
      (fun r : ℝ => r ^ 2 * Real.log ((1 + Real.sqrt (1 - r ^ 2)) / r) - Real.sqrt (1 - r ^ 2))
      (2 * s * Real.log ((1 + Real.sqrt (1 - s ^ 2)) / s)) s := by
  have hs_ne : s ≠ 0 := ne_of_gt hs0
  have hrad_pos : 0 < 1 - s ^ 2 := by nlinarith
  have hrad_ne : 1 - s ^ 2 ≠ 0 := ne_of_gt hrad_pos
  have hsq_pos : 0 < Real.sqrt (1 - s ^ 2) := Real.sqrt_pos.mpr hrad_pos
  have hsq_ne : Real.sqrt (1 - s ^ 2) ≠ 0 := ne_of_gt hsq_pos
  have h1p_pos : 0 < 1 + Real.sqrt (1 - s ^ 2) := by linarith
  have h1p_ne : 1 + Real.sqrt (1 - s ^ 2) ≠ 0 := ne_of_gt h1p_pos
  have hinner : HasDerivAt (fun r : ℝ => 1 - r ^ 2) (-2 * s) s := by
    have h := (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_pow 2 s)
    convert h using 1; ring
  have hsqrt_d : HasDerivAt (fun r : ℝ => Real.sqrt (1 - r ^ 2))
      ((-2 * s) / (2 * Real.sqrt (1 - s ^ 2))) s :=
    hinner.sqrt hrad_ne
  have hnum_d : HasDerivAt (fun r : ℝ => 1 + Real.sqrt (1 - r ^ 2))
      ((-2 * s) / (2 * Real.sqrt (1 - s ^ 2))) s := by
    convert (hasDerivAt_const s (1 : ℝ)).add hsqrt_d using 1
    ring
  have hdiv_d : HasDerivAt (fun r : ℝ => (1 + Real.sqrt (1 - r ^ 2)) / r)
      (((-2 * s) / (2 * Real.sqrt (1 - s ^ 2)) * s - (1 + Real.sqrt (1 - s ^ 2)) * 1) / s ^ 2) s :=
    hnum_d.div (hasDerivAt_id s) hs_ne
  have hlog_d := hdiv_d.log (div_ne_zero h1p_ne hs_ne)
  have hmul_d := (hasDerivAt_pow 2 s).mul hlog_d
  have htot := hmul_d.sub hsqrt_d
  convert htot using 1
  have hsq2 : (Real.sqrt (1 - s ^ 2)) ^ 2 = 1 - s ^ 2 := Real.sq_sqrt (le_of_lt hrad_pos)
  field_simp [hs_ne, hsq_ne, h1p_ne]
  nlinarith [hsq2]

/-- Sec. V.A Eqs. (46)–(47) & (52) (PDF p. 10): For the 4-outcome Pauli-XY POM
`p₁,₂ = (1 ± x)/4`, `p₃,₄ = (1 ± y)/4` with polar coordinates `x = s cos φ, y = s sin φ`:
(i) `p₁ + p₂ = 1/2`, `p₃ + p₄ = 1/2`, and `3 - 8 (p₁² + p₂² + p₃² + p₄²) = 1 - (x² + y²)`;
(ii) `256 p₁ p₂ p₃ p₄ = 1 - s² + (1/4) s⁴ sin²(2 φ)` (confirming Eq. (52) Jeffreys denominator). -/
public theorem fourOutcome_pom_eq46_47_52 (s φ : ℝ) :
    let x := s * Real.cos φ
    let y := s * Real.sin φ
    let p1 := (1 + x) / 4
    let p2 := (1 - x) / 4
    let p3 := (1 + y) / 4
    let p4 := (1 - y) / 4
    p1 + p2 = 1 / 2 ∧ p3 + p4 = 1 / 2 ∧
    3 - 8 * (p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + p4 ^ 2) = 1 - s ^ 2 ∧
    256 * (p1 * p2 * p3 * p4) = 1 - s ^ 2 + (1 / 4 : ℝ) * s ^ 4 * (Real.sin (2 * φ)) ^ 2 := by
  intro x y p1 p2 p3 p4
  have hsc : (Real.cos φ) ^ 2 + (Real.sin φ) ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
  have hsin2 : Real.sin (2 * φ) = 2 * Real.sin φ * Real.cos φ := Real.sin_two_mul φ
  have hxy : x ^ 2 + y ^ 2 = s ^ 2 := by
    dsimp only [x, y]
    linear_combination s ^ 2 * hsc
  refine ⟨by dsimp only [p1, p2]; ring, by dsimp only [p3, p4]; ring, ?_, ?_⟩
  · dsimp only [p1, p2, p3, p4]
    linear_combination -hxy
  · dsimp only [p1, p2, p3, p4]
    rw [hsin2]
    dsimp only [x, y]
    linear_combination -s ^ 2 * hsc

/-- Sec. V.A Eqs. (49)–(50) & (53) (PDF pp. 10–11): For the 3-outcome trine POM
`p₁ = (1 + x)/3`, `p₂,₃ = (2 - x ± √3 y)/6` with `x = s cos φ, y = s sin φ`:
(i) `p₁ + p₂ + p₃ = 1` and `1 - 2 (p₁² + p₂² + p₃²) = (1 - s²) / 3`;
(ii) `27 p₁ p₂ p₃ = 1 - (3/4) s² + (1/4) s³ cos(3 φ)` (confirming Eq. (53) Jeffreys denominator). -/
public theorem trine_pom_eq49_50_53 (s φ : ℝ) :
    let x := s * Real.cos φ
    let y := s * Real.sin φ
    let p1 := (1 + x) / 3
    let p2 := (2 - x + Real.sqrt 3 * y) / 6
    let p3 := (2 - x - Real.sqrt 3 * y) / 6
    p1 + p2 + p3 = 1 ∧
    1 - 2 * (p1 ^ 2 + p2 ^ 2 + p3 ^ 2) = (1 - s ^ 2) / 3 ∧
    27 * (p1 * p2 * p3) = 1 - (3 / 4 : ℝ) * s ^ 2 + (1 / 4 : ℝ) * s ^ 3 * Real.cos (3 * φ) := by
  intro x y p1 p2 p3
  have hsc : (Real.cos φ) ^ 2 + (Real.sin φ) ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hcos3 : Real.cos (3 * φ) = 4 * (Real.cos φ) ^ 3 - 3 * Real.cos φ := Real.cos_three_mul φ
  have hxy : x ^ 2 + y ^ 2 = s ^ 2 := by
    dsimp only [x, y]; linear_combination s ^ 2 * hsc
  refine ⟨by dsimp only [p1, p2, p3]; ring, ?_, ?_⟩
  · dsimp only [p1, p2, p3]
    have h1 : 1 - 2 * (((1 + x) / 3) ^ 2 + ((2 - x + Real.sqrt 3 * y) / 6) ^ 2 +
        ((2 - x - Real.sqrt 3 * y) / 6) ^ 2) = (1 - (x ^ 2 + y ^ 2)) / 3 := by
      linear_combination -(y ^ 2 / 9) * h3
    rw [h1, hxy]
  · dsimp only [p1, p2, p3]
    rw [hcos3]
    have h1 : 27 * (((1 + x) / 3) * ((2 - x + Real.sqrt 3 * y) / 6) *
        ((2 - x - Real.sqrt 3 * y) / 6)) =
        (4 - 3 * (x ^ 2 + y ^ 2) + (x ^ 3 - 3 * x * y ^ 2)) / 4 := by
      linear_combination -((1 + x) * y ^ 2 / 4) * h3
    rw [h1, hxy]
    dsimp only [x, y]
    linear_combination -(3 / 4 : ℝ) * s ^ 3 * Real.cos φ * hsc

end

end

end QatlibQuantumMeasurement.Papers.Shang13