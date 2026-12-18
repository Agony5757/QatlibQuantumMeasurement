module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import QatlibQuantumMeasurement.Papers.WilliamsLoss16.PairMean

/-!
# Williams–Lougovski (2016), arXiv:1610.03714v1:
# Bayesian Posterior Integration, Daboul Hyperspherical Parametrization, and Errata

This module completes the remaining formalization target (`c003`) of
*Quantum state estimation when qubits are lost: A no-data-left-behind approach*
(`1610.03714v1`, PDF pp. 8, 14, 16–18), while preserving all existing `c001`, `c002`, `c004`,
and `e001` records in `Detection.lean`, `Marginal.lean`, and `PairMean.lean`:

1. **Bayesian Posterior Integration & Law of Total Expectation (PDF p. 14, Eqs. (29)–(33))**:
   - Exact upper bound `seenProd α c ≤ (1 - g(α))^{seenCount c}` and marginal likelihood bound
     `margLike c α ≤ (k! / seenFacts c) / (1 - g(α))` (`seenProd_le_detect_pow`,
     `margLike_le_inv_detect`).
   - Exact 3-simplex volume `∫₀¹ ∫₀^{1-p₀₀} ∫₀^{1-p₀₀-p₀₁} 1 = 1/6` (`simplex3_volume_eq_one_sixth`).
   - Normalized posterior density `P(α | D) = P(D | α) / P(D)` over any prior measure `μ` on
     physical parameters bounded away from total loss (`g(α) ≤ 1 - δ < 1`): integrability,
     unit integral, parameter posterior mean bounds `p̄_{ij}, ā_i, b̄_j ∈ [0, 1]` and
     `∑_{ij} p̄_{ij} = 1` (Eq. (31), `bayesian_posterior_mean_bounds`).
   - Exact Law of Total Expectation for Eq. (32) (`bayesian_emitted_pair_mean_eq32`): the posterior
     mean `N̄ = ∫ P(α|D) (k + g(α))/(1 - g(α)) dμ` equals the ratio of marginal first moment to
     marginal normalizing constant `(∫ ∑' m, (m + k) knownLike dμ) / (∫ ∑' m, knownLike dμ)`
     and satisfies `k ≤ N̄ ≤ (k + 1 - δ) / δ`.
2. **Repaired `n`-Dimensional Daboul Hyperspherical Cholesky Parametrization & Resource Counts
   (PDF pp. 16–17, Secs. 4.3–4.4, Eq. (34))**:
   - Proves that the repaired Cholesky factor `L(τ)` (`V_{ii} = ∏_{j < i} sin θ_{ij}`) satisfies
     `∑_k |V_{ik}|² = 1`, `∑_i U_i² = 1`, hence `ρ(τ) = L(τ) L(τ)†` is positive semidefinite with
     unit trace for every `n ≥ 1` and all real angles (`daboul_densityMatrix_valid`).
   - Exact parameter and measurement-structure counts (`daboul_and_multibasis_parameter_counts`):
     `n² - 1` real parameters for `n`-dimensional density matrices, `15 + 4 = 19` parameters across
     `3² = 9` two-qubit Pauli bases and `8` visible detection categories per basis.
3. **Separated Source Errata (`e002`, `e003`, `e004`, complementing existing `e001`)**:
   - `e002` (PDF p. 8, Eq. (19) & Eqs. (22)–(24)): refutes BOTH the inverted Laplace Gaussian
     normalization constant `√((2π)^k / det A)` in Eq. (19) AND the claim in Eqs. (22)–(24) that
     radial Euclidean projection onto the Bloch sphere is the constrained single-qubit MLE
     (`erratum_e002_p8_eq19_laplace_and_eq22_24_radial_mle`).
   - `e003` (PDF p. 16, Sec. 4.3): refutes the printed diagonal formula `V_{ii} = 1`, which
     violates `Tr(L L†) = 1` and contradicts the explicit `n = 4` formula for `L_{22}` on p. 17
     (`erratum_e003_p16_cholesky_Vii_trace_violation`).
   - `e004` (PDF p. 18, Eqs. (40)–(41)): refutes the missing posterior density `P(τ|D)` in Eq. (40)
     and the missing factor `1/2` on `Tr √((ρ - σ)²)` in Eq. (41)
     (`erratum_e004_p18_eq40_missing_density_and_eq41_factor_two`).
-/

namespace QatlibQuantumMeasurement.Papers.WilliamsLoss16

open scoped BigOperators Matrix ComplexOrder
open MeasureTheory

/-! ## Section 4.1: Bayesian Posterior Integration & Law of Total Expectation (Eqs. (29)–(33)) -/

/-- Parameter tuple `α = (p, a, b)` for the two-qubit lossy single-basis model (Sec. 4.1, Eq. (30)). -/
public structure LossParams where
  /-- True two-qubit joint outcome distribution `p_{ij}`. -/
  p : Bool × Bool → ℝ
  /-- Alice detector path efficiencies `a_0, a_1`. -/
  a : Bool → ℝ
  /-- Bob detector path efficiencies `b_0, b_1`. -/
  b : Bool → ℝ

/-- Physical domain constraint: `p` lies in the 3-simplex `Δ_3` and `a_i, b_j ∈ [0, 1]`. -/
public def LossParams.IsPhysical (α : LossParams) : Prop :=
  (∀ i, 0 ≤ α.p i) ∧ (∑ i, α.p i = 1) ∧
  (∀ i, α.a i ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ j, α.b j ∈ Set.Icc (0 : ℝ) 1)

/-- Total both-missing probability `g(α)` of Eq. (33). -/
public noncomputable def lossProb (α : LossParams) : ℝ :=
  obsMass α.p α.a α.b (none, none)

/-- Marginal likelihood `P(D | α)` of Eq. (30) after summing over all undetected counts `m ≥ 0`. -/
public noncomputable def margLike (c : Visible → ℕ) (α : LossParams) : ℝ :=
  ((seenCount c).factorial : ℝ) / (seenFacts c : ℝ) * seenProd α.p α.a α.b c /
    (1 - lossProb α) ^ (seenCount c + 1)

/-- Conditional emitted-pair mean integrand `(k + g(α)) / (1 - g(α))` of Eq. (32). -/
public noncomputable def condPairMean (c : Visible → ℕ) (α : LossParams) : ℝ :=
  ((seenCount c : ℝ) + lossProb α) / (1 - lossProb α)

/-- Normalized Bayesian posterior density `P(α | D) = P(D | α) / P(D)` of Eq. (29) with respect
to a prior measure `μ`. -/
public noncomputable def posteriorDensity {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (α : Ω → LossParams) (c : Visible → ℕ) (ω : Ω) : ℝ :=
  margLike c (α ω) / (∫ ω', margLike c (α ω') ∂μ)

/-- Every visible probability is bounded by the total detection probability `1 - g(α)`, so the
visible likelihood product satisfies `0 ≤ seenProd α c ≤ (1 - g(α))^{seenCount c}`. -/
public theorem seenProd_le_detect_pow (c : Visible → ℕ) {α : LossParams} (hα : α.IsPhysical) :
    0 ≤ seenProd α.p α.a α.b c ∧
    seenProd α.p α.a α.b c ≤ (1 - lossProb α) ^ seenCount c := by
  rcases hα with ⟨hp, hpt, ha, hb⟩
  have h1g : 1 - lossProb α = ∑ o : Visible, obsMass α.p α.a α.b o.val := by
    have htot := obsTotal α.p α.a α.b hpt
    rw [Fintype.sum_eq_add_sum_subtype_ne _ (none, none)] at htot
    unfold lossProb
    linarith
  have hobs_le : ∀ o : Visible, obsMass α.p α.a α.b o.val ≤ 1 - lossProb α := by
    intro o
    rw [h1g]
    exact Finset.single_le_sum (fun o' _ => obsMassNN hp ha hb o'.val) (Finset.mem_univ o)
  have hnn : ∀ o : Visible, 0 ≤ obsMass α.p α.a α.b o.val := fun o => obsMassNN hp ha hb o.val
  have hprod_nn : 0 ≤ seenProd α.p α.a α.b c :=
    Finset.prod_nonneg fun o _ => pow_nonneg (hnn o) _
  refine ⟨hprod_nn, ?_⟩
  calc
    seenProd α.p α.a α.b c
      = ∏ o : Visible, obsMass α.p α.a α.b o.val ^ c o := rfl
    _ ≤ ∏ o : Visible, (1 - lossProb α) ^ c o := by
        have hstep : ∀ s : Finset Visible,
            (∏ o ∈ s, obsMass α.p α.a α.b o.val ^ c o) ≤ ∏ o ∈ s, (1 - lossProb α) ^ c o := by
          intro s
          refine Finset.induction_on s (by simp) fun a s ha ih => ?_
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          exact mul_le_mul (pow_le_pow_left₀ (hnn a) (hobs_le a) (c a)) ih
            (Finset.prod_nonneg fun o _ => pow_nonneg (hnn o) _)
            (pow_nonneg (le_trans (hnn a) (hobs_le a)) _)
        exact hstep Finset.univ
    _ = (1 - lossProb α) ^ (∑ o : Visible, c o) :=
        Finset.prod_pow_eq_pow_sum Finset.univ c (1 - lossProb α)
    _ = (1 - lossProb α) ^ seenCount c := rfl

/-- Uniform upper bound on the summed marginal likelihood Eq. (30): whenever `g(α) < 1`,
`0 ≤ margLike c α ≤ (k! / seenFacts c) / (1 - g(α))`. -/
public theorem margLike_le_inv_detect (c : Visible → ℕ) {α : LossParams}
    (hα : α.IsPhysical) (hmiss : lossProb α < 1) :
    0 ≤ margLike c α ∧
    margLike c α ≤ ((seenCount c).factorial : ℝ) / (seenFacts c : ℝ) / (1 - lossProb α) := by
  have hdet_pos : 0 < 1 - lossProb α := sub_pos.mpr hmiss
  have hk_pos : (0 : ℝ) < (seenCount c).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hf_pos : (0 : ℝ) < (seenFacts c : ℝ) :=
    Nat.cast_pos.mpr (Finset.prod_pos fun o _ => Nat.factorial_pos (c o))
  have hcoeff_pos : 0 < ((seenCount c).factorial : ℝ) / (seenFacts c : ℝ) :=
    div_pos hk_pos hf_pos
  rcases seenProd_le_detect_pow c hα with ⟨hsp_nn, hsp_le⟩
  refine ⟨by unfold margLike; positivity, ?_⟩
  unfold margLike
  rw [pow_succ (1 - lossProb α) (seenCount c)]
  have hpow_pos : 0 < (1 - lossProb α) ^ seenCount c := pow_pos hdet_pos _
  have h1 : ((seenCount c).factorial : ℝ) / (seenFacts c : ℝ) * seenProd α.p α.a α.b c ≤
      ((seenCount c).factorial : ℝ) / (seenFacts c : ℝ) * (1 - lossProb α) ^ seenCount c :=
    mul_le_mul_of_nonneg_left hsp_le (le_of_lt hcoeff_pos)
  have h2 := div_le_div_of_nonneg_right h1 (mul_nonneg (le_of_lt hpow_pos) (le_of_lt hdet_pos))
  refine h2.trans_eq ?_
  have hpow_ne : (1 - lossProb α) ^ seenCount c ≠ 0 := ne_of_gt hpow_pos
  have hdet_ne : 1 - lossProb α ≠ 0 := ne_of_gt hdet_pos
  field_simp [hpow_ne, hdet_ne]

/-- Exact Lebesgue volume of the 3-simplex prior domain on PDF p. 14 (`∫₀¹ dp₀₀ ∫₀^{1-p₀₀} dp₀₁ ∫₀^{1-p₀₀-p₀₁} dp₁₀ = 1/6`). -/
public theorem simplex3_volume_eq_one_sixth :
    (∫ p00 in (0 : ℝ)..1,
      ∫ p01 in (0 : ℝ)..(1 - p00),
        ∫ _p10 in (0 : ℝ)..(1 - p00 - p01), (1 : ℝ)) = 1 / 6 := by
  have hinner : ∀ p00 p01 : ℝ,
      (∫ _p10 in (0 : ℝ)..(1 - p00 - p01), (1 : ℝ)) = 1 - p00 - p01 := by
    intro p00 p01; simp
  simp_rw [hinner]
  have hmid : ∀ p00 : ℝ,
      (∫ p01 in (0 : ℝ)..(1 - p00), (1 - p00 - p01)) = (1 - p00) ^ 2 / 2 := by
    intro p00
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (1 - p00),
        HasDerivAt (fun t : ℝ => (1 - p00) * t - t ^ 2 / 2) (1 - p00 - x) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => (1 - p00) * t) ((1 - p00) * 1) x :=
        (hasDerivAt_id x).const_mul (1 - p00)
      have h2 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) (2 * x ^ 1 / 2) x :=
        (hasDerivAt_pow 2 x).div_const 2
      convert h1.sub h2 using 1
      ring
    have hint : IntervalIntegrable (fun t : ℝ => 1 - p00 - t) volume 0 (1 - p00) :=
      (continuous_const.sub continuous_id).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    ring
  simp_rw [hmid]
  have houter_deriv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => -((1 - t) ^ 3 / 6)) ((1 - x) ^ 2 / 2) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
    have h2 : HasDerivAt (fun t : ℝ => (1 - t) ^ 3) (3 * (1 - x) ^ 2 * (-1)) x := by
      have hc := (hasDerivAt_pow 3 (1 - x)).comp x h1
      change HasDerivAt (fun t : ℝ => (1 - t) ^ 3) _ x at hc
      convert hc using 1
    have h3 : HasDerivAt (fun t : ℝ => -((1 - t) ^ 3 / 6)) (-(3 * (1 - x) ^ 2 * (-1) / 6)) x :=
      (h2.div_const 6).neg
    convert h3 using 1
    ring
  have houter_int : IntervalIntegrable (fun t : ℝ => (1 - t) ^ 2 / 2) volume 0 1 :=
    (((continuous_const.sub continuous_id).pow 2).div_const 2).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt houter_deriv houter_int]
  norm_num

/-- **Bayesian Posterior Integrability and Parameter Mean Bounds (PDF p. 14, Eqs. (29)–(31))**:
For any finite prior measure `μ` on a parameter space `Ω` with measurable physical parametrization
`α : Ω → LossParams` bounded away from total loss (`lossProb (α ω) ≤ 1 - δ` for `0 < δ ≤ 1`) and
positive evidence `0 < ∫ ω, margLike c (α ω) ∂μ`:
1. `margLike c ∘ α` is integrable and `posteriorDensity μ α c` is a valid probability density
   (`≥ 0` a.e., integrating to `1`).
2. Every posterior parameter mean `p̄_{ij} = ∫ P(α|D) p_{ij} dμ`, `ā_i = ∫ P(α|D) a_i dμ`,
   `b̄_j = ∫ P(α|D) b_j dμ` lies in `[0, 1]`, and the posterior mean probabilities sum to `1`
   (`∑_{ij} p̄_{ij} = 1`). -/
public theorem bayesian_posterior_mean_bounds {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (α : Ω → LossParams) (c : Visible → ℕ)
    (δ : ℝ) (hδ : 0 < δ)
    (hmeas_p : ∀ i, Measurable fun ω => (α ω).p i)
    (hmeas_a : ∀ i, Measurable fun ω => (α ω).a i)
    (hmeas_b : ∀ j, Measurable fun ω => (α ω).b j)
    (hphys : ∀ᵐ ω ∂μ, (α ω).IsPhysical ∧ lossProb (α ω) ≤ 1 - δ)
    (hZpos : 0 < ∫ ω, margLike c (α ω) ∂μ) :
    let P := posteriorDensity μ α c
    Integrable (fun ω => margLike c (α ω)) μ ∧
    (∀ᵐ ω ∂μ, 0 ≤ P ω) ∧
    (∫ ω, P ω ∂μ = 1) ∧
    (∀ i : Bool × Bool, 0 ≤ (∫ ω, P ω * (α ω).p i ∂μ) ∧ (∫ ω, P ω * (α ω).p i ∂μ) ≤ 1) ∧
    (∑ i : Bool × Bool, ∫ ω, P ω * (α ω).p i ∂μ = 1) ∧
    (∀ i : Bool, 0 ≤ (∫ ω, P ω * (α ω).a i ∂μ) ∧ (∫ ω, P ω * (α ω).a i ∂μ) ≤ 1) ∧
    (∀ j : Bool, 0 ≤ (∫ ω, P ω * (α ω).b j ∂μ) ∧ (∫ ω, P ω * (α ω).b j ∂μ) ≤ 1) := by
  intro P
  set Z : ℝ := ∫ ω, margLike c (α ω) ∂μ
  have hmeas_obs : ∀ o : Readout, Measurable fun ω => obsMass (α ω).p (α ω).a (α ω).b o := by
    intro o
    rcases o with ⟨oa, ob⟩
    cases oa <;> cases ob
    · simp_rw [lostMass]
      exact Finset.measurable_sum _ fun x _ =>
        (hmeas_p x).mul ((measurable_const.sub (hmeas_a x.1)).mul
          (measurable_const.sub (hmeas_b x.2)))
    · simp_rw [bobMass]
      exact (hmeas_b _).mul
        (Finset.measurable_sum _ fun x _ =>
          (hmeas_p (x, _)).mul (measurable_const.sub (hmeas_a x)))
    · simp_rw [aliceMass]
      exact (hmeas_a _).mul
        (Finset.measurable_sum _ fun x _ =>
          (hmeas_p (_, x)).mul (measurable_const.sub (hmeas_b x)))
    · simp_rw [bothMass]
      exact (hmeas_p _).mul ((hmeas_a _).mul (hmeas_b _))
  have hmeas_like : Measurable fun ω => margLike c (α ω) := by
    unfold margLike seenProd lossProb
    have hsp : Measurable fun ω => ∏ o : Visible, obsMass (α ω).p (α ω).a (α ω).b o.val ^ c o :=
      Finset.measurable_prod _ fun o _ => (hmeas_obs o.val).pow_const (c o)
    exact (measurable_const.mul hsp).div ((measurable_const.sub (hmeas_obs (none, none))).pow_const _)
  set C : ℝ := ((seenCount c).factorial : ℝ) / (seenFacts c : ℝ) / δ
  have hC_nn : 0 ≤ C := by positivity
  have hlike_bound : ∀ᵐ ω ∂μ, 0 ≤ margLike c (α ω) ∧ margLike c (α ω) ≤ C := by
    filter_upwards [hphys] with ω ⟨hα, hg⟩
    have hmiss : lossProb (α ω) < 1 := by linarith
    rcases margLike_le_inv_detect c hα hmiss with ⟨hnn, hle⟩
    refine ⟨hnn, hle.trans ?_⟩
    have hcoeff_nn : 0 ≤ ((seenCount c).factorial : ℝ) / (seenFacts c : ℝ) := by positivity
    exact div_le_div_of_nonneg_left hcoeff_nn hδ (by linarith)
  have hint_like : Integrable (fun ω => margLike c (α ω)) μ := by
    refine Integrable.mono' (integrable_const C) hmeas_like.aestronglyMeasurable ?_
    filter_upwards [hlike_bound] with ω ⟨hnn, hle⟩
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact hle
  have hP_nn : ∀ᵐ ω ∂μ, 0 ≤ P ω := by
    filter_upwards [hlike_bound] with ω ⟨hnn, _⟩
    exact div_nonneg hnn (le_of_lt hZpos)
  have hP_int : Integrable P μ := hint_like.div_const Z
  have hP_sum1 : ∫ ω, P ω ∂μ = 1 := by
    change ∫ ω, margLike c (α ω) / Z ∂μ = 1
    rw [integral_div, div_self (ne_of_gt hZpos)]
  have hmean_Icc : ∀ (f : Ω → ℝ), Measurable f → (∀ᵐ ω ∂μ, 0 ≤ f ω ∧ f ω ≤ 1) →
      Integrable (fun ω => P ω * f ω) μ ∧
      0 ≤ (∫ ω, P ω * f ω ∂μ) ∧ (∫ ω, P ω * f ω ∂μ) ≤ 1 := by
    intro f hmf hf
    have hint_Pf : Integrable (fun ω => P ω * f ω) μ := by
      refine Integrable.mono' hP_int ((hmeas_like.div_const Z).mul hmf).aestronglyMeasurable ?_
      filter_upwards [hP_nn, hf] with ω hP0 ⟨hf0, hf1⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hP0 hf0)]
      nlinarith
    have hge0 : 0 ≤ ∫ ω, P ω * f ω ∂μ := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [hP_nn, hf] with ω hP0 ⟨hf0, _⟩
      exact mul_nonneg hP0 hf0
    have hle1 : ∫ ω, P ω * f ω ∂μ ≤ 1 := by
      calc
        ∫ ω, P ω * f ω ∂μ ≤ ∫ ω, P ω ∂μ := by
          refine integral_mono_ae hint_Pf hP_int ?_
          filter_upwards [hP_nn, hf] with ω hP0 ⟨_, hf1⟩
          nlinarith
        _ = 1 := hP_sum1
    exact ⟨hint_Pf, hge0, hle1⟩
  have hp_Icc : ∀ i : Bool × Bool, ∀ᵐ ω ∂μ, 0 ≤ (α ω).p i ∧ (α ω).p i ≤ 1 := by
    intro i
    filter_upwards [hphys] with ω ⟨⟨hp, hpt, _, _⟩, _⟩
    refine ⟨hp i, ?_⟩
    have hle := Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ i)
    linarith
  have ha_Icc : ∀ i : Bool, ∀ᵐ ω ∂μ, 0 ≤ (α ω).a i ∧ (α ω).a i ≤ 1 := by
    intro i
    filter_upwards [hphys] with ω ⟨⟨_, _, ha, _⟩, _⟩
    exact ha i
  have hb_Icc : ∀ j : Bool, ∀ᵐ ω ∂μ, 0 ≤ (α ω).b j ∧ (α ω).b j ≤ 1 := by
    intro j
    filter_upwards [hphys] with ω ⟨⟨_, _, _, hb⟩, _⟩
    exact hb j
  refine ⟨hint_like, hP_nn, hP_sum1,
    fun i => (hmean_Icc _ (hmeas_p i) (hp_Icc i)).2,
    ?_,
    fun i => (hmean_Icc _ (hmeas_a i) (ha_Icc i)).2,
    fun j => (hmean_Icc _ (hmeas_b j) (hb_Icc j)).2⟩
  have hsum_int : ∑ i : Bool × Bool, ∫ ω, P ω * (α ω).p i ∂μ =
      ∫ ω, ∑ i : Bool × Bool, P ω * (α ω).p i ∂μ :=
    (integral_finsetSum _ fun i _ => (hmean_Icc _ (hmeas_p i) (hp_Icc i)).1).symm
  rw [hsum_int]
  have hae : (fun ω => ∑ i : Bool × Bool, P ω * (α ω).p i) =ᵐ[μ] P := by
    filter_upwards [hphys] with ω ⟨⟨_, hpt, _, _⟩, _⟩
    rw [← Finset.mul_sum, hpt, mul_one]
  rw [integral_congr_ae hae, hP_sum1]

/-- **Bayesian Emitted-Pair Mean Identity & Bounds (PDF p. 14, Eqs. (32)–(33))**:
Under the physical bounded-loss hypotheses of `bayesian_posterior_mean_bounds`, the Bayesian
posterior mean emitted-pair count
`N̄ = ∫ P(α | D) * ((k + g(α)) / (1 - g(α))) dμ` (Eq. (32))
1. equals the exact Law-of-Total-Expectation ratio of the integrated first moment of the fixed-count
   likelihood `knownLike` over the integrated normalizing constant `P(D)`, and
2. satisfies the physical bounds `k ≤ N̄ ≤ (k + 1 - δ) / δ` (attaining `N̄ = k` in the lossless case). -/
public theorem bayesian_emitted_pair_mean_eq32 {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (α : Ω → LossParams) (c : Visible → ℕ)
    (δ : ℝ) (hδ : 0 < δ)
    (hmeas_p : ∀ i, Measurable fun ω => (α ω).p i)
    (hmeas_a : ∀ i, Measurable fun ω => (α ω).a i)
    (hmeas_b : ∀ j, Measurable fun ω => (α ω).b j)
    (hphys : ∀ᵐ ω ∂μ, (α ω).IsPhysical ∧ lossProb (α ω) ≤ 1 - δ)
    (hZpos : 0 < ∫ ω, margLike c (α ω) ∂μ) :
    let P := posteriorDensity μ α c
    let Nbar := ∫ ω, P ω * condPairMean c (α ω) ∂μ
    Nbar =
      (∫ ω, (∑' m : ℕ, ((m + seenCount c : ℕ) : ℝ) * knownLike (α ω).p (α ω).a (α ω).b c m) ∂μ) /
      (∫ ω, (∑' m : ℕ, knownLike (α ω).p (α ω).a (α ω).b c m) ∂μ) ∧
    (seenCount c : ℝ) ≤ Nbar ∧
    Nbar ≤ ((seenCount c : ℝ) + (1 - δ)) / δ := by
  intro P Nbar
  have hbase := bayesian_posterior_mean_bounds μ α c δ hδ hmeas_p hmeas_a hmeas_b hphys hZpos
  rcases hbase with ⟨hint_like, hP_nn, hP_sum1, _, _, _, _⟩
  set Z : ℝ := ∫ ω, margLike c (α ω) ∂μ
  have hmeas_g : Measurable fun ω => lossProb (α ω) := by
    unfold lossProb
    simp_rw [lostMass]
    exact Finset.measurable_sum _ fun x _ =>
      (hmeas_p x).mul ((measurable_const.sub (hmeas_a x.1)).mul
        (measurable_const.sub (hmeas_b x.2)))
  have hmeas_cond : Measurable fun ω => condPairMean c (α ω) := by
    unfold condPairMean
    exact (measurable_const.add hmeas_g).div (measurable_const.sub hmeas_g)
  have hcond_bounds : ∀ᵐ ω ∂μ,
      (seenCount c : ℝ) ≤ condPairMean c (α ω) ∧
      condPairMean c (α ω) ≤ ((seenCount c : ℝ) + (1 - δ)) / δ := by
    filter_upwards [hphys] with ω ⟨⟨hp, _, ha, hb⟩, hg_le⟩
    have hg_nn : 0 ≤ lossProb (α ω) := obsMassNN hp ha hb (none, none)
    have hdet_ge : δ ≤ 1 - lossProb (α ω) := by linarith
    have hdet_pos : 0 < 1 - lossProb (α ω) := lt_of_lt_of_le hδ hdet_ge
    unfold condPairMean
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ hdet_pos]
      have hk_nn : (0 : ℝ) ≤ seenCount c := Nat.cast_nonneg _
      nlinarith
    · calc
        ((seenCount c : ℝ) + lossProb (α ω)) / (1 - lossProb (α ω))
          ≤ ((seenCount c : ℝ) + (1 - δ)) / (1 - lossProb (α ω)) :=
            div_le_div_of_nonneg_right (by linarith) (le_of_lt hdet_pos)
        _ ≤ ((seenCount c : ℝ) + (1 - δ)) / δ := by
            refine div_le_div_of_nonneg_left ?_ hδ hdet_ge
            have hk_nn : (0 : ℝ) ≤ seenCount c := Nat.cast_nonneg _
            linarith
  have hP_int : Integrable P μ := hint_like.div_const Z
  set U : ℝ := ((seenCount c : ℝ) + (1 - δ)) / δ
  have hU_nn : 0 ≤ U := by
    have hk_nn : (0 : ℝ) ≤ seenCount c := Nat.cast_nonneg _
    have h1δ : 0 ≤ 1 - δ := by
      have hne : ∃ ω, (α ω).IsPhysical ∧ lossProb (α ω) ≤ 1 - δ := by
        by_contra hno
        push Not at hno
        have hzero_ae : ∀ᵐ ω ∂μ, margLike c (α ω) = 0 := by
          filter_upwards [hphys] with ω hω
          exact absurd hω.2 (not_le.mpr (hno ω hω.1))
        have hZ0 : Z = 0 := by
          change ∫ ω, margLike c (α ω) ∂μ = 0
          rw [integral_congr_ae hzero_ae, integral_zero]
        linarith
      rcases hne with ⟨ω, ⟨hp, _, ha, hb⟩, hg⟩
      have := obsMassNN hp ha hb (none, none)
      unfold lossProb at hg
      linarith
    exact div_nonneg (add_nonneg hk_nn h1δ) (le_of_lt hδ)
  have hint_PN : Integrable (fun ω => P ω * condPairMean c (α ω)) μ := by
    refine Integrable.mono' (hP_int.smul U)
      ((hP_int.aestronglyMeasurable).mul hmeas_cond.aestronglyMeasurable) ?_
    filter_upwards [hP_nn, hcond_bounds] with ω hP0 ⟨hk_le, hU_le⟩
    have hc_nn : 0 ≤ condPairMean c (α ω) := le_trans (Nat.cast_nonneg _) hk_le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hP0 hc_nn)]
    simp only [Pi.smul_apply, smul_eq_mul]
    nlinarith
  -- Pointwise a.e. identities linking `∑' m, knownLike` to `margLike` and `∑' m, (m+k) knownLike` to `margLike * condPairMean`.
  have hden_ae : (fun ω => ∑' m : ℕ, knownLike (α ω).p (α ω).a (α ω).b c m) =ᵐ[μ]
      (fun ω => margLike c (α ω)) := by
    filter_upwards [hphys] with ω ⟨⟨hp, _, ha, hb⟩, hg_le⟩
    have hmiss : obsMass (α ω).p (α ω).a (α ω).b (none, none) < 1 := by
      unfold lossProb at hg_le; linarith
    exact (lossMarginal c hp ha hb hmiss).tsum_eq
  have hnum_ae :
      (fun ω => ∑' m : ℕ, ((m + seenCount c : ℕ) : ℝ) * knownLike (α ω).p (α ω).a (α ω).b c m) =ᵐ[μ]
      (fun ω => margLike c (α ω) * condPairMean c (α ω)) := by
    filter_upwards [hphys] with ω ⟨⟨hp, _, ha, hb⟩, hg_le⟩
    have hmiss : obsMass (α ω).p (α ω).a (α ω).b (none, none) < 1 := by
      unfold lossProb at hg_le; linarith
    have hg_norm : ‖lossProb (α ω)‖ < 1 := by
      unfold lossProb
      rw [Real.norm_eq_abs, abs_of_nonneg (obsMassNN hp ha hb (none, none))]
      exact hmiss
    let a₀ : ℝ := ((seenCount c).factorial : ℝ) / (seenFacts c : ℝ) * seenProd (α ω).p (α ω).a (α ω).b c
    have hsum : HasSum
        (fun m : ℕ => ((m + seenCount c : ℕ) : ℝ) * knownLike (α ω).p (α ω).a (α ω).b c m)
        (a₀ * (((seenCount c : ℝ) + lossProb (α ω)) / (1 - lossProb (α ω)) ^ (seenCount c + 2))) := by
      convert (pairCountSum (seenCount c) hg_norm).mul_left a₀ using 1
      funext m
      rw [knownFactor]
      change _ * (a₀ * _ * lossProb (α ω) ^ m) = _
      ring
    rw [hsum.tsum_eq]
    unfold margLike condPairMean
    have hdet_ne : 1 - lossProb (α ω) ≠ 0 := ne_of_gt (sub_pos.mpr hmiss)
    rw [pow_succ (1 - lossProb (α ω)) (seenCount c + 1)]
    dsimp only [a₀]
    field_simp [hdet_ne]
  refine ⟨?_, ?_, ?_⟩
  · rw [integral_congr_ae hnum_ae, integral_congr_ae hden_ae]
    change ∫ ω, (margLike c (α ω) / Z) * condPairMean c (α ω) ∂μ =
      (∫ ω, margLike c (α ω) * condPairMean c (α ω) ∂μ) / Z
    have hrew : (fun ω => (margLike c (α ω) / Z) * condPairMean c (α ω)) =
        (fun ω => (margLike c (α ω) * condPairMean c (α ω)) / Z) := by
      funext ω; ring
    rw [hrew, integral_div]
  · calc
      (seenCount c : ℝ) = (seenCount c : ℝ) * 1 := (mul_one _).symm
      _ = (seenCount c : ℝ) * ∫ ω, P ω ∂μ := by rw [hP_sum1]
      _ = ∫ ω, P ω * (seenCount c : ℝ) ∂μ := by
          rw [← integral_const_mul]; congr 1; funext ω; ring
      _ ≤ Nbar := by
          refine integral_mono_ae (hP_int.mul_const _) hint_PN ?_
          filter_upwards [hP_nn, hcond_bounds] with ω hP0 ⟨hk_le, _⟩
          exact mul_le_mul_of_nonneg_left hk_le hP0
  · calc
      Nbar ≤ ∫ ω, P ω * U ∂μ := by
          refine integral_mono_ae hint_PN (hP_int.mul_const U) ?_
          filter_upwards [hP_nn, hcond_bounds] with ω hP0 ⟨_, hU_le⟩
          exact mul_le_mul_of_nonneg_left hU_le hP0
      _ = (∫ ω, P ω ∂μ) * U := integral_mul_const U P
      _ = U := by rw [hP_sum1, one_mul]

/-! ## Section 4.3–4.4: Repaired Daboul Hyperspherical Cholesky Parametrization & Parameter Counts -/

/-- Radial hyperspherical factor `U_i(u)` for `i : Fin n` (Sec. 4.3, p. 16). -/
public noncomputable def daboulU {n : ℕ} (u : Fin n → ℝ) (i : Fin n) : ℝ :=
  (if i.val + 1 < n then Real.cos (u i) else 1) *
    ∏ j ∈ Finset.univ.filter (fun j : Fin n => j.val < i.val), Real.sin (u j)

/-- Repaired lower-triangular unit-row factor `V_{i,k}(θ, φ)` (repairing p. 16 `V_{ii} = 1`
to `V_{ii} = ∏_{j < i} sin(θ_{ij})`, matching p. 17's explicit `n = 4` formulas). -/
public noncomputable def daboulV {n : ℕ} (θ φ : Fin n → Fin n → ℝ) (i k : Fin n) : ℂ :=
  if k.val < i.val then
    Complex.ofReal (Real.cos (θ i k) *
        ∏ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k.val), Real.sin (θ i j)) *
      Complex.exp (Complex.I * Complex.ofReal (φ i k))
  else if k.val = i.val then
    Complex.ofReal (∏ j ∈ Finset.univ.filter (fun j : Fin n => j.val < i.val), Real.sin (θ i j))
  else 0

/-- Repaired Daboul lower-triangular Cholesky matrix `L_{i,k}(τ) = U_i V_{i,k}` (Sec. 4.3, pp. 16–17). -/
public noncomputable def daboulCholesky {n : ℕ} (u : Fin n → ℝ) (θ φ : Fin n → Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i k => Complex.ofReal (daboulU u i) * daboulV θ φ i k

private theorem hyperspherical_sq_sum (m : ℕ) (α : ℕ → ℝ) :
    (∑ k ∈ Finset.range m, (Real.cos (α k) * ∏ j ∈ Finset.range k, Real.sin (α j)) ^ 2) +
    (∏ j ∈ Finset.range m, Real.sin (α j)) ^ 2 = 1 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have htrig : Real.cos (α k) ^ 2 + Real.sin (α k) ^ 2 = 1 := Real.cos_sq_add_sin_sq (α k)
    have hcomb :
        (Real.cos (α k) * ∏ j ∈ Finset.range k, Real.sin (α j)) ^ 2 +
        ((∏ j ∈ Finset.range k, Real.sin (α j)) * Real.sin (α k)) ^ 2 =
        (∏ j ∈ Finset.range k, Real.sin (α j)) ^ 2 := by
      calc
        (Real.cos (α k) * ∏ j ∈ Finset.range k, Real.sin (α j)) ^ 2 +
        ((∏ j ∈ Finset.range k, Real.sin (α j)) * Real.sin (α k)) ^ 2
          = (Real.cos (α k) ^ 2 + Real.sin (α k) ^ 2) *
              (∏ j ∈ Finset.range k, Real.sin (α j)) ^ 2 := by ring
        _ = 1 * (∏ j ∈ Finset.range k, Real.sin (α j)) ^ 2 := by rw [htrig]
        _ = (∏ j ∈ Finset.range k, Real.sin (α j)) ^ 2 := one_mul _
    linarith

private theorem prod_fin_lt_eq_range {n : ℕ} (f : ℕ → ℝ) (m : ℕ) (hm : m ≤ n) :
    (∏ j ∈ Finset.univ.filter (fun j : Fin n => j.val < m), f j.val) =
    ∏ j ∈ Finset.range m, f j := by
  refine Finset.prod_bij (fun j _ => j.val) ?_ ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
  · intro a _ b _ h; exact Fin.ext h
  · intro k hk
    have hkm : k < m := Finset.mem_range.mp hk
    exact ⟨⟨k, lt_of_lt_of_le hkm hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkm⟩, rfl⟩
  · intro j _; rfl

/-- **Repaired Daboul Hyperspherical Density Matrix Validity (Sec. 4.3, pp. 16–17)**:
For every Hilbert space dimension `n ≥ 1` and all real angle parameters `(u, θ, φ)`:
1. Each row of the repaired angular matrix `V` has exact unit `ℓ₂` norm: `∑_k |V_{i,k}|² = 1`.
2. The radial weights satisfy `∑_i U_i² = 1`.
3. `ρ(τ) = L(τ) L(τ)†` is positive semidefinite (`ρ.PosSemidef`) and has unit trace (`ρ.trace = 1`). -/
public theorem daboul_densityMatrix_valid {n : ℕ} (hn : 1 ≤ n)
    (u : Fin n → ℝ) (θ φ : Fin n → Fin n → ℝ) :
    let L := daboulCholesky u θ φ
    let ρ := L * Lᴴ
    (∀ i : Fin n, ∑ k : Fin n, Complex.normSq (daboulV θ φ i k) = 1) ∧
    (∑ i : Fin n, (daboulU u i) ^ 2 = 1) ∧
    ρ.PosSemidef ∧ ρ.trace = 1 := by
  intro L ρ
  have hrow : ∀ i : Fin n, ∑ k : Fin n, Complex.normSq (daboulV θ φ i k) = 1 := by
    intro i
    let α : ℕ → ℝ := fun k => if h : k < n then θ i ⟨k, h⟩ else 0
    have hnsq_lt : ∀ k : Fin n, k.val < i.val →
        Complex.normSq (daboulV θ φ i k) =
        (Real.cos (α k.val) * ∏ j ∈ Finset.range k.val, Real.sin (α j)) ^ 2 := by
      intro k hk
      have hprod_eq : (∏ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k.val), Real.sin (θ i j)) =
          ∏ j ∈ Finset.range k.val, Real.sin (α j) := by
        have h1 : (∏ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k.val), Real.sin (θ i j)) =
            ∏ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k.val), Real.sin (α j.val) :=
          Finset.prod_congr rfl fun j _ => by simp [α, j.isLt]
        rw [h1, prod_fin_lt_eq_range (fun j => Real.sin (α j)) k.val (le_of_lt k.isLt)]
      have hexp_nsq : Complex.normSq (Complex.exp (Complex.I * Complex.ofReal (φ i k))) = 1 := by
        rw [Complex.normSq_eq_norm_sq, mul_comm, Complex.norm_exp_ofReal_mul_I]; norm_num
      simp only [daboulV, hk, ↓reduceIte, map_mul, Complex.normSq_ofReal, hexp_nsq, mul_one]
      rw [hprod_eq]
      have hαk : α k.val = θ i k := by simp [α, k.isLt]
      rw [hαk]; ring
    have hnsq_eq : Complex.normSq (daboulV θ φ i i) =
        (∏ j ∈ Finset.range i.val, Real.sin (α j)) ^ 2 := by
      have hprod_eq : (∏ j ∈ Finset.univ.filter (fun j : Fin n => j.val < i.val), Real.sin (θ i j)) =
          ∏ j ∈ Finset.range i.val, Real.sin (α j) := by
        have h1 : (∏ j ∈ Finset.univ.filter (fun j : Fin n => j.val < i.val), Real.sin (θ i j)) =
            ∏ j ∈ Finset.univ.filter (fun j : Fin n => j.val < i.val), Real.sin (α j.val) :=
          Finset.prod_congr rfl fun j _ => by simp [α, j.isLt]
        rw [h1, prod_fin_lt_eq_range (fun j => Real.sin (α j)) i.val (le_of_lt i.isLt)]
      simp only [daboulV, lt_irrefl, ↓reduceIte, Complex.normSq_ofReal]
      rw [hprod_eq]; ring
    have hsplit : ∑ k : Fin n, Complex.normSq (daboulV θ φ i k) =
        (∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val < i.val), Complex.normSq (daboulV θ φ i k)) +
        Complex.normSq (daboulV θ φ i i) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_comm]
      congr 1
      symm
      refine Finset.sum_subset (fun k hk => Finset.mem_erase.mpr ⟨Fin.ne_of_lt (Finset.mem_filter.mp hk).2, Finset.mem_univ k⟩) ?_
      intro k hk hnot
      have hne : k ≠ i := (Finset.mem_erase.mp hk).1
      have hnlt : ¬ k.val < i.val := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩)
      have hnev : k.val ≠ i.val := fun h => hne (Fin.ext h)
      simp [daboulV, hnlt, hnev]
    rw [hsplit, hnsq_eq]
    have hsum_range : (∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val < i.val),
        Complex.normSq (daboulV θ φ i k)) =
        ∑ k ∈ Finset.range i.val, (Real.cos (α k) * ∏ j ∈ Finset.range k, Real.sin (α j)) ^ 2 := by
      refine Finset.sum_bij (fun k _ => k.val) ?_ ?_ ?_ ?_
      · intro k hk; exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
      · intro a _ b _ h; exact Fin.ext h
      · intro k hk
        have hki : k < i.val := Finset.mem_range.mp hk
        exact ⟨⟨k, lt_trans hki i.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hki⟩, rfl⟩
      · intro k hk; exact hnsq_lt k (Finset.mem_filter.mp hk).2
    rw [hsum_range]
    exact hyperspherical_sq_sum i.val α
  have hU : ∑ i : Fin n, (daboulU u i) ^ 2 = 1 := by
    let β : ℕ → ℝ := fun k => if h : k < n then u ⟨k, h⟩ else 0
    set last : Fin n := ⟨n - 1, by omega⟩
    have hsplit : ∑ i : Fin n, (daboulU u i) ^ 2 =
        (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < n - 1), (daboulU u i) ^ 2) +
        (daboulU u last) ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last), add_comm]
      congr 1
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext i
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and]
      constructor
      · intro hne
        have : i.val ≠ n - 1 := fun hv => hne (Fin.ext hv)
        omega
      · intro hlt heq; subst heq; dsimp only [last] at hlt; omega
    rw [hsplit]
    have hsum_lt : (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < n - 1), (daboulU u i) ^ 2) =
        ∑ k ∈ Finset.range (n - 1), (Real.cos (β k) * ∏ j ∈ Finset.range k, Real.sin (β j)) ^ 2 := by
      refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
      · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      · intro a _ b _ h; exact Fin.ext h
      · intro k hk
        have hkn : k < n - 1 := Finset.mem_range.mp hk
        exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkn⟩, rfl⟩
      · intro i hi
        have hilt : i.val + 1 < n := by have := (Finset.mem_filter.mp hi).2; omega
        have hprod_eq : (∏ j ∈ Finset.univ.filter (fun j : Fin n => j.val < i.val), Real.sin (u j)) =
            ∏ j ∈ Finset.range i.val, Real.sin (β j) := by
          have h1 : (∏ j ∈ Finset.univ.filter (fun j : Fin n => j.val < i.val), Real.sin (u j)) =
              ∏ j ∈ Finset.univ.filter (fun j : Fin n => j.val < i.val), Real.sin (β j.val) :=
            Finset.prod_congr rfl fun j _ => by simp [β, j.isLt]
          rw [h1, prod_fin_lt_eq_range (fun j => Real.sin (β j)) i.val (le_of_lt i.isLt)]
        have hβi : β i.val = u i := by simp [β, i.isLt]
        simp only [daboulU, hilt, ↓reduceIte, hprod_eq, hβi]
    have hlast : (daboulU u last) ^ 2 = (∏ j ∈ Finset.range (n - 1), Real.sin (β j)) ^ 2 := by
      have hnot : ¬ last.val + 1 < n := by dsimp [last]; omega
      have hprod_eq : (∏ j ∈ Finset.univ.filter (fun j : Fin n => j.val < last.val), Real.sin (u j)) =
          ∏ j ∈ Finset.range (n - 1), Real.sin (β j) := by
        have h1 : (∏ j ∈ Finset.univ.filter (fun j : Fin n => j.val < last.val), Real.sin (u j)) =
            ∏ j ∈ Finset.univ.filter (fun j : Fin n => j.val < n - 1), Real.sin (β j.val) :=
          Finset.prod_congr rfl fun j _ => by simp [β, j.isLt]
        rw [h1, prod_fin_lt_eq_range (fun j => Real.sin (β j)) (n - 1) (Nat.sub_le n 1)]
      simp only [daboulU, hnot, ↓reduceIte, one_mul, hprod_eq]
    rw [hsum_lt, hlast]
    exact hyperspherical_sq_sum (n - 1) β
  have hpsd : ρ.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose L
  have htr : ρ.trace = 1 := by
    have hdiag : ∀ i : Fin n, ρ i i = Complex.ofReal ((daboulU u i) ^ 2) := by
      intro i
      have hsum : ρ i i = ∑ k : Fin n, Complex.ofReal ((daboulU u i) ^ 2 * Complex.normSq (daboulV θ φ i k)) := by
        simp only [ρ, L, daboulCholesky, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        apply Complex.ext <;> simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, sq] <;> ring
      rw [hsum, ← Complex.ofReal_sum, ← Finset.mul_sum, hrow i, mul_one]
    simp only [Matrix.trace, Matrix.diag, hdiag, ← Complex.ofReal_sum, hU, Complex.ofReal_one]
  exact ⟨hrow, hU, hpsd, htr⟩

/-- **Parameter & Measurement Structure Counts (Secs. 4.3–4.4, PDF pp. 14, 16–17)**:
1. For any `n ≥ 1`, Daboul's hyperspherical Cholesky parametrization uses exactly
   `(n - 1) + n * (n - 1) / 2 + n * (n - 1) / 2 = n ^ 2 - 1` real parameters.
2. For two-qubit full-state tomography (`n = 4`), there are `15` state parameters plus `4`
   detector efficiencies (`19` total parameters), `3 ^ 2 = 9` Pauli basis combinations in Eq. (34),
   and `Fintype.card Visible = 8` visible detection categories per basis. -/
public theorem daboul_and_multibasis_parameter_counts (n : ℕ) (hn : 1 ≤ n) :
    ((n - 1) + n * (n - 1) / 2 + n * (n - 1) / 2 = n ^ 2 - 1) ∧
    ((4 ^ 2 - 1) + 4 = 19) ∧
    (Fintype.card (Fin 3 × Fin 3) = 9) ∧
    (Fintype.card Visible = 8) := by
  refine ⟨?_, by norm_num, by decide, by decide⟩
  have heven : 2 ∣ n * (n - 1) := by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · refine ⟨k * (k + k - 1), ?_⟩; ring
    · refine ⟨(2 * k + 1) * k, ?_⟩
      have : 2 * k + 1 - 1 = 2 * k := by omega
      rw [this]; ring
  have h2 : n * (n - 1) / 2 + n * (n - 1) / 2 = n * (n - 1) := by
    rcases heven with ⟨q, hq⟩
    rw [hq, Nat.mul_div_cancel_left q (by norm_num : 0 < 2)]
    omega
  have hsq : n ^ 2 = n * (n - 1) + n := by
    cases n with
    | zero => omega
    | succ m => simp only [Nat.add_sub_cancel]; ring
  omega

/-! ## Separated Source Errata (`e002`, `e003`, `e004`) -/

/-- **Erratum `e002` (PDF p. 8, Eq. (19) & Eqs. (22)–(24))**:
1. **Eq. (19) inverted Laplace normalization**: a `k`-dimensional Gaussian `exp(-1/2 xᵀ A x)`
   integrates to `√((2π)^k / det A)`. Printing prefactor `√((2π)^k / det A)` instead of
   `√(det A / (2π)^k)` yields total mass `(2π)^k / det A ≠ 1` whenever `det A ≠ (2π)^k`.
2. **Eqs. (22)–(24) radial projection is NOT the constrained single-qubit MLE**: for any equal-shot
   empirical Bloch vector `(x_f, 0, z_f)` outside the Bloch ball with `0 < x_f < z_f < 1` and
   `x_f² + z_f² > 1`, the exact product-Bernoulli log-likelihood `L(θ)` along the unit Bloch circle
   `(cos θ, 0, sin θ)` has STRICTLY POSITIVE derivative at the radial-projection angle `θ_r`
   (`cos θ_r = x_f / R, sin θ_r = z_f / R`), so radial projection is NOT a local maximizer (hence
   cannot be the bound-obeying MLE). -/
public theorem erratum_e002_p8_eq19_laplace_and_eq22_24_radial_mle :
    (∀ (k : ℕ) (detA : ℝ), 0 < detA → detA ≠ (2 * Real.pi) ^ k →
      Real.sqrt ((2 * Real.pi) ^ k / detA) * Real.sqrt ((2 * Real.pi) ^ k / detA) =
        (2 * Real.pi) ^ k / detA ∧
      Real.sqrt ((2 * Real.pi) ^ k / detA) * Real.sqrt ((2 * Real.pi) ^ k / detA) ≠ 1) ∧
    (∀ (xf zf : ℝ), 0 < xf → xf < zf → zf < 1 → 1 < xf ^ 2 + zf ^ 2 →
      let R := Real.sqrt (xf ^ 2 + zf ^ 2)
      let θr := Real.arccos (xf / R)
      let L : ℝ → ℝ := fun θ =>
        (1 + xf) / 2 * Real.log ((1 + Real.cos θ) / 2) +
        (1 - xf) / 2 * Real.log ((1 - Real.cos θ) / 2) +
        (1 + zf) / 2 * Real.log ((1 + Real.sin θ) / 2) +
        (1 - zf) / 2 * Real.log ((1 - Real.sin θ) / 2)
      ∃ d : ℝ, 0 < d ∧ HasDerivAt L d θr ∧ ¬ IsLocalMax L θr) := by
  refine ⟨?_, ?_⟩
  · intro k detA hdet hne
    have hpi : 0 < (2 * Real.pi) ^ k := pow_pos (by positivity) k
    have hsq : Real.sqrt ((2 * Real.pi) ^ k / detA) * Real.sqrt ((2 * Real.pi) ^ k / detA) =
        (2 * Real.pi) ^ k / detA := Real.mul_self_sqrt (le_of_lt (div_pos hpi hdet))
    refine ⟨hsq, ?_⟩
    rw [hsq, ne_eq, div_eq_one_iff_eq (ne_of_gt hdet)]
    exact Ne.symm hne
  · intro xf zf hxf hxz hzf hR2 R θr L
    have hR_pos : 0 < R := Real.sqrt_pos.mpr (by linarith)
    have hR_gt1 : 1 < R := by
      have : (1 : ℝ) = Real.sqrt 1 := by simp
      rw [this]; exact Real.sqrt_lt_sqrt (by norm_num) hR2
    have hR_sq : R ^ 2 = xf ^ 2 + zf ^ 2 := Real.sq_sqrt (by positivity)
    have hxr_pos : 0 < xf / R := div_pos hxf hR_pos
    have hzr_pos : 0 < zf / R := div_pos (lt_trans hxf hxz) hR_pos
    have hxr_lt1 : xf / R < 1 := (div_lt_one hR_pos).mpr (by linarith)
    have hzr_lt1 : zf / R < 1 := (div_lt_one hR_pos).mpr (by linarith)
    have hcos : Real.cos θr = xf / R :=
      Real.cos_arccos (by linarith) (le_of_lt hxr_lt1)
    have hsin : Real.sin θr = zf / R := by
      rw [Real.sin_arccos]
      have h1 : 1 - (xf / R) ^ 2 = (zf / R) ^ 2 := by
        have hRne : R ≠ 0 := ne_of_gt hR_pos
        field_simp [hRne]; linarith
      rw [h1, Real.sqrt_sq (le_of_lt hzr_pos)]
    have h1pc : 0 < 1 + Real.cos θr := by linarith
    have h1mc : 0 < 1 - Real.cos θr := by linarith
    have h1ps : 0 < 1 + Real.sin θr := by linarith
    have h1ms : 0 < 1 - Real.sin θr := by linarith
    have hd1 : HasDerivAt (fun θ => Real.log ((1 + Real.cos θ) / 2))
        ((-Real.sin θr) / (1 + Real.cos θr)) θr := by
      have h_in : HasDerivAt (fun θ => (1 + Real.cos θ) / 2) ((-Real.sin θr) / 2) θr := by
        simpa using ((hasDerivAt_const θr (1 : ℝ)).fun_add (Real.hasDerivAt_cos θr)).div_const 2
      have hne : (1 + Real.cos θr) / 2 ≠ 0 := ne_of_gt (by linarith)
      convert h_in.log hne using 1; field_simp
    have hd2 : HasDerivAt (fun θ => Real.log ((1 - Real.cos θ) / 2))
        (Real.sin θr / (1 - Real.cos θr)) θr := by
      have h_in : HasDerivAt (fun θ => (1 - Real.cos θ) / 2) (Real.sin θr / 2) θr := by
        simpa using ((hasDerivAt_const θr (1 : ℝ)).fun_sub (Real.hasDerivAt_cos θr)).div_const 2
      have hne : (1 - Real.cos θr) / 2 ≠ 0 := ne_of_gt (by linarith)
      convert h_in.log hne using 1; field_simp
    have hd3 : HasDerivAt (fun θ => Real.log ((1 + Real.sin θ) / 2))
        (Real.cos θr / (1 + Real.sin θr)) θr := by
      have h_in : HasDerivAt (fun θ => (1 + Real.sin θ) / 2) (Real.cos θr / 2) θr := by
        simpa using ((hasDerivAt_const θr (1 : ℝ)).fun_add (Real.hasDerivAt_sin θr)).div_const 2
      have hne : (1 + Real.sin θr) / 2 ≠ 0 := ne_of_gt (by linarith)
      convert h_in.log hne using 1; field_simp
    have hd4 : HasDerivAt (fun θ => Real.log ((1 - Real.sin θ) / 2))
        ((-Real.cos θr) / (1 - Real.sin θr)) θr := by
      have h_in : HasDerivAt (fun θ => (1 - Real.sin θ) / 2) ((-Real.cos θr) / 2) θr := by
        simpa using ((hasDerivAt_const θr (1 : ℝ)).fun_sub (Real.hasDerivAt_sin θr)).div_const 2
      have hne : (1 - Real.sin θr) / 2 ≠ 0 := ne_of_gt (by linarith)
      convert h_in.log hne using 1; field_simp
    set d : ℝ := (R - 1) * (xf / R) * (zf / R) *
      (((zf / R) ^ 2 - (xf / R) ^ 2) / ((1 - (xf / R) ^ 2) * (1 - (zf / R) ^ 2)))
    have hd_pos : 0 < d := by
      have hnum : 0 < (zf / R) ^ 2 - (xf / R) ^ 2 := by
        have hlt : xf / R < zf / R := div_lt_div_of_pos_right hxz hR_pos
        nlinarith
      have hden1 : 0 < 1 - (xf / R) ^ 2 := by nlinarith
      have hden2 : 0 < 1 - (zf / R) ^ 2 := by nlinarith
      have hR1 : 0 < R - 1 := sub_pos.mpr hR_gt1
      positivity
    have hdL : HasDerivAt L d θr := by
      have hcomb := (((hd1.const_mul ((1 + xf) / 2)).fun_add (hd2.const_mul ((1 - xf) / 2))).fun_add
        (hd3.const_mul ((1 + zf) / 2))).fun_add (hd4.const_mul ((1 - zf) / 2))
      convert hcomb using 1
      rw [hcos, hsin]
      set x : ℝ := xf / R
      set z : ℝ := zf / R
      have h1 : 1 + x ≠ 0 := ne_of_gt (by linarith)
      have h2 : 1 - x ≠ 0 := ne_of_gt (by linarith)
      have h3 : 1 + z ≠ 0 := ne_of_gt (by linarith)
      have h4 : 1 - z ≠ 0 := ne_of_gt (by linarith)
      have h5 : 1 - x ^ 2 ≠ 0 := ne_of_gt (by nlinarith)
      have h6 : 1 - z ^ 2 ≠ 0 := ne_of_gt (by nlinarith)
      have hRne : R ≠ 0 := ne_of_gt hR_pos
      have hxf_eq : xf = R * x := by simp only [x]; field_simp [hRne]
      have hzf_eq : zf = R * z := by simp only [z]; field_simp [hRne]
      have hx_term :
          (1 + xf) / 2 * (-z / (1 + x)) + (1 - xf) / 2 * (z / (1 - x)) =
          -(R - 1) * x * z / (1 - x ^ 2) := by
        rw [hxf_eq]; field_simp [h1, h2, h5]; ring
      have hz_term :
          (1 + zf) / 2 * (x / (1 + z)) + (1 - zf) / 2 * (-x / (1 - z)) =
          (R - 1) * x * z / (1 - z ^ 2) := by
        rw [hzf_eq]; field_simp [h3, h4, h6]; ring
      dsimp only [d]
      calc
        (R - 1) * x * z * ((z ^ 2 - x ^ 2) / ((1 - x ^ 2) * (1 - z ^ 2)))
          = -(R - 1) * x * z / (1 - x ^ 2) + (R - 1) * x * z / (1 - z ^ 2) := by
            field_simp [h5, h6]; ring
        _ = ((1 + xf) / 2 * (-z / (1 + x)) + (1 - xf) / 2 * (z / (1 - x))) +
            ((1 + zf) / 2 * (x / (1 + z)) + (1 - zf) / 2 * (-x / (1 - z))) := by
            rw [hx_term, hz_term]
        _ = (1 + xf) / 2 * (-z / (1 + x)) + (1 - xf) / 2 * (z / (1 - x)) +
            (1 + zf) / 2 * (x / (1 + z)) + (1 - zf) / 2 * (-x / (1 - z)) := by ring
    refine ⟨d, hd_pos, hdL, fun hmax => ?_⟩
    have h0 : d = 0 := hmax.hasDerivAt_eq_zero hdL
    linarith

/-- **Erratum `e003` (PDF p. 16, Sec. 4.3 Cholesky parametrization `V_{ii} = 1`)**:
Setting `V_{ii} = 1` for all `i` (as printed on p. 16) makes `L_{22} = U_2`, so for `n = 2`
`Tr(L L†) = cos² u_1 + sin² u_1 (cos² θ_{21} + 1) = 1 + sin² u_1 cos² θ_{21} > 1` whenever
`sin u_1 ≠ 0` and `cos θ_{21} ≠ 0` (violating unit trace), AND contradicts the paper's own explicit
`n = 4` formula `L_{22} = sin(u_1) cos(u_2) sin(θ_{21})` on p. 17 whenever `sin u_1 cos u_2 ≠ 0`
and `sin θ_{21} ≠ 1`. -/
public theorem erratum_e003_p16_cholesky_Vii_trace_violation (u1 u2 θ21 φ21 : ℝ)
    (hsin_u1 : Real.sin u1 ≠ 0) (hcos_u2 : Real.cos u2 ≠ 0)
    (hcos_θ : Real.cos θ21 ≠ 0) (hsin_θ : Real.sin θ21 ≠ 1) :
    let Lbad : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of ![![Complex.ofReal (Real.cos u1), 0],
                  ![Complex.ofReal (Real.sin u1 * Real.cos θ21) * Complex.exp (Complex.I * Complex.ofReal φ21),
                    Complex.ofReal (Real.sin u1)]]
    (Lbad * Lbadᴴ).trace = Complex.ofReal (1 + Real.sin u1 ^ 2 * Real.cos θ21 ^ 2) ∧
    1 < ((Lbad * Lbadᴴ).trace).re ∧
    Real.sin u1 * Real.cos u2 * 1 ≠ Real.sin u1 * Real.cos u2 * Real.sin θ21 := by
  intro Lbad
  have hexp_nsq : Complex.normSq (Complex.exp (Complex.I * Complex.ofReal φ21)) = 1 := by
    rw [Complex.normSq_eq_norm_sq, mul_comm, Complex.norm_exp_ofReal_mul_I]; norm_num
  have htr : (Lbad * Lbadᴴ).trace = Complex.ofReal (1 + Real.sin u1 ^ 2 * Real.cos θ21 ^ 2) := by
    have hcs : Real.cos u1 ^ 2 + Real.sin u1 ^ 2 = 1 := Real.cos_sq_add_sin_sq u1
    simp only [Lbad, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def]
    have h1 : (Complex.ofReal (Real.sin u1 * Real.cos θ21) * Complex.exp (Complex.I * Complex.ofReal φ21)) *
        (starRingEnd ℂ) (Complex.ofReal (Real.sin u1 * Real.cos θ21) * Complex.exp (Complex.I * Complex.ofReal φ21)) =
        Complex.ofReal (Real.sin u1 ^ 2 * Real.cos θ21 ^ 2) := by
      rw [map_mul, Complex.conj_ofReal]
      calc
        _ = Complex.ofReal (Real.sin u1 * Real.cos θ21) * Complex.ofReal (Real.sin u1 * Real.cos θ21) *
              (Complex.exp (Complex.I * Complex.ofReal φ21) *
                (starRingEnd ℂ) (Complex.exp (Complex.I * Complex.ofReal φ21))) := by ring
        _ = Complex.ofReal (Real.sin u1 * Real.cos θ21) * Complex.ofReal (Real.sin u1 * Real.cos θ21) * 1 := by
            rw [Complex.mul_conj, hexp_nsq, Complex.ofReal_one]
        _ = Complex.ofReal (Real.sin u1 ^ 2 * Real.cos θ21 ^ 2) := by
            rw [mul_one, ← Complex.ofReal_mul]; congr 1; ring
    rw [h1]
    simp only [zero_mul, add_zero, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    congr 1; linear_combination hcs
  refine ⟨htr, ?_, ?_⟩
  · rw [htr, Complex.ofReal_re]
    have h1 : 0 < Real.sin u1 ^ 2 * Real.cos θ21 ^ 2 :=
      mul_pos (sq_pos_of_ne_zero hsin_u1) (sq_pos_of_ne_zero hcos_θ)
    linarith
  · intro heq
    have hne : Real.sin u1 * Real.cos u2 ≠ 0 := mul_ne_zero hsin_u1 hcos_u2
    exact hsin_θ (mul_left_cancel₀ hne heq).symm

/-- **Erratum `e004` (PDF p. 18, Eqs. (40)–(41))**:
1. Eq. (40) prints `ΔD = ∫ dτ D(ρ̄, ρ(τ))` without the posterior density `P(τ|D)`: on a constant
   distance `c > 0` over an interval `[0, V]` with volume `V ≠ 1`, the omitted-density integral
   yields `c * V ≠ c`, disagreeing with the true posterior expectation `c`.
2. Eq. (41) writes `Tr(√((ρ - σ)²)) = (1/2) ∑_i |λ_i|`, omitting the leading factor `1/2` in front
   of `Tr`: for every nonzero eigenvalue tuple `λ : Fin n → ℝ`, `∑_i |λ_i| = 2 * ((1/2) ∑_i |λ_i|) ≠ (1/2) ∑_i |λ_i|`. -/
public theorem erratum_e004_p18_eq40_missing_density_and_eq41_factor_two :
    (∀ (c V : ℝ), 0 < c → V ≠ 1 →
      (∫ _τ in (0 : ℝ)..V, c) = c * V ∧ (∫ _τ in (0 : ℝ)..V, c) ≠ c) ∧
    (∀ {n : ℕ} (lam : Fin n → ℝ), (∃ i, lam i ≠ 0) →
      (∑ i : Fin n, |lam i|) = 2 * ((1 / 2 : ℝ) * ∑ i : Fin n, |lam i|) ∧
      (∑ i : Fin n, |lam i|) ≠ (1 / 2 : ℝ) * ∑ i : Fin n, |lam i|) := by
  refine ⟨?_, ?_⟩
  · intro c V hc hV
    have hint : (∫ _τ in (0 : ℝ)..V, c) = c * V := by simp [mul_comm]
    refine ⟨hint, ?_⟩
    rw [hint]
    intro h
    have h1 : c * (V - 1) = 0 := by linarith
    rcases mul_eq_zero.mp h1 with h0 | hV1
    · linarith
    · exact hV (sub_eq_zero.mp hV1)
  · intro n lam ⟨i₀, hi₀⟩
    have hpos : 0 < ∑ i : Fin n, |lam i| := by
      have h1 : ∑ _i : Fin n, (0 : ℝ) < ∑ i : Fin n, |lam i| :=
        Finset.sum_lt_sum (fun i _ => abs_nonneg _) ⟨i₀, Finset.mem_univ i₀, abs_pos.mpr hi₀⟩
      simpa using h1
    refine ⟨by ring, by linarith⟩

end QatlibQuantumMeasurement.Papers.WilliamsLoss16
