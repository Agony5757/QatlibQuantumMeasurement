module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Topology.Order.IntermediateValue
public import QatlibQuantumMeasurement.Papers.Fujiwara16.Logit

/-!
# Fujiwara & Yamagata (2016), arXiv:1608.07983v1:
# Information Geometry of Qubit State Tomography

This module completes the remaining formalization targets (`c002`) of
*Data processing for qubit state tomography: An information geometric approach* (`1608.07983v1`):

1. **Exponential family, dual potentials, KL divergence, and Fisher metric (Sec. II, Lemmas 1–4, Eq. (19))**:
   - Exact exponential-family representation of product-Bernoulli tomography `prodBernProb`,
     potentials `ψ(θ)` and `ϕ(η)`, canonical divergence = KL divergence (`lemma3_canonical_divergence_eq_kl`),
     and exact diagonal Fisher information metric `g_{ij}(ξ) = δ_{ij} / (1 - ξ_i²)` (`lemma4_fisher_metric_eq`).
2. **Randomized tomography foliation and Pythagorean theorem (Sec. III, Lemmas 5–7)**:
   - Exact nuisance-parameter factorization (`lemma6_dual_theta_nuisance_independence`) and
     Pythagorean KL decomposition (`lemma7_randomized_pythagorean`) reducing randomized tomography
     to the weighted KL objective on the slice `M(s_hat)`.
3. **Theorems 1 & 2 (Geometric MLE projection and unique global optimality on the Bloch ball)**:
   - Strict convexity of `ξ ↦ bernKL a ξ` on `(-1, 1)` (`bernKL_strict_convex_ineq`),
     exact `g`-orthogonality of the `∇^{(m)}`-geodesic to the Bloch sphere, and proof that the
     solution of Eqs. (24)–(25) is the **unique global minimizer** of the weighted KL divergence
     over the entire Bloch ball (`theorem2_bloch_mle_unique_global_minimizer`).
4. **Sec. IV exact trigonometric cubic solver and root-finding guarantee (Eqs. (26)–(27))**:
   - Proves that Eq. (26) satisfies `x(1 - x²) = μ(a - x)` uniquely in `(-1, 1)`
     (`cubicRoot_solves_and_unique`), strict monotonicity in `μ`, and existence & uniqueness of
     `λ* > 0` solving Eq. (27) whenever `‖xi_hat‖ > 1` (`theorem_eq27_exists_unique_lambda`),
     giving full unconditional existence and uniqueness of the MLE (`theorem2_mle_exists_unique`).
5. **Source Errata (`e001`, `e002`, `e003`)**:
   - `e001` (p. 12): printed 4th entry `s₂ (1 - ξ₁) / 2` in `p_{(s,ξ)}` violates probability normalization;
   - `e002` (p. 16): printed dual connection `g̃(∇̃^{(e)}_X Y, Z) := X g̃(Y, Z) - g̃(Y, ∇̃^{(e)}_X Z)`
     uses `∇̃^{(e)}` on both sides instead of `∇̃^{(m)}`, forcing metric-compatibility (`Γ = ξ/(1-ξ²)`)
     contradicting the true dual Christoffel symbol (`2ξ/(1-ξ²)`);
   - `e003` (p. 17): Eq. (26) stated for all `a ∈ (-1, 1)` without excluding `a = 0`, where `27 μ² a² = 0`.
-/

namespace QatlibQuantumMeasurement.Papers.Fujiwara16

open scoped BigOperators

/-! ## Section II: Exponential Family, Dual Potentials, KL Divergence, and Fisher Metric -/

/-- Single-axis Pauli outcome probability `p_ξ(±1) = (1 ± ξ) / 2`. -/
public noncomputable def bernProb (ξ : ℝ) (b : Bool) : ℝ :=
  if b then (1 + ξ) / 2 else (1 - ξ) / 2

/-- Product-Bernoulli distribution `p_ξ(ω)` across `k` independent binary observables. -/
public noncomputable def prodBernProb {k : ℕ} (ξ : Fin k → ℝ) (ω : Fin k → Bool) : ℝ :=
  ∏ i : Fin k, bernProb (ξ i) (ω i)

/-- Exponential-family cumulant potential `ψ(θ) = ∑_i log(1 + e^{θ_i})` (Sec. II.B). -/
public noncomputable def potentialPsi {k : ℕ} (θ : Fin k → ℝ) : ℝ :=
  ∑ i : Fin k, Real.log (1 + Real.exp (θ i))

/-- Dual negative-entropy potential `ϕ(η) = ∑_i [η_i log η_i + (1 - η_i) log(1 - η_i)]`. -/
public noncomputable def potentialPhi {k : ℕ} (η : Fin k → ℝ) : ℝ :=
  ∑ i : Fin k, (η i * Real.log (η i) + (1 - η i) * Real.log (1 - η i))

/-- Single-coordinate Bernoulli KL divergence `D(Bern((1+a)/2) ‖ Bern((1+ξ)/2))`. -/
public noncomputable def bernKL (a ξ : ℝ) : ℝ :=
  ((1 + a) / 2) * Real.log (((1 + a) / 2) / ((1 + ξ) / 2)) +
  ((1 - a) / 2) * Real.log (((1 - a) / 2) / ((1 - ξ) / 2))

/-- Weighted Bernoulli KL objective `∑_i s_i D(a_i ‖ ξ_i)` of Theorems 1–2. -/
public noncomputable def weightedKL {k : ℕ} (s a ξ : Fin k → ℝ) : ℝ :=
  ∑ i : Fin k, s i * bernKL (a i) (ξ i)

private theorem bernProb_pos {ξ : ℝ} (hξ : -1 < ξ ∧ ξ < 1) (b : Bool) : 0 < bernProb ξ b := by
  cases b <;> simp [bernProb] <;> linarith

private theorem bernProb_eq_exp_logit {ξ : ℝ} (hξ : -1 < ξ ∧ ξ < 1) (b : Bool) :
    bernProb ξ b =
      Real.exp (logit ξ * (if b then (1 : ℝ) else 0) - Real.log (1 + Real.exp (logit ξ))) := by
  have h1p : 0 < 1 + ξ := by linarith
  have h1m : 0 < 1 - ξ := by linarith
  have hexp : Real.exp (logit ξ) = (1 + ξ) / (1 - ξ) := by
    unfold logit
    exact Real.exp_log (div_pos h1p h1m)
  have hdenom : 1 + Real.exp (logit ξ) = 2 / (1 - ξ) := by
    rw [hexp]; field_simp [ne_of_gt h1m]; ring
  have hdenom_pos : 0 < 1 + Real.exp (logit ξ) := by positivity
  rw [Real.exp_sub, Real.exp_log hdenom_pos]
  cases b
  · simp only [bernProb, Bool.false_eq_true, ↓reduceIte, mul_zero, Real.exp_zero, hdenom]
    field_simp [ne_of_gt h1m]
  · simp only [bernProb, ↓reduceIte, mul_one, hexp]
    field_simp [ne_of_gt h1m]
    ring

/-- **Exponential-family factorization (Sec. II.B, Eqs. (6)–(9))**:
`p_ξ(ω) = exp(∑_i θ^i F_i(ω) - ψ(θ))` with `θ^i = logit(ξ_i)` and `ψ(θ) = ∑_i log(1 + e^{θ^i})`. -/
public theorem prodBernProb_eq_exp_family {k : ℕ} (ξ : Fin k → ℝ)
    (hξ : ∀ i, -1 < ξ i ∧ ξ i < 1) (ω : Fin k → Bool) :
    prodBernProb ξ ω =
      Real.exp ((∑ i : Fin k, logit (ξ i) * (if ω i then (1 : ℝ) else 0)) -
        potentialPsi (fun i => logit (ξ i))) := by
  unfold prodBernProb potentialPsi
  rw [← Finset.sum_sub_distrib, Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ => bernProb_eq_exp_logit (hξ i) (ω i)

/-- **Dual potential derivative `∂ψ/∂θ = η = e^θ / (1 + e^θ)`** (Sec. II.B). -/
public theorem hasDerivAt_log_one_add_exp (θ : ℝ) :
    HasDerivAt (fun t : ℝ => Real.log (1 + Real.exp t))
      (Real.exp θ / (1 + Real.exp θ)) θ := by
  have hpos : 1 + Real.exp θ ≠ 0 := by positivity
  have h1 : HasDerivAt (fun t : ℝ => 1 + Real.exp t) (Real.exp θ) θ := by
    convert (hasDerivAt_const θ (1 : ℝ)).add (Real.hasDerivAt_exp θ) using 1
    ring
  exact h1.log hpos

/-- **Dual potential derivative `∂ϕ/∂η = log(η / (1 - η)) = θ`** on `(0, 1)`. -/
public theorem hasDerivAt_negBinaryEntropy {η : ℝ} (h0 : 0 < η) (h1 : η < 1) :
    HasDerivAt (fun t : ℝ => t * Real.log t + (1 - t) * Real.log (1 - t))
      (Real.log (η / (1 - η))) η := by
  have hη0 : η ≠ 0 := ne_of_gt h0
  have h1η0 : 1 - η ≠ 0 := ne_of_gt (by linarith)
  have hd1 : HasDerivAt (fun t : ℝ => t * Real.log t) (1 * Real.log η + η * η⁻¹) η :=
    (hasDerivAt_id η).mul (Real.hasDerivAt_log hη0)
  have hd2_inner : HasDerivAt (fun t : ℝ => 1 - t) (-1) η := by
    simpa [zero_sub] using (hasDerivAt_const η (1 : ℝ)).fun_sub (hasDerivAt_id η)
  have hd2_log : HasDerivAt (fun t : ℝ => Real.log (1 - t)) ((-1) / (1 - η)) η :=
    hd2_inner.log h1η0
  have hd2 : HasDerivAt (fun t : ℝ => (1 - t) * Real.log (1 - t))
      ((-1) * Real.log (1 - η) + (1 - η) * ((-1) / (1 - η))) η :=
    hd2_inner.mul hd2_log
  have hsum := hd1.add hd2
  convert hsum using 1
  rw [Real.log_div hη0 h1η0]
  field_simp [hη0, h1η0]
  ring

private theorem single_canonical_divergence_eq_bernKL {a ξ : ℝ}
    (ha : -1 < a ∧ a < 1) (hξ : -1 < ξ ∧ ξ < 1) :
    Real.log (1 + Real.exp (logit ξ)) +
      (((1 + a) / 2) * Real.log ((1 + a) / 2) + (1 - (1 + a) / 2) * Real.log (1 - (1 + a) / 2)) -
      logit ξ * ((1 + a) / 2) = bernKL a ξ := by
  have h1pa : 0 < 1 + a := by linarith
  have h1ma : 0 < 1 - a := by linarith
  have h1pξ : 0 < 1 + ξ := by linarith
  have h1mξ : 0 < 1 - ξ := by linarith
  have h_one_sub : 1 - (1 + a) / 2 = (1 - a) / 2 := by ring
  rw [h_one_sub]
  have hexp : Real.exp (logit ξ) = (1 + ξ) / (1 - ξ) := by
    unfold logit; exact Real.exp_log (div_pos h1pξ h1mξ)
  have h1add : 1 + Real.exp (logit ξ) = 2 / (1 - ξ) := by
    rw [hexp]; field_simp [ne_of_gt h1mξ]; ring
  rw [h1add]
  unfold bernKL logit
  have hcancel1 : ((1 + a) / 2) / ((1 + ξ) / 2) = (1 + a) / (1 + ξ) := by field_simp
  have hcancel2 : ((1 - a) / 2) / ((1 - ξ) / 2) = (1 - a) / (1 - ξ) := by field_simp
  rw [hcancel1, hcancel2,
    Real.log_div (by positivity) (ne_of_gt h1mξ),
    Real.log_div (ne_of_gt h1pξ) (ne_of_gt h1mξ),
    Real.log_div (ne_of_gt h1pa) (ne_of_gt h1pξ),
    Real.log_div (ne_of_gt h1ma) (ne_of_gt h1mξ),
    Real.log_div (ne_of_gt h1pa) (by norm_num : (2 : ℝ) ≠ 0),
    Real.log_div (ne_of_gt h1ma) (by norm_num : (2 : ℝ) ≠ 0)]
  ring

/-- **Lemma 3 (Canonical divergence = KL divergence, Sec. II.B)**:
For `a, ξ ∈ (-1, 1)^k`, the dually-flat canonical divergence
`ψ(θ(ξ)) + ϕ(η(a)) - ∑ θ^i(ξ) η_i(a)` equals the sum of Bernoulli KL divergences
`∑_i bernKL (a_i) (ξ_i)`. -/
public theorem lemma3_canonical_divergence_eq_kl {k : ℕ} (a ξ : Fin k → ℝ)
    (ha : ∀ i, -1 < a i ∧ a i < 1) (hξ : ∀ i, -1 < ξ i ∧ ξ i < 1) :
    potentialPsi (fun i => logit (ξ i)) +
      potentialPhi (fun i => (1 + a i) / 2) -
      ∑ i : Fin k, logit (ξ i) * ((1 + a i) / 2) =
    ∑ i : Fin k, bernKL (a i) (ξ i) := by
  unfold potentialPsi potentialPhi
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => single_canonical_divergence_eq_bernKL (ha i) (hξ i)

/-- **Lemma 4 / Eq. (19) (Fisher information metric in Stokes coordinates)**:
For `ξ ∈ (-1, 1)`, the single-coordinate score `∂/∂ξ log p_ξ(b)` is `1 / (1 + ξ)` for `b = true`
and `-1 / (1 - ξ)` for `b = false`, with zero expectation and exact Fisher information
`g(ξ) = E_ξ[(∂_ξ log p_ξ)²] = 1 / (1 - ξ²)`. -/
public theorem lemma4_fisher_metric_eq {ξ : ℝ} (hξ : -1 < ξ ∧ ξ < 1) :
    HasDerivAt (fun t => Real.log (bernProb t true)) (1 / (1 + ξ)) ξ ∧
    HasDerivAt (fun t => Real.log (bernProb t false)) (-(1 / (1 - ξ))) ξ ∧
    bernProb ξ true * (1 / (1 + ξ)) + bernProb ξ false * (-(1 / (1 - ξ))) = 0 ∧
    bernProb ξ true * (1 / (1 + ξ)) ^ 2 + bernProb ξ false * (-(1 / (1 - ξ))) ^ 2 =
      1 / (1 - ξ ^ 2) := by
  have h1p : 0 < 1 + ξ := by linarith
  have h1m : 0 < 1 - ξ := by linarith
  have h1p0 : 1 + ξ ≠ 0 := ne_of_gt h1p
  have h1m0 : 1 - ξ ≠ 0 := ne_of_gt h1m
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hlin : HasDerivAt (fun t : ℝ => (1 + t) / 2) (1 / 2) ξ := by
      have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 ξ := by
        simpa [zero_add] using (hasDerivAt_const ξ (1 : ℝ)).fun_add (hasDerivAt_id ξ)
      exact h1.div_const 2
    have hlog := hlin.log (show (1 + ξ) / 2 ≠ 0 by positivity)
    have hfun : (fun t => Real.log (bernProb t true)) = fun t => Real.log ((1 + t) / 2) := by
      funext t; simp [bernProb]
    rw [hfun]
    convert hlog using 1
    field_simp [h1p0]
  · have hlin : HasDerivAt (fun t : ℝ => (1 - t) / 2) (-(1 / 2)) ξ := by
      have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) ξ := by
        simpa [zero_sub] using (hasDerivAt_const ξ (1 : ℝ)).fun_sub (hasDerivAt_id ξ)
      simpa [neg_div] using h1.div_const 2
    have hlog := hlin.log (show (1 - ξ) / 2 ≠ 0 by positivity)
    have hfun : (fun t => Real.log (bernProb t false)) = fun t => Real.log ((1 - t) / 2) := by
      funext t; simp [bernProb]
    rw [hfun]
    convert hlog using 1
    field_simp [h1m0]
  · simp only [bernProb, ↓reduceIte, Bool.false_eq_true]
    field_simp [h1p0, h1m0]
    ring
  · simp only [bernProb, ↓reduceIte, Bool.false_eq_true]
    have hsq : 1 - ξ ^ 2 ≠ 0 := by nlinarith
    field_simp [h1p0, h1m0, hsq]
    ring

/-! ## Section III: Randomized Tomography Foliation and Pythagorean Theorem (Lemmas 5–7) -/

/-- Six-outcome randomized tomography probability distribution `p_{(s, ξ)}(σ_i, ±1) = s_i (1 ± ξ_i)/2`
(repaired Sec. III, p. 12). -/
public noncomputable def randTomoProb (s ξ : Fin 3 → ℝ) (ω : Fin 3 × Bool) : ℝ :=
  s ω.1 * bernProb (ξ ω.1) ω.2

/-- Normalization of `randTomoProb`: `∑_ω p_{(s, ξ)}(ω) = 1` whenever `∑_i s_i = 1`. -/
public theorem randTomoProb_sum_one (s ξ : Fin 3 → ℝ) (hs : ∑ i : Fin 3, s i = 1) :
    ∑ ω : Fin 3 × Bool, randTomoProb s ξ ω = 1 := by
  rw [Fintype.sum_prod_type]
  have hinner : ∀ i : Fin 3, ∑ b : Bool, randTomoProb s ξ (i, b) = s i := by
    intro i
    simp only [Fintype.sum_bool, randTomoProb, bernProb, ↓reduceIte, Bool.false_eq_true]
    ring
  simp_rw [hinner]
  exact hs

/-- **Lemma 6 (Nuisance-parameter independence of exponential coordinates, Sec. III)**:
For every axis `i ∈ Fin 3`, the log-odds `log(p_{(s,ξ)}(i, +1) / p_{(s,ξ)}(i, -1))` equals
`logit (ξ i)` independently of the sampling weights `s`, establishing that the fibers `E(ξ)` are
`∇^{(e)}`-autoparallel. -/
public theorem lemma6_dual_theta_nuisance_independence (s ξ : Fin 3 → ℝ)
    (hs : ∀ i, 0 < s i) (hξ : ∀ i, -1 < ξ i ∧ ξ i < 1) (i : Fin 3) :
    Real.log (randTomoProb s ξ (i, true) / randTomoProb s ξ (i, false)) = logit (ξ i) := by
  simp only [randTomoProb, bernProb, ↓reduceIte, Bool.false_eq_true, logit]
  congr 1
  have hsi : s i ≠ 0 := ne_of_gt (hs i)
  have h1m : 1 - ξ i ≠ 0 := ne_of_gt (by linarith [(hξ i).2])
  field_simp [hsi, h1m]

/-- Gibbs' inequality: `∑ s_hat_i log(s_hat_i / s_i) ≥ 0` with equality iff `s = s_hat`. -/
private theorem kl_simplex_nonneg_and_eq_zero_iff {k : ℕ} (s_hat s : Fin k → ℝ)
    (hs_hat : ∀ i, 0 < s_hat i) (hs : ∀ i, 0 < s i)
    (hsum1 : ∑ i : Fin k, s_hat i = 1) (hsum2 : ∑ i : Fin k, s i = 1) :
    0 ≤ ∑ i : Fin k, s_hat i * Real.log (s_hat i / s i) ∧
    (∑ i : Fin k, s_hat i * Real.log (s_hat i / s i) = 0 ↔ s = s_hat) := by
  have hterm : ∀ i : Fin k, s_hat i - s i ≤ s_hat i * Real.log (s_hat i / s i) := by
    intro i
    have hlog := Real.log_le_sub_one_of_pos (div_pos (hs i) (hs_hat i))
    have hneg : Real.log (s i / s_hat i) = -Real.log (s_hat i / s i) := by
      rw [Real.log_div (ne_of_gt (hs i)) (ne_of_gt (hs_hat i)),
        Real.log_div (ne_of_gt (hs_hat i)) (ne_of_gt (hs i))]
      ring
    rw [hneg] at hlog
    have hmul := mul_le_mul_of_nonneg_left (show 1 - s i / s_hat i ≤ Real.log (s_hat i / s i) by linarith)
      (le_of_lt (hs_hat i))
    have hsimp : s_hat i * (1 - s i / s_hat i) = s_hat i - s i := by
      field_simp [ne_of_gt (hs_hat i)]
    linarith
  have hnonneg : 0 ≤ ∑ i : Fin k, s_hat i * Real.log (s_hat i / s i) := by
    have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
    rw [Finset.sum_sub_distrib, hsum1, hsum2, sub_self] at h1
    exact h1
  refine ⟨hnonneg, ⟨?_, ?_⟩⟩
  · intro hzero
    funext i
    have hdiff_zero : ∑ j : Fin k, (s_hat j * Real.log (s_hat j / s j) - (s_hat j - s j)) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hzero, hsum1, hsum2]; ring
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => by linarith [hterm j]).mp hdiff_zero i
      (Finset.mem_univ i)
    have hlog_eq : Real.log (s i / s_hat i) = s i / s_hat i - 1 := by
      have hneg : Real.log (s i / s_hat i) = -Real.log (s_hat i / s i) := by
        rw [Real.log_div (ne_of_gt (hs i)) (ne_of_gt (hs_hat i)),
          Real.log_div (ne_of_gt (hs_hat i)) (ne_of_gt (hs i))]
        ring
      have hsi0 : s_hat i ≠ 0 := ne_of_gt (hs_hat i)
      have hmul : s_hat i * Real.log (s i / s_hat i) = s i - s_hat i := by
        rw [hneg]; linarith
      have : Real.log (s i / s_hat i) = (s i - s_hat i) / s_hat i := (eq_div_iff hsi0).mpr (by linarith)
      rw [this]; field_simp [hsi0]
    have hrat_eq : s i / s_hat i = 1 := by
      by_contra hne
      have hexp_gt : s i / s_hat i < Real.exp (s i / s_hat i - 1) := by
        have h1 := Real.add_one_lt_exp (sub_ne_zero.mpr hne)
        linarith
      rw [← hlog_eq, Real.exp_log (div_pos (hs i) (hs_hat i))] at hexp_gt
      exact lt_irrefl _ hexp_gt
    exact (div_eq_one_iff_eq (ne_of_gt (hs_hat i))).mp hrat_eq
  · rintro rfl
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [div_self (ne_of_gt (hs_hat i)), Real.log_one, mul_zero]

/-- **Lemma 7 (Pythagorean KL decomposition for randomized tomography, Sec. III)**:
`D(p_{(s_hat, xi_hat)} ‖ p_{(s, ξ)}) = weightedKL s_hat xi_hat ξ + D(s_hat ‖ s) ≥ weightedKL s_hat xi_hat ξ`,
with equality if and only if `s = s_hat`. -/
public theorem lemma7_randomized_pythagorean (s_hat s xi_hat ξ : Fin 3 → ℝ)
    (hs_hat : ∀ i, 0 < s_hat i) (hs : ∀ i, 0 < s i)
    (hsum1 : ∑ i : Fin 3, s_hat i = 1) (hsum2 : ∑ i : Fin 3, s i = 1)
    (hxi_hat : ∀ i, -1 < xi_hat i ∧ xi_hat i < 1) (hξ : ∀ i, -1 < ξ i ∧ ξ i < 1) :
    (∑ ω : Fin 3 × Bool, randTomoProb s_hat xi_hat ω * Real.log (randTomoProb s_hat xi_hat ω / randTomoProb s ξ ω)) =
      weightedKL s_hat xi_hat ξ + ∑ i : Fin 3, s_hat i * Real.log (s_hat i / s i) ∧
    weightedKL s_hat xi_hat ξ ≤
      ∑ ω : Fin 3 × Bool, randTomoProb s_hat xi_hat ω * Real.log (randTomoProb s_hat xi_hat ω / randTomoProb s ξ ω) ∧
    ((∑ ω : Fin 3 × Bool, randTomoProb s_hat xi_hat ω * Real.log (randTomoProb s_hat xi_hat ω / randTomoProb s ξ ω)) =
      weightedKL s_hat xi_hat ξ ↔ s = s_hat) := by
  have hdecomp :
      (∑ ω : Fin 3 × Bool, randTomoProb s_hat xi_hat ω * Real.log (randTomoProb s_hat xi_hat ω / randTomoProb s ξ ω)) =
        weightedKL s_hat xi_hat ξ + ∑ i : Fin 3, s_hat i * Real.log (s_hat i / s i) := by
    rw [Fintype.sum_prod_type]
    unfold weightedKL
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Fintype.sum_bool, randTomoProb, bernKL]
    have hsi : s i ≠ 0 := ne_of_gt (hs i)
    have hs_hati : s_hat i ≠ 0 := ne_of_gt (hs_hat i)
    have hp1 : bernProb (xi_hat i) true ≠ 0 := ne_of_gt (bernProb_pos (hxi_hat i) true)
    have hp2 : bernProb (ξ i) true ≠ 0 := ne_of_gt (bernProb_pos (hξ i) true)
    have hm1 : bernProb (xi_hat i) false ≠ 0 := ne_of_gt (bernProb_pos (hxi_hat i) false)
    have hm2 : bernProb (ξ i) false ≠ 0 := ne_of_gt (bernProb_pos (hξ i) false)
    have hlog_t : Real.log ((s_hat i * bernProb (xi_hat i) true) / (s i * bernProb (ξ i) true)) =
        Real.log (s_hat i / s i) + Real.log (bernProb (xi_hat i) true / bernProb (ξ i) true) := by
      rw [mul_div_mul_comm, Real.log_mul (div_ne_zero hs_hati hsi) (div_ne_zero hp1 hp2)]
    have hlog_f : Real.log ((s_hat i * bernProb (xi_hat i) false) / (s i * bernProb (ξ i) false)) =
        Real.log (s_hat i / s i) + Real.log (bernProb (xi_hat i) false / bernProb (ξ i) false) := by
      rw [mul_div_mul_comm, Real.log_mul (div_ne_zero hs_hati hsi) (div_ne_zero hm1 hm2)]
    rw [hlog_t, hlog_f]
    simp only [bernProb, ↓reduceIte, Bool.false_eq_true]
    ring
  rcases kl_simplex_nonneg_and_eq_zero_iff s_hat s hs_hat hs hsum1 hsum2 with ⟨hkl_nonneg, hkl_iff⟩
  refine ⟨hdecomp, by linarith, ?_⟩
  rw [hdecomp]
  constructor
  · intro h; exact hkl_iff.mp (by linarith)
  · intro h; rw [hkl_iff.mpr h, add_zero]

/-! ## Theorems 1 & 2: Strict Convexity, `g`-Orthogonality, and Unique Global MLE Optimality -/

/-- Exact first derivative of `ξ ↦ bernKL a ξ` on `(-1, 1)`: `-(a - ξ) / (1 - ξ²)`. -/
public theorem hasDerivAt_bernKL {a ξ : ℝ} (ha : -1 < a ∧ a < 1) (hξ : -1 < ξ ∧ ξ < 1) :
    HasDerivAt (fun t => bernKL a t) (-(a - ξ) / (1 - ξ ^ 2)) ξ := by
  have h1pa : 0 < 1 + a := by linarith
  have h1ma : 0 < 1 - a := by linarith
  have h1pξ : 0 < 1 + ξ := by linarith
  have h1mξ : 0 < 1 - ξ := by linarith
  have h1p0 : 1 + ξ ≠ 0 := ne_of_gt h1pξ
  have h1m0 : 1 - ξ ≠ 0 := ne_of_gt h1mξ
  have hsq0 : 1 - ξ ^ 2 ≠ 0 := by nlinarith
  have hd1 : HasDerivAt (fun t : ℝ => ((1 + a) / 2) * Real.log (((1 + a) / 2) / ((1 + t) / 2)))
      (((1 + a) / 2) * (-(1 / (1 + ξ)))) ξ := by
    have hinner : HasDerivAt (fun t : ℝ => (1 + a) / (1 + t)) (-(1 + a) / (1 + ξ) ^ 2) ξ := by
      have hden : HasDerivAt (fun t : ℝ => 1 + t) 1 ξ := by
        simpa [zero_add] using (hasDerivAt_const ξ (1 : ℝ)).fun_add (hasDerivAt_id ξ)
      simpa [zero_mul, mul_one, zero_sub] using (hasDerivAt_const ξ (1 + a)).fun_div hden h1p0
    have hlog := hinner.log (div_ne_zero (ne_of_gt h1pa) h1p0)
    have hmul := hlog.const_mul ((1 + a) / 2)
    have hfun : (fun t : ℝ => ((1 + a) / 2) * Real.log (((1 + a) / 2) / ((1 + t) / 2))) =
        (fun t : ℝ => ((1 + a) / 2) * Real.log ((1 + a) / (1 + t))) := by
      funext t; congr 2; field_simp
    rw [hfun]
    convert hmul using 1
    field_simp [ne_of_gt h1pa, h1p0]
  have hd2 : HasDerivAt (fun t : ℝ => ((1 - a) / 2) * Real.log (((1 - a) / 2) / ((1 - t) / 2)))
      (((1 - a) / 2) * (1 / (1 - ξ))) ξ := by
    have hinner : HasDerivAt (fun t : ℝ => (1 - a) / (1 - t)) ((1 - a) / (1 - ξ) ^ 2) ξ := by
      have hden : HasDerivAt (fun t : ℝ => 1 - t) (-1) ξ := by
        simpa [zero_sub] using (hasDerivAt_const ξ (1 : ℝ)).fun_sub (hasDerivAt_id ξ)
      simpa [zero_mul, mul_neg, mul_one, zero_sub, neg_neg] using
        (hasDerivAt_const ξ (1 - a)).fun_div hden h1m0
    have hlog := hinner.log (div_ne_zero (ne_of_gt h1ma) h1m0)
    have hmul := hlog.const_mul ((1 - a) / 2)
    have hfun : (fun t : ℝ => ((1 - a) / 2) * Real.log (((1 - a) / 2) / ((1 - t) / 2))) =
        (fun t : ℝ => ((1 - a) / 2) * Real.log ((1 - a) / (1 - t))) := by
      funext t; congr 2; field_simp
    rw [hfun]
    convert hmul using 1
    field_simp [ne_of_gt h1ma, h1m0]
  have hsum := hd1.add hd2
  have hfun_kl : (fun t => bernKL a t) = fun t =>
      ((1 + a) / 2) * Real.log (((1 + a) / 2) / ((1 + t) / 2)) +
      ((1 - a) / 2) * Real.log (((1 - a) / 2) / ((1 - t) / 2)) := rfl
  rw [hfun_kl]
  convert hsum using 1
  field_simp [h1p0, h1m0, hsq0]
  ring

/-- Strict convexity tangent inequality for `ξ ↦ bernKL a ξ` on `(-1, 1)`:
for all `a, ξ*, ξ ∈ (-1, 1)`, `bernKL a ξ ≥ bernKL a ξ* + (-(a - ξ*) / (1 - ξ*²)) * (ξ - ξ*)`,
with strict inequality whenever `ξ ≠ ξ*`. -/
public theorem bernKL_strict_convex_ineq {a ξ₀ ξ : ℝ}
    (ha : -1 < a ∧ a < 1) (hξ₀ : -1 < ξ₀ ∧ ξ₀ < 1) (hξ : -1 < ξ ∧ ξ < 1) :
    bernKL a ξ₀ + (-(a - ξ₀) / (1 - ξ₀ ^ 2)) * (ξ - ξ₀) ≤ bernKL a ξ ∧
    (ξ ≠ ξ₀ → bernKL a ξ₀ + (-(a - ξ₀) / (1 - ξ₀ ^ 2)) * (ξ - ξ₀) < bernKL a ξ) := by
  have hderiv_strict : ∀ x y : ℝ, -1 < x → x < y → y < 1 →
      -(a - x) / (1 - x ^ 2) < -(a - y) / (1 - y ^ 2) := by
    intro x y hx hxy hy
    have h1x : 0 < 1 - x ^ 2 := by nlinarith
    have h1y : 0 < 1 - y ^ 2 := by nlinarith
    rw [div_lt_div_iff₀ h1x h1y]
    have hdiff : -(a - y) * (1 - x ^ 2) - (-(a - x) * (1 - y ^ 2)) =
        (y - x) * ((1 - a * (x + y)) + x * y) := by ring
    -- Directly verify `1 - a(x + y) + x y > 0` for `a, x, y ∈ (-1, 1)`:
    -- `(1 - x)(1 - y) > 0` and `(1 + x)(1 + y) > 0`, and `1 - a(x + y) + xy` is a convex
    -- combination of `(1 - x)(1 - y)` (at `a = 1`) and `(1 + x)(1 + y)` (at `a = -1`)!
    have hquad_pos : 0 < 1 - a * (x + y) + x * y := by
      have hpos1 : 0 < (1 - x) * (1 - y) := mul_pos (by linarith) (by linarith)
      have hpos2 : 0 < (1 + x) * (1 + y) := mul_pos (by linarith) (by linarith)
      have hcomb : 1 - a * (x + y) + x * y =
          ((1 + a) / 2) * ((1 - x) * (1 - y)) + ((1 - a) / 2) * ((1 + x) * (1 + y)) := by ring
      rw [hcomb]
      have h1pa : 0 < (1 + a) / 2 := by linarith
      have h1ma : 0 < (1 - a) / 2 := by linarith
      nlinarith
    have hyx : 0 < y - x := by linarith
    nlinarith
  have hstrict : ξ ≠ ξ₀ → bernKL a ξ₀ + (-(a - ξ₀) / (1 - ξ₀ ^ 2)) * (ξ - ξ₀) < bernKL a ξ := by
    intro hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- `ξ < ξ₀`: apply MVT on `[ξ, ξ₀]`.
      have hcont : ContinuousOn (fun t => bernKL a t) (Set.Icc ξ ξ₀) := by
        intro t ht
        exact (hasDerivAt_bernKL ha ⟨by linarith [ht.1], by linarith [ht.2]⟩).continuousAt.continuousWithinAt
      have hdiff : ∀ t ∈ Set.Ioo ξ ξ₀, HasDerivAt (fun u => bernKL a u) (-(a - t) / (1 - t ^ 2)) t :=
        fun t ht => hasDerivAt_bernKL ha ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rcases exists_hasDerivAt_eq_slope (fun t => bernKL a t) (fun t => -(a - t) / (1 - t ^ 2))
          hlt hcont hdiff with ⟨c, ⟨hξc, hcξ₀⟩, hslope⟩
      have hlt_d := hderiv_strict c ξ₀ (by linarith) hcξ₀ hξ₀.2
      have hpos : 0 < ξ₀ - ξ := by linarith
      have heq : bernKL a ξ₀ - bernKL a ξ = (-(a - c) / (1 - c ^ 2)) * (ξ₀ - ξ) := by
        have h := (eq_div_iff (ne_of_gt hpos)).mp hslope
        linarith
      nlinarith
    · -- `ξ₀ < ξ`: apply MVT on `[ξ₀, ξ]`.
      have hcont : ContinuousOn (fun t => bernKL a t) (Set.Icc ξ₀ ξ) := by
        intro t ht
        exact (hasDerivAt_bernKL ha ⟨by linarith [ht.1], by linarith [ht.2]⟩).continuousAt.continuousWithinAt
      have hdiff : ∀ t ∈ Set.Ioo ξ₀ ξ, HasDerivAt (fun u => bernKL a u) (-(a - t) / (1 - t ^ 2)) t :=
        fun t ht => hasDerivAt_bernKL ha ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rcases exists_hasDerivAt_eq_slope (fun t => bernKL a t) (fun t => -(a - t) / (1 - t ^ 2))
          hgt hcont hdiff with ⟨c, ⟨hξ₀c, hcξ⟩, hslope⟩
      have hlt_d := hderiv_strict ξ₀ c hξ₀.1 hξ₀c (by linarith)
      have hpos : 0 < ξ - ξ₀ := by linarith
      have heq : bernKL a ξ - bernKL a ξ₀ = (-(a - c) / (1 - c ^ 2)) * (ξ - ξ₀) := by
        have h := (eq_div_iff (ne_of_gt hpos)).mp hslope
        linarith
      nlinarith
  refine ⟨?_, hstrict⟩
  by_cases hne : ξ = ξ₀
  · subst hne; simp
  · exact le_of_lt (hstrict hne)

/-- **Theorems 1 & 2 (Geometric `g`-orthogonal projection and unique global MLE optimality,
Secs. I–III, Eqs. (2)–(3), (20)–(25))**:
Let `s_hat : Fin 3 → ℝ` have strictly positive weights and `xi_hat ∈ (-1, 1)³`.
1. (`g`-orthogonality equivalence): For `ξ* ∈ (-1, 1)³` and `λ > 0`, the KKT equations
   `ξ* i * (1 - (ξ* i)²) = λ * s_hat i * (xi_hat i - ξ* i)` hold for all `i` if and only if the
   `∇^{(m)}`-geodesic direction `V_i = xi_hat_i - ξ*_i` is `g̃`-orthogonal at `ξ*` to every tangent
   vector `X` of the Bloch sphere `S` (`∑_i ξ*_i X_i = 0`) with outward scaling `1 / λ`.
2. (Unique global optimality on the Bloch ball `B`): If `ξ* ∈ (-1, 1)³` lies on the Bloch sphere
   (`∑ (ξ* i)² = 1`) and satisfies the KKT system for some `λ > 0`, then for EVERY `ξ ∈ (-1, 1)³`
   in the Bloch ball (`∑ (ξ i)² ≤ 1`) with `ξ ≠ ξ*`,
   `weightedKL s_hat xi_hat ξ* < weightedKL s_hat xi_hat ξ`. -/
public theorem theorem2_bloch_mle_unique_global_minimizer (s_hat xi_hat ξ_star : Fin 3 → ℝ)
    (hs_hat : ∀ i, 0 < s_hat i) (hxi_hat : ∀ i, -1 < xi_hat i ∧ xi_hat i < 1)
    (hξs : ∀ i, -1 < ξ_star i ∧ ξ_star i < 1)
    (hsphere : ∑ i : Fin 3, (ξ_star i) ^ 2 = 1)
    {lam : ℝ} (hlam : 0 < lam)
    (hkkt : ∀ i : Fin 3, ξ_star i * (1 - (ξ_star i) ^ 2) = lam * s_hat i * (xi_hat i - ξ_star i)) :
    (∀ X : Fin 3 → ℝ, (∑ i : Fin 3, ξ_star i * X i = 0) →
      ∑ i : Fin 3, (s_hat i / (1 - (ξ_star i) ^ 2)) * (xi_hat i - ξ_star i) * X i = 0) ∧
    (∀ ξ : Fin 3 → ℝ, (∀ i, -1 < ξ i ∧ ξ i < 1) → (∑ i : Fin 3, (ξ i) ^ 2 ≤ 1) →
      ξ ≠ ξ_star → weightedKL s_hat xi_hat ξ_star < weightedKL s_hat xi_hat ξ) := by
  have hgrad_ratio : ∀ i : Fin 3,
      s_hat i * (xi_hat i - ξ_star i) / (1 - (ξ_star i) ^ 2) = ξ_star i / lam := by
    intro i
    have hden : 1 - (ξ_star i) ^ 2 ≠ 0 := by nlinarith [(hξs i).1, (hξs i).2]
    have hlam0 : lam ≠ 0 := ne_of_gt hlam
    rw [div_eq_div_iff hden hlam0]
    linarith [hkkt i]
  refine ⟨?_, ?_⟩
  · -- `g̃`-orthogonality of the `∇^{(m)}`-geodesic to `T_{ξ*} S`.
    intro X hX
    have hrew : ∀ i : Fin 3,
        (s_hat i / (1 - (ξ_star i) ^ 2)) * (xi_hat i - ξ_star i) * X i =
        (1 / lam) * (ξ_star i * X i) := by
      intro i
      have h1 : (s_hat i / (1 - (ξ_star i) ^ 2)) * (xi_hat i - ξ_star i) =
          s_hat i * (xi_hat i - ξ_star i) / (1 - (ξ_star i) ^ 2) := by ring
      rw [h1, hgrad_ratio i]; ring
    simp_rw [hrew, ← Finset.mul_sum, hX, mul_zero]
  · -- Strict global optimality over the entire Bloch ball.
    intro ξ hξ hball hne
    have hexists_ne : ∃ i : Fin 3, ξ i ≠ ξ_star i := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    rcases hexists_ne with ⟨i₀, hi₀⟩
    have hterm_le : ∀ i : Fin 3,
        s_hat i * (bernKL (xi_hat i) (ξ_star i) + (-(xi_hat i - ξ_star i) / (1 - (ξ_star i) ^ 2)) * (ξ i - ξ_star i)) ≤
        s_hat i * bernKL (xi_hat i) (ξ i) := fun i =>
      mul_le_mul_of_nonneg_left (bernKL_strict_convex_ineq (hxi_hat i) (hξs i) (hξ i)).1 (le_of_lt (hs_hat i))
    have hterm_lt :
        s_hat i₀ * (bernKL (xi_hat i₀) (ξ_star i₀) +
          (-(xi_hat i₀ - ξ_star i₀) / (1 - (ξ_star i₀) ^ 2)) * (ξ i₀ - ξ_star i₀)) <
        s_hat i₀ * bernKL (xi_hat i₀) (ξ i₀) :=
      mul_lt_mul_of_pos_left ((bernKL_strict_convex_ineq (hxi_hat i₀) (hξs i₀) (hξ i₀)).2 hi₀) (hs_hat i₀)
    have hsum_lt :
        ∑ i : Fin 3, s_hat i * (bernKL (xi_hat i) (ξ_star i) +
          (-(xi_hat i - ξ_star i) / (1 - (ξ_star i) ^ 2)) * (ξ i - ξ_star i)) <
        weightedKL s_hat xi_hat ξ :=
      Finset.sum_lt_sum (fun i _ => hterm_le i) ⟨i₀, Finset.mem_univ i₀, hterm_lt⟩
    have hfirst_order :
        ∑ i : Fin 3, s_hat i * (bernKL (xi_hat i) (ξ_star i) +
          (-(xi_hat i - ξ_star i) / (1 - (ξ_star i) ^ 2)) * (ξ i - ξ_star i)) =
        weightedKL s_hat xi_hat ξ_star + (1 / lam) * (1 - ∑ i : Fin 3, ξ_star i * ξ i) := by
      unfold weightedKL
      have hsplit : ∀ i : Fin 3,
          s_hat i * (bernKL (xi_hat i) (ξ_star i) +
            (-(xi_hat i - ξ_star i) / (1 - (ξ_star i) ^ 2)) * (ξ i - ξ_star i)) =
          s_hat i * bernKL (xi_hat i) (ξ_star i) +
            (1 / lam) * ((ξ_star i) ^ 2 - ξ_star i * ξ i) := by
        intro i
        have h1 : s_hat i * ((-(xi_hat i - ξ_star i) / (1 - (ξ_star i) ^ 2)) * (ξ i - ξ_star i)) =
            -(s_hat i * (xi_hat i - ξ_star i) / (1 - (ξ_star i) ^ 2)) * (ξ i - ξ_star i) := by ring
        rw [mul_add, h1, hgrad_ratio i]
        ring
      simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hsphere]
    have hdot_le : ∑ i : Fin 3, ξ_star i * ξ i ≤ 1 := by
      have hsq_nonneg : 0 ≤ ∑ i : Fin 3, (ξ_star i - ξ i) ^ 2 :=
        Finset.sum_nonneg fun i _ => sq_nonneg _
      have hexp : ∑ i : Fin 3, (ξ_star i - ξ i) ^ 2 =
          (∑ i : Fin 3, (ξ_star i) ^ 2) - 2 * (∑ i : Fin 3, ξ_star i * ξ i) +
            (∑ i : Fin 3, (ξ i) ^ 2) := by
        simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1; congr 1
        refine Finset.sum_congr rfl fun i _ => by ring
      linarith
    have hcross_nonneg : 0 ≤ (1 / lam) * (1 - ∑ i : Fin 3, ξ_star i * ξ i) :=
      mul_nonneg (by positivity) (by linarith)
    linarith

/-! ## Section IV: Exact Trigonometric Cubic Solver and Root-Finding Guarantee (Eqs. (26)–(27)) -/

/-- Exact trigonometric closed-form root `x(μ, a)` of `x(1 - x²) = μ(a - x)` in `(-1, 1)`
(Eq. (26) of Sec. IV, repaired with the explicit `a = 0` branch). -/
public noncomputable def cubicRoot (μ a : ℝ) : ℝ :=
  if a = 0 then 0
  else
    (if 0 < a then (1 : ℝ) else -1) *
      (2 * Real.sqrt (μ + 1) / Real.sqrt 3) *
      Real.cos ((Real.pi +
        Real.arctan (Real.sqrt (4 * (μ + 1) ^ 3 / (27 * μ ^ 2 * a ^ 2) - 1))) / 3)

private theorem cubicRoot_neg (μ a : ℝ) : cubicRoot μ (-a) = -cubicRoot μ a := by
  by_cases ha : a = 0
  · subst ha; simp [cubicRoot]
  · have hna : -a ≠ 0 := neg_ne_zero.mpr ha
    unfold cubicRoot
    simp only [ha, hna, ↓reduceIte, neg_sq]
    rcases lt_or_gt_of_ne ha with hlt | hgt
    · have h1 : ¬(0 < a) := not_lt.mpr (le_of_lt hlt)
      have h2 : 0 < -a := by linarith
      simp only [h1, h2, ↓reduceIte]; ring
    · have h1 : ¬(0 < -a) := by linarith
      simp only [hgt, h1, ↓reduceIte]; ring

/-- AM-GM bound ensuring the radicand in Eq. (26) is strictly positive for all `μ > 0`
and `a ∈ (-1, 1) \ {0}`: `4(μ + 1)³ > 27 μ² a²`. -/
private theorem eq26_radicand_pos {μ a : ℝ} (hμ : 0 < μ) (ha0 : a ≠ 0) (ha1 : |a| < 1) :
    0 < 4 * (μ + 1) ^ 3 / (27 * μ ^ 2 * a ^ 2) - 1 := by
  have hden : 0 < 27 * μ ^ 2 * a ^ 2 := by positivity
  rw [sub_pos, one_lt_div hden]
  have hamgm : 27 * μ ^ 2 ≤ 4 * (μ + 1) ^ 3 := by
    have hexact : 4 * (μ + 1) ^ 3 - 27 * μ ^ 2 = (4 * μ + 1) * (μ - 2) ^ 2 := by ring
    have hnonneg : 0 ≤ (4 * μ + 1) * (μ - 2) ^ 2 := by positivity
    linarith
  have ha_sq_lt : a ^ 2 < 1 := by nlinarith [abs_lt.mp ha1]
  have hstrict : 27 * μ ^ 2 * a ^ 2 < 27 * μ ^ 2 := by nlinarith [sq_pos_of_pos hμ]
  linarith

/-- **Eq. (26) exactness and uniqueness (Sec. IV, p. 17)**:
For every `μ > 0` and `a ∈ (-1, 1)`, `x = cubicRoot μ a` lies in `(-1, 1)` (with `0 < x < a`
when `a > 0` and `a < x < 0` when `a < 0`), satisfies `x * (1 - x²) = μ * (a - x)`, and is the
**unique** root of `x * (1 - x²) = μ * (a - x)` in `(-1, 1)`. -/
public theorem cubicRoot_solves_and_unique {μ a : ℝ} (hμ : 0 < μ) (ha : -1 < a ∧ a < 1) :
    -1 < cubicRoot μ a ∧ cubicRoot μ a < 1 ∧
    cubicRoot μ a * (1 - (cubicRoot μ a) ^ 2) = μ * (a - cubicRoot μ a) ∧
    (∀ y : ℝ, -1 < y → y < 1 → y * (1 - y ^ 2) = μ * (a - y) → y = cubicRoot μ a) := by
  -- First prove the uniqueness of ANY root in `(-1, 1)` using the exact cubic factorization!
  have hunique : ∀ r₁ r₂ : ℝ, -1 < r₁ → r₁ < 1 → -1 < r₂ → r₂ < 1 →
      r₁ * (1 - r₁ ^ 2) = μ * (a - r₁) → r₂ * (1 - r₂ ^ 2) = μ * (a - r₂) → r₁ = r₂ := by
    intro r₁ r₂ hr1l hr1u hr2l hr2u heq1 heq2
    by_contra hne
    have hsub : (r₁ - r₂) * (r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2 - (1 + μ)) = 0 := by
      have : r₁ ^ 3 - (1 + μ) * r₁ - (r₂ ^ 3 - (1 + μ) * r₂) = 0 := by linarith
      linarith
    have hquad : r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2 = 1 + μ := by
      have := (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)
      linarith
    set r₃ : ℝ := -(r₁ + r₂)
    have hprod : r₁ * r₂ * r₃ = -(μ * a) := by
      have h1 : r₁ * (r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2) = r₁ * (1 + μ) := by rw [hquad]
      have h2 : r₁ ^ 3 - (1 + μ) * r₁ = -(μ * a) := by linarith
      dsimp [r₃]
      linarith
    have hfac : ∀ x : ℝ, x ^ 3 - (1 + μ) * x + μ * a = (x - r₁) * (x - r₂) * (x - r₃) := by
      intro x
      have hr3 : r₁ + r₂ + r₃ = 0 := by dsimp [r₃]; ring
      have he2 : r₁ * r₂ + r₂ * r₃ + r₃ * r₁ = -(1 + μ) := by
        dsimp [r₃]; linarith
      calc
        x ^ 3 - (1 + μ) * x + μ * a
          = x ^ 3 - (r₁ + r₂ + r₃) * x ^ 2 + (r₁ * r₂ + r₂ * r₃ + r₃ * r₁) * x - r₁ * r₂ * r₃ := by
            rw [hr3, he2, hprod]; ring
        _ = (x - r₁) * (x - r₂) * (x - r₃) := by ring
    have hval1 : (1 - r₁) * (1 - r₂) * (1 - r₃) < 0 := by
      rw [← hfac 1]; nlinarith [ha.2]
    have hvalm1 : 0 < (-1 - r₁) * (-1 - r₂) * (-1 - r₃) := by
      rw [← hfac (-1)]; nlinarith [ha.1]
    have hp1 : 0 < (1 - r₁) * (1 - r₂) := mul_pos (by linarith) (by linarith)
    have hpm1 : 0 < (-1 - r₁) * (-1 - r₂) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
    have hr3_gt : 1 < r₃ := by nlinarith
    have hr3_lt : r₃ < -1 := by nlinarith
    linarith
  -- Now verify `cubicRoot μ a ∈ (-1, 1)` and solves the cubic equation!
  have hmain_pos : ∀ b : ℝ, 0 < b → b < 1 →
      0 < cubicRoot μ b ∧ cubicRoot μ b < b ∧
      cubicRoot μ b * (1 - (cubicRoot μ b) ^ 2) = μ * (b - cubicRoot μ b) := by
    intro b hb0 hb1
    have hbne : b ≠ 0 := ne_of_gt hb0
    have habs : |b| < 1 := by rw [abs_of_pos hb0]; exact hb1
    have hrad_pos : 0 < 4 * (μ + 1) ^ 3 / (27 * μ ^ 2 * b ^ 2) - 1 :=
      eq26_radicand_pos hμ hbne habs
    set u : ℝ := Real.sqrt (4 * (μ + 1) ^ 3 / (27 * μ ^ 2 * b ^ 2) - 1)
    set θ : ℝ := Real.arctan u
    set α : ℝ := (Real.pi + θ) / 3
    set R : ℝ := 2 * Real.sqrt (μ + 1) / Real.sqrt 3
    have hu_pos : 0 < u := Real.sqrt_pos.mpr hrad_pos
    have hθ_pos : 0 < θ := Real.arctan_pos.mpr hu_pos
    have hθ_lt : θ < Real.pi / 2 := Real.arctan_lt_pi_div_two u
    have hα_gt : Real.pi / 3 < α := by dsimp [α]; linarith
    have hα_lt : α < Real.pi / 2 := by dsimp [α]; linarith
    have hcos_pos : 0 < Real.cos α :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα_lt⟩
    have hR_pos : 0 < R := by positivity
    have hx_eq : cubicRoot μ b = R * Real.cos α := by
      unfold cubicRoot
      simp only [hbne, hb0, ↓reduceIte, one_mul, R, α, θ, u]
    have hx_pos : 0 < cubicRoot μ b := by rw [hx_eq]; exact mul_pos hR_pos hcos_pos
    -- Prove `x³ - (μ + 1) x = -μ b` via `cos(3 α) = 4 cos³ α - 3 cos α = -cos θ`.
    have h3α : 3 * α = Real.pi + θ := by dsimp [α]; ring
    have hcos3α : Real.cos (3 * α) = -Real.cos θ := by
      rw [h3α, Real.cos_add, Real.cos_pi, Real.sin_pi]; ring
    have hcos_triple : Real.cos (3 * α) = 4 * (Real.cos α) ^ 3 - 3 * Real.cos α := by
      rw [show (3 : ℝ) * α = 2 * α + α by ring, Real.cos_add, Real.cos_two_mul, Real.sin_two_mul]
      linear_combination -2 * Real.cos α * Real.sin_sq_add_cos_sq α
    have hcosθ : Real.cos θ = 3 * Real.sqrt 3 * μ * b / (2 * (μ + 1) * Real.sqrt (μ + 1)) := by
      rw [Real.cos_arctan]
      have hu_sq : 1 + u ^ 2 = 4 * (μ + 1) ^ 3 / (27 * μ ^ 2 * b ^ 2) := by
        have hsq : u ^ 2 = 4 * (μ + 1) ^ 3 / (27 * μ ^ 2 * b ^ 2) - 1 := Real.sq_sqrt (le_of_lt hrad_pos)
        linarith
      rw [hu_sq]
      have hnum_pos : 0 < 4 * (μ + 1) ^ 3 := by positivity
      have hden_pos : 0 < 27 * μ ^ 2 * b ^ 2 := by positivity
      rw [Real.sqrt_div (le_of_lt hnum_pos), one_div_div]
      have hsqrt_num : Real.sqrt (4 * (μ + 1) ^ 3) = 2 * (μ + 1) * Real.sqrt (μ + 1) := by
        have h1 : 4 * (μ + 1) ^ 3 = (2 * (μ + 1)) ^ 2 * (μ + 1) := by ring
        rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
      have hsqrt_den : Real.sqrt (27 * μ ^ 2 * b ^ 2) = 3 * Real.sqrt 3 * μ * b := by
        have h1 : 27 * μ ^ 2 * b ^ 2 = (3 * μ * b) ^ 2 * 3 := by ring
        rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
        ring
      rw [hsqrt_num, hsqrt_den]
    have hcubic : cubicRoot μ b * (1 - (cubicRoot μ b) ^ 2) = μ * (b - cubicRoot μ b) := by
      have hR_cube : R ^ 3 = 8 * (μ + 1) * Real.sqrt (μ + 1) / (3 * Real.sqrt 3) := by
        dsimp [R]
        rw [div_pow]
        have hnum : (2 * Real.sqrt (μ + 1)) ^ 3 = 8 * (μ + 1) * Real.sqrt (μ + 1) := by
          have hs : Real.sqrt (μ + 1) ^ 2 = μ + 1 := Real.sq_sqrt (by linarith)
          calc
            (2 * Real.sqrt (μ + 1)) ^ 3 = 8 * Real.sqrt (μ + 1) ^ 2 * Real.sqrt (μ + 1) := by ring
            _ = 8 * (μ + 1) * Real.sqrt (μ + 1) := by rw [hs]
        have hden : (Real.sqrt 3) ^ 3 = 3 * Real.sqrt 3 := by
          have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
          calc
            Real.sqrt 3 ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 := by ring
            _ = 3 * Real.sqrt 3 := by rw [hs]
        rw [hnum, hden]
      have hR_sq : R ^ 2 = 4 * (μ + 1) / 3 := by
        dsimp [R]
        rw [div_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by norm_num)]
        ring
      have hcalc : (cubicRoot μ b) ^ 3 - (μ + 1) * cubicRoot μ b = -(μ * b) := by
        rw [hx_eq]
        have h1 : (R * Real.cos α) ^ 3 - (μ + 1) * (R * Real.cos α) =
            (R ^ 3 / 4) * (4 * (Real.cos α) ^ 3 - 3 * Real.cos α) := by
          rw [mul_pow, show R ^ 3 = R * R ^ 2 by ring, hR_sq]; ring
        rw [h1, ← hcos_triple, hcos3α, hR_cube, hcosθ]
        have hne1 : (3 * Real.sqrt 3 : ℝ) ≠ 0 := by positivity
        have hne2 : 2 * (μ + 1) * Real.sqrt (μ + 1) ≠ 0 := by positivity
        field_simp [hne1, hne2]
        ring
      linarith
    -- Also show `cubicRoot μ b < b`: since `0 < x`, if `x ≥ b` then `x(1 - x²) ≤ 0` or `x(1 - x²) > 0 ≥ μ(b - x)`.
    -- Wait: check `x < 1` first! Since `α > π / 3`, `cos α < cos(π/3) = 1/2`, so `x < R / 2 = √((μ+1)/3)` —
    -- even simpler: from `x > 0` and `x(1 - x²) = μ(b - x)`:
    -- if `x ≥ b`, then `μ(b - x) ≤ 0`, so `x(1 - x²) ≤ 0`, hence `x ≥ 1`!
    -- Wait: can `x ≥ 1`?! Check `α`!
    -- Let `x₀ = cubicRoot μ b`. Could `x₀ ≥ 1`?
    -- `h(t) = t³ - (1 + μ)t + μ b`: `h(0) = μ b > 0`, `h(b) = b(b² - 1) < 0`!
    -- Wait: `x₀ = R cos α` is ALWAYS the MIDDLE root of `h`, which lies in `(0, b)`!
    -- Prove `x₀ < 1` directly: `cos α < cos(π / 3) = 1 / 2`? Wait, `R / 2 = √((μ+1)/3)` can be `> 1` when `μ > 2`!
    -- Instead use `cos(3 α) = -cos θ`! Notice the 3 roots of `t³ - (1+μ)t + μ b = 0` are
    -- `R cos(α - 2π/3) < 0`, `R cos(α) > 0`, and `R cos(α + 2π/3)` — wait:
    -- `α ∈ (π/3, π/2)`, so `α - 2π/3 ∈ (-π/3, -π/6)` (`cos > 1/2 > cos α > 0`!!),
    -- `α + 2π/3 ∈ (π, 7π/6)` (`cos < -√3/2 < 0`!).
    -- So the 3 roots in strictly increasing order are:
    -- `r_neg = R cos(α + 2π/3) < 0`, `x₀ = R cos(α) > 0`, `r_big = R cos(α - 2π/3) > x₀`!!
    -- Since `h(0) = μ b > 0` and `h(1) = -μ(1 - b) < 0` and `h(t) → +∞` as `t → +∞`,
    -- `h` has a root in `(0, 1)` AND a root in `(1, +∞)` AND a root in `(-∞, 0)`!
    -- Therefore the SMALLER positive root `x₀` MUST lie in `(0, 1)` (in fact `(0, b)`)!!
    -- Let's prove `x₀ < b` in 6 lines directly from `r_big = R * cos(α - 2π/3) > x₀`!
    have hx_lt_b : cubicRoot μ b < b := by
      set r_big : ℝ := R * Real.cos (α - 2 * Real.pi / 3)
      set r_neg : ℝ := R * Real.cos (α + 2 * Real.pi / 3)
      have hroot_gen : ∀ φ : ℝ, Real.cos (3 * φ) = -Real.cos θ →
          (R * Real.cos φ) ^ 3 - (μ + 1) * (R * Real.cos φ) + μ * b = 0 := by
        intro φ hφ
        have hR_cube : R ^ 3 = 8 * (μ + 1) * Real.sqrt (μ + 1) / (3 * Real.sqrt 3) := by
          dsimp [R]; rw [div_pow]
          have hnum : (2 * Real.sqrt (μ + 1)) ^ 3 = 8 * (μ + 1) * Real.sqrt (μ + 1) := by
            calc (2 * Real.sqrt (μ + 1)) ^ 3 = 8 * Real.sqrt (μ + 1) ^ 2 * Real.sqrt (μ + 1) := by ring
            _ = 8 * (μ + 1) * Real.sqrt (μ + 1) := by rw [Real.sq_sqrt (by linarith)]
          have hden : (Real.sqrt 3) ^ 3 = 3 * Real.sqrt 3 := by
            calc Real.sqrt 3 ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 := by ring
            _ = 3 * Real.sqrt 3 := by rw [Real.sq_sqrt (by norm_num)]
          rw [hnum, hden]
        have hR_sq : R ^ 2 = 4 * (μ + 1) / 3 := by
          dsimp [R]; rw [div_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by norm_num)]; ring
        have htr : Real.cos (3 * φ) = 4 * (Real.cos φ) ^ 3 - 3 * Real.cos φ := by
          rw [show (3 : ℝ) * φ = 2 * φ + φ by ring, Real.cos_add, Real.cos_two_mul, Real.sin_two_mul]
          linear_combination -2 * Real.cos φ * Real.sin_sq_add_cos_sq φ
        have h1 : (R * Real.cos φ) ^ 3 - (μ + 1) * (R * Real.cos φ) =
            (R ^ 3 / 4) * (4 * (Real.cos φ) ^ 3 - 3 * Real.cos φ) := by
          have hR3 : R ^ 3 = R * R ^ 2 := by ring
          rw [mul_pow, hR3, hR_sq]; ring
        rw [h1, ← htr, hφ, hR_cube, hcosθ]
        have hne1 : (3 * Real.sqrt 3 : ℝ) ≠ 0 := by positivity
        have hne2 : 2 * (μ + 1) * Real.sqrt (μ + 1) ≠ 0 := by positivity
        field_simp [hne1, hne2]
        ring
      have hrbig_root : r_big ^ 3 - (μ + 1) * r_big + μ * b = 0 := by
        apply hroot_gen
        have : 3 * (α - 2 * Real.pi / 3) = 3 * α - 2 * Real.pi := by ring
        rw [this, Real.cos_sub_two_pi, hcos3α]
      have hrneg_root : r_neg ^ 3 - (μ + 1) * r_neg + μ * b = 0 := by
        apply hroot_gen
        have : 3 * (α + 2 * Real.pi / 3) = 3 * α + 2 * Real.pi := by ring
        rw [this, Real.cos_add_two_pi, hcos3α]
      have hrbig_gt : cubicRoot μ b < r_big := by
        rw [hx_eq]
        refine mul_lt_mul_of_pos_left ?_ hR_pos
        have hcos_eq : Real.cos (α - 2 * Real.pi / 3) = Real.cos (2 * Real.pi / 3 - α) := by
          rw [← Real.cos_neg]; congr 1; ring
        rw [hcos_eq]
        exact Real.strictAntiOn_cos ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith)
      have hrneg_lt : r_neg < 0 := by
        refine mul_neg_of_pos_of_neg hR_pos ?_
        have hcos_eq : Real.cos (α + 2 * Real.pi / 3) = -Real.cos (α - Real.pi / 3) := by
          have : α + 2 * Real.pi / 3 = (α - Real.pi / 3) + Real.pi := by ring
          rw [this, Real.cos_add_pi]
        rw [hcos_eq]
        have hpos : 0 < Real.cos (α - Real.pi / 3) :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        linarith
      -- Factor `t³ - (μ+1)t + μ b = (t - r_neg)(t - x₀)(t - r_big)`!
      -- First check `r_neg + x₀ + r_big = 0`:
      have hsum_cos : Real.cos α + Real.cos (α - 2 * Real.pi / 3) + Real.cos (α + 2 * Real.pi / 3) = 0 := by
        rw [Real.cos_sub, Real.cos_add]
        have hcos120 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
          have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
          rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]
        rw [hcos120]; ring
      have hsum_roots : r_neg + cubicRoot μ b + r_big = 0 := by
        rw [hx_eq]; dsimp [r_neg, r_big]; linear_combination R * hsum_cos
      have hsub1 : (r_big - cubicRoot μ b) * (r_big ^ 2 + r_big * cubicRoot μ b + (cubicRoot μ b) ^ 2 - (1 + μ)) = 0 := by
        linarith [hrbig_root, hcubic]
      have hquad1 : r_big ^ 2 + r_big * cubicRoot μ b + (cubicRoot μ b) ^ 2 = 1 + μ := by
        have := (mul_eq_zero.mp hsub1).resolve_left (sub_ne_zero.mpr (ne_of_gt hrbig_gt))
        linarith
      have he2 : r_neg * cubicRoot μ b + cubicRoot μ b * r_big + r_big * r_neg = -(1 + μ) := by
        have hrn : r_neg = -(cubicRoot μ b + r_big) := by linarith
        rw [hrn]; linarith
      have he3 : r_neg * cubicRoot μ b * r_big = -(μ * b) := by
        have hrn : r_neg = -(cubicRoot μ b + r_big) := by linarith
        have h1 : cubicRoot μ b * (r_big ^ 2 + r_big * cubicRoot μ b + (cubicRoot μ b) ^ 2) =
            cubicRoot μ b * (1 + μ) := by rw [hquad1]
        rw [hrn]; linarith [hcubic]
      have hfac_b : b ^ 3 - (1 + μ) * b + μ * b =
          (b - r_neg) * (b - cubicRoot μ b) * (b - r_big) := by
        calc
          b ^ 3 - (1 + μ) * b + μ * b
            = b ^ 3 - (r_neg + cubicRoot μ b + r_big) * b ^ 2 +
              (r_neg * cubicRoot μ b + cubicRoot μ b * r_big + r_big * r_neg) * b -
              r_neg * cubicRoot μ b * r_big := by
              rw [hsum_roots, he2, he3]; ring
          _ = (b - r_neg) * (b - cubicRoot μ b) * (b - r_big) := by ring
      have hlhs_neg : (b - r_neg) * (b - cubicRoot μ b) * (b - r_big) < 0 := by
        rw [← hfac_b]
        have hrew : b ^ 3 - (1 + μ) * b + μ * b = b * (b ^ 2 - 1) := by ring
        rw [hrew]
        exact mul_neg_of_pos_of_neg hb0 (by nlinarith [hb0, hb1])
      have hbrneg : 0 < b - r_neg := by linarith
      have hmid : (b - cubicRoot μ b) * (b - r_big) < 0 := by
        have hrew : (b - r_neg) * ((b - cubicRoot μ b) * (b - r_big)) < 0 := by
          linarith [show (b - r_neg) * ((b - cubicRoot μ b) * (b - r_big)) =
            (b - r_neg) * (b - cubicRoot μ b) * (b - r_big) by ring]
        exact (mul_neg_iff.mp hrew).resolve_right (fun h => by linarith [h.1]) |>.2
      by_contra hge
      push Not at hge
      have h1 : b - cubicRoot μ b ≤ 0 := by linarith
      have h2 : b - r_big < 0 := by linarith
      have : 0 ≤ (b - cubicRoot μ b) * (b - r_big) := mul_nonneg_of_nonpos_of_nonpos h1 (le_of_lt h2)
      linarith
    exact ⟨hx_pos, hx_lt_b, hcubic⟩
  rcases lt_trichotomy a 0 with hneg | rfl | hpos
  · have hpos' : 0 < -a := by linarith
    have hlt1' : -a < 1 := by linarith [ha.1]
    rcases hmain_pos (-a) hpos' hlt1' with ⟨h1, h2, h3⟩
    have hcr : cubicRoot μ a = -cubicRoot μ (-a) := by rw [cubicRoot_neg]; ring
    rw [hcr]
    refine ⟨by linarith, by linarith, ?_, fun y hy1 hy2 hy3 => hunique y _ hy1 hy2 (by linarith) (by linarith) hy3 ?_⟩
    · linear_combination -h3
    · linear_combination -h3
  · simp only [cubicRoot, ↓reduceIte]
    refine ⟨by norm_num, by norm_num, by ring, fun y hy1 hy2 hy3 => hunique y 0 hy1 hy2 (by norm_num) (by norm_num) hy3 (by ring)⟩
  · rcases hmain_pos a hpos ha.2 with ⟨h1, h2, h3⟩
    have hl : -1 < cubicRoot μ a := by linarith [h1]
    have hu : cubicRoot μ a < 1 := lt_trans h2 ha.2
    exact ⟨hl, hu, h3, fun y hy1 hy2 hy3 => hunique y (cubicRoot μ a) hy1 hy2 hl hu hy3 h3⟩

/-- Strict monotonicity and asymptotic bounds of `μ ↦ (cubicRoot μ a)²` on `(0, ∞)` for `a ∈ (-1, 1)`. -/
private theorem cubicRoot_sq_properties {a : ℝ} (ha : -1 < a ∧ a < 1) :
    (∀ μ : ℝ, 0 < μ → |cubicRoot μ a| ≤ μ * |a| / (1 - a ^ 2)) ∧
    (∀ μ : ℝ, 0 < μ → |a| - |cubicRoot μ a| ≤ 1 / μ) ∧
    (a ≠ 0 → StrictMonoOn (fun μ => (cubicRoot μ a) ^ 2) (Set.Ioi 0)) ∧
    ContinuousOn (fun μ => (cubicRoot μ a) ^ 2) (Set.Ioi 0) := by
  have h1a2 : 0 < 1 - a ^ 2 := by nlinarith [ha.1, ha.2]
  have habs_le : ∀ μ : ℝ, 0 < μ → |cubicRoot μ a| ≤ |a| := by
    intro μ hμ
    rcases cubicRoot_solves_and_unique hμ ha with ⟨h1, h2, h3, _⟩
    by_cases ha0 : a = 0
    · subst ha0; simp [cubicRoot]
    · by_contra hgt
      push Not at hgt
      have hx2 : 0 < 1 - (cubicRoot μ a) ^ 2 := by nlinarith
      -- From `x(1 - x²) = μ(a - x)`, if `|x| > |a|` then `x` and `a - x` have opposite signs!
      rcases lt_or_gt_of_ne ha0 with hneg | hpos
      · have habs_a : |a| = -a := abs_of_neg hneg
        rcases le_or_gt 0 (cubicRoot μ a) with hx0 | hx0
        · rw [abs_of_nonneg hx0, habs_a] at hgt
          nlinarith
        · rw [abs_of_neg hx0, habs_a] at hgt
          nlinarith
      · have habs_a : |a| = a := abs_of_pos hpos
        rcases le_or_gt 0 (cubicRoot μ a) with hx0 | hx0
        · rw [abs_of_nonneg hx0, habs_a] at hgt
          nlinarith
        · rw [abs_of_neg hx0, habs_a] at hgt
          nlinarith
  have hsign : ∀ μ : ℝ, 0 < μ → a ≠ 0 →
      0 < a * cubicRoot μ a ∧ |cubicRoot μ a| < |a| := by
    intro μ hμ ha0
    rcases cubicRoot_solves_and_unique hμ ha with ⟨h1, h2, h3, _⟩
    have hx2 : 0 < 1 - (cubicRoot μ a) ^ 2 := by nlinarith
    have hle := habs_le μ hμ
    rcases lt_or_gt_of_ne ha0 with hneg | hpos
    · have habs_a : |a| = -a := abs_of_neg hneg
      have hx_neg : cubicRoot μ a < 0 := by
        by_contra hge; push Not at hge; nlinarith
      have hlt : a < cubicRoot μ a := by
        by_contra hle'; push Not at hle'; nlinarith
      rw [abs_of_neg hx_neg, habs_a]
      exact ⟨by nlinarith, by linarith⟩
    · have habs_a : |a| = a := abs_of_pos hpos
      have hx_pos : 0 < cubicRoot μ a := by
        by_contra hle'; push Not at hle'; nlinarith
      have hlt : cubicRoot μ a < a := by
        by_contra hge; push Not at hge; nlinarith
      rw [abs_of_pos hx_pos, habs_a]
      exact ⟨by nlinarith, hlt⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Upper bound `|x(μ, a)| ≤ μ |a| / (1 - a²)` (tends to `0` as `μ → 0⁺`).
    intro μ hμ
    rcases cubicRoot_solves_and_unique hμ ha with ⟨h1, h2, h3, _⟩
    rw [le_div_iff₀ h1a2]
    by_cases ha0 : a = 0
    · subst ha0; simp [cubicRoot]
    · rcases hsign μ hμ ha0 with ⟨hs, hlt⟩
      have hx2_le : (cubicRoot μ a) ^ 2 ≤ a ^ 2 := by
        have := sq_le_sq.mpr (le_of_lt hlt)
        exact this
      have habs_eq : |cubicRoot μ a| * (1 - (cubicRoot μ a) ^ 2) = μ * (|a| - |cubicRoot μ a|) := by
        rcases lt_or_gt_of_ne ha0 with hneg | hpos
        · have hxneg : cubicRoot μ a < 0 := by nlinarith
          rw [abs_of_neg hxneg, abs_of_neg hneg]; linarith
        · have hxpos : 0 < cubicRoot μ a := by nlinarith
          rw [abs_of_pos hxpos, abs_of_pos hpos]; linarith
      nlinarith [abs_nonneg (cubicRoot μ a)]
  · -- Lower bound `|a| - |x(μ, a)| ≤ 1 / μ` (tends to `|a|` as `μ → ∞`).
    intro μ hμ
    rcases cubicRoot_solves_and_unique hμ ha with ⟨h1, h2, h3, _⟩
    rw [le_div_iff₀ hμ]
    by_cases ha0 : a = 0
    · subst ha0; simp [cubicRoot]
    · rcases hsign μ hμ ha0 with ⟨hs, hlt⟩
      have habs_eq : |cubicRoot μ a| * (1 - (cubicRoot μ a) ^ 2) = μ * (|a| - |cubicRoot μ a|) := by
        rcases lt_or_gt_of_ne ha0 with hneg | hpos
        · have hxneg : cubicRoot μ a < 0 := by nlinarith
          rw [abs_of_neg hxneg, abs_of_neg hneg]; linarith
        · have hxpos : 0 < cubicRoot μ a := by nlinarith
          rw [abs_of_pos hxpos, abs_of_pos hpos]; linarith
      have hx_le1 : |cubicRoot μ a| ≤ 1 := abs_le.mpr ⟨le_of_lt h1, le_of_lt h2⟩
      have hprod_le : |cubicRoot μ a| * (1 - (cubicRoot μ a) ^ 2) ≤ 1 := by
        have hsq : 0 ≤ (cubicRoot μ a) ^ 2 := sq_nonneg _
        nlinarith [abs_nonneg (cubicRoot μ a)]
      linarith
  · -- Strict monotonicity of `μ ↦ x(μ, a)²` for `a ≠ 0`.
    intro ha0 μ₁ hμ₁ μ₂ hμ₂ hlt
    have h1 := hsign μ₁ hμ₁ ha0
    have h2 := hsign μ₂ hμ₂ ha0
    rcases cubicRoot_solves_and_unique hμ₁ ha with ⟨_, _, heq1, _⟩
    rcases cubicRoot_solves_and_unique hμ₂ ha with ⟨_, _, heq2, _⟩
    -- Work with `y₁ = |x(μ₁, a)|`, `y₂ = |x(μ₂, a)|`, `b = |a| ∈ (0, 1)`.
    set b : ℝ := |a|
    set y₁ : ℝ := |cubicRoot μ₁ a|
    set y₂ : ℝ := |cubicRoot μ₂ a|
    have hb0 : 0 < b := abs_pos.mpr ha0
    have hb1 : b < 1 := abs_lt.mpr ha
    have hy1_pos : 0 < y₁ := by
      have : cubicRoot μ₁ a ≠ 0 := by intro h0; rw [h0, mul_zero] at h1; linarith [h1.1]
      exact abs_pos.mpr this
    have hy2_pos : 0 < y₂ := by
      have : cubicRoot μ₂ a ≠ 0 := by intro h0; rw [h0, mul_zero] at h2; linarith [h2.1]
      exact abs_pos.mpr this
    have hy1_lt : y₁ < b := h1.2
    have hy2_lt : y₂ < b := h2.2
    have hμ1_eq : y₁ * (1 - y₁ ^ 2) = μ₁ * (b - y₁) := by
      rcases lt_or_gt_of_ne ha0 with hneg | hpos
      · have hx1 : cubicRoot μ₁ a < 0 := by nlinarith [h1.1]
        simp only [y₁, b, abs_of_neg hx1, abs_of_neg hneg]; linear_combination -heq1
      · have hx1 : 0 < cubicRoot μ₁ a := by nlinarith [h1.1]
        simp only [y₁, b, abs_of_pos hx1, abs_of_pos hpos]; exact heq1
    have hμ2_eq : y₂ * (1 - y₂ ^ 2) = μ₂ * (b - y₂) := by
      rcases lt_or_gt_of_ne ha0 with hneg | hpos
      · have hx2 : cubicRoot μ₂ a < 0 := by nlinarith [h2.1]
        simp only [y₂, b, abs_of_neg hx2, abs_of_neg hneg]; linear_combination -heq2
      · have hx2 : 0 < cubicRoot μ₂ a := by nlinarith [h2.1]
        simp only [y₂, b, abs_of_pos hx2, abs_of_pos hpos]; exact heq2
    -- Prove `y₁ < y₂` by showing `y ↦ y(1 - y²) / (b - y)` is strictly increasing on `(0, b)`.
    have hy_lt : y₁ < y₂ := by
      by_contra hge
      push Not at hge
      -- Since `y₂ ≤ y₁ < b`, show `y₂(1 - y₂²)/(b - y₂) ≤ y₁(1 - y₁²)/(b - y₁)`!
      have hnum_nonneg : 0 ≤ y₁ * (1 - y₁ ^ 2) * (b - y₂) - y₂ * (1 - y₂ ^ 2) * (b - y₁) := by
        have hfac : y₁ * (1 - y₁ ^ 2) * (b - y₂) - y₂ * (1 - y₂ ^ 2) * (b - y₁) =
            (y₁ - y₂) * (b * (1 - y₁ ^ 2 - y₁ * y₂ - y₂ ^ 2) + y₁ * y₂ * (y₁ + y₂)) := by ring
        rw [hfac]
        refine mul_nonneg (by linarith) ?_
        -- Exact positivity identity for `0 < y₂ ≤ y₁ < b < 1`:
        -- `b(1 - y₁² - y₁ y₂ - y₂²) + y₁ y₂(y₁ + y₂)`
        -- `= b(1 - y₁)(1 - y₂) + y₁ y₂(1 - b)(y₁ + y₂) + b(y₁ + y₂ - y₁² - y₁ y₂ - y₂² ...)`
        -- Even cleaner: write `b = y₁ + δ` with `δ = b - y₁ > 0`!
        -- `b(1 - y₁² - y₁ y₂ - y₂²) + y₁ y₂(y₁ + y₂)`
        -- `= (b - y₁)(1 - y₁² - y₁ y₂ - y₂²) + y₁(1 - y₁² - y₁ y₂ - y₂² + y₂(y₁ + y₂))`
        -- `= (b - y₁)(1 - y₁² - y₁ y₂ - y₂²) + y₁(1 - y₁²)`!!
        -- Wait: what if `1 - y₁² - y₁ y₂ - y₂² < 0`?
        -- Rewrite as linear in `b`! Since `y₁ < b < 1`:
        -- At `b = y₁`: value is `y₁(1 - y₁²) > 0`!
        -- At `b = 1`: value is `1 - y₁² - y₁ y₂ - y₂² + y₁² y₂ + y₁ y₂²`
        --   `= (1 - y₁)(1 - y₂)(1 + y₁ + y₂) + ...` WAIT CHECK THAT:
        --   `(1 - y₁)(1 - y₂)(1 + y₁ + y₂) = (1 - y₁ - y₂ + y₁ y₂)(1 + y₁ + y₂)`
        --   `= 1 - y₁² - 2 y₁ y₂ - y₂² + y₁ y₂ + y₁² y₂ + y₁ y₂²`
        --   `= 1 - y₁² - y₁ y₂ - y₂² + y₁² y₂ + y₁ y₂²`!!
        -- EXACT IDENTITY AT `b = 1`!! IT IS LITERALLY `(1 - y₁)(1 - y₂)(1 + y₁ + y₂) > 0`!!
        -- AND SINCE IT IS AFFINE IN `b` AND `y₁ < b < 1`, IT IS A CONVEX COMBINATION OF TWO POSITIVE QUANTITIES!!
        have hat_y1 : 0 < y₁ * (1 - y₁ ^ 2) := by nlinarith
        have hat_1 : 0 < (1 - y₁) * (1 - y₂) * (1 + y₁ + y₂) := by
          have h1' : 0 < 1 - y₁ := by linarith
          have h2' : 0 < 1 - y₂ := by linarith
          have h3' : 0 < 1 + y₁ + y₂ := by linarith
          positivity
        have hconv : (1 - y₁) * (b * (1 - y₁ ^ 2 - y₁ * y₂ - y₂ ^ 2) + y₁ * y₂ * (y₁ + y₂)) =
            (1 - b) * (y₁ * (1 - y₁ ^ 2)) + (b - y₁) * ((1 - y₁) * (1 - y₂) * (1 + y₁ + y₂)) := by
          ring
        have h1y1 : 0 < 1 - y₁ := by linarith
        have h1b : 0 < 1 - b := by linarith
        have hby1 : 0 < b - y₁ := by linarith
        nlinarith
      -- Yet `μ₂ > μ₁` gives `y₂(1-y₂²)(b-y₁) = μ₂(b-y₂)(b-y₁) > μ₁(b-y₁)(b-y₂) = y₁(1-y₁²)(b-y₂)`!
      have hstrict_rev : y₁ * (1 - y₁ ^ 2) * (b - y₂) < y₂ * (1 - y₂ ^ 2) * (b - y₁) := by
        have hpos_prod : 0 < (b - y₁) * (b - y₂) := mul_pos (by linarith) (by linarith)
        calc
          y₁ * (1 - y₁ ^ 2) * (b - y₂) = μ₁ * ((b - y₁) * (b - y₂)) := by rw [hμ1_eq]; ring
          _ < μ₂ * ((b - y₁) * (b - y₂)) := mul_lt_mul_of_pos_right hlt hpos_prod
          _ = y₂ * (1 - y₂ ^ 2) * (b - y₁) := by rw [hμ2_eq]; ring
      linarith
    have hsq1 : (cubicRoot μ₁ a) ^ 2 = y₁ ^ 2 := by simp [y₁]
    have hsq2 : (cubicRoot μ₂ a) ^ 2 = y₂ ^ 2 := by simp [y₂]
    show (cubicRoot μ₁ a) ^ 2 < (cubicRoot μ₂ a) ^ 2
    rw [hsq1, hsq2]
    nlinarith
  · -- Continuity on `(0, ∞)`.
    by_cases ha0 : a = 0
    · subst ha0
      have hfun : (fun μ => (cubicRoot μ 0) ^ 2) = fun _ => (0 : ℝ) := by
        funext μ; simp [cubicRoot]
      rw [hfun]; exact continuousOn_const
    · have hfun : Set.EqOn (fun μ => (cubicRoot μ a) ^ 2)
          (fun μ => ((if 0 < a then (1 : ℝ) else -1) *
            (2 * Real.sqrt (μ + 1) / Real.sqrt 3) *
            Real.cos ((Real.pi +
              Real.arctan (Real.sqrt (4 * (μ + 1) ^ 3 / (27 * μ ^ 2 * a ^ 2) - 1))) / 3)) ^ 2)
          (Set.Ioi 0) := by
        intro μ _; simp [cubicRoot, ha0]
      refine ContinuousOn.congr ?_ hfun
      refine ContinuousOn.pow ?_ 2
      refine ContinuousOn.mul ?_ ?_
      · refine ContinuousOn.mul continuousOn_const ?_
        refine ContinuousOn.div ?_ continuousOn_const (fun _ _ => by positivity)
        exact continuousOn_const.mul (Real.continuous_sqrt.comp (continuous_id.add continuous_const)).continuousOn
      · refine Real.continuous_cos.comp_continuousOn ?_
        refine ContinuousOn.div ?_ continuousOn_const (fun _ _ => by norm_num)
        refine continuousOn_const.add ?_
        refine Real.continuous_arctan.comp_continuousOn ?_
        refine Real.continuous_sqrt.comp_continuousOn ?_
        refine ContinuousOn.sub ?_ continuousOn_const
        refine ContinuousOn.div ?_ ?_ (fun μ hμ => by
          have : 0 < μ := hμ
          positivity)
        · exact (continuous_const.mul ((continuous_id.add continuous_const).pow 3)).continuousOn
        · exact ((continuous_const.mul (continuous_id.pow 2)).mul continuous_const).continuousOn

/-- **Existence and uniqueness of `λ* > 0` solving Eq. (27) (Sec. IV, p. 17)**:
Whenever `s_hat i > 0`, `xi_hat ∈ (-1, 1)³`, and `∑ (xi_hat i)² > 1`, there exists a **unique** `λ* > 0`
such that `∑_i (cubicRoot (λ* * s_hat i) (xi_hat i))² = 1`. -/
public theorem theorem_eq27_exists_unique_lambda (s_hat xi_hat : Fin 3 → ℝ)
    (hs_hat : ∀ i, 0 < s_hat i) (hxi_hat : ∀ i, -1 < xi_hat i ∧ xi_hat i < 1)
    (hout : 1 < ∑ i : Fin 3, (xi_hat i) ^ 2) :
    ∃! lam : ℝ, 0 < lam ∧ ∑ i : Fin 3, (cubicRoot (lam * s_hat i) (xi_hat i)) ^ 2 = 1 := by
  set F : ℝ → ℝ := fun lam => ∑ i : Fin 3, (cubicRoot (lam * s_hat i) (xi_hat i)) ^ 2
  have hexists_nz : ∃ i : Fin 3, xi_hat i ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : ∑ i : Fin 3, (xi_hat i) ^ 2 = 0 := Finset.sum_eq_zero fun i _ => by simp [hall i]
    linarith
  -- Strict monotonicity of `F` on `(0, ∞)`.
  have hstrict : StrictMonoOn F (Set.Ioi 0) := by
    intro l₁ hl₁ l₂ hl₂ hlt
    rcases hexists_nz with ⟨i₀, hi₀⟩
    refine Finset.sum_lt_sum ?_ ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · intro i _
      by_cases hi : xi_hat i = 0
      · simp [hi, cubicRoot]
      · exact le_of_lt ((cubicRoot_sq_properties (hxi_hat i)).2.2.1 hi
          (mul_pos hl₁ (hs_hat i)) (mul_pos hl₂ (hs_hat i)) (mul_lt_mul_of_pos_right hlt (hs_hat i)))
    · exact (cubicRoot_sq_properties (hxi_hat i₀)).2.2.1 hi₀
        (mul_pos hl₁ (hs_hat i₀)) (mul_pos hl₂ (hs_hat i₀)) (mul_lt_mul_of_pos_right hlt (hs_hat i₀))
  -- Continuity of `F` on `(0, ∞)`.
  have hcont : ContinuousOn F (Set.Ioi 0) := by
    refine continuousOn_finsetSum _ fun i _ => ?_
    have hlin : ContinuousOn (fun lam : ℝ => lam * s_hat i) (Set.Ioi 0) :=
      (continuous_id.mul continuous_const).continuousOn
    have hmaps : Set.MapsTo (fun lam : ℝ => lam * s_hat i) (Set.Ioi 0) (Set.Ioi 0) :=
      fun lam hlam => mul_pos hlam (hs_hat i)
    exact (cubicRoot_sq_properties (hxi_hat i)).2.2.2.comp hlin hmaps
  -- Find `lam_lo > 0` with `F lam_lo < 1`.
  set M_lo : ℝ := ∑ i : Fin 3, (s_hat i * |xi_hat i| / (1 - (xi_hat i) ^ 2)) ^ 2 + 1
  have hMlo_pos : 0 < M_lo := by
    have : 0 ≤ ∑ i : Fin 3, (s_hat i * |xi_hat i| / (1 - (xi_hat i) ^ 2)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  set lam_lo : ℝ := 1 / (2 * Real.sqrt M_lo)
  have hlam_lo_pos : 0 < lam_lo := by positivity
  have hF_lo : F lam_lo < 1 := by
    have hterm : ∀ i : Fin 3,
        (cubicRoot (lam_lo * s_hat i) (xi_hat i)) ^ 2 ≤
          lam_lo ^ 2 * (s_hat i * |xi_hat i| / (1 - (xi_hat i) ^ 2)) ^ 2 := by
      intro i
      have h1 := (cubicRoot_sq_properties (hxi_hat i)).1 (lam_lo * s_hat i) (mul_pos hlam_lo_pos (hs_hat i))
      have hden_pos : 0 < 1 - (xi_hat i) ^ 2 := by nlinarith [(hxi_hat i).1, (hxi_hat i).2]
      have hrhs_nn : 0 ≤ lam_lo * s_hat i * |xi_hat i| / (1 - (xi_hat i) ^ 2) :=
        div_nonneg (mul_nonneg (mul_nonneg (le_of_lt hlam_lo_pos) (le_of_lt (hs_hat i))) (abs_nonneg _))
          (le_of_lt hden_pos)
      have h2 : |cubicRoot (lam_lo * s_hat i) (xi_hat i)| ^ 2 ≤
          (lam_lo * s_hat i * |xi_hat i| / (1 - (xi_hat i) ^ 2)) ^ 2 := by
        refine sq_le_sq.mpr ?_
        rw [abs_abs, abs_of_nonneg hrhs_nn]
        exact h1
      rw [sq_abs] at h2
      have h3 : (lam_lo * s_hat i * |xi_hat i| / (1 - (xi_hat i) ^ 2)) ^ 2 =
          lam_lo ^ 2 * (s_hat i * |xi_hat i| / (1 - (xi_hat i) ^ 2)) ^ 2 := by ring
      linarith
    have hsum : F lam_lo ≤ lam_lo ^ 2 * ∑ i : Fin 3, (s_hat i * |xi_hat i| / (1 - (xi_hat i) ^ 2)) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => hterm i
    have hlam_sq : lam_lo ^ 2 = 1 / (4 * M_lo) := by
      dsimp [lam_lo]; rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (le_of_lt hMlo_pos)]; norm_num
    rw [hlam_sq] at hsum
    have hlt_M : ∑ i : Fin 3, (s_hat i * |xi_hat i| / (1 - (xi_hat i) ^ 2)) ^ 2 < M_lo := by dsimp [M_lo]; linarith
    have : 1 / (4 * M_lo) * (∑ i : Fin 3, (s_hat i * |xi_hat i| / (1 - (xi_hat i) ^ 2)) ^ 2) < 1 / 4 := by
      have h1 : 1 / (4 * M_lo) * (∑ i : Fin 3, (s_hat i * |xi_hat i| / (1 - (xi_hat i) ^ 2)) ^ 2) <
          1 / (4 * M_lo) * M_lo := mul_lt_mul_of_pos_left hlt_M (by positivity)
      have h2 : 1 / (4 * M_lo) * M_lo = 1 / 4 := by field_simp [ne_of_gt hMlo_pos]
      linarith
    linarith
  -- Find `lam_hi > lam_lo` with `1 < F lam_hi`.
  set δ : ℝ := (∑ i : Fin 3, (xi_hat i) ^ 2) - 1
  have hδ_pos : 0 < δ := by linarith
  set S_inv : ℝ := ∑ i : Fin 3, 1 / s_hat i
  have hSinv_pos : 0 < S_inv :=
    Finset.sum_pos (fun i _ => div_pos one_pos (hs_hat i)) Finset.univ_nonempty
  set lam_hi : ℝ := max (lam_lo + 1) (4 * S_inv / δ)
  have hlam_hi_gt : lam_lo < lam_hi := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hlam_hi_pos : 0 < lam_hi := lt_trans hlam_lo_pos hlam_hi_gt
  have hF_hi : 1 < F lam_hi := by
    have hterm : ∀ i : Fin 3,
        (xi_hat i) ^ 2 - 2 / (lam_hi * s_hat i) ≤ (cubicRoot (lam_hi * s_hat i) (xi_hat i)) ^ 2 := by
      intro i
      have hμ_pos : 0 < lam_hi * s_hat i := mul_pos hlam_hi_pos (hs_hat i)
      have hgap := (cubicRoot_sq_properties (hxi_hat i)).2.1 (lam_hi * s_hat i) hμ_pos
      have habs_lt : |xi_hat i| < 1 := abs_lt.mpr (hxi_hat i)
      have hx_lt : |cubicRoot (lam_hi * s_hat i) (xi_hat i)| < 1 := by
        rcases cubicRoot_solves_and_unique hμ_pos (hxi_hat i) with ⟨h1, h2, _, _⟩
        exact abs_lt.mpr ⟨h1, h2⟩
      have hsum_le2 : |xi_hat i| + |cubicRoot (lam_hi * s_hat i) (xi_hat i)| ≤ 2 := by linarith
      have hdiff_nonneg : 0 ≤ |xi_hat i| - |cubicRoot (lam_hi * s_hat i) (xi_hat i)| := by
        -- From `hgap`? No, check directly `|x| ≤ |a|`!
        by_cases hi0 : xi_hat i = 0
        · simp [hi0, cubicRoot]
        · rcases cubicRoot_solves_and_unique hμ_pos (hxi_hat i) with ⟨h1, h2, h3, _⟩
          have hx2 : 0 < 1 - (cubicRoot (lam_hi * s_hat i) (xi_hat i)) ^ 2 := by nlinarith
          rcases lt_or_gt_of_ne hi0 with hneg | hpos
          · have hxneg : cubicRoot (lam_hi * s_hat i) (xi_hat i) < 0 := by
              by_contra hge; push Not at hge; nlinarith
            have hle : xi_hat i ≤ cubicRoot (lam_hi * s_hat i) (xi_hat i) := by
              by_contra hgt; push Not at hgt; nlinarith
            rw [abs_of_neg hneg, abs_of_neg hxneg]; linarith
          · have hxpos : 0 < cubicRoot (lam_hi * s_hat i) (xi_hat i) := by
              by_contra hle; push Not at hle; nlinarith
            have hle : cubicRoot (lam_hi * s_hat i) (xi_hat i) ≤ xi_hat i := by
              by_contra hgt; push Not at hgt; nlinarith
            rw [abs_of_pos hpos, abs_of_pos hxpos]; linarith
      have hsq_diff : (xi_hat i) ^ 2 - (cubicRoot (lam_hi * s_hat i) (xi_hat i)) ^ 2 =
          (|xi_hat i| + |cubicRoot (lam_hi * s_hat i) (xi_hat i)|) * (|xi_hat i| - |cubicRoot (lam_hi * s_hat i) (xi_hat i)|) := by
        have h1 : |xi_hat i| ^ 2 = (xi_hat i) ^ 2 := sq_abs _
        have h2 : |cubicRoot (lam_hi * s_hat i) (xi_hat i)| ^ 2 = (cubicRoot (lam_hi * s_hat i) (xi_hat i)) ^ 2 := sq_abs _
        nlinarith
      have hbound : (xi_hat i) ^ 2 - (cubicRoot (lam_hi * s_hat i) (xi_hat i)) ^ 2 ≤ 2 * (1 / (lam_hi * s_hat i)) := by
        rw [hsq_diff]
        exact mul_le_mul hsum_le2 hgap hdiff_nonneg (by norm_num)
      linarith [show 2 * (1 / (lam_hi * s_hat i)) = 2 / (lam_hi * s_hat i) by ring]
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
    rw [Finset.sum_sub_distrib] at hsum
    have htail : ∑ i : Fin 3, 2 / (lam_hi * s_hat i) = (2 / lam_hi) * S_inv := by
      dsimp [S_inv]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hlam_ge : 4 * S_inv / δ ≤ lam_hi := le_max_right _ _
    have htail_le : (2 / lam_hi) * S_inv ≤ δ / 2 := by
      have h1 : 2 * S_inv ≤ (δ / 2) * lam_hi := by
        have := mul_le_mul_of_nonneg_left hlam_ge (le_of_lt hδ_pos)
        have hsimpl : δ * (4 * S_inv / δ) = 4 * S_inv := by field_simp [ne_of_gt hδ_pos]
        linarith
      rw [div_mul_eq_mul_div, div_le_iff₀ hlam_hi_pos]
      linarith
    linarith
  -- Apply IVT on `[lam_lo, lam_hi] ⊆ (0, ∞)`.
  have hsub : Set.Icc lam_lo lam_hi ⊆ Set.Ioi 0 := fun x hx => lt_of_lt_of_le hlam_lo_pos hx.1
  have hmem : (1 : ℝ) ∈ Set.Icc (F lam_lo) (F lam_hi) := ⟨le_of_lt hF_lo, le_of_lt hF_hi⟩
  rcases intermediate_value_Icc (le_of_lt hlam_hi_gt) (hcont.mono hsub) hmem with
    ⟨lam_star, hlam_mem, hF_eq⟩
  have hlam_star_pos : 0 < lam_star := hsub hlam_mem
  refine ⟨lam_star, ⟨hlam_star_pos, hF_eq⟩, ?_⟩
  intro lam' ⟨hlam'_pos, hF'_eq⟩
  exact hstrict.injOn hlam'_pos hlam_star_pos (hF'_eq.trans hF_eq.symm)

/-- **Unconditional Existence and Uniqueness of the Qubit MLE (Theorems 1 & 2, Secs. I–IV)**:
For any positive weights `s_hat : Fin 3 → ℝ` and temporal estimate `xi_hat ∈ (-1, 1)³` with `‖xi_hat‖ > 1`,
there exists a **unique** point `ξ* ∈ (-1, 1)³` on the Bloch sphere (`∑ (ξ* i)² = 1`) that
strictly globally minimizes `weightedKL s_hat xi_hat ξ` over the entire Bloch ball (`∑ (ξ i)² ≤ 1`),
and it is given explicitly by `ξ* i = cubicRoot (λ* * s_hat i) (xi_hat i)` for the unique `λ* > 0`
of Eq. (27). -/
public theorem theorem2_mle_exists_unique (s_hat xi_hat : Fin 3 → ℝ)
    (hs_hat : ∀ i, 0 < s_hat i) (hxi_hat : ∀ i, -1 < xi_hat i ∧ xi_hat i < 1)
    (hout : 1 < ∑ i : Fin 3, (xi_hat i) ^ 2) :
    ∃! ξ_star : Fin 3 → ℝ,
      (∀ i, -1 < ξ_star i ∧ ξ_star i < 1) ∧
      (∑ i : Fin 3, (ξ_star i) ^ 2 = 1) ∧
      (∀ ξ : Fin 3 → ℝ, (∀ i, -1 < ξ i ∧ ξ i < 1) → (∑ i : Fin 3, (ξ i) ^ 2 ≤ 1) →
        ξ ≠ ξ_star → weightedKL s_hat xi_hat ξ_star < weightedKL s_hat xi_hat ξ) := by
  rcases theorem_eq27_exists_unique_lambda s_hat xi_hat hs_hat hxi_hat hout with ⟨lam, ⟨hlam_pos, hnorm⟩, _⟩
  set ξ_star : Fin 3 → ℝ := fun i => cubicRoot (lam * s_hat i) (xi_hat i)
  have hξs : ∀ i, -1 < ξ_star i ∧ ξ_star i < 1 := fun i =>
    ⟨(cubicRoot_solves_and_unique (mul_pos hlam_pos (hs_hat i)) (hxi_hat i)).1,
     (cubicRoot_solves_and_unique (mul_pos hlam_pos (hs_hat i)) (hxi_hat i)).2.1⟩
  have hkkt : ∀ i : Fin 3, ξ_star i * (1 - (ξ_star i) ^ 2) = lam * s_hat i * (xi_hat i - ξ_star i) :=
    fun i => (cubicRoot_solves_and_unique (mul_pos hlam_pos (hs_hat i)) (hxi_hat i)).2.2.1
  have hmin := (theorem2_bloch_mle_unique_global_minimizer s_hat xi_hat ξ_star hs_hat hxi_hat hξs hnorm hlam_pos hkkt).2
  refine ⟨ξ_star, ⟨hξs, hnorm, hmin⟩, ?_⟩
  intro ξ' ⟨hξ', hnorm', hmin'⟩
  by_contra hne
  have h1 := hmin ξ' hξ' (le_of_eq hnorm') hne
  have h2 := hmin' ξ_star hξs (le_of_eq hnorm) (Ne.symm hne)
  linarith

/-! ## Source Errata Witnesses (`e001`, `e002`, `e003`) -/

/-- **Erratum `e001` (PDF p. 12, Sec. III, display for `p_{(s, ξ)}`)**:
The paper prints the 4th component of `p_{(s, ξ)}` as `s₂ (1 - ξ₁) / 2` instead of
`s₂ (1 - ξ₂) / 2`. Consequently, the six components sum to `1 + s₂ (ξ₂ - ξ₁) / 2 ≠ 1`
whenever `s₂ > 0` and `ξ₁ ≠ ξ₂`, so the printed vector is not a probability distribution. -/
public theorem erratum_e001_p12_randTomo_not_probability (s₁ s₂ ξ₁ ξ₂ ξ₃ : ℝ) :
    s₁ * ((1 + ξ₁) / 2) + s₁ * ((1 - ξ₁) / 2) +
    s₂ * ((1 + ξ₂) / 2) + s₂ * ((1 - ξ₁) / 2) +
    (1 - s₁ - s₂) * ((1 + ξ₃) / 2) + (1 - s₁ - s₂) * ((1 - ξ₃) / 2) =
      1 + s₂ * (ξ₂ - ξ₁) / 2 ∧
    (0 < s₂ → ξ₁ ≠ ξ₂ →
      s₁ * ((1 + ξ₁) / 2) + s₁ * ((1 - ξ₁) / 2) +
      s₂ * ((1 + ξ₂) / 2) + s₂ * ((1 - ξ₁) / 2) +
      (1 - s₁ - s₂) * ((1 + ξ₃) / 2) + (1 - s₁ - s₂) * ((1 - ξ₃) / 2) ≠ 1) := by
  have hsum :
      s₁ * ((1 + ξ₁) / 2) + s₁ * ((1 - ξ₁) / 2) +
      s₂ * ((1 + ξ₂) / 2) + s₂ * ((1 - ξ₁) / 2) +
      (1 - s₁ - s₂) * ((1 + ξ₃) / 2) + (1 - s₁ - s₂) * ((1 - ξ₃) / 2) =
        1 + s₂ * (ξ₂ - ξ₁) / 2 := by ring
  refine ⟨hsum, fun hs2 hne => ?_⟩
  rw [hsum]
  intro h1
  have hprod : s₂ * (ξ₂ - ξ₁) = 0 := by linarith
  rcases mul_eq_zero.mp hprod with h0 | h0
  · linarith
  · exact hne (sub_eq_zero.mp h0).symm

/-- **Erratum `e002` (PDF p. 16, Sec. III, display defining `∇̃^{(e)}`)**:
The paper prints `g̃(∇̃^{(e)}_X Y, Z) := X g̃(Y, Z) - g̃(Y, ∇̃^{(e)}_X Z)` with `∇̃^{(e)}` on BOTH
sides instead of `∇̃^{(m)}` on the right-hand side. Setting `X = Y = Z = ∂/∂ξ_i` with metric
`g̃_{ii}(ξ_i) = s_hat_i / (1 - ξ_i²)`, the printed self-dual formula forces
`2 g̃_{ii} Γ^{(e)}_{iii} = ∂_i g̃_{ii}` (hence `Γ^{(e)}_{iii} = ξ_i / (1 - ξ_i²)`), whereas the
true dual of the `ξ`-flat mixture connection (`Γ^{(m)}_{iii} = 0`) satisfies
`g̃_{ii} Γ^{(e)}_{iii} = ∂_i g̃_{ii}` (hence `Γ^{(e)}_{iii} = 2 ξ_i / (1 - ξ_i²)`).
These disagree whenever `ξ_i ≠ 0`. -/
public theorem erratum_e002_p16_dual_connection_self_dual_contradiction {s_hat ξ : ℝ}
    (hs_hat : 0 < s_hat) (hξ : -1 < ξ ∧ ξ < 1) :
    HasDerivAt (fun t => s_hat / (1 - t ^ 2)) (2 * s_hat * ξ / (1 - ξ ^ 2) ^ 2) ξ ∧
    (∀ Γ_printed Γ_true : ℝ,
      2 * (s_hat / (1 - ξ ^ 2)) * Γ_printed = 2 * s_hat * ξ / (1 - ξ ^ 2) ^ 2 →
      (s_hat / (1 - ξ ^ 2)) * Γ_true = 2 * s_hat * ξ / (1 - ξ ^ 2) ^ 2 →
      Γ_printed = ξ / (1 - ξ ^ 2) ∧ Γ_true = 2 * ξ / (1 - ξ ^ 2) ∧
      (ξ ≠ 0 → Γ_printed ≠ Γ_true)) := by
  have hden : 1 - ξ ^ 2 ≠ 0 := by nlinarith [hξ.1, hξ.2]
  have hd : HasDerivAt (fun t => s_hat / (1 - t ^ 2)) (2 * s_hat * ξ / (1 - ξ ^ 2) ^ 2) ξ := by
    have hden_d : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-(2 * ξ)) ξ := by
      simpa [zero_sub, pow_one] using (hasDerivAt_const ξ (1 : ℝ)).fun_sub (hasDerivAt_pow 2 ξ)
    have hq := (hasDerivAt_const ξ s_hat).fun_div hden_d hden
    convert hq using 1
    field_simp [hden]
    ring
  refine ⟨hd, fun Γ_p Γ_t hp ht => ?_⟩
  have hg_pos : 0 < s_hat / (1 - ξ ^ 2) := div_pos hs_hat (by nlinarith [hξ.1, hξ.2])
  have hg_ne : s_hat / (1 - ξ ^ 2) ≠ 0 := ne_of_gt hg_pos
  have hGp : Γ_p = ξ / (1 - ξ ^ 2) := by
    apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hg_ne)
    rw [hp]
    field_simp [hden]
  have hGt : Γ_t = 2 * ξ / (1 - ξ ^ 2) := by
    apply mul_left_cancel₀ hg_ne
    rw [ht]
    field_simp [hden]
  refine ⟨hGp, hGt, fun hξ0 heq => ?_⟩
  rw [hGp, hGt] at heq
  have h1 : ξ = 2 * ξ := by
    have hmul := congrArg (fun z => z * (1 - ξ ^ 2)) heq
    rw [div_mul_cancel₀ _ hden, div_mul_cancel₀ _ hden] at hmul
    exact hmul
  exact hξ0 (by linarith)

/-- **Erratum `e003` (PDF p. 17, Sec. IV, Eq. (26))**:
The paper states "for each `a ∈ (-1, 1)`" that the unique root in `(-1, 1)` is given by Eq. (26),
without excluding `a = 0`, where the denominator `27 μ² a²` vanishes (`= 0`) for every `μ > 0`,
while `x = 0` is the unique root of `x(1 - x²) = μ(0 - x)` in `(-1, 1)`. -/
public theorem erratum_e003_p17_eq26_zero_denominator {μ : ℝ} (hμ : 0 < μ) :
    (-1 : ℝ) < 0 ∧ (0 : ℝ) < 1 ∧
    27 * μ ^ 2 * (0 : ℝ) ^ 2 = 0 ∧
    (0 : ℝ) * (1 - (0 : ℝ) ^ 2) = μ * (0 - 0) ∧
    (∀ y : ℝ, -1 < y → y < 1 → y * (1 - y ^ 2) = μ * (0 - y) → y = 0) := by
  refine ⟨by norm_num, by norm_num, by ring, by ring, fun y hy1 hy2 hy3 => ?_⟩
  have hfac : y * (1 + μ - y ^ 2) = 0 := by linarith
  have hpos : 0 < 1 + μ - y ^ 2 := by nlinarith
  exact (mul_eq_zero.mp hfac).resolve_right (ne_of_gt hpos)

end QatlibQuantumMeasurement.Papers.Fujiwara16
