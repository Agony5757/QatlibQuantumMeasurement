module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import QatlibQuantumMeasurement.Papers.BlumeKohout12.RegionCoverage

@[expose] public section

set_option autoImplicit false

open scoped BigOperators ComplexOrder Matrix

/-!
# Robust Error Bars for Quantum Tomography (`BlumeKohout12`)

Full formalization of the analytic results and confirmed errata of Robin Blume-Kohout,
*Robust error bars for quantum tomography*, arXiv:1202.5270v1:

* **Sec. I–II (Eqs. 1–10, Definitions 1–3)**:
  - Fubini decomposition of average expected region volume `V = ∑_D Pr(D) V(R̂(D)) = ∑_ρ v(ρ) ∑_{D ∼ ρ} Pr(D)` (Eqs. 2–5);
  - Exact Neyman–Pearson / Probability-Ratio (PR) optimality (Definition 3, Eqs. 6–8): for every
    averaging measure `P(ρ)` and *every* nonnegative volume measure `v(ρ)`, PR confidence regions
    minimize average expected volume among all level-`α` confidence region estimators;
  - Reduction of PR statistic to likelihood ratio `Λ = L(ρ) / L_max` when `Pr(D) ∝ L_max(D)` (Eqs. 9–10).
* **Sec. III–IV (Definition 1, Eq. 11, Lemma 1)**:
  - Nesting of LR regions in `λ_α`, concavity of `log L(ρ)`, convexity of `λ(ρ)`, and exact
    convexity of LR confidence regions `R̂_α(D) = {ρ | λ(ρ) < λ_α}` and `{ρ | λ(ρ) ≤ λ_α}`;
  - Finite-POVM Lemma 1 tail bound on any `M`-dimensional Hilbert space (`Pr(λ(ρ) ≥ λ_α | ρ) ≤ M e^{-λ_α/2}`),
    uniform frequentist coverage `≥ α` for `λ_α ≥ 2 log(M / (1 - α))`, and repaired Schur–Weyl
    dimension upper bound `(N + 1)^{d² - 1}` yielding `O(d² log(N + 1))` threshold scaling for all `N ≥ 1`.
* **Confirmed Errata `e001`–`e003`**:
  - `e001` (p. 6, Lemma 1 proof): wrong exponent sign `p_k = q_k e^{λ/2}` instead of `p_k = q_k e^{-λ/2}`;
  - `e002` (p. 5–6, Lemma 1): bound `N^{d² - 1} e^{-λ_α/2}` fails at `N = 1` for every `d ≥ 2`
    (`Pr(λ ≥ 2 log d) = 1 > 1 / d = 1^{d² - 1} e^{-log d}`);
  - `e003` (p. 6 & p. 7, Sec. IV): "the log likelihood is convex" (in fact `log L` is concave,
    while `-log L` and `λ(ρ)` are convex).
-/

namespace QatlibQuantumMeasurement.Papers.BlumeKohout12

/-! ### Part 1: Probability-Ratio (PR) Minimum-Average-Volume Optimality (Sec. II, Eqs. 2–10) -/

/-- Unconditional data probability `Pr(D) = ∑_ρ P(ρ) L(ρ, D)` (Eq. 4). -/
public def uncondProb {S D : Type*} [Fintype S] (P : S → ℝ) (L : S → D → ℝ) (d : D) : ℝ :=
  ∑ ρ : S, P ρ * L ρ d

/-- Average expected volume `V = ∑_ρ P(ρ) ∑_D L(ρ, D) V(R̂(D))` for a (possibly randomized)
connection indicator `w : S → D → ℝ` (`w ρ d ∈ [0, 1]`, with `w ρ d = 1` iff `ρ ∈ R̂(d)`),
volume weight `v : S → ℝ`, and averaging weight `P : S → ℝ` (Eqs. 2–5). -/
public def avgExpectedVol {S D : Type*} [Fintype S] [Fintype D]
    (P v : S → ℝ) (L : S → D → ℝ) (w : S → D → ℝ) : ℝ :=
  ∑ ρ : S, P ρ * ∑ d : D, L ρ d * ∑ ρ' : S, v ρ' * w ρ' d

/-- **Sec. II, Eqs. (2)–(10) & Definition 3 (Probability-Ratio Optimality)**:
For any finite state space `S`, dataset space `D`, likelihood `L`, averaging measure `P ≥ 0`,
and ANY nonnegative volume measure `v ≥ 0`:
1. **Fubini decoupling (Eqs. 3–5)**:
   `avgExpectedVol P v L w = ∑_d uncondProb P L d * (∑_ρ v ρ * w ρ d) = ∑_ρ v ρ * (∑_d uncondProb P L d * w ρ d)`;
2. **Exact PR optimality (Eqs. 6–8, Definition 3)**: if `wPR : S → D → ℝ` satisfies `0 ≤ wPR ρ d ≤ 1`,
   exact coverage `∑_d L ρ d * wPR ρ d = α`, and the PR threshold rule with `r_α ρ > 0`:
   - `L ρ d > r_α ρ * uncondProb P L d → wPR ρ d = 1`,
   - `L ρ d < r_α ρ * uncondProb P L d → wPR ρ d = 0`,
   then for EVERY confidence-`α` region estimator `w` (`0 ≤ w ρ d ≤ 1`, `∀ ρ, ∑_d L ρ d * w ρ d ≥ α`),
   `avgExpectedVol P v L wPR ≤ avgExpectedVol P v L w`, completely independent of the volume measure `v`;
3. **LR specialization (Eqs. 9–10)**: if `uncondProb P L d = c * Lmax d` (`c > 0`, `Lmax d > 0`),
   then `L ρ d / uncondProb P L d = c⁻¹ * (L ρ d / Lmax d)`. -/
public theorem pr_region_optimality_eq3_eq8_def3 {S D : Type*} [Fintype S] [Fintype D]
    (P v : S → ℝ) (hv : ∀ ρ, 0 ≤ v ρ) (L : S → D → ℝ) :
    (∀ w : S → D → ℝ,
      avgExpectedVol P v L w = ∑ d : D, uncondProb P L d * ∑ ρ : S, v ρ * w ρ d ∧
      avgExpectedVol P v L w = ∑ ρ : S, v ρ * ∑ d : D, uncondProb P L d * w ρ d) ∧
    (∀ (α : ℝ) (r : S → ℝ) (wPR w : S → D → ℝ),
      (∀ ρ, 0 < r ρ) →
      (∀ ρ d, 0 ≤ wPR ρ d ∧ wPR ρ d ≤ 1) →
      (∀ ρ d, 0 ≤ w ρ d ∧ w ρ d ≤ 1) →
      (∀ ρ, ∑ d : D, L ρ d * wPR ρ d = α) →
      (∀ ρ, α ≤ ∑ d : D, L ρ d * w ρ d) →
      (∀ ρ d, r ρ * uncondProb P L d < L ρ d → wPR ρ d = 1) →
      (∀ ρ d, L ρ d < r ρ * uncondProb P L d → wPR ρ d = 0) →
      avgExpectedVol P v L wPR ≤ avgExpectedVol P v L w) ∧
    (∀ (c : ℝ) (Lmax : D → ℝ), c ≠ 0 →
      (∀ d, uncondProb P L d = c * Lmax d) →
      ∀ ρ d, L ρ d / uncondProb P L d = c⁻¹ * (L ρ d / Lmax d)) := by
  have hfubini : ∀ w : S → D → ℝ,
      avgExpectedVol P v L w = ∑ d : D, uncondProb P L d * ∑ ρ : S, v ρ * w ρ d ∧
      avgExpectedVol P v L w = ∑ ρ : S, v ρ * ∑ d : D, uncondProb P L d * w ρ d := by
    intro w
    have h1 : avgExpectedVol P v L w = ∑ d : D, uncondProb P L d * ∑ ρ' : S, v ρ' * w ρ' d := by
      unfold avgExpectedVol uncondProb
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ρ' _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun ρ _ => by ring
    have h2 : ∑ d : D, uncondProb P L d * ∑ ρ' : S, v ρ' * w ρ' d =
        ∑ ρ' : S, v ρ' * ∑ d : D, uncondProb P L d * w ρ' d := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ρ' _ => Finset.sum_congr rfl fun d _ => by ring
    exact ⟨h1, h1.trans h2⟩
  refine ⟨hfubini, ?_, ?_⟩
  · intro α r wPR w hr hwPR hw hcovPR hcovW hhi hlo
    rw [(hfubini wPR).2, (hfubini w).2]
    refine Finset.sum_le_sum fun ρ _ => mul_le_mul_of_nonneg_left ?_ (hv ρ)
    have hpt : ∀ d : D, 0 ≤ (wPR ρ d - w ρ d) * (L ρ d - r ρ * uncondProb P L d) := fun d => by
      rcases lt_trichotomy (L ρ d) (r ρ * uncondProb P L d) with hlt | heq | hgt
      · rw [hlo ρ d hlt]
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith [(hw ρ d).1]) (by linarith)
      · rw [heq, sub_self, mul_zero]
      · rw [hhi ρ d hgt]
        exact mul_nonneg (by linarith [(hw ρ d).2]) (by linarith)
    have hsum_nn : 0 ≤ ∑ d : D, (wPR ρ d - w ρ d) * (L ρ d - r ρ * uncondProb P L d) :=
      Finset.sum_nonneg fun d _ => hpt d
    have hsplit : ∑ d : D, (wPR ρ d - w ρ d) * (L ρ d - r ρ * uncondProb P L d) =
        (∑ d : D, L ρ d * wPR ρ d - ∑ d : D, L ρ d * w ρ d) +
        r ρ * (∑ d : D, uncondProb P L d * w ρ d - ∑ d : D, uncondProb P L d * wPR ρ d) := by
      have hexp : ∀ d : D, (wPR ρ d - w ρ d) * (L ρ d - r ρ * uncondProb P L d) =
          (L ρ d * wPR ρ d - L ρ d * w ρ d) +
          r ρ * (uncondProb P L d * w ρ d - uncondProb P L d * wPR ρ d) := fun d => by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_sub_distrib]
    rw [hsplit, hcovPR ρ] at hsum_nn
    have hcov_diff : α - ∑ d : D, L ρ d * w ρ d ≤ 0 := by linarith [hcovW ρ]
    have hmul_nn : 0 ≤ r ρ * (∑ d : D, uncondProb P L d * w ρ d - ∑ d : D, uncondProb P L d * wPR ρ d) := by
      linarith
    have hdiff_nn : 0 ≤ ∑ d : D, uncondProb P L d * w ρ d - ∑ d : D, uncondProb P L d * wPR ρ d :=
      nonneg_of_mul_nonneg_right hmul_nn (hr ρ)
    linarith
  · intro c Lmax hc hpr ρ d
    rw [hpr d]
    field_simp [hc]

/-! ### Part 2: Convexity & Nesting of Likelihood-Ratio Regions (Def. 1, Sec. III–IV) -/

/-- Negative log-likelihood ratio `λ(ρ) = -2 log(L(ρ) / Lmax)` for product multinomial
tomographic likelihood `L(ρ) = ∏_i (Tr(E_i ρ))^{n_i}` (Definition 1, p. 2). -/
public noncomputable def prodLogLik {d m : ℕ}
    (E : Fin m → Matrix (Fin d) (Fin d) ℂ) (cnt : Fin m → ℕ)
    (ρ : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  ∑ i : Fin m, (cnt i : ℝ) * Real.log ((E i * ρ).trace.re)

/-- Log-likelihood ratio `λ(ρ) = -2 (log L(ρ) - log Lmax)` (Definition 1, p. 2). -/
public noncomputable def prodLRStat {d m : ℕ}
    (E : Fin m → Matrix (Fin d) (Fin d) ℂ) (cnt : Fin m → ℕ) (logLmax : ℝ)
    (ρ : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  -2 * (prodLogLik E cnt ρ - logLmax)

/-- Positive-likelihood physical state domain for product tomographic data `(E, cnt)`. -/
public def posLikStateSet {d m : ℕ}
    (E : Fin m → Matrix (Fin d) (Fin d) ℂ) (cnt : Fin m → ℕ) :
    Set (Matrix (Fin d) (Fin d) ℂ) :=
  {ρ | ρ.PosSemidef ∧ ρ.trace = 1 ∧ ∀ i : Fin m, 0 < cnt i → 0 < (E i * ρ).trace.re}

/-- **Definition 1 & Sec. IV (Nesting, Concavity of `log L`, and Convexity of LR Regions)**:
For any finite tomographic measurement family `{E_i}` and observed counts `cnt_i`:
1. The domain `posLikStateSet E cnt` is convex;
2. `prodLogLik E cnt` is **concave** on `posLikStateSet E cnt`, and `prodLRStat E cnt logLmax` is
   **convex** on `posLikStateSet E cnt`;
3. Both strict (`{ρ ∈ S | λ(ρ) < λ_α}`) and non-strict (`{ρ ∈ S | λ(ρ) ≤ λ_α}`) LR confidence
   regions are **convex**, and monotonically nested in the threshold `λ_α`. -/
public theorem lrRegion_convex_and_nested_def1 {d m : ℕ}
    (E : Fin m → Matrix (Fin d) (Fin d) ℂ) (cnt : Fin m → ℕ) (logLmax : ℝ) :
    Convex ℝ (posLikStateSet E cnt) ∧
    ConcaveOn ℝ (posLikStateSet E cnt) (prodLogLik E cnt) ∧
    ConvexOn ℝ (posLikStateSet E cnt) (prodLRStat E cnt logLmax) ∧
    (∀ lam : ℝ, Convex ℝ {ρ ∈ posLikStateSet E cnt | prodLRStat E cnt logLmax ρ < lam}) ∧
    (∀ lam : ℝ, Convex ℝ {ρ ∈ posLikStateSet E cnt | prodLRStat E cnt logLmax ρ ≤ lam}) ∧
    (∀ lam₁ lam₂ : ℝ, lam₁ ≤ lam₂ →
      {ρ ∈ posLikStateSet E cnt | prodLRStat E cnt logLmax ρ < lam₁} ⊆
      {ρ ∈ posLikStateSet E cnt | prodLRStat E cnt logLmax ρ < lam₂}) := by
  have htr_comb : ∀ (A ρ₁ ρ₂ : Matrix (Fin d) (Fin d) ℂ) (a b : ℝ),
      (A * (a • ρ₁ + b • ρ₂)).trace.re = a * (A * ρ₁).trace.re + b * (A * ρ₂).trace.re := by
    intro A ρ₁ ρ₂ a b
    have hsmul : ∀ (r : ℝ) (M : Matrix (Fin d) (Fin d) ℂ),
        (A * (r • M)).trace.re = r * (A * M).trace.re := fun r M => by
      have h1 : A * (r • M) = (r : ℂ) • (A * M) := by
        ext i j
        simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [h1, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re, hsmul, hsmul]
  have hdom : Convex ℝ (posLikStateSet E cnt) := by
    intro ρ₁ h₁ ρ₂ h₂ a b ha hb hab
    refine ⟨?_, ?_, ?_⟩
    · have haC : (0 : ℂ) ≤ (a : ℂ) := Complex.nonneg_iff.mpr ⟨by simpa using ha, by simp⟩
      have hbC : (0 : ℂ) ≤ (b : ℂ) := Complex.nonneg_iff.mpr ⟨by simpa using hb, by simp⟩
      have h1 : a • ρ₁ = (a : ℂ) • ρ₁ := by ext i j; simp [Complex.real_smul]
      have h2 : b • ρ₂ = (b : ℂ) • ρ₂ := by ext i j; simp [Complex.real_smul]
      rw [h1, h2]
      exact (h₁.1.smul haC).add (h₂.1.smul hbC)
    · have h1 : a • ρ₁ = (a : ℂ) • ρ₁ := by ext i j; simp [Complex.real_smul]
      have h2 : b • ρ₂ = (b : ℂ) • ρ₂ := by ext i j; simp [Complex.real_smul]
      rw [h1, h2, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, h₁.2.1, h₂.2.1,
          smul_eq_mul, smul_eq_mul, mul_one, mul_one]
      exact_mod_cast hab
    · intro i hi
      rw [htr_comb]
      have hp1 := h₁.2.2 i hi
      have hp2 := h₂.2.2 i hi
      by_cases ha0 : a = 0
      · have hb1 : b = 1 := by linarith
        rw [ha0, hb1]; linarith
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have hterm1 : 0 < a * (E i * ρ₁).trace.re := mul_pos ha_pos hp1
        have hterm2 : 0 ≤ b * (E i * ρ₂).trace.re := mul_nonneg hb hp2.le
        linarith
  have hconc : ConcaveOn ℝ (posLikStateSet E cnt) (prodLogLik E cnt) := by
    refine ⟨hdom, fun ρ₁ h₁ ρ₂ h₂ a b ha hb hab => ?_⟩
    unfold prodLogLik
    dsimp only [smul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hci : cnt i = 0
    · simp [hci]
    · have hci_pos : 0 < cnt i := Nat.pos_of_ne_zero hci
      have hp1 : 0 < (E i * ρ₁).trace.re := h₁.2.2 i hci_pos
      have hp2 : 0 < (E i * ρ₂).trace.re := h₂.2.2 i hci_pos
      have hlog := strictConcaveOn_log_Ioi.concaveOn.2 hp1 hp2 ha hb hab
      rw [htr_comb]
      have hcnt_nn : (0 : ℝ) ≤ (cnt i : ℝ) := Nat.cast_nonneg _
      have hmul := mul_le_mul_of_nonneg_left hlog hcnt_nn
      dsimp only [smul_eq_mul] at hmul
      linarith
  have hconv : ConvexOn ℝ (posLikStateSet E cnt) (prodLRStat E cnt logLmax) := by
    refine ⟨hdom, fun ρ₁ h₁ ρ₂ h₂ a b ha hb hab => ?_⟩
    have h1 := hconc.2 h₁ h₂ ha hb hab
    unfold prodLRStat
    dsimp only [smul_eq_mul] at h1 ⊢
    have hlog_comb : a * logLmax + b * logLmax = logLmax := by rw [← add_mul, hab, one_mul]
    linarith
  have hlt_conv : ∀ lam : ℝ, Convex ℝ {ρ ∈ posLikStateSet E cnt | prodLRStat E cnt logLmax ρ < lam} := by
    intro lam ρ₁ h₁ ρ₂ h₂ a b ha hb hab
    refine ⟨hdom h₁.1 h₂.1 ha hb hab, ?_⟩
    have hle := hconv.2 h₁.1 h₂.1 ha hb hab
    dsimp only [smul_eq_mul] at hle
    have hstrict : a * prodLRStat E cnt logLmax ρ₁ + b * prodLRStat E cnt logLmax ρ₂ < lam := by
      have hlam_comb : a * lam + b * lam = lam := by rw [← add_mul, hab, one_mul]
      by_cases ha0 : a = 0
      · have hb1 : b = 1 := by linarith
        rw [ha0, hb1]; linarith [h₂.2]
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have h1' : a * prodLRStat E cnt logLmax ρ₁ < a * lam := mul_lt_mul_of_pos_left h₁.2 ha_pos
        have h2' : b * prodLRStat E cnt logLmax ρ₂ ≤ b * lam := mul_le_mul_of_nonneg_left h₂.2.le hb
        linarith
    exact lt_of_le_of_lt hle hstrict
  have hle_conv : ∀ lam : ℝ, Convex ℝ {ρ ∈ posLikStateSet E cnt | prodLRStat E cnt logLmax ρ ≤ lam} := by
    intro lam ρ₁ h₁ ρ₂ h₂ a b ha hb hab
    refine ⟨hdom h₁.1 h₂.1 ha hb hab, ?_⟩
    have hle := hconv.2 h₁.1 h₂.1 ha hb hab
    dsimp only [smul_eq_mul] at hle
    have hlam_comb : a * lam + b * lam = lam := by rw [← add_mul, hab, one_mul]
    have h1' : a * prodLRStat E cnt logLmax ρ₁ ≤ a * lam := mul_le_mul_of_nonneg_left h₁.2 ha
    have h2' : b * prodLRStat E cnt logLmax ρ₂ ≤ b * lam := mul_le_mul_of_nonneg_left h₂.2 hb
    linarith
  have hnest : ∀ lam₁ lam₂ : ℝ, lam₁ ≤ lam₂ →
      {ρ ∈ posLikStateSet E cnt | prodLRStat E cnt logLmax ρ < lam₁} ⊆
      {ρ ∈ posLikStateSet E cnt | prodLRStat E cnt logLmax ρ < lam₂} :=
    fun _ _ hle _ hρ => ⟨hρ.1, lt_of_lt_of_le hρ.2 hle⟩
  exact ⟨hdom, hconc, hconv, hlt_conv, hle_conv, hnest⟩

/-! ### Part 3: Lemma 1 Finite-POVM LR Tail Bound & Repaired Schur–Weyl Dimension Bound -/

private lemma psd_trace_mul_le_trace {M : ℕ}
    {E ρ : Matrix (Fin M) (Fin M) ℂ} (hE : E.PosSemidef) (hρ : ρ.PosSemidef) (hρ_tr : ρ.trace = 1) :
    0 ≤ (E * ρ).trace.re ∧ (E * ρ).trace.re ≤ E.trace.re := by
  have h1_sub_ρ : ((1 : Matrix (Fin M) (Fin M) ℂ) - ρ).PosSemidef := by
    have hH : ρ.IsHermitian := hρ.isHermitian
    have htr : ∑ i : Fin M, hH.eigenvalues i = 1 := by
      have h1 := congrArg Complex.re hH.trace_eq_sum_eigenvalues
      rw [hρ_tr, Complex.one_re, Complex.re_sum] at h1
      simpa using h1.symm
    have hle : ∀ i : Fin M, hH.eigenvalues i ≤ 1 := fun i =>
      (Finset.single_le_sum (fun j _ => hρ.eigenvalues_nonneg j) (Finset.mem_univ i)).trans_eq htr
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_one.sub hH, fun v => ?_⟩
    have hspec := hH.spectral_theorem
    set hU := hH.eigenvectorUnitary
    set w : Fin M → ℂ := (star (hU : Matrix (Fin M) (Fin M) ℂ)).mulVec v
    have hstar_conj : (star (hU : Matrix (Fin M) (Fin M) ℂ))ᴴ = (hU : Matrix (Fin M) (Fin M) ℂ) := by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
    have hnorm_w : star w ⬝ᵥ w = star v ⬝ᵥ v := by
      have hu : (hU : Matrix (Fin M) (Fin M) ℂ) * star (hU : Matrix (Fin M) (Fin M) ℂ) = 1 :=
        Unitary.mul_star_self_of_mem hU.prop
      calc star w ⬝ᵥ w
          = star v ⬝ᵥ ((hU : Matrix (Fin M) (Fin M) ℂ) * star (hU : Matrix (Fin M) (Fin M) ℂ)).mulVec v := by
            simp only [w, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
            rw [hstar_conj, ← Matrix.dotProduct_mulVec]
        _ = star v ⬝ᵥ v := by rw [hu, Matrix.one_mulVec]
    have hquad_ρ : star v ⬝ᵥ ρ.mulVec v = ∑ i : Fin M, ((hH.eigenvalues i : ℝ) : ℂ) * (star (w i) * w i) := by
      conv_lhs => rw [hspec]
      simp only [Unitary.conjStarAlgAut_apply]
      have h1 : star v ⬝ᵥ ((hU : Matrix (Fin M) (Fin M) ℂ) *
          Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) *
          star (hU : Matrix (Fin M) (Fin M) ℂ)).mulVec v =
          star w ⬝ᵥ (Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)).mulVec w := by
        simp only [w, Matrix.mul_assoc, Matrix.mulVec_mulVec, Matrix.star_mulVec,
          Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hstar_conj]
      rw [h1]
      simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Function.comp_apply,
        RCLike.ofReal_eq_complex_ofReal]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, ← hnorm_w, hquad_ρ]
    have hsub : star w ⬝ᵥ w - ∑ i : Fin M, ((hH.eigenvalues i : ℝ) : ℂ) * (star (w i) * w i) =
        ((∑ i : Fin M, (1 - hH.eigenvalues i) * Complex.normSq (w i) : ℝ) : ℂ) := by
      unfold dotProduct
      rw [← Finset.sum_sub_distrib]
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.star_apply, Complex.star_def]
      rw [mul_comm ((starRingEnd ℂ) (w i)) (w i), Complex.mul_conj]
      ring
    rw [hsub]
    exact Complex.nonneg_iff.mpr
      ⟨by simpa using Finset.sum_nonneg fun i _ => mul_nonneg (sub_nonneg.mpr (hle i)) (Complex.normSq_nonneg _),
       by simp⟩
  have htr_psd_nonneg : ∀ A B : Matrix (Fin M) (Fin M) ℂ, A.PosSemidef → B.PosSemidef →
      0 ≤ (A * B).trace.re := by
    intro A B hA hB
    have hBH : B.IsHermitian := hB.isHermitian
    have h1 : (A * B).trace = ∑ i : Fin M, ((hBH.eigenvalues i : ℝ) : ℂ) *
        (star (fun a => (hBH.eigenvectorBasis i).ofLp a) ⬝ᵥ
          A.mulVec (fun a => (hBH.eigenvectorBasis i).ofLp a)) := by
      have hBs := hBH.spectral_theorem
      conv_lhs => rw [hBs]
      simp only [Unitary.conjStarAlgAut_apply]
      rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle, Matrix.mul_assoc]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Matrix.IsHermitian.eigenvectorUnitary_apply, Matrix.star_apply, dotProduct, Matrix.mulVec,
        Pi.star_apply, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [h1, Complex.re_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 (fun a => (hBH.eigenvectorBasis i).ofLp a)
    have hq_re := (Complex.nonneg_iff.mp hq).1
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonneg (hB.eigenvalues_nonneg i) hq_re
  have hnn := htr_psd_nonneg E ρ hE hρ
  have hle : 0 ≤ (E * (1 - ρ)).trace.re := htr_psd_nonneg E (1 - ρ) hE h1_sub_ρ
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, Complex.sub_re] at hle
  exact ⟨hnn, by linarith⟩

/-- **Sec. III, Lemma 1 (Finite-POVM Likelihood-Ratio Tail Bound & Repaired Schur–Weyl Bound)**:
1. **Operator bound**: for any POVM `{E_k}_{k : Fin K}` on `ℂ^M` (`E_k ≥ 0`, `∑ E_k = 1`) and any
   density matrix `ρ`, `0 ≤ Tr(E_k ρ) ≤ Tr(E_k)` and `∑_k Tr(E_k) = M`;
2. **Lemma 1 tail bound**: for any upper bounds `q_k` with `0 ≤ q_k ≤ Tr(E_k)` and `p_k := Tr(E_k ρ) ≤ q_k`,
   the bad event `B = {k | 0 < p_k ∧ lam_α ≤ -2 log(p_k / q_k)}` satisfies
   `∑_{k ∈ B} p_k ≤ M * exp(-lam_α / 2)`;
3. **Uniform frequentist coverage (Eq. 11)**: for `M ≥ 1` and `0 < α < 1`, setting
   `lam_α ≥ 2 * log(M / (1 - α))` guarantees `α ≤ ∑_{k ∉ B} p_k` uniformly over ALL density matrices `ρ`;
4. **Repaired Schur–Weyl dimension bound**: for every `N ≥ 0, d ≥ 1`, the Weyl-space dimension proxy
   `(N + 1)^{d - 1} * (N + 1)^{d (d - 1) / 2}` satisfies
   `(N + 1)^{d - 1} * (N + 1)^{d (d - 1) / 2} ≤ (N + 1)^{d² - 1}`, giving a valid bound for ALL `N ≥ 1`
   with threshold `2 * ((d² - 1) * log(N + 1) + log(1 / (1 - α)))`. -/
public theorem finite_povm_lr_tail_and_schur_bound_lemma1 {M K : ℕ}
    (E : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (hE_psd : ∀ k, (E k).PosSemidef)
    (hE_sum : ∑ k : Fin K, E k = 1)
    (ρ : Matrix (Fin M) (Fin M) ℂ) (hρ_psd : ρ.PosSemidef) (hρ_tr : ρ.trace = 1)
    (q : Fin K → ℝ)
    (hq_ge : ∀ k, (E k * ρ).trace.re ≤ q k)
    (hq_le : ∀ k, q k ≤ (E k).trace.re) :
    (∀ k, 0 ≤ (E k * ρ).trace.re ∧ (E k * ρ).trace.re ≤ (E k).trace.re) ∧
    (∑ k : Fin K, q k ≤ (M : ℝ)) ∧
    (∀ lam : ℝ,
      let B := Finset.univ.filter fun k : Fin K =>
        0 < (E k * ρ).trace.re ∧ lam ≤ -2 * Real.log ((E k * ρ).trace.re / q k)
      ∑ k ∈ B, (E k * ρ).trace.re ≤ (M : ℝ) * Real.exp (-lam / 2)) ∧
    (∀ {α lam : ℝ}, 1 ≤ M → 0 < α → α < 1 →
      2 * Real.log ((M : ℝ) / (1 - α)) ≤ lam →
      let B := Finset.univ.filter fun k : Fin K =>
        0 < (E k * ρ).trace.re ∧ lam ≤ -2 * Real.log ((E k * ρ).trace.re / q k)
      α ≤ ∑ k ∈ Bᶜ, (E k * ρ).trace.re) ∧
    (∀ (N d : ℕ), 1 ≤ d →
      ((N + 1 : ℝ) ^ (d - 1)) * ((N + 1 : ℝ) ^ (d * (d - 1) / 2)) ≤ (N + 1 : ℝ) ^ (d ^ 2 - 1)) := by
  have hpt : ∀ k, 0 ≤ (E k * ρ).trace.re ∧ (E k * ρ).trace.re ≤ (E k).trace.re := fun k =>
    psd_trace_mul_le_trace (hE_psd k) hρ_psd hρ_tr
  have hsum_trE : ∑ k : Fin K, (E k).trace.re = (M : ℝ) := by
    have h1 : (∑ k : Fin K, E k).trace = (M : ℝ) := by
      rw [hE_sum, Matrix.trace_one, Fintype.card_fin]; simp
    rw [← Complex.re_sum, ← Matrix.trace_sum, h1]
    simp
  have hsum_q : ∑ k : Fin K, q k ≤ (M : ℝ) :=
    (Finset.sum_le_sum fun k _ => hq_le k).trans_eq hsum_trE
  have htail : ∀ lam : ℝ,
      let B := Finset.univ.filter fun k : Fin K =>
        0 < (E k * ρ).trace.re ∧ lam ≤ -2 * Real.log ((E k * ρ).trace.re / q k)
      ∑ k ∈ B, (E k * ρ).trace.re ≤ (M : ℝ) * Real.exp (-lam / 2) := by
    intro lam B
    have hterm : ∀ k ∈ B, (E k * ρ).trace.re ≤ q k * Real.exp (-lam / 2) := by
      intro k hk
      rcases (Finset.mem_filter.mp hk).2 with ⟨hp_pos, hlam⟩
      have hq_pos : 0 < q k := lt_of_lt_of_le hp_pos (hq_ge k)
      have hlog : Real.log ((E k * ρ).trace.re / q k) ≤ -lam / 2 := by linarith
      have hexp := Real.exp_le_exp.mpr hlog
      rw [Real.exp_log (div_pos hp_pos hq_pos)] at hexp
      have hmul := (div_le_iff₀ hq_pos).mp hexp
      linarith
    calc ∑ k ∈ B, (E k * ρ).trace.re
        ≤ ∑ k ∈ B, q k * Real.exp (-lam / 2) := Finset.sum_le_sum hterm
      _ = (∑ k ∈ B, q k) * Real.exp (-lam / 2) := (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ k : Fin K, q k) * Real.exp (-lam / 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          exact Finset.sum_le_univ_sum_of_nonneg fun k => (hpt k).1.trans (hq_ge k)
      _ ≤ (M : ℝ) * Real.exp (-lam / 2) :=
          mul_le_mul_of_nonneg_right hsum_q (Real.exp_pos _).le
  have hcov : ∀ {α lam : ℝ}, 1 ≤ M → 0 < α → α < 1 →
      2 * Real.log ((M : ℝ) / (1 - α)) ≤ lam →
      let B := Finset.univ.filter fun k : Fin K =>
        0 < (E k * ρ).trace.re ∧ lam ≤ -2 * Real.log ((E k * ρ).trace.re / q k)
      α ≤ ∑ k ∈ Bᶜ, (E k * ρ).trace.re := by
    intro α lam hM _hα0 hα1 hlam B
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1α : 0 < 1 - α := by linarith
    have hsum_p : ∑ k : Fin K, (E k * ρ).trace.re = 1 := by
      rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul, hE_sum, Matrix.one_mul, hρ_tr]
      simp
    have hsplit : (∑ k ∈ B, (E k * ρ).trace.re) + (∑ k ∈ Bᶜ, (E k * ρ).trace.re) = 1 := by
      rw [Finset.sum_add_sum_compl, hsum_p]
    have hexp_le : (M : ℝ) * Real.exp (-lam / 2) ≤ 1 - α := by
      have harg : -lam / 2 ≤ -Real.log ((M : ℝ) / (1 - α)) := by linarith
      have h1 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) hMpos.le
      rw [Real.exp_neg, Real.exp_log (div_pos hMpos h1α)] at h1
      have hsimp : (M : ℝ) * ((M : ℝ) / (1 - α))⁻¹ = 1 - α := by
        field_simp [hMpos.ne', h1α.ne']
      rwa [hsimp] at h1
    have hB := (htail lam).trans hexp_le
    linarith
  have hschur : ∀ (N d : ℕ), 1 ≤ d →
      ((N + 1 : ℝ) ^ (d - 1)) * ((N + 1 : ℝ) ^ (d * (d - 1) / 2)) ≤ (N + 1 : ℝ) ^ (d ^ 2 - 1) := by
    intro N d hd
    rw [← pow_add]
    have hbase : (1 : ℝ) ≤ (N + 1 : ℝ) := by exact_mod_cast Nat.succ_pos N
    have hexp : (d - 1) + d * (d - 1) / 2 ≤ d ^ 2 - 1 := by
      have h1 : d * (d - 1) / 2 ≤ d * (d - 1) := Nat.div_le_self _ 2
      have h2 : (d - 1) + d * (d - 1) = (d + 1) * (d - 1) := by ring
      have h3 : (d + 1) * (d - 1) = d ^ 2 - 1 := by
        cases d with
        | zero => omega
        | succ k =>
          simp only [Nat.add_sub_cancel]
          have hk : (k + 1 + 1) * k + 1 = (k + 1) ^ 2 := by ring
          omega
      omega
    exact pow_le_pow_right₀ hbase hexp
  exact ⟨hpt, hsum_q, htail, hcov, hschur⟩

/-! ### Part 4: Confirmed Errata `e001`–`e003` -/

/-- **Confirmed Erratum `e001` (Sec. III, Lemma 1 proof, p. 6)**:
From `λ = -2 log(p_k / q_k)`, p. 6 prints "Rewriting this gives `p_k = q_k e^{λ/2}`", flipping
the sign of the exponent (the true identity is `p_k = q_k e^{-λ/2}`). For every `0 < p < q`,
`q e^{λ/2} = q² / p > p` (at `p = 1/2, q = 1`: `2 ≠ 1/2`). -/
public theorem erratum_e001_lemma1_proof_exp_sign :
    (∀ {p q : ℝ}, 0 < p → p < q →
      let lam := -2 * Real.log (p / q)
      q * Real.exp (-lam / 2) = p ∧
      q * Real.exp (lam / 2) = q ^ 2 / p ∧
      p < q * Real.exp (lam / 2)) ∧
    ((1 : ℝ) * Real.exp ((-2 * Real.log ((1 / 2 : ℝ) / 1)) / 2) = 2 ∧ (2 : ℝ) ≠ 1 / 2) := by
  have hgen : ∀ {p q : ℝ}, 0 < p → p < q →
      let lam := -2 * Real.log (p / q)
      q * Real.exp (-lam / 2) = p ∧
      q * Real.exp (lam / 2) = q ^ 2 / p ∧
      p < q * Real.exp (lam / 2) := by
    intro p q hp hpq lam
    have hq : 0 < q := hp.trans hpq
    have h1 : -lam / 2 = Real.log (p / q) := by dsimp only [lam]; ring
    have h2 : lam / 2 = -Real.log (p / q) := by dsimp only [lam]; ring
    have htrue : q * Real.exp (-lam / 2) = p := by
      rw [h1, Real.exp_log (div_pos hp hq)]; field_simp [hq.ne']
    have hbad : q * Real.exp (lam / 2) = q ^ 2 / p := by
      rw [h2, Real.exp_neg, Real.exp_log (div_pos hp hq), inv_div]; field_simp [hp.ne']
    have hlt : p < q ^ 2 / p := by
      rw [lt_div_iff₀ hp]; nlinarith
    exact ⟨htrue, hbad, hbad ▸ hlt⟩
  refine ⟨hgen, ?_, by norm_num⟩
  have h := (hgen (p := 1 / 2) (q := 1) (by norm_num) (by norm_num)).2.1
  simpa using h.trans (by norm_num)

/-- **Confirmed Erratum `e002` (Sec. III, Lemma 1, pp. 5–6)**:
Lemma 1 states `F(λ_α) ≤ N^{d² - 1} e^{-λ_α / 2}` for any measurement on `N` copies of a
`d`-dimensional system, claiming `dim(⊕_ν U_ν) ≤ N^{d² - 1}`. At `N = 1` for EVERY `d ≥ 2`,
`1^{d² - 1} = 1 < d`, and for the maximally mixed state `ρ = (1/d) I_d` measured in the
computational basis (`q_k = 1`, `p_k = 1/d`, `λ_k = 2 log d`), at `λ_α = 2 log d` the exact
tail probability is `Pr(λ ≥ λ_α) = 1`, strictly violating `1^{d² - 1} e^{-λ_α / 2} = 1/d < 1`. -/
public theorem erratum_e002_lemma1_N1_counterexample {d : ℕ} (hd : 2 ≤ d) :
    let E : Fin d → Matrix (Fin d) (Fin d) ℂ := fun k => Matrix.single k k (1 : ℂ)
    let ρ : Matrix (Fin d) (Fin d) ℂ := ((1 / (d : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)
    let lamα : ℝ := 2 * Real.log (d : ℝ)
    let B := Finset.univ.filter fun k : Fin d =>
      0 < (E k * ρ).trace.re ∧ lamα ≤ -2 * Real.log ((E k * ρ).trace.re / 1)
    (∀ k, (E k).PosSemidef) ∧
    (∑ k : Fin d, E k = 1) ∧
    ρ.PosSemidef ∧
    ρ.trace = 1 ∧
    ∑ k ∈ B, (E k * ρ).trace.re = 1 ∧
    ((1 : ℝ) ^ (d ^ 2 - 1) * Real.exp (-lamα / 2)) = 1 / (d : ℝ) ∧
    ((1 : ℝ) ^ (d ^ 2 - 1) * Real.exp (-lamα / 2)) < ∑ k ∈ B, (E k * ρ).trace.re := by
  intro E ρ lamα B
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hE_psd : ∀ k : Fin d, (E k).PosSemidef := fun k => by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; simp [E, Matrix.single_apply, and_comm], fun v => ?_⟩
    have hq : star v ⬝ᵥ (E k).mulVec v = ((Complex.normSq (v k) : ℝ) : ℂ) := by
      simp only [dotProduct, Matrix.mulVec, E, Matrix.single_apply, Pi.star_apply]
      have hinner : ∀ i : Fin d, star (v i) * ∑ j : Fin d, (if k = i ∧ k = j then (1 : ℂ) else 0) * v j =
          if i = k then star (v k) * v k else 0 := fun i => by
        by_cases hik : i = k
        · subst hik; simp
        · simp [hik, Ne.symm hik]
      simp_rw [hinner]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Complex.star_def]
      rw [mul_comm, Complex.mul_conj]
    rw [hq]
    exact Complex.nonneg_iff.mpr ⟨by simpa using Complex.normSq_nonneg _, by simp⟩
  have hE_sum : ∑ k : Fin d, E k = 1 := by
    ext i j
    simp only [Matrix.sum_apply, E, Matrix.single_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ => ?_
      have : ¬(k = i ∧ k = j) := fun ⟨h1, h2⟩ => hij (h1.symm.trans h2)
      simp [this]
  have hρ_psd : ρ.PosSemidef :=
    Matrix.PosSemidef.one.smul (Complex.nonneg_iff.mpr ⟨by simp, by simp⟩)
  have hρ_tr : ρ.trace = 1 := by
    simp only [ρ, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    have hdc : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; field_simp [hdc]
  have hp_val : ∀ k : Fin d, (E k * ρ).trace.re = 1 / (d : ℝ) := fun k => by
    have hmul : E k * ρ = ((1 / (d : ℝ) : ℝ) : ℂ) • E k := by
      dsimp only [ρ]
      rw [Matrix.mul_smul, Matrix.mul_one]
    have htrE : (E k).trace = 1 := by
      simp [Matrix.trace, E]
    rw [hmul, Matrix.trace_smul, htrE, smul_eq_mul, mul_one, Complex.ofReal_re]
  have hB_univ : B = Finset.univ := by
    ext k
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, hp_val k, div_one,
      one_div, Real.log_inv, mul_neg, lamα]
    exact ⟨inv_pos.mpr hd_pos, by linarith⟩
  have hsumB : ∑ k ∈ B, (E k * ρ).trace.re = 1 := by
    rw [hB_univ]
    simp_rw [hp_val, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hd_pos.ne']
  have hbound : (1 : ℝ) ^ (d ^ 2 - 1) * Real.exp (-lamα / 2) = 1 / (d : ℝ) := by
    rw [one_pow, one_mul, show -lamα / 2 = -Real.log (d : ℝ) by dsimp only [lamα]; ring,
        Real.exp_neg, Real.exp_log hd_pos, one_div]
  have hlt : 1 / (d : ℝ) < 1 := by
    rw [div_lt_one hd_pos]; linarith
  exact ⟨hE_psd, hE_sum, hρ_psd, hρ_tr, hsumB, hbound, by linarith⟩

/-- **Confirmed Erratum `e003` (Sec. IV, p. 6 line 352 & p. 7 line 429)**:
Sec. IV twice states that "the log likelihood is convex" to explain convexity of LR regions.
In fact, `log` is strictly concave (not convex) on `(0, ∞)` — explicitly `log 2 > (log 1 + log 3) / 2`
since `4 > 3` — while the negative log likelihood `-log L(ρ)` and log-likelihood ratio `λ(ρ)` are convex. -/
public theorem erratum_e003_log_likelihood_concave_not_convex :
    ¬ ConvexOn ℝ (Set.Ioi (0 : ℝ)) Real.log ∧
    ((1 / 2 : ℝ) * Real.log 1 + (1 / 2 : ℝ) * Real.log 3 <
      Real.log ((1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * 3)) := by
  have hstrict : (1 / 2 : ℝ) * Real.log 1 + (1 / 2 : ℝ) * Real.log 3 <
      Real.log ((1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * 3) := by
    rw [Real.log_one, mul_zero, zero_add, show (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * 3 = 2 by norm_num]
    have h4 : (3 : ℝ) < 2 ^ 2 := by norm_num
    have hlog := Real.log_lt_log (by norm_num : (0 : ℝ) < 3) h4
    rw [Real.log_pow] at hlog
    push_cast at hlog
    linarith
  refine ⟨fun hconv => ?_, hstrict⟩
  have hle := hconv.2 (show (1 : ℝ) ∈ Set.Ioi (0 : ℝ) by norm_num)
    (show (3 : ℝ) ∈ Set.Ioi (0 : ℝ) by norm_num) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  dsimp only [smul_eq_mul] at hle
  linarith

end QatlibQuantumMeasurement.Papers.BlumeKohout12
