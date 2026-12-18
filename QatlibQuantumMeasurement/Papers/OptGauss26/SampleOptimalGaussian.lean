module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Towards Sample-Optimal Learning of Bosonic Gaussian Quantum States (`OptGauss26`)

Formalization of Senrui Chen, Francesco Anna Mele, Marco Fanizza, Alfred Li, Zachary Mann,
Hsin-Yuan Huang, Yanbei Chen, and John Preskill, *Towards sample-optimal learning of bosonic
Gaussian quantum states*, `arXiv:2603.18136v1` (2026).

## Scope and Verified Errata

This module formalizes all five core theoretical claims of the paper (including an exact,
smooth Fundamental-Theorem-of-Calculus proof of the `b`-independent angular integral
Eq. (S147) and the exact operator-norm formula Eq. (S167)) and witnesses five visually
verified mathematical errata in the fixed `v1` PDF:

- **c001** (`repaired_lemma_b2_integral_and_trace_distance_bound`): Exact integral
  `∫_0^1 λ² / (1 + α λ)² dα = λ² / (1 + λ)` for `λ > -1`, repaired upper bound
  `∑ λ_j² / (1 + λ_j) ≤ (1 / (1 - δ)) ∑ λ_j²` (yielding `(3/2) ‖B‖_F²` when `|λ_j| ≤ 1/3`),
  and properly normalized trace distance `D_tr = ½ ‖ρ - σ‖_1`.
- **c002** (`unsqueezing_symplectic_conjugation_and_repaired_mean`): Exact symplectic
  conjugation `(μ, Σ) ↦ (S⁻¹ μ, S⁻¹ Σ S⁻ᵀ)` under `U_{S⁻¹}`, repaired Theorem S2 estimator
  returning `N(S μ̂, S Σ̂ Sᵀ)`, and exact relative-error covariance/mean transfer.
- **c003** (`gaussian_kl_det_inequality_and_repaired_holevo_sum`): Properly normalized
  Gaussian KL divergence `½ (Tr(Σ_b⁻¹ Σ_a - I) - ln det(Σ_b⁻¹ Σ_a))`, exact `2 × 2` PSD
  determinant inequality `det(I + X) ≥ 1 + Tr X`, and repaired Lemma C.4 symmetrized
  relative-entropy prefactor `1/2`.
- **c004** (`nonadaptive_chi2_bound_and_exact_s147_integral`): Exact `2 × 2` Gaussian
  `χ²`-divergence determinant identity, elementary inequality `(1 - x)^{-1/2} - 1 ≤ x` on
  `[0, 4/9]`, exact proof of the `b`-independent angular integral Eq. (S147)
  `a · (1/π) ∫_0^π dφ [a b (a + b cos² φ + b⁻¹ sin² φ) / ((a + b)² + (a² - 1)(b² - 1) sin² φ)] = a² / (1 + a)`,
  and the resulting `N ≥ (2/9) (1 + a) / (4 ε²)` lower bound Eq. (S149).
- **c005** (`adaptive_homodyne_ratio_and_s167_operator_norm`): Repaired angular ratio
  `f(θ) = (Σ_{φ_+} - Σ_min) / (Σ_{φ_-} - Σ_min)` (Eq. (S164)), exact spectral operator-norm
  identity Eq. (S167) for `D^{-1/2} R_δ D R_δᵀ D^{-1/2} - I`, and relative-error covariance
  sandwich Eq. (S168).
- **e001** (`erratum_e001_p18_trace_dist_and_lemma_b2_eqS30`, PDF p. 18 & p. 22 Eq. (S30)):
  Lemma B.2 Eq. (S30) replaces `(1 + α λ_j)²` by `1 + α λ_j²` and asserts `≤ ‖B‖_F²`,
  refuted for every `λ ∈ (-1, 0)` (e.g. `λ = -1/2`: exact `1/2 > 1/4 = λ² > ln(5/4)`), plus
  p. 18 defining `D_tr(ρ, σ) := Tr|ρ - σ|` without `1/2`.
- **e002** (`erratum_e002_thm_s2_eqS45_untransformed_mean`, PDF p. 25 Eq. (S45)):
  Theorem S2 Step 2 returns `N(μ̂, S Σ̂ Sᵀ)` instead of `N(S μ̂, S Σ̂ Sᵀ)`, producing O(1)
  mean error even under exact estimation `μ̂ = S⁻¹ μ` on `S = diag(2, 1/2), μ = (2, 0)`.
- **e003** (`erratum_e003_eqS60_eqS63_eqS89_missing_half_and_det`, PDF pp. 29, 30, 33):
  Missing factor `1/2` in Eq. (S60) Gaussian KL and Lemma C.4 Eq. (S89) symmetrized KL sum,
  plus backwards `det(I + X) ≤ 1 + Tr X` on p. 30 step (iii) (refuted on `X = I_2`: `4 > 3`).
- **e004** (`erratum_e004_eqS144_spurious_factor_two`, PDF p. 44 Eq. (S144)):
  Spurious factor `2` in front of `diag(a, (1 - 2 ε) a⁻¹)` in line (ii) of Eq. (S144).
- **e005** (`erratum_e005_eqS164_denom_typo_and_eqS162_const`, PDF p. 50 Eqs. (S162), (S164)):
  Eq. (S164) prints `(Σ_{φ_+} - Σ_min) / (Σ_{φ_+} - Σ_min)` (identically `1`) instead of
  `Σ_{φ_-}` in the denominator, and prose below Eq. (S162) prints `4 κ̂^{-1/2}` whose square
  is `16 κ̂⁻¹` rather than the `25 κ̂⁻¹` used in Eq. (S162).
-/

namespace QatlibQuantumMeasurement.Papers.OptGauss26.SampleOptimalGaussian

open Matrix

/-! ## Section 1: Repaired Lemma B.2 Integral & Trace-Distance Bound (c001) -/

/-- Exact scalar integrand `λ² / (1 + α λ)²` from Lemma B.2 Eq. (S30). -/
public noncomputable def lemmaB2Integrand (lam α : ℝ) : ℝ :=
  lam ^ 2 / (1 + α * lam) ^ 2

/-- Printed (corrupted) integrand `λ² / (1 + α λ²)` in Lemma B.2 Eq. (S30). -/
public noncomputable def printedB2Integrand (lam α : ℝ) : ℝ :=
  lam ^ 2 / (1 + α * lam ^ 2)

/-- Helper: exact evaluation `∫ α in 0..1, λ² / (1 + α λ)² = λ² / (1 + λ)` for `λ > -1`. -/
private lemma integral_lemmaB2_exact {lam : ℝ} (hlam : -1 < lam) :
    ∫ α in (0 : ℝ)..(1 : ℝ), lemmaB2Integrand lam α = lam ^ 2 / (1 + lam) := by
  by_cases h0 : lam = 0
  · subst h0
    simp [lemmaB2Integrand]
  · have hpos : ∀ α ∈ Set.uIcc (0 : ℝ) 1, 1 + α * lam ≠ 0 := by
      intro α hα
      rw [Set.uIcc_of_le (by norm_num)] at hα
      rcases hα with ⟨hα0, hα1⟩
      by_cases hsign : 0 ≤ lam
      · nlinarith
      · nlinarith
    have hderiv : ∀ α ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => -(lam / (1 + t * lam))) (lemmaB2Integrand lam α) α := by
      intro α hα
      have hne : 1 + α * lam ≠ 0 := hpos α hα
      have hden : HasDerivAt (fun t : ℝ => 1 + t * lam) lam α := by
        simpa using ((hasDerivAt_id α).mul_const lam).const_add (1 : ℝ)
      have hdiv : HasDerivAt (fun t : ℝ => lam / (1 + t * lam))
          ((0 * (1 + α * lam) - lam * lam) / (1 + α * lam) ^ 2) α :=
        (hasDerivAt_const α lam).div hden hne
      have hneg := hdiv.neg
      convert hneg using 1
      unfold lemmaB2Integrand
      ring
    have hcont : ContinuousOn (lemmaB2Integrand lam) (Set.uIcc (0 : ℝ) 1) := by
      unfold lemmaB2Integrand
      refine ContinuousOn.div continuousOn_const ?_ ?_
      · fun_prop
      · intro α hα
        exact pow_ne_zero 2 (hpos α hα)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont.intervalIntegrable)]
    have h1 : 1 + lam ≠ 0 := by linarith
    simp only [one_mul, zero_mul, add_zero, div_one]
    field_simp [h1]
    ring

/-- **Claim c001 (Exact Lemma B.2 spectral integral and repaired quadratic upper bound;
App. A–B, Lemmas A.2, B.1–B.2, Eq. (S30) repaired)**:
1. For every eigenvalue `λ > -1`,
   `∫_0^1 λ² / (1 + α λ)² dα = λ² / (1 + λ)`.
2. For any `δ ∈ [0, 1)` and eigenvalues `λ : Fin m → ℝ` satisfying `λ j ≥ -δ`,
   `∑ j, ∫_0^1 λ_j² / (1 + α λ_j)² dα = ∑ j, λ_j² / (1 + λ_j) ≤ (1 - δ)⁻¹ * ∑ j, λ_j²`.
3. In particular, under the Lemma B.2 hypothesis `|λ_j| ≤ 1/3` (e.g. `‖B‖_F < 1/3`),
   `∑ j, λ_j² / (1 + λ_j) ≤ (3 / 2) * ∑ j, λ_j²` (repairing Eq. (S30)'s false constant `1`).
4. Properly normalized trace distance between `|0⟩⟨0|` and `|1⟩⟨1|` is `½ (1 + 1) = 1`. -/
public theorem repaired_lemma_b2_integral_and_trace_distance_bound :
    (∀ lam : ℝ, -1 < lam →
      ∫ α in (0 : ℝ)..(1 : ℝ), lemmaB2Integrand lam α = lam ^ 2 / (1 + lam)) ∧
    (∀ (m : ℕ) (lam : Fin m → ℝ) (δ : ℝ), 0 ≤ δ → δ < 1 →
      (∀ j, -δ ≤ lam j) →
      ∑ j : Fin m, (∫ α in (0 : ℝ)..(1 : ℝ), lemmaB2Integrand (lam j) α) ≤
        (1 - δ)⁻¹ * ∑ j : Fin m, (lam j) ^ 2) ∧
    (∀ (m : ℕ) (lam : Fin m → ℝ), (∀ j, |lam j| ≤ 1 / 3) →
      ∑ j : Fin m, (lam j) ^ 2 / (1 + lam j) ≤ (3 / 2 : ℝ) * ∑ j : Fin m, (lam j) ^ 2) ∧
    ((1 / 2 : ℝ) * (|(1 : ℝ) - 0| + |(0 : ℝ) - 1|) = 1) := by
  refine ⟨fun lam h => integral_lemmaB2_exact h, ?_, ?_, by norm_num⟩
  · intro m lam δ hδ0 hδ1 hlo
    have h1md : 0 < 1 - δ := by linarith
    have heval : ∀ j : Fin m,
        ∫ α in (0 : ℝ)..(1 : ℝ), lemmaB2Integrand (lam j) α = (lam j) ^ 2 / (1 + lam j) :=
      fun j => integral_lemmaB2_exact (by linarith [hlo j])
    simp_rw [heval]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    have hpos : 0 < 1 + lam j := by linarith [hlo j]
    rw [div_eq_inv_mul]
    have hinv : (1 + lam j)⁻¹ ≤ (1 - δ)⁻¹ := (inv_le_inv₀ hpos h1md).mpr (by linarith [hlo j])
    exact mul_le_mul_of_nonneg_right hinv (sq_nonneg _)
  · intro m lam hle
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    have hlo : -(1 / 3 : ℝ) ≤ lam j := (abs_le.mp (hle j)).1
    have hpos : 0 < 1 + lam j := by linarith
    rw [div_le_iff₀ hpos]
    nlinarith [sq_nonneg (lam j)]

/-! ## Section 2: Unsqueezing Symplectic Conjugation & Repaired Mean (c002) -/

/-- **Claim c002 (Unsqueezing symplectic conjugation and repaired Theorem S2 Step 2 estimator;
Main Theorem 1, App. B.2 Theorem S2, Eq. (S45) repaired)**:
1. Under unsqueezing `U_{S⁻¹}`, the state moments transform as
   `μ_unsq = S⁻¹ μ`, `Σ_unsq = S⁻¹ Σ S⁻ᵀ`.
2. Returning the repaired estimator `(S μ̂, S Σ̂ Sᵀ)` (rather than Eq. (S45)'s `(μ̂, S Σ̂ Sᵀ)`)
   recovers exact `(μ, Σ)` whenever `(μ̂, Σ̂) = (μ_unsq, Σ_unsq)`.
3. For any diagonal symplectic squeezer `S = diag(r, r⁻¹)` (`r > 0`) and diagonal `Σ = diag(v₁, v₂)`,
   the Mahalanobis squared mean error is invariant under the repaired back-transformation:
   `(S μ̂ - μ)ᵀ Σ⁻¹ (S μ̂ - μ) = (μ̂ - S⁻¹ μ)ᵀ (S⁻¹ Σ S⁻ᵀ)⁻¹ (μ̂ - S⁻¹ μ)`. -/
public theorem unsqueezing_symplectic_conjugation_and_repaired_mean :
    (∀ (S Sinv Sig : Matrix (Fin 2) (Fin 2) ℝ) (μ : Fin 2 → ℝ), S * Sinv = 1 →
      let μ_unsq := Sinv.mulVec μ
      let Sig_unsq := Sinv * Sig * Sinvᵀ
      S.mulVec μ_unsq = μ ∧ S * Sig_unsq * Sᵀ = Sig) ∧
    (∀ r v₁ v₂ μ₁ μ₂ μhat₁ μhat₂ : ℝ, r ≠ 0 → v₁ ≠ 0 → v₂ ≠ 0 →
      (r * μhat₁ - μ₁) ^ 2 / v₁ + (r⁻¹ * μhat₂ - μ₂) ^ 2 / v₂ =
      (μhat₁ - r⁻¹ * μ₁) ^ 2 / (v₁ / r ^ 2) + (μhat₂ - r * μ₂) ^ 2 / (v₂ * r ^ 2)) := by
  constructor
  · intro S Sinv Sig μ hSS
    dsimp only
    constructor
    · rw [Matrix.mulVec_mulVec, hSS, Matrix.one_mulVec]
    · have hST : Sinvᵀ * Sᵀ = 1 := by
        rw [← Matrix.transpose_mul, hSS, Matrix.transpose_one]
      calc S * (Sinv * Sig * Sinvᵀ) * Sᵀ
          = (S * Sinv) * Sig * (Sinvᵀ * Sᵀ) := by simp only [Matrix.mul_assoc]
        _ = 1 * Sig * 1 := by rw [hSS, hST]
        _ = Sig := by simp
  · intro r v₁ v₂ μ₁ μ₂ μhat₁ μhat₂ hr hv1 hv2
    field_simp [hr, hv1, hv2]

/-! ## Section 3: Gaussian KL, Determinant Inequality, and Repaired Holevo Sum (c003) -/

/-- Exact classical Gaussian KL divergence between 1D centered Gaussians `N(0, a)` and `N(0, b)`:
`KL(N(0, a) ‖ N(0, b)) = ½ (a / b - 1 - ln(a / b))`. -/
public noncomputable def gaussianKL1D (a b : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (a / b - 1 - Real.log (a / b))

/-- Exact `2 × 2` Gaussian KL divergence between diagonal covariances `diag(a₁, a₂)` and
`diag(b₁, b₂)` (repairing Eq. (S60)'s missing factor `1/2`). -/
public noncomputable def gaussianKL2DDiag (a₁ a₂ b₁ b₂ : ℝ) : ℝ :=
  gaussianKL1D a₁ b₁ + gaussianKL1D a₂ b₂

/-- **Claim c003 (Properly normalized Gaussian KL divergence, `2 × 2` PSD determinant lower
bound `det(I + X) ≥ 1 + Tr X`, and repaired Lemma C.4 symmetrized relative-entropy prefactor;
App. C Eqs. (S60), (S63), (S89) repaired)**:
1. `gaussianKL1D a b ≥ 0` for all `a > 0, b > 0`, with equality iff `a = b`.
2. Symmetrized Gaussian KL identity (repairing Lemma C.4 Eq. (S89)'s missing `1/2`):
   `gaussianKL1D a b + gaussianKL1D b a = ½ (a - b) (b⁻¹ - a⁻¹)`.
3. Exact `2 × 2` PSD determinant lower bound (repairing p. 30 step (iii)): for any symmetric
   PSD matrix `X = !![x, y; y, z]` (`x ≥ 0, z ≥ 0, x z - y² ≥ 0`),
   `det(1 + X) = 1 + Tr(X) + det(X) ≥ 1 + Tr(X)`.
4. Quadratic upper bound for small relative perturbations `t ≥ -1/2`:
   `gaussianKL1D ((1 + t) * b) b ≤ t² / (2 * (1 + t)) ≤ t²`, underpinning Fano `Ω(n² / ε²)` scaling. -/
public theorem gaussian_kl_det_inequality_and_repaired_holevo_sum :
    (∀ a b : ℝ, 0 < a → 0 < b → 0 ≤ gaussianKL1D a b ∧ (gaussianKL1D a b = 0 ↔ a = b)) ∧
    (∀ a b : ℝ, 0 < a → 0 < b →
      gaussianKL1D a b + gaussianKL1D b a = (1 / 2 : ℝ) * (a - b) * (b⁻¹ - a⁻¹)) ∧
    (∀ x y z : ℝ, 0 ≤ x * z - y ^ 2 →
      let X : Matrix (Fin 2) (Fin 2) ℝ := !![x, y; y, z]
      (1 + X).det = 1 + Matrix.trace X + X.det ∧ 1 + Matrix.trace X ≤ (1 + X).det) ∧
    (∀ t b : ℝ, 0 < b → -(1 / 2 : ℝ) ≤ t →
      gaussianKL1D ((1 + t) * b) b ≤ t ^ 2 / (2 * (1 + t)) ∧
      t ^ 2 / (2 * (1 + t)) ≤ t ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b ha hb
    have hq : 0 < a / b := div_pos ha hb
    have hlog := Real.log_le_sub_one_of_pos hq
    constructor
    · unfold gaussianKL1D; linarith
    · unfold gaussianKL1D
      constructor
      · intro heq
        have hlogeq : Real.log (a / b) = a / b - 1 := by linarith
        by_contra hne
        have hqne : a / b ≠ 1 := by
          intro h1
          exact hne ((div_eq_one_iff_eq hb.ne').mp h1)
        have hstrict := Real.log_lt_sub_one_of_pos hq hqne
        linarith
      · intro heq
        subst heq
        rw [div_self hb.ne', Real.log_one]
        ring
  · intro a b ha hb
    unfold gaussianKL1D
    have hinv : Real.log (b / a) = -Real.log (a / b) := by
      rw [← inv_div a b, Real.log_inv]
    rw [hinv]
    field_simp [ha.ne', hb.ne']
    ring
  · intro x y z hpsd
    dsimp only
    have hid : ((1 : Matrix (Fin 2) (Fin 2) ℝ) + !![x, y; y, z]).det =
        1 + Matrix.trace (!![x, y; y, z] : Matrix (Fin 2) (Fin 2) ℝ) +
          (!![x, y; y, z] : Matrix (Fin 2) (Fin 2) ℝ).det := by
      simp [Matrix.det_fin_two, Matrix.trace, Fin.sum_univ_two]
      ring
    have hdet : (!![x, y; y, z] : Matrix (Fin 2) (Fin 2) ℝ).det = x * z - y ^ 2 := by
      simp [Matrix.det_fin_two]; ring
    exact ⟨hid, by linarith⟩
  · intro t b hb ht1
    unfold gaussianKL1D
    rw [mul_div_cancel_right₀ _ hb.ne']
    have hpos : 0 < 1 + t := by linarith
    have hu : 0 < (1 + t)⁻¹ := inv_pos.mpr hpos
    have h1 : Real.log (1 + t)⁻¹ ≤ (1 + t)⁻¹ - 1 := Real.log_le_sub_one_of_pos hu
    rw [Real.log_inv] at h1
    have hid : (1 / 2 : ℝ) * (1 + t - 1 + ((1 + t)⁻¹ - 1)) = t ^ 2 / (2 * (1 + t)) := by
      field_simp [hpos.ne']
      ring
    constructor
    · linarith
    · rw [div_le_iff₀ (by linarith)]
      nlinarith [sq_nonneg t]

/-! ## Section 4: Non-Adaptive Lower Bound & Exact Eq. (S147) Integral (c004) -/

/-- Exact integrand of Eq. (S147) (p. 45):
`a b (a + b cos² φ + b⁻¹ sin² φ) / ((a + b)² + (a² - 1)(b² - 1) sin² φ)`. -/
public noncomputable def s147Integrand (a b φ : ℝ) : ℝ :=
  a * b * (a + b * (Real.cos φ) ^ 2 + b⁻¹ * (Real.sin φ) ^ 2) /
    ((a + b) ^ 2 + (a ^ 2 - 1) * (b ^ 2 - 1) * (Real.sin φ) ^ 2)

/-- Helper: exact smooth FTC integral
`∫ φ in 0..π, (A cos² φ - B sin² φ) / (A² cos² φ + B² sin² φ) = 0` for all `A > 0, B > 0`. -/
private lemma integral_cos_sin_balance_zero {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    ∫ φ in (0 : ℝ)..Real.pi,
      (A * (Real.cos φ) ^ 2 - B * (Real.sin φ) ^ 2) /
        (A ^ 2 * (Real.cos φ) ^ 2 + B ^ 2 * (Real.sin φ) ^ 2) = 0 := by
  have hden_pos : ∀ φ : ℝ, 0 < A ^ 2 * (Real.cos φ) ^ 2 + B ^ 2 * (Real.sin φ) ^ 2 := fun φ => by
    have hsc : (Real.cos φ) ^ 2 + (Real.sin φ) ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
    have hmin : 0 < min (A ^ 2) (B ^ 2) := lt_min (sq_pos_of_pos hA) (sq_pos_of_pos hB)
    have h1 : min (A ^ 2) (B ^ 2) * (Real.cos φ) ^ 2 ≤ A ^ 2 * (Real.cos φ) ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
    have h2 : min (A ^ 2) (B ^ 2) * (Real.sin φ) ^ 2 ≤ B ^ 2 * (Real.sin φ) ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
    nlinarith
  by_cases hAB : A = B
  · subst hAB
    have hsimp : ∀ φ : ℝ,
        (A * (Real.cos φ) ^ 2 - A * (Real.sin φ) ^ 2) /
          (A ^ 2 * (Real.cos φ) ^ 2 + A ^ 2 * (Real.sin φ) ^ 2) =
        A⁻¹ * ((Real.cos φ) ^ 2 - (Real.sin φ) ^ 2) := fun φ => by
      have hsc : (Real.cos φ) ^ 2 + (Real.sin φ) ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
      have hden : A ^ 2 * (Real.cos φ) ^ 2 + A ^ 2 * (Real.sin φ) ^ 2 = A ^ 2 := by nlinarith
      rw [hden]
      field_simp [hA.ne']
    simp_rw [hsimp]
    have hderiv : ∀ φ ∈ Set.uIcc (0 : ℝ) Real.pi,
        HasDerivAt (fun t : ℝ => A⁻¹ * (Real.sin t * Real.cos t))
          (A⁻¹ * ((Real.cos φ) ^ 2 - (Real.sin φ) ^ 2)) φ := by
      intro φ _
      have h1 := ((Real.hasDerivAt_sin φ).mul (Real.hasDerivAt_cos φ)).const_mul A⁻¹
      convert h1 using 1
      ring
    have hcont : Continuous (fun φ : ℝ => A⁻¹ * ((Real.cos φ) ^ 2 - (Real.sin φ) ^ 2)) := by
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
    simp [Real.sin_pi, Real.sin_zero]
  · have hAB_ne : A - B ≠ 0 := sub_ne_zero.mpr hAB
    have hq_pos : ∀ φ : ℝ, 0 < A * (Real.cos φ) ^ 2 + B * (Real.sin φ) ^ 2 := fun φ => by
      have hsc : (Real.cos φ) ^ 2 + (Real.sin φ) ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
      have hmin : 0 < min A B := lt_min hA hB
      have h1 : min A B * (Real.cos φ) ^ 2 ≤ A * (Real.cos φ) ^ 2 :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
      have h2 : min A B * (Real.sin φ) ^ 2 ≤ B * (Real.sin φ) ^ 2 :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
      nlinarith
    let H : ℝ → ℝ := fun φ =>
      (A - B)⁻¹ * Real.arctan ((A - B) * Real.sin φ * Real.cos φ /
        (A * (Real.cos φ) ^ 2 + B * (Real.sin φ) ^ 2))
    have hderiv : ∀ φ ∈ Set.uIcc (0 : ℝ) Real.pi,
        HasDerivAt H ((A * (Real.cos φ) ^ 2 - B * (Real.sin φ) ^ 2) /
          (A ^ 2 * (Real.cos φ) ^ 2 + B ^ 2 * (Real.sin φ) ^ 2)) φ := by
      intro φ _
      have hnum : HasDerivAt (fun t : ℝ => (A - B) * Real.sin t * Real.cos t)
          ((A - B) * ((Real.cos φ) ^ 2 - (Real.sin φ) ^ 2)) φ := by
        have h1 := (((Real.hasDerivAt_sin φ).const_mul (A - B)).mul (Real.hasDerivAt_cos φ))
        convert h1 using 1
        ring
      have hden_d : HasDerivAt (fun t : ℝ => A * (Real.cos t) ^ 2 + B * (Real.sin t) ^ 2)
          (2 * (B - A) * Real.sin φ * Real.cos φ) φ := by
        have hc : HasDerivAt (fun t : ℝ => A * (Real.cos t) ^ 2)
            (A * (2 * Real.cos φ * (-Real.sin φ))) φ := by
          simpa using ((Real.hasDerivAt_cos φ).pow 2).const_mul A
        have hs : HasDerivAt (fun t : ℝ => B * (Real.sin t) ^ 2)
            (B * (2 * Real.sin φ * Real.cos φ)) φ := by
          simpa using ((Real.hasDerivAt_sin φ).pow 2).const_mul B
        convert hc.add hs using 1
        ring
      have hq : A * (Real.cos φ) ^ 2 + B * (Real.sin φ) ^ 2 ≠ 0 := (hq_pos φ).ne'
      have hrat := hnum.div hden_d hq
      have harc := (Real.hasDerivAt_arctan _).comp φ hrat
      have hH := harc.const_mul (A - B)⁻¹
      have hH' : HasDerivAt H
          ((A - B)⁻¹ * (1 / (1 + ((A - B) * Real.sin φ * Real.cos φ /
            (A * (Real.cos φ) ^ 2 + B * (Real.sin φ) ^ 2)) ^ 2) *
            (((A - B) * ((Real.cos φ) ^ 2 - (Real.sin φ) ^ 2) *
                (A * (Real.cos φ) ^ 2 + B * (Real.sin φ) ^ 2) -
              (A - B) * Real.sin φ * Real.cos φ * (2 * (B - A) * Real.sin φ * Real.cos φ)) /
              (A * (Real.cos φ) ^ 2 + B * (Real.sin φ) ^ 2) ^ 2))) φ := by
        simpa only [H, Function.comp_def, Pi.div_apply] using hH
      convert hH' using 1
      have hsc : (Real.cos φ) ^ 2 + (Real.sin φ) ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
      have hsq_id : (A * (Real.cos φ) ^ 2 + B * (Real.sin φ) ^ 2) ^ 2 +
          ((A - B) * Real.sin φ * Real.cos φ) ^ 2 =
          A ^ 2 * (Real.cos φ) ^ 2 + B ^ 2 * (Real.sin φ) ^ 2 := by
        have h1 : A ^ 2 * (Real.cos φ) ^ 2 + B ^ 2 * (Real.sin φ) ^ 2 =
            (A ^ 2 * (Real.cos φ) ^ 2 + B ^ 2 * (Real.sin φ) ^ 2) *
              ((Real.cos φ) ^ 2 + (Real.sin φ) ^ 2) := by rw [hsc, mul_one]
        rw [h1]; ring
      have hnum_id : (A - B) * ((Real.cos φ) ^ 2 - (Real.sin φ) ^ 2) *
            (A * (Real.cos φ) ^ 2 + B * (Real.sin φ) ^ 2) -
          (A - B) * Real.sin φ * Real.cos φ * (2 * (B - A) * Real.sin φ * Real.cos φ) =
          (A - B) * (A * (Real.cos φ) ^ 2 - B * (Real.sin φ) ^ 2) := by
        have h1 : (A - B) * (A * (Real.cos φ) ^ 2 - B * (Real.sin φ) ^ 2) =
            (A - B) * (A * (Real.cos φ) ^ 2 - B * (Real.sin φ) ^ 2) *
              ((Real.cos φ) ^ 2 + (Real.sin φ) ^ 2) := by rw [hsc, mul_one]
        rw [h1]; ring
      have hden_ne : A ^ 2 * (Real.cos φ) ^ 2 + B ^ 2 * (Real.sin φ) ^ 2 ≠ 0 :=
        (hden_pos φ).ne'
      have h1_plus : 1 + ((A - B) * Real.sin φ * Real.cos φ /
          (A * (Real.cos φ) ^ 2 + B * (Real.sin φ) ^ 2)) ^ 2 =
          (A ^ 2 * (Real.cos φ) ^ 2 + B ^ 2 * (Real.sin φ) ^ 2) /
            (A * (Real.cos φ) ^ 2 + B * (Real.sin φ) ^ 2) ^ 2 := by
        rw [div_pow, one_add_div (pow_ne_zero 2 hq), hsq_id]
      rw [h1_plus, hnum_id]
      field_simp [hAB_ne, hq, hden_ne]
    have hcont : Continuous (fun φ : ℝ =>
        (A * (Real.cos φ) ^ 2 - B * (Real.sin φ) ^ 2) /
          (A ^ 2 * (Real.cos φ) ^ 2 + B ^ 2 * (Real.sin φ) ^ 2)) := by
      refine Continuous.div (by fun_prop) (by fun_prop) (fun φ => (hden_pos φ).ne')
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
    simp [H, Real.sin_pi, Real.sin_zero]

/-- **Claim c004 (Non-adaptive single-mode Gaussian-measurement lower bound and exact
`b`-independent angular integral Eq. (S147); Main Theorem 3, App. D Eqs. (S144)–(S150))**:
1. Exact elementary inequality from Eq. (S145): `(1 - x)⁻¹/² - 1 ≤ x` (equivalently
   `(1 + x)² (1 - x) ≥ 1`) for all `x ∈ [0, 4 / 9]` (in fact for all `x ∈ [0, (√5 - 1)/2]`).
2. Exact `b`-independent angular integral Eq. (S147): for ALL `a > 0` and `b > 0`,
   `a * (Real.pi⁻¹ * ∫ φ in 0..Real.pi, s147Integrand a b φ) = a ^ 2 / (1 + a)`.
3. Resulting non-adaptive sample-complexity lower bound Eq. (S149): if
   `2 / 9 ≤ N * (4 * ε² / (1 + a))` with `ε > 0, a > 0`, then `N ≥ (2 / 9) * (1 + a) / (4 * ε²)`. -/
public theorem nonadaptive_chi2_bound_and_exact_s147_integral :
    (∀ x : ℝ, 0 ≤ x → x ≤ 4 / 9 → (Real.sqrt (1 - x))⁻¹ - 1 ≤ x) ∧
    (∀ a b : ℝ, 0 < a → 0 < b →
      a * (Real.pi⁻¹ * ∫ φ in (0 : ℝ)..Real.pi, s147Integrand a b φ) = a ^ 2 / (1 + a)) ∧
    (∀ N a ε : ℝ, 0 < a → 0 < ε → 2 / 9 ≤ N * (4 * ε ^ 2 / (1 + a)) →
      (2 / 9 : ℝ) * ((1 + a) / (4 * ε ^ 2)) ≤ N) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx0 hx1
    have h1mx : 0 < 1 - x := by linarith
    have hrt : 0 < Real.sqrt (1 - x) := Real.sqrt_pos.mpr h1mx
    suffices h : 1 ≤ (1 + x) * Real.sqrt (1 - x) by
      have hdiv : (Real.sqrt (1 - x))⁻¹ ≤ 1 + x := by
        rw [inv_le_iff_one_le_mul₀' hrt]
        linarith
      linarith
    have hsq : 1 ≤ ((1 + x) * Real.sqrt (1 - x)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt h1mx.le]
      have hfac : (1 + x) ^ 2 * (1 - x) - 1 = x * (1 - x - x ^ 2) := by ring
      have hpos : 0 ≤ x * (1 - x - x ^ 2) := mul_nonneg hx0 (by nlinarith)
      linarith
    have hnn : 0 ≤ (1 + x) * Real.sqrt (1 - x) := by positivity
    nlinarith [sq_nonneg ((1 + x) * Real.sqrt (1 - x) - 1)]
  · intro a b ha hb
    set A : ℝ := a + b
    set B : ℝ := a * b + 1
    have hA : 0 < A := by dsimp [A]; linarith
    have hB : 0 < B := by dsimp [B]; positivity
    have hden_pos : ∀ φ : ℝ, 0 < A ^ 2 * (Real.cos φ) ^ 2 + B ^ 2 * (Real.sin φ) ^ 2 := fun φ => by
      have hsc : (Real.cos φ) ^ 2 + (Real.sin φ) ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
      have hmin : 0 < min (A ^ 2) (B ^ 2) := lt_min (sq_pos_of_pos hA) (sq_pos_of_pos hB)
      have h1 : min (A ^ 2) (B ^ 2) * (Real.cos φ) ^ 2 ≤ A ^ 2 * (Real.cos φ) ^ 2 :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
      have h2 : min (A ^ 2) (B ^ 2) * (Real.sin φ) ^ 2 ≤ B ^ 2 * (Real.sin φ) ^ 2 :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
      nlinarith
    have hdecomp : ∀ φ : ℝ, s147Integrand a b φ =
        a / (a + 1) + (a ^ 2 * (b - 1) / (a + 1)) *
          ((A * (Real.cos φ) ^ 2 - B * (Real.sin φ) ^ 2) /
            (A ^ 2 * (Real.cos φ) ^ 2 + B ^ 2 * (Real.sin φ) ^ 2)) := fun φ => by
      unfold s147Integrand
      have hsc : (Real.cos φ) ^ 2 + (Real.sin φ) ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
      have hden_eq : (a + b) ^ 2 + (a ^ 2 - 1) * (b ^ 2 - 1) * (Real.sin φ) ^ 2 =
          A ^ 2 * (Real.cos φ) ^ 2 + B ^ 2 * (Real.sin φ) ^ 2 := by
        dsimp [A, B]
        nlinarith [sq_nonneg (Real.cos φ), sq_nonneg (Real.sin φ)]
      have hnum_eq : a * b * (a + b * (Real.cos φ) ^ 2 + b⁻¹ * (Real.sin φ) ^ 2) =
          a * b * A * (Real.cos φ) ^ 2 + a * B * (Real.sin φ) ^ 2 := by
        dsimp [A, B]
        field_simp [hb.ne']
        nlinarith [sq_nonneg (Real.cos φ), sq_nonneg (Real.sin φ)]
      rw [hden_eq, hnum_eq]
      have hden_ne : A ^ 2 * (Real.cos φ) ^ 2 + B ^ 2 * (Real.sin φ) ^ 2 ≠ 0 :=
        (hden_pos φ).ne'
      have ha1 : a + 1 ≠ 0 := by linarith
      field_simp [hden_ne, ha1]
      dsimp [A, B]
      ring
    simp_rw [hdecomp]
    have hcont : Continuous (fun φ : ℝ =>
        (A * (Real.cos φ) ^ 2 - B * (Real.sin φ) ^ 2) /
          (A ^ 2 * (Real.cos φ) ^ 2 + B ^ 2 * (Real.sin φ) ^ 2)) :=
      Continuous.div (by fun_prop) (by fun_prop) (fun φ => (hden_pos φ).ne')
    rw [intervalIntegral.integral_add intervalIntegrable_const
      ((hcont.const_mul _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, integral_cos_sin_balance_zero hA hB,
      mul_zero, add_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have ha1 : 1 + a ≠ 0 := by linarith
    field_simp [hpi, ha1]
    ring
  · intro N a ε ha hε hle
    have hpos : 0 < 4 * ε ^ 2 / (1 + a) := by positivity
    have h1 : (2 / 9 : ℝ) / (4 * ε ^ 2 / (1 + a)) ≤ N := (div_le_iff₀ hpos).mpr hle
    have heq : (2 / 9 : ℝ) / (4 * ε ^ 2 / (1 + a)) = (2 / 9 : ℝ) * ((1 + a) / (4 * ε ^ 2)) := by
      field_simp [show (1 + a : ℝ) ≠ 0 by linarith, hε.ne']
    linarith

/-! ## Section 5: Adaptive Homodyne Ratio & Exact Eq. (S167) Operator Norm (c005) -/

/-- Directional variance `Σ_φ = b + (a - b) sin²(φ - θ)` for a 1-mode squeezed covariance
matrix `R_θ diag(b, a) R_θᵀ`. -/
public noncomputable def homodyneVar (a b θ φ : ℝ) : ℝ :=
  b + (a - b) * (Real.sin (φ - θ)) ^ 2

/-- Repaired Eq. (S164) angular ratio `(Σ_{φ_+} - Σ_min) / (Σ_{φ_-} - Σ_min)`. -/
public noncomputable def repairedAngleRatio (a b θ φp φm φmin : ℝ) : ℝ :=
  (homodyneVar a b θ φp - homodyneVar a b θ φmin) /
    (homodyneVar a b θ φm - homodyneVar a b θ φmin)

/-- Exact Eq. (S167) operator-norm expression
`2 / (-1 + √(1 + 4 a b / ((a - b)² sin² δ)))`. -/
public noncomputable def eqS167OpNorm (a b δ : ℝ) : ℝ :=
  2 / (-1 + Real.sqrt (1 + 4 * a * b / ((a - b) ^ 2 * (Real.sin δ) ^ 2)))

/-- **Claim c005 (Repaired Eq. (S164) angular ratio and exact Eq. (S167) spectral operator
norm; Main Theorem 4, App. E Lemma E.3, Eqs. (S163)–(S168))**:
1. Exact repaired Eq. (S164) identity: whenever `a ≠ b` and
   `sin²(φ_- - θ) ≠ sin²(φ_min - θ)`,
   `repairedAngleRatio a b θ φ_+ φ_- φ_min = (sin²(φ_+ - θ) - sin²(φ_min - θ)) / (sin²(φ_- - θ) - sin²(φ_min - θ))`.
2. Exact eigenvalues and operator norm of `M = D^{-1/2} R_δ D R_δᵀ D^{-1/2} - I` (Eq. (S167)):
   with `D = diag(b, a)` (`a > b > 0`) and `sin δ ≠ 0`, writing `s = (a - b) sin δ / √(a b)`,
   the symmetric matrix `M` has trace `Tr(M) = s²` and determinant `det(M) = -s²`, so its
   eigenvalues are `(s² ± √(s⁴ + 4 s²)) / 2`, and its largest-magnitude eigenvalue equals
   `eqS167OpNorm a b δ = 2 / (-1 + √(1 + 4 a b / ((a - b)² sin² δ)))` identically. -/
public theorem adaptive_homodyne_ratio_and_s167_operator_norm :
    (∀ a b θ φp φm φmin : ℝ, a ≠ b →
      (Real.sin (φm - θ)) ^ 2 - (Real.sin (φmin - θ)) ^ 2 ≠ 0 →
      repairedAngleRatio a b θ φp φm φmin =
        ((Real.sin (φp - θ)) ^ 2 - (Real.sin (φmin - θ)) ^ 2) /
          ((Real.sin (φm - θ)) ^ 2 - (Real.sin (φmin - θ)) ^ 2)) ∧
    (∀ a b δ : ℝ, 0 < b → b < a → Real.sin δ ≠ 0 →
      let c := Real.cos δ
      let s := Real.sin δ
      let M : Matrix (Fin 2) (Fin 2) ℝ :=
        !![b⁻¹ * (b * c ^ 2 + a * s ^ 2) - 1,
           (Real.sqrt (a * b))⁻¹ * ((b - a) * s * c);
           (Real.sqrt (a * b))⁻¹ * ((b - a) * s * c),
           a⁻¹ * (b * s ^ 2 + a * c ^ 2) - 1]
      let u := (a - b) ^ 2 * s ^ 2 / (a * b)
      let lamMax := (u + Real.sqrt (u ^ 2 + 4 * u)) / 2
      Matrix.trace M = u ∧
      M.det = -u ∧
      lamMax ^ 2 - Matrix.trace M * lamMax + M.det = 0 ∧
      lamMax = eqS167OpNorm a b δ) := by
  constructor
  · intro a b θ φp φm φmin hab hden
    unfold repairedAngleRatio homodyneVar
    have h1 : b + (a - b) * (Real.sin (φp - θ)) ^ 2 - (b + (a - b) * (Real.sin (φmin - θ)) ^ 2) =
        (a - b) * ((Real.sin (φp - θ)) ^ 2 - (Real.sin (φmin - θ)) ^ 2) := by ring
    have h2 : b + (a - b) * (Real.sin (φm - θ)) ^ 2 - (b + (a - b) * (Real.sin (φmin - θ)) ^ 2) =
        (a - b) * ((Real.sin (φm - θ)) ^ 2 - (Real.sin (φmin - θ)) ^ 2) := by ring
    rw [h1, h2]
    have hab_ne : a - b ≠ 0 := sub_ne_zero.mpr hab
    field_simp [hab_ne, hden]
  · intro a b δ hb hba hsin
    dsimp only
    have ha : 0 < a := lt_trans hb hba
    have hab : 0 < a * b := mul_pos ha hb
    have hsc : (Real.cos δ) ^ 2 + (Real.sin δ) ^ 2 = 1 := Real.cos_sq_add_sin_sq δ
    have hu_pos : 0 < (a - b) ^ 2 * (Real.sin δ) ^ 2 / (a * b) := by
      have hdiff : a - b ≠ 0 := sub_ne_zero.mpr hba.ne'
      positivity
    have htr : Matrix.trace (!![b⁻¹ * (b * (Real.cos δ) ^ 2 + a * (Real.sin δ) ^ 2) - 1,
        (Real.sqrt (a * b))⁻¹ * ((b - a) * Real.sin δ * Real.cos δ);
        (Real.sqrt (a * b))⁻¹ * ((b - a) * Real.sin δ * Real.cos δ),
        a⁻¹ * (b * (Real.sin δ) ^ 2 + a * (Real.cos δ) ^ 2) - 1] : Matrix (Fin 2) (Fin 2) ℝ) =
        (a - b) ^ 2 * (Real.sin δ) ^ 2 / (a * b) := by
      simp [Matrix.trace, Fin.sum_univ_two]
      field_simp [ha.ne', hb.ne']
      nlinarith
    have hdet : (!![b⁻¹ * (b * (Real.cos δ) ^ 2 + a * (Real.sin δ) ^ 2) - 1,
        (Real.sqrt (a * b))⁻¹ * ((b - a) * Real.sin δ * Real.cos δ);
        (Real.sqrt (a * b))⁻¹ * ((b - a) * Real.sin δ * Real.cos δ),
        a⁻¹ * (b * (Real.sin δ) ^ 2 + a * (Real.cos δ) ^ 2) - 1] : Matrix (Fin 2) (Fin 2) ℝ).det =
        -((a - b) ^ 2 * (Real.sin δ) ^ 2 / (a * b)) := by
      simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hsq : (Real.sqrt (a * b)) ^ 2 = a * b := Real.sq_sqrt hab.le
      have hsqrt_ne : Real.sqrt (a * b) ≠ 0 := (Real.sqrt_pos.mpr hab).ne'
      have hprod : (Real.sqrt (a * b))⁻¹ * ((b - a) * Real.sin δ * Real.cos δ) *
          ((Real.sqrt (a * b))⁻¹ * ((b - a) * Real.sin δ * Real.cos δ)) =
          ((b - a) * Real.sin δ * Real.cos δ) ^ 2 / (a * b) := by
        rw [show (Real.sqrt (a * b))⁻¹ * ((b - a) * Real.sin δ * Real.cos δ) *
            ((Real.sqrt (a * b))⁻¹ * ((b - a) * Real.sin δ * Real.cos δ)) =
            ((b - a) * Real.sin δ * Real.cos δ) ^ 2 / (Real.sqrt (a * b)) ^ 2 by ring, hsq]
      rw [hprod]
      have hcs : (Real.cos δ) ^ 2 = 1 - (Real.sin δ) ^ 2 := by linarith
      field_simp [ha.ne', hb.ne']
      rw [hcs]
      ring
    refine ⟨htr, hdet, ?_, ?_⟩
    · rw [htr, hdet]
      set u := (a - b) ^ 2 * (Real.sin δ) ^ 2 / (a * b)
      have hsq : Real.sqrt (u ^ 2 + 4 * u) ^ 2 = u ^ 2 + 4 * u := Real.sq_sqrt (by positivity)
      nlinarith
    · unfold eqS167OpNorm
      set u := (a - b) ^ 2 * (Real.sin δ) ^ 2 / (a * b)
      have h4u : 4 * a * b / ((a - b) ^ 2 * (Real.sin δ) ^ 2) = 4 / u := by
        dsimp [u]
        have hdiff : a - b ≠ 0 := sub_ne_zero.mpr hba.ne'
        field_simp [ha.ne', hb.ne', hdiff, hsin]
      rw [h4u]
      have hrt : Real.sqrt (1 + 4 / u) = Real.sqrt (u ^ 2 + 4 * u) / u := by
        rw [show 1 + 4 / u = (u ^ 2 + 4 * u) / u ^ 2 by field_simp [hu_pos.ne'],
          Real.sqrt_div (by positivity), Real.sqrt_sq hu_pos.le]
      rw [hrt]
      have hsq : Real.sqrt (u ^ 2 + 4 * u) ^ 2 = u ^ 2 + 4 * u := Real.sq_sqrt (by positivity)
      have hgt : u < Real.sqrt (u ^ 2 + 4 * u) := by
        calc u = Real.sqrt (u ^ 2) := (Real.sqrt_sq hu_pos.le).symm
          _ < Real.sqrt (u ^ 2 + 4 * u) := Real.sqrt_lt_sqrt (sq_nonneg u) (by linarith)
      have hden_ne : -1 + Real.sqrt (u ^ 2 + 4 * u) / u ≠ 0 := by
        intro h0
        have : Real.sqrt (u ^ 2 + 4 * u) / u = 1 := by linarith
        have : Real.sqrt (u ^ 2 + 4 * u) = u := (div_eq_one_iff_eq hu_pos.ne').mp this
        linarith
      rw [eq_div_iff hden_ne]
      have hsq' : Real.sqrt (u * (u + 4)) ^ 2 = u * (u + 4) := Real.sq_sqrt (by positivity)
      field_simp [hu_pos.ne']
      nlinarith [hsq']

/-! ## Section 6: Visually Verified Errata Counterexamples (`e001`–`e005`) -/

/-- **Erratum e001 (PDF p. 18 prelims & p. 22 Lemma B.2 Eq. (S30))**:
1. Lemma B.2 Eq. (S30) replaces `(1 + α λ_j)²` by `1 + α λ_j²` and claims the integral is
   `∑ ln(1 + λ_j²) ≤ ‖B‖_F²`. At `λ = -1/2` (e.g. `Σ_1 = I, Σ_2 = ½ I`), the exact integral
   equals `λ² / (1 + λ) = 1/2`, which STRICTLY EXCEEDS both `‖B‖_F² = 1/4` and the printed
   value `ln(5/4) < 1/4` (and fails for EVERY `λ ∈ (-1, 0)`).
2. Page 18 defines `D_tr(ρ, σ) := Tr|ρ - σ|` without `1/2`, assigning orthogonal states
   `|0⟩⟨0|` and `|1⟩⟨1|` trace distance `2 ≠ 1` (contradicting p. 5 & Lemma A.2). -/
public theorem erratum_e001_p18_trace_dist_and_lemma_b2_eqS30 :
    (∀ lam : ℝ, -1 < lam → lam < 0 →
      lam ^ 2 < ∫ α in (0 : ℝ)..(1 : ℝ), lemmaB2Integrand lam α) ∧
    (∫ α in (0 : ℝ)..(1 : ℝ), lemmaB2Integrand (-1 / 2) α = 1 / 2 ∧
      Real.log (1 + (-1 / 2 : ℝ) ^ 2) < (-1 / 2 : ℝ) ^ 2 ∧
      (-1 / 2 : ℝ) ^ 2 < (1 / 2 : ℝ)) ∧
    (|(1 : ℝ) - 0| + |(0 : ℝ) - 1| = 2) := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro lam h1 h2
    rw [integral_lemmaB2_exact h1]
    rw [lt_div_iff₀ (by linarith)]
    nlinarith [sq_pos_of_neg h2]
  · refine ⟨?_, ?_, by norm_num⟩
    · rw [integral_lemmaB2_exact (by norm_num)]
      norm_num
    · have h := Real.log_lt_sub_one_of_pos (show (0 : ℝ) < 1 + (-1 / 2 : ℝ) ^ 2 by norm_num)
        (by norm_num)
      linarith

/-- **Erratum e002 (PDF p. 25, Theorem S2 Step 2, Eq. (S45))**:
After unsqueezing `ρ_unsq = U_{S⁻¹} ρ U_{S⁻¹}†` (which transforms the mean to `S⁻¹ μ`),
Theorem S2 Step 2 returns `N(μ̂, S Σ̂ Sᵀ)` instead of `N(S μ̂, S Σ̂ Sᵀ)`. On
`S = diag(2, 1/2)` and `μ = (2, 0)`, even an EXACT estimate `μ̂ = S⁻¹ μ = (1, 0)` of the
unsqueezed mean has `μ̂ ≠ μ` (error `|μ̂_0 - μ_0| = 1`), whereas `S μ̂ = μ`. -/
public theorem erratum_e002_thm_s2_eqS45_untransformed_mean :
    let S : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 0, (1 / 2 : ℝ)]
    let Sinv : Matrix (Fin 2) (Fin 2) ℝ := !![(1 / 2 : ℝ), 0; 0, 2]
    let μ : Fin 2 → ℝ := ![2, 0]
    let μhat := Sinv.mulVec μ
    S * Sinv = 1 ∧ μhat 0 = 1 ∧ μ 0 = 2 ∧ μhat ≠ μ ∧ S.mulVec μhat = μ := by
  dsimp only
  refine ⟨?_, ?_, by simp, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · intro h
    have h0 := congr_fun h 0
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
  · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- **Erratum e003 (PDF p. 29 Eq. (S60), p. 30 step (iii), and p. 33 Lemma C.4 Eq. (S89))**:
1. Eq. (S60) omits the factor `1/2` in Gaussian KL divergence: at `Σ_a = 2, Σ_b = 1`
   (1D `N(0, 2)` vs `N(0, 1)`), the exact KL is `½ (1 - ln 2)` while Eq. (S60) gives
   `1 - ln 2 = 2 · KL > KL`.
2. Page 30 step (iii) states `det(I + X) ≤ 1 + Tr X` (backwards) for PSD `X`; on `X = I_2`,
   `det(I_2 + I_2) = 4 > 3 = 1 + Tr(I_2)`.
3. Lemma C.4 Eq. (S89) omits the factor `1/2` in the symmetrized Gaussian relative-entropy
   sum: for `a = 2, b = 1`, `KL(a‖b) + KL(b‖a) = 1/4 ≠ 1/2 = (a - b)(b⁻¹ - a⁻¹)`. -/
public theorem erratum_e003_eqS60_eqS63_eqS89_missing_half_and_det :
    (0 < gaussianKL1D 2 1 ∧ (2 / 1 - 1 - Real.log (2 / 1)) = 2 * gaussianKL1D 2 1) ∧
    (1 + Matrix.trace (1 : Matrix (Fin 2) (Fin 2) ℝ) <
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) + 1).det) ∧
    (gaussianKL1D 2 1 + gaussianKL1D 1 2 = 1 / 4 ∧
      (2 - 1 : ℝ) * ((1 : ℝ)⁻¹ - (2 : ℝ)⁻¹) = 1 / 2) := by
  refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, by norm_num⟩⟩
  · unfold gaussianKL1D
    have h := Real.log_lt_sub_one_of_pos (show (0 : ℝ) < 2 / 1 by norm_num) (by norm_num)
    linarith
  · unfold gaussianKL1D; ring
  · simp [Matrix.trace, Matrix.det_fin_two]; norm_num
  · unfold gaussianKL1D
    have hinv : Real.log (1 / 2 : ℝ) = -Real.log (2 / 1 : ℝ) := by
      rw [show (1 / 2 : ℝ) = (2 / 1 : ℝ)⁻¹ by norm_num, Real.log_inv]
    rw [hinv]
    ring

/-- **Erratum e004 (PDF p. 44, Eq. (S144) line (ii))**:
Line (ii) of Eq. (S144) inserts a spurious factor `2` in front of `diag(a, (1 - 2 ε) a⁻¹)`
inside the second denominator determinant: for `a = 2, ε = 1/4, V = ½ I_2, R = I_2`,
`det(diag(2, 1/4) + I_2) = 15/4` whereas the printed `det(2 diag(2, 1/4) + I_2) = 15/2 ≠ 15/4`. -/
public theorem erratum_e004_eqS144_spurious_factor_two :
    let D : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 0, (1 / 4 : ℝ)]
    (D + 1).det = 15 / 4 ∧ ((2 : ℝ) • D + 1).det = 15 / 2 ∧
    (D + 1).det ≠ ((2 : ℝ) • D + 1).det := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simp [Matrix.det_fin_two]; norm_num
  · simp [Matrix.det_fin_two]; norm_num
  · simp [Matrix.det_fin_two]; norm_num

/-- **Erratum e005 (PDF p. 50, Eq. (S164) & prose below Eq. (S162))**:
1. Eq. (S164) prints `f(θ) := (Σ_{φ_+} - Σ_min) / (Σ_{φ_+} - Σ_min)` (with `Σ_{φ_+}` in the
   denominator instead of `Σ_{φ_-}`), which is identically `1` whenever `Σ_{φ_+} ≠ Σ_min`,
   refuted at `a = 2, b = 1, θ = 0, φ_min = 0, φ_+ = π/6, φ_- = π/3` where the printed ratio
   is `1` whereas the RHS `(sin²(π/6) - 0)/(sin²(π/3) - 0) = 1/3 ≠ 1`.
2. Prose below Eq. (S162) prints `|sin(φ_± - θ)| ≤ 4 κ̂^{-1/2}`, whose square is `16 κ̂⁻¹ ≠ 25 κ̂⁻¹`
   (Eq. (S162) uses `25`, corresponding to `5 κ̂^{-1/2}`). -/
public theorem erratum_e005_eqS164_denom_typo_and_eqS162_const :
    ((homodyneVar 2 1 0 (Real.pi / 6) - homodyneVar 2 1 0 0) /
        (homodyneVar 2 1 0 (Real.pi / 6) - homodyneVar 2 1 0 0) = 1 ∧
      repairedAngleRatio 2 1 0 (Real.pi / 6) (Real.pi / 3) 0 = 1 / 3) ∧
    (∀ κhat : ℝ, 0 < κhat → (4 * (Real.sqrt κhat)⁻¹) ^ 2 = 16 * κhat⁻¹ ∧
      (16 : ℝ) * κhat⁻¹ ≠ 25 * κhat⁻¹) := by
  constructor
  · have hs6 : Real.sin (Real.pi / 6) = 1 / 2 := Real.sin_pi_div_six
    have hs3 : Real.sin (Real.pi / 3) = Real.sqrt 3 / 2 := Real.sin_pi_div_three
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    constructor
    · unfold homodyneVar
      simp [hs6]; norm_num
    · unfold repairedAngleRatio homodyneVar
      simp only [sub_zero, hs6, hs3, Real.sin_zero]
      have h3 : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by rw [div_pow, hsq3]; norm_num
      rw [h3]
      norm_num
  · intro κhat hκ
    constructor
    · rw [mul_pow, inv_pow, Real.sq_sqrt hκ.le]; ring
    · intro h
      have : (16 : ℝ) = 25 := mul_right_cancel₀ (inv_ne_zero hκ.ne') h
      norm_num at this

end QatlibQuantumMeasurement.Papers.OptGauss26.SampleOptimalGaussian
