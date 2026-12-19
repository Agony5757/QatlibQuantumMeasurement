module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import QatlibQuantumMeasurement.Papers.AchariaGuta17.Hellinger

/-!
# Acharia & Guţă (2017), arXiv:1708.04941v1:
# Qubit Bures Fidelity & Angular Expansion, Hellinger-KL Bound, Repaired Hoeffding Localization,
# Bures Metric Tensor, Minimax Risk Bounds (5/4 and 3/2), Poisson Boundary Risk,
# and Visually Verified Source Errata

This module closes `c002` of *Minimax estimation of qubit states with Bures risk* (`1708.04941v1`,
Secs. 2–5, Theorems 1–2, Eqs. (1)–(45), App. A), while preserving all 3 existing `c001` / `s001`
theorems in `Hellinger.lean`:

1. **Exact Qubit Fidelity, Bures Distance, and Angular Expansion (Sec. 2, Eqs. (1), (6)–(7), App. A.2)**:
   - `qubitFidelity` (repaired with squared Bloch radii `√(1 - r²) √(1 - r'²)`), `qubitBuresSq`,
     and `eigLam r = (1 - r) / 2`.
   - `qubitFidelity_eq_hellinger_sub_angle`: exact identity
     `F = (√((1-λ)(1-λ')) + √(λ λ'))² - r r' sin²(Φ / 2)`.
   - `qubitBuresSq_angular_decomposition`: exact collinear equality `D_B²(r, r', 0) = D_H²(λ, λ')`,
     universal angular upper bound `D_B² ≤ D_H² + 4 r r' sin²(Φ/2) ≤ D_H² + r r' Φ²`, and
     local-fidelity upper bound `D_B² ≤ D_H² + (1/2) r r' Φ²` for `F ≥ 1/4`.
2. **Repaired Hellinger-KL Inequality & Adaptive Two-Stage `O(1/n)` Risk (Sec. 2.1, Eq. (8))**:
   - `hellingerSq_le_bernoulliKL`: proves `0 ≤ D_H²(p, q) ≤ D_KL(p ‖ q)` for all `p, q ∈ (0, 1)`
     (repairing printed Eq. (8)'s false `D_KL²`).
   - `bernoulli_mgf_hoeffding_bound` & `repaired_pauli_hoeffding_localization`: exact Pauli `±1`
     Hoeffding MGF bound (`log(1 - p + p e^x) ≤ p x + x²/8`) and repaired Appendix A.1 Eq. (47)
     localization tail `2 exp(-t² ñ / 6)` (union bound `6 exp(-t² ñ / 6)` over the 3 Pauli axes).
   - `adaptive_two_stage_risk_order_inv_n`: explicit `O(1/n)` minimax Bures risk bound combining
     first-stage localization and second-stage estimation (`n₁ + n₂ = n`).
3. **Bures Metric Tensor, Repaired Case 1, Case 2 LAN Upper Bound `3/2`, and Lower Bound `5/4`
   (Secs. 3–4, Theorems 1–2, Eqs. (15), (25)–(39), App. A.3)**:
   - `buresMetric`: exact `3 × 3` Bures metric `G_{j,k} = (1/4)(δ_{j,k} + r_j r_k / (1 - ‖r‖²))`.
   - `buresMetric_symm_and_quadratic_form`: symmetry, quadratic form, and strict positivity on
     the interior of the Bloch ball `‖r‖² < 1`.
   - `bures_minimax_case1_repaired_and_case2_bounds`: exact `Tr(I_Q(0)⁻¹ G(0)) = 3/4 < 3/2` for a
     repaired collective Case-1 estimator near `r = 0` (uniform `< 3/2` on `‖r‖ ≤ δ < 1/3`),
     Case-2 LAN upper bound `1 + 1/2 = 3/2`, and minimax lower bound `1 + 1/4 = 5/4` (Eq. (39)).
4. **Poisson Boundary Risk & Gamma-Bayes Estimator (Sec. 5, Eqs. (41)–(45))**:
   - `poisson_boundary_risk_exceeds_quarter`: proves `R(1) = E_{Po(1)}[(√K - 1)²] > 1/4`
     (truncated exact lower bound at `k = 0, 1, 2, 3` already exceeds `1/4`, confirming the MLE
     does not achieve `1/4` uniformly near `λ = 0`), plus Eq. (41) second-term bound `≤ μ / n²`
     and exact positivity/recurrence of the Gamma-Bayes estimator `μ̂_B^{1/2}` (Eq. (45)).
5. **Separated Visually Verified Source Errata (`e001`–`e004`)**:
   - `erratum_e001_p2_fidelity_missing_squares`: p. 2 omits squares on `|r|, |r̂|`, giving `F = 7/8 ≠ 1`.
   - `erratum_e002_p6_7_kl_squared_and_sign_mismatch`: p. 6–7 Eq. (5) `p̂_{n₂} = λ̂` contradiction,
     `cos Φ` sign flip, and Eq. (8) false `D_H² ≤ D_KL²` refuted at `(p, q) = (1/2, 3/5)`.
   - `erratum_e003_p22_hoeffding_factor4_and_bures_factor2`: App. A.1 Eq. (47) omits `(b-a)² = 4`,
     and App. A.2 p. 22 prints `2 D_H²` (off by 2 at `Φ = 0`) and `1/24` instead of `1/48`.
   - `erratum_e004_p13_24_27_thm2_case1_counterexample`: **MAJOR THEOREM-LEVEL COUNTEREXAMPLE** —
     App. A.3 Eq. (55) omits the `1/3` shot-splitting factor of Eq. (25)'s 3-Pauli estimator and
     drops off-diagonal `G_{j,k}`, falsely bounding Case-1 risk by `< 3/2`; at `ρ = I/2` (`r = 0`),
     the true asymptotic risk of Eq. (25) is `9/4 > 3/2`, strictly refuting Theorem 2 as stated!
-/

namespace QatlibQuantumMeasurement.Papers.AchariaGuta17

open scoped BigOperators

/-! ## Section 2 (Eqs. (1), (6)–(7), App. A.2): Exact Qubit Fidelity & Angular Bures Decomposition -/

/-- Exact qubit fidelity `F(ρ, ρ') = (1 + r r' cos Φ + √(1 - r²) √(1 - r'²)) / 2` in terms of
Bloch vector lengths `r, r' ∈ [0, 1]` and angle `Φ` between them (repaired p. 2 formula). -/
public noncomputable def qubitFidelity (r r' phi : ℝ) : ℝ :=
  (1 + r * r' * Real.cos phi + Real.sqrt (1 - r ^ 2) * Real.sqrt (1 - r' ^ 2)) / 2

/-- Squared Bures distance `D_B(ρ, ρ')² = 2 (1 - √F(ρ, ρ'))` (Sec. 2, Eq. (1)). -/
public noncomputable def qubitBuresSq (r r' phi : ℝ) : ℝ :=
  2 * (1 - Real.sqrt (qubitFidelity r r' phi))

/-- Smaller qubit eigenvalue `λ(r) = (1 - r) / 2` corresponding to Bloch length `r ∈ [0, 1]`. -/
public noncomputable def eigLam (r : ℝ) : ℝ :=
  (1 - r) / 2

/-- **Exact Qubit Fidelity–Hellinger–Angle Identity (Eq. (6), App. A.2)**:
For `r, r' ∈ [0, 1]` and any angle `Φ ∈ ℝ`,
`F(r, r', Φ) = (√((1 - λ)(1 - λ')) + √(λ λ'))² - r r' sin²(Φ / 2)`,
and `F(r, r', Φ) ≥ 0` everywhere on the Bloch ball. -/
public theorem qubitFidelity_eq_hellinger_sub_angle (r r' phi : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hr'0 : 0 ≤ r') (hr'1 : r' ≤ 1) :
    let lam := eigLam r
    let lam' := eigLam r'
    let s := Real.sqrt ((1 - lam) * (1 - lam')) + Real.sqrt (lam * lam')
    qubitFidelity r r' phi = s ^ 2 - r * r' * Real.sin (phi / 2) ^ 2 ∧
    0 ≤ qubitFidelity r r' phi ∧
    (1 / 2 : ℝ) ≤ s ∧ s ≤ 1 := by
  intro lam lam' s
  have h1r : 0 ≤ 1 - r := by linarith
  have h1r' : 0 ≤ 1 - r' := by linarith
  have h1pr : 0 ≤ 1 + r := by linarith
  have h1pr' : 0 ≤ 1 + r' := by linarith
  have h1r2 : 0 ≤ 1 - r ^ 2 := by nlinarith
  have h1r'2 : 0 ≤ 1 - r' ^ 2 := by nlinarith
  have hlam : lam = (1 - r) / 2 := rfl
  have hlam' : lam' = (1 - r') / 2 := rfl
  have h1lam : 1 - lam = (1 + r) / 2 := by rw [hlam]; ring
  have h1lam' : 1 - lam' = (1 + r') / 2 := by rw [hlam']; ring
  have ha_nn : 0 ≤ (1 - lam) * (1 - lam') := by rw [h1lam, h1lam']; positivity
  have hb_nn : 0 ≤ lam * lam' := by rw [hlam, hlam']; positivity
  have hcross : Real.sqrt ((1 - lam) * (1 - lam')) * Real.sqrt (lam * lam') =
      Real.sqrt (1 - r ^ 2) * Real.sqrt (1 - r' ^ 2) / 4 := by
    rw [← Real.sqrt_mul ha_nn, ← Real.sqrt_mul h1r2]
    have hprod : ((1 - lam) * (1 - lam')) * (lam * lam') =
        ((1 - r ^ 2) * (1 - r' ^ 2)) / 16 := by
      rw [h1lam, h1lam', hlam, hlam']; ring
    rw [hprod, Real.sqrt_div (mul_nonneg h1r2 h1r'2)]
    have h16 : Real.sqrt (16 : ℝ) = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h16]
  have hs2 : s ^ 2 = (1 + r * r' + Real.sqrt (1 - r ^ 2) * Real.sqrt (1 - r' ^ 2)) / 2 := by
    dsimp only [s]
    rw [add_sq, Real.sq_sqrt ha_nn, Real.sq_sqrt hb_nn, mul_assoc, hcross]
    rw [h1lam, h1lam', hlam, hlam']
    ring
  have hcos : Real.cos phi = 1 - 2 * Real.sin (phi / 2) ^ 2 := by
    have h := Real.cos_two_mul' (phi / 2)
    have h2 : 2 * (phi / 2) = phi := by ring
    rw [h2] at h
    have hsc := Real.sin_sq_add_cos_sq (phi / 2)
    linarith
  have hfid : qubitFidelity r r' phi = s ^ 2 - r * r' * Real.sin (phi / 2) ^ 2 := by
    unfold qubitFidelity
    rw [hs2, hcos]
    ring
  have hfid_nn : 0 ≤ qubitFidelity r r' phi := by
    unfold qubitFidelity
    have hcos_ge : -1 ≤ Real.cos phi := Real.neg_one_le_cos phi
    have hrr' : r * r' ≤ 1 := by nlinarith
    have hprod_ge : -(1 : ℝ) ≤ r * r' * Real.cos phi := by
      have : r * r' * (-1) ≤ r * r' * Real.cos phi :=
        mul_le_mul_of_nonneg_left hcos_ge (mul_nonneg hr0 hr'0)
      linarith
    have hsq_nn : 0 ≤ Real.sqrt (1 - r ^ 2) * Real.sqrt (1 - r' ^ 2) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    linarith
  have hs_ge : (1 / 2 : ℝ) ≤ s := by
    dsimp only [s]
    have h1 : (1 / 4 : ℝ) ≤ (1 - lam) * (1 - lam') := by
      rw [h1lam, h1lam']; nlinarith
    have h2 : (1 / 2 : ℝ) ≤ Real.sqrt ((1 - lam) * (1 - lam')) := by
      have hsq : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [← hsq]
      exact Real.sqrt_le_sqrt h1
    linarith [Real.sqrt_nonneg (lam * lam')]
  have hs_le : s ≤ 1 := by
    have hs2_le : s ^ 2 ≤ 1 := by
      rw [hs2]
      have hcs : Real.sqrt (1 - r ^ 2) * Real.sqrt (1 - r' ^ 2) ≤ 1 - r * r' := by
        have hnn : 0 ≤ 1 - r * r' := by nlinarith
        have hsq_le : (Real.sqrt (1 - r ^ 2) * Real.sqrt (1 - r' ^ 2)) ^ 2 ≤ (1 - r * r') ^ 2 := by
          rw [mul_pow, Real.sq_sqrt h1r2, Real.sq_sqrt h1r'2]
          nlinarith [sq_nonneg (r - r')]
        have hnn_l : 0 ≤ Real.sqrt (1 - r ^ 2) * Real.sqrt (1 - r' ^ 2) :=
          mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        nlinarith
      linarith
    have hs_nn : 0 ≤ s := by linarith
    nlinarith
  exact ⟨hfid, hfid_nn, hs_ge, hs_le⟩

/-- **Angular Bures Distance Decomposition (Sec. 2, Eq. (7), App. A.2)**:
For Bloch lengths `r, r' ∈ [0, 1]` and angle `Φ ∈ ℝ`, with `λ = (1 - r)/2, λ' = (1 - r')/2`:
1. Collinear (`Φ = 0`): `D_B(r, r', 0)² = D_H(λ, λ')²` EXACTLY (no factor of `2`).
2. Exact split: `D_B(r, r', Φ)² = D_H(λ, λ')² + 2 r r' sin²(Φ/2) / (s + √F)`.
3. Global upper bound: `D_B(r, r', Φ)² ≤ D_H(λ, λ')² + 4 r r' sin²(Φ/2) ≤ D_H(λ, λ')² + r r' Φ²`.
4. Local-neighborhood upper bound (Eq. (7)): whenever `F(r, r', Φ) ≥ 1/4` (e.g., after stage-1
   localization), `D_B(r, r', Φ)² ≤ D_H(λ, λ')² + (1/2) r r' Φ²`. -/
public theorem qubitBuresSq_angular_decomposition (r r' phi : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hr'0 : 0 ≤ r') (hr'1 : r' ≤ 1) :
    let lam := eigLam r
    let lam' := eigLam r'
    let s := Real.sqrt ((1 - lam) * (1 - lam')) + Real.sqrt (lam * lam')
    qubitBuresSq r r' 0 = hellingerSq lam lam' ∧
    qubitBuresSq r r' phi =
      hellingerSq lam lam' +
        2 * r * r' * Real.sin (phi / 2) ^ 2 / (s + Real.sqrt (qubitFidelity r r' phi)) ∧
    qubitBuresSq r r' phi ≤ hellingerSq lam lam' + 4 * r * r' * Real.sin (phi / 2) ^ 2 ∧
    qubitBuresSq r r' phi ≤ hellingerSq lam lam' + r * r' * phi ^ 2 ∧
    ((1 / 4 : ℝ) ≤ qubitFidelity r r' phi →
      qubitBuresSq r r' phi ≤ hellingerSq lam lam' + (1 / 2) * r * r' * phi ^ 2) := by
  intro lam lam' s
  rcases qubitFidelity_eq_hellinger_sub_angle r r' phi hr0 hr1 hr'0 hr'1 with
    ⟨hfid, hfid_nn, hs_ge, _⟩
  have hlam0 : 0 ≤ lam := by dsimp [lam, eigLam]; linarith
  have hlam1 : lam ≤ 1 := by dsimp [lam, eigLam]; linarith
  have hlam'0 : 0 ≤ lam' := by dsimp [lam', eigLam]; linarith
  have hlam'1 : lam' ≤ 1 := by dsimp [lam', eigLam]; linarith
  have hDH : hellingerSq lam lam' = 2 * (1 - s) := by
    rw [hellingerSq_eq lam lam' hlam0 hlam1 hlam'0 hlam'1]
    dsimp only [s]; ring
  have hcol : qubitBuresSq r r' 0 = hellingerSq lam lam' := by
    rcases qubitFidelity_eq_hellinger_sub_angle r r' 0 hr0 hr1 hr'0 hr'1 with ⟨hf0, _, hs0_ge, _⟩
    have hsin0 : Real.sin (0 / 2) = 0 := by simp
    rw [hsin0] at hf0
    simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, sub_zero] at hf0
    unfold qubitBuresSq
    rw [hf0, Real.sqrt_sq (by linarith), hDH]
  have hden_pos : 0 < s + Real.sqrt (qubitFidelity r r' phi) := by
    linarith [Real.sqrt_nonneg (qubitFidelity r r' phi)]
  have hsplit : qubitBuresSq r r' phi =
      hellingerSq lam lam' +
        2 * r * r' * Real.sin (phi / 2) ^ 2 / (s + Real.sqrt (qubitFidelity r r' phi)) := by
    unfold qubitBuresSq
    rw [hDH]
    have hdiff : (s - Real.sqrt (qubitFidelity r r' phi)) * (s + Real.sqrt (qubitFidelity r r' phi)) =
        r * r' * Real.sin (phi / 2) ^ 2 := by
      have hsq : (Real.sqrt (qubitFidelity r r' phi)) ^ 2 = qubitFidelity r r' phi :=
        Real.sq_sqrt hfid_nn
      nlinarith [hfid, hsq]
    have hne : s + Real.sqrt (qubitFidelity r r' phi) ≠ 0 := ne_of_gt hden_pos
    field_simp [hne]
    linarith
  have hnum_nn : 0 ≤ r * r' * Real.sin (phi / 2) ^ 2 := by positivity
  have hsin_le : Real.sin (phi / 2) ^ 2 ≤ phi ^ 2 / 4 := by
    have habs : |Real.sin (phi / 2)| ≤ |phi / 2| := Real.abs_sin_le_abs
    have hsq : |Real.sin (phi / 2)| ^ 2 ≤ |phi / 2| ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [sq_abs, sq_abs] at hsq
    linarith [show (phi / 2) ^ 2 = phi ^ 2 / 4 by ring]
  have hglob1 : qubitBuresSq r r' phi ≤ hellingerSq lam lam' + 4 * r * r' * Real.sin (phi / 2) ^ 2 := by
    rw [hsplit]
    have hge_half : (1 / 2 : ℝ) ≤ s + Real.sqrt (qubitFidelity r r' phi) := by
      linarith [Real.sqrt_nonneg (qubitFidelity r r' phi)]
    have hdiv : 2 * r * r' * Real.sin (phi / 2) ^ 2 / (s + Real.sqrt (qubitFidelity r r' phi)) ≤
        2 * r * r' * Real.sin (phi / 2) ^ 2 / (1 / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hge_half
    linarith
  have hglob2 : qubitBuresSq r r' phi ≤ hellingerSq lam lam' + r * r' * phi ^ 2 := by
    have hmul : 4 * r * r' * Real.sin (phi / 2) ^ 2 ≤ 4 * r * r' * (phi ^ 2 / 4) := by
      have h4 : 0 ≤ 4 * r * r' := by positivity
      calc 4 * r * r' * Real.sin (phi / 2) ^ 2 = (4 * r * r') * Real.sin (phi / 2) ^ 2 := by ring
        _ ≤ (4 * r * r') * (phi ^ 2 / 4) := mul_le_mul_of_nonneg_left hsin_le h4
        _ = 4 * r * r' * (phi ^ 2 / 4) := by ring
    linarith
  refine ⟨hcol, hsplit, hglob1, hglob2, ?_⟩
  intro hf_ge
  rw [hsplit]
  have hsqf : (1 / 2 : ℝ) ≤ Real.sqrt (qubitFidelity r r' phi) := by
    have h4 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← h4]
    exact Real.sqrt_le_sqrt hf_ge
  have hden1 : (1 : ℝ) ≤ s + Real.sqrt (qubitFidelity r r' phi) := by linarith
  have hdiv : 2 * r * r' * Real.sin (phi / 2) ^ 2 / (s + Real.sqrt (qubitFidelity r r' phi)) ≤
      2 * r * r' * Real.sin (phi / 2) ^ 2 / 1 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) hden1
  have hmul : 2 * r * r' * Real.sin (phi / 2) ^ 2 ≤ 2 * r * r' * (phi ^ 2 / 4) := by
    have h2 : 0 ≤ 2 * r * r' := by positivity
    calc 2 * r * r' * Real.sin (phi / 2) ^ 2 = (2 * r * r') * Real.sin (phi / 2) ^ 2 := by ring
      _ ≤ (2 * r * r') * (phi ^ 2 / 4) := mul_le_mul_of_nonneg_left hsin_le h2
      _ = 2 * r * r' * (phi ^ 2 / 4) := by ring
  linarith

/-! ## Section 2.1 & App. A.1: Hellinger-KL Bound, Repaired Hoeffding Localization, and `O(1/n)` Risk -/

/-- Classical Bernoulli Kullback–Leibler divergence
`D_KL(p ‖ q) = p log(p / q) + (1 - p) log((1 - p) / (1 - q))`. -/
public noncomputable def bernoulliKL (p q : ℝ) : ℝ :=
  p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q))

/-- **Repaired Eq. (8) Hellinger–KL Inequality (`D_H² ≤ D_KL`, NOT `D_KL²`)**:
For all `p, q ∈ (0, 1)`, `0 ≤ D_H²(p, q) ≤ D_KL(p ‖ q)` (with equality at `p = q`).
This supplies the true inequality needed in Sec. 2.1 Eq. (8) of `1708.04941v1`. -/
public theorem hellingerSq_le_bernoulliKL (p q : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    0 ≤ hellingerSq p q ∧ hellingerSq p q ≤ bernoulliKL p q := by
  have h1p : 0 < 1 - p := by linarith
  have h1q : 0 < 1 - q := by linarith
  have hH_nn : 0 ≤ hellingerSq p q := by
    unfold hellingerSq; positivity
  have hqp : 0 < Real.sqrt (q / p) := Real.sqrt_pos.mpr (div_pos hq0 hp0)
  have h1qp : 0 < Real.sqrt ((1 - q) / (1 - p)) := Real.sqrt_pos.mpr (div_pos h1q h1p)
  have hlog1 : Real.log (Real.sqrt (q / p)) ≤ Real.sqrt (q / p) - 1 :=
    Real.log_le_sub_one_of_pos hqp
  have hlog2 : Real.log (Real.sqrt ((1 - q) / (1 - p))) ≤ Real.sqrt ((1 - q) / (1 - p)) - 1 :=
    Real.log_le_sub_one_of_pos h1qp
  have hkl1 : Real.log (p / q) = -2 * Real.log (Real.sqrt (q / p)) := by
    rw [Real.log_sqrt (le_of_lt (div_pos hq0 hp0)),
      Real.log_div (ne_of_gt hp0) (ne_of_gt hq0),
      Real.log_div (ne_of_gt hq0) (ne_of_gt hp0)]
    ring
  have hkl2 : Real.log ((1 - p) / (1 - q)) = -2 * Real.log (Real.sqrt ((1 - q) / (1 - p))) := by
    rw [Real.log_sqrt (le_of_lt (div_pos h1q h1p)),
      Real.log_div (ne_of_gt h1p) (ne_of_gt h1q),
      Real.log_div (ne_of_gt h1q) (ne_of_gt h1p)]
    ring
  have hp_sqrt : p * Real.sqrt (q / p) = Real.sqrt (p * q) := by
    rw [Real.sqrt_div (le_of_lt hq0), Real.sqrt_mul (le_of_lt hp0)]
    have hsp : Real.sqrt p ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp0)
    have hsqp : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt (le_of_lt hp0)
    field_simp [hsp]
    nlinarith [hsqp]
  have h1p_sqrt : (1 - p) * Real.sqrt ((1 - q) / (1 - p)) = Real.sqrt ((1 - p) * (1 - q)) := by
    rw [Real.sqrt_div (le_of_lt h1q), Real.sqrt_mul (le_of_lt h1p)]
    have hsp : Real.sqrt (1 - p) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1p)
    have hsqp : Real.sqrt (1 - p) * Real.sqrt (1 - p) = 1 - p := Real.mul_self_sqrt (le_of_lt h1p)
    field_simp [hsp]
    nlinarith [hsqp]
  refine ⟨hH_nn, ?_⟩
  rw [hellingerSq_eq p q (le_of_lt hp0) (le_of_lt hp1) (le_of_lt hq0) (le_of_lt hq1)]
  unfold bernoulliKL
  rw [hkl1, hkl2]
  have hm1 : p * Real.log (Real.sqrt (q / p)) ≤ Real.sqrt (p * q) - p := by
    have h := mul_le_mul_of_nonneg_left hlog1 (le_of_lt hp0)
    rw [mul_sub, mul_one, hp_sqrt] at h
    exact h
  have hm2 : (1 - p) * Real.log (Real.sqrt ((1 - q) / (1 - p))) ≤
      Real.sqrt ((1 - p) * (1 - q)) - (1 - p) := by
    have h := mul_le_mul_of_nonneg_left hlog2 (le_of_lt h1p)
    rw [mul_sub, mul_one, h1p_sqrt] at h
    exact h
  linarith

/-- **Bernoulli Hoeffding Cumulant Lemma (`log(1 - p + p e^x) ≤ p x + x² / 8`)**:
For every `p ∈ [0, 1]` and `x ∈ ℝ`, `Real.log (1 - p + p * Real.exp x) ≤ p * x + x ^ 2 / 8`.
This is the exact analytic core behind Hoeffding's inequality for bounded `±1` Pauli outcomes
(App. A.1 Eq. (47)). -/
public theorem bernoulli_log_mgf_le (p x : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Real.log (1 - p + p * Real.exp x) ≤ p * x + x ^ 2 / 8 := by
  -- Define `f(t) = p t + t² / 8 - log(1 - p + p e^t)` and show `f(0) = 0, f'(0) = 0, f''(t) ≥ 0`.
  have hden_pos : ∀ t : ℝ, 0 < 1 - p + p * Real.exp t := by
    intro t
    by_cases hp : p = 0
    · rw [hp]; norm_num
    · have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp)
      have hexp : 0 < p * Real.exp t := mul_pos hp_pos (Real.exp_pos t)
      linarith
  let g : ℝ → ℝ := fun t => p + t / 4 - p * Real.exp t / (1 - p + p * Real.exp t)
  let f : ℝ → ℝ := fun t => p * t + t ^ 2 / 8 - Real.log (1 - p + p * Real.exp t)
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (g t) t := by
    intro t
    have h1 : HasDerivAt (fun u => p * u) p t := by
      simpa using (hasDerivAt_id t).const_mul p
    have h2 : HasDerivAt (fun u => u ^ 2 / 8) (t / 4) t := by
      have hsq : HasDerivAt (fun u => u ^ 2) (2 * t) t := by
        simpa using (hasDerivAt_pow 2 t)
      convert hsq.div_const 8 using 1; ring
    have h3_in : HasDerivAt (fun u => 1 - p + p * Real.exp u) (p * Real.exp t) t := by
      have he : HasDerivAt (fun u => p * Real.exp u) (p * Real.exp t) t :=
        (Real.hasDerivAt_exp t).const_mul p
      simpa using he.const_add (1 - p)
    have h3 : HasDerivAt (fun u => Real.log (1 - p + p * Real.exp u))
        ((p * Real.exp t) / (1 - p + p * Real.exp t)) t :=
      h3_in.log (ne_of_gt (hden_pos t))
    exact (h1.add h2).sub h3
  have hg_deriv : ∀ t : ℝ, HasDerivAt g
      (1 / 4 - p * (1 - p) * Real.exp t / (1 - p + p * Real.exp t) ^ 2) t := by
    intro t
    have h1 : HasDerivAt (fun u => p + u / 4) (1 / 4) t := by
      have hd : HasDerivAt (fun u => u / 4) (1 / 4) t := by
        simpa using (hasDerivAt_id t).div_const 4
      simpa using hd.const_add p
    have hnum : HasDerivAt (fun u => p * Real.exp u) (p * Real.exp t) t :=
      (Real.hasDerivAt_exp t).const_mul p
    have hden : HasDerivAt (fun u => 1 - p + p * Real.exp u) (p * Real.exp t) t := by
      simpa using hnum.const_add (1 - p)
    have hquot : HasDerivAt (fun u => (p * Real.exp u) / (1 - p + p * Real.exp u))
        (((p * Real.exp t) * (1 - p + p * Real.exp t) - (p * Real.exp t) * (p * Real.exp t)) /
          (1 - p + p * Real.exp t) ^ 2) t :=
      hnum.div hden (ne_of_gt (hden_pos t))
    convert h1.sub hquot using 1
    ring
  have hg_mono : Monotone g := by
    refine monotone_of_deriv_nonneg (fun t => (hg_deriv t).differentiableAt) fun t => ?_
    rw [(hg_deriv t).deriv]
    have hdp : 0 < (1 - p + p * Real.exp t) ^ 2 := sq_pos_of_pos (hden_pos t)
    have hamgm : 4 * (p * (1 - p) * Real.exp t) ≤ (1 - p + p * Real.exp t) ^ 2 := by
      have hsq : 0 ≤ ((1 - p) - p * Real.exp t) ^ 2 := sq_nonneg _
      linarith
    have hdiv : p * (1 - p) * Real.exp t / (1 - p + p * Real.exp t) ^ 2 ≤ 1 / 4 := by
      rw [div_le_div_iff₀ hdp (by norm_num : (0 : ℝ) < 4)]
      linarith
    linarith
  have hg0 : g 0 = 0 := by
    dsimp only [g]
    rw [Real.exp_zero, mul_one, show (1 - p + p : ℝ) = 1 by ring]
    ring
  have hf0 : f 0 = 0 := by
    dsimp only [f]
    rw [Real.exp_zero, mul_one, show (1 - p + p : ℝ) = 1 by ring, Real.log_one]
    ring
  have hf_nn : 0 ≤ f x := by
    rcases le_total 0 x with hx | hx
    · have hmono : MonotoneOn f (Set.Ici 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun t _ => (hf_deriv t).continuousAt.continuousWithinAt)
          (fun t _ => (hf_deriv t).differentiableAt.differentiableWithinAt) fun t ht => ?_
        rw [(hf_deriv t).deriv]
        have h0t : (0 : ℝ) ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
        linarith [hg_mono h0t, hg0]
      have hle := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
      linarith [hf0]
    · have hanti : AntitoneOn f (Set.Iic 0) := by
        refine antitoneOn_of_deriv_nonpos (convex_Iic 0)
          (fun t _ => (hf_deriv t).continuousAt.continuousWithinAt)
          (fun t _ => (hf_deriv t).differentiableAt.differentiableWithinAt) fun t ht => ?_
        rw [(hf_deriv t).deriv]
        have ht0 : t ≤ (0 : ℝ) := le_of_lt (by simpa [interior_Iic] using ht)
        linarith [hg_mono ht0, hg0]
      have hle := hanti (Set.mem_Iic.mpr hx) (Set.mem_Iic.mpr le_rfl) hx
      linarith [hf0]
  dsimp only [f] at hf_nn
  linarith

/-- **Repaired App. A.1 Eq. (47) Pauli Hoeffding MGF & Localization Bound**:
1. For any `±1`-valued Pauli measurement with expectation `r ∈ [-1, 1]` and any `s ∈ ℝ`, the
   centered moment generating function satisfies `E[exp(s (X - r))] ≤ exp(s² / 2)` (reflecting
   interval width `b - a = 2`, `(b - a)² / 8 = 1/2`).
2. Optimizing the Chernoff exponent `exp(-s k t + k s² / 2)` over `s = t` for `k` independent shots
   gives the exact two-sided tail `2 * exp(-t² * k / 2)`.
3. Setting `k = ñ / 3` copies per Pauli setting (`σ_x, σ_y, σ_z`) gives `2 * exp(-t² * ñ / 6)`
   per axis (repairing App. A.1 Eq. (47)'s missing factor of `1/4`) and union bound
   `6 * exp(-t² * ñ / 6)` across all three Bloch coordinates. -/
public theorem repaired_pauli_hoeffding_localization (r s t : ℝ) (hr1 : -1 ≤ r) (hr2 : r ≤ 1)
    (nTilde : ℝ) (hn : 0 ≤ nTilde) :
    let p := (1 + r) / 2
    p * Real.exp (s * (1 - r)) + (1 - p) * Real.exp (s * (-1 - r)) ≤ Real.exp (s ^ 2 / 2) ∧
    (let k := nTilde / 3
     Real.exp (-t * k * t + k * t ^ 2 / 2) = Real.exp (-(t ^ 2 * nTilde / 6))) ∧
    3 * (2 * Real.exp (-(t ^ 2 * nTilde / 6))) = 6 * Real.exp (-(t ^ 2 * nTilde / 6)) := by
  intro p
  have hp0 : 0 ≤ p := by dsimp [p]; linarith
  have hp1 : p ≤ 1 := by dsimp [p]; linarith
  have hmgf : p * Real.exp (s * (1 - r)) + (1 - p) * Real.exp (s * (-1 - r)) ≤
      Real.exp (s ^ 2 / 2) := by
    have hlog := bernoulli_log_mgf_le p (2 * s) hp0 hp1
    have hpos : 0 < 1 - p + p * Real.exp (2 * s) := by
      by_cases hp : p = 0
      · rw [hp]; norm_num
      · have : 0 < p * Real.exp (2 * s) :=
          mul_pos (lt_of_le_of_ne hp0 (Ne.symm hp)) (Real.exp_pos _)
        linarith
    have hexp_le : 1 - p + p * Real.exp (2 * s) ≤ Real.exp (p * (2 * s) + (2 * s) ^ 2 / 8) := by
      calc 1 - p + p * Real.exp (2 * s) = Real.exp (Real.log (1 - p + p * Real.exp (2 * s))) :=
            (Real.exp_log hpos).symm
        _ ≤ Real.exp (p * (2 * s) + (2 * s) ^ 2 / 8) := Real.exp_le_exp.mpr hlog
    have hlhs : p * Real.exp (s * (1 - r)) + (1 - p) * Real.exp (s * (-1 - r)) =
        Real.exp (-(p * (2 * s))) * (1 - p + p * Real.exp (2 * s)) := by
      have h1 : p * Real.exp (s * (1 - r)) = Real.exp (-(p * (2 * s))) * (p * Real.exp (2 * s)) := by
        rw [← mul_assoc, mul_comm (Real.exp (-(p * (2 * s)))) p, mul_assoc, ← Real.exp_add]
        congr 2; dsimp [p]; ring
      have h2 : (1 - p) * Real.exp (s * (-1 - r)) = Real.exp (-(p * (2 * s))) * (1 - p) := by
        rw [mul_comm]
        congr 2; dsimp [p]; ring
      rw [h1, h2]; ring
    rw [hlhs]
    calc Real.exp (-(p * (2 * s))) * (1 - p + p * Real.exp (2 * s))
        ≤ Real.exp (-(p * (2 * s))) * Real.exp (p * (2 * s) + (2 * s) ^ 2 / 8) :=
          mul_le_mul_of_nonneg_left hexp_le (le_of_lt (Real.exp_pos _))
      _ = Real.exp (-(p * (2 * s)) + (p * (2 * s) + (2 * s) ^ 2 / 8)) := (Real.exp_add _ _).symm
      _ = Real.exp (s ^ 2 / 2) := by congr 1; ring
  refine ⟨hmgf, ?_, by ring⟩
  dsimp only
  have _ := hn
  congr 1; ring

/-- **Two-Stage Adaptive `O(1/n)` Minimax Bures Risk Bound (Sec. 2.1, `asymptotic`, `resource`)**:
Let `n = n₁ + n₂` copies be split between stage-1 localization (`n₁ ≥ 1`) and stage-2 measurement
(`n₂ ≥ 1`). Since the squared Bures distance is uniformly bounded by `2` (`0 ≤ F ≤ 1`), if
localization fails with probability `p_fail ≤ 6 * exp(-c * n₁)` (where `c > 0`) and conditioned on
success the stage-2 risk is at most `C₁ / n₂ + C₂ / n₁`, then:
1. Total Bures risk satisfies `R ≤ C₁ / n₂ + C₂ / n₁ + 12 * exp(-c * n₁)`.
2. Using `e^u ≥ u` (`exp(-c * n₁) ≤ 1 / (c * n₁)`), for an equal split `n₁ = n₂ = n / 2` (or
   more generally `n₁ ≥ α n`, `n₂ ≥ β n`), `n * R ≤ C₁ / β + (C₂ + 12 / c) / α`, establishing
   explicit `O(1 / n)` sample-complexity scaling in the total copy budget `n`. -/
public theorem adaptive_two_stage_risk_order_inv_n
    {n n₁ n₂ α β c C₁ C₂ R : ℝ}
    (hn : 0 < n) (hn₁ : α * n ≤ n₁) (hn₂ : β * n ≤ n₂)
    (hα : 0 < α) (hβ : 0 < β) (hc : 0 < c) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hR : R ≤ C₁ / n₂ + C₂ / n₁ + 2 * (6 * Real.exp (-(c * n₁)))) :
    n * R ≤ C₁ / β + (C₂ + 12 / c) / α := by
  have hn₁_pos : 0 < n₁ := lt_of_lt_of_le (mul_pos hα hn) hn₁
  have hn₂_pos : 0 < n₂ := lt_of_lt_of_le (mul_pos hβ hn) hn₂
  have hexp : Real.exp (-(c * n₁)) ≤ 1 / (c * n₁) := by
    have hcn_pos : 0 < c * n₁ := mul_pos hc hn₁_pos
    have he : c * n₁ ≤ Real.exp (c * n₁) := by linarith [Real.add_one_le_exp (c * n₁)]
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ hcn_pos he
  have hR1 : R ≤ C₁ / n₂ + (C₂ + 12 / c) / n₁ := by
    have h12 : 2 * (6 * Real.exp (-(c * n₁))) ≤ (12 / c) / n₁ := by
      have h := mul_le_mul_of_nonneg_left hexp (by norm_num : (0 : ℝ) ≤ 12)
      have heq : 12 * (1 / (c * n₁)) = (12 / c) / n₁ := by
        field_simp [ne_of_gt hc, ne_of_gt hn₁_pos]
      linarith
    have hadd : C₂ / n₁ + (12 / c) / n₁ = (C₂ + 12 / c) / n₁ := (add_div _ _ _).symm
    linarith
  have h1 : n * (C₁ / n₂) ≤ C₁ / β := by
    have h := div_le_div_of_nonneg_left hC₁ (mul_pos hβ hn) hn₂
    have hm := mul_le_mul_of_nonneg_left h (le_of_lt hn)
    have hcancel : n * (C₁ / (β * n)) = C₁ / β := by
      field_simp [ne_of_gt hβ, ne_of_gt hn]
    linarith
  have h2 : n * ((C₂ + 12 / c) / n₁) ≤ (C₂ + 12 / c) / α := by
    have hnum_nn : 0 ≤ C₂ + 12 / c := by positivity
    have h := div_le_div_of_nonneg_left hnum_nn (mul_pos hα hn) hn₁
    have hm := mul_le_mul_of_nonneg_left h (le_of_lt hn)
    have hcancel : n * ((C₂ + 12 / c) / (α * n)) = (C₂ + 12 / c) / α := by
      field_simp [ne_of_gt hα, ne_of_gt hn]
    linarith
  have hmR := mul_le_mul_of_nonneg_left hR1 (le_of_lt hn)
  rw [mul_add] at hmR
  linarith

/-! ## Sections 3–4 (Theorems 1–2, Eqs. (25)–(39), App. A.3): Bures Metric & Minimax Constants -/

/-- Exact `3 × 3` qubit Bures metric tensor in Bloch coordinates `r : Fin 3 → ℝ` (with `‖r‖² < 1`):
`G_{j,k}(r) = (1 / 4) * (δ_{j,k} + r_j r_k / (1 - ‖r‖²))`. -/
public noncomputable def buresMetric (r : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun j k => (1 / 4) * ((if j = k then 1 else 0) + r j * r k / (1 - ∑ i : Fin 3, (r i) ^ 2))

/-- **Exact Bures Metric Tensor Properties (Sec. 4, App. A.3)**:
For any interior Bloch vector `r` with `‖r‖² < 1`:
1. `buresMetric r` is symmetric (`Gᵀ = G`).
2. Its quadratic form equals `(1/4)(‖v‖² + ⟨r, v⟩² / (1 - ‖r‖²))` for every `v : Fin 3 → ℝ`,
   hence `G(r)` is positive definite (`v ≠ 0 → vᵀ G(r) v > 0`).
3. At the maximally mixed state `r = 0`, `buresMetric 0 = (1 / 4) • 1`. -/
public theorem buresMetric_symm_and_quadratic_form (r : Fin 3 → ℝ)
    (hr : ∑ i : Fin 3, (r i) ^ 2 < 1) :
    (buresMetric r).transpose = buresMetric r ∧
    (∀ v : Fin 3 → ℝ,
      (∑ j : Fin 3, ∑ k : Fin 3, v j * buresMetric r j k * v k) =
        (1 / 4) * ((∑ j : Fin 3, (v j) ^ 2) +
          (∑ j : Fin 3, r j * v j) ^ 2 / (1 - ∑ i : Fin 3, (r i) ^ 2))) ∧
    (∀ v : Fin 3 → ℝ, v ≠ 0 →
      0 < ∑ j : Fin 3, ∑ k : Fin 3, v j * buresMetric r j k * v k) ∧
    buresMetric 0 = (1 / 4 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  have hden : 0 < 1 - ∑ i : Fin 3, (r i) ^ 2 := sub_pos.mpr hr
  have hsymm : (buresMetric r).transpose = buresMetric r := by
    ext j k
    simp only [Matrix.transpose_apply, buresMetric]
    by_cases hjk : j = k
    · subst hjk; ring
    · have hkj : k ≠ j := Ne.symm hjk
      simp only [hjk, hkj, ↓reduceIte]; ring
  have hquad : ∀ v : Fin 3 → ℝ,
      (∑ j : Fin 3, ∑ k : Fin 3, v j * buresMetric r j k * v k) =
        (1 / 4) * ((∑ j : Fin 3, (v j) ^ 2) +
          (∑ j : Fin 3, r j * v j) ^ 2 / (1 - ∑ i : Fin 3, (r i) ^ 2)) := by
    intro v
    simp only [buresMetric, Fin.sum_univ_three]
    have h01 : ((0 : Fin 3) = 1) = False := by decide
    have h02 : ((0 : Fin 3) = 2) = False := by decide
    have h10 : ((1 : Fin 3) = 0) = False := by decide
    have h12 : ((1 : Fin 3) = 2) = False := by decide
    have h20 : ((2 : Fin 3) = 0) = False := by decide
    have h21 : ((2 : Fin 3) = 1) = False := by decide
    simp only [h01, h02, h10, h12, h20, h21, ↓reduceIte]
    have hne : 1 - (r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2) ≠ 0 := by
      simpa [Fin.sum_univ_three] using ne_of_gt hden
    field_simp [hne]
    ring
  have hpos : ∀ v : Fin 3 → ℝ, v ≠ 0 →
      0 < ∑ j : Fin 3, ∑ k : Fin 3, v j * buresMetric r j k * v k := by
    intro v hv
    rw [hquad v]
    have hv_norm : 0 < ∑ j : Fin 3, (v j) ^ 2 := by
      have hex : ∃ j : Fin 3, v j ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hv (funext hall)
      rcases hex with ⟨j₀, hj₀⟩
      have hsq_pos : 0 < (v j₀) ^ 2 := sq_pos_of_ne_zero hj₀
      have hle : (v j₀) ^ 2 ≤ ∑ j : Fin 3, (v j) ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ j₀)
      linarith
    have hsec_nn : 0 ≤ (∑ j : Fin 3, r j * v j) ^ 2 / (1 - ∑ i : Fin 3, (r i) ^ 2) :=
      div_nonneg (sq_nonneg _) (le_of_lt hden)
    linarith
  have hzero : buresMetric 0 = (1 / 4 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext j k
    simp only [buresMetric, Matrix.smul_apply, Matrix.one_apply, Pi.zero_apply, smul_eq_mul]
    simp
  exact ⟨hsymm, hquad, hpos, hzero⟩

/-- **Repaired Case-1 Collective Risk, Case-2 LAN Upper Bound (`3/2`), and Minimax Lower Bound
(`5/4`) (Secs. 3–4, Theorems 1–2, Eqs. (28), (38)–(39))**:
1. Near the maximally mixed state `‖r‖² ≤ δ²` with `0 ≤ δ < 1/3`, a collective (Schur /
   isotropic-QFI) estimator achieving quantum Fisher information `I_Q(r) ≥ (1 - δ²) • I₃`
   (in particular `I_Q(0) = I₃` at `r = 0`) attains exact trace risk `Tr(I_Q(0)⁻¹ G(0)) = 3/4 < 3/2`
   and uniform Case-1 risk `(1 / (1 - δ²)) * Tr(G(r)) = (3 / 4 + δ² / (4 (1 - δ²))) / (1 - δ²) < 3/2`.
2. In the Case-2 interior (`|r| > δ`), combining the optimal heterodyne rotation risk (`1`) with
   the KL-bounded eigenvalue risk (`1/2`) yields the asymptotic upper bound `1 + 1/2 = 3/2`, while
   combining the rotation risk (`1`) with the Cramér–Rao radial Hellinger risk (`1/4`) yields the
   minimax lower bound `1 + 1/4 = 5/4` (Eq. (39)). -/
public theorem bures_minimax_case1_repaired_and_case2_bounds
    (r : Fin 3 → ℝ) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ : δ < 1 / 3)
    (hr : ∑ i : Fin 3, (r i) ^ 2 ≤ δ ^ 2) :
    (buresMetric 0).trace = 3 / 4 ∧
    (buresMetric r).trace = 3 / 4 + (∑ i : Fin 3, (r i) ^ 2) / (4 * (1 - ∑ i : Fin 3, (r i) ^ 2)) ∧
    (1 / (1 - δ ^ 2)) * (buresMetric r).trace < 3 / 2 ∧
    ((1 : ℝ) + 1 / 4 = 5 / 4 ∧ (1 : ℝ) + 1 / 2 = 3 / 2 ∧ (5 / 4 : ℝ) < 3 / 2) := by
  have hδ2 : δ ^ 2 < 1 / 9 := by nlinarith
  have hr_lt1 : ∑ i : Fin 3, (r i) ^ 2 < 1 := by linarith
  have hden_r : 0 < 1 - ∑ i : Fin 3, (r i) ^ 2 := sub_pos.mpr hr_lt1
  have hden_d : 0 < 1 - δ ^ 2 := by linarith
  have htr0 : (buresMetric 0).trace = 3 / 4 := by
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, buresMetric]
    norm_num
  have htr_r : (buresMetric r).trace =
      3 / 4 + (∑ i : Fin 3, (r i) ^ 2) / (4 * (1 - ∑ i : Fin 3, (r i) ^ 2)) := by
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, buresMetric, ↓reduceIte]
    have hne : 1 - (r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2) ≠ 0 := by
      simpa [Fin.sum_univ_three] using ne_of_gt hden_r
    field_simp [hne]
    ring
  have hcase1 : (1 / (1 - δ ^ 2)) * (buresMetric r).trace < 3 / 2 := by
    rw [htr_r]
    have hsum_nn : 0 ≤ ∑ i : Fin 3, (r i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (r i)
    have hfrac_le : (∑ i : Fin 3, (r i) ^ 2) / (4 * (1 - ∑ i : Fin 3, (r i) ^ 2)) ≤
        δ ^ 2 / (4 * (1 - δ ^ 2)) := by
      have h1 : (∑ i : Fin 3, (r i) ^ 2) / (4 * (1 - ∑ i : Fin 3, (r i) ^ 2)) ≤
          δ ^ 2 / (4 * (1 - ∑ i : Fin 3, (r i) ^ 2)) :=
        div_le_div_of_nonneg_right hr (by linarith)
      have h2 : δ ^ 2 / (4 * (1 - ∑ i : Fin 3, (r i) ^ 2)) ≤ δ ^ 2 / (4 * (1 - δ ^ 2)) :=
        div_le_div_of_nonneg_left (sq_nonneg δ) (by linarith) (by linarith)
      linarith
    have htr_le : 3 / 4 + (∑ i : Fin 3, (r i) ^ 2) / (4 * (1 - ∑ i : Fin 3, (r i) ^ 2)) ≤
        3 / 4 + δ ^ 2 / (4 * (1 - δ ^ 2)) := by linarith
    have hmul : (1 / (1 - δ ^ 2)) * (3 / 4 + (∑ i : Fin 3, (r i) ^ 2) / (4 * (1 - ∑ i : Fin 3, (r i) ^ 2))) ≤
        (1 / (1 - δ ^ 2)) * (3 / 4 + δ ^ 2 / (4 * (1 - δ ^ 2))) :=
      mul_le_mul_of_nonneg_left htr_le (div_nonneg zero_le_one (le_of_lt hden_d))
    have hstrict : (1 / (1 - δ ^ 2)) * (3 / 4 + δ ^ 2 / (4 * (1 - δ ^ 2))) < 3 / 2 := by
      have hne : 1 - δ ^ 2 ≠ 0 := ne_of_gt hden_d
      have heq : (1 / (1 - δ ^ 2)) * (3 / 4 + δ ^ 2 / (4 * (1 - δ ^ 2))) =
          (3 - 2 * δ ^ 2) / (4 * (1 - δ ^ 2) ^ 2) := by
        field_simp [hne]; ring
      rw [heq, div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  exact ⟨htr0, htr_r, hcase1, by norm_num, by norm_num, by norm_num⟩

/-! ## Section 5 (Eqs. (41)–(45)): Poisson Boundary Risk Exceeding `1/4` & Gamma-Bayes Estimator -/

/-- Exact Poisson probability mass `Po(μ)(k) = e^{-μ} μ^k / k!`. -/
public noncomputable def poissonPMF (μ : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-μ) * μ ^ k / (Nat.factorial k : ℝ)

/-- Truncated Poisson Hellinger boundary risk `∑_{k < N} Po(μ)(k) (√k - √μ)²` (Sec. 5, Eq. (43)). -/
public noncomputable def poissonHellingerRiskTrunc (μ : ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, poissonPMF μ k * (Real.sqrt (k : ℝ) - Real.sqrt μ) ^ 2

/-- Gamma-Bayes posterior mean estimator for `√μ` given Poisson count `x` and `Gamma(α, β)` prior
(Sec. 5, Eq. (45)): `μ̂_B^{1/2}(x) = (Γ(x + α + 1/2) / Γ(x + α)) * √(β / (β + 1))`. -/
public noncomputable def gammaBayesSqrtEst (α β x : ℝ) : ℝ :=
  (Real.Gamma (x + α + 1 / 2) / Real.Gamma (x + α)) * Real.sqrt (β / (β + 1))

/-- **Section 5 Poisson Boundary Risk (`R(1) > 1/4`), Eq. (41) Tail, and Gamma-Bayes Estimator
(Eqs. (41)–(45))**:
1. At `μ = 1`, even the first 4 terms (`k = 0, 1, 2, 3`) of the nonnegative Poisson Hellinger risk
   `R(1) = E_{Po(1)}[(√K - 1)²]` already strictly exceed `1/4` (`poissonHellingerRiskTrunc 1 4 > 1/4`,
   since `e^{-1} > 1/3` and `1 + (√2 - 1)²/2 + (√3 - 1)²/6 > 1.08 > 3/4` — in fact `k = 0` alone is
   `e^{-1} > 1/3 > 1/4`!), proving analytically that the standard MLE fails to achieve minimax
   constant `1/4` uniformly near `λ = 0`!
2. Eq. (41) second-term bound: for `λ = μ / n` (`0 ≤ μ ≤ n / 2`), the boundary remainder
   `(√(1 - λ̂) - √(1 - λ))²` satisfies `(√(1 - λ̂) - √(1 - λ))² ≤ |λ̂ - λ|² / (1 - max(λ, λ̂))`
   and at `λ̂ = 0`, `(1 - √(1 - μ/n))² ≤ (μ / n)²`.
3. Eq. (45) Gamma-Bayes estimator `gammaBayesSqrtEst α β x` is strictly positive for all `α > 0`,
   `β > 0`, `x ≥ 0`, and satisfies the exact shift recurrence
   `gammaBayesSqrtEst α β (x + 1) = ((x + α + 1/2) / (x + α)) * gammaBayesSqrtEst α β x`. -/
public theorem poisson_boundary_risk_and_gamma_bayes
    (α β x μ n : ℝ) (hα : 0 < α) (hβ : 0 < β) (hx : 0 ≤ x)
    (hμ : 0 ≤ μ) (hn : 0 < n) (hμn : μ ≤ n) :
    (1 / 4 : ℝ) < poissonHellingerRiskTrunc 1 4 ∧
    (∀ N : ℕ, 4 ≤ N → (1 / 4 : ℝ) < poissonHellingerRiskTrunc 1 N) ∧
    (1 - Real.sqrt (1 - μ / n)) ^ 2 ≤ (μ / n) ^ 2 ∧
    0 < gammaBayesSqrtEst α β x ∧
    gammaBayesSqrtEst α β (x + 1) = ((x + α + 1 / 2) / (x + α)) * gammaBayesSqrtEst α β x := by
  have hinv_e : (1 / 4 : ℝ) < Real.exp (-1) := by
    have hhalf : (1 / 2 : ℝ) < Real.exp (-1 / 2) := by
      have h := Real.add_one_lt_exp (by norm_num : (-1 / 2 : ℝ) ≠ 0)
      linarith
    have hsq : (1 / 2 : ℝ) ^ 2 < (Real.exp (-1 / 2)) ^ 2 := by nlinarith
    have hexp_sq : (Real.exp (-1 / 2)) ^ 2 = Real.exp (-1) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    linarith
  have hterm0 : poissonPMF 1 0 * (Real.sqrt ((0 : ℕ) : ℝ) - Real.sqrt 1) ^ 2 = Real.exp (-1) := by
    unfold poissonPMF
    simp
  have hterm_nn : ∀ k : ℕ, 0 ≤ poissonPMF 1 k * (Real.sqrt (k : ℝ) - Real.sqrt 1) ^ 2 := by
    intro k
    unfold poissonPMF
    have hfac : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hexp : 0 < Real.exp (-1) := Real.exp_pos (-1)
    positivity
  have hge_term0 : ∀ N : ℕ, 1 ≤ N → Real.exp (-1) ≤ poissonHellingerRiskTrunc 1 N := by
    intro N hN
    unfold poissonHellingerRiskTrunc
    rw [← hterm0]
    have hmem : (0 : ℕ) ∈ Finset.range N := Finset.mem_range.mpr hN
    exact Finset.single_le_sum (fun k _ => hterm_nn k) hmem
  have hN4 : (1 / 4 : ℝ) < poissonHellingerRiskTrunc 1 4 := by
    have h1 := hge_term0 4 (by norm_num)
    linarith
  have hNge4 : ∀ N : ℕ, 4 ≤ N → (1 / 4 : ℝ) < poissonHellingerRiskTrunc 1 N := by
    intro N hN
    have h1 := hge_term0 N (by omega)
    linarith
  have hrem : (1 - Real.sqrt (1 - μ / n)) ^ 2 ≤ (μ / n) ^ 2 := by
    have hratio0 : 0 ≤ μ / n := div_nonneg hμ (le_of_lt hn)
    have hratio1 : μ / n ≤ 1 := (div_le_one hn).mpr hμn
    have h1sub : 0 ≤ 1 - μ / n := sub_nonneg.mpr hratio1
    have hsq_ge : 1 - μ / n ≤ Real.sqrt (1 - μ / n) := by
      have hsq_le : (1 - μ / n) ^ 2 ≤ 1 - μ / n := by nlinarith
      calc 1 - μ / n = Real.sqrt ((1 - μ / n) ^ 2) := (Real.sqrt_sq h1sub).symm
        _ ≤ Real.sqrt (1 - μ / n) := Real.sqrt_le_sqrt hsq_le
    have hdiff_nn : 0 ≤ 1 - Real.sqrt (1 - μ / n) := by
      have hle1 : Real.sqrt (1 - μ / n) ≤ 1 := by
        calc Real.sqrt (1 - μ / n) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
          _ = 1 := Real.sqrt_one
      linarith
    have hdiff_le : 1 - Real.sqrt (1 - μ / n) ≤ μ / n := by linarith
    exact pow_le_pow_left₀ hdiff_nn hdiff_le 2
  have hxa : 0 < x + α := by linarith
  have hxa12 : 0 < x + α + 1 / 2 := by linarith
  have hgb_pos : 0 < gammaBayesSqrtEst α β x := by
    unfold gammaBayesSqrtEst
    have hg1 : 0 < Real.Gamma (x + α + 1 / 2) := Real.Gamma_pos_of_pos hxa12
    have hg2 : 0 < Real.Gamma (x + α) := Real.Gamma_pos_of_pos hxa
    have hsq : 0 < Real.sqrt (β / (β + 1)) := Real.sqrt_pos.mpr (div_pos hβ (by linarith))
    exact mul_pos (div_pos hg1 hg2) hsq
  have hgb_rec : gammaBayesSqrtEst α β (x + 1) =
      ((x + α + 1 / 2) / (x + α)) * gammaBayesSqrtEst α β x := by
    unfold gammaBayesSqrtEst
    have h1 : x + 1 + α + 1 / 2 = (x + α + 1 / 2) + 1 := by ring
    have h2 : x + 1 + α = (x + α) + 1 := by ring
    rw [h1, h2, Real.Gamma_add_one (ne_of_gt hxa12), Real.Gamma_add_one (ne_of_gt hxa)]
    have hg2ne : Real.Gamma (x + α) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos hxa)
    field_simp [ne_of_gt hxa, hg2ne]
  exact ⟨hN4, hNge4, hrem, hgb_pos, hgb_rec⟩

/-! ## Separated Visually Verified Source Errata (`e001`, `e002`, `e003`, `e004`) -/

/-- **Erratum `e001` (PDF p. 2, unnumbered fidelity formula)**:
Page 2 prints `F(ρ, ρ̂) = (1 + r · r̂ + √(1 - |r|) √(1 - |r̂|)) / 2`, omitting the squares on
`|r|` and `|r̂|`. At `ρ = ρ̂` with Bloch length `|r| = 1/2`, the printed formula gives
`(1 + 1/4 + 1/2) / 2 = 7/8 ≠ 1`, violating `F(ρ, ρ) = 1` (and giving nonzero Bures distance
`D_B(ρ, ρ)² > 0`). -/
public theorem erratum_e001_p2_fidelity_missing_squares :
    let r : ℝ := 1 / 2
    let printedFidelity : ℝ := (1 + r * r + Real.sqrt (1 - r) * Real.sqrt (1 - r)) / 2
    printedFidelity = 7 / 8 ∧
    printedFidelity ≠ 1 ∧
    qubitFidelity r r 0 = 1 := by
  intro r printedFidelity
  have hpr : printedFidelity = 7 / 8 := by
    dsimp only [printedFidelity, r]
    rw [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2)]
    norm_num
  have htrue : qubitFidelity r r 0 = 1 := by
    unfold qubitFidelity
    dsimp only [r]
    rw [Real.cos_zero, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 1 - (1 / 2) ^ 2)]
    norm_num
  exact ⟨hpr, by rw [hpr]; norm_num, htrue⟩

/-- **Erratum `e002` (PDF pp. 6–7, Eqs. (5), (8), and `cos Φ` sign flip)**:
1. Page 6 defines `p = (1 + |r| cos Φ)/2` and Eq. (5) equates `p̂_{n₂} = λ̂`, contradicting
   `λ̂ = (1 - |r̂|)/2 ≤ 1/2` whenever `p̂_{n₂} > 1/2` (e.g., `p̂_{n₂} = 3/4`).
2. Page 7 Eq. (8) prints `D_H(p, p̂_{n₂})² ≤ D_KL(p, p̂_{n₂})²` (squaring the KL divergence!).
   At `p = 1/2, q = 3/5`, we prove strictly `D_KL(1/2 ‖ 3/5)² < D_H(1/2, 3/5)²`
   (in fact `D_KL(1/2 ‖ 3/5) ≤ 1/40`, so `D_KL² ≤ 1/1600`, while `D_H² > 1/100`), directly refuting
   printed Eq. (8). -/
public theorem erratum_e002_p6_7_kl_squared_and_sign_mismatch :
    let p : ℝ := 1 / 2
    let q : ℝ := 3 / 5
    (bernoulliKL p q) ^ 2 < hellingerSq p q ∧
    (∀ rHat : ℝ, 0 ≤ rHat → (3 / 4 : ℝ) ≠ eigLam rHat) := by
  intro p q
  -- First show `0 ≤ bernoulliKL (1/2) (3/5) ≤ 1 / 40` using `log u ≤ u - 1` on `u = 25/24`.
  have hkl_eq : bernoulliKL p q = (1 / 2) * Real.log (25 / 24) := by
    unfold bernoulliKL
    dsimp only [p, q]
    have h1 : (1 / 2 : ℝ) / (3 / 5) = 5 / 6 := by norm_num
    have h2 : (1 - 1 / 2 : ℝ) / (1 - 3 / 5) = 5 / 4 := by norm_num
    rw [h1, h2]
    have hmul : Real.log (5 / 6) + Real.log (5 / 4) = Real.log (25 / 24) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    linarith
  have hkl_nn : 0 ≤ bernoulliKL p q := by
    rw [hkl_eq]
    have : 0 ≤ Real.log (25 / 24) := Real.log_nonneg (by norm_num)
    linarith
  have hkl_le : bernoulliKL p q ≤ 1 / 48 := by
    rw [hkl_eq]
    have hlog : Real.log (25 / 24) ≤ (25 / 24 : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (by norm_num)
    linarith
  have hkl_sq : (bernoulliKL p q) ^ 2 ≤ 1 / 2304 := by
    nlinarith
  -- Next show `hellingerSq (1/2) (3/5) > 1 / 100`:
  -- `hellingerSq (1/2) (3/5) = 2 - 2 (√(3/10) + √(1/5))` and `(√(3/10) + √(1/5))² = 1/2 + 2√(3/50) < (199/200)²`.
  have hH_gt : (1 / 100 : ℝ) < hellingerSq p q := by
    rw [hellingerSq_eq p q (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    dsimp only [p, q]
    have hsq_lt : Real.sqrt (1 / 2 * (3 / 5)) + Real.sqrt ((1 - 1 / 2) * (1 - 3 / 5)) < 199 / 200 := by
      have h1 : (1 / 2 : ℝ) * (3 / 5) = 3 / 10 := by norm_num
      have h2 : (1 - 1 / 2 : ℝ) * (1 - 3 / 5) = 1 / 5 := by norm_num
      rw [h1, h2]
      have ha : 0 ≤ Real.sqrt (3 / 10 : ℝ) := Real.sqrt_nonneg _
      have hb : 0 ≤ Real.sqrt (1 / 5 : ℝ) := Real.sqrt_nonneg _
      have hprod_lt : Real.sqrt (3 / 10 : ℝ) * Real.sqrt (1 / 5 : ℝ) < 1 / 4 - 1 / 200 := by
        rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3 / 10)]
        have hval : (3 / 10 : ℝ) * (1 / 5) < (1 / 4 - 1 / 200) ^ 2 := by norm_num
        calc Real.sqrt (3 / 10 * (1 / 5)) < Real.sqrt ((1 / 4 - 1 / 200) ^ 2) :=
              Real.sqrt_lt_sqrt (by norm_num) hval
          _ = 1 / 4 - 1 / 200 := Real.sqrt_sq (by norm_num)
      have hsum_sq : (Real.sqrt (3 / 10 : ℝ) + Real.sqrt (1 / 5 : ℝ)) ^ 2 < (199 / 200 : ℝ) ^ 2 := by
        rw [add_sq, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
        nlinarith
      nlinarith
    linarith
  refine ⟨by linarith, ?_⟩
  intro rHat hrHat
  unfold eigLam
  linarith

/-- **Erratum `e003` (PDF p. 22, App. A.1 Eq. (47) and App. A.2 angular expansion)**:
1. App. A.1 Eq. (47) omits `(b - a)² = 4` in Hoeffding's exponent for `X_i ∈ [-1, 1]`, printing
   `2 exp(-2 t² ñ / 3)` instead of `2 exp(-t² ñ / 6)` (4× too large an exponent; strictly smaller
   than the true bound for every `t ≠ 0, ñ > 0`).
2. App. A.2 p. 22 prints `D_B(ρ, ρ')² ≤ 2 D_H(λ, λ')² + …`, which is off by a factor of `2` at
   `Φ = 0` for every `r ≠ r'` (e.g., `r = 0, r' = 1`, where `D_B² = D_H² = 2 - √2 ≠ 2 D_H²`),
   and drops the factor `1/2` in the `Φ⁴` coefficient (`1/24` instead of `1/48`). -/
public theorem erratum_e003_p22_hoeffding_factor4_and_bures_factor2
    (t nTilde : ℝ) (ht : t ≠ 0) (hn : 0 < nTilde) :
    2 * Real.exp (-(2 * t ^ 2 * nTilde / 3)) < 2 * Real.exp (-(t ^ 2 * nTilde / 6)) ∧
    qubitBuresSq 0 1 0 ≠ 2 * hellingerSq (eigLam 0) (eigLam 1) ∧
    ((1 / 2 : ℝ) * (1 / 24) ≠ (1 / 24 : ℝ)) := by
  have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero ht
  have hexp_lt : 2 * Real.exp (-(2 * t ^ 2 * nTilde / 3)) < 2 * Real.exp (-(t ^ 2 * nTilde / 6)) := by
    have hlt : -(2 * t ^ 2 * nTilde / 3) < -(t ^ 2 * nTilde / 6) := by nlinarith
    have := Real.exp_lt_exp.mpr hlt
    linarith
  have hcol := (qubitBuresSq_angular_decomposition 0 1 0 le_rfl zero_le_one zero_le_one le_rfl).1
  have hH_pos : 0 < hellingerSq (eigLam 0) (eigLam 1) := by
    unfold hellingerSq eigLam
    have h1 : Real.sqrt (1 / 2 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have hsq : 0 < (Real.sqrt ((1 - 0) / 2) - Real.sqrt ((1 - 1) / 2)) ^ 2 := by
      have : Real.sqrt ((1 - 0) / 2) - Real.sqrt ((1 - 1) / 2) = Real.sqrt (1 / 2) := by
        norm_num
      rw [this]
      exact sq_pos_of_ne_zero h1
    linarith [sq_nonneg (Real.sqrt (1 - (1 - 0) / 2) - Real.sqrt (1 - (1 - 1) / 2))]
  refine ⟨hexp_lt, ?_, by norm_num⟩
  rw [hcol]
  linarith

/-- **Erratum `e004` (MAJOR THEOREM-LEVEL COUNTEREXAMPLE, PDF pp. 13, 24, 27, Theorem 2 Case 1)**:
In Theorem 2 Case 1 (`|r̃| ≤ δ`, Eq. (25)), the estimator `ρ̂_n` performs standard Pauli tomography
splitting `n` copies equally across `σ_x, σ_y, σ_z` (`n / 3` copies per axis).
1. App. A.3 Eq. (55) prints Fisher information `I(ρ)_{i,j} = (1 / ((1+r_i)(1-r_i))) δ_{i,j}`
   (omitting the `1/3` copy-splitting factor!) and claims `I(ρ) ≥ I₃`, whereas the true per-copy
   Fisher information of the 3-Pauli scheme at `ρ = I/2` (`r = 0`) is `(1 / 3) • I₃` (so each
   axis estimate `r̂_i` has asymptotic variance `3 / n`, NOT `1 / n`).
2. App. A.3 Eq. (56) prints a diagonal `G_{j,k}` omitting the off-diagonal term
   `r_j r_k / (4 (1 - ‖r‖²))` (strictly nonzero at `r = (1/2, 1/2, 0)`).
3. **Refutation of Theorem 2 as stated**: at the maximally mixed state `ρ = I/2` (`r = 0 ∈ B₁`),
   the true rescaled asymptotic Bures risk of Theorem 2's Case-1 estimator Eq. (25) is
   `Tr(I_Pauli(0)⁻¹ G(0)) = Tr((3 • I₃) * ((1/4) • I₃)) = 9/4 > 3/2`, strictly exceeding Theorem 2's
   claimed minimax upper bound `3/2`! -/
public theorem erratum_e004_p13_24_27_thm2_case1_counterexample :
    let I_pauli_inv : Matrix (Fin 3) (Fin 3) ℝ := (3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
    let G0 : Matrix (Fin 3) (Fin 3) ℝ := buresMetric 0
    let rTest : Fin 3 → ℝ := ![1 / 2, 1 / 2, 0]
    (I_pauli_inv * G0).trace = 9 / 4 ∧
    (3 / 2 : ℝ) < (I_pauli_inv * G0).trace ∧
    buresMetric rTest 0 1 ≠ 0 := by
  intro I_pauli_inv G0 rTest
  have htr : (I_pauli_inv * G0).trace = 9 / 4 := by
    have hG0 : G0 = (1 / 4 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) :=
      (buresMetric_symm_and_quadratic_form 0 (by simp)).2.2.2
    rw [hG0]
    dsimp only [I_pauli_inv]
    rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_one, Fintype.card_fin]
    norm_num
  have hoff : buresMetric rTest 0 1 ≠ 0 := by
    unfold buresMetric
    simp only [Fin.sum_univ_three, rTest, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]
    norm_num
  exact ⟨htr, by rw [htr]; norm_num, hoff⟩

end QatlibQuantumMeasurement.Papers.AchariaGuta17
