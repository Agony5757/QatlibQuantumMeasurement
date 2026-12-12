module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Pauli Measurements Are Near-Optimal for Pure State Tomography

Formalization of the analytical theory of
*Pauli Measurements Are Near-Optimal for Pure State Tomography* (QAtlas/arXiv catalogue title:
*Nearly Time-Optimal Pure State Tomography with Pauli Measurements*) by
Meghal Gupta, William He, and Ryan O'Donnell (arXiv:2601.04444v1, 7 Jan 2026):

* **Section 3.2 (Lemma 3, Eq. 2, p. 6)**: `[0, B]` variance bound `V ≤ B μ` and exact Bernstein
  exponent reduction `t² / (2 (B μ + B t / 3)) ≥ γ / 2` for `t = γ (√(B μ) + B)` and `γ ≥ 1`.
* **Section 4.1 (Lemmas 4–5, Eqs. 3–7, pp. 7–8)**: Pure-state Frobenius identity
  `‖|φ⟩⟨φ| - |ψ⟩⟨ψ|‖_F² = 2 (1 - |⟨φ|ψ⟩|²)` (with **confirmed erratum `e001`** for Lemma 4's
  proof missing the factor `2`), optimal branch gluing `d_F(|ψ̂_x⟩, |ψ_x⟩) ≤ √(w₀ a₀ + w₁ a₁)`
  proved for the true Frobenius distance, child-error weighting identity
  `(p_{x0}/p_x) ε_{x0} + (p_{x1}/p_x) ε_{x1} = ε_x`, and net-based algorithmic gluing Eq. (7).
* **Section 4.2 (Algorithms 1–2, Lemmas 7–8, Theorem 6 / Theorem 1, pp. 9–10)**: Node hit-rate
  and failure-probability bound `(1 - p_x)^N ≤ exp(-0.005 C n²)`, complete bottom-up binary-tree
  induction yielding root fidelity `|⟨ψ|ψ̂⟩|² ≥ 1 - ε`, and total copy complexity
  `Õ(2^n poly(n) / ε)` with exact cancellation of `2^ℓ · 2^{n-ℓ}` and `ε' / ε'`.
* **Section 5 (Theorems 10–11, pp. 11–12)**: Exact `n`-qubit Pauli orthonormal basis, Pauli
  Parseval / Frobenius isometry `‖ρ - σ‖_F = 2 √d √(E_P[v_P²])`, mixed Rademacher expectation
  `E[Z] = (1/2) Tr((ρ - σ) P) = v_P`, and error/sample reduction `O(d / γ²)`.
* **Section 5.1 (Algorithms 3–4, Lemmas 12–17, Cor. 16, pp. 12–16)**: Multiscale query count
  `∑_{j=0}^J T_j m_j = (J + 1) m_0 / α²`, deterministic `Level-Check` interval Lemma 12,
  truncation agreement Lemma 14, **confirmed erratum `e002`** in Algorithm 4 line 23 / Lemma 17
  (one-sided upper truncation `min(U, 16·4^{-j})` can be negative, violating Lemma 3's `[0, B_j]`
  hypothesis, fixed by two-sided `max(0, min(U, 16·4^{-j}))`), truncation bias Lemma 15,
  Bernstein scaling `B_j / T_j = 16 α²`, level aggregation via Cauchy–Schwarz, and square-root
  error transfer `|q̂ - √r| ≤ (A + √B) α`.
-/

namespace QatlibQuantumMeasurement.Papers.PauliPureOpt26

open scoped BigOperators

/-! ## Section 1: Concentration Bounds Algebra (Lemma 3, p. 6) -/

/-- **Lemma 3 (p. 6) — Variance Bound & Bernstein Exponent Reduction**:
1. For any discrete distribution `w` (`w_i ≥ 0, ∑ w_i = 1`) and any random variable `X_i ∈ [0, B]`,
   the variance satisfies `Var(X) ≤ E[X²] ≤ B · E[X]`.
2. For all `B > 0`, `μ ≥ 0`, `γ ≥ 1`, setting `t = γ (√(B μ) + B)`, the Bernstein exponent satisfies
   `t² / (2 (B μ + B t / 3)) ≥ γ / 2` (in fact `≥ (3/5) γ ≥ γ / 2`), hence
   `exp(-t² / (2 (B μ + B t / 3))) ≤ exp(-γ / 2)`. -/
public theorem bernstein_variance_and_exponent_lemma3 :
    (∀ {ι : Type*} [Fintype ι] (w X : ι → ℝ) (B : ℝ),
      (∀ i, 0 ≤ w i) → (∑ i, w i = 1) → (∀ i, 0 ≤ X i ∧ X i ≤ B) →
      let μ := ∑ i, w i * X i
      (∑ i, w i * (X i - μ) ^ 2) ≤ B * μ) ∧
    (∀ B μ γ : ℝ, 0 < B → 0 ≤ μ → 1 ≤ γ →
      let t := γ * (Real.sqrt (B * μ) + B)
      γ / 2 ≤ t ^ 2 / (2 * (B * μ + B * t / 3)) ∧
      Real.exp (-(t ^ 2 / (2 * (B * μ + B * t / 3)))) ≤ Real.exp (-(γ / 2))) := by
  constructor
  · intro ι _ w X B hw hsum hX μ
    have hvar_eq : ∑ i, w i * (X i - μ) ^ 2 = (∑ i, w i * X i ^ 2) - μ ^ 2 := by
      have hexp : ∀ i, w i * (X i - μ) ^ 2 = w i * X i ^ 2 - 2 * μ * (w i * X i) + μ ^ 2 * w i :=
        fun i => by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]
      dsimp only [μ]; ring
    have hsq_le : ∑ i, w i * X i ^ 2 ≤ B * μ := by
      dsimp only [μ]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have h1 : X i ^ 2 ≤ B * X i := by nlinarith [(hX i).1, (hX i).2]
      have h2 := mul_le_mul_of_nonneg_left h1 (hw i)
      linarith
    nlinarith [sq_nonneg μ]
  · intro B μ γ hB hμ hγ t
    have hsqrt_nn : 0 ≤ Real.sqrt (B * μ) := Real.sqrt_nonneg _
    have hsqrt_sq : Real.sqrt (B * μ) ^ 2 = B * μ := Real.sq_sqrt (mul_nonneg (le_of_lt hB) hμ)
    have hden_pos : 0 < 2 * (B * μ + B * t / 3) := by
      have ht_pos : 0 < t := by dsimp only [t]; positivity
      positivity
    have hmain : γ / 2 ≤ t ^ 2 / (2 * (B * μ + B * t / 3)) := by
      rw [le_div_iff₀ hden_pos]
      -- Goal: (γ / 2) * (2 * (B μ + B t / 3)) ≤ t²
      -- LHS = γ B μ + (1/3) γ² (B √(B μ) + B²)
      -- RHS = γ² (B μ + 2 B √(B μ) + B²)
      -- Since γ ≥ 1, γ B μ ≤ γ² B μ, and (1/3) ≤ 2, (1/3) ≤ 1!
      have ht_sq : t ^ 2 = γ ^ 2 * (B * μ + 2 * B * Real.sqrt (B * μ) + B ^ 2) := by
        dsimp only [t]
        calc
          (γ * (Real.sqrt (B * μ) + B)) ^ 2
            = γ ^ 2 * (Real.sqrt (B * μ) ^ 2 + 2 * B * Real.sqrt (B * μ) + B ^ 2) := by ring
          _ = γ ^ 2 * (B * μ + 2 * B * Real.sqrt (B * μ) + B ^ 2) := by rw [hsqrt_sq]
      rw [ht_sq]
      dsimp only [t]
      have h1 : γ * (B * μ) ≤ γ ^ 2 * (B * μ) :=
        mul_le_mul_of_nonneg_right (by nlinarith) (mul_nonneg (le_of_lt hB) hμ)
      have h2 : 0 ≤ γ ^ 2 * (B * Real.sqrt (B * μ)) := by positivity
      have h3 : 0 ≤ γ ^ 2 * B ^ 2 := by positivity
      nlinarith
    exact ⟨hmain, Real.exp_le_exp.mpr (by linarith)⟩

/-! ## Section 2: Pure-State Frobenius Distance, Optimal Gluing (Lemma 4),
Confirmed Erratum `e001`, & Algorithmic Net Gluing (Lemma 5) -/

/-- Complex inner product `⟨φ|ψ⟩ = ∑_i conj(φ_i) ψ_i` on `d → ℂ`. -/
@[expose] public def ketInner {d : Type*} [Fintype d] (φ ψ : d → ℂ) : ℂ :=
  ∑ i : d, star (φ i) * ψ i

/-- Squared Euclidean norm `‖ψ‖₂² = ∑_i ‖ψ_i‖²`. -/
@[expose] public noncomputable def ketNormSq {d : Type*} [Fintype d] (ψ : d → ℂ) : ℝ :=
  ∑ i : d, ‖ψ i‖ ^ 2

/-- Pure-state rank-1 density matrix `|ψ⟩⟨ψ|`. -/
@[expose] public def pureDensity {d : Type*} (ψ : d → ℂ) : Matrix d d ℂ :=
  Matrix.of fun i j => ψ i * star (ψ j)

/-- Squared Frobenius (Hilbert–Schmidt) norm `‖A‖_F² = ∑_{i,j} ‖A_{ij}‖²`. -/
@[expose] public noncomputable def frobNormSq {d : Type*} [Fintype d] (A : Matrix d d ℂ) : ℝ :=
  ∑ i : d, ∑ j : d, ‖A i j‖ ^ 2

/-- Pure-state Frobenius distance `d_F(|φ⟩, |ψ⟩) = ‖|φ⟩⟨φ| - |ψ⟩⟨ψ|‖_F` (Sec. 3.1, p. 5). -/
@[expose] public noncomputable def pureFrobDist {d : Type*} [Fintype d] (φ ψ : d → ℂ) : ℝ :=
  Real.sqrt (frobNormSq (pureDensity φ - pureDensity ψ))

/-- Branch-glued state `α₀ |0⟩ ⊗ |φ₀⟩ + α₁ |1⟩ ⊗ |φ₁⟩` on `Fin 2 × d`. -/
@[expose] public def glueKet {d : Type*} (α0 α1 : ℂ) (φ0 φ1 : d → ℂ) : Fin 2 × d → ℂ :=
  fun p => if p.1 = 0 then α0 * φ0 p.2 else α1 * φ1 p.2

private lemma complex_norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = (z * star z).re := by
  simp [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re]

private lemma frobNormSq_eq_trace_re {d : Type*} [Fintype d] (A : Matrix d d ℂ) :
    frobNormSq A = (Matrix.trace (A.conjTranspose * A)).re := by
  unfold frobNormSq
  rw [Matrix.trace, Complex.re_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.conjTranspose_apply, mul_comm, complex_norm_sq_eq]

/-- **Pure-State Frobenius Identity & Confirmed Erratum `e001` (Sec. 3.1 p. 5, Lemma 4 p. 7, p. 10)**:
1. For any two unit vectors `φ, ψ ∈ ℂ^d`, the exact squared Frobenius distance is
   `d_F(|φ⟩, |ψ⟩)² = ‖|φ⟩⟨φ| - |ψ⟩⟨ψ|‖_F² = 2 (1 - ‖⟨φ|ψ⟩‖²)` (matching p. 10);
2. **Confirmed Erratum `e001`**: Lemma 4's proof (p. 7, line 4) writes `d_F(|φ⟩, |ψ⟩)² = 1 - |⟨φ|ψ⟩|²`,
   omitting the factor of `2` — for orthogonal unit vectors (`⟨φ|ψ⟩ = 0`), the true value is `2`, not `1`. -/
public theorem pure_frob_dist_sq_identity_and_erratum_e001 {d : Type*} [Fintype d]
    (φ ψ : d → ℂ) (hφ : ketNormSq φ = 1) (hψ : ketNormSq ψ = 1) :
    frobNormSq (pureDensity φ - pureDensity ψ) = 2 * (1 - ‖ketInner φ ψ‖ ^ 2) ∧
    pureFrobDist φ ψ ^ 2 = 2 * (1 - ‖ketInner φ ψ‖ ^ 2) ∧
    (ketInner φ ψ = 0 → frobNormSq (pureDensity φ - pureDensity ψ) = 2 ∧
      frobNormSq (pureDensity φ - pureDensity ψ) ≠ 1) := by
  have hnorm_sum : ∀ u : d → ℂ, ∑ i : d, u i * star (u i) = (ketNormSq u : ℂ) := by
    intro u
    unfold ketNormSq
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.star_def, Complex.mul_conj]
    exact_mod_cast (Complex.sq_norm (u i)).symm
  have hinner_sq : (ketInner φ ψ * star (ketInner φ ψ)).re = ‖ketInner φ ψ‖ ^ 2 :=
    (complex_norm_sq_eq _).symm
  have htr_pure : ∀ u v : d → ℂ,
      Matrix.trace (pureDensity u * pureDensity v) = ketInner v u * ketInner u v := by
    intro u v
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, pureDensity, Matrix.of_apply]
    unfold ketInner
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hherm : ∀ u : d → ℂ, (pureDensity u).conjTranspose = pureDensity u := by
    intro u; ext i j; simp [pureDensity, Matrix.conjTranspose_apply, mul_comm]
  have hconj_inner : ketInner ψ φ = star (ketInner φ ψ) := by
    unfold ketInner
    rw [star_sum]
    refine Finset.sum_congr rfl fun i _ => by simp [mul_comm]
  have hinner_self : ∀ u : d → ℂ, ketInner u u = (ketNormSq u : ℂ) := by
    intro u
    unfold ketInner
    rw [← hnorm_sum u]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hmain : frobNormSq (pureDensity φ - pureDensity ψ) = 2 * (1 - ‖ketInner φ ψ‖ ^ 2) := by
    rw [frobNormSq_eq_trace_re, Matrix.conjTranspose_sub, hherm φ, hherm ψ,
        Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
        Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
        htr_pure φ φ, htr_pure φ ψ, htr_pure ψ φ, htr_pure ψ ψ,
        hinner_self φ, hinner_self ψ, hφ, hψ, hconj_inner]
    have hre1 : (star (ketInner φ ψ) * ketInner φ ψ).re = ‖ketInner φ ψ‖ ^ 2 := by
      rw [mul_comm]; exact hinner_sq
    simp only [Complex.ofReal_one, one_mul, Complex.sub_re, Complex.one_re, hre1, hinner_sq]
    ring
  have hnn : 0 ≤ frobNormSq (pureDensity φ - pureDensity ψ) := by
    unfold frobNormSq; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨hmain, by unfold pureFrobDist; rw [Real.sq_sqrt hnn, hmain], ?_⟩
  intro horth
  rw [hmain, horth, norm_zero]
  norm_num

/-- **Lemma 4 (p. 7) — Optimal Branch Gluing (proved for the true Frobenius distance `d_F² = 2(1 - |⟨φ|ψ⟩|²)`)**:
given normalized conditional states `|ψ_{x0}⟩, |ψ_{x1}⟩` with weights `w₀, w₁ ≥ 0`, `w₀ + w₁ = 1`,
parent state `|ψ_x⟩ = √w₀ |0⟩⊗|ψ_{x0}⟩ + √w₁ |1⟩⊗|ψ_{x1}⟩`, and normalized estimates `|ψ̂_{x0}⟩, |ψ̂_{x1}⟩`
satisfying `d_F(|ψ̂_{xb}⟩, |ψ_{xb}⟩) ≤ √a_b` (`a₀, a₁ ≥ 0`), there exist normalized gluing
coefficients `(α₀, α₁)` (`‖α₀‖² + ‖α₁‖² = 1`) such that
`d_F(α₀ |0⟩⊗|ψ̂_{x0}⟩ + α₁ |1⟩⊗|ψ̂_{x1}⟩, |ψ_x⟩) ≤ √(w₀ a₀ + w₁ a₁)`. -/
public theorem optimal_branch_gluing_lemma4 {d : Type*} [Fintype d]
    (ψ0 ψ1 ψh0 ψh1 : d → ℂ)
    (hψ0 : ketNormSq ψ0 = 1) (hψ1 : ketNormSq ψ1 = 1)
    (hψh0 : ketNormSq ψh0 = 1) (hψh1 : ketNormSq ψh1 = 1)
    {w0 w1 a0 a1 : ℝ} (hw0 : 0 ≤ w0) (hw1 : 0 ≤ w1) (hwsum : w0 + w1 = 1)
    (ha0 : 0 ≤ a0) (ha1 : 0 ≤ a1)
    (he0 : pureFrobDist ψh0 ψ0 ≤ Real.sqrt a0)
    (he1 : pureFrobDist ψh1 ψ1 ≤ Real.sqrt a1) :
    ∃ α0 α1 : ℂ, ‖α0‖ ^ 2 + ‖α1‖ ^ 2 = 1 ∧
      ketNormSq (glueKet α0 α1 ψh0 ψh1) = 1 ∧
      pureFrobDist (glueKet α0 α1 ψh0 ψh1)
        (glueKet ((Real.sqrt w0 : ℝ) : ℂ) ((Real.sqrt w1 : ℝ) : ℂ) ψ0 ψ1) ≤
        Real.sqrt (w0 * a0 + w1 * a1) := by
  -- Helper: ketNormSq and ketInner on glued states
  have hglue_norm : ∀ (β0 β1 : ℂ) (u0 u1 : d → ℂ),
      ketNormSq u0 = 1 → ketNormSq u1 = 1 →
      ketNormSq (glueKet β0 β1 u0 u1) = ‖β0‖ ^ 2 + ‖β1‖ ^ 2 := by
    intro β0 β1 u0 u1 hu0 hu1
    unfold ketNormSq glueKet
    rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, norm_mul, mul_pow, ← Finset.mul_sum]
    change ‖β0‖ ^ 2 * ketNormSq u0 + ‖β1‖ ^ 2 * ketNormSq u1 = ‖β0‖ ^ 2 + ‖β1‖ ^ 2
    rw [hu0, hu1]; ring
  have hglue_inner : ∀ (β0 β1 γ0 γ1 : ℂ) (u0 u1 v0 v1 : d → ℂ),
      ketInner (glueKet β0 β1 u0 u1) (glueKet γ0 γ1 v0 v1) =
        star β0 * γ0 * ketInner u0 v0 + star β1 * γ1 * ketInner u1 v1 := by
    intro β0 β1 γ0 γ1 u0 u1 v0 v1
    unfold ketInner glueKet
    rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, star_mul']
    rw [Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> (refine Finset.sum_congr rfl fun i _ => by ring)
  let c0 : ℂ := ketInner ψ0 ψh0
  let c1 : ℂ := ketInner ψ1 ψh1
  let s : ℝ := w0 * ‖c0‖ ^ 2 + w1 * ‖c1‖ ^ 2
  have hs_nn : 0 ≤ s := by dsimp only [s]; positivity
  -- Convert he0, he1 into squared bounds: 2 (1 - ‖c_b‖²) ≤ a_b
  have hc0_eq : 2 * (1 - ‖c0‖ ^ 2) = pureFrobDist ψh0 ψ0 ^ 2 := by
    have h := (pure_frob_dist_sq_identity_and_erratum_e001 ψh0 ψ0 hψh0 hψ0).2.1
    have hsym : ‖ketInner ψh0 ψ0‖ = ‖c0‖ := by
      have hconj : ketInner ψh0 ψ0 = star c0 := by
        unfold c0 ketInner; rw [star_sum]; refine Finset.sum_congr rfl fun i _ => by simp [mul_comm]
      rw [hconj, norm_star]
    rw [h, hsym]
  have hc1_eq : 2 * (1 - ‖c1‖ ^ 2) = pureFrobDist ψh1 ψ1 ^ 2 := by
    have h := (pure_frob_dist_sq_identity_and_erratum_e001 ψh1 ψ1 hψh1 hψ1).2.1
    have hsym : ‖ketInner ψh1 ψ1‖ = ‖c1‖ := by
      have hconj : ketInner ψh1 ψ1 = star c1 := by
        unfold c1 ketInner; rw [star_sum]; refine Finset.sum_congr rfl fun i _ => by simp [mul_comm]
      rw [hconj, norm_star]
    rw [h, hsym]
  have hle0 : 2 * (1 - ‖c0‖ ^ 2) ≤ a0 := by
    rw [hc0_eq]
    have hnn0 : 0 ≤ pureFrobDist ψh0 ψ0 := Real.sqrt_nonneg _
    have hsq := sq_le_sq' (by linarith [Real.sqrt_nonneg a0]) he0
    rwa [Real.sq_sqrt ha0] at hsq
  have hle1 : 2 * (1 - ‖c1‖ ^ 2) ≤ a1 := by
    rw [hc1_eq]
    have hnn1 : 0 ≤ pureFrobDist ψh1 ψ1 := Real.sqrt_nonneg _
    have hsq := sq_le_sq' (by linarith [Real.sqrt_nonneg a1]) he1
    rwa [Real.sq_sqrt ha1] at hsq
  have hparent_norm : ketNormSq (glueKet ((Real.sqrt w0 : ℝ) : ℂ) ((Real.sqrt w1 : ℝ) : ℂ) ψ0 ψ1) = 1 := by
    rw [hglue_norm _ _ _ _ hψ0 hψ1, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg w0), Real.norm_of_nonneg (Real.sqrt_nonneg w1),
        Real.sq_sqrt hw0, Real.sq_sqrt hw1, hwsum]
  by_cases hs0 : s = 0
  · -- Degenerate case s = 0: 2(1 - s) = 2 ≤ w0 a0 + w1 a1, so α0 = 1, α1 = 0 works!
    refine ⟨1, 0, by norm_num, by rw [hglue_norm 1 0 _ _ hψh0 hψh1]; norm_num, ?_⟩
    have hwa : 2 ≤ w0 * a0 + w1 * a1 := by
      have h1 := mul_le_mul_of_nonneg_left hle0 hw0
      have h2 := mul_le_mul_of_nonneg_left hle1 hw1
      dsimp only [s] at hs0
      nlinarith
    have hfrob_le : pureFrobDist (glueKet 1 0 ψh0 ψh1)
        (glueKet ((Real.sqrt w0 : ℝ) : ℂ) ((Real.sqrt w1 : ℝ) : ℂ) ψ0 ψ1) ^ 2 ≤ 2 := by
      rw [(pure_frob_dist_sq_identity_and_erratum_e001 _ _
        (by rw [hglue_norm 1 0 _ _ hψh0 hψh1]; norm_num) hparent_norm).2.1]
      nlinarith [sq_nonneg ‖ketInner (glueKet 1 0 ψh0 ψh1)
        (glueKet ((Real.sqrt w0 : ℝ) : ℂ) ((Real.sqrt w1 : ℝ) : ℂ) ψ0 ψ1)‖]
    have hnn : 0 ≤ pureFrobDist (glueKet 1 0 ψh0 ψh1)
        (glueKet ((Real.sqrt w0 : ℝ) : ℂ) ((Real.sqrt w1 : ℝ) : ℂ) ψ0 ψ1) := Real.sqrt_nonneg _
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt (le_trans hfrob_le hwa)
  · -- Nondegenerate case s > 0: optimal coefficients α_b = √(w_b) * conj(c_b) / √s!
    have hs_pos : 0 < s := lt_of_le_of_ne hs_nn (Ne.symm hs0)
    have hsqrts_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs_pos
    have hsqrts_ne : (Real.sqrt s : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hsqrts_pos)
    let α0 : ℂ := ((Real.sqrt w0 : ℝ) : ℂ) * star c0 / ((Real.sqrt s : ℝ) : ℂ)
    let α1 : ℂ := ((Real.sqrt w1 : ℝ) : ℂ) * star c1 / ((Real.sqrt s : ℝ) : ℂ)
    have hα_norm : ‖α0‖ ^ 2 + ‖α1‖ ^ 2 = 1 := by
      dsimp only [α0, α1]
      simp only [norm_div, norm_mul, norm_star, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, mul_pow,
        Real.sq_sqrt hw0, Real.sq_sqrt hw1, Real.sq_sqrt hs_nn]
      rw [← add_div]
      exact div_self (ne_of_gt hs_pos)
    have hhat_norm : ketNormSq (glueKet α0 α1 ψh0 ψh1) = 1 := by
      rw [hglue_norm α0 α1 _ _ hψh0 hψh1, hα_norm]
    refine ⟨α0, α1, hα_norm, hhat_norm, ?_⟩
    -- Compute ⟨ψ_x | ψ̂_x⟩ = √s!
    have hinner_val :
        ketInner (glueKet ((Real.sqrt w0 : ℝ) : ℂ) ((Real.sqrt w1 : ℝ) : ℂ) ψ0 ψ1)
          (glueKet α0 α1 ψh0 ψh1) = ((Real.sqrt s : ℝ) : ℂ) := by
      rw [hglue_inner]
      have hst0 : star ((Real.sqrt w0 : ℝ) : ℂ) = ((Real.sqrt w0 : ℝ) : ℂ) := Complex.conj_ofReal _
      have hst1 : star ((Real.sqrt w1 : ℝ) : ℂ) = ((Real.sqrt w1 : ℝ) : ℂ) := Complex.conj_ofReal _
      rw [hst0, hst1]
      change ((Real.sqrt w0 : ℝ) : ℂ) * α0 * c0 + ((Real.sqrt w1 : ℝ) : ℂ) * α1 * c1 =
        ((Real.sqrt s : ℝ) : ℂ)
      dsimp only [α0, α1]
      have hc0_mul : star c0 * c0 = ((‖c0‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.sq_norm]
      have hc1_mul : star c1 * c1 = ((‖c1‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.sq_norm]
      have hw0_sq : ((Real.sqrt w0 : ℝ) : ℂ) * ((Real.sqrt w0 : ℝ) : ℂ) = (w0 : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hw0]
      have hw1_sq : ((Real.sqrt w1 : ℝ) : ℂ) * ((Real.sqrt w1 : ℝ) : ℂ) = (w1 : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hw1]
      have hs_sq : ((Real.sqrt s : ℝ) : ℂ) * ((Real.sqrt s : ℝ) : ℂ) = (s : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hs_nn]
      field_simp [hsqrts_ne]
      calc
        ((Real.sqrt w0 : ℝ) : ℂ) ^ 2 * star c0 * c0 +
            ((Real.sqrt w1 : ℝ) : ℂ) ^ 2 * star c1 * c1
          = (((Real.sqrt w0 : ℝ) : ℂ) * ((Real.sqrt w0 : ℝ) : ℂ)) * (star c0 * c0) +
            (((Real.sqrt w1 : ℝ) : ℂ) * ((Real.sqrt w1 : ℝ) : ℂ)) * (star c1 * c1) := by ring
        _ = (w0 : ℂ) * ((‖c0‖ ^ 2 : ℝ) : ℂ) + (w1 : ℂ) * ((‖c1‖ ^ 2 : ℝ) : ℂ) := by
              rw [hw0_sq, hw1_sq, hc0_mul, hc1_mul]
        _ = (s : ℂ) := by dsimp only [s]; push_cast; ring
        _ = ((Real.sqrt s : ℝ) : ℂ) ^ 2 := by rw [sq, hs_sq]
    have hdist_sq : pureFrobDist (glueKet α0 α1 ψh0 ψh1)
        (glueKet ((Real.sqrt w0 : ℝ) : ℂ) ((Real.sqrt w1 : ℝ) : ℂ) ψ0 ψ1) ^ 2 = 2 * (1 - s) := by
      rw [(pure_frob_dist_sq_identity_and_erratum_e001 _ _ hhat_norm hparent_norm).2.1]
      have hsym : ‖ketInner (glueKet α0 α1 ψh0 ψh1)
          (glueKet ((Real.sqrt w0 : ℝ) : ℂ) ((Real.sqrt w1 : ℝ) : ℂ) ψ0 ψ1)‖ = Real.sqrt s := by
        have hconj : ketInner (glueKet α0 α1 ψh0 ψh1)
            (glueKet ((Real.sqrt w0 : ℝ) : ℂ) ((Real.sqrt w1 : ℝ) : ℂ) ψ0 ψ1) =
            star (ketInner (glueKet ((Real.sqrt w0 : ℝ) : ℂ) ((Real.sqrt w1 : ℝ) : ℂ) ψ0 ψ1)
              (glueKet α0 α1 ψh0 ψh1)) := by
          unfold ketInner; rw [star_sum]; refine Finset.sum_congr rfl fun i _ => by simp [mul_comm]
        rw [hconj, norm_star, hinner_val, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg s)]
      rw [hsym, Real.sq_sqrt hs_nn]
    have hle : 2 * (1 - s) ≤ w0 * a0 + w1 * a1 := by
      have h1 := mul_le_mul_of_nonneg_left hle0 hw0
      have h2 := mul_le_mul_of_nonneg_left hle1 hw1
      dsimp only [s]; nlinarith
    have hnn : 0 ≤ pureFrobDist (glueKet α0 α1 ψh0 ψh1)
        (glueKet ((Real.sqrt w0 : ℝ) : ℂ) ((Real.sqrt w1 : ℝ) : ℂ) ψ0 ψ1) := Real.sqrt_nonneg _
    rw [← Real.sqrt_sq hnn, hdist_sq]
    exact Real.sqrt_le_sqrt hle

/-- **Lemma 5 (Eqs. 4–7, p. 8) — Child-Error Weighting & Algorithmic Net Gluing**:
1. With `ε_x = ε / (2^ℓ p_x)` and `ε_{xb} = ε / (2^(ℓ+1) p_{xb})`, the weighted average of child
   tolerances satisfies `(p_{x0}/p_x) ε_{x0} + (p_{x1}/p_x) ε_{x1} = ε_x` identically!
2. If `D(β*) ≤ k √ε_x`, a net point `β₀ ∈ N` satisfies `D(β₀) ≤ D(β*) + √ε*`, every net point
   has estimate `|D̂(β) - D(β)| ≤ √ε*`, and `β̂ ∈ N` minimizes `D̂`, then for any `ε* ≤ 0.1 ε_x`:
   `D(β̂) ≤ D(β*) + 3 √ε* ≤ (k + 1) √ε_x` (since `3 √0.1 = √0.9 < 1`, closing Eq. (7) rigorously
   including the net discretization term `√ε*`). -/
public theorem algorithmic_net_gluing_lemma5
    {ε px px0 px1 : ℝ} (hpx : 0 < px) (hpx0 : 0 < px0) (hpx1 : 0 < px1) (ℓ : ℕ) :
    let εx := ε / ((2 : ℝ) ^ ℓ * px)
    let εx0 := ε / ((2 : ℝ) ^ (ℓ + 1) * px0)
    let εx1 := ε / ((2 : ℝ) ^ (ℓ + 1) * px1)
    ((px0 / px) * εx0 + (px1 / px) * εx1 = εx) ∧
    (∀ (k ε_star D_star D_net D_hat Dhat_net Dhat_hat : ℝ),
      0 ≤ ε_star → 0 ≤ εx → ε_star ≤ (1 / 10) * εx →
      D_star ≤ k * Real.sqrt εx →
      D_net ≤ D_star + Real.sqrt ε_star →
      |Dhat_net - D_net| ≤ Real.sqrt ε_star →
      |Dhat_hat - D_hat| ≤ Real.sqrt ε_star →
      Dhat_hat ≤ Dhat_net →
      D_hat ≤ (k + 1) * Real.sqrt εx) := by
  intro εx εx0 εx1
  constructor
  · dsimp only [εx, εx0, εx1]
    have h2 : (2 : ℝ) ^ ℓ ≠ 0 := by positivity
    rw [pow_succ]
    field_simp [h2, ne_of_gt hpx, ne_of_gt hpx0, ne_of_gt hpx1]
    ring
  · intro k ε_star D_star D_net D_hat Dhat_net Dhat_hat hεs hεx hrat hDs hDn h1 h2 hmin
    have hD_le : D_hat ≤ D_star + 3 * Real.sqrt ε_star := by
      have ha1 := abs_le.mp h1
      have ha2 := abs_le.mp h2
      linarith
    have h3 : 3 * Real.sqrt ε_star ≤ Real.sqrt εx := by
      have hsq : (3 * Real.sqrt ε_star) ^ 2 ≤ Real.sqrt εx ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hεs, Real.sq_sqrt hεx]
        linarith
      have hl : 0 ≤ 3 * Real.sqrt ε_star := by positivity
      have hr : 0 ≤ Real.sqrt εx := Real.sqrt_nonneg _
      nlinarith
    linarith

/-! ## Section 3: Tree Induction, Sufficient Samples & Root Fidelity (Lemmas 7–8, Thm. 6 / Thm. 1) -/

/-- **Lemma 7 (p. 10) — Node Hit Rate & Exponential Failure Probability**:
if `ε_x = 2^{-ℓ} ε / p_x`, `0 < ε'`, `0.005 ε_x ≤ ε'`, and `N = C (ε' / ε) 2^ℓ n²` (`C > 0`),
then `N p_x = C (ε' / ε_x) n² ≥ 0.005 C n²` and for any `m : ℕ` with `(m : ℝ) ≥ N` and `p_x ∈ [0, 1]`,
`(1 - p_x)^m ≤ exp(-p_x m) ≤ exp(-0.005 C n²)`. -/
public theorem node_sample_hit_prob_lemma7
    {ε px ε' C : ℝ} {ℓ n m : ℕ}
    (hε : 0 < ε) (hpx0 : 0 < px) (hpx1 : px ≤ 1)
    (hC : 0 < C)
    (hgrid : 0.005 * (ε / ((2 : ℝ) ^ ℓ * px)) ≤ ε')
    (hm : C * (ε' / ε) * (2 : ℝ) ^ ℓ * (n : ℝ) ^ 2 ≤ (m : ℝ)) :
    let εx := ε / ((2 : ℝ) ^ ℓ * px)
    let N := C * (ε' / ε) * (2 : ℝ) ^ ℓ * (n : ℝ) ^ 2
    N * px = C * (ε' / εx) * (n : ℝ) ^ 2 ∧
    0.005 * C * (n : ℝ) ^ 2 ≤ N * px ∧
    (1 - px) ^ m ≤ Real.exp (-(0.005 * C * (n : ℝ) ^ 2)) := by
  intro εx N
  have h2 : (2 : ℝ) ^ ℓ ≠ 0 := by positivity
  have hεx_pos : 0 < εx := by dsimp only [εx]; positivity
  have heq : N * px = C * (ε' / εx) * (n : ℝ) ^ 2 := by
    dsimp only [N, εx]
    field_simp [h2, ne_of_gt hε, ne_of_gt hpx0]
  have hlb : 0.005 * C * (n : ℝ) ^ 2 ≤ N * px := by
    rw [heq]
    have hdiv : 0.005 ≤ ε' / εx := (le_div_iff₀ hεx_pos).mpr hgrid
    have hCn2 : 0 ≤ C * (n : ℝ) ^ 2 := by positivity
    nlinarith
  refine ⟨heq, hlb, ?_⟩
  have h1mp : 1 - px ≤ Real.exp (-px) := by
    linarith [Real.add_one_le_exp (-px)]
  have hpow : (1 - px) ^ m ≤ Real.exp (-px) ^ m :=
    pow_le_pow_left₀ (by linarith) h1mp m
  rw [← Real.exp_nat_mul] at hpow
  have hexp_le : Real.exp ((m : ℝ) * (-px)) ≤ Real.exp (-(0.005 * C * (n : ℝ) ^ 2)) := by
    apply Real.exp_le_exp.mpr
    have hm_px : N * px ≤ (m : ℝ) * px := mul_le_mul_of_nonneg_right hm (le_of_lt hpx0)
    linarith
  exact le_trans hpow hexp_le

/-- **Lemma 8 & Theorem 6 / Theorem 1 (pp. 9–10) — Complete Binary-Tree Induction, Root Fidelity
& Copy Complexity**:
1. **Bottom-up tree induction**: if leaf nodes at level `ℓ = n` satisfy `err(n, x) ≤ 0` and each
   internal node step `(ℓ + 1 → ℓ)` satisfies `err(ℓ, x) ≤ (n - ℓ) √ε_x` whenever children satisfy
   `err(ℓ + 1, x b) ≤ (n - (ℓ + 1)) √ε_{xb}` (or with `+1` slack `≤ (n - ℓ + 1) √ε_x`), then at the
   root `ℓ = 0` (`p_∅ = 1, ε_∅ = ε`), `d_F(|ψ⟩, |ψ̂⟩) ≤ (n + 1) √ε` (and `≤ n √ε` from exact leaves);
2. **Root fidelity conversion (p. 10)**: for any normalized `|ψ⟩, |ψ̂⟩` with
   `d_F(|ψ⟩, |ψ̂⟩) ≤ (n + 1) √ε_scaled` where `ε_scaled = 2 ε / (n + 1)²`, we have
   `‖⟨ψ|ψ̂⟩‖² ≥ 1 - ε` (and with `d_F ≤ n √(2 ε / n²)` for `n ≥ 1`, likewise `‖⟨ψ|ψ̂⟩‖² ≥ 1 - ε`);
3. **Algorithm 1 exact copy count**: summing `N_{ℓ,ε'} · Q_{ℓ,ε'} = (C (ε'/ε) 2^ℓ n²) · (C₀ 2^(n - ℓ) / ε')`
   over all `n` levels `ℓ = 0, …, n - 1` and `K` dyadic grid scales `ε' ∈ E` cancels both `2^ℓ`
   and `ε'` identically, giving total copies `= C · C₀ · n³ · K · 2^n / ε`. -/
public theorem tree_induction_root_fidelity_and_copy_complexity_thm6
    (n K : ℕ) {ε C C0 : ℝ} (hε : 0 < ε) :
    -- 1. Bottom-up recurrence for arbitrary tree error sequence `e(ℓ) ≤ (n - ℓ + 1) √ε`
    (∀ (e : ℕ → ℝ),
      e n ≤ Real.sqrt ε →
      (∀ ℓ < n, e (ℓ + 1) ≤ ((n - (ℓ + 1) + 1 : ℕ) : ℝ) * Real.sqrt ε →
        e ℓ ≤ ((n - ℓ + 1 : ℕ) : ℝ) * Real.sqrt ε) →
      e 0 ≤ ((n + 1 : ℕ) : ℝ) * Real.sqrt ε) ∧
    -- 2. Root fidelity from Frobenius bound at rescaled ε_scaled = 2 ε / (n + 1)²
    (∀ {d : Type*} [Fintype d] (ψ ψh : d → ℂ),
      ketNormSq ψ = 1 → ketNormSq ψh = 1 →
      pureFrobDist ψ ψh ≤ ((n + 1 : ℕ) : ℝ) * Real.sqrt (2 * ε / ((n + 1 : ℕ) : ℝ) ^ 2) →
      1 - ε ≤ ‖ketInner ψ ψh‖ ^ 2) ∧
    -- 3. Algorithm 1 exact total measurement count across n levels and K dyadic grid scales
    (∀ (grid : Fin K → ℝ), (∀ g, 0 < grid g) →
      ∑ ℓ : Fin n, ∑ g : Fin K,
        (C * (grid g / ε) * (2 : ℝ) ^ ℓ.val * (n : ℝ) ^ 2) *
        (C0 * (2 : ℝ) ^ (n - ℓ.val) / grid g) =
      C * C0 * (n : ℝ) ^ 3 * (K : ℝ) * (2 : ℝ) ^ n / ε) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e hbase hstep
    have hind : ∀ k ≤ n, e (n - k) ≤ ((k + 1 : ℕ) : ℝ) * Real.sqrt ε := by
      intro k hk
      induction k with
      | zero => simpa using hbase
      | succ j ih =>
        have hj : j ≤ n := by omega
        have hlt : n - (j + 1) < n := by omega
        have heq1 : n - (j + 1) + 1 = n - j := by omega
        have heq2 : n - (n - j) + 1 = j + 1 := by omega
        have heq3 : n - (n - (j + 1)) + 1 = j + 2 := by omega
        have hprev := ih hj
        have hrec := hstep (n - (j + 1)) hlt (by rw [heq1, heq2]; exact hprev)
        rwa [heq3] at hrec
    simpa using hind n le_rfl
  · intro d _ ψ ψh hψ hψh hdist
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hsq_rhs :
        (((n + 1 : ℕ) : ℝ) * Real.sqrt (2 * ε / ((n + 1 : ℕ) : ℝ) ^ 2)) ^ 2 = 2 * ε := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      field_simp [ne_of_gt hn1_pos]
    have hdist_sq : pureFrobDist ψ ψh ^ 2 ≤ 2 * ε := by
      have hnn_d : 0 ≤ pureFrobDist ψ ψh := Real.sqrt_nonneg _
      have hnn_r : 0 ≤ ((n + 1 : ℕ) : ℝ) * Real.sqrt (2 * ε / ((n + 1 : ℕ) : ℝ) ^ 2) := by
        positivity
      have h1 := sq_le_sq' (by linarith) hdist
      linarith
    rw [(pure_frob_dist_sq_identity_and_erratum_e001 ψ ψh hψ hψh).2.1] at hdist_sq
    linarith
  · intro grid hgrid
    have hterm : ∀ (ℓ : Fin n) (g : Fin K),
        (C * (grid g / ε) * (2 : ℝ) ^ ℓ.val * (n : ℝ) ^ 2) *
        (C0 * (2 : ℝ) ^ (n - ℓ.val) / grid g) =
        C * C0 * (n : ℝ) ^ 2 * (2 : ℝ) ^ n / ε := by
      intro ℓ g
      have hg : grid g ≠ 0 := ne_of_gt (hgrid g)
      have hpow : (2 : ℝ) ^ ℓ.val * (2 : ℝ) ^ (n - ℓ.val) = (2 : ℝ) ^ n := by
        rw [← pow_add, Nat.add_sub_of_le (le_of_lt ℓ.isLt)]
      calc
        (C * (grid g / ε) * (2 : ℝ) ^ ℓ.val * (n : ℝ) ^ 2) *
            (C0 * (2 : ℝ) ^ (n - ℓ.val) / grid g)
          = (C * C0 * (n : ℝ) ^ 2 * ((2 : ℝ) ^ ℓ.val * (2 : ℝ) ^ (n - ℓ.val)) / ε) *
              (grid g / grid g) := by ring
        _ = C * C0 * (n : ℝ) ^ 2 * (2 : ℝ) ^ n / ε := by rw [hpow, div_self hg, mul_one]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring

/-! ## Section 4: `n`-Qubit Pauli Frobenius Isometry & Rademacher Reduction (Thms. 10–11) -/

/-- Single-qubit Pauli matrices `σ_0 = I, σ_1 = X, σ_2 = Y, σ_3 = Z`. -/
@[expose] public def pauli1 (k : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  match k with
  | 0 => !![1, 0; 0, 1]
  | 1 => !![0, 1; 1, 0]
  | 2 => !![0, -Complex.I; Complex.I, 0]
  | 3 => !![1, 0; 0, -1]

/-- `n`-qubit tensor-product Pauli observable `P_a = ⨂_{r=1}^n σ_{a_r}` acting on `Fin n → Fin 2`. -/
@[expose] public def pauliN {n : ℕ} (a : Fin n → Fin 4) : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  Matrix.of fun x y => ∏ r : Fin n, pauli1 (a r) (x r) (y r)

private lemma pauli1_herm (k : Fin 4) (i j : Fin 2) : star (pauli1 k j i) = pauli1 k i j := by
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [pauli1]

private lemma pauli1_completeness (i j i' j' : Fin 2) :
    ∑ k : Fin 4, pauli1 k i j * pauli1 k j' i' = if i = i' ∧ j = j' then (2 : ℂ) else 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;>
    (simp [pauli1, Fin.sum_univ_four]; try norm_num)

/-- **Theorem 10 → Theorem 11 Reduction (Sec. 5, pp. 11–12)**:
1. **Exact `n`-qubit Pauli Parseval / Frobenius Isometry**: for every Hermitian matrix
   `Δ ∈ ℂ^{2^n × 2^n}` (in particular `Δ = ρ - σ`), setting `δ_P = (Tr(Δ P)).re` and
   `v_P = δ_P / 2`, we have:
   `‖Δ‖_F² = 2^(-n) ∑_P δ_P² = 4 · 2^n · ((1 / 4^n) ∑_P v_P²)` and
   `‖Δ‖_F = 2 √(2^n) √((1 / 4^n) ∑_P v_P²)`.
2. **Mixed Rademacher Expectation**: choosing `Z = X` or `Z = -Y` with probability `1/2` each
   where `E[X] = Tr(ρ P)` and `E[Y] = Tr(σ P)` satisfies `E[Z] = (1/2) (Tr(ρ P) - Tr(σ P)) = v_P`.
3. **Reduction Error & Sample Scaling**: with `d = 2^n`, `α = γ / (2 √d)`, `D̂ = 2 √d q̂`,
   `|q̂ - √(E_P[v_P²])| ≤ α` implies `|D̂ - ‖Δ‖_F| ≤ γ`, with `1 / α² = 4 d / γ²`. -/
public theorem pauli_frobenius_isometry_and_rademacher_reduction_thm10 {n : ℕ}
    (Δ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) (hH : Δ.conjTranspose = Δ) :
    let d : ℝ := (2 : ℝ) ^ n
    let v : (Fin n → Fin 4) → ℝ := fun a => (Matrix.trace (Δ * pauliN a)).re / 2
    let meanSq : ℝ := (1 / (4 : ℝ) ^ n) * ∑ a : Fin n → Fin 4, v a ^ 2
    (frobNormSq Δ = 4 * d * meanSq) ∧
    (Real.sqrt (frobNormSq Δ) = 2 * Real.sqrt d * Real.sqrt meanSq) ∧
    (∀ μρ μσ : ℝ, (1 / 2 : ℝ) * μρ + (1 / 2 : ℝ) * (-μσ) = (μρ - μσ) / 2) ∧
    (∀ (γ qh : ℝ), 0 < γ →
      |qh - Real.sqrt meanSq| ≤ γ / (2 * Real.sqrt d) →
      |2 * Real.sqrt d * qh - Real.sqrt (frobNormSq Δ)| ≤ γ ∧
      1 / (γ / (2 * Real.sqrt d)) ^ 2 = 4 * d / γ ^ 2) := by
  intro d v meanSq
  have hd_pos : 0 < d := by dsimp only [d]; positivity
  -- Prove the complex Pauli completeness identity:
  -- ∑_a (Tr(Δ P_a)) * (Tr(Δ P_a)) = 2^n * Tr(Δ * Δ) = 2^n * frobNormSq Δ!
  have hP_herm : ∀ a : Fin n → Fin 4, (pauliN a).conjTranspose = pauliN a := by
    intro a; ext x y
    simp only [Matrix.conjTranspose_apply, pauliN, Matrix.of_apply, star_prod]
    exact Finset.prod_congr rfl fun r _ => pauli1_herm (a r) (x r) (y r)
  have htr_real : ∀ a : Fin n → Fin 4, (Matrix.trace (Δ * pauliN a)).im = 0 := by
    intro a
    have hconj : star (Matrix.trace (Δ * pauliN a)) = Matrix.trace (Δ * pauliN a) := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hP_herm a, hH, Matrix.trace_mul_comm]
    have him := congrArg Complex.im hconj
    simp at him
    linarith
  have hcomp_n : ∀ x y x' y' : Fin n → Fin 2,
      ∑ a : Fin n → Fin 4, pauliN a x y * pauliN a y' x' =
        if x = x' ∧ y = y' then ((2 : ℂ) ^ n) else 0 := by
    intro x y x' y'
    have hprod_eq : ∀ a : Fin n → Fin 4,
        pauliN a x y * pauliN a y' x' = ∏ r : Fin n, (pauli1 (a r) (x r) (y r) * pauli1 (a r) (y' r) (x' r)) := by
      intro a; unfold pauliN; simp only [Matrix.of_apply, Finset.prod_mul_distrib]
    have hfact :
        (∑ a : Fin n → Fin 4, ∏ r : Fin n, (pauli1 (a r) (x r) (y r) * pauli1 (a r) (y' r) (x' r))) =
        ∏ r : Fin n, ∑ k : Fin 4, (pauli1 k (x r) (y r) * pauli1 k (y' r) (x' r)) :=
      (Fintype.prod_sum (fun r k => pauli1 k (x r) (y r) * pauli1 k (y' r) (x' r))).symm
    rw [Finset.sum_congr rfl (fun a _ => hprod_eq a), hfact]
    simp_rw [pauli1_completeness]
    by_cases hxy : x = x' ∧ y = y'
    · rw [ite_eq_left_iff.mpr (fun hn => absurd hxy hn)]
      have hall : ∀ r : Fin n, (if x r = x' r ∧ y r = y' r then (2 : ℂ) else 0) = 2 := by
        intro r; simp [hxy.1, hxy.2]
      simp [hall]
    · rw [ite_eq_right_iff.mpr (fun hy => absurd hy hxy)]
      have hex : ∃ r : Fin n, ¬ (x r = x' r ∧ y r = y' r) := by
        by_contra hall
        push Not at hall
        exact hxy ⟨funext fun r => (hall r).1, funext fun r => (hall r).2⟩
      obtain ⟨r₀, hr₀⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [hr₀])
  -- Compute ∑_a (Tr(Δ P_a))² = 2^n * Tr(Δ * Δ)
  have hparseval_C :
      ∑ a : Fin n → Fin 4, Matrix.trace (Δ * pauliN a) ^ 2 = (2 : ℂ) ^ n * Matrix.trace (Δ * Δ) := by
    have htr_exp : ∀ a : Fin n → Fin 4,
        Matrix.trace (Δ * pauliN a) = ∑ x : Fin n → Fin 2, ∑ y : Fin n → Fin 2, Δ x y * pauliN a y x := by
      intro a; rw [Matrix.trace]; simp only [Matrix.diag_apply, Matrix.mul_apply]
    simp_rw [sq, htr_exp, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hstep1 : ∀ x : Fin n → Fin 2,
        ∑ a : Fin n → Fin 4, ∑ y : Fin n → Fin 2, ∑ x' : Fin n → Fin 2, ∑ y' : Fin n → Fin 2,
          Δ x y * pauliN a y x * (Δ x' y' * pauliN a y' x') =
        (2 : ℂ) ^ n * ∑ y : Fin n → Fin 2, Δ x y * Δ y x := by
      intro x
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_comm]
      have hstep2 : ∀ x' : Fin n → Fin 2,
          ∑ a : Fin n → Fin 4, ∑ y' : Fin n → Fin 2,
            Δ x y * pauliN a y x * (Δ x' y' * pauliN a y' x') =
          if x' = y then (2 : ℂ) ^ n * (Δ x y * Δ y x) else 0 := by
        intro x'
        rw [Finset.sum_comm]
        have hstep3 : ∀ y' : Fin n → Fin 2,
            ∑ a : Fin n → Fin 4, Δ x y * pauliN a y x * (Δ x' y' * pauliN a y' x') =
            Δ x y * Δ x' y' * ∑ a : Fin n → Fin 4, pauliN a y x * pauliN a y' x' := by
          intro y'
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by ring
        rw [Finset.sum_congr rfl (fun y' _ => by rw [hstep3 y', hcomp_n y x x' y'])]
        by_cases hx' : x' = y
        · subst hx'
          simp only [↓reduceIte, true_and]
          rw [Finset.sum_eq_single x]
          · simp; ring
          · intro y' _ hy'; simp [Ne.symm hy']
          · intro h; exact absurd (Finset.mem_univ x) h
        · simp only [hx', ↓reduceIte]
          refine Finset.sum_eq_zero fun y' _ => ?_
          have hnot : ¬ (y = x' ∧ x = y') := fun ⟨h1, _⟩ => hx' h1.symm
          simp [hnot]
      rw [Finset.sum_congr rfl (fun x' _ => hstep2 x'), Finset.sum_ite_eq' Finset.univ y]
      simp only [Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_congr rfl (fun x _ => hstep1 x), ← Finset.mul_sum]
    congr 1
  -- Take real parts of hparseval_C
  have hparseval_R :
      ∑ a : Fin n → Fin 4, (Matrix.trace (Δ * pauliN a)).re ^ 2 = d * frobNormSq Δ := by
    have hre := congrArg Complex.re hparseval_C
    rw [Complex.re_sum] at hre
    have hlhs : ∑ a : Fin n → Fin 4, (Matrix.trace (Δ * pauliN a) ^ 2).re =
        ∑ a : Fin n → Fin 4, (Matrix.trace (Δ * pauliN a)).re ^ 2 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [sq, sq, Complex.mul_re, htr_real a]; ring
    have hrhs : ((2 : ℂ) ^ n * Matrix.trace (Δ * Δ)).re = d * frobNormSq Δ := by
      rw [frobNormSq_eq_trace_re Δ, hH]
      have hcast : ((2 : ℂ) ^ n) = (d : ℂ) := by dsimp only [d]; push_cast; rfl
      rw [hcast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      ring
    linarith
  have hmain : frobNormSq Δ = 4 * d * meanSq := by
    dsimp only [meanSq, v]
    have hv_sum : ∑ a : Fin n → Fin 4, ((Matrix.trace (Δ * pauliN a)).re / 2) ^ 2 =
        (1 / 4) * ∑ a : Fin n → Fin 4, (Matrix.trace (Δ * pauliN a)).re ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
    rw [hv_sum, hparseval_R]
    have h4pow : (4 : ℝ) ^ n = d ^ 2 := by
      dsimp only [d]; rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h4pow]
    field_simp [ne_of_gt hd_pos]
  have hfrob_sqrt : Real.sqrt (frobNormSq Δ) = 2 * Real.sqrt d * Real.sqrt meanSq := by
    have hm_nn : 0 ≤ meanSq := by
      dsimp only [meanSq]; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [hmain, Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    rw [h4]
  refine ⟨hmain, hfrob_sqrt, fun μρ μσ => by ring, ?_⟩
  intro γ qh hγ herr
  have h2sd_pos : 0 < 2 * Real.sqrt d := by positivity
  constructor
  · rw [hfrob_sqrt]
    have hfac : 2 * Real.sqrt d * qh - 2 * Real.sqrt d * Real.sqrt meanSq =
        2 * Real.sqrt d * (qh - Real.sqrt meanSq) := by ring
    rw [hfac, abs_mul, abs_of_pos h2sd_pos]
    exact (le_div_iff₀' h2sd_pos).mp herr
  · rw [div_pow, mul_pow, Real.sq_sqrt (le_of_lt hd_pos)]
    have h4 : (2 : ℝ) ^ 2 = 4 := by norm_num
    rw [h4]
    field_simp [ne_of_gt hγ, ne_of_gt hd_pos]

/-! ## Section 5: Multiscale Rademacher Norm Estimation & Confirmed Erratum `e002` (Algs. 3–4, Lemmas 12–17) -/

/-- Deterministic `Level-Check` index `L(x)` (Sec. 5.1, p. 13): given level empirical means
`Xbar : ℕ → ℝ` and horizon `J : ℕ`, returns the smallest `b ≤ J` with `|Xbar b| > 2^(-b)`, or
`J + 1` if no such `b` exists. -/
public noncomputable def levelCheckIndex (J : ℕ) (Xbar : ℕ → ℝ) : ℕ :=
  let s := (Finset.range (J + 1)).filter fun (b : ℕ) => (2 : ℝ) ^ (-(b : ℤ)) < |Xbar b|
  if h : s.Nonempty then s.min' h else J + 1

/-- **Algorithm 3 Query Complexity & Lemma 12 Deterministic Interval (pp. 12–14)**:
1. **Algorithm 3 Total Queries**: with `T_j = α^(-2) / 4^j` and `m_j = 4^j m_0`, every scale
   uses identical budget `T_j m_j = m_0 / α²`, so total queries equal `(J + 1) m_0 / α²`;
2. **Lemma 12 Deterministic Interval**: for any `x ∈ [-1, 1]` and any `Xbar : ℕ → ℝ` satisfying
   the Hoeffding event Eq. (8) `∀ b ≤ J, |Xbar b - x| ≤ 0.1 · 2^(-b)`:
   * If `L = levelCheckIndex J Xbar ≤ J`, then `0.9 · 2^(-L) ≤ |x| ≤ 2.2 · 2^(-L)`;
   * If `L = J + 1`, then `|x| ≤ 1.1 · 2^(-J) ≤ 2.2 · 2^(-J)`. -/
public theorem alg3_queries_and_level_check_lemma12 (J : ℕ) :
    (∀ (α m0 : ℝ), 0 < α →
      ∑ j ∈ Finset.range (J + 1), ((1 / α ^ 2) / (4 : ℝ) ^ j) * ((4 : ℝ) ^ j * m0) =
        ((J + 1 : ℕ) : ℝ) * m0 / α ^ 2) ∧
    (∀ (x : ℝ) (Xbar : ℕ → ℝ), |x| ≤ 1 →
      (∀ b ≤ J, |Xbar b - x| ≤ 0.1 * (2 : ℝ) ^ (-(b : ℤ))) →
      let L := levelCheckIndex J Xbar
      (L ≤ J → 0.9 * (2 : ℝ) ^ (-(L : ℤ)) ≤ |x| ∧ |x| ≤ 2.2 * (2 : ℝ) ^ (-(L : ℤ))) ∧
      (L = J + 1 → |x| ≤ 1.1 * (2 : ℝ) ^ (-(J : ℤ)) ∧ |x| ≤ 2.2 * (2 : ℝ) ^ (-(J : ℤ)))) := by
  constructor
  · intro α m0 hα
    have hterm : ∀ j ∈ Finset.range (J + 1),
        ((1 / α ^ 2) / (4 : ℝ) ^ j) * ((4 : ℝ) ^ j * m0) = m0 / α ^ 2 := by
      intro j _
      have h4 : (4 : ℝ) ^ j ≠ 0 := by positivity
      field_simp [h4, ne_of_gt hα]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  · intro x Xbar hx1 hgood L
    let s := (Finset.range (J + 1)).filter fun (b : ℕ) => (2 : ℝ) ^ (-(b : ℤ)) < |Xbar b|
    have hpow_pos : ∀ b : ℕ, (0 : ℝ) < (2 : ℝ) ^ (-(b : ℤ)) := fun b => by positivity
    constructor
    · intro hL_le
      have hne : s.Nonempty := by
        by_contra h
        have hL1 : L = J + 1 := by dsimp only [L, levelCheckIndex]; exact dite_eq_right h
        omega
      have hL_eq : L = s.min' hne := by dsimp only [L, levelCheckIndex]; exact dite_eq_left hne
      have hL_mem : L ∈ s := by rw [hL_eq]; exact Finset.min'_mem s hne
      have hL_gt : (2 : ℝ) ^ (-(L : ℤ)) < |Xbar L| := (Finset.mem_filter.mp hL_mem).2
      have herrL := hgood L hL_le
      have htri1 : |Xbar L| - |x| ≤ |Xbar L - x| := abs_sub_abs_le_abs_sub (Xbar L) x
      have hlow : 0.9 * (2 : ℝ) ^ (-(L : ℤ)) ≤ |x| := by linarith
      refine ⟨hlow, ?_⟩
      cases hL : L with
      | zero =>
        simp only [Nat.cast_zero, neg_zero, zpow_zero, mul_one]
        linarith
      | succ k =>
        -- Since L = k + 1 is minimal in s, k ∉ s, so |Xbar k| ≤ 2^(-k) = 2 · 2^(-(k+1))!
        have hk_not : k ∉ s := fun hk => by
          have hle := Finset.min'_le s k hk
          omega
        have hk_range : k ∈ Finset.range (J + 1) := Finset.mem_range.mpr (by omega)
        have hk_le : |Xbar k| ≤ (2 : ℝ) ^ (-(k : ℤ)) := by
          by_contra hgt
          push Not at hgt
          exact hk_not (Finset.mem_filter.mpr ⟨hk_range, hgt⟩)
        have herrk := hgood k (by omega)
        have htri2 : |x| - |Xbar k| ≤ |Xbar k - x| := by
          rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub x (Xbar k)
        have h2pow : (2 : ℝ) ^ (-(k : ℤ)) = 2 * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := by
          have hexp : -((k : ℤ)) = 1 + (-((k + 1 : ℕ) : ℤ)) := by omega
          rw [hexp, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
        linarith
    · intro hL_eq
      have hne : ¬ s.Nonempty := by
        intro h
        have hmin := Finset.min'_mem s h
        have hlt : s.min' h < J + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hmin).1
        have hLm : L = s.min' h := by dsimp only [L, levelCheckIndex]; exact dite_eq_left h
        omega
      have hJ_not : J ∉ s := fun hJ => hne ⟨J, hJ⟩
      have hJ_le : |Xbar J| ≤ (2 : ℝ) ^ (-(J : ℤ)) := by
        by_contra hgt
        push Not at hgt
        exact hJ_not (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hgt⟩)
      have herrJ := hgood J le_rfl
      have htri : |x| - |Xbar J| ≤ |Xbar J - x| := by
        rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub x (Xbar J)
      have hp := hpow_pos J
      exact ⟨by linarith, by linarith⟩

/-- **Lemmas 14–15 & Confirmed Erratum `e002` (Alg. 4 line 23 / Lemma 17, pp. 13–15)**:
1. **Good-event agreement (Lemma 14) & strict positivity**: if `0.9 · 2^(-j) ≤ |x| ≤ 2.2 · 2^(-j)`
   and `|μ₁ - x|, |μ₂ - x| ≤ 0.05 · 2^(-j)` (Lemmas 12–13), then `μ₁` and `μ₂` have the same sign,
   `0 < 0.7225 · 4^(-j) ≤ μ₁ μ₂ ≤ 5.0625 · 4^(-j) < 16 · 4^(-j)`, so BOTH one-sided truncation
   `min(μ₁ μ₂, 16 · 4^(-j))` AND corrected two-sided truncation `max(0, min(μ₁ μ₂, 16 · 4^(-j)))`
   equal `μ₁ μ₂` identically!
2. **Confirmed Erratum `e002`**: Algorithm 4 line 23 defines only `Ũ = min(U, 16 · 4^(-j))`,
   allowing negative values (witness: `μ₁ = 1, μ₂ = -1, j = 0` gives `min(-1, 16) = -1 < 0`),
   which violates the `0 ≤ r̂_{j,t} ≤ B_j` hypothesis of Lemma 3 invoked in Lemma 17's proof.
   Replacing line 23 by `max(0, min(U, 16 · 4^(-j)))` unconditionally guarantees
   `0 ≤ max(0, min(U, 16 · 4^(-j))) ≤ 16 · 4^(-j)` while keeping Lemma 14 exact.
3. **Lemma 15 Truncation Bias Bound**: for any finite probability distribution `w` (`w_i ≥ 0, ∑ w_i = 1`)
   and variables `A, B` with `|A_i| ≤ 1, |B_i| ≤ 1`,
   `|∑ w_i A_i - ∑ w_i B_i| ≤ 2 · ∑_{A_i ≠ B_i} w_i`. -/
public theorem truncation_lemma14_lemma15_and_erratum_e002 :
    (∀ (j : ℕ) (x μ1 μ2 : ℝ),
      0.9 * (2 : ℝ) ^ (-(j : ℤ)) ≤ |x| → |x| ≤ 2.2 * (2 : ℝ) ^ (-(j : ℤ)) →
      |μ1 - x| ≤ 0.05 * (2 : ℝ) ^ (-(j : ℤ)) → |μ2 - x| ≤ 0.05 * (2 : ℝ) ^ (-(j : ℤ)) →
      0 ≤ μ1 * μ2 ∧ μ1 * μ2 ≤ 16 * (4 : ℝ) ^ (-(j : ℤ)) ∧
      min (μ1 * μ2) (16 * (4 : ℝ) ^ (-(j : ℤ))) = μ1 * μ2 ∧
      max 0 (min (μ1 * μ2) (16 * (4 : ℝ) ^ (-(j : ℤ)))) = μ1 * μ2) ∧
    (min ((1 : ℝ) * (-1 : ℝ)) (16 * (4 : ℝ) ^ (-(0 : ℤ))) < 0 ∧
      ∀ (j : ℕ) (U : ℝ),
        0 ≤ max 0 (min U (16 * (4 : ℝ) ^ (-(j : ℤ)))) ∧
        max 0 (min U (16 * (4 : ℝ) ^ (-(j : ℤ)))) ≤ 16 * (4 : ℝ) ^ (-(j : ℤ))) ∧
    (∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (w A B : ι → ℝ),
      (∀ i, 0 ≤ w i) → (∀ i, |A i| ≤ 1) → (∀ i, |B i| ≤ 1) →
      |(∑ i, w i * A i) - (∑ i, w i * B i)| ≤
        2 * ∑ i ∈ Finset.univ.filter (fun i => A i ≠ B i), w i) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j x μ1 μ2 hxlo hxhi h1 h2
    let s : ℝ := (2 : ℝ) ^ (-(j : ℤ))
    have hs_pos : 0 < s := by dsimp only [s]; positivity
    have h4 : (4 : ℝ) ^ (-(j : ℤ)) = s ^ 2 := by
      dsimp only [s]
      rw [show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num, ← zpow_mul, mul_comm, zpow_mul, zpow_two, sq]
    have h1' := abs_le.mp h1
    have h2' := abs_le.mp h2
    have hprod_nn : 0 ≤ μ1 * μ2 := by
      rcases le_or_gt 0 x with hx | hx
      · rw [abs_of_nonneg hx] at hxlo
        exact mul_nonneg (by linarith) (by linarith)
      · rw [abs_of_neg hx] at hxlo
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    have hμ1_abs : |μ1| ≤ 2.25 * s := by
      have := abs_sub_abs_le_abs_sub μ1 x; linarith
    have hμ2_abs : |μ2| ≤ 2.25 * s := by
      have := abs_sub_abs_le_abs_sub μ2 x; linarith
    have hprod_hi : μ1 * μ2 ≤ 16 * (4 : ℝ) ^ (-(j : ℤ)) := by
      rw [h4]
      have habs : |μ1 * μ2| ≤ (2.25 * s) * (2.25 * s) := by
        rw [abs_mul]; exact mul_le_mul hμ1_abs hμ2_abs (abs_nonneg _) (by positivity)
      have hle := le_abs_self (μ1 * μ2)
      nlinarith [sq_nonneg s]
    refine ⟨hprod_nn, hprod_hi, min_eq_left hprod_hi, ?_⟩
    rw [min_eq_left hprod_hi, max_eq_right hprod_nn]
  · refine ⟨by norm_num, fun j U => ⟨le_max_left _ _, ?_⟩⟩
    exact max_le (by positivity) (min_le_right _ _)
  · intro ι _ _ w A B hw hA hB
    rw [← Finset.sum_sub_distrib]
    have hrew : ∀ i : ι, w i * A i - w i * B i = w i * (A i - B i) := fun i => by ring
    simp_rw [hrew]
    calc
      |∑ i : ι, w i * (A i - B i)|
        ≤ ∑ i : ι, |w i * (A i - B i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : ι, if A i ≠ B i then 2 * w i else 0 := by
          refine Finset.sum_le_sum fun i _ => ?_
          by_cases h : A i = B i
          · simp [h]
          · simp only [h, ne_eq, not_false_eq_true, ↓reduceIte, abs_mul, abs_of_nonneg (hw i)]
            have hdiff : |A i - B i| ≤ 2 := by
              have := abs_sub (A i) (B i)
              linarith [hA i, hB i]
            nlinarith [hw i]
      _ = 2 * ∑ i ∈ Finset.univ.filter (fun i => A i ≠ B i), w i := by
          rw [← Finset.sum_filter, ← Finset.mul_sum]

/-- **Lemma 17 & Theorem 11 Final Aggregation & Square-Root Transfer (pp. 15–16)**:
1. **Bernstein Scale Cancellation**: with `B_j = 16 · 4^(-j)` and `T_j = α^(-2) / 4^j`, we have
   `B_j / T_j = 16 α²`, hence `(γ / T_j) (√(B_j T_j μ_j) + B_j) = γ (4 α √μ_j + 16 α²)`;
2. **Bias-inside-Square-Root**: for `r_j ≥ 0`, `c ≥ 0`, `α ≥ 0`,
   `√(r_j + c α²) ≤ √r_j + √c · α`;
3. **Multiscale Aggregation (Cauchy–Schwarz across `j = 0, …, J`)**: if `r_j ≥ 0`,
   `r = (∑_{j=0}^J r_j) + r_{J+1}` with `0 ≤ r_{J+1} ≤ C₂ α²`, and
   `∀ j ≤ J, |r̂_j - r_j| ≤ C₁ (α √r_j + α²)`, then
   `|∑_{j=0}^J r̂_j - r| ≤ C₁ √(J + 1) · α √r + (C₁ (J + 1) + C₂) α²`;
4. **Square-Root Error Transfer (p. 16)**: for any `q̂ ≥ 0, r ≥ 0, α ≥ 0, A ≥ 0, B ≥ 0`,
   if `|q̂² - r| ≤ A α √r + B α²`, then `|q̂ - √r| ≤ (A + √B) α`. -/
public theorem multiscale_aggregation_and_sqrt_transfer_lemma17_thm11 :
    (∀ (j : ℕ) (α γ μj : ℝ), 0 < α → 0 ≤ μj →
      let Bj := 16 * (4 : ℝ) ^ (-(j : ℤ))
      let Tj := (1 / α ^ 2) / (4 : ℝ) ^ j
      Bj / Tj = 16 * α ^ 2 ∧
      (γ / Tj) * (Real.sqrt (Bj * Tj * μj) + Bj) = γ * (4 * α * Real.sqrt μj + 16 * α ^ 2)) ∧
    (∀ rj c α : ℝ, 0 ≤ rj → 0 ≤ c → 0 ≤ α →
      Real.sqrt (rj + c * α ^ 2) ≤ Real.sqrt rj + Real.sqrt c * α) ∧
    (∀ (J : ℕ) (r rhat : ℕ → ℝ) (rTail α C1 C2 : ℝ),
      0 ≤ α → 0 ≤ C1 → 0 ≤ rTail → rTail ≤ C2 * α ^ 2 →
      (∀ j ∈ Finset.range (J + 1), 0 ≤ r j) →
      (∀ j ∈ Finset.range (J + 1), |rhat j - r j| ≤ C1 * (α * Real.sqrt (r j) + α ^ 2)) →
      let rTot := (∑ j ∈ Finset.range (J + 1), r j) + rTail
      |(∑ j ∈ Finset.range (J + 1), rhat j) - rTot| ≤
        C1 * Real.sqrt ((J + 1 : ℕ) : ℝ) * α * Real.sqrt rTot +
          (C1 * ((J + 1 : ℕ) : ℝ) + C2) * α ^ 2) ∧
    (∀ qh r α A B : ℝ, 0 ≤ qh → 0 ≤ r → 0 ≤ α → 0 ≤ A → 0 ≤ B →
      |qh ^ 2 - r| ≤ A * α * Real.sqrt r + B * α ^ 2 →
      |qh - Real.sqrt r| ≤ (A + Real.sqrt B) * α) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j α γ μj hα hμj Bj Tj
    have h4z : (4 : ℝ) ^ (-(j : ℤ)) = 1 / (4 : ℝ) ^ j := by
      rw [zpow_neg, zpow_natCast, one_div]
    have h4ne : (4 : ℝ) ^ j ≠ 0 := by positivity
    have hTj_pos : 0 < Tj := by dsimp only [Tj]; positivity
    have hratio : Bj / Tj = 16 * α ^ 2 := by
      dsimp only [Bj, Tj]; rw [h4z]; field_simp [h4ne, ne_of_gt hα]
    refine ⟨hratio, ?_⟩
    have hsqrt_part : Real.sqrt (Bj * Tj * μj) / Tj = 4 * α * Real.sqrt μj := by
      have h1 : Real.sqrt (Bj * Tj * μj) / Tj = Real.sqrt ((Bj / Tj) * μj) := by
        have hTj_eq : Tj = Real.sqrt (Tj ^ 2) := (Real.sqrt_sq (le_of_lt hTj_pos)).symm
        conv_lhs => rhs; rw [hTj_eq]
        rw [← Real.sqrt_div (by positivity)]
        congr 1; field_simp [ne_of_gt hTj_pos]
      rw [h1, hratio, Real.sqrt_mul (by positivity),
          show (16 * α ^ 2 : ℝ) = (4 * α) ^ 2 by ring, Real.sqrt_sq (by linarith)]
    calc
      (γ / Tj) * (Real.sqrt (Bj * Tj * μj) + Bj)
        = γ * (Real.sqrt (Bj * Tj * μj) / Tj + Bj / Tj) := by ring
      _ = γ * (4 * α * Real.sqrt μj + 16 * α ^ 2) := by rw [hsqrt_part, hratio]
  · intro rj c α hrj hc hα
    have hsq : Real.sqrt (rj + c * α ^ 2) ^ 2 ≤ (Real.sqrt rj + Real.sqrt c * α) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      have h1 : (Real.sqrt rj + Real.sqrt c * α) ^ 2 =
          rj + c * α ^ 2 + 2 * Real.sqrt rj * (Real.sqrt c * α) := by
        calc
          (Real.sqrt rj + Real.sqrt c * α) ^ 2
            = Real.sqrt rj ^ 2 + Real.sqrt c ^ 2 * α ^ 2 + 2 * Real.sqrt rj * (Real.sqrt c * α) := by ring
          _ = rj + c * α ^ 2 + 2 * Real.sqrt rj * (Real.sqrt c * α) := by
                rw [Real.sq_sqrt hrj, Real.sq_sqrt hc]
      have hcross : 0 ≤ 2 * Real.sqrt rj * (Real.sqrt c * α) := by positivity
      linarith
    have hl : 0 ≤ Real.sqrt (rj + c * α ^ 2) := Real.sqrt_nonneg _
    have hr : 0 ≤ Real.sqrt rj + Real.sqrt c * α := by positivity
    nlinarith
  · intro J r rhat rTail α C1 C2 hα hC1 hrTail hTail hrnn herr rTot
    -- Cauchy-Schwarz: (∑_{j=0}^J √r_j)² ≤ (J + 1) * ∑_{j=0}^J r_j ≤ (J + 1) * rTot
    have hcs_sq : (∑ j ∈ Finset.range (J + 1), Real.sqrt (r j)) ^ 2 ≤
        ((J + 1 : ℕ) : ℝ) * (∑ j ∈ Finset.range (J + 1), r j) := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (J + 1)) (fun _ => (1 : ℝ))
        (fun j => Real.sqrt (r j))
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h
      have hsq_eq : ∑ j ∈ Finset.range (J + 1), Real.sqrt (r j) ^ 2 =
          ∑ j ∈ Finset.range (J + 1), r j :=
        Finset.sum_congr rfl fun j hj => Real.sq_sqrt (hrnn j hj)
      rwa [hsq_eq] at h
    have hsum_le_rTot : ∑ j ∈ Finset.range (J + 1), r j ≤ rTot := by dsimp only [rTot]; linarith
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range (J + 1), r j := Finset.sum_nonneg hrnn
    have hrTot_nn : 0 ≤ rTot := by dsimp only [rTot]; linarith
    have hcs : ∑ j ∈ Finset.range (J + 1), Real.sqrt (r j) ≤
        Real.sqrt ((J + 1 : ℕ) : ℝ) * Real.sqrt rTot := by
      rw [← Real.sqrt_mul (by positivity)]
      have hl : 0 ≤ ∑ j ∈ Finset.range (J + 1), Real.sqrt (r j) :=
        Finset.sum_nonneg fun j _ => Real.sqrt_nonneg _
      rw [← Real.sqrt_sq hl]
      exact Real.sqrt_le_sqrt (le_trans hcs_sq (mul_le_mul_of_nonneg_left hsum_le_rTot (by positivity)))
    have hsplit : (∑ j ∈ Finset.range (J + 1), rhat j) - rTot =
        (∑ j ∈ Finset.range (J + 1), (rhat j - r j)) - rTail := by
      dsimp only [rTot]; rw [Finset.sum_sub_distrib]; ring
    rw [hsplit]
    calc
      |(∑ j ∈ Finset.range (J + 1), (rhat j - r j)) - rTail|
        ≤ |∑ j ∈ Finset.range (J + 1), (rhat j - r j)| + |rTail| := abs_sub _ _
      _ ≤ (∑ j ∈ Finset.range (J + 1), |rhat j - r j|) + rTail := by
          rw [abs_of_nonneg hrTail]; linarith [Finset.abs_sum_le_sum_abs (fun j => rhat j - r j) (Finset.range (J + 1))]
      _ ≤ (∑ j ∈ Finset.range (J + 1), C1 * (α * Real.sqrt (r j) + α ^ 2)) + C2 * α ^ 2 := by
          linarith [Finset.sum_le_sum herr]
      _ = C1 * α * (∑ j ∈ Finset.range (J + 1), Real.sqrt (r j)) +
            (C1 * ((J + 1 : ℕ) : ℝ) + C2) * α ^ 2 := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
            Finset.card_range, nsmul_eq_mul]
          ring
      _ ≤ C1 * Real.sqrt ((J + 1 : ℕ) : ℝ) * α * Real.sqrt rTot +
            (C1 * ((J + 1 : ℕ) : ℝ) + C2) * α ^ 2 := by
          have h1 := mul_le_mul_of_nonneg_left hcs (mul_nonneg hC1 hα)
          linarith
  · intro qh r α A B hqh hr hα hA hB hbound
    -- Clean universal proof:
    -- Let d = |qh - √r| ≥ 0. Since qh ≥ 0 and √r ≥ 0:
    -- 1. d * (qh + √r) = |qh² - r| ≤ A α √r + B α²;
    -- 2. Note qh + √r ≥ √r AND qh + √r ≥ |qh - √r| = d,
    --    so d ≤ qh + √r, hence d² ≤ d * (qh + √r) ≤ A α √r + B α²!
    -- Even sharper: case split on √r ≥ √B α vs √r < √B α? Or direct quadratic:
    -- Actually, we have BOTH:
    --   (a) d * √r ≤ d * (qh + √r) ≤ A α √r + B α²
    --   (b) d² ≤ d * (qh + √r) ≤ A α √r + B α²
    -- If √r ≥ √B α (and √r > 0): from (a) divide by √r ⇒ d ≤ A α + B α² / √r ≤ (A + √B) α!
    -- If √r ≤ √B α: from (b) d² ≤ A α (√B α) + B α² = (A √B + B) α² ≤ (A + √B)² α² ⇒ d ≤ (A + √B) α!
    have hprod : |qh - Real.sqrt r| * (qh + Real.sqrt r) = |qh ^ 2 - r| := by
      have hnn : 0 ≤ qh + Real.sqrt r := add_nonneg hqh (Real.sqrt_nonneg r)
      rw [← abs_of_nonneg hnn, ← abs_mul]
      congr 1
      calc
        (qh - Real.sqrt r) * (qh + Real.sqrt r) = qh ^ 2 - Real.sqrt r ^ 2 := by ring
        _ = qh ^ 2 - r := by rw [Real.sq_sqrt hr]
    by_cases hcase : Real.sqrt B * α < Real.sqrt r
    · have hsr_pos : 0 < Real.sqrt r := lt_of_le_of_lt (by positivity) hcase
      have h1 : |qh - Real.sqrt r| * Real.sqrt r ≤ A * α * Real.sqrt r + B * α ^ 2 := by
        have hle : |qh - Real.sqrt r| * Real.sqrt r ≤ |qh - Real.sqrt r| * (qh + Real.sqrt r) :=
          mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        linarith
      have hB_le : B * α ^ 2 ≤ Real.sqrt B * α * Real.sqrt r := by
        have hsq : Real.sqrt B ^ 2 = B := Real.sq_sqrt hB
        nlinarith [mul_nonneg (Real.sqrt_nonneg B) hα]
      have h2 : |qh - Real.sqrt r| * Real.sqrt r ≤ (A + Real.sqrt B) * α * Real.sqrt r := by
        linarith
      exact le_of_mul_le_mul_right h2 hsr_pos
    · push Not at hcase
      have hd_le_sum : |qh - Real.sqrt r| ≤ qh + Real.sqrt r := by
        rw [abs_le]; constructor <;> linarith [Real.sqrt_nonneg r]
      have hd_sq : |qh - Real.sqrt r| ^ 2 ≤ A * α * Real.sqrt r + B * α ^ 2 := by
        have h1 : |qh - Real.sqrt r| ^ 2 ≤ |qh - Real.sqrt r| * (qh + Real.sqrt r) := by
          rw [sq]; exact mul_le_mul_of_nonneg_left hd_le_sum (abs_nonneg _)
        linarith
      have hrhs_le : A * α * Real.sqrt r + B * α ^ 2 ≤ ((A + Real.sqrt B) * α) ^ 2 := by
        have h1 : A * α * Real.sqrt r ≤ A * α * (Real.sqrt B * α) :=
          mul_le_mul_of_nonneg_left hcase (mul_nonneg hA hα)
        have hsqB : Real.sqrt B ^ 2 = B := Real.sq_sqrt hB
        have hexp : ((A + Real.sqrt B) * α) ^ 2 =
            A ^ 2 * α ^ 2 + 2 * A * Real.sqrt B * α ^ 2 + B * α ^ 2 := by
          calc
            ((A + Real.sqrt B) * α) ^ 2
              = A ^ 2 * α ^ 2 + 2 * A * Real.sqrt B * α ^ 2 + Real.sqrt B ^ 2 * α ^ 2 := by ring
            _ = A ^ 2 * α ^ 2 + 2 * A * Real.sqrt B * α ^ 2 + B * α ^ 2 := by rw [hsqB]
        have hA2 : 0 ≤ A ^ 2 * α ^ 2 := by positivity
        have hAB : 0 ≤ A * Real.sqrt B * α ^ 2 := by positivity
        linarith
      have hfin_sq : |qh - Real.sqrt r| ^ 2 ≤ ((A + Real.sqrt B) * α) ^ 2 := le_trans hd_sq hrhs_le
      nlinarith [abs_nonneg (qh - Real.sqrt r), show 0 ≤ (A + Real.sqrt B) * α by positivity]

end QatlibQuantumMeasurement.Papers.PauliPureOpt26
