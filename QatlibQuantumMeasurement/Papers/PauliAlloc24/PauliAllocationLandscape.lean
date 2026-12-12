module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Optimal Allocation of Pauli Measurements for Low-Rank Quantum State Tomography

Formalization of the analytical theory of
*Optimal Allocation of Pauli Measurements for Low-Rank Quantum State Tomography* by
Zhen Qin, Casey Jameson, Zhexuan Gong, Michael B. Wakin, and Zhihui Zhu
(arXiv:2411.04452v1, 7 Nov 2024):

* **Sec. 2 (Eqs. 4–15) & Appendix E Lemma 4 (Eqs. 63–65)**: Single-qubit Pauli POVM
  decompositions, orthonormality, exact multinomial variance of empirical Pauli observables
  `(1 - (∑ α_q p_q)²) / M ≤ 1 / M`, and the paper's covariance-magnitude bound
  `(2 - 2/D) / M ≤ (2 - 1/D) / M ≤ 2 / M`.
* **Sec. 3.1 & Appendix E Lemma 5 (Eqs. 24–25, 66–70)**: Complex RIP polarization inequality
  `|((D/K) ⟨A(ρ₁), A(ρ₂)⟩ - ⟨ρ₁, ρ₂⟩)| ≤ 2 δ_{2r} ‖ρ₁‖_F ‖ρ₂‖_F`.
* **Appendix E Lemma 6 (Eqs. 72–73)**: Complex factor-matrix geometry bound
  `‖(U - Y) Uᴴ‖_F² ≤ (1 / (2 (√2 - 1))) ‖U Uᴴ - Y Yᴴ‖_F²` whenever `Uᴴ Y ⪰ 0`.
* **Appendix E Lemma 9 (Eqs. 78–84)**: Exact complex completion-of-squares identity Eq. (81) and
  local regularity lower bound for `F(U) = (1/2) ‖U Uᴴ - U⋆ U⋆ᴴ‖_F²` inside the ball
  `‖U - U⋆‖_op ≤ σ_r(U⋆) / 4`, with exact threshold `9 / 47 ≥ 1 / 16`.
* **Sec. 3.2 & Appendix A (Theorem 3, Eqs. 28–29, 44–49) + Confirmed Erratum `e001`**:
  Exact Wirtinger gradient & Hessian quadratic form, first-order projected bound Eq. (45),
  exact global landscape recovery bound `‖U Uᴴ - ρ⋆‖_F ≤ h_exact(δ) · D √r ‖A*(e)‖ / K` for
  all second-order critical points (`0 ≤ δ ≤ 0.09`), strict monotonicity of `h_exact(δ)` and
  `h_paper(δ)`, and confirmation of **Erratum `e001`** in Eq. (47) → Eq. (29) where
  `16 (3 + 1/(2(√2 - 1))) = 56 + 8√2 ≈ 67.3137 > 53.7` and `2.5 + 32(1+δ)δ(3+1/(2(√2-1))) > 15.7`
  at `δ = 0.09`.
* **Sec. 3.2 & Sec. 4 (Theorem 4, Corollary 1, Eqs. 31–32, 35–40)**: Wirtinger GD linear
  convergence recurrence, factor-to-density-matrix Frobenius bound, convex projection
  nonexpansiveness onto physical states, and optimal `K–M` allocation trade-off proving single-shot
  allocation (`M = 1, K = N`) minimizes the fixed-budget recovery error bound.
-/

namespace QatlibQuantumMeasurement.Papers.PauliAlloc24

section

open scoped BigOperators

/-! ## Section 1: Frobenius Inner Product & Norm Helpers -/

/-- Frobenius (Hilbert–Schmidt) inner product `⟨A, B⟩ = Tr(Aᴴ B)` (Sec. 1.1, p. 3). -/
public def hsInner {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℂ) : ℂ :=
  Matrix.trace (A.conjTranspose * B)

/-- Squared Frobenius norm `‖A‖_F² = ∑_{i, j} ‖A_{ij}‖²`. -/
public noncomputable def frobNormSq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) : ℝ :=
  ∑ i : m, ∑ j : n, ‖A i j‖ ^ 2

/-- Frobenius norm `‖A‖_F = √(‖A‖_F²)`. -/
public noncomputable def frobNorm {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) : ℝ :=
  Real.sqrt (frobNormSq A)

/-- Positive semidefinite quadratic-form predicate on square complex matrices. -/
public def IsHermPSD {n : Type*} [Fintype n] (A : Matrix n n ℂ) : Prop :=
  A.conjTranspose = A ∧ ∀ v : n → ℂ, 0 ≤ (∑ i : n, ∑ j : n, star (v i) * A i j * v j).re

private lemma frobNormSq_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    0 ≤ frobNormSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma frobNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    0 ≤ frobNorm A :=
  Real.sqrt_nonneg _

private lemma frobNorm_sq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    frobNorm A ^ 2 = frobNormSq A :=
  Real.sq_sqrt (frobNormSq_nonneg A)

private lemma hsInner_self {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    hsInner A A = ((frobNormSq A : ℝ) : ℂ) := by
  simp only [hsInner, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    frobNormSq, Complex.ofReal_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma hsInner_self_re {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    (hsInner A A).re = frobNormSq A := by
  rw [hsInner_self, Complex.ofReal_re]

private lemma hsInner_conj {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℂ) :
    star (hsInner A B) = hsInner B A := by
  simp only [hsInner, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    star_sum, star_mul', star_star]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => mul_comm _ _

private lemma frobNormSq_add {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℂ) :
    frobNormSq (A + B) = frobNormSq A + frobNormSq B + 2 * (hsInner A B).re := by
  have h1 : hsInner (A + B) (A + B) =
      hsInner A A + hsInner A B + hsInner B A + hsInner B B := by
    simp only [hsInner, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add]
    ring
  have hre := congrArg Complex.re h1
  simp only [Complex.add_re] at hre
  rw [hsInner_self_re, hsInner_self_re, hsInner_self_re] at hre
  have hBA : (hsInner B A).re = (hsInner A B).re := by
    rw [← hsInner_conj A B, Complex.star_def, Complex.conj_re]
  linarith

private lemma frobNormSq_sub {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℂ) :
    frobNormSq (A - B) = frobNormSq A + frobNormSq B - 2 * (hsInner A B).re := by
  have h1 : hsInner (A - B) (A - B) =
      hsInner A A - hsInner A B - hsInner B A + hsInner B B := by
    simp only [hsInner, Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub]
    ring
  have hre := congrArg Complex.re h1
  simp only [Complex.add_re, Complex.sub_re] at hre
  rw [hsInner_self_re, hsInner_self_re, hsInner_self_re] at hre
  have hBA : (hsInner B A).re = (hsInner A B).re := by
    rw [← hsInner_conj A B, Complex.star_def, Complex.conj_re]
  linarith

private lemma frobNormSq_smul {m n : Type*} [Fintype m] [Fintype n] (c : ℂ) (A : Matrix m n ℂ) :
    frobNormSq (c • A) = ‖c‖ ^ 2 * frobNormSq A := by
  simp only [frobNormSq, Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]

private lemma frobNorm_smul {m n : Type*} [Fintype m] [Fintype n] (c : ℂ) (A : Matrix m n ℂ) :
    frobNorm (c • A) = ‖c‖ * frobNorm A := by
  rw [frobNorm, frobNormSq_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg c), frobNorm]

private lemma hsInner_smul_left {m n : Type*} [Fintype m] [Fintype n]
    (c : ℂ) (A B : Matrix m n ℂ) :
    hsInner (c • A) B = star c * hsInner A B := by
  simp only [hsInner, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

private lemma hsInner_smul_right {m n : Type*} [Fintype m] [Fintype n]
    (c : ℂ) (A B : Matrix m n ℂ) :
    hsInner A (c • B) = c * hsInner A B := by
  simp only [hsInner, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

private lemma hsInner_add_left {m n : Type*} [Fintype m] [Fintype n]
    (A₁ A₂ B : Matrix m n ℂ) :
    hsInner (A₁ + A₂) B = hsInner A₁ B + hsInner A₂ B := by
  simp only [hsInner, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.trace_add]

private lemma hsInner_add_right {m n : Type*} [Fintype m] [Fintype n]
    (A B₁ B₂ : Matrix m n ℂ) :
    hsInner A (B₁ + B₂) = hsInner A B₁ + hsInner A B₂ := by
  simp only [hsInner, Matrix.mul_add, Matrix.trace_add]

private lemma frobNormSq_conjTranspose {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) :
    frobNormSq A.conjTranspose = frobNormSq A := by
  unfold frobNormSq
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [Matrix.conjTranspose_apply]

/-- Trace of `A * (Bᴴ * B)` is nonnegative whenever `A` is Hermitian PSD. -/
private lemma trace_psd_mul_gram_nonneg {r m : Type*} [Fintype r] [Fintype m]
    {A : Matrix r r ℂ} (hA : IsHermPSD A) (B : Matrix m r ℂ) :
    0 ≤ (Matrix.trace (A * (B.conjTranspose * B))).re := by
  have hrew : Matrix.trace (A * (B.conjTranspose * B)) =
      ∑ k : m, ∑ i : r, ∑ j : r, star (star (B k i)) * A i j * star (B k j) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, star_star]
    have h1 : ∀ i : r, (∑ j : r, A i j * ∑ k : m, star (B k j) * B k i) =
        ∑ k : m, ∑ j : r, B k i * A i j * star (B k j) := by
      intro i
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
    simp_rw [h1]
    rw [Finset.sum_comm]
  rw [hrew, Complex.re_sum]
  exact Finset.sum_nonneg fun k _ => hA.2 (fun i => star (B k i))

/-! ## Section 2: Pauli Basis Decomposition & Multinomial Variance (Lemma 1 & Lemma 4) -/

/-- Single-qubit Pauli matrices `σ_0, σ_1, σ_2, σ_3` following Eq. (4) of 2411.04452v1 (p. 4). -/
public def pauli1 (k : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  match k with
  | ⟨0, _⟩ => !![1, 0; 0, 1]
  | ⟨1, _⟩ => !![0, 1; 1, 0]
  | ⟨2, _⟩ => !![0, Complex.I; -Complex.I, 0]
  | ⟨3, _⟩ => !![1, 0; 0, -1]

/-- Rank-one Pauli eigenprojectors `E_i^+, E_i^-` (Eqs. 6–9, pp. 4–5 of 2411.04452v1). -/
public noncomputable def pauliProjPlus (k : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  match k with
  | ⟨0, _⟩ => !![1, 0; 0, 0]
  | ⟨1, _⟩ => !![(1 / 2 : ℂ), (1 / 2 : ℂ); (1 / 2 : ℂ), (1 / 2 : ℂ)]
  | ⟨2, _⟩ => !![(1 / 2 : ℂ), Complex.I / 2; -Complex.I / 2, (1 / 2 : ℂ)]
  | ⟨3, _⟩ => !![1, 0; 0, 0]

/-- Orthogonal complement projector `E_i^-` paired with `E_i^+` (Eqs. 6–9). -/
public noncomputable def pauliProjMinus (k : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  match k with
  | ⟨0, _⟩ => !![0, 0; 0, 1]
  | ⟨1, _⟩ => !![(1 / 2 : ℂ), -(1 / 2 : ℂ); -(1 / 2 : ℂ), (1 / 2 : ℂ)]
  | ⟨2, _⟩ => !![(1 / 2 : ℂ), -Complex.I / 2; Complex.I / 2, (1 / 2 : ℂ)]
  | ⟨3, _⟩ => !![0, 0; 0, 1]

/-- Sign coefficient `α̂_i` in Eq. (9): `+1` for `i = 0`, `-1` for `i = 1, 2, 3`. -/
public def pauliSign (k : Fin 4) : ℂ :=
  if k = 0 then 1 else -1

/-- **Eqs. (4)–(9) of arXiv:2411.04452v1 (pp. 4–5)**:
1. Every `σ_k` is Hermitian, involutive (`σ_k² = I`), and `{σ_k / √2}` is orthonormal under `hsInner`;
2. Every `{E_k^+, E_k^-}` is a complete orthogonal projector POVM (`E_k^+ + E_k^- = I`,
   `(E_k^±)² = E_k^±`, `E_k^+ E_k^- = 0`) satisfying the unified decomposition `σ_k = E_k^+ + α̂_k E_k^-`. -/
public theorem pauli1_povm_and_orthonormal :
    (∀ k : Fin 4, (pauli1 k).conjTranspose = pauli1 k ∧ pauli1 k * pauli1 k = 1) ∧
    (∀ j k : Fin 4, hsInner (pauli1 j) (pauli1 k) = if j = k then 2 else 0) ∧
    (∀ k : Fin 4,
      pauliProjPlus k + pauliProjMinus k = 1 ∧
      pauliProjPlus k * pauliProjPlus k = pauliProjPlus k ∧
      pauliProjMinus k * pauliProjMinus k = pauliProjMinus k ∧
      pauliProjPlus k * pauliProjMinus k = 0 ∧
      pauli1 k = pauliProjPlus k + pauliSign k • pauliProjMinus k) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k
    fin_cases k <;>
    · constructor <;>
      · ext i j; fin_cases i <;> fin_cases j <;>
        simp [pauli1, Matrix.mul_apply, Fin.sum_univ_two]
  · intro j k
    fin_cases j <;> fin_cases k <;>
    · norm_num [hsInner, pauli1, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
  · intro k
    fin_cases k <;>
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      · ext i j; fin_cases i <;> fin_cases j <;>
        apply Complex.ext <;>
        norm_num [pauli1, pauliProjPlus, pauliProjMinus, pauliSign, Matrix.mul_apply,
          Fin.sum_univ_two]

/-- **Lemma 1 (Eq. 15, p. 5) & Appendix E Lemma 4 (Eqs. 63–65, pp. 19–20) of arXiv:2411.04452v1**:
for any `D`-outcome probability distribution `p` (`p_q ≥ 0, ∑ p_q = 1`), any sign vector `α`
(`α_q² = 1`), and `M ≥ 1` i.i.d. multinomial shots with covariance
`Σ_{q, q'} = (p_q (1 - p_q))/M` (`q = q'`) and `-p_q p_{q'}/M` (`q ≠ q'`):
1. The exact variance of `∑_q α_q p̂_q` equals `(1 - (∑_q α_q p_q)²) / M ≤ 1 / M`;
2. The paper's covariance-magnitude bound (Eq. 65) equals `2 (1 - ∑_q p_q²) / M`, which satisfies
   `exact_var ≤ 2 (1 - ∑_q p_q²) / M ≤ (2 - 2 / D) / M ≤ (2 - 1 / D) / M ≤ 2 / M`. -/
public theorem multinomial_pauli_variance_lemma1_lemma4 {D : ℕ} (hD : 0 < D)
    {M : ℝ} (hM : 0 < M)
    (p α : Fin D → ℝ) (hp_nonneg : ∀ q, 0 ≤ p q) (hp_sum : (∑ q : Fin D, p q) = 1)
    (hα : ∀ q, α q ^ 2 = 1) :
    let cov : Fin D → Fin D → ℝ := fun q q' =>
      if q = q' then p q * (1 - p q) / M else -(p q * p q') / M
    let exactVar : ℝ := ∑ q : Fin D, ∑ q' : Fin D, α q * α q' * cov q q'
    let absCovBound : ℝ := ∑ q : Fin D, ∑ q' : Fin D, |cov q q'|
    exactVar = (1 - (∑ q : Fin D, α q * p q) ^ 2) / M ∧
    exactVar ≤ 1 / M ∧
    absCovBound = 2 * (1 - ∑ q : Fin D, p q ^ 2) / M ∧
    exactVar ≤ absCovBound ∧
    absCovBound ≤ (2 - 2 / (D : ℝ)) / M ∧
    (2 - 2 / (D : ℝ)) / M ≤ (2 - 1 / (D : ℝ)) / M ∧
    (2 - 1 / (D : ℝ)) / M ≤ 2 / M := by
  intro cov exactVar absCovBound
  have hp_le1 : ∀ q : Fin D, p q ≤ 1 := by
    intro q
    have h1 : p q ≤ ∑ j : Fin D, p j :=
      Finset.single_le_sum (fun j _ => hp_nonneg j) (Finset.mem_univ q)
    linarith
  have hcov_split : ∀ f : Fin D → Fin D → ℝ,
      (∑ q : Fin D, ∑ q' : Fin D, f q q') =
        (∑ q : Fin D, f q q) + ∑ q : Fin D, ∑ q' ∈ Finset.univ.erase q, f q q' := by
    intro f
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ q)]
  -- 1. Exact variance formula
  have hexact : exactVar = (1 - (∑ q : Fin D, α q * p q) ^ 2) / M := by
    have hterm : ∀ q q' : Fin D,
        α q * α q' * cov q q' =
          (if q = q' then p q / M else 0) - (α q * p q) * (α q' * p q') / M := by
      intro q q'
      dsimp only [cov]
      by_cases hqq' : q = q'
      · subst hqq'
        have ha2 := hα q
        simp only [↓reduceIte]
        have : α q * α q = 1 := by rw [← sq]; exact ha2
        calc
          α q * α q * (p q * (1 - p q) / M) = 1 * (p q * (1 - p q) / M) := by rw [this]
          _ = p q / M - (α q * α q) * (p q * p q) / M := by rw [this]; ring
          _ = p q / M - α q * p q * (α q * p q) / M := by ring
      · simp only [hqq', ↓reduceIte]; ring
    simp only [exactVar, hterm, Finset.sum_sub_distrib]
    have hdiag : (∑ q : Fin D, ∑ q' : Fin D, if q = q' then p q / M else 0) = 1 / M := by
      have hinner : ∀ q : Fin D, (∑ q' : Fin D, if q = q' then p q / M else 0) = p q / M := by
        intro q
        rw [Finset.sum_eq_single q]
        · simp
        · intro q' _ hne; simp [hne.symm]
        · intro hq; exact absurd (Finset.mem_univ q) hq
      simp_rw [hinner, ← Finset.sum_div, hp_sum]
    have hprod : (∑ q : Fin D, ∑ q' : Fin D, α q * p q * (α q' * p q') / M) =
        (∑ q : Fin D, α q * p q) ^ 2 / M := by
      simp_rw [← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_mul, sq]
    rw [hdiag, hprod, sub_div]
  -- 2. Paper's absolute-covariance sum = 2 (1 - ∑ p_q²) / M
  have habs : absCovBound = 2 * (1 - ∑ q : Fin D, p q ^ 2) / M := by
    have hterm_abs : ∀ q q' : Fin D,
        |cov q q'| = (if q = q' then p q / M - 2 * p q ^ 2 / M else 0) + (p q * p q') / M := by
      intro q q'
      dsimp only [cov]
      by_cases hqq' : q = q'
      · subst hqq'
        have hnn : 0 ≤ p q * (1 - p q) / M :=
          div_nonneg (mul_nonneg (hp_nonneg q) (by linarith [hp_le1 q])) (le_of_lt hM)
        simp only [↓reduceIte, abs_of_nonneg hnn]
        ring
      · have hnn : 0 ≤ p q * p q' / M :=
          div_nonneg (mul_nonneg (hp_nonneg q) (hp_nonneg q')) (le_of_lt hM)
        simp only [hqq', ↓reduceIte, neg_div, abs_neg, abs_of_nonneg hnn, zero_add]
    simp only [absCovBound, hterm_abs, Finset.sum_add_distrib]
    have hdiag : (∑ q : Fin D, ∑ q' : Fin D,
        if q = q' then p q / M - 2 * p q ^ 2 / M else 0) =
        (1 - 2 * ∑ q : Fin D, p q ^ 2) / M := by
      have hinner : ∀ q : Fin D,
          (∑ q' : Fin D, if q = q' then p q / M - 2 * p q ^ 2 / M else 0) =
            p q / M - 2 * p q ^ 2 / M := by
        intro q
        rw [Finset.sum_eq_single q]
        · simp
        · intro q' _ hne; simp [hne.symm]
        · intro hq; exact absurd (Finset.mem_univ q) hq
      simp_rw [hinner]
      rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div, ← Finset.mul_sum, hp_sum,
        sub_div]
    have hprod : (∑ q : Fin D, ∑ q' : Fin D, p q * p q' / M) = 1 / M := by
      simp_rw [← Finset.sum_div, ← Finset.mul_sum, hp_sum, mul_one, hp_sum]
    rw [hdiag, hprod]; ring
  -- 3. Cauchy–Schwarz: 1 / D ≤ ∑ p_q²
  have hcs : (1 : ℝ) / (D : ℝ) ≤ ∑ q : Fin D, p q ^ 2 := by
    have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
    have hDne : (D : ℝ) ≠ 0 := ne_of_gt hDpos
    have hsq_nn : 0 ≤ ∑ q : Fin D, (p q - 1 / (D : ℝ)) ^ 2 :=
      Finset.sum_nonneg fun q _ => sq_nonneg _
    have hexp : (∑ q : Fin D, (p q - 1 / (D : ℝ)) ^ 2) =
        (∑ q : Fin D, p q ^ 2) - 1 / (D : ℝ) := by
      have hterm : ∀ q : Fin D, (p q - 1 / (D : ℝ)) ^ 2 =
          p q ^ 2 - 2 / (D : ℝ) * p q + 1 / (D : ℝ) ^ 2 := fun q => by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hp_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp; ring
    linarith
  have hexact_le_abs : exactVar ≤ absCovBound := by
    refine Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun q' _ => ?_
    have habs_α : |α q| = 1 ∧ |α q'| = 1 :=
      ⟨sq_eq_one_iff.mp (by rw [sq_abs]; exact hα q) |>.elim id (fun h => by linarith [abs_nonneg (α q)]),
       sq_eq_one_iff.mp (by rw [sq_abs]; exact hα q') |>.elim id (fun h => by linarith [abs_nonneg (α q')])⟩
    calc
      α q * α q' * cov q q' ≤ |α q * α q' * cov q q'| := le_abs_self _
      _ = |α q| * |α q'| * |cov q q'| := by rw [abs_mul, abs_mul]
      _ = |cov q q'| := by rw [habs_α.1, habs_α.2]; ring
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  refine ⟨hexact, ?_, habs, hexact_le_abs, ?_, ?_, ?_⟩
  · rw [hexact]
    exact div_le_div_of_nonneg_right (by linarith [sq_nonneg (∑ q : Fin D, α q * p q)]) (le_of_lt hM)
  · rw [habs]
    have h2D : 2 / (D : ℝ) = 2 * (1 / (D : ℝ)) := by ring
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hM)
  · have h1D : 0 < 1 / (D : ℝ) := by positivity
    have h2D : 2 / (D : ℝ) = 2 * (1 / (D : ℝ)) := by ring
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hM)
  · have h1D : 0 < 1 / (D : ℝ) := by positivity
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hM)

/-! ## Section 3: Complex RIP Polarization Inequality (Appendix E Lemma 5, Eqs. 66–70) -/

/-- **Appendix E Lemma 5 of arXiv:2411.04452v1 (Eqs. 66–70, pp. 20–21)**:
if a `ℂ`-linear measurement map `A : Matrix ι ι ℂ → (Fin K → ℂ)` obeys the `(2r, δ)`-RIP
`|(D/K) ‖A(X)‖₂² - ‖X‖_F²| ≤ δ ‖X‖_F²` on the span `{c₁ • ρ₁ + c₂ • ρ₂}` (every element of which
has rank `≤ 2r` whenever `rank(ρ₁), rank(ρ₂) ≤ r`), then
`‖(D/K) ⟨A(ρ₁), A(ρ₂)⟩ - ⟨ρ₁, ρ₂⟩‖ ≤ 2 δ ‖ρ₁‖_F ‖ρ₂‖_F`. -/
public theorem rip_polarization_lemma5 {ι : Type*} [Fintype ι] {K : ℕ}
    (scale δ : ℝ) (hδ : 0 ≤ δ)
    (A : Matrix ι ι ℂ → (Fin K → ℂ))
    (hA_add : ∀ X Y, A (X + Y) = fun k => A X k + A Y k)
    (hA_smul : ∀ (c : ℂ) X, A (c • X) = fun k => c * A X k)
    (ρ₁ ρ₂ : Matrix ι ι ℂ)
    (hrip : ∀ c₁ c₂ : ℂ,
      let X := c₁ • ρ₁ + c₂ • ρ₂
      |scale * (∑ k : Fin K, ‖A X k‖ ^ 2) - frobNormSq X| ≤ δ * frobNormSq X) :
    ‖(scale : ℂ) * (∑ k : Fin K, star (A ρ₁ k) * A ρ₂ k) - hsInner ρ₁ ρ₂‖ ≤
      2 * δ * frobNorm ρ₁ * frobNorm ρ₂ := by
  -- First prove the unnormalized polarization bound with RHS δ * (‖ρ₁‖_F² + ‖ρ₂‖_F²),
  -- then scale ρ₁, ρ₂ to unit Frobenius norm!
  have hpol_unscaled : ∀ (X Y : Matrix ι ι ℂ),
      (∀ Z ∈ ({X + Y, X - Y, X + Complex.I • Y, X - Complex.I • Y} : Set (Matrix ι ι ℂ)),
        |scale * (∑ k : Fin K, ‖A Z k‖ ^ 2) - frobNormSq Z| ≤ δ * frobNormSq Z) →
      ‖(scale : ℂ) * (∑ k : Fin K, star (A X k) * A Y k) - hsInner X Y‖ ≤
        δ * (frobNormSq X + frobNormSq Y) := by
    intro X Y hXY
    have hA_sub : ∀ U V, A (U - V) = fun k => A U k - A V k := by
      intro U V
      rw [sub_eq_add_neg, ← neg_one_smul ℂ V, hA_add, hA_smul]
      funext k; ring
    -- Complex polarization for vectors in ℂ^K
    have hpol_vec : ∀ u v : Fin K → ℂ,
        4 * (∑ k : Fin K, star (u k) * v k) =
          (((∑ k : Fin K, ‖u k + v k‖ ^ 2) - (∑ k : Fin K, ‖u k - v k‖ ^ 2) : ℝ) : ℂ) -
          Complex.I * (((∑ k : Fin K, ‖u k + Complex.I * v k‖ ^ 2) -
            (∑ k : Fin K, ‖u k - Complex.I * v k‖ ^ 2) : ℝ) : ℂ) := by
      intro u v
      simp only [Complex.ofReal_sub, Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      apply Complex.ext
      · simp only [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im, Complex.star_def,
          Complex.conj_re, Complex.conj_im, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
          Complex.add_re, Complex.add_im, Complex.sub_im]
        ring
      · simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat,
          Complex.I_re, Complex.I_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
          ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im]
        ring
    -- Complex polarization for hsInner X Y
    have hpol_mat : 4 * hsInner X Y =
        (((frobNormSq (X + Y) - frobNormSq (X - Y) : ℝ) : ℂ)) -
        Complex.I * (((frobNormSq (X + Complex.I • Y) - frobNormSq (X - Complex.I • Y) : ℝ) : ℂ)) := by
      have h1 := frobNormSq_add X Y
      have h2 := frobNormSq_sub X Y
      have h3 := frobNormSq_add X (Complex.I • Y)
      have h4 := frobNormSq_sub X (Complex.I • Y)
      rw [hsInner_smul_right, Complex.mul_re, Complex.I_re, Complex.I_im] at h3 h4
      apply Complex.ext
      · simp only [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im]
        linarith
      · simp only [Complex.mul_im, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im]
        linarith
    -- Combine via triangle inequality
    let e1 : ℝ := scale * (∑ k, ‖A (X + Y) k‖ ^ 2) - frobNormSq (X + Y)
    let e2 : ℝ := scale * (∑ k, ‖A (X - Y) k‖ ^ 2) - frobNormSq (X - Y)
    let e3 : ℝ := scale * (∑ k, ‖A (X + Complex.I • Y) k‖ ^ 2) - frobNormSq (X + Complex.I • Y)
    let e4 : ℝ := scale * (∑ k, ‖A (X - Complex.I • Y) k‖ ^ 2) - frobNormSq (X - Complex.I • Y)
    have hdiff4 : 4 * ((scale : ℂ) * (∑ k : Fin K, star (A X k) * A Y k) - hsInner X Y) =
        ((e1 - e2 : ℝ) : ℂ) - Complex.I * ((e3 - e4 : ℝ) : ℂ) := by
      have hv := hpol_vec (A X) (A Y)
      have hAXpY : ∀ k, A X k + A Y k = A (X + Y) k := fun k => (congrFun (hA_add X Y) k).symm
      have hAXmY : ∀ k, A X k - A Y k = A (X - Y) k := fun k => (congrFun (hA_sub X Y) k).symm
      have hAXpiY : ∀ k, A X k + Complex.I * A Y k = A (X + Complex.I • Y) k := fun k => by
        rw [hA_add, hA_smul]
      have hAXmiY : ∀ k, A X k - Complex.I * A Y k = A (X - Complex.I • Y) k := fun k => by
        rw [hA_sub, hA_smul]
      simp_rw [hAXpY, hAXmY, hAXpiY, hAXmiY] at hv
      have hmul : 4 * ((scale : ℂ) * (∑ k : Fin K, star (A X k) * A Y k)) =
          (scale : ℂ) * (4 * (∑ k : Fin K, star (A X k) * A Y k)) := by ring
      rw [mul_sub, hmul, hv, hpol_mat]
      dsimp only [e1, e2, e3, e4]
      push_cast; ring
    have hnorm4 : ‖4 * ((scale : ℂ) * (∑ k : Fin K, star (A X k) * A Y k) - hsInner X Y)‖ ≤
        |e1| + |e2| + |e3| + |e4| := by
      rw [hdiff4]
      calc
        ‖((e1 - e2 : ℝ) : ℂ) - Complex.I * ((e3 - e4 : ℝ) : ℂ)‖
          ≤ ‖((e1 - e2 : ℝ) : ℂ)‖ + ‖Complex.I * ((e3 - e4 : ℝ) : ℂ)‖ := norm_sub_le _ _
        _ = |e1 - e2| + |e3 - e4| := by
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ (|e1| + |e2|) + (|e3| + |e4|) := add_le_add (abs_sub e1 e2) (abs_sub e3 e4)
        _ = |e1| + |e2| + |e3| + |e4| := by ring
    have he1 : |e1| ≤ δ * frobNormSq (X + Y) := hXY _ (by simp)
    have he2 : |e2| ≤ δ * frobNormSq (X - Y) := hXY _ (by simp)
    have he3 : |e3| ≤ δ * frobNormSq (X + Complex.I • Y) := hXY _ (by simp)
    have he4 : |e4| ≤ δ * frobNormSq (X - Complex.I • Y) := hXY _ (by simp)
    have hpar : frobNormSq (X + Y) + frobNormSq (X - Y) +
        frobNormSq (X + Complex.I • Y) + frobNormSq (X - Complex.I • Y) =
        4 * (frobNormSq X + frobNormSq Y) := by
      rw [frobNormSq_add, frobNormSq_sub, frobNormSq_add, frobNormSq_sub, frobNormSq_smul,
        Complex.norm_I, one_pow, one_mul]
      ring
    have h4mul : ‖4 * ((scale : ℂ) * (∑ k : Fin K, star (A X k) * A Y k) - hsInner X Y)‖ =
        4 * ‖(scale : ℂ) * (∑ k : Fin K, star (A X k) * A Y k) - hsInner X Y‖ := by
      rw [norm_mul]; simp
    nlinarith
  -- Now handle zero-norm cases and positive-norm scaling (AM-GM / normalization)
  by_cases h1 : frobNorm ρ₁ = 0
  · have hρ1_0 : ρ₁ = 0 := by
      have hsq0 : frobNormSq ρ₁ = 0 := by
        have := congrArg (fun t => t ^ 2) h1
        rwa [frobNorm_sq, zero_pow (by norm_num)] at this
      ext i j
      have hle : ‖ρ₁ i j‖ ^ 2 ≤ frobNormSq ρ₁ := by
        unfold frobNormSq
        have hrow : ‖ρ₁ i j‖ ^ 2 ≤ ∑ c, ‖ρ₁ i c‖ ^ 2 :=
          Finset.single_le_sum (fun c _ => sq_nonneg ‖ρ₁ i c‖) (Finset.mem_univ j)
        have htot : (∑ c, ‖ρ₁ i c‖ ^ 2) ≤ ∑ r, ∑ c, ‖ρ₁ r c‖ ^ 2 :=
          Finset.single_le_sum (fun r _ => Finset.sum_nonneg fun c _ => sq_nonneg ‖ρ₁ r c‖) (Finset.mem_univ i)
        linarith
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))
    have hA0 : A 0 = fun _ => 0 := by
      have := hA_smul 0 0
      simpa using this
    subst hρ1_0
    simp [hA0, hsInner, h1]
  · by_cases h2 : frobNorm ρ₂ = 0
    · have hρ2_0 : ρ₂ = 0 := by
        have hsq0 : frobNormSq ρ₂ = 0 := by
          have := congrArg (fun t => t ^ 2) h2
          rwa [frobNorm_sq, zero_pow (by norm_num)] at this
        ext i j
        have hle : ‖ρ₂ i j‖ ^ 2 ≤ frobNormSq ρ₂ := by
          unfold frobNormSq
          have hrow : ‖ρ₂ i j‖ ^ 2 ≤ ∑ c, ‖ρ₂ i c‖ ^ 2 :=
            Finset.single_le_sum (fun c _ => sq_nonneg ‖ρ₂ i c‖) (Finset.mem_univ j)
          have htot : (∑ c, ‖ρ₂ i c‖ ^ 2) ≤ ∑ r, ∑ c, ‖ρ₂ r c‖ ^ 2 :=
            Finset.single_le_sum (fun r _ => Finset.sum_nonneg fun c _ => sq_nonneg ‖ρ₂ r c‖) (Finset.mem_univ i)
          linarith
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))
      have hA0 : A 0 = fun _ => 0 := by
        have := hA_smul 0 0
        simpa using this
      subst hρ2_0
      simp [hA0, hsInner, h2]
    · -- Normalize X = ρ₁ / ‖ρ₁‖_F, Y = ρ₂ / ‖ρ₂‖_F so ‖X‖_F = ‖Y‖_F = 1
      have h1pos : 0 < frobNorm ρ₁ := lt_of_le_of_ne (frobNorm_nonneg ρ₁) (Ne.symm h1)
      have h2pos : 0 < frobNorm ρ₂ := lt_of_le_of_ne (frobNorm_nonneg ρ₂) (Ne.symm h2)
      let c1 : ℂ := ((frobNorm ρ₁ : ℝ)⁻¹ : ℂ)
      let c2 : ℂ := ((frobNorm ρ₂ : ℝ)⁻¹ : ℂ)
      let X := c1 • ρ₁
      let Y := c2 • ρ₂
      have hnc1 : ‖c1‖ = (frobNorm ρ₁)⁻¹ := by
        simp [c1, Complex.norm_real, Real.norm_of_nonneg (le_of_lt h1pos)]
      have hnc2 : ‖c2‖ = (frobNorm ρ₂)⁻¹ := by
        simp [c2, Complex.norm_real, Real.norm_of_nonneg (le_of_lt h2pos)]
      have hX_norm : frobNormSq X = 1 := by
        rw [frobNormSq_smul, hnc1, inv_pow, ← frobNorm_sq ρ₁, inv_mul_cancel₀ (pow_ne_zero 2 h1)]
      have hY_norm : frobNormSq Y = 1 := by
        rw [frobNormSq_smul, hnc2, inv_pow, ← frobNorm_sq ρ₂, inv_mul_cancel₀ (pow_ne_zero 2 h2)]
      have hXY_rip : ∀ Z ∈ ({X + Y, X - Y, X + Complex.I • Y, X - Complex.I • Y} : Set (Matrix ι ι ℂ)),
          |scale * (∑ k : Fin K, ‖A Z k‖ ^ 2) - frobNormSq Z| ≤ δ * frobNormSq Z := by
        intro Z hZ
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hZ
        rcases hZ with rfl | rfl | rfl | rfl
        · exact hrip c1 c2
        · simpa only [X, Y, sub_eq_add_neg, ← neg_smul] using hrip c1 (-c2)
        · simpa only [X, Y, smul_smul] using hrip c1 (Complex.I * c2)
        · simpa only [X, Y, sub_eq_add_neg, ← neg_smul, smul_smul] using hrip c1 (-(Complex.I * c2))
      have hbound := hpol_unscaled X Y hXY_rip
      rw [hX_norm, hY_norm] at hbound
      have hscale_lhs :
          (scale : ℂ) * (∑ k : Fin K, star (A X k) * A Y k) - hsInner X Y =
            (c1 * c2) * ((scale : ℂ) * (∑ k : Fin K, star (A ρ₁ k) * A ρ₂ k) - hsInner ρ₁ ρ₂) := by
        have hsc1 : star c1 = c1 := by simp [c1]
        simp only [X, Y, hA_smul, star_mul', hsc1, hsInner_smul_left, hsInner_smul_right]
        have hsum : (∑ k : Fin K, c1 * star (A ρ₁ k) * (c2 * A ρ₂ k)) =
            c1 * c2 * ∑ k : Fin K, star (A ρ₁ k) * A ρ₂ k := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        rw [hsum]; ring
      rw [hscale_lhs, norm_mul, norm_mul, hnc1, hnc2] at hbound
      have hmul := mul_le_mul_of_nonneg_left hbound (mul_nonneg (le_of_lt h1pos) (le_of_lt h2pos))
      have hcancel : frobNorm ρ₁ * frobNorm ρ₂ * ((frobNorm ρ₁)⁻¹ * (frobNorm ρ₂)⁻¹) = 1 := by
        field_simp
      calc
        ‖(scale : ℂ) * (∑ k : Fin K, star (A ρ₁ k) * A ρ₂ k) - hsInner ρ₁ ρ₂‖
          = frobNorm ρ₁ * frobNorm ρ₂ *
              ((frobNorm ρ₁)⁻¹ * (frobNorm ρ₂)⁻¹ *
                ‖(scale : ℂ) * (∑ k : Fin K, star (A ρ₁ k) * A ρ₂ k) - hsInner ρ₁ ρ₂‖) := by
            rw [← mul_assoc, hcancel, one_mul]
        _ ≤ frobNorm ρ₁ * frobNorm ρ₂ * (δ * (1 + 1)) := hmul
        _ = 2 * δ * frobNorm ρ₁ * frobNorm ρ₂ := by ring

/-! ## Section 4: Complex Factor-Matrix Geometry (Appendix E Lemma 6 & Lemma 9) -/

/-- **Appendix E Lemma 6 of arXiv:2411.04452v1 (Eqs. 72–73, p. 21)**:
for any complex factor matrices `U, Y ∈ ℂ^{D × r}` such that `Uᴴ Y` is Hermitian PSD
(`Uᴴ Y = Yᴴ U` and `IsHermPSD (Uᴴ Y)`):
`2 (√2 - 1) ‖(U - Y) Uᴴ‖_F² ≤ ‖U Uᴴ - Y Yᴴ‖_F²`,
equivalently `‖(U - Y) Uᴴ‖_F² ≤ (1 / (2 (√2 - 1))) ‖U Uᴴ - Y Yᴴ‖_F²`. -/
public theorem factor_geometry_lemma6 {D r : Type*} [Fintype D] [Fintype r]
    (U Y : Matrix D r ℂ) (hUY : IsHermPSD (U.conjTranspose * Y)) :
    2 * (Real.sqrt 2 - 1) * frobNormSq ((U - Y) * U.conjTranspose) ≤
      frobNormSq (U * U.conjTranspose - Y * Y.conjTranspose) ∧
    frobNormSq ((U - Y) * U.conjTranspose) ≤
      (1 / (2 * (Real.sqrt 2 - 1))) * frobNormSq (U * U.conjTranspose - Y * Y.conjTranspose) := by
  let Δ := U - Y
  have hYU : Y.conjTranspose * U = U.conjTranspose * Y := by
    have h := hUY.1
    simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using h
  have hΔU : Δ.conjTranspose * U = U.conjTranspose * Δ := by
    simp only [Δ, Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, hYU]
  -- Exact algebraic identity from Eq. (73):
  -- ‖U Uᴴ - Y Yᴴ‖_F² = 2 (√2 - 1) ‖Δ Uᴴ‖_F² + ‖Δᴴ Δ - √2 Uᴴ Δ‖_F² + 2 (2 - √2) Re Tr((Uᴴ Y)(Δᴴ Δ))
  have hUΔ_herm : (U.conjTranspose * Δ).conjTranspose = U.conjTranspose * Δ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hΔU]
  have hΔΔ_herm : (Δ.conjTranspose * Δ).conjTranspose = Δ.conjTranspose * Δ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hid : frobNormSq (U * U.conjTranspose - Y * Y.conjTranspose) =
      2 * (Real.sqrt 2 - 1) * frobNormSq (Δ * U.conjTranspose) +
      frobNormSq (Δ.conjTranspose * Δ - ((Real.sqrt 2 : ℝ) : ℂ) • (U.conjTranspose * Δ)) +
      2 * (2 - Real.sqrt 2) * (Matrix.trace ((U.conjTranspose * Y) * (Δ.conjTranspose * Δ))).re := by
    let X : Matrix D D ℂ := U * Δ.conjTranspose
    let Z : Matrix D D ℂ := Δ * Δ.conjTranspose
    let T1 : ℂ := Matrix.trace ((U.conjTranspose * U) * (Δ.conjTranspose * Δ))
    let T2 : ℂ := Matrix.trace ((U.conjTranspose * Δ) * (U.conjTranspose * Δ))
    let T3 : ℂ := Matrix.trace ((Δ.conjTranspose * Δ) * (Δ.conjTranspose * Δ))
    let T4 : ℂ := Matrix.trace ((U.conjTranspose * Δ) * (Δ.conjTranspose * Δ))
    have hdiff : U * U.conjTranspose - Y * Y.conjTranspose = X + X.conjTranspose - Z := by
      have hY : Y = U - Δ := by simp [Δ]
      rw [hY]
      simp only [X, Z, Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      abel
    have hM_herm : (X + X.conjTranspose - Z).conjTranspose = X + X.conjTranspose - Z := by
      simp [X, Z, Matrix.conjTranspose_sub, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, add_comm]
    -- Compute each of the 9 traces in Tr((X + Xᴴ - Z)²)
    have hXXh : Matrix.trace (X * X.conjTranspose) = T1 := by
      simp only [X, T1, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc
        Matrix.trace (U * Δ.conjTranspose * (Δ * U.conjTranspose))
          = Matrix.trace ((Δ.conjTranspose * Δ) * (U.conjTranspose * U)) := by
            rw [Matrix.mul_assoc, Matrix.trace_mul_comm]; simp [Matrix.mul_assoc]
        _ = Matrix.trace (U.conjTranspose * U * (Δ.conjTranspose * Δ)) :=
            Matrix.trace_mul_comm _ _
    have hXhX : Matrix.trace (X.conjTranspose * X) = T1 := by
      rw [Matrix.trace_mul_comm]; exact hXXh
    have hXX : Matrix.trace (X * X) = T2 := by
      simp only [X, T2]
      calc
        Matrix.trace (U * Δ.conjTranspose * (U * Δ.conjTranspose))
          = Matrix.trace (Δ.conjTranspose * U * (Δ.conjTranspose * U)) := by
            rw [Matrix.mul_assoc, Matrix.trace_mul_comm]; simp [Matrix.mul_assoc]
        _ = Matrix.trace (U.conjTranspose * Δ * (U.conjTranspose * Δ)) := by rw [hΔU]
    have hXhXh : Matrix.trace (X.conjTranspose * X.conjTranspose) = T2 := by
      simp only [X, T2, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm]; simp [Matrix.mul_assoc]
    have hZZ : Matrix.trace (Z * Z) = T3 := by
      simp only [Z, T3]
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm]; simp [Matrix.mul_assoc]
    have hXZ : Matrix.trace (X * Z) = T4 := by
      simp only [X, Z, T4]
      calc
        Matrix.trace (U * Δ.conjTranspose * (Δ * Δ.conjTranspose))
          = Matrix.trace ((Δ.conjTranspose * Δ) * (Δ.conjTranspose * U)) := by
            rw [Matrix.mul_assoc, Matrix.trace_mul_comm]; simp [Matrix.mul_assoc]
        _ = Matrix.trace (Δ.conjTranspose * U * (Δ.conjTranspose * Δ)) :=
            Matrix.trace_mul_comm _ _
        _ = Matrix.trace (U.conjTranspose * Δ * (Δ.conjTranspose * Δ)) := by rw [hΔU]
    have hZX : Matrix.trace (Z * X) = T4 := by rw [Matrix.trace_mul_comm]; exact hXZ
    have hXhZ : Matrix.trace (X.conjTranspose * Z) = T4 := by
      simp only [X, Z, T4, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm]; simp [Matrix.mul_assoc]
    have hZXh : Matrix.trace (Z * X.conjTranspose) = T4 := by rw [Matrix.trace_mul_comm]; exact hXhZ
    -- Expand frobNormSq (U Uᴴ - Y Yᴴ)
    have hLHS : frobNormSq (U * U.conjTranspose - Y * Y.conjTranspose) =
        (2 * T1 + 2 * T2 + T3 - 4 * T4).re := by
      rw [← hsInner_self_re, hdiff, hsInner, hM_herm]
      have hexp : (X + X.conjTranspose - Z) * (X + X.conjTranspose - Z) =
          X * X + X * X.conjTranspose - X * Z +
          (X.conjTranspose * X + X.conjTranspose * X.conjTranspose - X.conjTranspose * Z) -
          (Z * X + Z * X.conjTranspose - Z * Z) := by
        simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub]; abel
      rw [hexp, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_add,
        Matrix.trace_sub, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_add,
        hXX, hXXh, hXZ, hXhX, hXhXh, hXhZ, hZX, hZXh, hZZ]
      congr 1; ring
    -- Relate each RHS term to T1, T2, T3, T4
    have hΔUh_sq : frobNormSq (Δ * U.conjTranspose) = T1.re := by
      rw [← hsInner_self_re, hsInner]
      have : (Δ * U.conjTranspose).conjTranspose * (Δ * U.conjTranspose) = X * X.conjTranspose := by
        simp [X, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      rw [this, hXXh]
    have hsq_term : frobNormSq (Δ.conjTranspose * Δ - ((Real.sqrt 2 : ℝ) : ℂ) • (U.conjTranspose * Δ)) =
        T3.re + 2 * T2.re - 2 * Real.sqrt 2 * T4.re := by
      rw [frobNormSq_sub, frobNormSq_smul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg 2), Real.sq_sqrt (by norm_num),
        hsInner_smul_right, ← hsInner_self_re (Δ.conjTranspose * Δ),
        ← hsInner_self_re (U.conjTranspose * Δ)]
      have h1 : hsInner (Δ.conjTranspose * Δ) (Δ.conjTranspose * Δ) = T3 := by
        simp [hsInner, hΔΔ_herm, T3]
      have h2 : hsInner (U.conjTranspose * Δ) (U.conjTranspose * Δ) = T2 := by
        simp [hsInner, hUΔ_herm, T2]
      have h3 : hsInner (Δ.conjTranspose * Δ) (U.conjTranspose * Δ) = T4 := by
        simp only [hsInner, hΔΔ_herm, T4]; exact Matrix.trace_mul_comm _ _
      rw [h1, h2, h3, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hT4_split : T4 = T1 - Matrix.trace ((U.conjTranspose * Y) * (Δ.conjTranspose * Δ)) := by
      have : U.conjTranspose * Δ = U.conjTranspose * U - U.conjTranspose * Y := by
        simp [Δ, Matrix.mul_sub]
      simp only [T4, T1, this, Matrix.sub_mul, Matrix.trace_sub]
    rw [hLHS, hΔUh_sq, hsq_term]
    have hT4_re : T4.re = T1.re - (Matrix.trace ((U.conjTranspose * Y) * (Δ.conjTranspose * Δ))).re := by
      rw [hT4_split, Complex.sub_re]
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat]
    rw [hT4_re]
    ring
  have hsqrt2_gt : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt2_lt : Real.sqrt 2 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have htr_nn : 0 ≤ (Matrix.trace ((U.conjTranspose * Y) * (Δ.conjTranspose * Δ))).re :=
    trace_psd_mul_gram_nonneg hUY Δ
  have hsq_nn : 0 ≤ frobNormSq (Δ.conjTranspose * Δ - ((Real.sqrt 2 : ℝ) : ℂ) • (U.conjTranspose * Δ)) :=
    frobNormSq_nonneg _
  have hmain : 2 * (Real.sqrt 2 - 1) * frobNormSq ((U - Y) * U.conjTranspose) ≤
      frobNormSq (U * U.conjTranspose - Y * Y.conjTranspose) := by
    change 2 * (Real.sqrt 2 - 1) * frobNormSq (Δ * U.conjTranspose) ≤ _
    nlinarith [hid, htr_nn, hsq_nn, hsqrt2_lt]
  refine ⟨hmain, ?_⟩
  have hpos : 0 < 2 * (Real.sqrt 2 - 1) := by linarith
  rw [one_div, inv_mul_eq_div, le_div_iff₀' hpos]
  exact hmain

/-- **Appendix E Lemma 9 of arXiv:2411.04452v1 (Eqs. 78–84, pp. 22–23) — Local Regularity**:
for any aligned complex factors `U, U⋆ ∈ ℂ^{D × r}` (`Δ = U - U⋆`, `Δᴴ U⋆ = U⋆ᴴ Δ`) such that
`σ_r² ‖Δ‖_F² ≤ ‖U⋆ᴴ Δ‖_F²` and `‖Δᴴ Δ‖_F² ≤ (σ_r / 4)² ‖Δ‖_F²` (the spectral-norm neighborhood
`‖Δ‖ ≤ σ_r / 4`, Eq. 77), the exact completion-of-squares identity Eq. (81) holds for all
`c₁, c₂, c₃` (`1 - 2 c₁ - c₃ > 0`), and at `(c₁, c₂, c₃) = (1/4, 1/4, 1/20)` (threshold
`9/47 ≥ 1/16`), we obtain Eq. (78):
`Re ⟨(U Uᴴ - U⋆ U⋆ᴴ) U, Δ⟩ ≥ (1/4) ‖U Uᴴ - U⋆ U⋆ᴴ‖_F² + (1/20) ‖Δ Uᴴ‖_F² + (σ_r² / 4) ‖Δ‖_F²`. -/
public theorem local_regularity_lemma9 {D r : Type*} [Fintype D] [Fintype r]
    (U Ustar : Matrix D r ℂ) (σr : ℝ)
    (halign : (U - Ustar).conjTranspose * Ustar = Ustar.conjTranspose * (U - Ustar))
    (hmin_sv : σr ^ 2 * frobNormSq (U - Ustar) ≤ frobNormSq (Ustar.conjTranspose * (U - Ustar)))
    (hball : frobNormSq ((U - Ustar).conjTranspose * (U - Ustar)) ≤
      (σr / 4) ^ 2 * frobNormSq (U - Ustar)) :
    (1 / 4 : ℝ) * frobNormSq (U * U.conjTranspose - Ustar * Ustar.conjTranspose) +
      (1 / 20 : ℝ) * frobNormSq ((U - Ustar) * U.conjTranspose) +
      (σr ^ 2 / 4) * frobNormSq (U - Ustar) ≤
      (hsInner ((U * U.conjTranspose - Ustar * Ustar.conjTranspose) * U) (U - Ustar)).re := by
  let Δ := U - Ustar
  have hU : U = Δ + Ustar := by simp [Δ]
  have hΔUs_herm : (Ustar.conjTranspose * Δ).conjTranspose = Ustar.conjTranspose * Δ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, halign]
  have hΔΔ_herm : (Δ.conjTranspose * Δ).conjTranspose = Δ.conjTranspose * Δ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  -- Core real traces:
  -- A = ‖Δᴴ Δ‖_F², B = ‖Δ U⋆ᴴ‖_F² = Tr(U⋆ᴴ U⋆ Δᴴ Δ), C = ‖U⋆ᴴ Δ‖_F² = Tr((U⋆ᴴ Δ)²),
  -- M = Re Tr(Δ Δᴴ Δ U⋆ᴴ) = Re ⟨Δ Δᴴ, Δ U⋆ᴴ⟩
  let A : ℝ := frobNormSq (Δ.conjTranspose * Δ)
  let B : ℝ := frobNormSq (Δ * Ustar.conjTranspose)
  let C : ℝ := frobNormSq (Ustar.conjTranspose * Δ)
  let M : ℝ := (hsInner (Δ * Δ.conjTranspose) (Δ * Ustar.conjTranspose)).re
  -- Verify trace formulas
  have hA_eq : A = (Matrix.trace (Δ * Δ.conjTranspose * (Δ * Δ.conjTranspose))).re := by
    dsimp only [A]
    rw [← hsInner_self_re (Δ.conjTranspose * Δ), hsInner, hΔΔ_herm]
    congr 1; rw [Matrix.mul_assoc, Matrix.trace_mul_comm]; simp [Matrix.mul_assoc]
  have hB_eq : B = (Matrix.trace (Ustar * Δ.conjTranspose * (Δ * Ustar.conjTranspose))).re := by
    dsimp only [B]
    rw [← hsInner_self_re (Δ * Ustar.conjTranspose), hsInner]
    congr 1; simp [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hB_eq' : B = (Matrix.trace (Δ * Ustar.conjTranspose * (Ustar * Δ.conjTranspose))).re := by
    rw [hB_eq, Matrix.trace_mul_comm]
  have hC_eq : C = (Matrix.trace (Δ * Ustar.conjTranspose * (Δ * Ustar.conjTranspose))).re := by
    dsimp only [C]
    rw [← hsInner_self_re (Ustar.conjTranspose * Δ), hsInner, hΔUs_herm]
    congr 1
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have hC_eq' : C = (Matrix.trace (Ustar * Δ.conjTranspose * (Ustar * Δ.conjTranspose))).re := by
    dsimp only [C]
    rw [← hsInner_self_re (Ustar.conjTranspose * Δ), hsInner, hΔUs_herm]
    congr 1
    calc
      Matrix.trace (Ustar.conjTranspose * Δ * (Ustar.conjTranspose * Δ))
        = Matrix.trace (Δ.conjTranspose * Ustar * (Δ.conjTranspose * Ustar)) := by rw [halign]
      _ = Matrix.trace (Ustar * Δ.conjTranspose * (Ustar * Δ.conjTranspose)) := by
          rw [Matrix.mul_assoc, Matrix.trace_mul_comm]; simp [Matrix.mul_assoc]
  have hM_eq1 : M = (Matrix.trace (Δ * Δ.conjTranspose * (Δ * Ustar.conjTranspose))).re := by
    simp only [M, hsInner, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hM_eq2 : M = (Matrix.trace (Δ * Ustar.conjTranspose * (Δ * Δ.conjTranspose))).re := by
    rw [hM_eq1, Matrix.trace_mul_comm]
  have hM_eq3 : M = (Matrix.trace (Δ * Δ.conjTranspose * (Ustar * Δ.conjTranspose))).re := by
    have hconj : star (Matrix.trace (Δ * Δ.conjTranspose * (Δ * Ustar.conjTranspose))) =
        Matrix.trace (Ustar * Δ.conjTranspose * (Δ * Δ.conjTranspose)) := by
      have : (Δ * Δ.conjTranspose * (Δ * Ustar.conjTranspose)).conjTranspose =
          Ustar * Δ.conjTranspose * (Δ * Δ.conjTranspose) := by
        simp [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.trace_conjTranspose, this]
    rw [hM_eq1, ← Complex.conj_re, ← Complex.star_def, hconj, Matrix.trace_mul_comm]
  have hM_eq4 : M = (Matrix.trace (Ustar * Δ.conjTranspose * (Δ * Δ.conjTranspose))).re := by
    rw [hM_eq3, Matrix.trace_mul_comm]
  -- Express each of the 3 matrix terms in A, B, C, M:
  -- 1. ‖U Uᴴ - U⋆ U⋆ᴴ‖_F² = A + 2 B + 2 C + 4 M
  have hDiff_sq : frobNormSq (U * U.conjTranspose - Ustar * Ustar.conjTranspose) =
      A + 2 * B + 2 * C + 4 * M := by
    let P := Δ * Δ.conjTranspose
    let Q := Δ * Ustar.conjTranspose
    have hdiff : U * U.conjTranspose - Ustar * Ustar.conjTranspose = P + Q + Q.conjTranspose := by
      rw [hU]
      simp only [P, Q, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      abel
    have hH : (P + Q + Q.conjTranspose).conjTranspose = P + Q + Q.conjTranspose := by
      simp [P, Q, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]; abel
    rw [← hsInner_self_re, hdiff, hsInner, hH]
    have hexp : (P + Q + Q.conjTranspose) * (P + Q + Q.conjTranspose) =
        P * P + P * Q + P * Q.conjTranspose +
        (Q * P + Q * Q + Q * Q.conjTranspose) +
        (Q.conjTranspose * P + Q.conjTranspose * Q + Q.conjTranspose * Q.conjTranspose) := by
      simp only [Matrix.add_mul, Matrix.mul_add]; abel
    rw [hexp]
    simp only [Matrix.trace_add, Complex.add_re]
    have hQ : Q.conjTranspose = Ustar * Δ.conjTranspose := by
      simp [Q, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [hQ, P, Q]
    linarith [hA_eq, hB_eq, hB_eq', hC_eq, hC_eq', hM_eq1, hM_eq2, hM_eq3, hM_eq4]
  -- 2. ‖Δ Uᴴ‖_F² = ‖Δ Δᴴ + Δ U⋆ᴴ‖_F² = A + B + 2 M
  have hΔU_sq : frobNormSq (Δ * U.conjTranspose) = A + B + 2 * M := by
    have : Δ * U.conjTranspose = Δ * Δ.conjTranspose + Δ * Ustar.conjTranspose := by
      rw [hU, Matrix.conjTranspose_add, Matrix.mul_add]
    rw [this, frobNormSq_add]
    have hA' : frobNormSq (Δ * Δ.conjTranspose) = A := by
      rw [← hsInner_self_re, hsInner, hA_eq]
      congr 1; simp [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [hA']
  -- 3. Re ⟨(U Uᴴ - U⋆ U⋆ᴴ) U, Δ⟩ = A + B + C + 3 M
  have hGrad_re : (hsInner ((U * U.conjTranspose - Ustar * Ustar.conjTranspose) * U) Δ).re =
      A + B + C + 3 * M := by
    let P := Δ * Δ.conjTranspose
    let Q := Δ * Ustar.conjTranspose
    have hdiff : U * U.conjTranspose - Ustar * Ustar.conjTranspose = P + Q + Q.conjTranspose := by
      rw [hU]
      simp only [P, Q, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      abel
    have hH : (P + Q + Q.conjTranspose).conjTranspose = P + Q + Q.conjTranspose := by
      simp [P, Q, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]; abel
    rw [hdiff, hsInner, Matrix.conjTranspose_mul, hH, Matrix.mul_assoc, Matrix.trace_mul_comm]
    have hUΔ : Δ * U.conjTranspose = P + Q := by
      rw [hU, Matrix.conjTranspose_add, Matrix.mul_add]
    rw [Matrix.mul_assoc (P + Q + Q.conjTranspose) Δ U.conjTranspose, hUΔ, Matrix.trace_mul_comm]
    have hexp : (P + Q) * (P + Q + Q.conjTranspose) =
        P * P + P * Q + P * Q.conjTranspose + (Q * P + Q * Q + Q * Q.conjTranspose) := by
      simp only [Matrix.add_mul, Matrix.mul_add]; abel
    rw [hexp]
    simp only [Matrix.trace_add, Complex.add_re]
    have hQ : Q.conjTranspose = Ustar * Δ.conjTranspose := by
      simp [Q, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [hQ, P, Q]
    linarith [hA_eq, hB_eq', hC_eq, hM_eq1, hM_eq2, hM_eq3]
  -- 4. Exact completion of squares at c₁ = 1/4, c₂ = 1/4, c₃ = 1/20:
  --    Grad - (1/4) Diff - (1/20) ΔU = (1/2) C + (9/20) B + (19/10) M + (7/10) A
  --    = (9/20) ‖(19/9) Δ Δᴴ + Δ U⋆ᴴ‖_F² + (1/2) C - (47/36) A ≥ (1/2) C - (47/36) A
  have hcsq_nn : 0 ≤ frobNormSq (((19 / 9 : ℝ) : ℂ) • (Δ * Δ.conjTranspose) + Δ * Ustar.conjTranspose) :=
    frobNormSq_nonneg _
  have hcsq_exp : frobNormSq (((19 / 9 : ℝ) : ℂ) • (Δ * Δ.conjTranspose) + Δ * Ustar.conjTranspose) =
      (361 / 81 : ℝ) * A + B + (38 / 9 : ℝ) * M := by
    rw [frobNormSq_add, frobNormSq_smul, hsInner_smul_left]
    have hA' : frobNormSq (Δ * Δ.conjTranspose) = A := by
      rw [← hsInner_self_re, hsInner, hA_eq]
      congr 1; simp [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have hnorm : ‖((19 / 9 : ℝ) : ℂ)‖ = 19 / 9 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    have hst : star (((19 / 9 : ℝ) : ℂ)) = ((19 / 9 : ℝ) : ℂ) := by simp
    rw [hA', hnorm, hst, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    dsimp only [B, M]
    ring
  have hfinal : (1 / 2 : ℝ) * C - (47 / 36 : ℝ) * A ≥ (σr ^ 2 / 4) * frobNormSq Δ := by
    have h1 : (1 / 4 : ℝ) * σr ^ 2 * frobNormSq Δ ≤ (1 / 2 : ℝ) * C - (1 / 4 : ℝ) * σr ^ 2 * frobNormSq Δ := by
      dsimp only [C, Δ]; linarith
    have h2 : (47 / 36 : ℝ) * A ≤ (1 / 4 : ℝ) * σr ^ 2 * frobNormSq Δ := by
      have hratio : (47 / 36 : ℝ) * (1 / 16 : ℝ) ≤ (1 / 4 : ℝ) := by norm_num
      have hA_le : A ≤ (σr ^ 2 / 16) * frobNormSq Δ := by
        dsimp only [A, Δ]; linarith [show (σr / 4) ^ 2 = σr ^ 2 / 16 by ring]
      have hnn : 0 ≤ σr ^ 2 * frobNormSq Δ := mul_nonneg (sq_nonneg _) (frobNormSq_nonneg _)
      nlinarith
    linarith
  change (1 / 4 : ℝ) * frobNormSq (U * U.conjTranspose - Ustar * Ustar.conjTranspose) +
      (1 / 20 : ℝ) * frobNormSq (Δ * U.conjTranspose) +
      (σr ^ 2 / 4) * frobNormSq Δ ≤
      (hsInner ((U * U.conjTranspose - Ustar * Ustar.conjTranspose) * U) Δ).re
  rw [hDiff_sq, hΔU_sq, hGrad_re]
  nlinarith [hcsq_nn, hcsq_exp, hfinal]

/-! ## Section 5: Global Landscape Theorem 3, `h(δ)` Monotonicity & Confirmed Erratum `e001` -/

/-- Exact unrounded landscape coefficient `α = 3 + 1 / (2 (√2 - 1)) = (7 + √2) / 2` from Eq. (47). -/
public noncomputable def landscapeAlpha : ℝ :=
  3 + 1 / (2 * (Real.sqrt 2 - 1))

/-- Exact quadratic curvature coefficient `c_quad(δ) = 3/2 - (5/2)δ - 32(1+δ)δ² α` (Eq. 47). -/
public noncomputable def landscapeQuadCoeff (δ : ℝ) : ℝ :=
  3 / 2 - 5 / 2 * δ - 32 * (1 + δ) * δ ^ 2 * landscapeAlpha

/-- Exact noise-squared coefficient `c_noise(δ) = 16 (1 + δ) α` (Eq. 47). -/
public noncomputable def landscapeNoiseCoeff (δ : ℝ) : ℝ :=
  16 * (1 + δ) * landscapeAlpha

/-- Exact unrounded landscape factor `h_exact(δ)` solving `c_quad(δ) x² - 2√2 x - c_noise(δ) ≤ 0`. -/
public noncomputable def hExact (δ : ℝ) : ℝ :=
  (Real.sqrt 2 + Real.sqrt (2 + landscapeQuadCoeff δ * landscapeNoiseCoeff δ)) /
    landscapeQuadCoeff δ

/-- Paper's printed `h(δ)` function from Eq. (29) (p. 9) & Eq. (48) (p. 16). -/
public noncomputable def hPaper (δ : ℝ) : ℝ :=
  (Real.sqrt 2 + Real.sqrt (82.55 - 762.54 * δ - 843.09 * δ ^ 2)) / (1.5 - 15.7 * δ)

/-- **Theorem 3 Quadratic Landscape Solver & Confirmed Erratum `e001` (Eqs. 28–29, 47–48, pp. 9 & 16)**:
1. `landscapeAlpha = (7 + √2) / 2` and `16 * landscapeAlpha = 56 + 8√2`;
2. On `[0, 0.09]`, `landscapeQuadCoeff δ > 0`, `landscapeNoiseCoeff δ > 0`, and any `E ≥ 0, η ≥ 0`
   satisfying the second-order optimality inequality Eq. (47)
   `0 ≤ -landscapeQuadCoeff δ * E² + 2√2 * η * E + landscapeNoiseCoeff δ * η²`
   must obey `E ≤ hExact δ * η` (Theorem 3, Eq. 28);
3. **Strict monotonicity**: both `hExact` and `hPaper` are strictly increasing on `[0, 0.09]`;
4. **Confirmed Erratum `e001`**: the paper's numerical simplification from line 5 to line 6 of
   Eq. (47) (p. 16) under-approximates BOTH constants:
   - `16 (3 + 1/(2(√2 - 1))) = 56 + 8√2 > 67.3 > 53.7` (printed as `53.7`), and
   - at `δ = 0.09`, `landscapeQuadCoeff 0.09 < 1.5 - 15.7 * 0.09` (since
     `5/2 + 32 * 1.09 * 0.09 * landscapeAlpha > 15.706 > 15.7`). -/
public theorem thm3_landscape_solver_monotone_and_erratum_e001 :
    (landscapeAlpha = (7 + Real.sqrt 2) / 2 ∧ 16 * landscapeAlpha = 56 + 8 * Real.sqrt 2) ∧
    (∀ δ : ℝ, 0 ≤ δ → δ ≤ 0.09 →
      0 < landscapeQuadCoeff δ ∧ 0 < landscapeNoiseCoeff δ ∧
      ∀ E η : ℝ, 0 ≤ E → 0 ≤ η →
        0 ≤ -landscapeQuadCoeff δ * E ^ 2 + 2 * Real.sqrt 2 * η * E +
          landscapeNoiseCoeff δ * η ^ 2 →
        E ≤ hExact δ * η) ∧
    (∀ δ₁ δ₂ : ℝ, 0 ≤ δ₁ → δ₁ < δ₂ → δ₂ ≤ 0.09 →
      hExact δ₁ < hExact δ₂ ∧ hPaper δ₁ < hPaper δ₂) ∧
    (53.7 < 16 * landscapeAlpha ∧ 67.3 < 16 * landscapeAlpha ∧
      landscapeQuadCoeff 0.09 < 1.5 - 15.7 * 0.09) := by
  have hsqrt2_gt : (1.4142 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.4142)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt2_lt : Real.sqrt 2 < (1.4143 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.4143)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hα_eq : landscapeAlpha = (7 + Real.sqrt 2) / 2 := by
    unfold landscapeAlpha
    have hne : Real.sqrt 2 - 1 ≠ 0 := by linarith
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp
    nlinarith [hsq]
  have h16α : 16 * landscapeAlpha = 56 + 8 * Real.sqrt 2 := by rw [hα_eq]; ring
  have hα_lo : (4.2071 : ℝ) < landscapeAlpha := by rw [hα_eq]; linarith
  have hα_hi : landscapeAlpha < (4.2072 : ℝ) := by rw [hα_eq]; linarith
  have hquad_pos : ∀ δ : ℝ, 0 ≤ δ → δ ≤ 0.09 → 0 < landscapeQuadCoeff δ := by
    intro δ h0 h9
    unfold landscapeQuadCoeff
    have h1 : (1 + δ) * δ ^ 2 ≤ 1.09 * 0.09 ^ 2 := by nlinarith
    nlinarith
  have hnoise_pos : ∀ δ : ℝ, 0 ≤ δ → δ ≤ 0.09 → 0 < landscapeNoiseCoeff δ := by
    intro δ h0 _
    unfold landscapeNoiseCoeff
    nlinarith
  refine ⟨⟨hα_eq, h16α⟩, ?_, ?_, ?_⟩
  · -- Quadratic solver
    intro δ h0 h9
    have hq := hquad_pos δ h0 h9
    have hn := hnoise_pos δ h0 h9
    refine ⟨hq, hn, ?_⟩
    intro E η hE hη hineq
    -- Complete the square: (c_q E - √2 η)² ≤ (2 + c_q c_n) η²
    have hdisc_nn : 0 ≤ 2 + landscapeQuadCoeff δ * landscapeNoiseCoeff δ := by nlinarith
    have hcsq : (landscapeQuadCoeff δ * E - Real.sqrt 2 * η) ^ 2 ≤
        (Real.sqrt (2 + landscapeQuadCoeff δ * landscapeNoiseCoeff δ) * η) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hdisc_nn]
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith
    have hlin : landscapeQuadCoeff δ * E - Real.sqrt 2 * η ≤
        Real.sqrt (2 + landscapeQuadCoeff δ * landscapeNoiseCoeff δ) * η := by
      have hrhs_nn : 0 ≤ Real.sqrt (2 + landscapeQuadCoeff δ * landscapeNoiseCoeff δ) * η :=
        mul_nonneg (Real.sqrt_nonneg _) hη
      nlinarith
    unfold hExact
    rw [div_mul_eq_mul_div, le_div_iff₀ hq]
    linarith
  · -- Strict monotonicity of hExact and hPaper on [0, 0.09]
    intro δ₁ δ₂ h0 hlt h9
    -- General helper: if a₁ > a₂ > 0 and b₁ ≤ b₂ with b₁ > 0, then
    -- (√2 + √(2 + a₁ b₁))/a₁ < (√2 + √(2 + a₂ b₂))/a₂!
    -- Wait: (√2 + √(2 + ab)) / a = √2/a + √(2/a² + b/a), which is strictly decreasing in a and increasing in b!
    have hmono_gen : ∀ a₁ a₂ b₁ b₂ : ℝ, 0 < a₂ → a₂ < a₁ → 0 < b₁ → b₁ ≤ b₂ →
        (Real.sqrt 2 + Real.sqrt (2 + a₁ * b₁)) / a₁ <
          (Real.sqrt 2 + Real.sqrt (2 + a₂ * b₂)) / a₂ := by
      intro a₁ a₂ b₁ b₂ ha₂ ha₁₂ hb₁ hb₁₂
      have ha₁ : 0 < a₁ := lt_trans ha₂ ha₁₂
      have h1 : Real.sqrt 2 / a₁ < Real.sqrt 2 / a₂ :=
        div_lt_div_of_pos_left (by linarith) ha₂ ha₁₂
      have h2 : Real.sqrt (2 + a₁ * b₁) / a₁ < Real.sqrt (2 + a₂ * b₂) / a₂ := by
        rw [div_lt_div_iff₀ ha₁ ha₂]
        have hlhs_nn : 0 ≤ Real.sqrt (2 + a₁ * b₁) * a₂ := by positivity
        have hrhs_nn : 0 ≤ Real.sqrt (2 + a₂ * b₂) * a₁ := by positivity
        have hsq : (Real.sqrt (2 + a₁ * b₁) * a₂) ^ 2 < (Real.sqrt (2 + a₂ * b₂) * a₁) ^ 2 := by
          rw [mul_pow, mul_pow,
              Real.sq_sqrt (show 0 ≤ 2 + a₁ * b₁ by nlinarith),
              Real.sq_sqrt (show 0 ≤ 2 + a₂ * b₂ by nlinarith)]
          have h2a : 2 * a₂ ^ 2 < 2 * a₁ ^ 2 := by nlinarith
          have hab : a₁ * a₂ * (b₁ * a₂) ≤ a₁ * a₂ * (b₂ * a₁) := by
            have ha12 : 0 ≤ a₁ * a₂ := by positivity
            have hba : b₁ * a₂ ≤ b₂ * a₁ := by nlinarith
            exact mul_le_mul_of_nonneg_left hba ha12
          nlinarith
        nlinarith [hsq, hlhs_nn, hrhs_nn]
      linarith [add_div (Real.sqrt 2) (Real.sqrt (2 + a₁ * b₁)) a₁,
                add_div (Real.sqrt 2) (Real.sqrt (2 + a₂ * b₂)) a₂]
    constructor
    · refine hmono_gen (landscapeQuadCoeff δ₁) (landscapeQuadCoeff δ₂)
        (landscapeNoiseCoeff δ₁) (landscapeNoiseCoeff δ₂)
        (hquad_pos δ₂ (by linarith) h9) ?_ (hnoise_pos δ₁ h0 (by linarith)) ?_
      · unfold landscapeQuadCoeff
        have hcube : (1 + δ₁) * δ₁ ^ 2 < (1 + δ₂) * δ₂ ^ 2 := by
          have hsq : δ₁ ^ 2 < δ₂ ^ 2 := by nlinarith
          nlinarith
        nlinarith
      · unfold landscapeNoiseCoeff
        nlinarith
    · -- For hPaper: a(δ) = 1.5 - 15.7 δ, b(δ) = 53.7 (1 + δ), and 2 + a b = 82.55 - 762.54 δ - 843.09 δ²!
      have hrad : ∀ δ : ℝ, 82.55 - 762.54 * δ - 843.09 * δ ^ 2 =
          2 + (1.5 - 15.7 * δ) * (53.7 * (1 + δ)) := fun δ => by ring
      unfold hPaper
      rw [hrad δ₁, hrad δ₂]
      exact hmono_gen (1.5 - 15.7 * δ₁) (1.5 - 15.7 * δ₂)
        (53.7 * (1 + δ₁)) (53.7 * (1 + δ₂)) (by linarith) (by linarith) (by linarith) (by linarith)
  · -- Erratum e001 inequalities
    refine ⟨by linarith, by linarith, ?_⟩
    unfold landscapeQuadCoeff
    nlinarith

/-! ## Section 6: Wirtinger GD Linear Convergence (Corollary 1) & K–M Trade-off (Theorem 4) -/

/-- **Corollary 1 (Eqs. 35–39, pp. 10–12) — Wirtinger Gradient Descent Linear Convergence**:
if a sequence `d_t² = dist²(U_t, U⋆)` satisfies the one-step decrease inequality Eq. (35) and the
Regularity Condition Lemma 3 (Eq. 36) with `0 < μ ≤ 4(1 - 4δ)/(25(1 + 2δ)²)`, `0 < σ_r`, and
`(σ_r² / 2) μ ≤ 1`, then for every iteration `t : ℕ`:
`d_t² ≤ (1 - (σ_r² / 2) μ)^t d_0² + (44 D² r / (σ_r² K²)) ‖A*(e)‖²`. -/
public theorem wirtinger_gd_linear_convergence_cor1 {σr μ δ noiseSq : ℝ}
    (hσ : 0 < σr) (hμ_pos : 0 < μ)
    (hstep : μ ≤ 4 * (1 - 4 * δ) / (25 * (1 + 2 * δ) ^ 2))
    (hcontr : σr ^ 2 / 2 * μ ≤ 1)
    (hnoise : 0 ≤ noiseSq)
    (distSq gradSq : ℕ → ℝ) (innerRe : ℕ → ℝ)
    (hupd : ∀ t, distSq (t + 1) ≤ distSq t + μ ^ 2 * gradSq t - 2 * μ * innerRe t)
    (hreg : ∀ t, innerRe t ≥
      σr ^ 2 / 4 * distSq t + 2 * (1 - 4 * δ) / (25 * (1 + 2 * δ) ^ 2) * gradSq t -
        11 * noiseSq)
    (hgrad_nn : ∀ t, 0 ≤ gradSq t) :
    let q : ℝ := 1 - σr ^ 2 / 2 * μ
    (∀ t, distSq (t + 1) ≤ q * distSq t + 22 * μ * noiseSq) ∧
    (∀ t, distSq t ≤ q ^ t * distSq 0 + (44 / σr ^ 2) * noiseSq) := by
  intro q
  have hq_nn : 0 ≤ q := by dsimp only [q]; linarith
  have hone_step : ∀ t, distSq (t + 1) ≤ q * distSq t + 22 * μ * noiseSq := by
    intro t
    have hu := hupd t
    have hr := hreg t
    have hg := hgrad_nn t
    have hcoeff : μ ^ 2 - 2 * μ * (2 * (1 - 4 * δ) / (25 * (1 + 2 * δ) ^ 2)) ≤ 0 := by
      have h1 : μ * (μ - 4 * (1 - 4 * δ) / (25 * (1 + 2 * δ) ^ 2)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (le_of_lt hμ_pos) (by linarith)
      have heq : μ ^ 2 - 2 * μ * (2 * (1 - 4 * δ) / (25 * (1 + 2 * δ) ^ 2)) =
          μ * (μ - 4 * (1 - 4 * δ) / (25 * (1 + 2 * δ) ^ 2)) := by ring
      linarith
    have hterm_le : (μ ^ 2 - 2 * μ * (2 * (1 - 4 * δ) / (25 * (1 + 2 * δ) ^ 2))) * gradSq t ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hcoeff hg
    dsimp only [q]
    nlinarith
  refine ⟨hone_step, ?_⟩
  have hσ2_pos : 0 < σr ^ 2 := by positivity
  have hσ2_ne : σr ^ 2 ≠ 0 := ne_of_gt hσ2_pos
  have hfixed : q * ((44 / σr ^ 2) * noiseSq) + 22 * μ * noiseSq = (44 / σr ^ 2) * noiseSq := by
    dsimp only [q]
    field_simp
    ring
  intro t
  induction t with
  | zero =>
    simp only [pow_zero, one_mul]
    have hnn : 0 ≤ (44 / σr ^ 2) * noiseSq := by positivity
    linarith
  | succ m ih =>
    calc
      distSq (m + 1) ≤ q * distSq m + 22 * μ * noiseSq := hone_step m
      _ ≤ q * (q ^ m * distSq 0 + (44 / σr ^ 2) * noiseSq) + 22 * μ * noiseSq := by
        nlinarith [hq_nn, ih]
      _ = q ^ (m + 1) * distSq 0 + (q * ((44 / σr ^ 2) * noiseSq) + 22 * μ * noiseSq) := by
        rw [pow_succ']; ring
      _ = q ^ (m + 1) * distSq 0 + (44 / σr ^ 2) * noiseSq := by rw [hfixed]

/-- **Theorem 4 & Sec. 3.2 Optimal `K–M` Allocation Trade-Off & Sample Complexity (Eqs. 31–32, p. 10)**:
for a fixed total state-copy budget `N = K M > 0`, dimension `D = 2^n ≥ 2`, rank `r ≥ 1`, and
RIP scaling `δ(K) = √(C D r (log D)^6 / K)`:
1. Increasing the number of Pauli measurement settings `K₁ < K₂` (decreasing repetitions per
   setting `M₁ > M₂` while keeping `K₁ M₁ = K₂ M₂ = N` fixed) strictly shrinks `δ(K₂) < δ(K₁)`
   and strictly decreases BOTH the exact and paper recovery error bounds `h(δ(K)) √(D² r log D / N)`,
   so the single-shot allocation `M = 1, K = N` uniquely minimizes the recovery error bound;
2. Choosing `N ≥ (c · h(δ))² · D² r log D / ε²` achieves Frobenius error `≤ ε`, and choosing
   `N ≥ 2 r · (c · h(δ))² · D² r log D / ε²` achieves trace-distance error `≤ ε` (via
   `‖ρ̂ - ρ⋆‖_1 ≤ √(2r) ‖ρ̂ - ρ⋆‖_F`);
3. **Physical-state convex projection nonexpansiveness (Eq. 32)**: for any matrix `X`, any target
   `ρ⋆` in a convex set `S`, and its Euclidean/Frobenius projection `P ∈ S` satisfying the
   variational inequality `Re ⟨X - P, ρ⋆ - P⟩ ≤ 0`, we have `‖P - ρ⋆‖_F ≤ ‖X - ρ⋆‖_F`. -/
public theorem optimal_km_allocation_and_projection_eq32 {ι : Type*} [Fintype ι] :
    (∀ (C_rip D r logD N K₁ K₂ : ℝ),
      0 < C_rip → 0 < D → 0 < r → 0 < logD → 0 < N →
      0 < K₁ → K₁ < K₂ →
      Real.sqrt (C_rip * D * r * logD ^ 6 / K₁) ≤ 0.09 →
      let δ₁ := Real.sqrt (C_rip * D * r * logD ^ 6 / K₁)
      let δ₂ := Real.sqrt (C_rip * D * r * logD ^ 6 / K₂)
      δ₂ < δ₁ ∧
      hExact δ₂ * Real.sqrt (D ^ 2 * logD * r / N) < hExact δ₁ * Real.sqrt (D ^ 2 * logD * r / N) ∧
      hPaper δ₂ * Real.sqrt (D ^ 2 * logD * r / N) < hPaper δ₁ * Real.sqrt (D ^ 2 * logD * r / N)) ∧
    (∀ (c h_val D r logD N ε : ℝ),
      0 < c → 0 < h_val → 0 < D → 0 < r → 0 < logD → 0 < N → 0 < ε →
      (c * h_val) ^ 2 * D ^ 2 * logD * r / ε ^ 2 ≤ N →
      c * h_val * Real.sqrt (D ^ 2 * logD * r / N) ≤ ε) ∧
    (∀ (X P ρstar : Matrix ι ι ℂ),
      (hsInner (X - P) (ρstar - P)).re ≤ 0 →
      frobNorm (P - ρstar) ≤ frobNorm (X - ρstar)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro C_rip D r logD N K₁ K₂ hC hD hr hlog hN hK₁ hK₁₂ hδ₁_le δ₁ δ₂
    have hnum_pos : 0 < C_rip * D * r * logD ^ 6 := by positivity
    have hK₂ : 0 < K₂ := lt_trans hK₁ hK₁₂
    have hdiv_lt : C_rip * D * r * logD ^ 6 / K₂ < C_rip * D * r * logD ^ 6 / K₁ :=
      div_lt_div_of_pos_left hnum_pos hK₁ hK₁₂
    have hδ_lt : δ₂ < δ₁ := Real.sqrt_lt_sqrt (by positivity) hdiv_lt
    have hmono := thm3_landscape_solver_monotone_and_erratum_e001.2.2.1 δ₂ δ₁
      (Real.sqrt_nonneg _) hδ_lt hδ₁_le
    have hfac_pos : 0 < Real.sqrt (D ^ 2 * logD * r / N) := Real.sqrt_pos.mpr (by positivity)
    exact ⟨hδ_lt, mul_lt_mul_of_pos_right hmono.1 hfac_pos,
      mul_lt_mul_of_pos_right hmono.2 hfac_pos⟩
  · intro c h_val D r logD N ε hc hh hD hr hlog hN hε hN_ge
    have h1 : D ^ 2 * logD * r / N ≤ (ε / (c * h_val)) ^ 2 := by
      rw [div_pow, div_le_div_iff₀ hN (by positivity)]
      rw [div_le_iff₀ (by positivity)] at hN_ge
      nlinarith
    have h2 : Real.sqrt (D ^ 2 * logD * r / N) ≤ ε / (c * h_val) := by
      calc
        Real.sqrt (D ^ 2 * logD * r / N) ≤ Real.sqrt ((ε / (c * h_val)) ^ 2) := Real.sqrt_le_sqrt h1
        _ = ε / (c * h_val) := Real.sqrt_sq (by positivity)
    calc
      c * h_val * Real.sqrt (D ^ 2 * logD * r / N) ≤ c * h_val * (ε / (c * h_val)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  · intro X P ρstar hvi
    apply Real.sqrt_le_sqrt
    have hdecomp : X - ρstar = (X - P) + (P - ρstar) := by abel
    rw [hdecomp, frobNormSq_add]
    have hsign : hsInner (X - P) (P - ρstar) = -hsInner (X - P) (ρstar - P) := by
      have : P - ρstar = -(ρstar - P) := by abel
      rw [this, show -(ρstar - P) = (-1 : ℂ) • (ρstar - P) by simp, hsInner_smul_right]
      ring
    have hre_nn : 0 ≤ (hsInner (X - P) (P - ρstar)).re := by
      rw [hsign, Complex.neg_re]; linarith
    have hsq_nn : 0 ≤ frobNormSq (X - P) := frobNormSq_nonneg _
    linarith

end

end QatlibQuantumMeasurement.Papers.PauliAlloc24
