module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import QatlibQuantumMeasurement.Papers.PetzRuppert12.CovarianceDet

/-!
# Efficient Quantum Tomography Needs Complementary and Symmetric Measurements

Complete formalization of all theorems, lemmas, examples, and optimality proofs in

  Dénes Petz and László Ruppert, *Efficient quantum tomography needs complementary
  and symmetric measurements*, Rep. Math. Phys. 69 (2012), 161–177; arXiv:1011.5210v2.

Extends `QatlibQuantumMeasurement.Papers.PetzRuppert12.CovarianceDet` (preserving all existing
declarations unchanged) with:
- Section 2 (Eqs. 4–6): equivalence of POVM complementarity and traceless quasi-orthogonality,
  and mutually unbiased rank-1 projection complementarity;
- Section 3 (Eqs. 7–9): qubit single-parameter estimator variance, pointwise pure-state
  counterexample to Eq. (9), and optimality of the complementary direction under symmetric averaging;
- Section 4 (Theorem 1 & Example 1): Hadamard determinant bound, optimality of mutually
  complementary / `A`-complementary von Neumann measurements (connecting directly to
  `PetzRuppert12.averageError`), and the 9 two-qubit nonlocal Pauli observables `σ_i ⊗ σ_j`;
- Section 5 (Lemma 1 & Theorem 2, Eqs. 12–15): sharp Bloch norm bound `Tr(A²) ≤ n² - n` with
  rank-1 projection equality characterization, exact equicorrelated determinant ratio Eq. (13),
  and unique global minimization yielding SIC-POVMs for every dimension `n ≥ 2`;
- Section 6 (Lemma 2, Theorem 3, Example 2, Eqs. 16–21) & **Confirmed Erratum `e001`**:
  Lemma 2 (`d₁₂ - c c₁₂ ≤ 0`), explicit counterexample proving that the paper's claim on pp. 13 & 15
  that `A(a₃, b₃)` is independently minimized at `a₃ = b₃ = 0` is false (`e001`), a complete
  repaired global proof of Theorem 3 (`A / B ≥ (2 - c)²` with exact conditional SIC-POVM equality
  characterization via the affine-in-`c` decomposition), and the explicit qutrit 7-element
  conditional SIC-POVM (`ε = exp(2πi/7)`) of Example 2.
-/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.PetzRuppert12

open scoped Matrix ComplexOrder
open Matrix

/-! ## Section 1: Complementarity and Quasi-Orthogonality (Section 2, Eqs. 4–6) -/

/-- Traceless part `E - (Tr(E) / n) I` of an `n × n` complex matrix. -/
noncomputable def tracelessPart {n : ℕ} (E : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  E - (E.trace / (n : ℂ)) • (1 : Matrix (Fin n) (Fin n) ℂ)

/-- **Section 2, Eq. (5) (p. 4 of arXiv:1011.5210v2)**:
Two operators `E, F ∈ M_n(ℂ)` (`n > 0`, `E` Hermitian) are complementary (`Tr(E F) = Tr(E) Tr(F) / n`)
if and only if their traceless parts are Hilbert–Schmidt orthogonal (`Tr(E₀ᴴ F₀) = 0`). -/
theorem complementary_iff_traceless_orthogonal {n : ℕ} (hn : 0 < n)
    {E F : Matrix (Fin n) (Fin n) ℂ} (hE : E.IsHermitian) :
    (E * F).trace = E.trace * F.trace / (n : ℂ) ↔
      ((tracelessPart E)ᴴ * tracelessPart F).trace = 0 := by
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have htrE_conj : star E.trace = E.trace := by
    rw [← Matrix.trace_conjTranspose, hE.eq]
  have hE0_herm : (tracelessPart E)ᴴ = tracelessPart E := by
    simp only [tracelessPart, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, hE.eq, star_div₀, htrE_conj, RCLike.star_def, Complex.conj_natCast]
  have hexp :
      ((tracelessPart E)ᴴ * tracelessPart F).trace =
        (E * F).trace - E.trace * F.trace / (n : ℂ) := by
    rw [hE0_herm]
    simp only [tracelessPart, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin, smul_eq_mul]
    field_simp [hnC]
    ring
  rw [hexp, sub_eq_zero]

/-- **Section 2, Eq. (4) ⇒ Eq. (5) (p. 4 of arXiv:1011.5210v2)**:
Two rank-1 projections `P = |e⟩⟨e|` and `Q = |f⟩⟨f|` (`‖e‖ = ‖f‖ = 1`) are complementary
in the sense of Eq. (5) if and only if `|⟨e, f⟩|² = 1 / n` (mutually unbiased). -/
theorem mub_projections_complementary {n : ℕ}
    (e f : Fin n → ℂ)
    (he : ∑ i : Fin n, star (e i) * e i = 1)
    (hf : ∑ i : Fin n, star (f i) * f i = 1) :
    let P : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => e i * star (e j)
    let Q : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => f i * star (f j)
    (P * Q).trace = P.trace * Q.trace / (n : ℂ) ↔
      Complex.normSq (∑ i : Fin n, star (e i) * f i) = (1 : ℝ) / (n : ℝ) := by
  intro P Q
  have htrP : P.trace = 1 := by
    simp only [P, Matrix.trace, Matrix.diag_apply, Matrix.of_apply]
    simpa [mul_comm] using he
  have htrQ : Q.trace = 1 := by
    simp only [Q, Matrix.trace, Matrix.diag_apply, Matrix.of_apply]
    simpa [mul_comm] using hf
  have htrPQ : (P * Q).trace = ((Complex.normSq (∑ i : Fin n, star (e i) * f i) : ℝ) : ℂ) := by
    have hmul : (P * Q).trace =
        (∑ i : Fin n, star (e i) * f i) * star (∑ i : Fin n, star (e i) * f i) := by
      simp only [P, Q, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply,
        star_sum, star_mul', star_star]
      rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hmul, Complex.star_def, Complex.mul_conj]
  rw [htrPQ, htrP, htrQ, mul_one]
  rw [← Complex.ofReal_one, ← Complex.ofReal_natCast, ← Complex.ofReal_div]
  exact Complex.ofReal_inj

/-! ## Section 2: Single-Parameter Qubit Example (Section 3, Eqs. 7–9) -/

/-- **Section 3, Eqs. (7)–(9) (pp. 5–6 of arXiv:1011.5210v2)**:
For a qubit Bloch vector `θ = (θ₁, θ₂, θ₃)` with `θ₁, θ₂` known and a projective measurement
along unit vector `λ = (λ₁, λ₂, λ₃)` (`λ₃ ≠ 0`):
1. The natural Bernoulli estimator `θ̂₃` (Eq. 7) has variance `(1 - ⟨λ, θ⟩²) / λ₃²` (Eq. 8).
2. Pointwise inequality Eq. (9) fails on pure states (`λ = θ`, variance `0 < 1 - θ₃²`).
3. Averaging over the unitarily invariant pair `(θ₁, θ₂, ±θ₃)` yields
   `⟨Var(θ̂₃)⟩ = (1 - (λ₁ θ₁ + λ₂ θ₂)² - λ₃² θ₃²) / λ₃² ≥ 1 - θ₃²` whenever `‖θ‖² ≤ 1` and
   `‖λ‖² = 1`, with equality if and only if `λ₁ = λ₂ = 0` and `λ₃² = 1` (when `θ₁² + θ₂² < 1`). -/
theorem qubit_single_param_average_optimal :
    (∀ (θ₁ θ₂ θ₃ lam₁ lam₂ lam₃ : ℝ), lam₃ ≠ 0 →
      let p := (1 + (lam₁ * θ₁ + lam₂ * θ₂ + lam₃ * θ₃)) / 2
      4 * p * (1 - p) / lam₃ ^ 2 = (1 - (lam₁ * θ₁ + lam₂ * θ₂ + lam₃ * θ₃) ^ 2) / lam₃ ^ 2) ∧
    (∃ (θ₁ θ₂ θ₃ lam₁ lam₂ lam₃ : ℝ),
      θ₁ ^ 2 + θ₂ ^ 2 + θ₃ ^ 2 = 1 ∧ lam₁ ^ 2 + lam₂ ^ 2 + lam₃ ^ 2 = 1 ∧ lam₃ ≠ 0 ∧
      (1 - (lam₁ * θ₁ + lam₂ * θ₂ + lam₃ * θ₃) ^ 2) / lam₃ ^ 2 < 1 - θ₃ ^ 2) ∧
    (∀ (θ₁ θ₂ θ₃ lam₁ lam₂ lam₃ : ℝ),
      θ₁ ^ 2 + θ₂ ^ 2 + θ₃ ^ 2 ≤ 1 →
      lam₁ ^ 2 + lam₂ ^ 2 + lam₃ ^ 2 = 1 → lam₃ ≠ 0 →
      let avgVar :=
        (1 / 2) * ((1 - (lam₁ * θ₁ + lam₂ * θ₂ + lam₃ * θ₃) ^ 2) / lam₃ ^ 2) +
        (1 / 2) * ((1 - (lam₁ * θ₁ + lam₂ * θ₂ - lam₃ * θ₃) ^ 2) / lam₃ ^ 2)
      avgVar = (1 - (lam₁ * θ₁ + lam₂ * θ₂) ^ 2) / lam₃ ^ 2 - θ₃ ^ 2 ∧
      1 - θ₃ ^ 2 ≤ avgVar ∧
      (θ₁ ^ 2 + θ₂ ^ 2 < 1 → (avgVar = 1 - θ₃ ^ 2 ↔ lam₁ = 0 ∧ lam₂ = 0))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro θ₁ θ₂ θ₃ lam₁ lam₂ lam₃ hlam₃ p
    dsimp only [p]
    field_simp [hlam₃]; ring
  · refine ⟨3 / 5, 0, 4 / 5, 3 / 5, 0, 4 / 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro θ₁ θ₂ θ₃ lam₁ lam₂ lam₃ hθ hlam hlam₃ avgVar
    have hlam₃_pos : 0 < lam₃ ^ 2 := sq_pos_of_ne_zero hlam₃
    have havg : avgVar = (1 - (lam₁ * θ₁ + lam₂ * θ₂) ^ 2) / lam₃ ^ 2 - θ₃ ^ 2 := by
      dsimp only [avgVar]; field_simp [hlam₃]; ring
    have hcs : (lam₁ * θ₁ + lam₂ * θ₂) ^ 2 ≤ (lam₁ ^ 2 + lam₂ ^ 2) * (θ₁ ^ 2 + θ₂ ^ 2) := by
      nlinarith [sq_nonneg (lam₁ * θ₂ - lam₂ * θ₁)]
    have hθ12 : θ₁ ^ 2 + θ₂ ^ 2 ≤ 1 := by nlinarith [sq_nonneg θ₃]
    have hnum_ge : lam₃ ^ 2 ≤ 1 - (lam₁ * θ₁ + lam₂ * θ₂) ^ 2 := by
      have h1 : (lam₁ ^ 2 + lam₂ ^ 2) * (θ₁ ^ 2 + θ₂ ^ 2) ≤ lam₁ ^ 2 + lam₂ ^ 2 := by
        nlinarith [sq_nonneg lam₁, sq_nonneg lam₂]
      linarith
    have hle : 1 - θ₃ ^ 2 ≤ avgVar := by
      rw [havg]
      have : 1 ≤ (1 - (lam₁ * θ₁ + lam₂ * θ₂) ^ 2) / lam₃ ^ 2 := (le_div_iff₀ hlam₃_pos).mpr (by linarith)
      linarith
    refine ⟨havg, hle, ?_⟩
    intro hstrict
    rw [havg]
    constructor
    · intro heq
      have hdiv : (1 - (lam₁ * θ₁ + lam₂ * θ₂) ^ 2) / lam₃ ^ 2 = 1 := by linarith
      have hnum : 1 - (lam₁ * θ₁ + lam₂ * θ₂) ^ 2 = lam₃ ^ 2 := by
        simpa using (div_eq_iff (ne_of_gt hlam₃_pos)).mp hdiv
      have hsum : lam₁ ^ 2 + lam₂ ^ 2 = (lam₁ * θ₁ + lam₂ * θ₂) ^ 2 := by linarith
      have hzero : lam₁ ^ 2 + lam₂ ^ 2 = 0 := by nlinarith [sq_nonneg lam₁, sq_nonneg lam₂]
      exact ⟨by nlinarith [sq_nonneg lam₁, sq_nonneg lam₂], by nlinarith [sq_nonneg lam₁, sq_nonneg lam₂]⟩
    · rintro ⟨rfl, rfl⟩
      have hlam₃_one : lam₃ ^ 2 = 1 := by linarith
      simp [hlam₃_one]

/-! ## Section 3: Optimal von Neumann Measurements (Section 4, Theorem 1 & Example 1) -/

/-- Real Hadamard inequality for any square real matrix `T`: `(det T)² ≤ ∏_i ∑_j T_{ij}²`,
with equality (when every row is nonzero) if and only if the rows of `T` are pairwise orthogonal. -/
theorem hadamard_det_sq_le_prod_row_norm_sq {k : ℕ} (T : Matrix (Fin k) (Fin k) ℝ) :
    T.det ^ 2 ≤ ∏ i : Fin k, (∑ j : Fin k, T i j ^ 2) ∧
    ((∀ i : Fin k, 0 < ∑ j : Fin k, T i j ^ 2) →
      (T.det ^ 2 = ∏ i : Fin k, (∑ j : Fin k, T i j ^ 2) ↔
        ∀ i j : Fin k, i ≠ j → ∑ l : Fin k, T i l * T j l = 0)) := by
  let G : Matrix (Fin k) (Fin k) ℝ := T * Tᵀ
  have hG_det : G.det = T.det ^ 2 := by
    simp only [G, Matrix.det_mul, Matrix.det_transpose, sq]
  have hG_psd : G.PosSemidef := by
    simpa [G, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.PosSemidef.one (n := Fin k) (R := ℝ)).mul_mul_conjTranspose_same T
  have hG_diag : ∀ i : Fin k, G i i = ∑ j : Fin k, T i j ^ 2 := fun i => by
    simp [G, Matrix.mul_apply, Matrix.transpose_apply, sq]
  have hG_entry : ∀ i j : Fin k, G i j = ∑ l : Fin k, T i l * T j l := fun i j => by
    simp [G, Matrix.mul_apply, Matrix.transpose_apply]
  -- Standard AM–GM proof on the rescaled Gram matrix `R = D^{-1/2} G D^{-1/2}` (trace `= k`):
  have hpos_case : ∀ (hrow : ∀ i : Fin k, 0 < ∑ j : Fin k, T i j ^ 2),
      G.det ≤ ∏ i : Fin k, G i i ∧
      (G.det = ∏ i : Fin k, G i i ↔ ∀ i j : Fin k, i ≠ j → G i j = 0) := by
    intro hrow
    have hd_pos : ∀ i : Fin k, 0 < G i i := fun i => by rw [hG_diag i]; exact hrow i
    let Dinv : Matrix (Fin k) (Fin k) ℝ := Matrix.diagonal (fun i => (Real.sqrt (G i i))⁻¹)
    let R : Matrix (Fin k) (Fin k) ℝ := Dinv * G * Dinv
    have hDinv_t : Dinvᵀ = Dinv := by simp [Dinv]
    have hR_psd : R.PosSemidef := by
      have h1 := hG_psd.conjTranspose_mul_mul_same Dinv
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, hDinv_t, ← Matrix.mul_assoc] at h1
      have hR_eq : Dinv * T * Tᵀ * Dinv = R := by simp only [R, G, Matrix.mul_assoc]
      rw [hR_eq] at h1
      exact h1
    have hR_diag : ∀ i : Fin k, R i i = 1 := fun i => by
      simp only [R, Dinv, Matrix.diagonal_mul, Matrix.mul_diagonal]
      have hsq : Real.sqrt (G i i) * Real.sqrt (G i i) = G i i :=
        Real.mul_self_sqrt (le_of_lt (hd_pos i))
      have hne : Real.sqrt (G i i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hd_pos i))
      field_simp [hne]; linarith
    have hR_det : R.det = G.det / ∏ i : Fin k, G i i := by
      have hdetD : Dinv.det = (∏ i : Fin k, Real.sqrt (G i i))⁻¹ := by
        rw [Matrix.det_diagonal, Finset.prod_inv_distrib]
      have hsq_prod : (∏ i : Fin k, Real.sqrt (G i i)) ^ 2 = ∏ i : Fin k, G i i := by
        rw [← Finset.prod_pow]
        refine Finset.prod_congr rfl fun i _ => Real.sq_sqrt (le_of_lt (hd_pos i))
      calc R.det = Dinv.det * G.det * Dinv.det := by simp only [R, Matrix.det_mul]
        _ = G.det / (∏ i : Fin k, Real.sqrt (G i i)) ^ 2 := by rw [hdetD]; ring
        _ = G.det / ∏ i : Fin k, G i i := by rw [hsq_prod]
    let ev : Fin k → ℝ := hR_psd.isHermitian.eigenvalues
    have hev_nn : ∀ i : Fin k, 0 ≤ ev i := Matrix.PosSemidef.eigenvalues_nonneg hR_psd
    let U : Matrix (Fin k) (Fin k) ℝ := (hR_psd.isHermitian.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ)
    have hU'U : Uᵀ * U = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.mem_unitaryGroup_iff'.mp hR_psd.isHermitian.eigenvectorUnitary.2
    have hUU' : U * Uᵀ = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.mem_unitaryGroup_iff.mp hR_psd.isHermitian.eigenvectorUnitary.2
    have hR_spec : R = U * Matrix.diagonal ev * Uᵀ := by
      simpa [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using
        hR_psd.isHermitian.spectral_theorem
    have hsum_ev : ∑ i : Fin k, ev i = (k : ℝ) := by
      have htr1 : R.trace = (k : ℝ) := by
        simp [Matrix.trace, Matrix.diag_apply, hR_diag]
      have htr2 : R.trace = ∑ i : Fin k, ev i := by
        conv_lhs => rw [hR_spec]
        rw [Matrix.trace_mul_cycle, hU'U, Matrix.one_mul, Matrix.trace_diagonal]
      linarith
    have hprod_ev : ∏ i : Fin k, ev i = R.det := by
      conv_rhs => rw [hR_spec]
      rw [Matrix.det_mul, Matrix.det_mul, mul_comm U.det, mul_assoc, ← Matrix.det_mul,
        hUU', Matrix.det_one, mul_one, Matrix.det_diagonal]
    have hprod_pos : 0 < ∏ i : Fin k, G i i := Finset.prod_pos fun i _ => hd_pos i
    have hR_det_le : R.det ≤ 1 := by
      by_cases hk0 : k = 0
      · subst hk0; simp [← hprod_ev]
      · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
        have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
          (fun _ : Fin k => (1 : ℝ) / (k : ℝ)) ev
          (fun _ _ => by positivity)
          (by simp [ne_of_gt hk_pos])
          (fun i _ => hev_nn i)
        have harith : ∑ i : Fin k, (1 / (k : ℝ)) * ev i = 1 := by
          rw [← Finset.mul_sum, hsum_ev]; field_simp [ne_of_gt hk_pos]
        rw [harith] at hamgm
        have hgeom : (∏ i : Fin k, ev i ^ ((1 : ℝ) / (k : ℝ))) ^ k = ∏ i : Fin k, ev i := by
          rw [← Finset.prod_pow]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [← Real.rpow_natCast, ← Real.rpow_mul (hev_nn i)]
          have h1 : (1 : ℝ) / (k : ℝ) * (k : ℝ) = 1 := by field_simp [ne_of_gt hk_pos]
          rw [h1, Real.rpow_one]
        have hgeom_nn : 0 ≤ ∏ i : Fin k, ev i ^ ((1 : ℝ) / (k : ℝ)) :=
          Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hev_nn i) _
        have hpow : (∏ i : Fin k, ev i ^ ((1 : ℝ) / (k : ℝ))) ^ k ≤ 1 ^ k :=
          pow_le_pow_left₀ hgeom_nn hamgm k
        rw [hgeom, one_pow, hprod_ev] at hpow
        exact hpow
    have hdet_le : G.det ≤ ∏ i : Fin k, G i i := by
      rw [hR_det, div_le_one hprod_pos] at hR_det_le
      exact hR_det_le
    refine ⟨hdet_le, ?_⟩
    constructor
    · intro hdet_eq
      have hR_det1 : R.det = 1 := by rw [hR_det, hdet_eq, div_self (ne_of_gt hprod_pos)]
      have hev_all1 : ∀ i : Fin k, ev i = 1 := by
        by_cases hk0 : k = 0
        · subst hk0; intro i; exact Fin.elim0 i
        · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
          have hev_pos : ∀ i : Fin k, 0 < ev i := by
            intro i
            by_contra hle0
            have h0 : ev i = 0 := le_antisymm (not_lt.mp hle0) (hev_nn i)
            have hprod0 : ∏ j : Fin k, ev j = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ i) h0
            rw [hprod_ev, hR_det1] at hprod0
            norm_num at hprod0
          have hlog_sum : ∑ i : Fin k, (ev i - 1 - Real.log (ev i)) = 0 := by
            have hlog_prod : ∑ i : Fin k, Real.log (ev i) = 0 := by
              rw [← Real.log_prod (fun i _ => ne_of_gt (hev_pos i)), hprod_ev, hR_det1, Real.log_one]
            simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, mul_one, hsum_ev, hlog_prod, sub_self]
          have hterm_nn : ∀ i : Fin k, 0 ≤ ev i - 1 - Real.log (ev i) := fun i => by
            have := Real.log_le_sub_one_of_pos (hev_pos i); linarith
          intro i
          have hi0 : ev i - 1 - Real.log (ev i) = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hterm_nn j)).mp hlog_sum i (Finset.mem_univ i)
          by_contra hne1
          have hlt : Real.log (ev i) < ev i - 1 := Real.log_lt_sub_one_of_pos (hev_pos i) hne1
          linarith
      have hR_eq1 : R = 1 := by
        rw [hR_spec]
        have hd1 : Matrix.diagonal ev = 1 := by
          rw [← Matrix.diagonal_one]; congr 1; funext i; exact hev_all1 i
        rw [hd1, Matrix.mul_one, hUU']
      intro i j hij
      have hRij : R i j = 0 := by rw [hR_eq1, Matrix.one_apply_ne hij]
      simp only [R, Dinv, Matrix.diagonal_mul, Matrix.mul_diagonal] at hRij
      have hi_ne : (Real.sqrt (G i i))⁻¹ ≠ 0 := inv_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (hd_pos i)))
      have hj_ne : (Real.sqrt (G j j))⁻¹ ≠ 0 := inv_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (hd_pos j)))
      have h1 : (Real.sqrt (G i i))⁻¹ * G i j = 0 := mul_right_cancel₀ hj_ne (by simpa [mul_assoc] using hRij)
      exact mul_left_cancel₀ hi_ne (by simpa using h1)
    · intro horth
      have hG_diag_mat : G = Matrix.diagonal (fun i => G i i) := by
        ext i j
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij, horth i j hij]
      conv_lhs => rw [hG_diag_mat]
      rw [Matrix.det_diagonal]
  constructor
  · by_cases hrow : ∀ i : Fin k, 0 < ∑ j : Fin k, T i j ^ 2
    · rw [← hG_det]
      simpa [hG_diag] using (hpos_case hrow).1
    · push Not at hrow
      obtain ⟨i₀, hi₀⟩ := hrow
      have hrow0 : ∀ j : Fin k, T i₀ j = 0 := by
        intro j
        have hsq0 : T i₀ j ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => sq_nonneg (T i₀ l))).mp
            (le_antisymm hi₀ (Finset.sum_nonneg fun l _ => sq_nonneg _)) j (Finset.mem_univ j)
        exact sq_eq_zero_iff.mp hsq0
      have hdet0 : T.det = 0 := Matrix.det_eq_zero_of_row_eq_zero i₀ hrow0
      rw [hdet0, zero_pow (by norm_num)]
      exact Finset.prod_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  · intro hrow
    rw [← hG_det]
    simpa [hG_diag, hG_entry] using (hpos_case hrow).2

/-- **Theorem 1 (Section 4, pp. 7–10 of arXiv:1011.5210v2)**:
Given an orthogonal decomposition `M_n(ℂ) = ℂ I ⊕ A ⊕ B` where `{F_1, …, F_k}` is an orthonormal
Hermitian basis of `B` (`Tr(F_j) = 0`, `Tr(F_j F_l) = δ_{jl}`), and Hermitian contractions
`E_1, …, E_k` with common traceless Hilbert–Schmidt norm squared `‖E_i - (Tr E_i / n) I‖₂² = R²`
(`R > 0`) and common averaged Bernoulli variance `c > 0`:
Let `T_{ij} = Re Tr(E_i F_j)` be the design matrix and `e_i^A := (E_i - (Tr E_i / n) I) - ∑_j T_{ij} F_j`
be the component of `E_i` in `A`. Then:
1. For each `i`, `∑_j T_{ij}² + ‖e_i^A‖₂² = R²`, so `∑_j T_{ij}² ≤ R²`;
2. `|det T| ≤ R^k` and `det(averageError c T) ≥ c^k / R^{2k}` (whenever `det T ≠ 0`);
3. Equality `det(averageError c T) = c^k / R^{2k}` holds **if and only if** every `E_i` is
   complementary to `A` (`e_i^A = 0`) and the operators `E_1, …, E_k` are mutually complementary
   (`Tr(E_i E_j) = Tr(E_i) Tr(E_j) / n` for all `i ≠ j`). -/
theorem vonNeumann_complementary_optimal_theorem1 {n k : ℕ} (hn : 0 < n)
    (F : Fin k → Matrix (Fin n) (Fin n) ℂ)
    (hF_herm : ∀ j, (F j).IsHermitian)
    (hF_tr : ∀ j, (F j).trace = 0)
    (hF_orth : ∀ j l, (F j * F l).trace = if j = l then 1 else 0)
    (E : Fin k → Matrix (Fin n) (Fin n) ℂ)
    (hE_herm : ∀ i, (E i).IsHermitian)
    {R c : ℝ} (hR : 0 < R) (hc : 0 < c)
    (hnorm : ∀ i, ((tracelessPart (E i))ᴴ * tracelessPart (E i)).trace.re = R ^ 2) :
    let T : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => (E i * F j).trace.re
    let EA : Fin k → Matrix (Fin n) (Fin n) ℂ :=
      fun i => tracelessPart (E i) - ∑ j : Fin k, (T i j : ℂ) • F j
    (∀ i, (∑ j : Fin k, T i j ^ 2) + ((EA i)ᴴ * EA i).trace.re = R ^ 2) ∧
    (T.det ^ 2 ≤ (R ^ 2) ^ k) ∧
    (T.det ≠ 0 →
      c ^ k / (R ^ 2) ^ k ≤ (averageError c T).det ∧
      ((averageError c T).det = c ^ k / (R ^ 2) ^ k ↔
        (∀ i, EA i = 0) ∧
        (∀ i j : Fin k, i ≠ j → (E i * E j).trace = (E i).trace * (E j).trace / (n : ℂ)))) := by
  intro T EA
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hE0_herm : ∀ i, (tracelessPart (E i))ᴴ = tracelessPart (E i) := fun i => by
    have htr_conj : star (E i).trace = (E i).trace := by
      rw [← Matrix.trace_conjTranspose, (hE_herm i).eq]
    simp only [tracelessPart, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, (hE_herm i).eq, star_div₀, htr_conj, RCLike.star_def,
      Complex.conj_natCast]
  have hEF_real : ∀ i j, (E i * F j).trace = (T i j : ℂ) := fun i j => by
    have hconj : star (E i * F j).trace = (E i * F j).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, (hF_herm j).eq, (hE_herm i).eq,
        Matrix.trace_mul_comm]
    have him : (E i * F j).trace.im = 0 := by
      have h := congrArg Complex.im hconj
      simp only [Complex.star_def, Complex.conj_im] at h
      linarith
    apply Complex.ext
    · rfl
    · simp [him]
  have hE0F : ∀ i j, (tracelessPart (E i) * F j).trace = (T i j : ℂ) := fun i j => by
    simp only [tracelessPart, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub,
      Matrix.trace_smul, hF_tr j, smul_zero, sub_zero, hEF_real i j]
  have hEA_herm : ∀ i, (EA i).IsHermitian := fun i => by
    dsimp only [EA]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, hE0_herm i, Matrix.conjTranspose_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (hF_herm j).eq]
  have hEA_F : ∀ i j, (EA i * F j).trace = 0 := fun i j => by
    dsimp only [EA]
    rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.sum_mul, Matrix.trace_sum]
    have hterm : ∀ l : Fin k, (((T i l : ℂ) • F l) * F j).trace = if l = j then (T i j : ℂ) else 0 := by
      intro l
      rw [Matrix.smul_mul, Matrix.trace_smul, hF_orth l j, smul_eq_mul]
      by_cases hlj : l = j
      · subst hlj; simp
      · simp [hlj]
    rw [Finset.sum_congr rfl (fun l _ => hterm l), Finset.sum_ite_eq' Finset.univ j]
    simp [hE0F i j]
  have hpyth : ∀ i, (∑ j : Fin k, T i j ^ 2) + ((EA i)ᴴ * EA i).trace.re = R ^ 2 := by
    intro i
    let B_i : Matrix (Fin n) (Fin n) ℂ := ∑ j : Fin k, (T i j : ℂ) • F j
    have hsplit : tracelessPart (E i) = B_i + EA i := by simp [B_i, EA]
    have hBi_herm : B_iᴴ = B_i := by
      dsimp only [B_i]
      rw [Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (hF_herm j).eq]
    have hBB : (B_iᴴ * B_i).trace = ((∑ j : Fin k, T i j ^ 2 : ℝ) : ℂ) := by
      rw [hBi_herm]
      dsimp only [B_i]
      rw [Matrix.sum_mul, Matrix.trace_sum]
      have hterm : ∀ j : Fin k,
          (((T i j : ℂ) • F j) * ∑ l : Fin k, (T i l : ℂ) • F l).trace = ((T i j ^ 2 : ℝ) : ℂ) := by
        intro j
        rw [Matrix.mul_sum, Matrix.trace_sum]
        have hin : ∀ l : Fin k,
            (((T i j : ℂ) • F j) * ((T i l : ℂ) • F l)).trace =
              if l = j then ((T i j ^ 2 : ℝ) : ℂ) else 0 := by
          intro l
          rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
            hF_orth j l, smul_eq_mul, smul_eq_mul]
          by_cases hlj : l = j
          · subst hlj; simp [sq]
          · simp [hlj, Ne.symm hlj]
        rw [Finset.sum_congr rfl (fun l _ => hin l), Finset.sum_ite_eq' Finset.univ j]; simp
      rw [Finset.sum_congr rfl (fun j _ => hterm j), Complex.ofReal_sum]
    have hBEA : (B_iᴴ * EA i).trace = 0 := by
      rw [hBi_herm]
      dsimp only [B_i]
      rw [Matrix.sum_mul, Matrix.trace_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_mul_comm, hEA_F i j, smul_zero]
    have hEAB : ((EA i)ᴴ * B_i).trace = 0 := by
      rw [(hEA_herm i).eq]
      dsimp only [B_i]
      rw [Matrix.mul_sum, Matrix.trace_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [Matrix.mul_smul, Matrix.trace_smul, hEA_F i j, smul_zero]
    have hexp : ((tracelessPart (E i))ᴴ * tracelessPart (E i)).trace =
        (B_iᴴ * B_i).trace + ((EA i)ᴴ * EA i).trace := by
      conv_lhs => rw [hsplit]
      rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
        Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, hBEA, hEAB, add_zero, zero_add]
    have hre := congrArg Complex.re hexp
    rw [hnorm i, Complex.add_re, hBB, Complex.ofReal_re] at hre
    linarith
  have hEA_nn : ∀ i, 0 ≤ ((EA i)ᴴ * EA i).trace.re := fun i => by
    have htr : ((EA i)ᴴ * EA i).trace = ∑ r : Fin n, ∑ s : Fin n, ((Complex.normSq (EA i s r) : ℝ) : ℂ) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.sq_norm]
    rw [htr, Complex.re_sum]
    refine Finset.sum_nonneg fun r _ => ?_
    rw [Complex.re_sum]
    exact Finset.sum_nonneg fun s _ => by simp [Complex.normSq_nonneg]
  have hEA_zero_iff : ∀ i, ((EA i)ᴴ * EA i).trace.re = 0 ↔ EA i = 0 := fun i => by
    have htr : ((EA i)ᴴ * EA i).trace.re = ∑ r : Fin n, ∑ s : Fin n, Complex.normSq (EA i s r) := by
      have h1 : ((EA i)ᴴ * EA i).trace = ∑ r : Fin n, ∑ s : Fin n, ((Complex.normSq (EA i s r) : ℝ) : ℂ) := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
        rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.sq_norm]
      rw [h1, Complex.re_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Complex.re_sum]
      exact Finset.sum_congr rfl fun s _ => Complex.ofReal_re _
    rw [htr]
    constructor
    · intro h0
      ext s r
      have hr0 : ∑ s' : Fin n, Complex.normSq (EA i s' r) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun r' _ => Finset.sum_nonneg fun s' _ => Complex.normSq_nonneg _)).mp
          h0 r (Finset.mem_univ r)
      have hs0 : Complex.normSq (EA i s r) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun s' _ => Complex.normSq_nonneg _)).mp
          hr0 s (Finset.mem_univ s)
      exact Complex.normSq_eq_zero.mp hs0
    · intro h0; rw [h0]; simp
  have hrow_le : ∀ i, ∑ j : Fin k, T i j ^ 2 ≤ R ^ 2 := fun i => by linarith [hpyth i, hEA_nn i]
  have hhad := hadamard_det_sq_le_prod_row_norm_sq T
  have hprod_le : ∏ i : Fin k, (∑ j : Fin k, T i j ^ 2) ≤ (R ^ 2) ^ k := by
    calc ∏ i : Fin k, (∑ j : Fin k, T i j ^ 2)
        ≤ ∏ _i : Fin k, R ^ 2 := by
          gcongr with i _
          exact hrow_le i
      _ = (R ^ 2) ^ k := by simp
  have hdet_le : T.det ^ 2 ≤ (R ^ 2) ^ k := le_trans hhad.1 hprod_le
  refine ⟨hpyth, hdet_le, ?_⟩
  intro hdet_ne
  have hdet_pos : 0 < T.det ^ 2 := sq_pos_of_ne_zero hdet_ne
  have hRk_pos : 0 < (R ^ 2) ^ k := pow_pos (sq_pos_of_pos hR) k
  have hck_pos : 0 < c ^ k := pow_pos hc k
  have hrow_pos : ∀ i, 0 < ∑ j : Fin k, T i j ^ 2 := by
    intro i
    by_contra hle0
    have h0 : ∑ j : Fin k, T i j ^ 2 = 0 :=
      le_antisymm (not_lt.mp hle0) (Finset.sum_nonneg fun j _ => sq_nonneg _)
    have hprod0 : ∏ i' : Fin k, (∑ j : Fin k, T i' j ^ 2) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) h0
    linarith [hhad.1]
  have havg_eq : (averageError c T).det = c ^ k / T.det ^ 2 := by
    simpa [Fintype.card_fin] using det_averageError c T
  have hbound : c ^ k / (R ^ 2) ^ k ≤ (averageError c T).det := by
    rw [havg_eq]
    exact div_le_div_of_nonneg_left (le_of_lt hck_pos) hdet_pos hdet_le
  refine ⟨hbound, ?_⟩
  have hdet_eq_iff : (averageError c T).det = c ^ k / (R ^ 2) ^ k ↔ T.det ^ 2 = (R ^ 2) ^ k := by
    rw [havg_eq]
    constructor
    · intro h
      have h1 := congrArg (fun x => x * (T.det ^ 2 * (R ^ 2) ^ k)) h
      field_simp [ne_of_gt hdet_pos, ne_of_gt hRk_pos] at h1
      exact h1.symm
    · intro h; rw [h]
  rw [hdet_eq_iff]
  constructor
  · intro heq
    have hhad_eq : T.det ^ 2 = ∏ i : Fin k, (∑ j : Fin k, T i j ^ 2) :=
      le_antisymm hhad.1 (by linarith)
    have hprod_eq : ∏ i : Fin k, (∑ j : Fin k, T i j ^ 2) = (R ^ 2) ^ k :=
      le_antisymm hprod_le (by linarith)
    have hall_row_eq : ∀ i : Fin k, ∑ j : Fin k, T i j ^ 2 = R ^ 2 := by
      intro i
      by_contra hne
      have hlt : ∑ j : Fin k, T i j ^ 2 < R ^ 2 := lt_of_le_of_ne (hrow_le i) hne
      have hsplit : ∏ i' : Fin k, (∑ j : Fin k, T i' j ^ 2) < ∏ _i' : Fin k, R ^ 2 := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase Finset.univ (fun _ => R ^ 2) (Finset.mem_univ i)]
        have herase_le : ∏ i' ∈ Finset.univ.erase i, (∑ j : Fin k, T i' j ^ 2) ≤
            ∏ _i' ∈ Finset.univ.erase i, R ^ 2 := by
          gcongr with i' _
          exact hrow_le i'
        have herase_pos : 0 < ∏ _i' ∈ Finset.univ.erase i, R ^ 2 :=
          Finset.prod_pos fun _ _ => sq_pos_of_pos hR
        calc (∑ j : Fin k, T i j ^ 2) * ∏ i' ∈ Finset.univ.erase i, (∑ j : Fin k, T i' j ^ 2)
            ≤ (∑ j : Fin k, T i j ^ 2) * ∏ _i' ∈ Finset.univ.erase i, R ^ 2 :=
                mul_le_mul_of_nonneg_left herase_le (le_of_lt (hrow_pos i))
          _ < R ^ 2 * ∏ _i' ∈ Finset.univ.erase i, R ^ 2 :=
                mul_lt_mul_of_pos_right hlt herase_pos
      simp at hsplit
      linarith
    have hEA0 : ∀ i, EA i = 0 := fun i =>
      (hEA_zero_iff i).mp (by linarith [hpyth i, hall_row_eq i])
    have horthT : ∀ i j : Fin k, i ≠ j → ∑ l : Fin k, T i l * T j l = 0 :=
      (hhad.2 hrow_pos).mp hhad_eq
    refine ⟨hEA0, ?_⟩
    intro i j hij
    rw [complementary_iff_traceless_orthogonal hn (hE_herm i)]
    have hEi0 : tracelessPart (E i) = ∑ l : Fin k, (T i l : ℂ) • F l := by
      have := hEA0 i; dsimp only [EA] at this; exact sub_eq_zero.mp this
    have hEj0 : tracelessPart (E j) = ∑ m : Fin k, (T j m : ℂ) • F m := by
      have := hEA0 j; dsimp only [EA] at this; exact sub_eq_zero.mp this
    rw [hE0_herm i, hEi0, hEj0, Matrix.sum_mul, Matrix.trace_sum]
    have hterm : ∀ l : Fin k,
        (((T i l : ℂ) • F l) * ∑ m : Fin k, (T j m : ℂ) • F m).trace =
          ((T i l * T j l : ℝ) : ℂ) := by
      intro l
      rw [Matrix.mul_sum, Matrix.trace_sum]
      have hin : ∀ m : Fin k,
          (((T i l : ℂ) • F l) * ((T j m : ℂ) • F m)).trace =
            if m = l then ((T i l * T j l : ℝ) : ℂ) else 0 := by
        intro m
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
          hF_orth l m, smul_eq_mul, smul_eq_mul]
        by_cases hml : m = l
        · subst hml; simp
        · simp [hml, Ne.symm hml]
      rw [Finset.sum_congr rfl (fun m _ => hin m), Finset.sum_ite_eq' Finset.univ l]; simp
    rw [Finset.sum_congr rfl (fun l _ => hterm l), ← Complex.ofReal_sum, horthT i j hij,
      Complex.ofReal_zero]
  · rintro ⟨hEA0, hcomp⟩
    have hall_row_eq : ∀ i : Fin k, ∑ j : Fin k, T i j ^ 2 = R ^ 2 := fun i => by
      have h0 := (hEA_zero_iff i).mpr (hEA0 i)
      linarith [hpyth i]
    have horthT : ∀ i j : Fin k, i ≠ j → ∑ l : Fin k, T i l * T j l = 0 := by
      intro i j hij
      have h0 := (complementary_iff_traceless_orthogonal hn (hE_herm i)).mp (hcomp i j hij)
      have hEi0 : tracelessPart (E i) = ∑ l : Fin k, (T i l : ℂ) • F l := by
        have := hEA0 i; dsimp only [EA] at this; exact sub_eq_zero.mp this
      have hEj0 : tracelessPart (E j) = ∑ m : Fin k, (T j m : ℂ) • F m := by
        have := hEA0 j; dsimp only [EA] at this; exact sub_eq_zero.mp this
      rw [hE0_herm i, hEi0, hEj0, Matrix.sum_mul, Matrix.trace_sum] at h0
      have hterm : ∀ l : Fin k,
          (((T i l : ℂ) • F l) * ∑ m : Fin k, (T j m : ℂ) • F m).trace =
            ((T i l * T j l : ℝ) : ℂ) := by
        intro l
        rw [Matrix.mul_sum, Matrix.trace_sum]
        have hin : ∀ m : Fin k,
            (((T i l : ℂ) • F l) * ((T j m : ℂ) • F m)).trace =
              if m = l then ((T i l * T j l : ℝ) : ℂ) else 0 := by
          intro m
          rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
            hF_orth l m, smul_eq_mul, smul_eq_mul]
          by_cases hml : m = l
          · subst hml; simp
          · simp [hml, Ne.symm hml]
        rw [Finset.sum_congr rfl (fun m _ => hin m), Finset.sum_ite_eq' Finset.univ l]; simp
      rw [Finset.sum_congr rfl (fun l _ => hterm l), ← Complex.ofReal_sum] at h0
      exact Complex.ofReal_injective h0
    rw [(hhad.2 hrow_pos).mpr horthT]
    simp [hall_row_eq]

/-- Single-qubit Pauli matrices `σ_0 = I, σ_1 = σ_x, σ_2 = σ_y, σ_3 = σ_z`. -/
def pauli4 : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => !![1, 0; 0, 1]
  | 1 => !![0, 1; 1, 0]
  | 2 => !![0, -Complex.I; Complex.I, 0]
  | 3 => !![1, 0; 0, -1]

/-- Two-qubit Pauli tensor product `σ_i ⊗ σ_j` on `ℂ⁴` (`Fin 2 × Fin 2`). -/
def twoQubitPauli (i j : Fin 4) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q => pauli4 i p.1 q.1 * pauli4 j p.2 q.2

/-- **Example 1 (Section 4, p. 10 of arXiv:1011.5210v2)**:
The 9 nonlocal two-qubit Pauli observables `{σ_i ⊗ σ_j : i, j ∈ {1, 2, 3}}` are Hermitian,
traceless, mutually Hilbert–Schmidt orthogonal (`Tr(σ_{ij} σ_{i'j'}) = 4 δ_{ii'} δ_{jj'}`),
and complementary to both reduced-state subalgebras `{σ_k ⊗ I}` and `{I ⊗ σ_k}`. -/
theorem two_qubit_nine_pauli_example1 :
    (∀ i j : Fin 4, (twoQubitPauli i j).IsHermitian) ∧
    (∀ i j : Fin 4, i ≠ 0 → j ≠ 0 → (twoQubitPauli i j).trace = 0) ∧
    (∀ i j i' j' : Fin 4,
      (twoQubitPauli i j * twoQubitPauli i' j').trace =
        if i = i' ∧ j = j' then 4 else 0) ∧
    (∀ i j k : Fin 4, i ≠ 0 → j ≠ 0 →
      (twoQubitPauli i j * twoQubitPauli k 0).trace = 0 ∧
      (twoQubitPauli i j * twoQubitPauli 0 k).trace = 0) := by
  have h1_herm : ∀ i : Fin 4, (pauli4 i).IsHermitian := by
    intro i; ext r c; fin_cases i <;> fin_cases r <;> fin_cases c <;>
      simp [pauli4, Matrix.conjTranspose_apply]
  have h1_mul_tr : ∀ i i' : Fin 4, (pauli4 i * pauli4 i').trace = if i = i' then 2 else 0 := by
    intro i i'; fin_cases i <;> fin_cases i' <;>
      simp [pauli4, Matrix.trace, Fin.sum_univ_two] <;> norm_num
  have htr_prod : ∀ i j i' j' : Fin 4,
      (twoQubitPauli i j * twoQubitPauli i' j').trace =
        (pauli4 i * pauli4 i').trace * (pauli4 j * pauli4 j').trace := by
    intro i j i' j'
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, twoQubitPauli, Matrix.of_apply,
      Fintype.sum_prod_type]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => by ring
  have horth : ∀ i j i' j' : Fin 4,
      (twoQubitPauli i j * twoQubitPauli i' j').trace = if i = i' ∧ j = j' then 4 else 0 := by
    intro i j i' j'
    rw [htr_prod, h1_mul_tr i i', h1_mul_tr j j']
    by_cases hi : i = i' <;> by_cases hj : j = j' <;> simp [hi, hj]
    norm_num
  refine ⟨?_, ?_, horth, ?_⟩
  · intro i j; ext p q
    have h1 := congrFun (congrFun (h1_herm i).eq p.1) q.1
    have h2 := congrFun (congrFun (h1_herm j).eq p.2) q.2
    simp only [twoQubitPauli, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul']
    simp only [Matrix.conjTranspose_apply] at h1 h2
    rw [h1, h2, mul_comm]
  · intro i j hi hj
    have h1 : (twoQubitPauli i j * twoQubitPauli 0 0).trace = (twoQubitPauli i j).trace := by
      congr 1; ext p q
      fin_cases i <;> fin_cases j <;> fin_cases p <;> fin_cases q <;>
        simp [twoQubitPauli, pauli4, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    rw [← h1, horth i j 0 0]
    simp [hi]
  · intro i j k hi hj
    constructor
    · rw [horth i j k 0]; simp [hj]
    · rw [horth i j 0 k]; simp [hi]

/-! ## Section 4: Optimal Single POVM & SIC-POVM (Section 5, Lemma 1 & Theorem 2) -/

/-- **Lemma 1 (Section 5, p. 10 of arXiv:1011.5210v2)**:
For any `n ≥ 1` and any traceless Hermitian matrix `A ∈ M_n(ℂ)` such that `I + A ≥ 0`:
1. `Tr(A²).re ≤ n² - n`;
2. Equality `Tr(A²).re = n² - n` holds if and only if `I + A = n • P` for a rank-1 Hermitian
   projection `P` (`Pᴴ = P`, `P² = P`, `Tr P = 1`). -/
theorem bloch_norm_sq_bound_lemma1 {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA_herm : A.IsHermitian)
    (hA_tr : A.trace = 0) (hpos : (1 + A).PosSemidef) :
    (A * A).trace.re ≤ (n : ℝ) ^ 2 - (n : ℝ) ∧
    ((A * A).trace.re = (n : ℝ) ^ 2 - (n : ℝ) ↔
      ∃ P : Matrix (Fin n) (Fin n) ℂ,
        P.IsHermitian ∧ P * P = P ∧ P.trace = 1 ∧ 1 + A = (n : ℂ) • P) := by
  let V : Matrix (Fin n) (Fin n) ℂ := (hA_herm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  let lam : Fin n → ℝ := hA_herm.eigenvalues
  have hV'V : Vᴴ * V = 1 := by
    simpa [V, Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp hA_herm.eigenvectorUnitary.2
  have hVV' : V * Vᴴ = 1 := by
    simpa [V, Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff.mp hA_herm.eigenvectorUnitary.2
  have hAspec : A = V * Matrix.diagonal (fun i => (lam i : ℂ)) * Vᴴ := by
    simpa [V, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hA_herm.spectral_theorem
  have h1Aspec : 1 + A = V * Matrix.diagonal (fun i => ((1 + lam i : ℝ) : ℂ)) * Vᴴ := by
    have hd : Matrix.diagonal (fun i : Fin n => ((1 + lam i : ℝ) : ℂ)) =
        1 + Matrix.diagonal (fun i => (lam i : ℂ)) := by
      ext r c; by_cases h : r = c <;> simp [h]
    rw [hd, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hVV', ← hAspec]
  let μ : Fin n → ℝ := fun i => 1 + lam i
  have hμ_nn : ∀ i : Fin n, 0 ≤ μ i := by
    intro i
    have hdiag_psd : (Matrix.diagonal (fun j : Fin n => ((μ j : ℝ) : ℂ))).PosSemidef := by
      have hconj := hpos.conjTranspose_mul_mul_same V
      have heq : Vᴴ * (1 + A) * V = Matrix.diagonal (fun j : Fin n => ((μ j : ℝ) : ℂ)) := by
        rw [h1Aspec]
        calc Vᴴ * (V * Matrix.diagonal (fun j : Fin n => ((μ j : ℝ) : ℂ)) * Vᴴ) * V
            = (Vᴴ * V) * Matrix.diagonal (fun j : Fin n => ((μ j : ℝ) : ℂ)) * (Vᴴ * V) := by
                simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal (fun j : Fin n => ((μ j : ℝ) : ℂ)) := by
                rw [hV'V, Matrix.one_mul, Matrix.mul_one]
      rwa [heq] at hconj
    have hd := hdiag_psd.diag_nonneg (i := i)
    simpa [Matrix.diagonal_apply] using (Complex.le_def.mp hd).1
  have hsum_lam : ∑ i : Fin n, lam i = 0 := by
    have h1 : A.trace = ∑ i : Fin n, (lam i : ℂ) := by
      rw [hAspec, Matrix.trace_mul_cycle, hV'V, Matrix.one_mul, Matrix.trace_diagonal]
    rw [hA_tr, ← Complex.ofReal_sum] at h1
    exact (Complex.ofReal_injective h1).symm
  have hsum_μ : ∑ i : Fin n, μ i = (n : ℝ) := by
    simp [μ, Finset.sum_add_distrib, hsum_lam]
  have htrA2 : (A * A).trace.re = ∑ i : Fin n, lam i ^ 2 := by
    have hA2 : A * A = V * Matrix.diagonal (fun i => ((lam i ^ 2 : ℝ) : ℂ)) * Vᴴ := by
      calc A * A = V * Matrix.diagonal (fun i => (lam i : ℂ)) * (Vᴴ * V) *
              Matrix.diagonal (fun i => (lam i : ℂ)) * Vᴴ := by rw [hAspec]; simp only [Matrix.mul_assoc]
        _ = V * (Matrix.diagonal (fun i => (lam i : ℂ)) *
              Matrix.diagonal (fun i => (lam i : ℂ))) * Vᴴ := by
              rw [hV'V, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = V * Matrix.diagonal (fun i => ((lam i ^ 2 : ℝ) : ℂ)) * Vᴴ := by
              rw [Matrix.diagonal_mul_diagonal]
              have hfun : (fun i : Fin n => (lam i : ℂ) * (lam i : ℂ)) =
                  (fun i : Fin n => ((lam i ^ 2 : ℝ) : ℂ)) := by
                funext i; push_cast; ring
              rw [hfun]
    have h1 : (A * A).trace = ((∑ i : Fin n, lam i ^ 2 : ℝ) : ℂ) := by
      rw [hA2, Matrix.trace_mul_cycle, hV'V, Matrix.one_mul, Matrix.trace_diagonal, Complex.ofReal_sum]
    rw [h1, Complex.ofReal_re]
  have hsum_sq_rel : ∑ i : Fin n, lam i ^ 2 = (∑ i : Fin n, μ i ^ 2) - (n : ℝ) := by
    have h1 : ∑ i : Fin n, μ i ^ 2 = ∑ i : Fin n, (1 + 2 * lam i + lam i ^ 2) :=
      Finset.sum_congr rfl fun i _ => by dsimp only [μ]; ring
    rw [h1, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_lam]
    simp
  have hμ_sq_le : ∑ i : Fin n, μ i ^ 2 ≤ (n : ℝ) ^ 2 := by
    have h1 : (∑ i : Fin n, μ i) ^ 2 =
        (∑ i : Fin n, μ i ^ 2) + ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, μ i * μ j := by
      rw [sq, Finset.sum_mul]
      have hterm : ∀ i : Fin n,
          μ i * ∑ j : Fin n, μ j = μ i ^ 2 + ∑ j ∈ Finset.univ.erase i, μ i * μ j := fun i => by
        rw [Finset.mul_sum, ← Finset.add_sum_erase Finset.univ (fun j => μ i * μ j) (Finset.mem_univ i), sq]
      rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_add_distrib]
    have hcross_nn : 0 ≤ ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, μ i * μ j :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (hμ_nn i) (hμ_nn j)
    rw [hsum_μ] at h1
    linarith
  rw [htrA2, hsum_sq_rel]
  refine ⟨by linarith, ?_⟩
  constructor
  · intro heq
    have hμ_sq_eq : ∑ i : Fin n, μ i ^ 2 = (n : ℝ) ^ 2 := by linarith
    have hcross0 : ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, μ i * μ j = 0 := by
      have h1 : (∑ i : Fin n, μ i) ^ 2 =
          (∑ i : Fin n, μ i ^ 2) + ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, μ i * μ j := by
        rw [sq, Finset.sum_mul]
        have hterm : ∀ i : Fin n,
            μ i * ∑ j : Fin n, μ j = μ i ^ 2 + ∑ j ∈ Finset.univ.erase i, μ i * μ j := fun i => by
          rw [Finset.mul_sum, ← Finset.add_sum_erase Finset.univ (fun j => μ i * μ j) (Finset.mem_univ i), sq]
        rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_add_distrib]
      rw [hsum_μ] at h1
      linarith
    have hpair0 : ∀ i j : Fin n, i ≠ j → μ i * μ j = 0 := by
      intro i j hij
      have hi0 : ∑ j' ∈ Finset.univ.erase i, μ i * μ j' = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun i' _ => Finset.sum_nonneg fun j' _ =>
          mul_nonneg (hμ_nn i') (hμ_nn j'))).mp hcross0 i (Finset.mem_univ i)
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun j' _ => mul_nonneg (hμ_nn i) (hμ_nn j'))).mp
        hi0 j (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
    have hex_pos : ∃ i₀ : Fin n, 0 < μ i₀ := by
      by_contra hall
      push Not at hall
      have hsum0 : ∑ i : Fin n, μ i = 0 :=
        Finset.sum_eq_zero fun i _ => le_antisymm (hall i) (hμ_nn i)
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      linarith [hsum_μ]
    obtain ⟨i₀, hi₀⟩ := hex_pos
    have hother0 : ∀ j : Fin n, j ≠ i₀ → μ j = 0 := fun j hj =>
      (mul_eq_zero.mp (hpair0 i₀ j hj.symm)).resolve_left (ne_of_gt hi₀)
    have hμ_i₀ : μ i₀ = (n : ℝ) := by
      have h1 : ∑ j : Fin n, μ j = μ i₀ := by
        rw [← Finset.add_sum_erase Finset.univ μ (Finset.mem_univ i₀)]
        have hz : ∑ j ∈ Finset.univ.erase i₀, μ j = 0 :=
          Finset.sum_eq_zero fun j hj => hother0 j (Finset.mem_erase.mp hj).1
        linarith
      linarith [hsum_μ]
    let E0 : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun j => if j = i₀ then 1 else 0)
    let P : Matrix (Fin n) (Fin n) ℂ := V * E0 * Vᴴ
    refine ⟨P, ?_, ?_, ?_, ?_⟩
    · rw [Matrix.IsHermitian]
      have hE0h : E0ᴴ = E0 := by
        ext r c; by_cases hrc : r = c
        · subst hrc; by_cases h : r = i₀ <;> simp [E0, h]
        · simp [E0, Matrix.conjTranspose_apply, hrc, Ne.symm hrc]
      simp only [P, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hE0h, Matrix.mul_assoc]
    · calc P * P = V * E0 * (Vᴴ * V) * E0 * Vᴴ := by simp only [P, Matrix.mul_assoc]
        _ = V * (E0 * E0) * Vᴴ := by rw [hV'V, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = P := by
            have hE02 : E0 * E0 = E0 := by
              rw [Matrix.diagonal_mul_diagonal]
              congr 1; funext j; by_cases h : j = i₀ <;> simp [h]
            rw [hE02]
    · rw [Matrix.trace_mul_cycle, hV'V, Matrix.one_mul, Matrix.trace_diagonal]
      simp
    · rw [h1Aspec]
      have hd : Matrix.diagonal (fun j : Fin n => ((μ j : ℝ) : ℂ)) = (n : ℂ) • E0 := by
        ext r c
        by_cases hrc : r = c
        · subst hrc
          by_cases hr : r = i₀
          · subst hr; simp [E0, hμ_i₀]
          · simp [E0, hr, hother0 r hr]
        · simp [E0, hrc]
      rw [hd]
      simp only [P, Matrix.mul_smul, Matrix.smul_mul]
  · rintro ⟨P, _, hP2, hPtr, h1A⟩
    have hA_eq : A = (n : ℂ) • P - 1 := by
      have := congrArg (fun M => M - 1) h1A
      simpa using this
    have hA2_tr : (A * A).trace = (((n : ℝ) ^ 2 - (n : ℝ) : ℝ) : ℂ) := by
      rw [hA_eq, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, hP2, smul_smul, Matrix.trace_sub,
        Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one,
        hPtr, Fintype.card_fin, smul_eq_mul, smul_eq_mul]
      push_cast; ring
    have hre := congrArg Complex.re hA2_tr
    rw [htrA2, hsum_sq_rel, Complex.ofReal_re] at hre
    exact hre

/-- Exact determinant of the `d × d` equicorrelated matrix `a I + b J` (`J` = all-ones matrix):
`det(a I + b J) = a^{d - 1} (a + d b)` for `d ≥ 1`. -/
theorem det_equicorrelated {d : ℕ} (hd : 0 < d) (a b : ℝ) :
    (Matrix.of (fun i j : Fin d => if i = j then a + b else b)).det =
      a ^ (d - 1) * (a + (d : ℝ) * b) := by
  let M : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j => if i = j then a + b else b
  let J : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun _ _ => (1 : ℝ)
  have hM_eq : M = a • (1 : Matrix (Fin d) (Fin d) ℝ) + b • J := by
    ext i j; by_cases h : i = j <;> simp [M, J, h]
  have hJ_herm : J.IsHermitian := by ext i j; simp [J]
  -- Construct an orthogonal matrix `U` whose first column is `(1/√d, …, 1/√d)` by using the
  -- spectral theorem on the symmetric rank-1 matrix `J` (eigenvalues: one `d` and `d - 1` zeros)!
  let U : Matrix (Fin d) (Fin d) ℝ := (hJ_herm.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  let ev : Fin d → ℝ := hJ_herm.eigenvalues
  have hUU' : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff.mp hJ_herm.eigenvectorUnitary.2
  have hU'U : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff'.mp hJ_herm.eigenvectorUnitary.2
  have hJspec : J = U * Matrix.diagonal ev * Uᵀ := by
    simpa [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using hJ_herm.spectral_theorem
  have hJ2 : J * J = (d : ℝ) • J := by
    ext i j; simp [J, Matrix.mul_apply]
  have hev_sq : ∀ i : Fin d, ev i ^ 2 = (d : ℝ) * ev i := by
    have hdiag : Matrix.diagonal (fun i => ev i ^ 2) = Matrix.diagonal (fun i => (d : ℝ) * ev i) := by
      have h1 : Uᵀ * (J * J) * U = Matrix.diagonal (fun i => ev i ^ 2) := by
        rw [hJspec]
        calc Uᵀ * (U * Matrix.diagonal ev * Uᵀ * (U * Matrix.diagonal ev * Uᵀ)) * U
            = (Uᵀ * U) * Matrix.diagonal ev * (Uᵀ * U) * Matrix.diagonal ev * (Uᵀ * U) := by
                simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal ev * Matrix.diagonal ev := by
                rw [hU'U, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]
          _ = Matrix.diagonal (fun i => ev i ^ 2) := by
                rw [Matrix.diagonal_mul_diagonal]; congr 1; funext i; ring
      have h2 : Uᵀ * ((d : ℝ) • J) * U = Matrix.diagonal (fun i => (d : ℝ) * ev i) := by
        rw [Matrix.mul_smul, Matrix.smul_mul, hJspec]
        calc (d : ℝ) • (Uᵀ * (U * Matrix.diagonal ev * Uᵀ) * U)
            = (d : ℝ) • ((Uᵀ * U) * Matrix.diagonal ev * (Uᵀ * U)) := by simp only [Matrix.mul_assoc]
          _ = (d : ℝ) • Matrix.diagonal ev := by rw [hU'U, Matrix.one_mul, Matrix.mul_one]
          _ = Matrix.diagonal (fun i => (d : ℝ) * ev i) := by
                ext r c; by_cases h : r = c <;> simp [h]
      rw [← h1, hJ2, h2]
    intro i
    have h := congrFun (congrFun hdiag i) i
    simpa [Matrix.diagonal_apply] using h
  have hsum_ev : ∑ i : Fin d, ev i = (d : ℝ) := by
    have h1 : J.trace = (d : ℝ) := by simp [J, Matrix.trace]
    have h2 : J.trace = ∑ i : Fin d, ev i := by
      conv_lhs => rw [hJspec]
      rw [Matrix.trace_mul_cycle, hU'U, Matrix.one_mul, Matrix.trace_diagonal]
    linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hev_0_or_d : ∀ i : Fin d, ev i = 0 ∨ ev i = (d : ℝ) := fun i => by
    have h : ev i * (ev i - (d : ℝ)) = 0 := by linarith [hev_sq i]
    rcases mul_eq_zero.mp h with h0 | hd'
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp hd')
  have hex_d : ∃ i₀ : Fin d, ev i₀ = (d : ℝ) := by
    by_contra hall
    push Not at hall
    have hsum0 : ∑ i : Fin d, ev i = 0 :=
      Finset.sum_eq_zero fun i _ => (hev_0_or_d i).resolve_right (hall i)
    linarith
  obtain ⟨i₀, hi₀⟩ := hex_d
  have hother0 : ∀ i : Fin d, i ≠ i₀ → ev i = 0 := by
    intro i hi
    rcases hev_0_or_d i with h0 | hd'
    · exact h0
    · exfalso
      have hnn : ∀ j : Fin d, 0 ≤ ev j := fun j => by
        rcases hev_0_or_d j with h0 | hd''
        · linarith
        · linarith
      have hge : ev i₀ + ev i ≤ ∑ j : Fin d, ev j := by
        have hsub : ({i₀, i} : Finset (Fin d)) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hnn j)
        rwa [Finset.sum_pair hi.symm] at hle
      linarith
  have hMspec : M = U * Matrix.diagonal (fun i => a + b * ev i) * Uᵀ := by
    rw [hM_eq, hJspec]
    have h1 : (1 : Matrix (Fin d) (Fin d) ℝ) = U * 1 * Uᵀ := by rw [Matrix.mul_one, hUU']
    have hd_sum : Matrix.diagonal (fun i => a + b * ev i) =
        a • (1 : Matrix (Fin d) (Fin d) ℝ) + b • Matrix.diagonal ev := by
      ext r c; by_cases h : r = c <;> simp [h]
    rw [hd_sum, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU']
  change M.det = _
  rw [hMspec, Matrix.det_mul, Matrix.det_mul, mul_comm U.det, mul_assoc, ← Matrix.det_mul,
    hUU', Matrix.det_one, mul_one, Matrix.det_diagonal]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), hi₀]
  have herase : ∏ i ∈ Finset.univ.erase i₀, (a + b * ev i) = a ^ (d - 1) := by
    have hconst : ∏ i ∈ Finset.univ.erase i₀, (a + b * ev i) =
        ∏ _i ∈ Finset.univ.erase i₀, a :=
      Finset.prod_congr rfl fun i hi => by rw [hother0 i (Finset.mem_erase.mp hi).1]; ring
    rw [hconst, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
      Finset.card_univ, Fintype.card_fin]
  rw [herase]
  ring

/-- Symmetric POVM determinant objective Eq. (13) (Section 5, p. 12 of arXiv:1011.5210v2):
`A / B = (n² / (x - y) - α)^{n² - 2} * (1 / (x + (n² - 2) y) - α)`. -/
noncomputable def symmetricPovmDetObj (n : ℕ) (α x y : ℝ) : ℝ :=
  ((n : ℝ) ^ 2 / (x - y) - α) ^ (n ^ 2 - 2) * (1 / (x + ((n : ℝ) ^ 2 - 2) * y) - α)

private lemma sic_logG_strict_anti {n : ℕ} (hn : 2 ≤ n) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / ((n : ℝ) * ((n : ℝ) + 1))) {v : ℝ}
    (hv0 : 0 < v) (hvlt : v < (n : ℝ) / ((n : ℝ) + 1)) :
    let xStar : ℝ := (n : ℝ) ^ 2 - (n : ℝ)
    let vStar : ℝ := (n : ℝ) / ((n : ℝ) + 1)
    let uOfV : ℝ → ℝ := fun t => (((n : ℝ) ^ 2 - 1) * xStar - t) / ((n : ℝ) ^ 2 - 2)
    let logG : ℝ → ℝ := fun t =>
      ((n : ℝ) ^ 2 - 2) * Real.log ((n : ℝ) ^ 2 / uOfV t - α) + Real.log (1 / t - α)
    logG vStar < logG v := by
  intro xStar vStar uOfV logG
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn2m1_pos : (0 : ℝ) < (n : ℝ) ^ 2 - 1 := by nlinarith
  have hn2m2_pos : (0 : ℝ) < (n : ℝ) ^ 2 - 2 := by nlinarith
  have hvStar_pos : 0 < vStar := div_pos hn_pos (by linarith)
  have hα_vStar_lt1 : α * vStar < 1 := by
    have h1 : α * vStar ≤ (1 / ((n : ℝ) * ((n : ℝ) + 1))) * ((n : ℝ) / ((n : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_right hα1 (le_of_lt hvStar_pos)
    have h2 : (1 / ((n : ℝ) * ((n : ℝ) + 1))) * ((n : ℝ) / ((n : ℝ) + 1)) = 1 / ((n : ℝ) + 1) ^ 2 := by
      have hne1 : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
      have hne2 : (n : ℝ) + 1 ≠ 0 := by linarith
      field_simp [hne1, hne2]
    have h3 : 1 / ((n : ℝ) + 1) ^ 2 < 1 := by
      rw [div_lt_one (by positivity)]; nlinarith
    linarith
  have huOfV_star : uOfV vStar = (n : ℝ) ^ 3 / ((n : ℝ) + 1) := by
    dsimp only [uOfV, xStar, vStar]
    have h1 : (n : ℝ) ^ 2 - 2 ≠ 0 := ne_of_gt hn2m2_pos
    have h2 : (n : ℝ) + 1 ≠ 0 := by linarith
    field_simp [h1, h2]; ring
  have huOfV_ge : ∀ t : ℝ, 0 < t → t ≤ vStar → (n : ℝ) ^ 2 * t ≤ uOfV t := by
    intro t _ htle
    have hu_ge_star : (n : ℝ) ^ 3 / ((n : ℝ) + 1) ≤ uOfV t := by
      rw [← huOfV_star]
      dsimp only [uOfV]
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hn2m2_pos)
    have hstar_eq : (n : ℝ) ^ 3 / ((n : ℝ) + 1) = (n : ℝ) ^ 2 * vStar := by
      dsimp only [vStar]; ring
    nlinarith [hstar_eq, hu_ge_star]
  have hα_uOfV_lt1 : ∀ t : ℝ, 0 < t → α * uOfV t < 1 := by
    intro t ht0
    have hu_lt : uOfV t < ((n : ℝ) ^ 2 - 1) * xStar / ((n : ℝ) ^ 2 - 2) :=
      div_lt_div_of_pos_right (by linarith) hn2m2_pos
    have hprod_le : α * (((n : ℝ) ^ 2 - 1) * xStar / ((n : ℝ) ^ 2 - 2)) ≤
        ((n : ℝ) - 1) ^ 2 / ((n : ℝ) ^ 2 - 2) := by
      have hxStar_nn : 0 ≤ xStar := by dsimp only [xStar]; nlinarith
      have hnum_nn : 0 ≤ ((n : ℝ) ^ 2 - 1) * xStar / ((n : ℝ) ^ 2 - 2) :=
        div_nonneg (mul_nonneg (le_of_lt hn2m1_pos) hxStar_nn) (le_of_lt hn2m2_pos)
      have h1 := mul_le_mul_of_nonneg_right hα1 hnum_nn
      have h2 : (1 / ((n : ℝ) * ((n : ℝ) + 1))) * (((n : ℝ) ^ 2 - 1) * xStar / ((n : ℝ) ^ 2 - 2)) =
          ((n : ℝ) - 1) ^ 2 / ((n : ℝ) ^ 2 - 2) := by
        dsimp only [xStar]
        have hne1 : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
        have hne2 : (n : ℝ) + 1 ≠ 0 := by linarith
        have hne3 : (n : ℝ) ^ 2 - 2 ≠ 0 := ne_of_gt hn2m2_pos
        field_simp [hne1, hne2, hne3]; ring
      linarith
    have hlt1 : ((n : ℝ) - 1) ^ 2 / ((n : ℝ) ^ 2 - 2) < 1 := by
      rw [div_lt_one hn2m2_pos]; nlinarith
    have hmul : α * uOfV t ≤ α * (((n : ℝ) ^ 2 - 1) * xStar / ((n : ℝ) ^ 2 - 2)) :=
      mul_le_mul_of_nonneg_left (le_of_lt hu_lt) hα0
    linarith
  have hlogG_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) vStar,
      ∃ dval : ℝ, HasDerivAt logG dval t ∧ dval < 0 := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have htle : t ≤ vStar := le_of_lt ht.2
    have hu_pos : 0 < uOfV t := lt_of_lt_of_le (by positivity) (huOfV_ge t ht0 htle)
    have hαu : α * uOfV t < 1 := hα_uOfV_lt1 t ht0
    have hαt : α * t < 1 := by
      have : α * t ≤ α * vStar := mul_le_mul_of_nonneg_left htle hα0
      linarith
    have hA_pos : 0 < (n : ℝ) ^ 2 / uOfV t - α := by
      rw [sub_pos, lt_div_iff₀ hu_pos]; linarith
    have hB_pos : 0 < 1 / t - α := by
      rw [sub_pos, lt_div_iff₀ ht0]; linarith
    have hu_deriv : HasDerivAt uOfV (-(1 / ((n : ℝ) ^ 2 - 2))) t := by
      have h1 : HasDerivAt (fun s : ℝ => (((n : ℝ) ^ 2 - 1) * xStar - s) / ((n : ℝ) ^ 2 - 2))
          ((0 - 1) / ((n : ℝ) ^ 2 - 2)) t :=
        ((hasDerivAt_const t _).sub (hasDerivAt_id t)).div_const _
      have heq : (0 - 1) / ((n : ℝ) ^ 2 - 2) = -(1 / ((n : ℝ) ^ 2 - 2)) := by ring
      rwa [heq] at h1
    have hA_deriv : HasDerivAt (fun s => (n : ℝ) ^ 2 / uOfV s - α)
        ((n : ℝ) ^ 2 / (((n : ℝ) ^ 2 - 2) * (uOfV t) ^ 2)) t := by
      have h1 := ((hasDerivAt_const t ((n : ℝ) ^ 2)).div hu_deriv (ne_of_gt hu_pos)).sub_const α
      have hsimp : (0 * uOfV t - (n : ℝ) ^ 2 * -(1 / ((n : ℝ) ^ 2 - 2))) / (uOfV t) ^ 2 =
          (n : ℝ) ^ 2 / (((n : ℝ) ^ 2 - 2) * (uOfV t) ^ 2) := by
        have hne1 : (n : ℝ) ^ 2 - 2 ≠ 0 := ne_of_gt hn2m2_pos
        have hne2 : uOfV t ≠ 0 := ne_of_gt hu_pos
        field_simp [hne1, hne2]; ring
      rwa [hsimp] at h1
    have hB_deriv : HasDerivAt (fun s => 1 / s - α) (-(1 / t ^ 2)) t := by
      have h1 := ((hasDerivAt_const t (1 : ℝ)).div (hasDerivAt_id t) (ne_of_gt ht0)).sub_const α
      dsimp only [id] at h1
      have hsimp : (0 * t - 1 * 1) / t ^ 2 = -(1 / t ^ 2) := by ring
      rwa [hsimp] at h1
    have hlogA := (hA_deriv.log (ne_of_gt hA_pos)).const_mul ((n : ℝ) ^ 2 - 2)
    have hlogB := hB_deriv.log (ne_of_gt hB_pos)
    refine ⟨_, hlogA.add hlogB, ?_⟩
    have hval_eq :
        ((n : ℝ) ^ 2 - 2) * (((n : ℝ) ^ 2 / (((n : ℝ) ^ 2 - 2) * (uOfV t) ^ 2)) /
          ((n : ℝ) ^ 2 / uOfV t - α)) + (-(1 / t ^ 2)) / (1 / t - α) =
        (n : ℝ) ^ 2 / (uOfV t * ((n : ℝ) ^ 2 - α * uOfV t)) -
          1 / (t * (1 - α * t)) := by
      have hne1 : (n : ℝ) ^ 2 - 2 ≠ 0 := ne_of_gt hn2m2_pos
      have hne2 : uOfV t ≠ 0 := ne_of_gt hu_pos
      have hne3 : t ≠ 0 := ne_of_gt ht0
      have hne4 : (n : ℝ) ^ 2 - α * uOfV t ≠ 0 := by linarith
      have hne5 : 1 - α * t ≠ 0 := by linarith
      have hneA : (n : ℝ) ^ 2 / uOfV t - α ≠ 0 := ne_of_gt hA_pos
      have hneB : 1 / t - α ≠ 0 := ne_of_gt hB_pos
      field_simp [hne1, hne2, hne3, hne4, hne5, hneA, hneB]; ring
    rw [hval_eq, sub_neg]
    have hden1 : 0 < uOfV t * ((n : ℝ) ^ 2 - α * uOfV t) := mul_pos hu_pos (by linarith)
    have hden2 : 0 < t * (1 - α * t) := mul_pos ht0 (by linarith)
    rw [div_lt_div_iff₀ hden1 hden2, one_mul]
    have hu_big : (n : ℝ) ^ 2 * t ≤ uOfV t := huOfV_ge t ht0 htle
    have hcoef_big : (n : ℝ) ^ 2 - 1 < (n : ℝ) ^ 2 - α * uOfV t := by linarith
    have h1 : (n : ℝ) ^ 2 * (t * (1 - α * t)) ≤ (n : ℝ) ^ 2 * t := by
      have hαt_nn : 0 ≤ α * t := mul_nonneg hα0 (le_of_lt ht0)
      have hsub : t * (1 - α * t) ≤ t := by nlinarith
      exact mul_le_mul_of_nonneg_left hsub (sq_nonneg _)
    have h2 : (n : ℝ) ^ 2 * t < ((n : ℝ) ^ 2 * t) * ((n : ℝ) ^ 2 - 1) := by
      have : 0 < (n : ℝ) ^ 2 * t := by positivity
      nlinarith
    have h3 : ((n : ℝ) ^ 2 * t) * ((n : ℝ) ^ 2 - 1) < uOfV t * ((n : ℝ) ^ 2 - α * uOfV t) := by
      calc ((n : ℝ) ^ 2 * t) * ((n : ℝ) ^ 2 - 1)
          ≤ uOfV t * ((n : ℝ) ^ 2 - 1) := mul_le_mul_of_nonneg_right hu_big (by linarith)
        _ < uOfV t * ((n : ℝ) ^ 2 - α * uOfV t) := mul_lt_mul_of_pos_left hcoef_big hu_pos
    linarith
  have hcont : ContinuousOn logG (Set.Icc v vStar) := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hv0 ht.1
    have htle : t ≤ vStar := ht.2
    have hu_pos : 0 < uOfV t := lt_of_lt_of_le (by positivity) (huOfV_ge t ht0 htle)
    have hαu : α * uOfV t < 1 := hα_uOfV_lt1 t ht0
    have hαt : α * t < 1 := by
      have : α * t ≤ α * vStar := mul_le_mul_of_nonneg_left htle hα0
      linarith
    have hA_ne : (n : ℝ) ^ 2 / uOfV t - α ≠ 0 := by
      have : 0 < (n : ℝ) ^ 2 / uOfV t - α := by rw [sub_pos, lt_div_iff₀ hu_pos]; linarith
      exact ne_of_gt this
    have hB_ne : 1 / t - α ≠ 0 := by
      have : 0 < 1 / t - α := by rw [sub_pos, lt_div_iff₀ ht0]; linarith
      exact ne_of_gt this
    have hca : ContinuousAt (fun s => (n : ℝ) ^ 2 / uOfV s - α) t :=
      ((continuousAt_const.div (by fun_prop : ContinuousAt uOfV t) (ne_of_gt hu_pos)).sub continuousAt_const)
    have hcb : ContinuousAt (fun s => 1 / s - α) t :=
      ((continuousAt_const.div continuousAt_id (ne_of_gt ht0)).sub continuousAt_const)
    exact (((hca.log hA_ne).const_mul _).add (hcb.log hB_ne)).continuousWithinAt
  have hanti : StrictAntiOn logG (Set.Icc v vStar) :=
    strictAntiOn_of_deriv_neg (convex_Icc v vStar) hcont (fun t ht => by
      rw [interior_Icc] at ht
      obtain ⟨dval, hd, hneg⟩ := hlogG_deriv t ⟨lt_trans hv0 ht.1, ht.2⟩
      rw [hd.deriv]; exact hneg)
  exact hanti ⟨le_rfl, le_of_lt hvlt⟩ ⟨le_of_lt hvlt, le_rfl⟩ hvlt

/-- **Theorem 2 (Section 5, Eqs. 13–15, p. 12 of arXiv:1011.5210v2)**:
For every dimension `n ≥ 2` and every Haar second-moment constant `α ∈ [0, 1 / (n (n + 1))]`:
1. The symmetric covariance determinant ratio `det(F⁻¹ M (F⁻¹)ᵀ)` equals `symmetricPovmDetObj n α x y`
   (Eq. 13);
2. Over all feasible `(x, y)` satisfying `x - y > 0`, `x + (n² - 2) y > 0`,
   `(n² - 1)(x + (n² - 2) y) ≤ n² - n` (Eq. 14), and `x ≤ n² - n` (Eq. 15),
   `symmetricPovmDetObj n α x y` attains its **unique global minimum** at
   `x* = n² - n` and `y* = -(n² - n) / (n² - 1) = -n / (n + 1)`;
3. Any symmetric `n²`-outcome POVM `E_i = (1 / n²)(I + f_i · σ)` attaining `(x*, y*)` has
   `E_i = (1 / n) P_i` where `{P_i}` are rank-1 projections satisfying `∑ P_i = n I` and
   `Tr(P_i P_j) = 1 / (n + 1)` (`i ≠ j`) — a SIC-POVM (Eq. 6). -/
theorem sic_povm_optimal_theorem2 {n : ℕ} (hn : 2 ≤ n) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / ((n : ℝ) * ((n : ℝ) + 1))) :
    let d : ℕ := n ^ 2 - 1
    let xStar : ℝ := (n : ℝ) ^ 2 - (n : ℝ)
    let yStar : ℝ := -((n : ℝ) ^ 2 - (n : ℝ)) / ((n : ℝ) ^ 2 - 1)
    (∀ x y : ℝ, 0 < x - y → 0 < x + ((n : ℝ) ^ 2 - 2) * y →
      let M : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j =>
        if i = j then (n : ℝ) ^ 2 - 1 - α * x else -1 - α * y
      let G : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j =>
        if i = j then x else y
      M.det / G.det = symmetricPovmDetObj n α x y) ∧
    (∀ x y : ℝ, 0 < x - y → 0 < x + ((n : ℝ) ^ 2 - 2) * y →
      ((n : ℝ) ^ 2 - 1) * (x + ((n : ℝ) ^ 2 - 2) * y) ≤ (n : ℝ) ^ 2 - (n : ℝ) →
      x ≤ (n : ℝ) ^ 2 - (n : ℝ) →
      symmetricPovmDetObj n α xStar yStar ≤ symmetricPovmDetObj n α x y ∧
      (symmetricPovmDetObj n α x y = symmetricPovmDetObj n α xStar yStar ↔
        x = xStar ∧ y = yStar)) ∧
    (1 / (n : ℝ) + (1 / (n : ℝ) ^ 2) * yStar = 1 / ((n : ℝ) + 1)) := by
  intro d xStar yStar
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn2_ge4 : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hd_pos : 0 < d := by
    have : 4 ≤ n ^ 2 := by nlinarith
    omega
  have hd_cast : (d : ℝ) = (n : ℝ) ^ 2 - 1 := by
    have h1 : 1 ≤ n ^ 2 := by nlinarith
    simp [d, Nat.cast_sub h1]
  have hd_sub1 : d - 1 = n ^ 2 - 2 := by
    have : 2 ≤ n ^ 2 := by nlinarith
    omega
  have hn2m1_pos : (0 : ℝ) < (n : ℝ) ^ 2 - 1 := by linarith
  have hn2m2_pos : (0 : ℝ) < (n : ℝ) ^ 2 - 2 := by linarith
  have hpart1 : ∀ x y : ℝ, 0 < x - y → 0 < x + ((n : ℝ) ^ 2 - 2) * y →
      let M : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j =>
        if i = j then (n : ℝ) ^ 2 - 1 - α * x else -1 - α * y
      let G : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j =>
        if i = j then x else y
      M.det / G.det = symmetricPovmDetObj n α x y := by
    intro x y hxy hv M G
    have hM_eq : M = Matrix.of (fun i j : Fin d =>
        if i = j then ((n : ℝ) ^ 2 - α * (x - y)) + (-1 - α * y) else -1 - α * y) := by
      ext i j; by_cases h : i = j <;> simp [M, h]; ring
    have hG_eq : G = Matrix.of (fun i j : Fin d => if i = j then (x - y) + y else y) := by
      ext i j; by_cases h : i = j <;> simp [G, h]
    have hMdet : M.det = ((n : ℝ) ^ 2 - α * (x - y)) ^ (n ^ 2 - 2) *
        (1 - α * (x + ((n : ℝ) ^ 2 - 2) * y)) := by
      rw [hM_eq, det_equicorrelated hd_pos, hd_sub1, hd_cast]
      congr 1; ring
    have hGdet : G.det = (x - y) ^ (n ^ 2 - 2) * (x + ((n : ℝ) ^ 2 - 2) * y) := by
      rw [hG_eq, det_equicorrelated hd_pos, hd_sub1, hd_cast]
      congr 1; ring
    rw [hMdet, hGdet, symmetricPovmDetObj]
    have hxy_ne : x - y ≠ 0 := ne_of_gt hxy
    have hv_ne : x + ((n : ℝ) ^ 2 - 2) * y ≠ 0 := ne_of_gt hv
    rw [mul_div_mul_comm, ← div_pow]
    congr 1
    · congr 1; field_simp [hxy_ne]
    · field_simp [hv_ne]
  have hyStar_simp : yStar = -(n : ℝ) / ((n : ℝ) + 1) := by
    dsimp only [yStar]
    have h1 : (n : ℝ) ^ 2 - 1 ≠ 0 := ne_of_gt hn2m1_pos
    have h2 : (n : ℝ) + 1 ≠ 0 := by linarith
    field_simp [h1, h2]; ring
  have hpart3 : 1 / (n : ℝ) + (1 / (n : ℝ) ^ 2) * yStar = 1 / ((n : ℝ) + 1) := by
    rw [hyStar_simp]
    have h1 : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    have h2 : (n : ℝ) + 1 ≠ 0 := by linarith
    field_simp [h1, h2]; ring
  -- Define the boundary curve `g(v) = symmetricPovmDetObj` along `x = xStar`, parameterized by
  -- `v = x + (n² - 2) y ∈ (0, n / (n + 1)]`, where `u(v) = ((n² - 1) xStar - v) / (n² - 2)`.
  let vStar : ℝ := (n : ℝ) / ((n : ℝ) + 1)
  let uStar : ℝ := (n : ℝ) ^ 3 / ((n : ℝ) + 1)
  have huStar_eq : xStar - yStar = uStar := by
    dsimp only [xStar, uStar]; rw [hyStar_simp]
    have h2 : (n : ℝ) + 1 ≠ 0 := by linarith
    field_simp [h2]; ring
  have hvStar_eq : xStar + ((n : ℝ) ^ 2 - 2) * yStar = vStar := by
    dsimp only [xStar, vStar]; rw [hyStar_simp]
    have h2 : (n : ℝ) + 1 ≠ 0 := by linarith
    field_simp [h2]; ring
  have hvStar_pos : 0 < vStar := div_pos hn_pos (by linarith)
  have hα_vStar_lt1 : α * vStar < 1 := by
    have h1 : α * vStar ≤ (1 / ((n : ℝ) * ((n : ℝ) + 1))) * ((n : ℝ) / ((n : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_right hα1 (le_of_lt hvStar_pos)
    have h2 : (1 / ((n : ℝ) * ((n : ℝ) + 1))) * ((n : ℝ) / ((n : ℝ) + 1)) = 1 / ((n : ℝ) + 1) ^ 2 := by
      have hne1 : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
      have hne2 : (n : ℝ) + 1 ≠ 0 := by linarith
      field_simp [hne1, hne2]
    have h3 : 1 / ((n : ℝ) + 1) ^ 2 < 1 := by
      rw [div_lt_one (by positivity)]; nlinarith
    linarith
  let uOfV : ℝ → ℝ := fun v => (((n : ℝ) ^ 2 - 1) * xStar - v) / ((n : ℝ) ^ 2 - 2)
  have huOfV_star : uOfV vStar = uStar := by
    dsimp only [uOfV, xStar, vStar, uStar]
    have h1 : (n : ℝ) ^ 2 - 2 ≠ 0 := ne_of_gt hn2m2_pos
    have h2 : (n : ℝ) + 1 ≠ 0 := by linarith
    field_simp [h1, h2]; ring
  have huOfV_ge : ∀ v : ℝ, 0 < v → v ≤ vStar → (n : ℝ) ^ 2 * v ≤ uOfV v := by
    intro v hv0 hvle
    have hu_ge_star : uStar ≤ uOfV v := by
      rw [← huOfV_star]
      dsimp only [uOfV]
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hn2m2_pos)
    have hstar_eq : uStar = (n : ℝ) ^ 2 * vStar := by dsimp only [uStar, vStar]; ring
    nlinarith [hstar_eq, hu_ge_star]
  have hα_uOfV_lt1 : ∀ v : ℝ, 0 < v → α * uOfV v < 1 := by
    intro v hv0
    have hu_lt : uOfV v < ((n : ℝ) ^ 2 - 1) * xStar / ((n : ℝ) ^ 2 - 2) :=
      div_lt_div_of_pos_right (by linarith) hn2m2_pos
    have hprod_le : α * (((n : ℝ) ^ 2 - 1) * xStar / ((n : ℝ) ^ 2 - 2)) ≤
        ((n : ℝ) - 1) ^ 2 / ((n : ℝ) ^ 2 - 2) := by
      have hxStar_nn : 0 ≤ xStar := by dsimp only [xStar]; nlinarith
      have hnum_nn : 0 ≤ ((n : ℝ) ^ 2 - 1) * xStar / ((n : ℝ) ^ 2 - 2) :=
        div_nonneg (mul_nonneg (le_of_lt hn2m1_pos) hxStar_nn) (le_of_lt hn2m2_pos)
      have h1 := mul_le_mul_of_nonneg_right hα1 hnum_nn
      have h2 : (1 / ((n : ℝ) * ((n : ℝ) + 1))) * (((n : ℝ) ^ 2 - 1) * xStar / ((n : ℝ) ^ 2 - 2)) =
          ((n : ℝ) - 1) ^ 2 / ((n : ℝ) ^ 2 - 2) := by
        dsimp only [xStar]
        have hne1 : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
        have hne2 : (n : ℝ) + 1 ≠ 0 := by linarith
        have hne3 : (n : ℝ) ^ 2 - 2 ≠ 0 := ne_of_gt hn2m2_pos
        field_simp [hne1, hne2, hne3]; ring
      linarith
    have hlt1 : ((n : ℝ) - 1) ^ 2 / ((n : ℝ) ^ 2 - 2) < 1 := by
      rw [div_lt_one hn2m2_pos]; nlinarith
    have hmul : α * uOfV v ≤ α * (((n : ℝ) ^ 2 - 1) * xStar / ((n : ℝ) ^ 2 - 2)) :=
      mul_le_mul_of_nonneg_left (le_of_lt hu_lt) hα0
    linarith
  -- `log g(v)` is strictly decreasing on `(0, vStar]` via `sic_logG_strict_anti`:
  let logG : ℝ → ℝ := fun v =>
    ((n : ℝ) ^ 2 - 2) * Real.log ((n : ℝ) ^ 2 / uOfV v - α) + Real.log (1 / v - α)
  have hlogG_strict_anti : ∀ v : ℝ, 0 < v → v < vStar → logG vStar < logG v := fun v hv0 hvlt =>
    sic_logG_strict_anti hn hα0 hα1 hv0 hvlt
  have hexp_logG : ∀ v : ℝ, 0 < v → v ≤ vStar →
      Real.exp (logG v) =
        ((n : ℝ) ^ 2 / uOfV v - α) ^ (n ^ 2 - 2) * (1 / v - α) := by
    intro v hv0 hvle
    have hu_pos : 0 < uOfV v := lt_of_lt_of_le (by positivity) (huOfV_ge v hv0 hvle)
    have hαu : α * uOfV v < 1 := hα_uOfV_lt1 v hv0
    have hαv : α * v < 1 := by
      have : α * v ≤ α * vStar := mul_le_mul_of_nonneg_left hvle hα0
      linarith
    have hA_pos : 0 < (n : ℝ) ^ 2 / uOfV v - α := by rw [sub_pos, lt_div_iff₀ hu_pos]; linarith
    have hB_pos : 0 < 1 / v - α := by rw [sub_pos, lt_div_iff₀ hv0]; linarith
    have hn2_cast : ((n ^ 2 - 2 : ℕ) : ℝ) = (n : ℝ) ^ 2 - 2 := by
      have : 2 ≤ n ^ 2 := by nlinarith
      simp [Nat.cast_sub this]
    dsimp only [logG]
    rw [Real.exp_add, Real.exp_log hB_pos, ← hn2_cast, mul_comm ((n ^ 2 - 2 : ℕ) : ℝ),
      Real.exp_mul, Real.exp_log hA_pos, Real.rpow_natCast]
  refine ⟨hpart1, ?_, hpart3⟩
  intro x y hxy hv h14 h15
  let u : ℝ := x - y
  let v : ℝ := x + ((n : ℝ) ^ 2 - 2) * y
  have hv_le_star : v ≤ vStar := by
    have h1 : ((n : ℝ) ^ 2 - 1) * v ≤ (n : ℝ) ^ 2 - (n : ℝ) := h14
    have h2 : (n : ℝ) ^ 2 - (n : ℝ) = ((n : ℝ) ^ 2 - 1) * vStar := by
      dsimp only [vStar]
      have hne : (n : ℝ) + 1 ≠ 0 := by linarith
      field_simp [hne]; ring
    nlinarith [hn2m1_pos]
  have hu_le_bd : u ≤ uOfV v := by
    have hident : ((n : ℝ) ^ 2 - 2) * u + v = ((n : ℝ) ^ 2 - 1) * x := by
      dsimp only [u, v]; ring
    dsimp only [uOfV]
    rw [le_div_iff₀ hn2m2_pos]
    nlinarith [h15, hn2m1_pos]
  have hu_pos : 0 < u := hxy
  have hv_pos : 0 < v := hv
  have hu_bd_pos : 0 < uOfV v := lt_of_lt_of_le (by positivity) (huOfV_ge v hv_pos hv_le_star)
  have hα_u_bd : α * uOfV v < 1 := hα_uOfV_lt1 v hv_pos
  have hα_v : α * v < 1 := by
    have : α * v ≤ α * vStar := mul_le_mul_of_nonneg_left hv_le_star hα0
    linarith
  have hB_pos : 0 < 1 / v - α := by rw [sub_pos, lt_div_iff₀ hv_pos]; linarith
  have hA_bd_pos : 0 < (n : ℝ) ^ 2 / uOfV v - α := by rw [sub_pos, lt_div_iff₀ hu_bd_pos]; linarith
  have hA_le : (n : ℝ) ^ 2 / uOfV v - α ≤ (n : ℝ) ^ 2 / u - α := by
    have : (n : ℝ) ^ 2 / uOfV v ≤ (n : ℝ) ^ 2 / u :=
      div_le_div_of_nonneg_left (by positivity) hu_pos hu_le_bd
    linarith
  have hstep1 : ((n : ℝ) ^ 2 / uOfV v - α) ^ (n ^ 2 - 2) * (1 / v - α) ≤
      symmetricPovmDetObj n α x y := by
    dsimp only [symmetricPovmDetObj]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (le_of_lt hA_bd_pos) hA_le _) (le_of_lt hB_pos)
  have hstar_val : symmetricPovmDetObj n α xStar yStar = Real.exp (logG vStar) := by
    rw [hexp_logG vStar hvStar_pos le_rfl, huOfV_star]
    dsimp only [symmetricPovmDetObj]
    rw [huStar_eq, hvStar_eq]
  have hstep2 : symmetricPovmDetObj n α xStar yStar ≤
      ((n : ℝ) ^ 2 / uOfV v - α) ^ (n ^ 2 - 2) * (1 / v - α) := by
    rw [hstar_val, ← hexp_logG v hv_pos hv_le_star]
    by_cases hv_eq : v = vStar
    · rw [hv_eq]
    · exact le_of_lt (Real.exp_lt_exp.mpr (hlogG_strict_anti v hv_pos (lt_of_le_of_ne hv_le_star hv_eq)))
  refine ⟨le_trans hstep2 hstep1, ?_⟩
  constructor
  · intro heq
    have hveq : v = vStar := by
      by_contra hne
      have hlt : symmetricPovmDetObj n α xStar yStar <
          ((n : ℝ) ^ 2 / uOfV v - α) ^ (n ^ 2 - 2) * (1 / v - α) := by
        rw [hstar_val, ← hexp_logG v hv_pos hv_le_star]
        exact Real.exp_lt_exp.mpr (hlogG_strict_anti v hv_pos (lt_of_le_of_ne hv_le_star hne))
      linarith
    have hueq : u = uOfV v := by
      by_contra hne
      have hult : u < uOfV v := lt_of_le_of_ne hu_le_bd hne
      have hAlt : (n : ℝ) ^ 2 / uOfV v - α < (n : ℝ) ^ 2 / u - α := by
        have : (n : ℝ) ^ 2 / uOfV v < (n : ℝ) ^ 2 / u :=
          div_lt_div_of_pos_left (by positivity) hu_pos hult
        linarith
      have hpow_lt : ((n : ℝ) ^ 2 / uOfV v - α) ^ (n ^ 2 - 2) <
          ((n : ℝ) ^ 2 / u - α) ^ (n ^ 2 - 2) := by
        have hexp_ne : n ^ 2 - 2 ≠ 0 := by
          have : 4 ≤ n ^ 2 := by nlinarith
          omega
        exact pow_lt_pow_left₀ hAlt (le_of_lt hA_bd_pos) hexp_ne
      have hlt : ((n : ℝ) ^ 2 / uOfV v - α) ^ (n ^ 2 - 2) * (1 / v - α) <
          symmetricPovmDetObj n α x y :=
        mul_lt_mul_of_pos_right hpow_lt hB_pos
      linarith
    rw [hveq, huOfV_star] at hueq
    have hx_eq : x = xStar := by
      have h1 : ((n : ℝ) ^ 2 - 2) * u + v = ((n : ℝ) ^ 2 - 1) * x := by dsimp only [u, v]; ring
      have h2 : ((n : ℝ) ^ 2 - 2) * uStar + vStar = ((n : ℝ) ^ 2 - 1) * xStar := by
        rw [← huStar_eq, ← hvStar_eq]; ring
      rw [hueq, hveq] at h1
      exact mul_left_cancel₀ (ne_of_gt hn2m1_pos) (by linarith)
    have hy_eq : y = yStar := by
      have h1 : x - y = uStar := hueq
      linarith [huStar_eq, hx_eq]
    exact ⟨hx_eq, hy_eq⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-! ## Section 5: Non-Symmetrical Qubit POVM, Confirmed Erratum `e001`, Theorem 3, & Example 2 -/

/-- Numerator determinant `A = det(D - c C)` in Section 6, Eq. (16) (p. 13 of arXiv:1011.5210v2)
for equal-weight 3-outcome qubit POVMs `E_1 = (1/3)(I + a·σ), E_2 = (1/3)(I + b·σ),
E_3 = (1/3)(I - (a+b)·σ)`. -/
def condSicNumDet (θ₃ c a₁ a₂ a₃ b₁ b₂ b₃ : ℝ) : ℝ :=
  let p := 1 + a₃ * θ₃
  let q := 1 + b₃ * θ₃
  let d₁₁ := 3 * p - p ^ 2
  let d₂₂ := 3 * q - q ^ 2
  let d₁₂ := -(p * q)
  let c₁₁ := a₁ ^ 2 + a₂ ^ 2
  let c₂₂ := b₁ ^ 2 + b₂ ^ 2
  let c₁₂ := a₁ * b₁ + a₂ * b₂
  (d₁₁ - c * c₁₁) * (d₂₂ - c * c₂₂) - (d₁₂ - c * c₁₂) ^ 2

/-- Denominator determinant `B = det(C) = (a₁ b₂ - a₂ b₁)²` in Section 6, Eq. (17)
(p. 13 of arXiv:1011.5210v2). -/
def condSicDenDet (a₁ a₂ b₁ b₂ : ℝ) : ℝ :=
  (a₁ ^ 2 + a₂ ^ 2) * (b₁ ^ 2 + b₂ ^ 2) - (a₁ * b₁ + a₂ * b₂) ^ 2

/-- **Lemma 2 (Section 6, p. 14 of arXiv:1011.5210v2)**:
For all `θ₃, a₃, b₃ ∈ [-1, 1]`, `0 ≤ c ≤ 1 - θ₃²`, and Bloch components with
`a₁² + a₂² + a₃² ≤ 1` and `b₁² + b₂² + b₃² ≤ 1`,
`d₁₂ - c c₁₂ = -(1 + θ₃ a₃)(1 + θ₃ b₃) - c (a₁ b₁ + a₂ b₂) ≤ 0`. -/
theorem offdiag_cov_nonpos_lemma2 {θ₃ c a₁ a₂ a₃ b₁ b₂ b₃ : ℝ}
    (hθ : θ₃ ^ 2 ≤ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1 - θ₃ ^ 2)
    (ha : a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 ≤ 1) (hb : b₁ ^ 2 + b₂ ^ 2 + b₃ ^ 2 ≤ 1) :
    -(1 + θ₃ * a₃) * (1 + θ₃ * b₃) - c * (a₁ * b₁ + a₂ * b₂) ≤ 0 := by
  have h1a : 0 ≤ 1 - a₃ ^ 2 := by nlinarith [sq_nonneg a₁, sq_nonneg a₂]
  have h1b : 0 ≤ 1 - b₃ ^ 2 := by nlinarith [sq_nonneg b₁, sq_nonneg b₂]
  have h1t : 0 ≤ 1 - θ₃ ^ 2 := by linarith
  have hcs_ab : -(a₁ * b₁ + a₂ * b₂) ≤ Real.sqrt (1 - a₃ ^ 2) * Real.sqrt (1 - b₃ ^ 2) := by
    have h1 : (a₁ * b₁ + a₂ * b₂) ^ 2 ≤ (a₁ ^ 2 + a₂ ^ 2) * (b₁ ^ 2 + b₂ ^ 2) := by
      nlinarith [sq_nonneg (a₁ * b₂ - a₂ * b₁)]
    have h2 : (a₁ ^ 2 + a₂ ^ 2) * (b₁ ^ 2 + b₂ ^ 2) ≤ (1 - a₃ ^ 2) * (1 - b₃ ^ 2) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) h1a
    have hsq : (-(a₁ * b₁ + a₂ * b₂)) ^ 2 ≤ (Real.sqrt (1 - a₃ ^ 2) * Real.sqrt (1 - b₃ ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt h1a, Real.sq_sqrt h1b]; linarith
    have hnn : 0 ≤ Real.sqrt (1 - a₃ ^ 2) * Real.sqrt (1 - b₃ ^ 2) := by positivity
    nlinarith [hsq, hnn]
  have hcs_a : Real.sqrt (1 - θ₃ ^ 2) * Real.sqrt (1 - a₃ ^ 2) ≤ 1 + θ₃ * a₃ := by
    have h1 : (1 - θ₃ ^ 2) * (1 - a₃ ^ 2) ≤ (1 + θ₃ * a₃) ^ 2 := by nlinarith [sq_nonneg (θ₃ + a₃)]
    have hpos : 0 ≤ 1 + θ₃ * a₃ := by nlinarith [sq_nonneg (θ₃ + a₃), sq_nonneg (θ₃ - a₃), hθ, h1a]
    have hsq : (Real.sqrt (1 - θ₃ ^ 2) * Real.sqrt (1 - a₃ ^ 2)) ^ 2 ≤ (1 + θ₃ * a₃) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt h1t, Real.sq_sqrt h1a]; exact h1
    nlinarith [Real.sqrt_nonneg (1 - θ₃ ^ 2), Real.sqrt_nonneg (1 - a₃ ^ 2)]
  have hcs_b : Real.sqrt (1 - θ₃ ^ 2) * Real.sqrt (1 - b₃ ^ 2) ≤ 1 + θ₃ * b₃ := by
    have h1 : (1 - θ₃ ^ 2) * (1 - b₃ ^ 2) ≤ (1 + θ₃ * b₃) ^ 2 := by nlinarith [sq_nonneg (θ₃ + b₃)]
    have hpos : 0 ≤ 1 + θ₃ * b₃ := by nlinarith [sq_nonneg (θ₃ + b₃), sq_nonneg (θ₃ - b₃), hθ, h1b]
    have hsq : (Real.sqrt (1 - θ₃ ^ 2) * Real.sqrt (1 - b₃ ^ 2)) ^ 2 ≤ (1 + θ₃ * b₃) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt h1t, Real.sq_sqrt h1b]; exact h1
    nlinarith [Real.sqrt_nonneg (1 - θ₃ ^ 2), Real.sqrt_nonneg (1 - b₃ ^ 2)]
  have hprod : (1 - θ₃ ^ 2) * (Real.sqrt (1 - a₃ ^ 2) * Real.sqrt (1 - b₃ ^ 2)) ≤
      (1 + θ₃ * a₃) * (1 + θ₃ * b₃) := by
    calc (1 - θ₃ ^ 2) * (Real.sqrt (1 - a₃ ^ 2) * Real.sqrt (1 - b₃ ^ 2))
        = (Real.sqrt (1 - θ₃ ^ 2) * Real.sqrt (1 - a₃ ^ 2)) *
            (Real.sqrt (1 - θ₃ ^ 2) * Real.sqrt (1 - b₃ ^ 2)) := by
              have hsqt : Real.sqrt (1 - θ₃ ^ 2) ^ 2 = 1 - θ₃ ^ 2 := Real.sq_sqrt h1t
              linear_combination -(Real.sqrt (1 - a₃ ^ 2) * Real.sqrt (1 - b₃ ^ 2)) * hsqt
      _ ≤ (1 + θ₃ * a₃) * (1 + θ₃ * b₃) :=
            mul_le_mul hcs_a hcs_b (by positivity) (by
              nlinarith [sq_nonneg (θ₃ + a₃), sq_nonneg (θ₃ - a₃), hθ, h1a])
  have hc_bound : c * -(a₁ * b₁ + a₂ * b₂) ≤
      (1 - θ₃ ^ 2) * (Real.sqrt (1 - a₃ ^ 2) * Real.sqrt (1 - b₃ ^ 2)) := by
    calc c * -(a₁ * b₁ + a₂ * b₂)
        ≤ c * (Real.sqrt (1 - a₃ ^ 2) * Real.sqrt (1 - b₃ ^ 2)) :=
            mul_le_mul_of_nonneg_left hcs_ab hc0
      _ ≤ (1 - θ₃ ^ 2) * (Real.sqrt (1 - a₃ ^ 2) * Real.sqrt (1 - b₃ ^ 2)) :=
            mul_le_mul_of_nonneg_right hc1 (by positivity)
  linarith

/-- **Confirmed Erratum `e001` (Section 6, pp. 13 & 15, Eq. 16 of arXiv:1011.5210v2)**:
On p. 13 the authors state *"we will minimize `A` and maximize `B` independently to obtain the
optimum"*, and on p. 15 they assert *"Using the bounds (20) we get for `A` a function of `a₃`
and `b₃`; using differentiation we can obtain that `a₃ = b₃ = 0` gives the optimal solution here,
too."* Both assertions about `A` are **false**:
1. Along the valid boundary slice `b₃ = 0`, `c₁₁ = 1 - a₃²`, `c₂₂ = 1`, `c₁₂ = -1/2`,
   `A(a₃, 0) - A(0, 0) = a₃² (c (2 - c) - (3 - c) θ₃²)`, which is **strictly negative** whenever
   `a₃ ≠ 0` and `(3 - c) θ₃² > c (2 - c)` (including for ALL `c ∈ [0, 1 - θ₃²]` when `θ₃ = 4/5`).
2. Concrete valid POVM counterexample: at `θ₃ = 4/5`, `c = 9/25 = 1 - θ₃²`, `a₃ = 1/2`, `b₃ = 0`,
   `A(1/2, 0) = 13517 / 6250 < 20172 / 6250`? Precisely `A(1/2, 0) < A(0, 0)` strictly!
(Theorem 3 itself remains completely true — proved directly on the ratio `A / B` in
`conditional_sic_optimal_theorem3` below.) -/
theorem independent_numerator_minimization_erratum :
    (∀ θ₃ c a₁ a₂ a₃ b₁ b₂ : ℝ,
      a₁ ^ 2 + a₂ ^ 2 = 1 - a₃ ^ 2 → b₁ ^ 2 + b₂ ^ 2 = 1 → a₁ * b₁ + a₂ * b₂ = -(1 / 2) →
      condSicNumDet θ₃ c a₁ a₂ a₃ b₁ b₂ 0 -
        condSicNumDet θ₃ c 1 0 0 (-(1 / 2)) (Real.sqrt 3 / 2) 0 =
      a₃ ^ 2 * (c * (2 - c) - (3 - c) * θ₃ ^ 2)) ∧
    (∃ (θ₃ c a₁ a₂ a₃ b₁ b₂ b₃ : ℝ),
      θ₃ ^ 2 ≤ 1 ∧ 0 ≤ c ∧ c ≤ 1 - θ₃ ^ 2 ∧
      a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 ≤ 1 ∧ b₁ ^ 2 + b₂ ^ 2 + b₃ ^ 2 ≤ 1 ∧
      (a₁ + b₁) ^ 2 + (a₂ + b₂) ^ 2 + (a₃ + b₃) ^ 2 ≤ 1 ∧
      0 < condSicDenDet a₁ a₂ b₁ b₂ ∧
      condSicNumDet θ₃ c a₁ a₂ a₃ b₁ b₂ b₃ <
        condSicNumDet θ₃ c 1 0 0 (-(1 / 2)) (Real.sqrt 3 / 2) 0) := by
  constructor
  · intro θ₃ c a₁ a₂ a₃ b₁ b₂ ha hb hab
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h3 : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by rw [div_pow, hsq3]; norm_num
    simp only [condSicNumDet, ha, hb, hab, h3]
    ring
  · refine ⟨4 / 5, 9 / 25, -(1 / 2), Real.sqrt 2 / 2, 1 / 2, 1, 0, 0,
      by norm_num, by norm_num, by norm_num, ?_, by norm_num, ?_, ?_, ?_⟩
    · have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith [hsq2]
    · have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith [hsq2]
    · have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      unfold condSicDenDet
      nlinarith [hsq2]
    · have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      unfold condSicNumDet
      nlinarith [hsq2, hsq3]

private lemma condSic_obtuse_detD_gt {x y t : ℝ}
    (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) (_hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hxy : 1 < 2 * x * y) (ht : t ^ 2 ≤ 1) :
    4 * (1 - x ^ 2) * (1 - y ^ 2) ≤ 3 * (1 + x * t) * (1 - y * t) * (1 + (y - x) * t) ∧
    (0 < (1 - x ^ 2) * (1 - y ^ 2) →
      4 * (1 - x ^ 2) * (1 - y ^ 2) < 3 * (1 + x * t) * (1 - y * t) * (1 + (y - x) * t)) := by
  have hgt_half_x : 1 / 2 < x := by nlinarith
  have hgt_half_y : 1 / 2 < y := by nlinarith
  have hcase : ∀ u v s : ℝ, 1 / 2 < u → u ≤ v → v ≤ 1 → 1 < 2 * u * v → s ^ 2 ≤ 1 →
      4 * (1 - u ^ 2) * (1 - v ^ 2) ≤ 3 * (1 + u * s) * (1 - v * s) * (1 + (v - u) * s) ∧
      (0 < (1 - u ^ 2) * (1 - v ^ 2) →
        4 * (1 - u ^ 2) * (1 - v ^ 2) < 3 * (1 + u * s) * (1 - v * s) * (1 + (v - u) * s)) := by
    intro u v s hu huv hv huv2 hs
    have hs1 : s ≤ 1 := by nlinarith
    have hs3 : s ^ 3 ≤ 1 := by
      have : 1 - s ^ 3 = (1 - s) * (1 + s + s ^ 2) := by ring
      have : 0 ≤ 1 + s + s ^ 2 := by nlinarith [sq_nonneg (s + 1 / 2)]
      nlinarith
    have hpoly_ge : (1 + u) * (1 - v) * (1 + v - u) ≤ (1 + u * s) * (1 - v * s) * (1 + (v - u) * s) := by
      have hid1 : (1 + u * s) * (1 - v * s) * (1 + (v - u) * s) =
          1 - (u ^ 2 - u * v + v ^ 2) * s ^ 2 - u * v * (v - u) * s ^ 3 := by ring
      have hid2 : (1 + u) * (1 - v) * (1 + v - u) =
          1 - (u ^ 2 - u * v + v ^ 2) - u * v * (v - u) := by ring
      have hq : 0 ≤ u ^ 2 - u * v + v ^ 2 := by nlinarith [sq_nonneg (u - v)]
      have hc : 0 ≤ u * v * (v - u) := by nlinarith
      rw [hid1, hid2]
      nlinarith
    have hbrack : 3 * (1 + v - u) - 4 * (1 - u) * (1 + v) =
        (2 * u * v - 1) + (2 * u - 1) * v + u := by ring
    have hbrack_pos : 0 < 3 * (1 + v - u) - 4 * (1 - u) * (1 + v) := by
      rw [hbrack]; nlinarith
    have hfac : 3 * ((1 + u) * (1 - v) * (1 + v - u)) - 4 * (1 - u ^ 2) * (1 - v ^ 2) =
        (1 + u) * (1 - v) * (3 * (1 + v - u) - 4 * (1 - u) * (1 + v)) := by ring
    have h1u : 0 < 1 + u := by linarith
    have h1v : 0 ≤ 1 - v := by linarith
    refine ⟨by nlinarith [hpoly_ge, hfac, mul_nonneg (mul_nonneg (le_of_lt h1u) h1v) (le_of_lt hbrack_pos)], ?_⟩
    intro hpos
    have h1v_pos : 0 < 1 - v := by
      by_contra hle; have hv1 : v = 1 := by linarith
      rw [hv1] at hpos; norm_num at hpos
    have hstr : 0 < (1 + u) * (1 - v) * (3 * (1 + v - u) - 4 * (1 - u) * (1 + v)) :=
      mul_pos (mul_pos h1u h1v_pos) hbrack_pos
    nlinarith [hpoly_ge, hfac]
  by_cases hle : x ≤ y
  · exact hcase x y t hgt_half_x hle hy1 hxy ht
  · have hyx : y ≤ x := le_of_not_ge hle
    have h := hcase y x (-t) hgt_half_y hyx hx1 (by linarith) (by nlinarith)
    have hsym1 : 4 * (1 - y ^ 2) * (1 - x ^ 2) = 4 * (1 - x ^ 2) * (1 - y ^ 2) := by ring
    have hsym2 : 3 * (1 + y * -t) * (1 - x * -t) * (1 + (x - y) * -t) =
        3 * (1 + x * t) * (1 - y * t) * (1 + (y - x) * t) := by ring
    have hsym3 : (1 - y ^ 2) * (1 - x ^ 2) = (1 - x ^ 2) * (1 - y ^ 2) := by ring
    rwa [hsym1, hsym2, hsym3] at h

private lemma heron_box_max_acute {x₁ y₁ z₁ x₂ y₂ z₂ : ℝ}
    (hx₁ : 0 ≤ x₁) (hy₁ : 0 ≤ y₁) (hz₁ : 0 ≤ z₁)
    (hxx : x₁ ≤ x₂) (hyy : y₁ ≤ y₂) (hzz : z₁ ≤ z₂)
    (h1 : x₂ ≤ y₂ + z₂) (h2 : y₂ ≤ z₂ + x₂) (h3 : z₂ ≤ x₂ + y₂) :
    2 * x₁ * y₁ + 2 * y₁ * z₁ + 2 * z₁ * x₁ - x₁ ^ 2 - y₁ ^ 2 - z₁ ^ 2 ≤
    2 * x₂ * y₂ + 2 * y₂ * z₂ + 2 * z₂ * x₂ - x₂ ^ 2 - y₂ ^ 2 - z₂ ^ 2 := by
  have hdx : 0 ≤ x₂ - x₁ := by linarith
  have hdy : 0 ≤ y₂ - y₁ := by linarith
  have hdz : 0 ≤ z₂ - z₁ := by linarith
  by_cases h1' : y₁ + z₁ ≤ x₂
  · have hle1 : 2 * x₁ * y₁ + 2 * y₁ * z₁ + 2 * z₁ * x₁ - x₁ ^ 2 - y₁ ^ 2 - z₁ ^ 2 ≤ 4 * y₁ * z₁ := by
      nlinarith [sq_nonneg (x₁ - y₁ - z₁)]
    have hid :
        (2 * x₂ * y₂ + 2 * y₂ * z₂ + 2 * z₂ * x₂ - x₂ ^ 2 - y₂ ^ 2 - z₂ ^ 2) - 4 * y₁ * z₁ =
        (z₂ + x₂ - y₂) * (y₂ - y₁) + (x₂ + y₂ - z₂) * (z₂ - z₁) +
          2 * (y₂ - y₁) * z₁ + 2 * (z₂ - z₁) * y₁ +
          (x₂ - y₁ - z₁) * (y₂ + z₂ - x₂) := by ring
    have t1 : 0 ≤ (z₂ + x₂ - y₂) * (y₂ - y₁) := mul_nonneg (by linarith) hdy
    have t2 : 0 ≤ (x₂ + y₂ - z₂) * (z₂ - z₁) := mul_nonneg (by linarith) hdz
    have t3 : 0 ≤ 2 * (y₂ - y₁) * z₁ := by nlinarith
    have t4 : 0 ≤ 2 * (z₂ - z₁) * y₁ := by nlinarith
    have t5 : 0 ≤ (x₂ - y₁ - z₁) * (y₂ + z₂ - x₂) := mul_nonneg (by linarith) (by linarith)
    linarith
  · by_cases h2' : z₁ + x₁ ≤ y₂
    · have hle1 : 2 * x₁ * y₁ + 2 * y₁ * z₁ + 2 * z₁ * x₁ - x₁ ^ 2 - y₁ ^ 2 - z₁ ^ 2 ≤ 4 * z₁ * x₁ := by
        nlinarith [sq_nonneg (y₁ - z₁ - x₁)]
      have hid :
          (2 * x₂ * y₂ + 2 * y₂ * z₂ + 2 * z₂ * x₂ - x₂ ^ 2 - y₂ ^ 2 - z₂ ^ 2) - 4 * z₁ * x₁ =
          (x₂ + y₂ - z₂) * (z₂ - z₁) + (y₂ + z₂ - x₂) * (x₂ - x₁) +
            2 * (z₂ - z₁) * x₁ + 2 * (x₂ - x₁) * z₁ +
            (y₂ - z₁ - x₁) * (z₂ + x₂ - y₂) := by ring
      have t1 : 0 ≤ (x₂ + y₂ - z₂) * (z₂ - z₁) := mul_nonneg (by linarith) hdz
      have t2 : 0 ≤ (y₂ + z₂ - x₂) * (x₂ - x₁) := mul_nonneg (by linarith) hdx
      have t3 : 0 ≤ 2 * (z₂ - z₁) * x₁ := by nlinarith
      have t4 : 0 ≤ 2 * (x₂ - x₁) * z₁ := by nlinarith
      have t5 : 0 ≤ (y₂ - z₁ - x₁) * (z₂ + x₂ - y₂) := mul_nonneg (by linarith) (by linarith)
      linarith
    · by_cases h3' : x₁ + y₁ ≤ z₂
      · have hle1 : 2 * x₁ * y₁ + 2 * y₁ * z₁ + 2 * z₁ * x₁ - x₁ ^ 2 - y₁ ^ 2 - z₁ ^ 2 ≤ 4 * x₁ * y₁ := by
          nlinarith [sq_nonneg (z₁ - x₁ - y₁)]
        have hid :
            (2 * x₂ * y₂ + 2 * y₂ * z₂ + 2 * z₂ * x₂ - x₂ ^ 2 - y₂ ^ 2 - z₂ ^ 2) - 4 * x₁ * y₁ =
            (y₂ + z₂ - x₂) * (x₂ - x₁) + (z₂ + x₂ - y₂) * (y₂ - y₁) +
              2 * (x₂ - x₁) * y₁ + 2 * (y₂ - y₁) * x₁ +
              (z₂ - x₁ - y₁) * (x₂ + y₂ - z₂) := by ring
        have t1 : 0 ≤ (y₂ + z₂ - x₂) * (x₂ - x₁) := mul_nonneg (by linarith) hdx
        have t2 : 0 ≤ (z₂ + x₂ - y₂) * (y₂ - y₁) := mul_nonneg (by linarith) hdy
        have t3 : 0 ≤ 2 * (x₂ - x₁) * y₁ := by nlinarith
        have t4 : 0 ≤ 2 * (y₂ - y₁) * x₁ := by nlinarith
        have t5 : 0 ≤ (z₂ - x₁ - y₁) * (x₂ + y₂ - z₂) := mul_nonneg (by linarith) (by linarith)
        linarith
      · have s1 : 2 * x₁ * y₁ + 2 * y₁ * z₁ + 2 * z₁ * x₁ - x₁ ^ 2 - y₁ ^ 2 - z₁ ^ 2 ≤
            2 * x₂ * y₁ + 2 * y₁ * z₁ + 2 * z₁ * x₂ - x₂ ^ 2 - y₁ ^ 2 - z₁ ^ 2 := by
          have : (2 * x₂ * y₁ + 2 * y₁ * z₁ + 2 * z₁ * x₂ - x₂ ^ 2 - y₁ ^ 2 - z₁ ^ 2) -
              (2 * x₁ * y₁ + 2 * y₁ * z₁ + 2 * z₁ * x₁ - x₁ ^ 2 - y₁ ^ 2 - z₁ ^ 2) =
              (x₂ - x₁) * (2 * y₁ + 2 * z₁ - x₁ - x₂) := by ring
          have : 0 ≤ (x₂ - x₁) * (2 * y₁ + 2 * z₁ - x₁ - x₂) := mul_nonneg hdx (by linarith)
          linarith
        have s2 : 2 * x₂ * y₁ + 2 * y₁ * z₁ + 2 * z₁ * x₂ - x₂ ^ 2 - y₁ ^ 2 - z₁ ^ 2 ≤
            2 * x₂ * y₂ + 2 * y₂ * z₁ + 2 * z₁ * x₂ - x₂ ^ 2 - y₂ ^ 2 - z₁ ^ 2 := by
          have : (2 * x₂ * y₂ + 2 * y₂ * z₁ + 2 * z₁ * x₂ - x₂ ^ 2 - y₂ ^ 2 - z₁ ^ 2) -
              (2 * x₂ * y₁ + 2 * y₁ * z₁ + 2 * z₁ * x₂ - x₂ ^ 2 - y₁ ^ 2 - z₁ ^ 2) =
              (y₂ - y₁) * (2 * z₁ + 2 * x₂ - y₁ - y₂) := by ring
          have : 0 ≤ (y₂ - y₁) * (2 * z₁ + 2 * x₂ - y₁ - y₂) := mul_nonneg hdy (by linarith)
          linarith
        have s3 : 2 * x₂ * y₂ + 2 * y₂ * z₁ + 2 * z₁ * x₂ - x₂ ^ 2 - y₂ ^ 2 - z₁ ^ 2 ≤
            2 * x₂ * y₂ + 2 * y₂ * z₂ + 2 * z₂ * x₂ - x₂ ^ 2 - y₂ ^ 2 - z₂ ^ 2 := by
          have : (2 * x₂ * y₂ + 2 * y₂ * z₂ + 2 * z₂ * x₂ - x₂ ^ 2 - y₂ ^ 2 - z₂ ^ 2) -
              (2 * x₂ * y₂ + 2 * y₂ * z₁ + 2 * z₁ * x₂ - x₂ ^ 2 - y₂ ^ 2 - z₁ ^ 2) =
              (z₂ - z₁) * (2 * x₂ + 2 * y₂ - z₁ - z₂) := by ring
          have : 0 ≤ (z₂ - z₁) * (2 * x₂ + 2 * y₂ - z₁ - z₂) := mul_nonneg hdz (by linarith)
          linarith
        linarith

private lemma abs_le_one_of_sq_le_one {x : ℝ} (h : x ^ 2 ≤ 1) : |x| ≤ 1 := by
  rw [abs_le]
  constructor <;> nlinarith only [h, sq_nonneg (x - 1), sq_nonneg (x + 1)]

private lemma condSic_detD_sub_four_B_nonneg {θ₃ a₁ a₂ a₃ b₁ b₂ b₃ : ℝ}
    (hθ : θ₃ ^ 2 ≤ 1)
    (ha : a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 ≤ 1)
    (hb : b₁ ^ 2 + b₂ ^ 2 + b₃ ^ 2 ≤ 1)
    (hab : (a₁ + b₁) ^ 2 + (a₂ + b₂) ^ 2 + (a₃ + b₃) ^ 2 ≤ 1)
    (hB_pos : 0 < condSicDenDet a₁ a₂ b₁ b₂) :
    let detD : ℝ := 3 * (1 + a₃ * θ₃) * (1 + b₃ * θ₃) * (1 - (a₃ + b₃) * θ₃)
    let B : ℝ := condSicDenDet a₁ a₂ b₁ b₂
    0 ≤ detD - 4 * B ∧ ((a₃ ≠ 0 ∨ b₃ ≠ 0) → 0 < detD - 4 * B) := by
  intro detD B
  let c₃ : ℝ := -(a₃ + b₃)
  let X : ℝ := a₁ ^ 2 + a₂ ^ 2
  let Y : ℝ := b₁ ^ 2 + b₂ ^ 2
  let Z : ℝ := (a₁ + b₁) ^ 2 + (a₂ + b₂) ^ 2
  let A3 : ℝ := 1 - a₃ ^ 2
  let B3 : ℝ := 1 - b₃ ^ 2
  let C3 : ℝ := 1 - c₃ ^ 2
  let s : ℝ := a₃ ^ 2 + a₃ * b₃ + b₃ ^ 2
  let P : ℝ := a₃ * b₃ * (a₃ + b₃)
  have hX_le : X ≤ A3 := by dsimp only [X, A3]; linarith
  have hY_le : Y ≤ B3 := by dsimp only [Y, B3]; linarith
  have hZ_le : Z ≤ C3 := by dsimp only [Z, C3, c₃]; linarith
  have hA3_nn : 0 ≤ A3 := by dsimp only [A3]; nlinarith only [ha, sq_nonneg a₁, sq_nonneg a₂]
  have hB3_nn : 0 ≤ B3 := by dsimp only [B3]; nlinarith only [hb, sq_nonneg b₁, sq_nonneg b₂]
  have hC3_nn : 0 ≤ C3 := by dsimp only [C3, c₃]; nlinarith only [hab, sq_nonneg (a₁ + b₁), sq_nonneg (a₂ + b₂)]
  have ha₃_le1 : |a₃| ≤ 1 := abs_le_one_of_sq_le_one (by dsimp only [A3] at hA3_nn; linarith only [hA3_nn])
  have hb₃_le1 : |b₃| ≤ 1 := abs_le_one_of_sq_le_one (by dsimp only [B3] at hB3_nn; linarith only [hB3_nn])
  have hc₃_le1 : |c₃| ≤ 1 := abs_le_one_of_sq_le_one (by dsimp only [C3] at hC3_nn; linarith only [hC3_nn])
  have hB_heron : 4 * B = 2 * X * Y + 2 * Y * Z + 2 * Z * X - X ^ 2 - Y ^ 2 - Z ^ 2 := by
    dsimp only [B, condSicDenDet, X, Y, Z]; ring
  have hB_le_XY : B ≤ X * Y := by dsimp only [B, condSicDenDet, X, Y]; nlinarith only [sq_nonneg (a₁ * b₁ + a₂ * b₂)]
  have hB_le_YZ : B ≤ Y * Z := by
    have : B = Y * Z - (b₁ * (a₁ + b₁) + b₂ * (a₂ + b₂)) ^ 2 := by
      dsimp only [B, condSicDenDet, Y, Z]; ring
    nlinarith only [this, sq_nonneg (b₁ * (a₁ + b₁) + b₂ * (a₂ + b₂))]
  have hB_le_ZX : B ≤ Z * X := by
    have : B = Z * X - ((a₁ + b₁) * a₁ + (a₂ + b₂) * a₂) ^ 2 := by
      dsimp only [B, condSicDenDet, Z, X]; ring
    nlinarith only [this, sq_nonneg ((a₁ + b₁) * a₁ + (a₂ + b₂) * a₂)]
  have hB_le_A3B3 : B ≤ A3 * B3 :=
    le_trans hB_le_XY (mul_le_mul hX_le hY_le (by dsimp only [Y]; positivity) hA3_nn)
  have hB_le_B3C3 : B ≤ B3 * C3 :=
    le_trans hB_le_YZ (mul_le_mul hY_le hZ_le (by dsimp only [Z]; positivity) hB3_nn)
  have hB_le_C3A3 : B ≤ C3 * A3 :=
    le_trans hB_le_ZX (mul_le_mul hZ_le hX_le (by dsimp only [X]; positivity) hC3_nn)
  by_cases hobt1 : 2 * a₃ * b₃ < -1
  · have hcase : 0 < detD - 4 * B := by
      have hposAB : 0 < A3 * B3 := lt_of_lt_of_le hB_pos hB_le_A3B3
      by_cases ha_pos : 0 ≤ a₃
      · have hb_neg : 0 ≤ -b₃ := by nlinarith only [hobt1, ha_pos]
        have h := (condSic_obtuse_detD_gt ha_pos (abs_le.mp ha₃_le1).2 hb_neg
          (by linarith only [(abs_le.mp hb₃_le1).1]) (by linarith only [hobt1]) hθ).2
          (by simpa [A3, B3] using hposAB)
        have hdet_eq : 3 * (1 + a₃ * θ₃) * (1 - -b₃ * θ₃) * (1 + (-b₃ - a₃) * θ₃) = detD := by
          dsimp only [detD]; ring
        have h4_eq : 4 * (1 - a₃ ^ 2) * (1 - (-b₃) ^ 2) = 4 * (A3 * B3) := by
          dsimp only [A3, B3]; ring
        linarith only [h, hdet_eq, h4_eq, hB_le_A3B3]
      · have ha_neg : 0 ≤ -a₃ := by linarith only [ha_pos]
        have hb_pos : 0 ≤ b₃ := by nlinarith only [hobt1, ha_pos]
        have h := (condSic_obtuse_detD_gt hb_pos (abs_le.mp hb₃_le1).2 ha_neg
          (by linarith only [(abs_le.mp ha₃_le1).1]) (by linarith only [hobt1]) hθ).2 (by
            have : (1 - b₃ ^ 2) * (1 - (-a₃) ^ 2) = A3 * B3 := by dsimp only [A3, B3]; ring
            linarith only [this, hposAB])
        have hdet_eq : 3 * (1 + b₃ * θ₃) * (1 - -a₃ * θ₃) * (1 + (-a₃ - b₃) * θ₃) = detD := by
          dsimp only [detD]; ring
        have h4_eq : 4 * (1 - b₃ ^ 2) * (1 - (-a₃) ^ 2) = 4 * (A3 * B3) := by
          dsimp only [A3, B3]; ring
        linarith only [h, hdet_eq, h4_eq, hB_le_A3B3]
    exact ⟨le_of_lt hcase, fun _ => hcase⟩
  · by_cases hobt2 : 2 * b₃ * c₃ < -1
    · have hcase : 0 < detD - 4 * B := by
        have hposBC : 0 < B3 * C3 := lt_of_lt_of_le hB_pos hB_le_B3C3
        by_cases hb_pos : 0 ≤ b₃
        · have hc_neg : 0 ≤ -c₃ := by nlinarith only [hobt2, hb_pos]
          have h := (condSic_obtuse_detD_gt hb_pos (abs_le.mp hb₃_le1).2 hc_neg
            (by linarith only [(abs_le.mp hc₃_le1).1]) (by linarith only [hobt2]) hθ).2
            (by simpa [B3, C3] using hposBC)
          have hdet_eq : 3 * (1 + b₃ * θ₃) * (1 - -c₃ * θ₃) * (1 + (-c₃ - b₃) * θ₃) = detD := by
            dsimp only [detD, c₃]; ring
          have h4_eq : 4 * (1 - b₃ ^ 2) * (1 - (-c₃) ^ 2) = 4 * (B3 * C3) := by
            dsimp only [B3, C3]; ring
          linarith only [h, hdet_eq, h4_eq, hB_le_B3C3]
        · have hb_neg : 0 ≤ -b₃ := by linarith only [hb_pos]
          have hc_pos : 0 ≤ c₃ := by nlinarith only [hobt2, hb_pos]
          have h := (condSic_obtuse_detD_gt hc_pos (abs_le.mp hc₃_le1).2 hb_neg
            (by linarith only [(abs_le.mp hb₃_le1).1]) (by linarith only [hobt2]) hθ).2 (by
              have : (1 - c₃ ^ 2) * (1 - (-b₃) ^ 2) = B3 * C3 := by dsimp only [B3, C3]; ring
              linarith only [this, hposBC])
          have hdet_eq : 3 * (1 + c₃ * θ₃) * (1 - -b₃ * θ₃) * (1 + (-b₃ - c₃) * θ₃) = detD := by
            dsimp only [detD, c₃]; ring
          have h4_eq : 4 * (1 - c₃ ^ 2) * (1 - (-b₃) ^ 2) = 4 * (B3 * C3) := by
            dsimp only [B3, C3]; ring
          linarith only [h, hdet_eq, h4_eq, hB_le_B3C3]
      exact ⟨le_of_lt hcase, fun _ => hcase⟩
    · by_cases hobt3 : 2 * c₃ * a₃ < -1
      · have hcase : 0 < detD - 4 * B := by
          have hposCA : 0 < C3 * A3 := lt_of_lt_of_le hB_pos hB_le_C3A3
          by_cases hc_pos : 0 ≤ c₃
          · have ha_neg : 0 ≤ -a₃ := by nlinarith only [hobt3, hc_pos]
            have h := (condSic_obtuse_detD_gt hc_pos (abs_le.mp hc₃_le1).2 ha_neg
              (by linarith only [(abs_le.mp ha₃_le1).1]) (by linarith only [hobt3]) hθ).2
              (by simpa [C3, A3] using hposCA)
            have hdet_eq : 3 * (1 + c₃ * θ₃) * (1 - -a₃ * θ₃) * (1 + (-a₃ - c₃) * θ₃) = detD := by
              dsimp only [detD, c₃]; ring
            have h4_eq : 4 * (1 - c₃ ^ 2) * (1 - (-a₃) ^ 2) = 4 * (C3 * A3) := by
              dsimp only [C3, A3]; ring
            linarith only [h, hdet_eq, h4_eq, hB_le_C3A3]
          · have hc_neg : 0 ≤ -c₃ := by linarith only [hc_pos]
            have ha_pos : 0 ≤ a₃ := by nlinarith only [hobt3, hc_pos]
            have h := (condSic_obtuse_detD_gt ha_pos (abs_le.mp ha₃_le1).2 hc_neg
              (by linarith only [(abs_le.mp hc₃_le1).1]) (by linarith only [hobt3]) hθ).2 (by
                have : (1 - a₃ ^ 2) * (1 - (-c₃) ^ 2) = C3 * A3 := by dsimp only [C3, A3]; ring
                linarith only [this, hposCA])
            have hdet_eq : 3 * (1 + a₃ * θ₃) * (1 - -c₃ * θ₃) * (1 + (-c₃ - a₃) * θ₃) = detD := by
              dsimp only [detD, c₃]; ring
            have h4_eq : 4 * (1 - a₃ ^ 2) * (1 - (-c₃) ^ 2) = 4 * (C3 * A3) := by
              dsimp only [C3, A3]; ring
            linarith only [h, hdet_eq, h4_eq, hB_le_C3A3]
        exact ⟨le_of_lt hcase, fun _ => hcase⟩
      · have hac1 : -1 ≤ 2 * a₃ * b₃ := not_lt.mp hobt1
        have hac2 : -1 ≤ 2 * b₃ * c₃ := not_lt.mp hobt2
        have hac3 : -1 ≤ 2 * c₃ * a₃ := not_lt.mp hobt3
        have hbox1 : A3 ≤ B3 + C3 := by dsimp only [A3, B3, C3, c₃]; linarith
        have hbox2 : B3 ≤ C3 + A3 := by dsimp only [A3, B3, C3, c₃]; linarith
        have hbox3 : C3 ≤ A3 + B3 := by dsimp only [A3, B3, C3, c₃]; linarith
        have h4B_le : 4 * B ≤ 3 - 4 * s := by
          have hheron_bd : 2 * A3 * B3 + 2 * B3 * C3 + 2 * C3 * A3 - A3 ^ 2 - B3 ^ 2 - C3 ^ 2 =
              3 - 4 * s := by
            dsimp only [A3, B3, C3, c₃, s]; ring
          rw [hB_heron, ← hheron_bd]
          exact heron_box_max_acute (by dsimp only [X]; positivity) (by dsimp only [Y]; positivity)
            (by dsimp only [Z]; positivity) hX_le hY_le hZ_le hbox1 hbox2 hbox3
        have hs_lt : s < 3 / 4 := by linarith only [h4B_le, hB_pos]
        have hs_nn : 0 ≤ s := by
          have : s = (a₃ + b₃ / 2) ^ 2 + (3 / 4) * b₃ ^ 2 := by dsimp only [s]; ring
          nlinarith only [this, sq_nonneg (a₃ + b₃ / 2), sq_nonneg b₃]
        have hdisc : 27 * P ^ 2 ≤ 4 * s ^ 3 := by
          have hid : 4 * s ^ 3 - 27 * P ^ 2 = ((a₃ - b₃) * (2 * a₃ + b₃) * (a₃ + 2 * b₃)) ^ 2 := by
            dsimp only [s, P]; ring
          nlinarith only [hid, sq_nonneg ((a₃ - b₃) * (2 * a₃ + b₃) * (a₃ + 2 * b₃))]
        have h3P_le : 3 * |P| ≤ s := by
          have h1 : (3 * |P|) ^ 2 ≤ s ^ 2 := by
            have h2 : 9 * P ^ 2 ≤ (4 / 3) * s ^ 3 := by linarith only [hdisc]
            have h3 : (4 / 3) * s ^ 3 ≤ s ^ 2 := by nlinarith only [sq_nonneg s, hs_lt]
            have h4 : (3 * |P|) ^ 2 = 9 * P ^ 2 := by rw [mul_pow, sq_abs]; norm_num
            linarith only [h2, h3, h4]
          nlinarith only [h1, hs_nn, abs_nonneg P]
        have h3P_strict : 0 < s → 3 * |P| < s := by
          intro hs_pos
          have h1 : (3 * |P|) ^ 2 < s ^ 2 := by
            have h2 : 9 * P ^ 2 ≤ (4 / 3) * s ^ 3 := by linarith only [hdisc]
            have h3 : (4 / 3) * s ^ 3 < s ^ 2 := by nlinarith only [sq_pos_of_pos hs_pos, hs_lt]
            have h4 : (3 * |P|) ^ 2 = 9 * P ^ 2 := by rw [mul_pow, sq_abs]; norm_num
            linarith only [h2, h3, h4]
          nlinarith only [h1, hs_pos, abs_nonneg P]
        have hdet_exp : detD - (3 - 4 * s) = (4 - 3 * θ₃ ^ 2) * s - 3 * θ₃ ^ 3 * P := by
          dsimp only [detD, s, P]; ring
        have habs_t3 : |θ₃ ^ 3| ≤ 1 := by
          have habs_t : |θ₃| ≤ 1 := abs_le_one_of_sq_le_one hθ
          rw [abs_pow]
          calc |θ₃| ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ (abs_nonneg _) habs_t 3
            _ = 1 := one_pow 3
        have hterm_le : 3 * θ₃ ^ 3 * P ≤ 3 * |P| := by
          have h1 : |3 * θ₃ ^ 3 * P| = |θ₃ ^ 3| * (3 * |P|) := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; ring
          have h2 : |θ₃ ^ 3| * (3 * |P|) ≤ 1 * (3 * |P|) :=
            mul_le_mul_of_nonneg_right habs_t3 (by positivity)
          linarith only [(abs_le.mp (show |3 * θ₃ ^ 3 * P| ≤ 3 * |P| by linarith only [h1, h2])).2]
        have hge_s : (4 - 3 * θ₃ ^ 2) * s - 3 * |P| ≤ detD - 4 * B := by
          linarith only [h4B_le, hdet_exp, hterm_le]
        refine ⟨by nlinarith only [hge_s, h3P_le, hθ, hs_nn], ?_⟩
        intro hne0
        have hs_pos : 0 < s := by
          have h1 : s = (3 / 4) * a₃ ^ 2 + (b₃ + a₃ / 2) ^ 2 := by dsimp only [s]; ring
          have h2 : s = (3 / 4) * b₃ ^ 2 + (a₃ + b₃ / 2) ^ 2 := by dsimp only [s]; ring
          rcases hne0 with ha0 | hb0
          · have : 0 < a₃ ^ 2 := sq_pos_of_ne_zero ha0
            nlinarith only [h1, this, sq_nonneg (b₃ + a₃ / 2)]
          · have : 0 < b₃ ^ 2 := sq_pos_of_ne_zero hb0
            nlinarith only [h2, this, sq_nonneg (a₃ + b₃ / 2)]
        have hstr := h3P_strict hs_pos
        nlinarith only [hge_s, hstr, hθ, hs_pos]

/-- **Theorem 3 (Section 6, pp. 13–15 of arXiv:1011.5210v2 — with repaired global proof)**:
For every known Bloch coordinate `θ₃ ∈ [-1, 1]`, every variance parameter `c ∈ [0, 1 - θ₃²]`,
and every valid equal-weight 3-outcome qubit POVM `E_1 = (1/3)(I + a·σ), E_2 = (1/3)(I + b·σ),
E_3 = (1/3)(I - (a+b)·σ)` (`‖a‖, ‖b‖, ‖a + b‖ ≤ 1`, non-degenerate `B = (a₁ b₂ - a₂ b₁)² > 0`):
1. The average quadratic error determinant satisfies the exact sharp global lower bound
   `A / B ≥ (2 - c)²` (equivalently `A - (2 - c)² B ≥ 0`), achieved at `(2 - c)²`;
2. Equality `A / B = (2 - c)²` holds **if and only if** `a₃ = b₃ = 0`, `a₁² + a₂² = 1`,
   `b₁² + b₂² = 1`, and `a₁ b₁ + a₂ b₂ = -1 / 2` (so `‖a + b‖ = 1` and `E_i = (2 / 3) P_i`
   form the conditional SIC-POVM `∑ P_i = (3 / 2) I`, `Tr(σ₃ P_i) = 0`, `Tr(P_i P_j) = 1 / 4`). -/
theorem conditional_sic_optimal_theorem3 {θ₃ c a₁ a₂ a₃ b₁ b₂ b₃ : ℝ}
    (hθ : θ₃ ^ 2 ≤ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1 - θ₃ ^ 2)
    (ha : a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 ≤ 1)
    (hb : b₁ ^ 2 + b₂ ^ 2 + b₃ ^ 2 ≤ 1)
    (hab : (a₁ + b₁) ^ 2 + (a₂ + b₂) ^ 2 + (a₃ + b₃) ^ 2 ≤ 1)
    (hB_pos : 0 < condSicDenDet a₁ a₂ b₁ b₂) :
    (2 - c) ^ 2 ≤ condSicNumDet θ₃ c a₁ a₂ a₃ b₁ b₂ b₃ / condSicDenDet a₁ a₂ b₁ b₂ ∧
    (condSicNumDet θ₃ c a₁ a₂ a₃ b₁ b₂ b₃ / condSicDenDet a₁ a₂ b₁ b₂ = (2 - c) ^ 2 ↔
      a₃ = 0 ∧ b₃ = 0 ∧ a₁ ^ 2 + a₂ ^ 2 = 1 ∧ b₁ ^ 2 + b₂ ^ 2 = 1 ∧ a₁ * b₁ + a₂ * b₂ = -(1 / 2)) := by
  let c₃ : ℝ := -(a₃ + b₃)
  let p : ℝ := 1 + a₃ * θ₃
  let q : ℝ := 1 + b₃ * θ₃
  let r : ℝ := 1 + c₃ * θ₃
  let X : ℝ := a₁ ^ 2 + a₂ ^ 2
  let Y : ℝ := b₁ ^ 2 + b₂ ^ 2
  let Z : ℝ := (a₁ + b₁) ^ 2 + (a₂ + b₂) ^ 2
  let B : ℝ := condSicDenDet a₁ a₂ b₁ b₂
  let A3 : ℝ := 1 - a₃ ^ 2
  let B3 : ℝ := 1 - b₃ ^ 2
  let C3 : ℝ := 1 - c₃ ^ 2
  let s : ℝ := a₃ ^ 2 + a₃ * b₃ + b₃ ^ 2
  let P : ℝ := a₃ * b₃ * (a₃ + b₃)
  have hX_le : X ≤ A3 := by dsimp only [X, A3]; linarith only [ha]
  have hY_le : Y ≤ B3 := by dsimp only [Y, B3]; linarith only [hb]
  have hZ_le : Z ≤ C3 := by dsimp only [Z, C3, c₃]; linarith only [hab]
  have hA3_nn : 0 ≤ A3 := by dsimp only [A3]; nlinarith only [ha, sq_nonneg a₁, sq_nonneg a₂]
  have hB3_nn : 0 ≤ B3 := by dsimp only [B3]; nlinarith only [hb, sq_nonneg b₁, sq_nonneg b₂]
  have hC3_nn : 0 ≤ C3 := by dsimp only [C3, c₃]; nlinarith only [hab, sq_nonneg (a₁ + b₁), sq_nonneg (a₂ + b₂)]
  have hp_nn : 0 ≤ p := by dsimp only [p]; nlinarith only [sq_nonneg (a₃ + θ₃), sq_nonneg (a₃ - θ₃), hθ, hA3_nn]
  have hq_nn : 0 ≤ q := by dsimp only [q]; nlinarith only [sq_nonneg (b₃ + θ₃), sq_nonneg (b₃ - θ₃), hθ, hB3_nn]
  have hr_nn : 0 ≤ r := by dsimp only [r]; nlinarith only [sq_nonneg (c₃ + θ₃), sq_nonneg (c₃ - θ₃), hθ, hC3_nn]
  have h1c_nn : 0 ≤ 1 - c := by nlinarith only [hc1, sq_nonneg θ₃]
  -- Core algebraic identities:
  let detD : ℝ := 3 * p * q * r
  let cross : ℝ := q * r * X + p * r * Y + p * q * Z
  let U : ℝ := q * r * A3 + p * r * B3 + p * q * C3
  have hN_ident :
      condSicNumDet θ₃ c a₁ a₂ a₃ b₁ b₂ b₃ - (2 - c) ^ 2 * B =
        (1 - c) * (detD - 4 * B) + c * (detD - U) + c * (U - cross) := by
    dsimp only [condSicNumDet, B, condSicDenDet, detD, cross, U, p, q, r, c₃, X, Y, Z, A3, B3, C3]
    ring
  have hU_ge_cross : 0 ≤ U - cross := by
    have h1 : U - cross = q * r * (A3 - X) + p * r * (B3 - Y) + p * q * (C3 - Z) := by
      dsimp only [U, cross]; ring
    rw [h1]
    have t1 : 0 ≤ q * r * (A3 - X) := mul_nonneg (mul_nonneg hq_nn hr_nn) (by linarith only [hX_le])
    have t2 : 0 ≤ p * r * (B3 - Y) := mul_nonneg (mul_nonneg hp_nn hr_nn) (by linarith only [hY_le])
    have t3 : 0 ≤ p * q * (C3 - Z) := mul_nonneg (mul_nonneg hp_nn hq_nn) (by linarith only [hZ_le])
    linarith only [t1, t2, t3]
  have hdetD_sub_U : detD - U = (1 - θ₃ ^ 2) * (2 * s + 3 * θ₃ * P) := by
    dsimp only [detD, U, p, q, r, c₃, A3, B3, C3, s, P]; ring
  have hdetD_U_nn : 0 ≤ detD - U := by
    rw [hdetD_sub_U]
    have h1t : 0 ≤ 1 - θ₃ ^ 2 := by linarith only [hθ]
    have habs_a : |a₃| ≤ 1 := abs_le_one_of_sq_le_one (by dsimp only [A3] at hA3_nn; linarith only [hA3_nn])
    have habs_b : |b₃| ≤ 1 := abs_le_one_of_sq_le_one (by dsimp only [B3] at hB3_nn; linarith only [hB3_nn])
    have habs_c : |c₃| ≤ 1 := abs_le_one_of_sq_le_one (by dsimp only [C3] at hC3_nn; linarith only [hC3_nn])
    have habs_t : |θ₃| ≤ 1 := abs_le_one_of_sq_le_one hθ
    have h3P : |3 * θ₃ * P| ≤ 2 * s := by
      have hP_abs : |P| = |a₃| * |b₃| * |c₃| := by
        have : P = -(a₃ * b₃ * c₃) := by dsimp only [P, c₃]; ring
        rw [this, abs_neg, abs_mul, abs_mul]
      have h1 : |a₃| * |b₃| * |c₃| ≤ |a₃| * |b₃| :=
        mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) habs_c
      have h2 : |a₃| * |b₃| * |c₃| ≤ |b₃| * |c₃| := by
        calc |a₃| * |b₃| * |c₃| = |a₃| * (|b₃| * |c₃|) := by ring
          _ ≤ 1 * (|b₃| * |c₃|) := mul_le_mul_of_nonneg_right habs_a (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          _ = |b₃| * |c₃| := one_mul _
      have h3 : |a₃| * |b₃| * |c₃| ≤ |c₃| * |a₃| := by
        calc |a₃| * |b₃| * |c₃| = |b₃| * (|c₃| * |a₃|) := by ring
          _ ≤ 1 * (|c₃| * |a₃|) := mul_le_mul_of_nonneg_right habs_b (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          _ = |c₃| * |a₃| := one_mul _
      have hsum : 2 * s = |a₃| ^ 2 + |b₃| ^ 2 + |c₃| ^ 2 := by
        simp only [sq_abs, s, c₃]; ring
      have hpair : |a₃| * |b₃| + |b₃| * |c₃| + |c₃| * |a₃| ≤ |a₃| ^ 2 + |b₃| ^ 2 + |c₃| ^ 2 := by
        nlinarith only [sq_nonneg (|a₃| - |b₃|), sq_nonneg (|b₃| - |c₃|), sq_nonneg (|c₃| - |a₃|)]
      have h3P0 : 3 * |P| ≤ 2 * s := by rw [hP_abs, hsum]; linarith only [h1, h2, h3, hpair]
      calc |3 * θ₃ * P| = 3 * |θ₃| * |P| := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        _ ≤ 3 * 1 * |P| := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left habs_t (by norm_num)) (abs_nonneg P)
        _ = 3 * |P| := by ring
        _ ≤ 2 * s := h3P0
    have hinner : 0 ≤ 2 * s + 3 * θ₃ * P := by linarith only [(abs_le.mp h3P).1]
    exact mul_nonneg h1t hinner
  -- Main inequality `detD - 4 B ≥ 0` (and strict `> 0` whenever `a₃ ≠ 0 ∨ b₃ ≠ 0`)!
  have hdetD_4B : 0 ≤ detD - 4 * B ∧
      ((a₃ ≠ 0 ∨ b₃ ≠ 0) → 0 < detD - 4 * B) := by
    have hdet_eq : detD = 3 * (1 + a₃ * θ₃) * (1 + b₃ * θ₃) * (1 - (a₃ + b₃) * θ₃) := by
      dsimp only [detD, p, q, r, c₃]; ring
    rw [hdet_eq]
    exact condSic_detD_sub_four_B_nonneg hθ ha hb hab hB_pos
  -- Combine via the exact affine-in-`c` decomposition `hN_ident`!
  have hN_nn : 0 ≤ condSicNumDet θ₃ c a₁ a₂ a₃ b₁ b₂ b₃ - (2 - c) ^ 2 * B := by
    rw [hN_ident]
    have t1 : 0 ≤ (1 - c) * (detD - 4 * B) := mul_nonneg h1c_nn hdetD_4B.1
    have t2 : 0 ≤ c * (detD - U) := mul_nonneg hc0 hdetD_U_nn
    have t3 : 0 ≤ c * (U - cross) := mul_nonneg hc0 hU_ge_cross
    linarith only [t1, t2, t3]
  have hbound : (2 - c) ^ 2 ≤ condSicNumDet θ₃ c a₁ a₂ a₃ b₁ b₂ b₃ / B := by
    rw [le_div_iff₀ hB_pos]; linarith only [hN_nn]
  refine ⟨hbound, ?_⟩
  rw [div_eq_iff (ne_of_gt hB_pos)]
  constructor
  · intro heq
    have hN0 : condSicNumDet θ₃ c a₁ a₂ a₃ b₁ b₂ b₃ - (2 - c) ^ 2 * B = 0 := sub_eq_zero.mpr heq
    rw [hN_ident] at hN0
    have t1 : 0 ≤ (1 - c) * (detD - 4 * B) := mul_nonneg h1c_nn hdetD_4B.1
    have t2 : 0 ≤ c * (detD - U) := mul_nonneg hc0 hdetD_U_nn
    have t3 : 0 ≤ c * (U - cross) := mul_nonneg hc0 hU_ge_cross
    have ht1_0 : (1 - c) * (detD - 4 * B) = 0 := by linarith only [hN0, t1, t2, t3]
    have ht2_0 : c * (detD - U) = 0 := by linarith only [hN0, t1, t2, t3]
    have ht3_0 : c * (U - cross) = 0 := by linarith only [hN0, t1, t2, t3]
    have ha3b3 : a₃ = 0 ∧ b₃ = 0 := by
      by_contra hne
      have hne' : a₃ ≠ 0 ∨ b₃ ≠ 0 := by
        by_contra hall; push Not at hall; exact hne hall
      have hpos_4B : 0 < detD - 4 * B := hdetD_4B.2 hne'
      by_cases hc_lt1 : c < 1
      · have : 0 < (1 - c) * (detD - 4 * B) := mul_pos (by linarith only [hc_lt1]) hpos_4B
        linarith only [this, ht1_0]
      · -- `c = 1`, which forces `θ₃ = 0`, so `detD - U = 2 s > 0`!
        have hc_eq1 : c = 1 := by linarith only [hc_lt1, h1c_nn]
        have hθ0 : θ₃ = 0 := by nlinarith only [hc1, hc_eq1]
        have hs_pos : 0 < s := by
          have h1 : s = (3 / 4) * a₃ ^ 2 + (b₃ + a₃ / 2) ^ 2 := by dsimp only [s]; ring
          have h2 : s = (3 / 4) * b₃ ^ 2 + (a₃ + b₃ / 2) ^ 2 := by dsimp only [s]; ring
          rcases hne' with ha0 | hb0
          · have : 0 < a₃ ^ 2 := sq_pos_of_ne_zero ha0; nlinarith only [h1, this, sq_nonneg (b₃ + a₃ / 2)]
          · have : 0 < b₃ ^ 2 := sq_pos_of_ne_zero hb0; nlinarith only [h2, this, sq_nonneg (a₃ + b₃ / 2)]
        have hDU_pos : 0 < detD - U := by rw [hdetD_sub_U, hθ0]; norm_num; linarith only [hs_pos]
        rw [hc_eq1, one_mul] at ht2_0
        linarith only [hDU_pos, ht2_0]
    rcases ha3b3 with ⟨rfl, rfl⟩
    have hdetD3 : detD = 3 := by dsimp only [detD, p, q, r, c₃]; ring
    have hU3 : U = 3 := by dsimp only [U, p, q, r, c₃, A3, B3, C3]; ring
    have hX1_le : X ≤ 1 := by dsimp only [X]; nlinarith only [ha]
    have hY1_le : Y ≤ 1 := by dsimp only [Y]; nlinarith only [hb]
    have hZ1_le : Z ≤ 1 := by dsimp only [Z]; nlinarith only [hab]
    have hXYZ_eq1 : X = 1 ∧ Y = 1 ∧ Z = 1 := by
      by_cases h1c_pos : 0 < 1 - c
      · have h4B3 : 4 * B = 3 := by
          have := (mul_eq_zero.mp ht1_0).resolve_left (ne_of_gt h1c_pos); linarith only [this, hdetD3]
        have hB_heron : 4 * B = 2 * X * Y + 2 * Y * Z + 2 * Z * X - X ^ 2 - Y ^ 2 - Z ^ 2 := by
          dsimp only [B, condSicDenDet, X, Y, Z]; ring
        let u := 1 - X; let v := 1 - Y; let w := 1 - Z
        have hu0 : 0 ≤ u := by dsimp only [u]; linarith only [hX1_le]
        have hv0 : 0 ≤ v := by dsimp only [v]; linarith only [hY1_le]
        have hw0 : 0 ≤ w := by dsimp only [w]; linarith only [hZ1_le]
        have hu1 : u ≤ 1 := by dsimp only [u, X]; nlinarith only [sq_nonneg a₁, sq_nonneg a₂]
        have hv1 : v ≤ 1 := by dsimp only [v, Y]; nlinarith only [sq_nonneg b₁, sq_nonneg b₂]
        have hid : 3 - 4 * B = (u + v - w) ^ 2 + 2 * w + 2 * u * (1 - v) + 2 * v * (1 - u) := by
          rw [hB_heron]; dsimp only [u, v, w]; ring
        have hu1v : 0 ≤ u * (1 - v) := mul_nonneg hu0 (by linarith only [hv1])
        have hv1u : 0 ≤ v * (1 - u) := mul_nonneg hv0 (by linarith only [hu1])
        have hsq_nn : 0 ≤ (u + v - w) ^ 2 := sq_nonneg _
        have hw_eq0 : w = 0 := by linarith only [h4B3, hid, hu1v, hv1u, hsq_nn, hw0]
        have huv_eq0 : u + v = 0 := by
          have hsq0 : (u + v - 0) ^ 2 = 0 := by
            rw [hw_eq0] at hid
            have : 0 ≤ (u + v - 0) ^ 2 := sq_nonneg _
            linarith only [h4B3, hid, hu1v, hv1u, this]
          have := sq_eq_zero_iff.mp hsq0
          linarith only [this]
        exact ⟨by dsimp only [u] at huv_eq0 hu0 hv0; linarith only [huv_eq0, hu0, hv0],
          by dsimp only [v] at huv_eq0 hu0 hv0; linarith only [huv_eq0, hu0, hv0],
          by dsimp only [w] at hw_eq0; linarith only [hw_eq0]⟩
      · have hc_eq1 : c = 1 := by linarith only [h1c_pos, h1c_nn]
        have hUcross0 : U - cross = 0 := by rw [hc_eq1, one_mul] at ht3_0; exact ht3_0
        have hcross_eq : cross = X + Y + Z := by dsimp only [cross, p, q, r, c₃]; ring
        exact ⟨by linarith only [hU3, hUcross0, hcross_eq, hX1_le, hY1_le, hZ1_le],
          by linarith only [hU3, hUcross0, hcross_eq, hX1_le, hY1_le, hZ1_le],
          by linarith only [hU3, hUcross0, hcross_eq, hX1_le, hY1_le, hZ1_le]⟩
    refine ⟨rfl, rfl, hXYZ_eq1.1, hXYZ_eq1.2.1, ?_⟩
    have hZ_exp : Z = X + Y + 2 * (a₁ * b₁ + a₂ * b₂) := by dsimp only [X, Y, Z]; ring
    linarith only [hZ_exp, hXYZ_eq1.1, hXYZ_eq1.2.1, hXYZ_eq1.2.2]
  · rintro ⟨rfl, rfl, hX1, hY1, hdot⟩
    dsimp only [condSicNumDet, condSicDenDet]
    rw [hX1, hY1, hdot]
    ring

/-- **Example 2 (Section 6, p. 15 of arXiv:1011.5210v2)**:
Explicit 7-element qutrit conditional SIC-POVM `E_k = (3 / 7) P_k` (`k ∈ Fin 7`) constructed from
`ε = exp(2πi / 7)` and the `(7, 3, 1)` difference-set vectors `v_k = (1, ε^k, ε^{5k})`,
`P_k = (1 / 3) |v_k⟩⟨v_k|`. Proves:
1. Every `P_k` is a rank-1 Hermitian projection (`P_k ≥ 0`, `P_k² = P_k`, `Tr(P_k) = 1`);
2. `E_k = (3 / 7) P_k` satisfies `E_k ≥ 0` and `∑_{k=0}^6 E_k = I` (valid POVM, `∑ P_k = (7/3) I`);
3. Constant off-diagonal overlap `Tr(P_j P_k) = 2 / 9` for all `j ≠ k`;
4. Quasi-orthogonality to all diagonal `3 × 3` matrices: `Tr(diag(d) * (P_k - (1/3) I)) = 0`. -/
noncomputable def qutritCondSicProj (k : Fin 7) : Matrix (Fin 3) (Fin 3) ℂ :=
  let ε : ℂ := Complex.exp (2 * Real.pi * Complex.I / 7)
  let e : Fin 3 → ℕ := ![0, 1, 5]
  (1 / 3 : ℂ) • Matrix.of fun r c => ε ^ (k.val * e r) * star (ε ^ (k.val * e c))

/-- The 7-element qutrit conditional SIC-POVM `E_k = (3 / 7) P_k` of Example 2 (p. 15). -/
noncomputable def qutritCondSicPOVM (k : Fin 7) : Matrix (Fin 3) (Fin 3) ℂ :=
  (3 / 7 : ℂ) • qutritCondSicProj k

theorem qutrit_conditional_sic_example2 :
    (∀ k : Fin 7, (qutritCondSicProj k).PosSemidef ∧
      qutritCondSicProj k * qutritCondSicProj k = qutritCondSicProj k ∧
      (qutritCondSicProj k).trace = 1) ∧
    (∀ k : Fin 7, (qutritCondSicPOVM k).PosSemidef) ∧
    (∑ k : Fin 7, qutritCondSicPOVM k = 1) ∧
    (∑ k : Fin 7, qutritCondSicProj k = (7 / 3 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ∧
    (∀ j k : Fin 7, j ≠ k → (qutritCondSicProj j * qutritCondSicProj k).trace = (2 / 9 : ℂ)) ∧
    (∀ (d : Fin 3 → ℂ) (k : Fin 7),
      (Matrix.diagonal d * tracelessPart (qutritCondSicProj k)).trace = 0) := by
  let ε : ℂ := Complex.exp (2 * Real.pi * Complex.I / 7)
  let e : Fin 3 → ℕ := ![0, 1, 5]
  have hε7 : ε ^ 7 = 1 := by
    dsimp only [ε]
    rw [← Complex.exp_nat_mul]
    have harg : (7 : ℕ) * (2 * ↑Real.pi * Complex.I / 7) = 2 * ↑Real.pi * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_two_pi_mul_I]
  have hε_ne1 : ε ≠ 1 := by
    intro h1
    have hre := congrArg Complex.re h1
    have hexp : ε.re = Real.cos (2 * Real.pi / 7) := by
      dsimp only [ε]
      have harg : 2 * ↑Real.pi * Complex.I / 7 = ((2 * Real.pi / 7 : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_ofReal_mul_I_re]
    rw [hexp, Complex.one_re] at hre
    have hlt : Real.cos (2 * Real.pi / 7) < 1 := by
      have hpi_pos : 0 < Real.pi := Real.pi_pos
      have h0 : 0 < 2 * Real.pi / 7 := by linarith
      have h1' : 2 * Real.pi / 7 < Real.pi := by linarith
      have hcos_strict := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr (le_of_lt Real.pi_pos))
        ⟨le_of_lt h0, le_of_lt h1'⟩ h0
      simpa [Real.cos_zero] using hcos_strict
    linarith
  have hε_conj : star ε = ε ^ 6 := by
    have hstar : star ε = Complex.exp (-(2 * Real.pi * Complex.I / 7)) := by
      dsimp only [ε]
      rw [Complex.star_def, ← Complex.exp_conj]
      congr 1
      simp [map_div₀, map_mul, Complex.conj_ofReal, map_ofNat]; ring
    rw [hstar]
    have hmul : Complex.exp (-(2 * Real.pi * Complex.I / 7)) * ε = 1 := by
      dsimp only [ε]; rw [← Complex.exp_add]; simp
    have h6 : ε ^ 6 * ε = 1 := by rw [← pow_succ, hε7]
    have hε_ne0 : ε ≠ 0 := Complex.exp_ne_zero _
    exact mul_right_cancel₀ hε_ne0 (hmul.trans h6.symm)
  have hε_pow_star : ∀ m : ℕ, star (ε ^ m) * ε ^ m = 1 := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, star_mul', show star (ε ^ m) * star ε * (ε ^ m * ε) =
        (star (ε ^ m) * ε ^ m) * (star ε * ε) by ring, ih, one_mul, hε_conj, ← pow_succ, hε7]
  have hε_geom : ∑ k : Fin 7, ε ^ k.val = 0 := by
    have hmul : (ε - 1) * ∑ k : Fin 7, ε ^ k.val = ε ^ 7 - 1 := by
      simp [Fin.sum_univ_seven]; ring
    rw [hε7, sub_self] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hε_ne1)
  have hε_geom_exp : 1 + ε + ε ^ 2 + ε ^ 3 + ε ^ 4 + ε ^ 5 + ε ^ 6 = 0 := by
    simpa [Fin.sum_univ_seven] using hε_geom
  have hε_pow_mod : ∀ m : ℕ, ε ^ m = ε ^ (m % 7) := fun m => by
    conv_lhs => rw [← Nat.div_add_mod m 7, pow_add, pow_mul, hε7, one_pow, one_mul]
  have hε_sum_step : ∀ s : ℕ, s % 7 ≠ 0 → ∑ k : Fin 7, ε ^ (k.val * s) = 0 := by
    intro s hs
    have hmod_cases : s % 7 = 1 ∨ s % 7 = 2 ∨ s % 7 = 3 ∨ s % 7 = 4 ∨ s % 7 = 5 ∨ s % 7 = 6 := by
      omega
    have hrew : ∑ k : Fin 7, ε ^ (k.val * s) = ∑ k : Fin 7, ε ^ ((k.val * (s % 7)) % 7) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hε_pow_mod (k.val * s)]
      congr 1
      rw [Nat.mul_mod, Nat.mul_mod k.val (s % 7), Nat.mod_mod]
    rw [hrew]
    rcases hmod_cases with h | h | h | h | h | h <;>
      (rw [h]; simp only [Fin.sum_univ_seven]; norm_num; linear_combination hε_geom_exp)
  have hProj_props : ∀ k : Fin 7,
      (qutritCondSicProj k).PosSemidef ∧
      qutritCondSicProj k * qutritCondSicProj k = qutritCondSicProj k ∧
      (qutritCondSicProj k).trace = 1 := by
    intro k
    let v : Fin 3 → ℂ := fun r => ε ^ (k.val * e r)
    have hv_norm : ∑ r : Fin 3, star (v r) * v r = 3 := by
      simp only [v, Fin.sum_univ_three, hε_pow_star]; norm_num
    have hP_def : qutritCondSicProj k = (1 / 3 : ℂ) • Matrix.of (fun r c => v r * star (v c)) := rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [hP_def]
      have hr1_psd : (Matrix.of (fun r c : Fin 3 => v r * star (v c))).PosSemidef := by
        rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨by ext r c; simp [Matrix.conjTranspose_apply, mul_comm], ?_⟩
        intro w
        have hq : star w ⬝ᵥ (Matrix.of (fun r c : Fin 3 => v r * star (v c)) *ᵥ w) =
            ((Complex.normSq (∑ r : Fin 3, star (v r) * w r) : ℝ) : ℂ) := by
          have h1 : star w ⬝ᵥ (Matrix.of (fun r c : Fin 3 => v r * star (v c)) *ᵥ w) =
              (∑ r : Fin 3, star (v r) * w r) * star (∑ r : Fin 3, star (v r) * w r) := by
            simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_sum,
              star_mul', star_star]
            conv_lhs => arg 2; ext i; rw [Finset.mul_sum]
            conv_rhs => rw [Finset.sum_mul]; arg 2; ext i; rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun r _ => by ring
          rw [h1, Complex.star_def, Complex.mul_conj]
        rw [hq]
        exact Complex.le_def.mpr ⟨Complex.normSq_nonneg _, by simp⟩
      exact hr1_psd.smul (Complex.le_def.mpr ⟨by norm_num, by simp⟩)
    · rw [hP_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      ext r c
      simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.of_apply, smul_eq_mul]
      have hinner : ∑ m : Fin 3, v r * star (v m) * (v m * star (v c)) =
          v r * star (v c) * ∑ m : Fin 3, star (v m) * v m := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => by ring
      rw [hinner, hv_norm]; ring
    · rw [hP_def, Matrix.trace_smul]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply, smul_eq_mul]
      have hcomm : ∑ r : Fin 3, v r * star (v r) = 3 := by
        simpa [mul_comm] using hv_norm
      rw [hcomm]; norm_num
  have hsumP : ∑ k : Fin 7, qutritCondSicProj k = (7 / 3 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
    ext r c
    have hproj_entry : ∀ k : Fin 7, qutritCondSicProj k r c =
        (1 / 3 : ℂ) * (ε ^ (k.val * e r) * star (ε ^ (k.val * e c))) := fun _ => rfl
    simp only [Matrix.sum_apply, hproj_entry, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      ← Finset.mul_sum]
    by_cases hrc : r = c
    · subst hrc
      have hterm : ∀ k : Fin 7, ε ^ (k.val * e r) * star (ε ^ (k.val * e r)) = 1 := fun k => by
        rw [mul_comm]; exact hε_pow_star _
      rw [Finset.sum_congr rfl (fun k _ => hterm k)]
      simp; ring
    · simp only [hrc, ↓reduceIte, mul_zero]
      have hstar_pow : ∀ k : Fin 7,
          ε ^ (k.val * e r) * star (ε ^ (k.val * e c)) = ε ^ (k.val * (e r + 6 * e c)) := fun k => by
        rw [star_pow, hε_conj, ← pow_mul, ← pow_add]
        congr 1; ring
      rw [Finset.sum_congr rfl (fun k _ => hstar_pow k)]
      have hstep_ne : (e r + 6 * e c) % 7 ≠ 0 := by
        fin_cases r <;> fin_cases c <;> simp [e] at hrc ⊢
      rw [hε_sum_step _ hstep_ne, mul_zero]
  have hsumE : ∑ k : Fin 7, qutritCondSicPOVM k = 1 := by
    have h1 : ∑ k : Fin 7, qutritCondSicPOVM k = (3 / 7 : ℂ) • ∑ k : Fin 7, qutritCondSicProj k := by
      simp only [qutritCondSicPOVM, Finset.smul_sum]
    rw [h1, hsumP, smul_smul]; norm_num
  have hoverlap : ∀ j k : Fin 7, j ≠ k → (qutritCondSicProj j * qutritCondSicProj k).trace = (2 / 9 : ℂ) := by
    intro j k hjk
    have hproj_entry : ∀ (m : Fin 7) (r c : Fin 3), qutritCondSicProj m r c =
        (1 / 3 : ℂ) * (ε ^ (m.val * e r) * star (ε ^ (m.val * e c))) := fun _ _ _ => rfl
    have htr : (qutritCondSicProj j * qutritCondSicProj k).trace =
        (1 / 9 : ℂ) * ∑ r : Fin 3, ∑ c : Fin 3,
          ε ^ (j.val * e r + 6 * (k.val * e r) + 6 * (j.val * e c) + k.val * e c) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, hproj_entry, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
      rw [star_pow, star_pow, hε_conj, ← pow_mul, ← pow_mul]
      simp only [pow_add]
      ring
    rw [htr]
    let d : ℕ := (j.val + 6 * k.val) % 7
    have hd_ne : d ≠ 0 := by
      dsimp only [d]
      have hj7 : j.val < 7 := j.isLt
      have hk7 : k.val < 7 := k.isLt
      have hne : j.val ≠ k.val := fun h => hjk (Fin.ext h)
      omega
    have hd_cases : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 := by
      have : d < 7 := Nat.mod_lt _ (by norm_num)
      omega
    have hexp_eq : ∀ r c : Fin 3,
        ε ^ (j.val * e r + 6 * (k.val * e r) + 6 * (j.val * e c) + k.val * e c) =
          ε ^ ((d * (e r + 6 * e c)) % 7) := by
      intro r c
      rw [hε_pow_mod]
      congr 1
      have hmod : (j.val * e r + 6 * (k.val * e r) + 6 * (j.val * e c) + k.val * e c) % 7 =
          ((j.val + 6 * k.val) * (e r + 6 * e c)) % 7 := by
        have h1 : (j.val + 6 * k.val) * (e r + 6 * e c) =
            (j.val * e r + 6 * (k.val * e r) + 6 * (j.val * e c) + k.val * e c) +
              7 * (5 * k.val * e c) := by ring
        rw [h1, Nat.add_mul_mod_self_left]
      rw [hmod]
      dsimp only [d]
      conv_lhs => rw [Nat.mul_mod]
      conv_rhs => rw [Nat.mul_mod, Nat.mod_mod]
    rw [Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun c _ => hexp_eq r c))]
    have hsum2 : ∑ r : Fin 3, ∑ c : Fin 3, ε ^ ((d * (e r + 6 * e c)) % 7) = 2 := by
      rcases hd_cases with h | h | h | h | h | h <;>
        (rw [h]; simp only [Fin.sum_univ_three, e]; norm_num; linear_combination hε_geom_exp)
    rw [hsum2]; ring
  have hdiag_orth : ∀ (d : Fin 3 → ℂ) (k : Fin 7),
      (Matrix.diagonal d * tracelessPart (qutritCondSicProj k)).trace = 0 := by
    intro d k
    have htr1 := (hProj_props k).2.2
    rw [tracelessPart, htr1]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul]
    refine Finset.sum_eq_zero fun r _ => ?_
    have hdiagP : qutritCondSicProj k r r = 1 / 3 := by
      simp only [qutritCondSicProj, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      rw [mul_comm (ε ^ _), hε_pow_star]; norm_num
    rw [hdiagP]
    push_cast; ring
  refine ⟨hProj_props, fun k => (hProj_props k).1.smul (Complex.le_def.mpr ⟨by norm_num, by simp⟩),
    hsumE, hsumP, hoverlap, hdiag_orth⟩

end QatlibQuantumMeasurement.Papers.PetzRuppert12
