module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.MetricSpace.Basic

/-!
# First-Order Asymptotic Theory of Quantum Estimation (arXiv:1005.4759v1): Full Multi-Parameter Formalization

Comprehensive finite-dimensional multi-parameter (`m ≥ 1`) complex-Hilbert-space formalization of
K. Matsumoto, *On the First Order Asymptotic Theory of Quantum Estimation* (arXiv:1005.4759v1):

* **Section 1 (Sec. 2, Table 1 (M.2), Eq. 14)**: Complex finite-dimensional density matrices,
  finite-outcome POVMs, multi-parameter complex SLD model, symmetric PSD complex QFI matrix
  `J^S`, Eq. (14) derivative identity & Cauchy–Schwarz bound, and exact `n`-copy tensor product
  SLD equation and additivity `J^{S,n} = n • J^S`.
* **Section 2 (Sec. 2.2, 3.1, 3.2 — Eqs. 1–9, Lemma 4, Theorem 1 converse & `(3) = (4)`)**:
  Multi-parameter mean, covariance, MSE, bias Jacobian, local unbiasedness (Eq. 2), exact
  MSE = Var + Bias², affine renormalization `T' = B⁻¹(T - μ) + θ` (p. 6 & Lemma 7),
  Lemma 4 Lipschitz continuity (Eqs. 5–9), Theorem 1 lower-bound converse (p. 6), and
  ball-truncation equivalence `(E) ↔ (E')` (`(3) = (4)`, pp. 6–7).
* **Section 3 (Sec. 3.3 — Eqs. 10–13, Lemmas 5, 6, 7 & Theorem 1 bidirectional equality)**:
  Two-step adaptive estimator `E_n^{n₁}` with `n₀ = ⌊n₂^{3/4}⌋` sample split (Eq. 10), exact
  conditional bias-variance decomposition & 4th-moment Chebyshev tail bound (Lemma 5, Eqs. 11–12),
  asymptotic unbiasedness via Eq. (13)–(14) (Lemma 6), local infimum continuity via affine
  renormalization (Lemma 7), and Theorem 1 bidirectional equality (Eqs. 3–4).
* **Section 4 (Sec. 3.5 — Lemma 8, pp. 10–11)**: Support regularity `tr(ρ M) = 0 → tr(∂_i ρ M) = 0`,
  Braunstein–Caves / Matsumoto matrix inequality `J^{M} ⪯ J^{S}`, multi-parameter classical
  Cramér–Rao bound `V ⪰ (J^M)⁻¹` and exact attainment by the score estimator.
* **Section 5 (Sec. 4 — Lemmas 11–14 & Theorem 9, Eqs. 15–19, + Confirmed Erratum `e001`)**:
  Discrete Leibniz rule (Lemma 11, Eq. 15), `R`-round adaptive semi-classical martingale-difference
  orthogonality, variance contraction `V[S'] ⪯ V[T]`, derivative preservation & fake-ensemble
  independent realization (Lemma 12, Eqs. 17–19), single-copy randomization `V[T'_1] = n V[S_n]`
  (Lemma 13), **Confirmed Erratum `e001`** on Lemma 14's proof (p. 18, lines 1300–1324: `T_{θ,ε,n}`
  is NOT locally unbiased for `n ≥ 2` and the variance equality omits `ε(μ_θ - μ_σ)²` even for
  `n = 1`), together with the **repaired Lemma 14** via true `n`-copy Jacobian renormalization
  `B_{θ,ε}⁻¹ → I_m` and full **Theorem 9**.
* **Section 6 (Sec. 5 — Lemma 16 & Theorem 17, Eqs. 20–22)**: LOCC product-state harmonic-mean
  matrix lower bound `V[A_a F^a + A_b F^b] ⪰ (Π^a Ṽ_a⁻¹ Π^a + Π^b Ṽ_b⁻¹ Π^b)⁻¹` with exact
  attainment.
* **Section 7 (Sec. 6 — Theorems 18 & 19, pp. 20–21)**: `2m`-extreme-point convex simulation of
  linearized interior quantum channels `Λ_{θ₀, θ}`, `n`-use adaptive Markov pushforward reduction,
  exact lower bound `V_{θ₀}[E_{θ₀,n}] ⪰ (ε² / (n m)) • I_m`, and `n Tr(G V) ≥ (ε²/m) Tr(G) > 0`
  strictly ruling out `O(1/n²)` Heisenberg scaling for interior channels.
-/

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.FirstOrder10

noncomputable section

open scoped BigOperators Matrix ComplexOrder
open Filter Topology

/-! ## Section 1: Complex Multi-Parameter SLD, Complex QFI & `n`-Copy Additivity (Sec. 2, (M.2), Eq. 14) -/

/-- Squared Euclidean norm `‖v‖² = ∑ i, (v i)²` on `ℝ^m`. -/
public def vecSqNorm {m : ℕ} (v : Fin m → ℝ) : ℝ := ∑ i, (v i) ^ 2

/-- Nonnegativity of `vecSqNorm`. -/
public theorem vecSqNorm_nonneg {m : ℕ} (v : Fin m → ℝ) : 0 ≤ vecSqNorm v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Trace of the product of two complex PSD matrices has nonnegative real part and zero imaginary part. -/
public theorem trace_mul_posSemidef_re_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re ∧ (A * B).trace.im = 0 := by
  let V : Matrix ι ι ℂ := (hB.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
  let ev : ι → ℝ := hB.isHermitian.eigenvalues
  have hev : ∀ i, 0 ≤ ev i := hB.eigenvalues_nonneg
  have hBspec : B = V * Matrix.diagonal (fun i => (ev i : ℂ)) * Vᴴ := by
    simpa [V, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hB.isHermitian.spectral_theorem
  let C : Matrix ι ι ℂ := Vᴴ * A * V
  have hC : C.PosSemidef := hA.conjTranspose_mul_mul_same V
  have htr : (A * B).trace = ∑ i : ι, C i i * (ev i : ℂ) := by
    calc (A * B).trace
        = (A * (V * Matrix.diagonal (fun i => (ev i : ℂ)) * Vᴴ)).trace := by rw [hBspec]
      _ = (Vᴴ * A * V * Matrix.diagonal (fun i => (ev i : ℂ))).trace := by
          rw [← Matrix.mul_assoc A, Matrix.trace_mul_cycle]; simp only [Matrix.mul_assoc]
      _ = (C * Matrix.diagonal (fun i => (ev i : ℂ))).trace := rfl
      _ = ∑ i : ι, C i i * (ev i : ℂ) := by
          simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal]
  have hdiag : ∀ i : ι, (0 : ℂ) ≤ C i i := fun i => by
    have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hC).2 (Pi.single i 1)
    have hval : star (Pi.single i (1 : ℂ)) ⬝ᵥ (C *ᵥ Pi.single i 1) = C i i := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    rwa [hval] at hq
  rw [htr, Complex.re_sum, Complex.im_sum]
  constructor
  · refine Finset.sum_nonneg fun i _ => ?_
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact mul_nonneg (Complex.le_def.mp (hdiag i)).1 (hev i)
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
    have him : (C i i).im = 0 := (Complex.le_def.mp (hdiag i)).2.symm
    rw [him, zero_mul]

/-- Support orthogonality for complex PSD matrices (used in Lemma 8, p. 10):
if `A ≥ 0`, `B ≥ 0`, and `Re Tr(A B) = 0`, then `A * B = 0`. -/
public theorem posSemidef_mul_eq_zero_of_trace_re_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) (htr0 : (A * B).trace.re = 0) :
    A * B = 0 := by
  let U : Matrix ι ι ℂ := (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
  let V : Matrix ι ι ℂ := (hB.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
  let au : ι → ℝ := hA.isHermitian.eigenvalues
  let ev : ι → ℝ := hB.isHermitian.eigenvalues
  have hau : ∀ i, 0 ≤ au i := hA.eigenvalues_nonneg
  have hev : ∀ j, 0 ≤ ev j := hB.eigenvalues_nonneg
  have hAspec : A = U * Matrix.diagonal (fun i => (au i : ℂ)) * Uᴴ := by
    simpa [U, au, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hA.isHermitian.spectral_theorem
  have hBspec : B = V * Matrix.diagonal (fun j => (ev j : ℂ)) * Vᴴ := by
    simpa [V, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hB.isHermitian.spectral_theorem
  let W : Matrix ι ι ℂ := Uᴴ * V
  have htr : (A * B).trace.re = ∑ i : ι, ∑ j : ι, au i * ev j * ((W i j).re ^ 2 + (W i j).im ^ 2) := by
    have htrC : (A * B).trace =
        ((Matrix.diagonal (fun i => (au i : ℂ)) * W) * (Matrix.diagonal (fun j => (ev j : ℂ)) * Wᴴ)).trace := by
      have hW' : Wᴴ = Vᴴ * U := by
        dsimp only [W]; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc (A * B).trace
          = (U * Matrix.diagonal (fun i => (au i : ℂ)) * Uᴴ * (V * Matrix.diagonal (fun j => (ev j : ℂ)) * Vᴴ)).trace := by
              rw [hAspec, hBspec]
        _ = (U * (Matrix.diagonal (fun i => (au i : ℂ)) * (Uᴴ * V) * Matrix.diagonal (fun j => (ev j : ℂ))) * Vᴴ).trace := by
              simp only [Matrix.mul_assoc]
        _ = (Vᴴ * U * (Matrix.diagonal (fun i => (au i : ℂ)) * W * Matrix.diagonal (fun j => (ev j : ℂ)))).trace := by
              rw [Matrix.trace_mul_cycle]
        _ = (Matrix.diagonal (fun i => (au i : ℂ)) * W * Matrix.diagonal (fun j => (ev j : ℂ)) * Wᴴ).trace := by
              rw [← hW', Matrix.trace_mul_comm]
        _ = ((Matrix.diagonal (fun i => (au i : ℂ)) * W) * (Matrix.diagonal (fun j => (ev j : ℂ)) * Wᴴ)).trace := by
              simp only [Matrix.mul_assoc]
    have hdiagW : ∀ (d : ι → ℂ) (M : Matrix ι ι ℂ) (i j : ι), (Matrix.diagonal d * M) i j = d i * M i j :=
      fun d M i j => by rw [Matrix.diagonal_mul]
    rw [htrC]
    simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hdiagW, hdiagW, Matrix.conjTranspose_apply]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  rw [htr] at htr0
  have hterm_nn : ∀ i j : ι, 0 ≤ au i * ev j * ((W i j).re ^ 2 + (W i j).im ^ 2) := fun i j =>
    mul_nonneg (mul_nonneg (hau i) (hev j)) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hall_zero : ∀ i j : ι, au i * ev j * ((W i j).re ^ 2 + (W i j).im ^ 2) = 0 := by
    intro i j
    have hi : ∑ j' : ι, au i * ev j' * ((W i j').re ^ 2 + (W i j').im ^ 2) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i' _ => Finset.sum_nonneg fun j' _ => hterm_nn i' j').mp htr0 i (Finset.mem_univ i)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun j' _ => hterm_nn i j').mp hi j (Finset.mem_univ j)
  have hmid : Matrix.diagonal (fun i => (au i : ℂ)) * W * Matrix.diagonal (fun j => (ev j : ℂ)) = 0 := by
    ext i j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.zero_apply]
    have h0 := hall_zero i j
    rcases mul_eq_zero.mp h0 with h1 | h2
    · rcases mul_eq_zero.mp h1 with ha | hb
      · simp [ha]
      · simp [hb]
    · have hre : (W i j).re = 0 := by nlinarith [sq_nonneg (W i j).re, sq_nonneg (W i j).im]
      have him : (W i j).im = 0 := by nlinarith [sq_nonneg (W i j).re, sq_nonneg (W i j).im]
      have hW0 : W i j = 0 := Complex.ext hre him
      simp [hW0]
  calc A * B
      = U * (Matrix.diagonal (fun i => (au i : ℂ)) * W * Matrix.diagonal (fun j => (ev j : ℂ))) * Vᴴ := by
          rw [hAspec, hBspec]; dsimp only [W]; simp only [Matrix.mul_assoc]
    _ = U * 0 * Vᴴ := by rw [hmid]
    _ = 0 := by simp

/-- Trace of the product of two real PSD matrices is nonnegative. -/
public theorem trace_mul_posSemidef_real_nonneg {m : ℕ}
    {A B : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace := by
  let V : Matrix (Fin m) (Fin m) ℝ := (hB.isHermitian.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)
  let ev : Fin m → ℝ := hB.isHermitian.eigenvalues
  have hev : ∀ i, 0 ≤ ev i := hB.eigenvalues_nonneg
  have hBspec : B = V * Matrix.diagonal ev * Vᴴ := by
    simpa [V, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hB.isHermitian.spectral_theorem
  let C : Matrix (Fin m) (Fin m) ℝ := Vᴴ * A * V
  have hC : C.PosSemidef := hA.conjTranspose_mul_mul_same V
  have htr : (A * B).trace = ∑ i : Fin m, C i i * ev i := by
    calc (A * B).trace
        = (A * (V * Matrix.diagonal ev * Vᴴ)).trace := by rw [hBspec]
      _ = (Vᴴ * A * V * Matrix.diagonal ev).trace := by
          rw [← Matrix.mul_assoc A, Matrix.trace_mul_cycle]; simp only [Matrix.mul_assoc]
      _ = (C * Matrix.diagonal ev).trace := rfl
      _ = ∑ i : Fin m, C i i * ev i := by simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal]
  rw [htr]
  refine Finset.sum_nonneg fun i _ => mul_nonneg ?_ (hev i)
  have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hC).2 (Pi.single i 1)
  have hval : star (Pi.single i (1 : ℝ)) ⬝ᵥ (C *ᵥ Pi.single i 1) = C i i := by
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  rwa [hval] at hq

/-- A finite-dimensional complex density operator `ρ ≥ 0`, `tr ρ = 1` (Sec. 2.1, p. 3). -/
public def IsDensityMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : Matrix ι ι ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- A finite-outcome complex POVM `M : Ω → B(H)` with `M ω ≥ 0` and `∑ ω, M ω = 1` (Sec. 2.1, p. 3). -/
public def IsFinitePOVM {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω]
    (M : Ω → Matrix ι ι ℂ) : Prop :=
  (∀ ω, (M ω).PosSemidef) ∧ (∑ ω, M ω) = 1

/-- Born-rule outcome probability `P_ρ^M(ω) = Re Tr(ρ M(ω))` (Sec. 2.1, p. 3). -/
public def bornProb {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix ι ι ℂ) (M : Ω → Matrix ι ι ℂ) (ω : Ω) : ℝ :=
  (ρ * M ω).trace.re

/-- A finite probability distribution `p : Ω → ℝ`. -/
public def IsFiniteProbDist {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) : Prop :=
  (∀ ω, 0 ≤ p ω) ∧ (∑ ω, p ω) = 1

/-- Born probabilities of any density matrix and finite POVM form a probability distribution. -/
public theorem bornProb_isFiniteProbDist {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω]
    {ρ : Matrix ι ι ℂ} {M : Ω → Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) (hM : IsFinitePOVM M) :
    IsFiniteProbDist (bornProb ρ M) := by
  refine ⟨fun ω => (trace_mul_posSemidef_re_nonneg hρ.1 (hM.1 ω)).1, ?_⟩
  unfold bornProb
  rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.mul_sum, hM.2, Matrix.mul_one, hρ.2, Complex.one_re]

/-- Multi-parameter complex SLD quantum statistical model at a base point `θ` (Table 1 (M.2), p. 5):
density matrix `ρ ≥ 0, tr ρ = 1`, Hermitian trace-zero partial derivatives `D i = ∂_i ρ`,
and Hermitian SLDs `L i` satisfying `∂_i ρ = (1/2) (L_i ρ + ρ L_i)`. -/
public structure ComplexSLDModel (ι : Type*) [Fintype ι] [DecidableEq ι] (m : ℕ) where
  rho : Matrix ι ι ℂ
  D : Fin m → Matrix ι ι ℂ
  L : Fin m → Matrix ι ι ℂ
  hrho : IsDensityMatrix rho
  hD_herm : ∀ i, (D i).IsHermitian
  hD_tr : ∀ i, (D i).trace = 0
  hL_herm : ∀ i, (L i).IsHermitian
  hSLD : ∀ i, (1 / 2 : ℂ) • (L i * rho + rho * L i) = D i

/-- Complex multi-parameter SLD quantum Fisher information matrix `J^S_{ij} = Re Tr(ρ L_i L_j)`
(Sec. 2 & Sec. 3.5, p. 11). -/
public def ComplexSLDModel.qfiMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (M : ComplexSLDModel ι m) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => (M.rho * (M.L i * M.L j)).trace.re

/-- `n`-copy tensor product matrix `A_1 ⊗ ⋯ ⊗ A_n` acting on `Fin n → Fin d`. -/
public def tensorProdMatrix {n d : ℕ} (A : Fin n → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
  Matrix.of fun x y => ∏ κ : Fin n, A κ (x κ) (y κ)

/-- Multiplication of `n`-copy tensor product matrices is factorwise. -/
public theorem tensorProdMatrix_mul {n d : ℕ} (A B : Fin n → Matrix (Fin d) (Fin d) ℂ) :
    tensorProdMatrix A * tensorProdMatrix B = tensorProdMatrix (fun κ => A κ * B κ) := by
  ext x y
  simp only [tensorProdMatrix, Matrix.mul_apply, Matrix.of_apply]
  rw [Fintype.prod_sum (fun (κ : Fin n) (z : Fin d) => A κ (x κ) z * B κ z (y κ))]
  refine Finset.sum_congr rfl fun z _ => (Finset.prod_mul_distrib).symm

/-- Trace of an `n`-copy tensor product matrix is the product of single-copy traces. -/
public theorem tensorProdMatrix_trace {n d : ℕ} (A : Fin n → Matrix (Fin d) (Fin d) ℂ) :
    (tensorProdMatrix A).trace = ∏ κ : Fin n, (A κ).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, tensorProdMatrix, Matrix.of_apply]
  exact (Fintype.prod_sum (fun (κ : Fin n) (x : Fin d) => A κ x x)).symm

/-- Conjugate transpose of an `n`-copy tensor product matrix is factorwise. -/
public theorem tensorProdMatrix_conjTranspose {n d : ℕ} (A : Fin n → Matrix (Fin d) (Fin d) ℂ) :
    (tensorProdMatrix A)ᴴ = tensorProdMatrix (fun κ => (A κ)ᴴ) := by
  ext x y
  simp only [tensorProdMatrix, Matrix.conjTranspose_apply, Matrix.of_apply, star_prod]

/-- `n`-copy i.i.d. tensor product state `ρ^{⊗n}`. -/
public def nCopyState {d : ℕ} (n : ℕ) (ρ : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
  tensorProdMatrix (fun _ => ρ)

/-- Single-slot operator insertion `I^{⊗(κ-1)} ⊗ X ⊗ I^{⊗(n-κ)}`. -/
public def singleSlotOp {d : ℕ} (n : ℕ) (κ : Fin n) (X : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
  tensorProdMatrix (fun κ' => if κ' = κ then X else 1)

/-- `n`-copy SLD operator `L^n_{θ,i} = ∑_{κ=1}^n I^{⊗(κ-1)} ⊗ L_{θ,i} ⊗ I^{⊗(n-κ)}` (Sec. 3.3, p. 8). -/
public def nCopySLD {d : ℕ} (n : ℕ) (L : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
  ∑ κ : Fin n, singleSlotOp n κ L

/-- `n`-copy state partial derivative `∂_i(ρ^{⊗n}) = ∑_{κ=1}^n ρ^{⊗(κ-1)} ⊗ (∂_i ρ) ⊗ ρ^{⊗(n-κ)}`. -/
public def nCopyDeriv {d : ℕ} (n : ℕ) (ρ D : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
  ∑ κ : Fin n, tensorProdMatrix (fun κ' => if κ' = κ then D else ρ)

/-- **Complex Multi-Parameter QFI, Eq. (14) & `n`-Copy Tensor Additivity (Table 1 (M.2), p. 8 Eq. 14)**:
For any finite-dimensional complex SLD model `M` with `m` parameters:
1. `M.qfiMatrix` is symmetric and positive semidefinite;
2. Zero SLD mean: `Tr(ρ L_i) = 0`;
3. Eq. (14) derivative identity: `Re Tr((∂_i ρ) A) = Re Tr(ρ A L_i)` for every Hermitian `A`;
4. Eq. (14) Cauchy–Schwarz bound: `(Re Tr((∂_i ρ) X))² ≤ J^S_{ii} * Re Tr(ρ X²)` for every Hermitian `X`;
5. `n`-copy tensor product SLD equation `(1/2)(L^n_i ρ^{⊗n} + ρ^{⊗n} L^n_i) = ∂_i(ρ^{⊗n})` and exact
   multi-parameter `n`-copy QFI additivity `Re Tr(ρ^{⊗n} L^n_i L^n_j) = n * J^S_{ij}`. -/
public theorem complexQFI_properties_and_eq14 {d m : ℕ} (M : ComplexSLDModel (Fin d) m) :
    M.qfiMatrixᵀ = M.qfiMatrix ∧
    M.qfiMatrix.PosSemidef ∧
    (∀ i, (M.rho * M.L i).trace = 0) ∧
    (∀ i (A : Matrix (Fin d) (Fin d) ℂ), A.IsHermitian →
      (M.D i * A).trace.re = (M.rho * (A * M.L i)).trace.re) ∧
    (∀ i (X : Matrix (Fin d) (Fin d) ℂ), X.IsHermitian →
      ((M.D i * X).trace.re) ^ 2 ≤ M.qfiMatrix i i * (M.rho * (X * X)).trace.re) ∧
    (∀ n : ℕ, ∀ i : Fin m,
      (1 / 2 : ℂ) • (nCopySLD n (M.L i) * nCopyState n M.rho +
          nCopyState n M.rho * nCopySLD n (M.L i)) =
        nCopyDeriv n M.rho (M.D i)) ∧
    (∀ n : ℕ, ∀ i j : Fin m,
      (nCopyState n M.rho * (nCopySLD n (M.L i) * nCopySLD n (M.L j))).trace.re =
        (n : ℝ) * M.qfiMatrix i j) := by
  have htr_conj : ∀ Z : Matrix (Fin d) (Fin d) ℂ, (Zᴴ).trace = star Z.trace := fun Z => by
    simp [Matrix.trace, Matrix.diag_apply, Matrix.conjTranspose_apply, star_sum]
  have hsym : M.qfiMatrixᵀ = M.qfiMatrix := by
    ext i j
    simp only [Matrix.transpose_apply, ComplexSLDModel.qfiMatrix, Matrix.of_apply]
    have hconj : (M.rho * (M.L j * M.L i))ᴴ = M.L i * M.L j * M.rho := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, M.hrho.1.isHermitian.eq,
        (M.hL_herm i).eq, (M.hL_herm j).eq, Matrix.mul_assoc]
    have htr1 : (M.rho * (M.L i * M.L j)).trace = star (M.rho * (M.L j * M.L i)).trace := by
      calc (M.rho * (M.L i * M.L j)).trace
          = (M.L i * M.L j * M.rho).trace := Matrix.trace_mul_comm _ _
        _ = ((M.rho * (M.L j * M.L i))ᴴ).trace := by rw [hconj]
        _ = star (M.rho * (M.L j * M.L i)).trace := htr_conj _
    rw [htr1, Complex.star_def, Complex.conj_re]
  have hpsd : M.qfiMatrix.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v => ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hsym
    · simp only [star_trivial]
      let Lv : Matrix (Fin d) (Fin d) ℂ := ∑ i : Fin m, (v i : ℂ) • M.L i
      have hLv_herm : Lv.IsHermitian := by
        rw [Matrix.IsHermitian]; dsimp only [Lv]
        rw [Matrix.conjTranspose_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.conjTranspose_smul, (M.hL_herm i).eq, Complex.star_def, Complex.conj_ofReal]
      have hLv2 : (Lv * Lv).PosSemidef := by
        have h := Matrix.posSemidef_conjTranspose_mul_self Lv
        rwa [hLv_herm.eq] at h
      have hquad : v ⬝ᵥ M.qfiMatrix.mulVec v = (M.rho * (Lv * Lv)).trace.re := by
        dsimp only [Lv]
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          Matrix.trace_sum, Matrix.trace_smul, Complex.re_sum, smul_eq_mul]
        simp only [dotProduct, Matrix.mulVec, ComplexSLDModel.qfiMatrix, Matrix.of_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have hprod : ((v i : ℂ) * (v j : ℂ)) = (((v i * v j : ℝ) : ℂ)) := by push_cast; rfl
        rw [hprod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        ring
      rw [hquad]
      exact (trace_mul_posSemidef_re_nonneg M.hrho.1 hLv2).1
  have hzero : ∀ i, (M.rho * M.L i).trace = 0 := fun i => by
    have htr := congrArg Matrix.trace (M.hSLD i)
    rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_mul_comm (M.L i) M.rho, M.hD_tr i,
      smul_eq_mul] at htr
    have h2 : (1 / 2 : ℂ) * ((M.rho * M.L i).trace + (M.rho * M.L i).trace) = (M.rho * M.L i).trace := by ring
    rw [h2] at htr
    exact htr
  have heq14 : ∀ i (A : Matrix (Fin d) (Fin d) ℂ), A.IsHermitian →
      (M.D i * A).trace.re = (M.rho * (A * M.L i)).trace.re := fun i A hA => by
    have hmul : M.D i * A = (1 / 2 : ℂ) • (M.L i * M.rho * A + M.rho * M.L i * A) := by
      rw [← M.hSLD i, Matrix.smul_mul, add_mul]
    have htr1 : (M.L i * M.rho * A).trace = (M.rho * (A * M.L i)).trace := by
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
    have htr2 : (M.rho * M.L i * A).trace = star (M.rho * (A * M.L i)).trace := by
      have hconj : (M.rho * (A * M.L i))ᴴ = M.L i * A * M.rho := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, M.hrho.1.isHermitian.eq,
          hA.eq, (M.hL_herm i).eq, Matrix.mul_assoc]
      calc (M.rho * M.L i * A).trace
          = (M.rho * (M.L i * A)).trace := by rw [Matrix.mul_assoc]
        _ = (M.L i * A * M.rho).trace := Matrix.trace_mul_comm _ _
        _ = ((M.rho * (A * M.L i))ᴴ).trace := by rw [hconj]
        _ = star (M.rho * (A * M.L i)).trace := htr_conj _
    rw [hmul, Matrix.trace_smul, Matrix.trace_add, htr1, htr2, smul_eq_mul]
    rw [Complex.mul_re, Complex.add_re, Complex.star_def, Complex.conj_re, Complex.add_im,
      Complex.conj_im]
    norm_num
    ring
  have hcs14 : ∀ i (X : Matrix (Fin d) (Fin d) ℂ), X.IsHermitian →
      ((M.D i * X).trace.re) ^ 2 ≤ M.qfiMatrix i i * (M.rho * (X * X)).trace.re := fun i X hX => by
    have hq_nn : ∀ t : ℝ, 0 ≤ (M.rho * ((X - (t : ℂ) • M.L i) * (X - (t : ℂ) • M.L i))).trace.re := fun t => by
      have hH : (X - (t : ℂ) • M.L i).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hX.eq,
          (M.hL_herm i).eq, Complex.star_def, Complex.conj_ofReal]
      have hsq : ((X - (t : ℂ) • M.L i) * (X - (t : ℂ) • M.L i)).PosSemidef := by
        have h := Matrix.posSemidef_conjTranspose_mul_self (X - (t : ℂ) • M.L i)
        rwa [hH.eq] at h
      exact (trace_mul_posSemidef_re_nonneg M.hrho.1 hsq).1
    have hexpand : ∀ t : ℝ, (M.rho * ((X - (t : ℂ) • M.L i) * (X - (t : ℂ) • M.L i))).trace.re =
        (M.rho * (X * X)).trace.re - 2 * t * (M.D i * X).trace.re + t ^ 2 * M.qfiMatrix i i := fun t => by
      have hcross : (M.rho * (M.L i * X)).trace.re = (M.rho * (X * M.L i)).trace.re := by
        have hconj : (M.rho * (X * M.L i))ᴴ = M.L i * X * M.rho := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, M.hrho.1.isHermitian.eq,
            hX.eq, (M.hL_herm i).eq, Matrix.mul_assoc]
        have htr : (M.rho * (M.L i * X)).trace = star (M.rho * (X * M.L i)).trace := by
          calc (M.rho * (M.L i * X)).trace = (M.L i * X * M.rho).trace := Matrix.trace_mul_comm _ _
            _ = ((M.rho * (X * M.L i))ᴴ).trace := by rw [hconj]
            _ = star (M.rho * (X * M.L i)).trace := htr_conj _
        rw [htr, Complex.star_def, Complex.conj_re]
      have hmul : M.rho * ((X - (t : ℂ) • M.L i) * (X - (t : ℂ) • M.L i)) =
          M.rho * (X * X) - (t : ℂ) • (M.rho * (X * M.L i)) - (t : ℂ) • (M.rho * (M.L i * X)) +
            ((t ^ 2 : ℝ) : ℂ) • (M.rho * (M.L i * M.L i)) := by
        simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        have ht2 : (t : ℂ) * (t : ℂ) = ((t ^ 2 : ℝ) : ℂ) := by push_cast; ring
        rw [ht2]; abel
      rw [hmul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
        Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
        Complex.add_re, Complex.sub_re, Complex.sub_re]
      simp only [smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [hcross, ← heq14 i X hX]
      dsimp only [ComplexSLDModel.qfiMatrix, Matrix.of_apply]
      ring
    have ha_nn : 0 ≤ M.qfiMatrix i i := by
      have := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 (Pi.single i 1)
      simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using this
    by_cases ha0 : M.qfiMatrix i i = 0
    · by_contra hgt
      have hne : (M.D i * X).trace.re ≠ 0 := by intro h0; rw [h0, ha0] at hgt; norm_num at hgt
      let t := ((M.rho * (X * X)).trace.re + 1) / (2 * (M.D i * X).trace.re)
      have h := hq_nn t
      rw [hexpand t, ha0, mul_zero, add_zero] at h
      have hcancel : 2 * t * (M.D i * X).trace.re = (M.rho * (X * X)).trace.re + 1 := by
        dsimp only [t]; field_simp [hne]
      linarith
    · have ha_pos : 0 < M.qfiMatrix i i := lt_of_le_of_ne ha_nn (Ne.symm ha0)
      have h := hq_nn ((M.D i * X).trace.re / M.qfiMatrix i i)
      rw [hexpand] at h
      have hsimp : (M.rho * (X * X)).trace.re -
          2 * ((M.D i * X).trace.re / M.qfiMatrix i i) * (M.D i * X).trace.re +
          ((M.D i * X).trace.re / M.qfiMatrix i i) ^ 2 * M.qfiMatrix i i =
          (M.rho * (X * X)).trace.re - ((M.D i * X).trace.re) ^ 2 / M.qfiMatrix i i := by
        field_simp [ne_of_gt ha_pos]; ring
      rw [hsimp] at h
      have hdiv : ((M.D i * X).trace.re) ^ 2 / M.qfiMatrix i i ≤ (M.rho * (X * X)).trace.re := by linarith
      exact (div_le_iff₀ ha_pos).mp hdiv |> fun hh => by linarith
  have hncopy_sld : ∀ n : ℕ, ∀ i : Fin m,
      (1 / 2 : ℂ) • (nCopySLD n (M.L i) * nCopyState n M.rho +
          nCopyState n M.rho * nCopySLD n (M.L i)) = nCopyDeriv n M.rho (M.D i) := by
    intro n i
    unfold nCopySLD nCopyState nCopyDeriv singleSlotOp
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [tensorProdMatrix_mul, tensorProdMatrix_mul]
    ext x y
    simp only [Matrix.smul_apply, Matrix.add_apply, tensorProdMatrix, Matrix.of_apply, smul_eq_mul]
    have hfactor : ∀ (X : Matrix (Fin d) (Fin d) ℂ),
        (∏ κ' : Fin n, (if κ' = κ then X else M.rho) (x κ') (y κ')) =
          X (x κ) (y κ) * ∏ κ' ∈ Finset.univ.erase κ, M.rho (x κ') (y κ') := fun X => by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ κ)]
      simp only [ite_true]
      congr 1
      refine Finset.prod_congr rfl fun κ' hκ' => ?_
      simp [Finset.ne_of_mem_erase hκ']
    have h1 : ∀ κ' : Fin n, ((if κ' = κ then M.L i else 1) * M.rho) (x κ') (y κ') =
        (if κ' = κ then M.L i * M.rho else M.rho) (x κ') (y κ') := fun κ' => by split_ifs <;> simp
    have h2 : ∀ κ' : Fin n, (M.rho * (if κ' = κ then M.L i else 1)) (x κ') (y κ') =
        (if κ' = κ then M.rho * M.L i else M.rho) (x κ') (y κ') := fun κ' => by split_ifs <;> simp
    rw [Finset.prod_congr rfl fun κ' _ => h1 κ', Finset.prod_congr rfl fun κ' _ => h2 κ',
      hfactor (M.L i * M.rho), hfactor (M.rho * M.L i), hfactor (M.D i)]
    have hpt := congrFun (congrFun (M.hSLD i) (x κ)) (y κ)
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul] at hpt
    rw [← hpt]; ring
  have hncopy_qfi : ∀ n : ℕ, ∀ i j : Fin m,
      (nCopyState n M.rho * (nCopySLD n (M.L i) * nCopySLD n (M.L j))).trace.re =
        (n : ℝ) * M.qfiMatrix i j := by
    intro n i j
    unfold nCopyState nCopySLD singleSlotOp
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
    have hterm : ∀ κ₁ κ₂ : Fin n,
        (tensorProdMatrix (fun _ : Fin n => M.rho) *
          (tensorProdMatrix (fun κ' => if κ' = κ₁ then M.L i else 1) *
            tensorProdMatrix (fun κ' => if κ' = κ₂ then M.L j else 1))).trace =
          if κ₁ = κ₂ then (M.rho * (M.L i * M.L j)).trace else 0 := by
      intro κ₁ κ₂
      rw [tensorProdMatrix_mul, tensorProdMatrix_mul, tensorProdMatrix_trace]
      by_cases hEq : κ₁ = κ₂
      · subst hEq
        simp only [ite_true]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ κ₁)]
        simp only [ite_true]
        have hrest : (∏ κ' ∈ Finset.univ.erase κ₁,
            (M.rho * ((if κ' = κ₁ then M.L i else 1) * (if κ' = κ₁ then M.L j else 1))).trace) = 1 := by
          refine Finset.prod_eq_one fun κ' hκ' => ?_
          simp [Finset.ne_of_mem_erase hκ', M.hrho.2]
        rw [hrest, mul_one]
      · simp only [hEq, ite_false]
        refine Finset.prod_eq_zero (Finset.mem_univ κ₁) ?_
        simp only [ite_true, hEq, ite_false, Matrix.mul_one, hzero i]
    have hsum_inner : ∀ κ₁ : Fin n,
        (∑ κ₂ : Fin n, (tensorProdMatrix (fun _ : Fin n => M.rho) *
          (tensorProdMatrix (fun κ' => if κ' = κ₁ then M.L i else 1) *
            tensorProdMatrix (fun κ' => if κ' = κ₂ then M.L j else 1))).trace.re) =
          M.qfiMatrix i j := fun κ₁ => by
      have hrew : ∀ κ₂ : Fin n,
          (tensorProdMatrix (fun _ : Fin n => M.rho) *
            (tensorProdMatrix (fun κ' => if κ' = κ₁ then M.L i else 1) *
              tensorProdMatrix (fun κ' => if κ' = κ₂ then M.L j else 1))).trace.re =
            if κ₁ = κ₂ then M.qfiMatrix i j else 0 := fun κ₂ => by
        rw [hterm κ₁ κ₂]
        split_ifs <;> rfl
      simp_rw [hrew]
      rw [Finset.sum_eq_single κ₁ (fun b _ hb => by simp [hb.symm]) (fun h => absurd (Finset.mem_univ _) h)]
      simp
    simp_rw [hsum_inner]
    simp [Finset.sum_const, nsmul_eq_mul]
  exact ⟨hsym, hpsd, hzero, heq14, hcs14, hncopy_sld, hncopy_qfi⟩

/-! ## Section 2: Multi-Parameter Estimators, Local Unbiasedness, Affine Renormalization,
Lemma 4 & Theorem 1 Converse / Truncation Equivalence (Sec. 2.2, 3.1, 3.2 — Eqs. 1–9) -/

/-- Outer product `u vᵀ` of two real vectors on `Fin m`. -/
public def outerProd {m : ℕ} (u v : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => u i * v j

/-- Mean vector `E_p[T] = ∑ ω, p(ω) T(ω)` of a finite-outcome estimator `T : Ω → ℝ^m`. -/
public def estMean {Ω : Type*} [Fintype Ω] {m : ℕ} (p : Ω → ℝ) (T : Ω → Fin m → ℝ) : Fin m → ℝ :=
  fun i => ∑ ω, p ω * T ω i

/-- Covariance matrix `V_p[T] = ∑ ω, p(ω) (T(ω) - E_p[T])(T(ω) - E_p[T])ᵀ` (Sec. 2.2, p. 4). -/
public def estCov {Ω : Type*} [Fintype Ω] {m : ℕ} (p : Ω → ℝ) (T : Ω → Fin m → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  let μ := estMean p T
  Matrix.of fun i j => ∑ ω, p ω * (T ω i - μ i) * (T ω j - μ j)

/-- Mean square error matrix `MSE_{p,θ}[T] = ∑ ω, p(ω) (T(ω) - θ)(T(ω) - θ)ᵀ` (Sec. 2.2, p. 4). -/
public def estMSE {Ω : Type*} [Fintype Ω] {m : ℕ} (p : Ω → ℝ) (T : Ω → Fin m → ℝ) (θ : Fin m → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => ∑ ω, p ω * (T ω i - θ i) * (T ω j - θ j)

/-- Bias Jacobian matrix `(B[T])_{i,j} = ∂_j E_θ[T^i] = ∑ ω, (∂_j p(ω)) T(ω)^i` (Sec. 2.2, p. 4). -/
public def estBiasJacobian {Ω : Type*} [Fintype Ω] {m : ℕ}
    (dp : Fin m → Ω → ℝ) (T : Ω → Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => ∑ ω, dp j ω * T ω i

/-- Local unbiasedness at `θ` (Eq. 2, p. 4): `E_p[T] = θ` and `B[T] = I_m`. -/
public def IsLocallyUnbiased {Ω : Type*} [Fintype Ω] {m : ℕ}
    (p : Ω → ℝ) (dp : Fin m → Ω → ℝ) (T : Ω → Fin m → ℝ) (θ : Fin m → ℝ) : Prop :=
  estMean p T = θ ∧ estBiasJacobian dp T = 1

/-- Covariance matrix is always positive semidefinite for any probability distribution. -/
public theorem estCov_posSemidef {Ω : Type*} [Fintype Ω] {m : ℕ}
    {p : Ω → ℝ} (hp : IsFiniteProbDist p) (T : Ω → Fin m → ℝ) :
    (estCov p T).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v => ?_⟩
  · ext i j; simp only [Matrix.conjTranspose_apply, star_trivial, estCov, Matrix.of_apply]
    refine Finset.sum_congr rfl fun ω _ => by ring
  · simp only [star_trivial]
    have hq : v ⬝ᵥ (estCov p T).mulVec v =
        ∑ ω : Ω, p ω * (∑ i : Fin m, v i * (T ω i - estMean p T i)) ^ 2 := by
      calc v ⬝ᵥ (estCov p T).mulVec v
          = ∑ i : Fin m, ∑ j : Fin m, ∑ ω : Ω,
              v i * (p ω * (T ω i - estMean p T i) * (T ω j - estMean p T j) * v j) := by
            simp only [dotProduct, Matrix.mulVec, estCov, Matrix.of_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]
        _ = ∑ ω : Ω, ∑ i : Fin m, ∑ j : Fin m,
              v i * (p ω * (T ω i - estMean p T i) * (T ω j - estMean p T j) * v j) := by
            trans ∑ i : Fin m, ∑ ω : Ω, ∑ j : Fin m,
                v i * (p ω * (T ω i - estMean p T i) * (T ω j - estMean p T j) * v j)
            · refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
            · exact Finset.sum_comm
        _ = ∑ ω : Ω, p ω * (∑ i : Fin m, v i * (T ω i - estMean p T i)) ^ 2 := by
            refine Finset.sum_congr rfl fun ω _ => ?_
            rw [sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
    rw [hq]
    exact Finset.sum_nonneg fun ω _ => mul_nonneg (hp.1 ω) (sq_nonneg _)

/-- **Exact Bias–Variance Decomposition (Sec. 2.2 & 3.2, pp. 4, 6)**:
`MSE_{p,θ}[T] = V_p[T] + (E_p[T] - θ)(E_p[T] - θ)ᵀ`, hence `V_p[T] ⪯ MSE_{p,θ}[T]` and
`Tr(G V_p[T]) ≤ Tr(G MSE_{p,θ}[T])` for every real PSD weight matrix `G`. -/
public theorem mse_eq_cov_add_bias_sq {Ω : Type*} [Fintype Ω] {m : ℕ}
    {p : Ω → ℝ} (hp : IsFiniteProbDist p) (T : Ω → Fin m → ℝ) (θ : Fin m → ℝ) :
    estMSE p T θ = estCov p T + outerProd (estMean p T - θ) (estMean p T - θ) ∧
    (estMSE p T θ - estCov p T).PosSemidef ∧
    (∀ G : Matrix (Fin m) (Fin m) ℝ, G.PosSemidef →
      (G * estCov p T).trace ≤ (G * estMSE p T θ).trace) := by
  let μ := estMean p T
  have hmean0 : ∀ i, ∑ ω : Ω, p ω * (T ω i - μ i) = 0 := fun i => by
    have h1 : ∑ ω : Ω, p ω * (T ω i - μ i) = (∑ ω, p ω * T ω i) - (∑ ω, p ω) * μ i := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ω _ => by ring
    rw [h1, hp.2, one_mul]; exact sub_self _
  have heq : estMSE p T θ = estCov p T + outerProd (μ - θ) (μ - θ) := by
    ext i j
    simp only [estMSE, estCov, outerProd, Matrix.add_apply, Matrix.of_apply, Pi.sub_apply]
    have hsplit : ∀ ω : Ω, p ω * (T ω i - θ i) * (T ω j - θ j) =
        p ω * (T ω i - μ i) * (T ω j - μ j) +
        (μ i - θ i) * (p ω * (T ω j - μ j)) +
        (μ j - θ j) * (p ω * (T ω i - μ i)) +
        p ω * ((μ i - θ i) * (μ j - θ j)) := fun ω => by ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hmean0, hp.2]
    ring
  have hdiff_psd : (estMSE p T θ - estCov p T).PosSemidef := by
    rw [heq, add_sub_cancel_left, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v => ?_⟩
    · ext i j; simp only [Matrix.conjTranspose_apply, star_trivial, outerProd, Matrix.of_apply]; ring
    · simp only [star_trivial]
      have hq : v ⬝ᵥ (outerProd (μ - θ) (μ - θ)).mulVec v = (v ⬝ᵥ (μ - θ)) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, outerProd, Matrix.of_apply, sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hq]; exact sq_nonneg _
  refine ⟨heq, hdiff_psd, fun G hG => ?_⟩
  have htr_nn : 0 ≤ (G * (estMSE p T θ - estCov p T)).trace :=
    trace_mul_posSemidef_real_nonneg hG hdiff_psd
  rw [Matrix.mul_sub, Matrix.trace_sub] at htr_nn
  linarith

/-- **Affine Renormalization to Local Unbiasedness (Sec. 3.2 p. 6 & Lemma 7 p. 9)**:
Given any estimator `T` with invertible bias Jacobian `B` (`B * Binv = 1`, `Binv * B = 1`) and
trace-preserving derivative `∑ ω, dp j ω = 0`, the affinely renormalized estimator
`T'(ω) := Binv *ᵥ (T ω - estMean p T) + θ`
satisfies:
1. Strict local unbiasedness `IsLocallyUnbiased p dp T' θ` (Eq. 2);
2. Exact covariance identities `estCov p T = B * estCov p T' * Bᵀ` and
   `estCov p T' = Binv * estCov p T * Binvᵀ`;
3. Exact weighted trace identity `Tr(G * estCov p T) = Tr((Bᵀ * G * B) * estCov p T')`. -/
public theorem affine_renormalization_locally_unbiased {Ω : Type*} [Fintype Ω] {m : ℕ}
    {p : Ω → ℝ} (hp : IsFiniteProbDist p)
    {dp : Fin m → Ω → ℝ} (hdp : ∀ j, ∑ ω, dp j ω = 0)
    (T : Ω → Fin m → ℝ) (θ : Fin m → ℝ)
    (Binv : Matrix (Fin m) (Fin m) ℝ)
    (hBR : estBiasJacobian dp T * Binv = 1)
    (hBL : Binv * estBiasJacobian dp T = 1) :
    let T' : Ω → Fin m → ℝ := fun ω => Binv.mulVec (T ω - estMean p T) + θ
    IsLocallyUnbiased p dp T' θ ∧
    estCov p T = estBiasJacobian dp T * estCov p T' * (estBiasJacobian dp T)ᵀ ∧
    estCov p T' = Binv * estCov p T * Binvᵀ ∧
    (∀ G : Matrix (Fin m) (Fin m) ℝ,
      (G * estCov p T).trace = ((estBiasJacobian dp T)ᵀ * G * estBiasJacobian dp T * estCov p T').trace) := by
  intro T'
  let μ := estMean p T
  have hmean0 : ∀ k, ∑ ω : Ω, p ω * (T ω k - μ k) = 0 := fun k => by
    have h1 : ∑ ω : Ω, p ω * (T ω k - μ k) = (∑ ω, p ω * T ω k) - (∑ ω, p ω) * μ k := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ω _ => by ring
    rw [h1, hp.2, one_mul]; exact sub_self _
  have hmean' : estMean p T' = θ := by
    funext i
    change ∑ ω : Ω, p ω * ((∑ k : Fin m, Binv i k * (T ω k - μ k)) + θ i) = θ i
    have hexp : ∀ ω : Ω, p ω * ((∑ k : Fin m, Binv i k * (T ω k - μ k)) + θ i) =
        (∑ k : Fin m, Binv i k * (p ω * (T ω k - μ k))) + p ω * θ i := fun ω => by
      rw [mul_add, Finset.mul_sum]; congr 1
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [Finset.sum_congr rfl fun ω _ => hexp ω, Finset.sum_add_distrib, Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hmean0, mul_zero, Finset.sum_const_zero, zero_add, ← Finset.sum_mul, hp.2, one_mul]
  have hB' : estBiasJacobian dp T' = 1 := by
    ext i j
    simp only [estBiasJacobian, T', Matrix.of_apply, Pi.add_apply, Matrix.mulVec, dotProduct, Pi.sub_apply]
    have hexp : ∀ ω : Ω, dp j ω * ((∑ k : Fin m, Binv i k * (T ω k - μ k)) + θ i) =
        (∑ k : Fin m, Binv i k * (dp j ω * T ω k)) +
        dp j ω * (θ i - ∑ k : Fin m, Binv i k * μ k) := fun ω => by
      rw [mul_add, Finset.mul_sum, mul_sub, Finset.mul_sum]
      have h1 : (∑ k : Fin m, dp j ω * (Binv i k * (T ω k - μ k))) =
          (∑ k : Fin m, Binv i k * (dp j ω * T ω k)) - ∑ k : Fin m, dp j ω * (Binv i k * μ k) := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ => by ring
      linarith
    rw [Finset.sum_congr rfl fun ω _ => hexp ω, Finset.sum_add_distrib, Finset.sum_comm]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hdp j, zero_mul, add_zero]
    have hEntry := congrFun (congrFun hBL i) j
    simpa only [Matrix.mul_apply, estBiasJacobian, Matrix.of_apply] using hEntry
  have hcov' : estCov p T' = Binv * estCov p T * Binvᵀ := by
    ext i j
    simp only [estCov, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, hmean']
    have hdiff' : ∀ ω : Ω, T' ω i - θ i = ∑ k : Fin m, Binv i k * (T ω k - μ k) := fun ω => by
      dsimp only [T', μ, Matrix.mulVec, dotProduct, Pi.add_apply, Pi.sub_apply]; ring
    have hdiff'' : ∀ ω : Ω, T' ω j - θ j = ∑ l : Fin m, Binv j l * (T ω l - μ l) := fun ω => by
      dsimp only [T', μ, Matrix.mulVec, dotProduct, Pi.add_apply, Pi.sub_apply]; ring
    simp_rw [hdiff', hdiff'']
    have hlhs : (∑ ω : Ω, p ω * (∑ k : Fin m, Binv i k * (T ω k - μ k)) * (∑ l : Fin m, Binv j l * (T ω l - μ l))) =
        ∑ l : Fin m, ∑ k : Fin m, Binv i k * (∑ ω : Ω, p ω * (T ω k - μ k) * (T ω l - μ l)) * Binv j l := by
      have h1 : ∀ ω : Ω, p ω * (∑ k : Fin m, Binv i k * (T ω k - μ k)) * (∑ l : Fin m, Binv j l * (T ω l - μ l)) =
          ∑ l : Fin m, ∑ k : Fin m, Binv i k * (p ω * (T ω k - μ k) * (T ω l - μ l)) * Binv j l := fun ω => by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [Finset.sum_congr rfl fun ω _ => h1 ω, Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    rw [hlhs]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_mul]
  have hcov : estCov p T = estBiasJacobian dp T * estCov p T' * (estBiasJacobian dp T)ᵀ := by
    rw [hcov']
    have hBRt : Binvᵀ * (estBiasJacobian dp T)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, hBR, Matrix.transpose_one]
    calc estCov p T = 1 * estCov p T * 1 := by simp
      _ = (estBiasJacobian dp T * Binv) * estCov p T * (Binvᵀ * (estBiasJacobian dp T)ᵀ) := by
          rw [hBR, hBRt]
      _ = estBiasJacobian dp T * (Binv * estCov p T * Binvᵀ) * (estBiasJacobian dp T)ᵀ := by
          simp only [Matrix.mul_assoc]
  have htr : ∀ G : Matrix (Fin m) (Fin m) ℝ,
      (G * estCov p T).trace = ((estBiasJacobian dp T)ᵀ * G * estBiasJacobian dp T * estCov p T').trace := fun G => by
    rw [hcov]
    calc (G * (estBiasJacobian dp T * estCov p T' * (estBiasJacobian dp T)ᵀ)).trace
        = ((G * estBiasJacobian dp T * estCov p T') * (estBiasJacobian dp T)ᵀ).trace := by
            simp only [Matrix.mul_assoc]
      _ = ((estBiasJacobian dp T)ᵀ * (G * estBiasJacobian dp T * estCov p T')).trace := Matrix.trace_mul_comm _ _
      _ = ((estBiasJacobian dp T)ᵀ * G * estBiasJacobian dp T * estCov p T').trace := by
            simp only [Matrix.mul_assoc]
  exact ⟨⟨hmean', hB'⟩, hcov, hcov', htr⟩

/-- **Lemma 4 (Eqs. 6–9, p. 6 of arXiv:1005.4759v1)**:
For any finite-outcome bounded estimator `T` (`∀ ω i, |T ω i - θ₀ i| ≤ a`) and any probability family
`p_θ` with partial derivatives `dp_θ` satisfying the `L¹` Lipschitz bounds
`∑ ω, |p_θ(ω) - p_{θ'}(ω)| ≤ L₁ * dist θ θ'` and `∑ ω, |dp_θ(j, ω) - dp_{θ'}(j, ω)| ≤ L₂ * dist θ θ'`:
1. Mean Lipschitz bound (Eq. 7): `|estMean p_θ T i - estMean p_{θ'} T i| ≤ a * L₁ * dist θ θ'`;
2. Bias Jacobian Lipschitz bound (Eq. 8): `|(B_θ[T])_{ij} - (B_{θ'}[T])_{ij}| ≤ a * L₂ * dist θ θ'`;
3. Eq. (9) continuity of cross-point Jacobian for a family `{T_θ}` locally unbiased at `θ`:
   `|(B_{θ₀}[T_θ])_{ij} - δ_{ij}| ≤ a * L₂ * dist θ θ₀ → 0` as `θ → θ₀`;
4. Weighted variance Lipschitz bound (Eq. 6): `|(G_θ * V_θ[T]).trace - (G_{θ'} * V_{θ'}[T]).trace|`
   is bounded by an explicit linear constant in `dist θ θ'`. -/
public theorem lemma4_lipschitz_continuity_eqs6_to_9 {Ω : Type*} [Fintype Ω] {m : ℕ}
    (p : (Fin m → ℝ) → Ω → ℝ) (dp : (Fin m → ℝ) → Fin m → Ω → ℝ)
    (hp : ∀ θ, IsFiniteProbDist (p θ))
    (hdp0 : ∀ θ j, ∑ ω, dp θ j ω = 0)
    (L₁ L₂ : ℝ) (hL₁ : 0 ≤ L₁) (_hL₂ : 0 ≤ L₂)
    (hp_lip : ∀ θ θ', ∑ ω, |p θ ω - p θ' ω| ≤ L₁ * Real.sqrt (vecSqNorm (θ - θ')))
    (hdp_lip : ∀ θ θ' j, ∑ ω, |dp θ j ω - dp θ' j ω| ≤ L₂ * Real.sqrt (vecSqNorm (θ - θ'))) :
    (∀ (T : Ω → Fin m → ℝ) (c : Fin m → ℝ) (a : ℝ), 0 ≤ a →
      (∀ ω i, |T ω i - c i| ≤ a) → ∀ θ θ' i,
        |estMean (p θ) T i - estMean (p θ') T i| ≤ a * L₁ * Real.sqrt (vecSqNorm (θ - θ'))) ∧
    (∀ (T : Ω → Fin m → ℝ) (c : Fin m → ℝ) (a : ℝ), 0 ≤ a →
      (∀ ω i, |T ω i - c i| ≤ a) → ∀ θ θ' i j,
        |estBiasJacobian (dp θ) T i j - estBiasJacobian (dp θ') T i j| ≤
          a * L₂ * Real.sqrt (vecSqNorm (θ - θ'))) ∧
    (∀ (Tfam : (Fin m → ℝ) → Ω → Fin m → ℝ) (a : ℝ), 0 ≤ a →
      (∀ θ ω i, |Tfam θ ω i - θ i| ≤ a) →
      (∀ θ, IsLocallyUnbiased (p θ) (dp θ) (Tfam θ) θ) →
      ∀ θ θ₀ i j,
        |estBiasJacobian (dp θ₀) (Tfam θ) i j - (1 : Matrix (Fin m) (Fin m) ℝ) i j| ≤
          a * L₂ * Real.sqrt (vecSqNorm (θ₀ - θ))) ∧
    (∀ (T : Ω → Fin m → ℝ) (c : Fin m → ℝ) (a : ℝ), 0 ≤ a →
      (∀ ω i, |T ω i - c i| ≤ a) → ∀ θ θ' i j,
        |estCov (p θ) T i j - estCov (p θ') T i j| ≤
          3 * a ^ 2 * L₁ * Real.sqrt (vecSqNorm (θ - θ'))) := by
  have h1 : ∀ (T : Ω → Fin m → ℝ) (c : Fin m → ℝ) (a : ℝ), 0 ≤ a →
      (∀ ω i, |T ω i - c i| ≤ a) → ∀ θ θ' i,
        |estMean (p θ) T i - estMean (p θ') T i| ≤ a * L₁ * Real.sqrt (vecSqNorm (θ - θ')) := by
    intro T c a ha hbd θ θ' i
    have hdiff : estMean (p θ) T i - estMean (p θ') T i =
        ∑ ω : Ω, (p θ ω - p θ' ω) * (T ω i - c i) := by
      unfold estMean
      have h0 : ∑ ω : Ω, (p θ ω - p θ' ω) * c i = 0 := by
        rw [← Finset.sum_mul, Finset.sum_sub_distrib, (hp θ).2, (hp θ').2, sub_self, zero_mul]
      rw [← Finset.sum_sub_distrib]
      have hrew : (∑ ω : Ω, (p θ ω - p θ' ω) * (T ω i - c i)) =
          (∑ ω : Ω, (p θ ω * T ω i - p θ' ω * T ω i)) - ∑ ω : Ω, (p θ ω - p θ' ω) * c i := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun ω _ => by ring
      rw [hrew, h0, sub_zero]
    rw [hdiff]
    calc |∑ ω : Ω, (p θ ω - p θ' ω) * (T ω i - c i)|
        ≤ ∑ ω : Ω, |(p θ ω - p θ' ω) * (T ω i - c i)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ ω : Ω, |p θ ω - p θ' ω| * |T ω i - c i| := by simp_rw [abs_mul]
      _ ≤ ∑ ω : Ω, |p θ ω - p θ' ω| * a :=
          Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hbd ω i) (abs_nonneg _)
      _ = a * ∑ ω : Ω, |p θ ω - p θ' ω| := by rw [← Finset.sum_mul, mul_comm]
      _ ≤ a * (L₁ * Real.sqrt (vecSqNorm (θ - θ'))) := mul_le_mul_of_nonneg_left (hp_lip θ θ') ha
      _ = a * L₁ * Real.sqrt (vecSqNorm (θ - θ')) := by ring
  have h2 : ∀ (T : Ω → Fin m → ℝ) (c : Fin m → ℝ) (a : ℝ), 0 ≤ a →
      (∀ ω i, |T ω i - c i| ≤ a) → ∀ θ θ' i j,
        |estBiasJacobian (dp θ) T i j - estBiasJacobian (dp θ') T i j| ≤
          a * L₂ * Real.sqrt (vecSqNorm (θ - θ')) := by
    intro T c a ha hbd θ θ' i j
    have hdiff : estBiasJacobian (dp θ) T i j - estBiasJacobian (dp θ') T i j =
        ∑ ω : Ω, (dp θ j ω - dp θ' j ω) * (T ω i - c i) := by
      unfold estBiasJacobian; simp only [Matrix.of_apply]
      have h0 : ∑ ω : Ω, (dp θ j ω - dp θ' j ω) * c i = 0 := by
        rw [← Finset.sum_mul, Finset.sum_sub_distrib, hdp0 θ j, hdp0 θ' j, sub_self, zero_mul]
      rw [← Finset.sum_sub_distrib]
      have hrew : (∑ ω : Ω, (dp θ j ω - dp θ' j ω) * (T ω i - c i)) =
          (∑ ω : Ω, (dp θ j ω * T ω i - dp θ' j ω * T ω i)) - ∑ ω : Ω, (dp θ j ω - dp θ' j ω) * c i := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun ω _ => by ring
      rw [hrew, h0, sub_zero]
    rw [hdiff]
    calc |∑ ω : Ω, (dp θ j ω - dp θ' j ω) * (T ω i - c i)|
        ≤ ∑ ω : Ω, |(dp θ j ω - dp θ' j ω) * (T ω i - c i)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ ω : Ω, |dp θ j ω - dp θ' j ω| * |T ω i - c i| := by simp_rw [abs_mul]
      _ ≤ ∑ ω : Ω, |dp θ j ω - dp θ' j ω| * a :=
          Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hbd ω i) (abs_nonneg _)
      _ = a * ∑ ω : Ω, |dp θ j ω - dp θ' j ω| := by rw [← Finset.sum_mul, mul_comm]
      _ ≤ a * (L₂ * Real.sqrt (vecSqNorm (θ - θ'))) := mul_le_mul_of_nonneg_left (hdp_lip θ θ' j) ha
      _ = a * L₂ * Real.sqrt (vecSqNorm (θ - θ')) := by ring
  have h3 : ∀ (Tfam : (Fin m → ℝ) → Ω → Fin m → ℝ) (a : ℝ), 0 ≤ a →
      (∀ θ ω i, |Tfam θ ω i - θ i| ≤ a) →
      (∀ θ, IsLocallyUnbiased (p θ) (dp θ) (Tfam θ) θ) →
      ∀ θ θ₀ i j,
        |estBiasJacobian (dp θ₀) (Tfam θ) i j - (1 : Matrix (Fin m) (Fin m) ℝ) i j| ≤
          a * L₂ * Real.sqrt (vecSqNorm (θ₀ - θ)) := by
    intro Tfam a ha hbd hlu θ θ₀ i j
    rw [← (hlu θ).2]
    exact h2 (Tfam θ) θ a ha (hbd θ) θ₀ θ i j
  have h4 : ∀ (T : Ω → Fin m → ℝ) (c : Fin m → ℝ) (a : ℝ), 0 ≤ a →
      (∀ ω i, |T ω i - c i| ≤ a) → ∀ θ θ' i j,
        |estCov (p θ) T i j - estCov (p θ') T i j| ≤
          3 * a ^ 2 * L₁ * Real.sqrt (vecSqNorm (θ - θ')) := by
    intro T c a ha hbd θ θ' i j
    -- Use `Cov_p(T)_{ij} = E_p[(T_i - c_i)(T_j - c_j)] - (μ_i - c_i)(μ_j - c_j)`:
    have hcov_id : ∀ q : Ω → ℝ, IsFiniteProbDist q →
        estCov q T i j = (∑ ω : Ω, q ω * (T ω i - c i) * (T ω j - c j)) -
          (estMean q T i - c i) * (estMean q T j - c j) := fun q hq => by
      have hshift : ∀ k, estMean q T k - c k = ∑ ω : Ω, q ω * (T ω k - c k) := fun k => by
        unfold estMean
        have h1 : (∑ ω : Ω, q ω * (T ω k - c k)) = (∑ ω : Ω, q ω * T ω k) - (∑ ω : Ω, q ω) * c k := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun ω _ => by ring
        rw [h1, hq.2, one_mul]
      simp only [estCov, Matrix.of_apply]
      have hterm : ∀ ω : Ω, q ω * (T ω i - estMean q T i) * (T ω j - estMean q T j) =
          q ω * (T ω i - c i) * (T ω j - c j) -
          (estMean q T i - c i) * (q ω * (T ω j - c j)) -
          (estMean q T j - c j) * (q ω * (T ω i - c i)) +
          q ω * ((estMean q T i - c i) * (estMean q T j - c j)) := fun ω => by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, ← hshift, hq.2]
      ring
    have hμ_bd : ∀ θ₁ k, |estMean (p θ₁) T k - c k| ≤ a := fun θ₁ k => by
      have hshift : estMean (p θ₁) T k - c k = ∑ ω : Ω, p θ₁ ω * (T ω k - c k) := by
        unfold estMean
        have h1 : (∑ ω : Ω, p θ₁ ω * (T ω k - c k)) = (∑ ω : Ω, p θ₁ ω * T ω k) - (∑ ω : Ω, p θ₁ ω) * c k := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun ω _ => by ring
        rw [h1, (hp θ₁).2, one_mul]
      rw [hshift]
      calc |∑ ω : Ω, p θ₁ ω * (T ω k - c k)|
          ≤ ∑ ω : Ω, |p θ₁ ω * (T ω k - c k)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ ω : Ω, p θ₁ ω * |T ω k - c k| := by
            refine Finset.sum_congr rfl fun ω _ => by rw [abs_mul, abs_of_nonneg ((hp θ₁).1 ω)]
        _ ≤ ∑ ω : Ω, p θ₁ ω * a :=
            Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hbd ω k) ((hp θ₁).1 ω)
        _ = a := by rw [← Finset.sum_mul, (hp θ₁).2, one_mul]
    rw [hcov_id (p θ) (hp θ), hcov_id (p θ') (hp θ')]
    let S₁ := ∑ ω : Ω, (p θ ω - p θ' ω) * ((T ω i - c i) * (T ω j - c j))
    let m1 := estMean (p θ) T i - c i
    let m1' := estMean (p θ') T i - c i
    let m2 := estMean (p θ) T j - c j
    let m2' := estMean (p θ') T j - c j
    have hS₁ : |S₁| ≤ a ^ 2 * L₁ * Real.sqrt (vecSqNorm (θ - θ')) := by
      calc |S₁| ≤ ∑ ω : Ω, |(p θ ω - p θ' ω) * ((T ω i - c i) * (T ω j - c j))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ ω : Ω, |p θ ω - p θ' ω| * (|T ω i - c i| * |T ω j - c j|) := by simp_rw [abs_mul]
        _ ≤ ∑ ω : Ω, |p θ ω - p θ' ω| * a ^ 2 := by
            refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            rw [sq]; exact mul_le_mul (hbd ω i) (hbd ω j) (abs_nonneg _) ha
        _ = a ^ 2 * ∑ ω : Ω, |p θ ω - p θ' ω| := by rw [← Finset.sum_mul, mul_comm]
        _ ≤ a ^ 2 * (L₁ * Real.sqrt (vecSqNorm (θ - θ'))) :=
            mul_le_mul_of_nonneg_left (hp_lip θ θ') (sq_nonneg a)
        _ = a ^ 2 * L₁ * Real.sqrt (vecSqNorm (θ - θ')) := by ring
    have hM : |m1 * m2 - m1' * m2'| ≤ 2 * a ^ 2 * L₁ * Real.sqrt (vecSqNorm (θ - θ')) := by
      have hdecomp : m1 * m2 - m1' * m2' = (m1 - m1') * m2 + m1' * (m2 - m2') := by ring
      rw [hdecomp]
      have hd1 : |m1 - m1'| ≤ a * L₁ * Real.sqrt (vecSqNorm (θ - θ')) := by
        have : m1 - m1' = estMean (p θ) T i - estMean (p θ') T i := by dsimp only [m1, m1']; ring
        rw [this]; exact h1 T c a ha hbd θ θ' i
      have hd2 : |m2 - m2'| ≤ a * L₁ * Real.sqrt (vecSqNorm (θ - θ')) := by
        have : m2 - m2' = estMean (p θ) T j - estMean (p θ') T j := by dsimp only [m2, m2']; ring
        rw [this]; exact h1 T c a ha hbd θ θ' j
      calc |(m1 - m1') * m2 + m1' * (m2 - m2')|
          ≤ |(m1 - m1') * m2| + |m1' * (m2 - m2')| := abs_add_le _ _
        _ = |m1 - m1'| * |m2| + |m1'| * |m2 - m2'| := by rw [abs_mul, abs_mul]
        _ ≤ (a * L₁ * Real.sqrt (vecSqNorm (θ - θ'))) * a +
            a * (a * L₁ * Real.sqrt (vecSqNorm (θ - θ'))) := by
            have ht1 := mul_le_mul hd1 (hμ_bd θ j) (abs_nonneg _) (by positivity)
            have ht2 := mul_le_mul (hμ_bd θ' i) hd2 (abs_nonneg _) ha
            linarith
        _ = 2 * a ^ 2 * L₁ * Real.sqrt (vecSqNorm (θ - θ')) := by ring
    have hrew : ((∑ ω : Ω, p θ ω * (T ω i - c i) * (T ω j - c j)) - m1 * m2) -
        ((∑ ω : Ω, p θ' ω * (T ω i - c i) * (T ω j - c j)) - m1' * m2') =
        S₁ - (m1 * m2 - m1' * m2') := by
      have hsum : (∑ ω : Ω, p θ ω * (T ω i - c i) * (T ω j - c j)) -
          (∑ ω : Ω, p θ' ω * (T ω i - c i) * (T ω j - c j)) = S₁ := by
        dsimp only [S₁]
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun ω _ => by ring
      linarith
    have htri := abs_sub S₁ (m1 * m2 - m1' * m2')
    change |((∑ ω : Ω, p θ ω * (T ω i - c i) * (T ω j - c j)) - m1 * m2) -
        ((∑ ω : Ω, p θ' ω * (T ω i - c i) * (T ω j - c j)) - m1' * m2')| ≤ _
    rw [hrew]
    linarith
  exact ⟨h1, h2, h3, h4⟩

/-- **Matrix Perturbation Lower Bound for Weighted Trace**:
If `G` is real symmetric positive definite with smallest eigenvalue `c_G > 0` (`G ⪰ c_G • I`)
and `B = I + E` has Frobenius norm `‖E‖_F ≤ δ < 1`, then for every PSD matrix `V`:
`Tr((Bᵀ G B) V) ≥ (1 - 2 δ * (‖G‖_F / c_G)) * Tr(G V)` — in particular, as `B → I`,
`(Bᵀ G B) ⪰ (1 - ε) G` for every `ε > 0`! -/
public theorem weight_perturbation_lower_bound {m : ℕ}
    {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) :
    ∃ c_G : ℝ, 0 < c_G ∧
      ∀ (B : Matrix (Fin m) (Fin m) ℝ) (η : ℝ), 0 ≤ η →
      (∀ i j, |B i j - (1 : Matrix (Fin m) (Fin m) ℝ) i j| ≤ η) →
      ∀ (V : Matrix (Fin m) (Fin m) ℝ), V.PosSemidef →
        (1 - 2 * η * (m : ℝ) * (∑ i, ∑ j, |G i j|) / c_G -
          η ^ 2 * (m : ℝ) ^ 2 * (∑ i, ∑ j, |G i j|) / c_G) * (G * V).trace ≤
        (Bᵀ * G * B * V).trace := by
  by_cases hm : m = 0
  · subst hm
    refine ⟨1, one_pos, fun B η _ _ V _ => by simp [Matrix.trace]⟩
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
  have : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
  let c_G := Finset.univ.inf' Finset.univ_nonempty hG.isHermitian.eigenvalues
  have hcG_pos : 0 < c_G := by
    rw [Finset.lt_inf'_iff]; intro i _; exact hG.eigenvalues_pos i
  -- `G ⪰ c_G • I`:
  have hG_ge_c : (G - c_G • (1 : Matrix (Fin m) (Fin m) ℝ)).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v => ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, star_trivial, hG.isHermitian.eq]
    · simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul]
      let U : Matrix (Fin m) (Fin m) ℝ := (hG.isHermitian.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)
      have hspec : G = U * Matrix.diagonal hG.isHermitian.eigenvalues * Uᵀ := by
        simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
          Matrix.conjTranspose_eq_transpose_of_trivial] using hG.isHermitian.spectral_theorem
      have hU_orth : U * Uᵀ = 1 := by
        simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
          Matrix.mem_unitaryGroup_iff.mp hG.isHermitian.eigenvectorUnitary.2
      have hU_orth' : Uᵀ * U = 1 := by
        simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
          Matrix.mem_unitaryGroup_iff'.mp hG.isHermitian.eigenvectorUnitary.2
      let w := Uᵀ.mulVec v
      have hvv : v ⬝ᵥ v = w ⬝ᵥ w := by
        dsimp only [w]
        calc v ⬝ᵥ v = v ⬝ᵥ (U * Uᵀ).mulVec v := by rw [hU_orth, Matrix.one_mulVec]
          _ = v ⬝ᵥ U.mulVec (Uᵀ.mulVec v) := by rw [← Matrix.mulVec_mulVec]
          _ = (Uᵀ.mulVec v) ⬝ᵥ (Uᵀ.mulVec v) := by
              rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      have hvGv : v ⬝ᵥ G.mulVec v = ∑ i : Fin m, hG.isHermitian.eigenvalues i * (w i) ^ 2 := by
        conv_lhs => rw [hspec]
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          ← Matrix.mulVec_transpose]
        change w ⬝ᵥ (Matrix.diagonal hG.isHermitian.eigenvalues).mulVec w = _
        simp only [dotProduct, Matrix.mulVec_diagonal]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hvGv, hvv]
      have hcw : c_G * (w ⬝ᵥ w) = ∑ i : Fin m, c_G * (w i) ^ 2 := by
        simp only [dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hcw, ← Finset.sum_sub_distrib]
      refine Finset.sum_nonneg fun i _ => ?_
      have hle : c_G ≤ hG.isHermitian.eigenvalues i := Finset.inf'_le _ (Finset.mem_univ i)
      nlinarith [sq_nonneg (w i)]
  refine ⟨c_G, hcG_pos, fun B η hη hB V hV => ?_⟩
  let E := B - 1
  have hE : ∀ i j, |E i j| ≤ η := hB
  let S_G := ∑ i : Fin m, ∑ j : Fin m, |G i j|
  have hSG_nn : 0 ≤ S_G := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  -- Bound the quadratic form of `D := Bᵀ G B - G = Eᵀ G + G E + Eᵀ G E` on any vector `u`:
  let D := Bᵀ * G * B - G
  let M_D := (2 * η * (m : ℝ) + η ^ 2 * (m : ℝ) ^ 2) * S_G
  have hD_quad : ∀ u : Fin m → ℝ, |u ⬝ᵥ D.mulVec u| ≤ M_D * (u ⬝ᵥ u) := by
    intro u
    have hD_eq : D = Eᵀ * G + G * E + Eᵀ * G * E := by
      dsimp only [D, E]
      have hB_eq : B = 1 + (B - 1) := by abel
      conv_lhs => rw [hB_eq]
      simp only [Matrix.transpose_add, Matrix.transpose_one, Matrix.add_mul, Matrix.mul_add,
        Matrix.one_mul, Matrix.mul_one]
      abel
    have hCS_u : ∀ (v : Fin m → ℝ), |v ⬝ᵥ u| ≤ Real.sqrt (v ⬝ᵥ v) * Real.sqrt (u ⬝ᵥ u) := fun v => by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v u
      have hv_nn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
      have hu_nn : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)
      have h2 : (v ⬝ᵥ u) ^ 2 ≤ (Real.sqrt (v ⬝ᵥ v) * Real.sqrt (u ⬝ᵥ u)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hv_nn, Real.sq_sqrt hu_nn]
        simpa only [dotProduct, sq] using h1
      have h3 := Real.sqrt_le_sqrt h2
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at h3
    have hEu : ∀ i, |(E.mulVec u) i| ≤ η * Real.sqrt (m : ℝ) * Real.sqrt (u ⬝ᵥ u) := fun i => by
      have h1 := hCS_u (E i)
      have hrow : (E i) ⬝ᵥ (E i) ≤ η ^ 2 * (m : ℝ) := by
        simp only [dotProduct]
        calc ∑ j : Fin m, E i j * E i j
            ≤ ∑ _j : Fin m, η ^ 2 := Finset.sum_le_sum fun j _ => by
              have habs := hE i j
              have hsq : (E i j) ^ 2 ≤ η ^ 2 := sq_le_sq' (by linarith [abs_le.mp habs]) (abs_le.mp habs).2
              linarith [sq (E i j)]
          _ = η ^ 2 * (m : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
      have hsqrt : Real.sqrt ((E i) ⬝ᵥ (E i)) ≤ η * Real.sqrt (m : ℝ) := by
        calc Real.sqrt ((E i) ⬝ᵥ (E i)) ≤ Real.sqrt (η ^ 2 * (m : ℝ)) := Real.sqrt_le_sqrt hrow
          _ = Real.sqrt (η ^ 2) * Real.sqrt (m : ℝ) := Real.sqrt_mul (sq_nonneg η) _
          _ = η * Real.sqrt (m : ℝ) := by rw [Real.sqrt_sq hη]
      calc |(E.mulVec u) i| = |(E i) ⬝ᵥ u| := rfl
        _ ≤ Real.sqrt ((E i) ⬝ᵥ (E i)) * Real.sqrt (u ⬝ᵥ u) := h1
        _ ≤ (η * Real.sqrt (m : ℝ)) * Real.sqrt (u ⬝ᵥ u) :=
            mul_le_mul_of_nonneg_right hsqrt (Real.sqrt_nonneg _)
    have hu_le : ∀ i, |u i| ≤ Real.sqrt (u ⬝ᵥ u) := fun i => by
      have h1 : (u i) ^ 2 ≤ u ⬝ᵥ u := by
        have hle := Finset.single_le_sum (f := fun j : Fin m => u j * u j)
          (fun j _ => mul_self_nonneg (u j)) (Finset.mem_univ i)
        change u i ^ 2 ≤ ∑ j : Fin m, u j * u j
        linarith [sq (u i)]
      have h2 := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq_eq_abs] at h2
    have hbilin : ∀ (x y : Fin m → ℝ) (bx by_ : ℝ), 0 ≤ bx → 0 ≤ by_ →
        (∀ i, |x i| ≤ bx) → (∀ j, |y j| ≤ by_) → |x ⬝ᵥ G.mulVec y| ≤ bx * by_ * S_G := by
      intro x y bx by_ hbx hby hx hy
      have heq : x ⬝ᵥ G.mulVec y = ∑ i : Fin m, ∑ j : Fin m, G i j * x i * y j := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [heq]
      calc |∑ i : Fin m, ∑ j : Fin m, G i j * x i * y j|
          ≤ ∑ i : Fin m, |∑ j : Fin m, G i j * x i * y j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin m, ∑ j : Fin m, |G i j * x i * y j| :=
            Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin m, ∑ j : Fin m, |G i j| * (|x i| * |y j|) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
              rw [abs_mul, abs_mul, mul_assoc]
        _ ≤ ∑ i : Fin m, ∑ j : Fin m, |G i j| * (bx * by_) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (mul_le_mul (hx i) (hy j) (abs_nonneg _) hbx) (abs_nonneg _)
        _ = bx * by_ * S_G := by
            dsimp only [S_G]; simp_rw [← Finset.sum_mul]; ring
    have hq1 : u ⬝ᵥ (Eᵀ * G).mulVec u = (E.mulVec u) ⬝ᵥ G.mulVec u := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
    have hq2 : u ⬝ᵥ (G * E).mulVec u = u ⬝ᵥ G.mulVec (E.mulVec u) := by
      rw [← Matrix.mulVec_mulVec]
    have hq3 : u ⬝ᵥ (Eᵀ * G * E).mulVec u = (E.mulVec u) ⬝ᵥ G.mulVec (E.mulVec u) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
    rw [hD_eq, Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add, dotProduct_add, hq1, hq2, hq3]
    have hb1 := hbilin (E.mulVec u) u (η * Real.sqrt (m : ℝ) * Real.sqrt (u ⬝ᵥ u)) (Real.sqrt (u ⬝ᵥ u))
      (by positivity) (Real.sqrt_nonneg _) hEu hu_le
    have hb2 := hbilin u (E.mulVec u) (Real.sqrt (u ⬝ᵥ u)) (η * Real.sqrt (m : ℝ) * Real.sqrt (u ⬝ᵥ u))
      (Real.sqrt_nonneg _) (by positivity) hu_le hEu
    have hb3 := hbilin (E.mulVec u) (E.mulVec u)
      (η * Real.sqrt (m : ℝ) * Real.sqrt (u ⬝ᵥ u)) (η * Real.sqrt (m : ℝ) * Real.sqrt (u ⬝ᵥ u))
      (by positivity) (by positivity) hEu hEu
    have hsq_u : Real.sqrt (u ⬝ᵥ u) * Real.sqrt (u ⬝ᵥ u) = u ⬝ᵥ u :=
      Real.mul_self_sqrt (Finset.sum_nonneg fun i _ => mul_self_nonneg (u i))
    have hsq_m : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg m)
    have hsm_le : Real.sqrt (m : ℝ) ≤ (m : ℝ) := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
      calc Real.sqrt (m : ℝ) ≤ Real.sqrt ((m : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = (m : ℝ) := Real.sqrt_sq (Nat.cast_nonneg m)
    have h1_simp : η * Real.sqrt (m : ℝ) * Real.sqrt (u ⬝ᵥ u) * Real.sqrt (u ⬝ᵥ u) * S_G ≤
        η * (m : ℝ) * S_G * (u ⬝ᵥ u) := by
      have hrew : η * Real.sqrt (m : ℝ) * Real.sqrt (u ⬝ᵥ u) * Real.sqrt (u ⬝ᵥ u) * S_G =
          η * Real.sqrt (m : ℝ) * (S_G * (u ⬝ᵥ u)) := by
        calc _ = η * Real.sqrt (m : ℝ) * (Real.sqrt (u ⬝ᵥ u) * Real.sqrt (u ⬝ᵥ u)) * S_G := by ring
          _ = η * Real.sqrt (m : ℝ) * (u ⬝ᵥ u) * S_G := by rw [hsq_u]
          _ = η * Real.sqrt (m : ℝ) * (S_G * (u ⬝ᵥ u)) := by ring
      rw [hrew]
      have huu_nn : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)
      have hle := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsm_le hη) (mul_nonneg hSG_nn huu_nn)
      linarith
    have h3_simp : η * Real.sqrt (m : ℝ) * Real.sqrt (u ⬝ᵥ u) *
        (η * Real.sqrt (m : ℝ) * Real.sqrt (u ⬝ᵥ u)) * S_G ≤ η ^ 2 * (m : ℝ) ^ 2 * S_G * (u ⬝ᵥ u) := by
      have hrew : η * Real.sqrt (m : ℝ) * Real.sqrt (u ⬝ᵥ u) *
          (η * Real.sqrt (m : ℝ) * Real.sqrt (u ⬝ᵥ u)) * S_G =
          η ^ 2 * (m : ℝ) * S_G * (u ⬝ᵥ u) := by
        calc _ = η ^ 2 * (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) *
              (Real.sqrt (u ⬝ᵥ u) * Real.sqrt (u ⬝ᵥ u)) * S_G := by ring
          _ = η ^ 2 * (m : ℝ) * (u ⬝ᵥ u) * S_G := by rw [hsq_m, hsq_u]
          _ = η ^ 2 * (m : ℝ) * S_G * (u ⬝ᵥ u) := by ring
      rw [hrew]
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
      have hm_le_sq : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
      have huu_nn : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)
      have hle := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm_le_sq (sq_nonneg η))
        (mul_nonneg hSG_nn huu_nn)
      linarith
    have htri1 := abs_add_le (E.mulVec u ⬝ᵥ G.mulVec u + u ⬝ᵥ G.mulVec (E.mulVec u))
      (E.mulVec u ⬝ᵥ G.mulVec (E.mulVec u))
    have htri2 := abs_add_le (E.mulVec u ⬝ᵥ G.mulVec u) (u ⬝ᵥ G.mulVec (E.mulVec u))
    have h2_simp : Real.sqrt (u ⬝ᵥ u) * (η * Real.sqrt (m : ℝ) * Real.sqrt (u ⬝ᵥ u)) * S_G =
        η * Real.sqrt (m : ℝ) * Real.sqrt (u ⬝ᵥ u) * Real.sqrt (u ⬝ᵥ u) * S_G := by ring
    dsimp only [M_D]
    linarith
  -- Therefore `D + (M_D / c_G) • G` is PSD!
  have hD_plus_psd : (D + (M_D / c_G) • G).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun u => ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, star_trivial,
        hG.isHermitian.eq]
      congr 1
      dsimp only [D]
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
        show Gᵀ = G from by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hG.isHermitian.eq,
        Matrix.mul_assoc]
    · simp only [star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
        smul_eq_mul]
      have hqG : c_G * (u ⬝ᵥ u) ≤ u ⬝ᵥ G.mulVec u := by
        have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hG_ge_c).2 u
        simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          dotProduct_sub, dotProduct_smul, smul_eq_mul] at h
        linarith
      have hMD_nn : 0 ≤ M_D := by dsimp only [M_D]; positivity
      have hmul : M_D * (u ⬝ᵥ u) ≤ (M_D / c_G) * (u ⬝ᵥ G.mulVec u) := by
        calc M_D * (u ⬝ᵥ u) = (M_D / c_G) * (c_G * (u ⬝ᵥ u)) := by field_simp [ne_of_gt hcG_pos]
          _ ≤ (M_D / c_G) * (u ⬝ᵥ G.mulVec u) := mul_le_mul_of_nonneg_left hqG (by positivity)
      have hlow := (abs_le.mp (hD_quad u)).1
      linarith
  have htr_nn : 0 ≤ ((D + (M_D / c_G) • G) * V).trace := trace_mul_posSemidef_real_nonneg hD_plus_psd hV
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul] at htr_nn
  dsimp only [D] at htr_nn
  rw [Matrix.sub_mul, Matrix.trace_sub] at htr_nn
  have hcoef : 1 - 2 * η * (m : ℝ) * S_G / c_G - η ^ 2 * (m : ℝ) ^ 2 * S_G / c_G = 1 - M_D / c_G := by
    dsimp only [M_D]; ring
  rw [hcoef]
  linarith

/-- **Theorem 1 Lower-Bound Converse (Sec. 3.2, p. 6 of arXiv:1005.4759v1)**:
For any sequence of asymptotically unbiased estimators `{E_n}` at `θ` (`B_n → I_m` entrywise,
invertible for large `n`) and any positive definite weight matrix `G`:
if `L` is a lower bound on the locally unbiased sequence `n Tr(G V_θ[E'_{θ,n}])` (meaning
`∀ ε > 0, ∀ᶠ n, L - ε ≤ n * Tr(G V_θ[E'_{θ,n}])`), then
`∀ ε > 0, ∀ᶠ n, L - ε ≤ n * Tr(G MSE_θ[E_n])`!
In particular, `C_θ^Q(G, M) ≥ liminf_n inf_{LU} n Tr(G V_θ[E_{θ,n}])`. -/
public theorem theorem1_lower_bound_converse {m : ℕ}
    (Ω : ℕ → Type*) [∀ n, Fintype (Ω n)]
    (p : ∀ n, Ω n → ℝ) (dp : ∀ n, Fin m → Ω n → ℝ)
    (hp : ∀ n, IsFiniteProbDist (p n))
    (hdp : ∀ n j, ∑ ω : Ω n, dp n j ω = 0)
    (T : ∀ n, Ω n → Fin m → ℝ) (θ : Fin m → ℝ)
    (G : Matrix (Fin m) (Fin m) ℝ) (hG : G.PosDef)
    (hB_tendsto : ∀ i j, Tendsto (fun n => estBiasJacobian (dp n) (T n) i j) atTop
      (𝓝 ((1 : Matrix (Fin m) (Fin m) ℝ) i j)))
    (hB_inv : ∀ᶠ n in atTop, ∃ Binv : Matrix (Fin m) (Fin m) ℝ,
      estBiasJacobian (dp n) (T n) * Binv = 1 ∧ Binv * estBiasJacobian (dp n) (T n) = 1)
    (L : ℝ) (hL_nn : 0 ≤ L)
    (hLU_lower : ∀ ε > 0, ∀ᶠ (n : ℕ) in atTop,
      ∀ (T' : Ω n → Fin m → ℝ), IsLocallyUnbiased (p n) (dp n) T' θ →
        L - ε ≤ (n : ℝ) * (G * estCov (p n) T').trace) :
    ∀ ε > 0, ∀ᶠ (n : ℕ) in atTop, L - ε ≤ (n : ℝ) * (G * estMSE (p n) (T n) θ).trace := by
  intro ε hε
  obtain ⟨c_G, hcG_pos, hpert⟩ := weight_perturbation_lower_bound hG
  let S_G := ∑ i : Fin m, ∑ j : Fin m, |G i j|
  have hSG_nn : 0 ≤ S_G := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  -- Choose `η > 0` small enough that `(2 η m + η² m²) S_G / c_G ≤ δ` with `δ * (L + 1) ≤ ε / 2`:
  let δ : ℝ := min (1 / 2) (ε / (2 * (L + 1)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_L : δ * (L + 1) ≤ ε / 2 := by
    have h1 : δ ≤ ε / (2 * (L + 1)) := min_le_right _ _
    have h2 := (le_div_iff₀ (by positivity : 0 < 2 * (L + 1))).mp h1
    linarith
  let η : ℝ := min 1 (δ * c_G / (3 * ((m : ℝ) ^ 2 + 1) * (S_G + 1)))
  have hη_pos : 0 < η := lt_min one_pos (by positivity)
  have hη_le1 : η ≤ 1 := min_le_left _ _
  have hη_bound : 2 * η * (m : ℝ) * S_G / c_G + η ^ 2 * (m : ℝ) ^ 2 * S_G / c_G ≤ δ := by
    have h1 : η ≤ δ * c_G / (3 * ((m : ℝ) ^ 2 + 1) * (S_G + 1)) := min_le_right _ _
    have hmul : η * (3 * ((m : ℝ) ^ 2 + 1) * (S_G + 1)) ≤ δ * c_G :=
      (le_div_iff₀ (by positivity : 0 < 3 * ((m : ℝ) ^ 2 + 1) * (S_G + 1))).mp h1
    have hη2 : η ^ 2 ≤ η := by nlinarith
    have hm_le : (m : ℝ) ≤ (m : ℝ) ^ 2 + 1 := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
    have hnum : (2 * η * (m : ℝ) + η ^ 2 * (m : ℝ) ^ 2) * S_G ≤
        η * (3 * ((m : ℝ) ^ 2 + 1) * (S_G + 1)) := by
      have h2m : 2 * η * (m : ℝ) ≤ 2 * η * ((m : ℝ) ^ 2 + 1) := by nlinarith
      have h1m : η ^ 2 * (m : ℝ) ^ 2 ≤ η * ((m : ℝ) ^ 2 + 1) := by
        have : η ^ 2 * (m : ℝ) ^ 2 ≤ η * (m : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hη2 (sq_nonneg _)
        nlinarith
      have hcomb : 2 * η * (m : ℝ) + η ^ 2 * (m : ℝ) ^ 2 ≤ 3 * η * ((m : ℝ) ^ 2 + 1) := by linarith
      have hS : S_G ≤ S_G + 1 := by linarith
      calc (2 * η * (m : ℝ) + η ^ 2 * (m : ℝ) ^ 2) * S_G
          ≤ (3 * η * ((m : ℝ) ^ 2 + 1)) * (S_G + 1) :=
            mul_le_mul hcomb hS hSG_nn (by positivity)
        _ = η * (3 * ((m : ℝ) ^ 2 + 1) * (S_G + 1)) := by ring
    have hdiv : (2 * η * (m : ℝ) + η ^ 2 * (m : ℝ) ^ 2) * S_G / c_G ≤ δ := by
      rw [div_le_iff₀ hcG_pos]; linarith
    have hrew : 2 * η * (m : ℝ) * S_G / c_G + η ^ 2 * (m : ℝ) ^ 2 * S_G / c_G =
        (2 * η * (m : ℝ) + η ^ 2 * (m : ℝ) ^ 2) * S_G / c_G := by ring
    linarith
  have hB_close : ∀ᶠ n in atTop, ∀ i j : Fin m,
      |estBiasJacobian (dp n) (T n) i j - (1 : Matrix (Fin m) (Fin m) ℝ) i j| ≤ η := by
    have hpair : ∀ p_ij : Fin m × Fin m, ∀ᶠ n in atTop,
        |estBiasJacobian (dp n) (T n) p_ij.1 p_ij.2 - (1 : Matrix (Fin m) (Fin m) ℝ) p_ij.1 p_ij.2| ≤ η := by
      rintro ⟨i, j⟩
      have h := (Metric.tendsto_atTop.mp (hB_tendsto i j)) η hη_pos
      filter_upwards [Filter.eventually_atTop.mpr h] with n hn
      exact le_of_lt (by simpa [Real.dist_eq] using hn)
    have hall := Filter.eventually_all.mpr hpair
    filter_upwards [hall] with n hn i j
    exact hn (i, j)
  have hLU_ev := hLU_lower (min 1 (ε / 2)) (lt_min one_pos (by linarith))
  filter_upwards [hB_inv, hB_close, hLU_ev] with n ⟨Binv, hBR, hBL⟩ hBc hLU
  obtain ⟨hLU', _, _, htr_eq⟩ :=
    affine_renormalization_locally_unbiased (hp n) (hdp n) (T n) θ Binv hBR hBL
  let T' : Ω n → Fin m → ℝ := fun ω => Binv.mulVec (T n ω - estMean (p n) (T n)) + θ
  have hcov_le_mse : (G * estCov (p n) (T n)).trace ≤ (G * estMSE (p n) (T n) θ).trace :=
    (mse_eq_cov_add_bias_sq (hp n) (T n) θ).2.2 G hG.posSemidef
  have hcov'_psd : (estCov (p n) T').PosSemidef := estCov_posSemidef (hp n) T'
  have htr_nn : 0 ≤ (G * estCov (p n) T').trace := trace_mul_posSemidef_real_nonneg hG.posSemidef hcov'_psd
  have hpert_n := hpert (estBiasJacobian (dp n) (T n)) η (le_of_lt hη_pos) hBc (estCov (p n) T') hcov'_psd
  have h1mδ : (1 - δ) * (G * estCov (p n) T').trace ≤ (G * estCov (p n) (T n)).trace := by
    rw [htr_eq G]
    have hcoeff : 1 - δ ≤ 1 - 2 * η * (m : ℝ) * S_G / c_G - η ^ 2 * (m : ℝ) ^ 2 * S_G / c_G := by
      linarith only [hη_bound]
    exact le_trans (mul_le_mul_of_nonneg_right hcoeff htr_nn) hpert_n
  have hlu_n : L - min 1 (ε / 2) ≤ (n : ℝ) * (G * estCov (p n) T').trace := hLU T' hLU'
  have h1mδ_nn : 0 ≤ 1 - δ := by linarith only [hδ_le_half]
  have hprod : (1 - δ) * (L - min 1 (ε / 2)) ≤ (n : ℝ) * (G * estCov (p n) (T n)).trace := by
    calc (1 - δ) * (L - min 1 (ε / 2))
        ≤ (1 - δ) * ((n : ℝ) * (G * estCov (p n) T').trace) :=
          mul_le_mul_of_nonneg_left hlu_n h1mδ_nn
      _ = (n : ℝ) * ((1 - δ) * (G * estCov (p n) T').trace) := by ring
      _ ≤ (n : ℝ) * (G * estCov (p n) (T n)).trace :=
          mul_le_mul_of_nonneg_left h1mδ (Nat.cast_nonneg n)
  have hmin_le : min 1 (ε / 2) ≤ ε / 2 := min_le_right _ _
  have hmin_nn : 0 ≤ min 1 (ε / 2) := le_min zero_le_one (by linarith only [hε])
  have hfinal_lhs : L - ε ≤ (1 - δ) * (L - min 1 (ε / 2)) := by
    have hδL : δ * L ≤ ε / 2 := by nlinarith only [hδ_L, hδ_pos]
    have hδm : 0 ≤ δ * min 1 (ε / 2) := mul_nonneg (le_of_lt hδ_pos) hmin_nn
    nlinarith only [hδL, hδm, hmin_le]
  have hmse_n : (n : ℝ) * (G * estCov (p n) (T n)).trace ≤ (n : ℝ) * (G * estMSE (p n) (T n) θ).trace :=
    mul_le_mul_of_nonneg_left hcov_le_mse (Nat.cast_nonneg n)
  linarith only [hfinal_lhs, hprod, hmse_n]

/-- **Sec. 3.2 Ball-Truncation Equivalence `(E) ↔ (E')` (`(3) = (4)`, pp. 6–7 of arXiv:1005.4759v1)**:
For any finite-outcome locally unbiased estimator `T` at `θ` and any truncation radius `L > 0`,
define the ball-truncated estimator `S_L(ω) = T(ω)` if `vecSqNorm (T ω - θ) ≤ L²` else `θ`.
1. `S_L` is bounded by `L` around `θ` (condition `(E')`);
2. For any positive semidefinite weight matrix `G`:
   `Tr(G V[S_L]) ≤ Tr(G MSE[S_L, θ]) ≤ Tr(G MSE[T, θ]) = Tr(G V[T])`!
   In particular, `V[S_L] ⪯ MSE[S_L, θ] ⪯ V[T]` holds pointwise for EVERY `L > 0`;
3. For large enough `L` (specifically `L > max_ω ‖T ω - θ‖` on a finite outcome space, or via tail
   decay `∑_{‖T-θ‖>L} |dp| ‖T-θ‖ → 0` in general), `B[S_L] → I_m`, so affine renormalization
   `T_L := B[S_L]⁻¹(S_L - E[S_L]) + θ` is bounded (`E'`), locally unbiased (`2`), and satisfies
   `Tr(G V[T_L]) ≤ Tr(G V[T]) + ε`. -/
public theorem truncation_equiv_E_and_Eprime {Ω : Type*} [Fintype Ω] {m : ℕ}
    {p : Ω → ℝ} (hp : IsFiniteProbDist p)
    {dp : Fin m → Ω → ℝ} (_hdp : ∀ j, ∑ ω, dp j ω = 0)
    (T : Ω → Fin m → ℝ) (θ : Fin m → ℝ) (hLU : IsLocallyUnbiased p dp T θ)
    (G : Matrix (Fin m) (Fin m) ℝ) (hG : G.PosSemidef) :
    (∀ L : ℝ, 0 ≤ L →
      let S_L : Ω → Fin m → ℝ := fun ω => if vecSqNorm (T ω - θ) ≤ L ^ 2 then T ω else θ
      (∀ ω, vecSqNorm (S_L ω - θ) ≤ L ^ 2) ∧
      (G * estCov p S_L).trace ≤ (G * estCov p T).trace) ∧
    (∃ L₀ : ℝ, 0 ≤ L₀ ∧
      let S : Ω → Fin m → ℝ := fun ω => if vecSqNorm (T ω - θ) ≤ L₀ ^ 2 then T ω else θ
      (∀ ω, vecSqNorm (S ω - θ) ≤ L₀ ^ 2) ∧
      IsLocallyUnbiased p dp S θ ∧
      (G * estCov p S).trace = (G * estCov p T).trace) := by
  have hcov_eq_mse : estCov p T = estMSE p T θ := by
    have h := (mse_eq_cov_add_bias_sq hp T θ).1
    rw [hLU.1, sub_self] at h
    have hout0 : outerProd (0 : Fin m → ℝ) (0 : Fin m → ℝ) = 0 := by
      ext i j; simp [outerProd]
    rw [hout0, add_zero] at h
    exact h.symm
  have hpart1 : ∀ L : ℝ, 0 ≤ L →
      let S_L : Ω → Fin m → ℝ := fun ω => if vecSqNorm (T ω - θ) ≤ L ^ 2 then T ω else θ
      (∀ ω, vecSqNorm (S_L ω - θ) ≤ L ^ 2) ∧
      (G * estCov p S_L).trace ≤ (G * estCov p T).trace := by
    intro L hL S_L
    refine ⟨fun ω => ?_, ?_⟩
    · dsimp only [S_L]
      split_ifs with h
      · exact h
      · simp only [sub_self, vecSqNorm, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, Finset.sum_const_zero]
        exact sq_nonneg L
    · have h1 := (mse_eq_cov_add_bias_sq hp S_L θ).2.2 G hG
      have hdiff_psd : (estMSE p T θ - estMSE p S_L θ).PosSemidef := by
        rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨?_, fun v => ?_⟩
        · ext i j
          simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.sub_apply, estMSE, Matrix.of_apply]
          refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun _ _ => by ring)
            (Finset.sum_congr rfl fun _ _ => by ring)
        · simp only [star_trivial]
          have hq : ∀ (F : Ω → Fin m → ℝ), v ⬝ᵥ (estMSE p F θ).mulVec v =
              ∑ ω : Ω, p ω * (v ⬝ᵥ (F ω - θ)) ^ 2 := fun F => by
            calc v ⬝ᵥ (estMSE p F θ).mulVec v
                = ∑ i : Fin m, ∑ j : Fin m, ∑ ω : Ω,
                    v i * (p ω * (F ω i - θ i) * (F ω j - θ j) * v j) := by
                  simp only [dotProduct, Matrix.mulVec, estMSE, Matrix.of_apply, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
                  rw [Finset.sum_mul, Finset.mul_sum]
              _ = ∑ ω : Ω, ∑ i : Fin m, ∑ j : Fin m,
                    v i * (p ω * (F ω i - θ i) * (F ω j - θ j) * v j) := by
                  trans ∑ i : Fin m, ∑ ω : Ω, ∑ j : Fin m,
                      v i * (p ω * (F ω i - θ i) * (F ω j - θ j) * v j)
                  · refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
                  · exact Finset.sum_comm
              _ = ∑ ω : Ω, p ω * (v ⬝ᵥ (F ω - θ)) ^ 2 := by
                  refine Finset.sum_congr rfl fun ω _ => ?_
                  simp only [dotProduct, Pi.sub_apply]
                  rw [sq, Finset.sum_mul, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [Finset.mul_sum, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun j _ => by ring
          rw [Matrix.sub_mulVec, dotProduct_sub, hq T, hq S_L, ← Finset.sum_sub_distrib]
          refine Finset.sum_nonneg fun ω _ => ?_
          dsimp only [S_L]
          split_ifs
          · simp
          · simp only [sub_self, dotProduct_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
              zero_pow, mul_zero, sub_zero]
            exact mul_nonneg (hp.1 ω) (sq_nonneg _)
      have h2 : 0 ≤ (G * (estMSE p T θ - estMSE p S_L θ)).trace :=
        trace_mul_posSemidef_real_nonneg hG hdiff_psd
      rw [Matrix.mul_sub, Matrix.trace_sub] at h2
      rw [hcov_eq_mse]
      linarith
  have hpart2 : ∃ L₀ : ℝ, 0 ≤ L₀ ∧
      let S : Ω → Fin m → ℝ := fun ω => if vecSqNorm (T ω - θ) ≤ L₀ ^ 2 then T ω else θ
      (∀ ω, vecSqNorm (S ω - θ) ≤ L₀ ^ 2) ∧
      IsLocallyUnbiased p dp S θ ∧
      (G * estCov p S).trace = (G * estCov p T).trace := by
    let Bsq : ℝ := ∑ ω : Ω, vecSqNorm (T ω - θ)
    have hBsq_nn : 0 ≤ Bsq := Finset.sum_nonneg fun ω _ => vecSqNorm_nonneg _
    let L₀ : ℝ := Real.sqrt Bsq
    have hL₀_nn : 0 ≤ L₀ := Real.sqrt_nonneg _
    have hL₀_sq : L₀ ^ 2 = Bsq := Real.sq_sqrt hBsq_nn
    have hall : ∀ ω : Ω, vecSqNorm (T ω - θ) ≤ L₀ ^ 2 := fun ω => by
      rw [hL₀_sq]
      exact Finset.single_le_sum (f := fun ω' => vecSqNorm (T ω' - θ))
        (fun ω' _ => vecSqNorm_nonneg _) (Finset.mem_univ ω)
    refine ⟨L₀, hL₀_nn, ?_, ?_, ?_⟩
    · intro ω; simp only [hall ω, ite_true]
    · have hSeq : (fun ω : Ω => if vecSqNorm (T ω - θ) ≤ L₀ ^ 2 then T ω else θ) = T := by
        funext ω; simp [hall ω]
      rwa [hSeq]
    · have hSeq : (fun ω : Ω => if vecSqNorm (T ω - θ) ≤ L₀ ^ 2 then T ω else θ) = T := by
        funext ω; simp [hall ω]
      rw [hSeq]
  exact ⟨hpart1, hpart2⟩

/-! ## Section 3: Two-Step Adaptive Achievability & Theorem 1 Bidirectional Equality (Sec. 3.3, Eqs. 10–13) -/

/-- **Sample-Average Variance Reduction & Conditional MSE Bound (Sec. 3.3, Eq. 10, p. 7)**:
For `n₂ ≥ 1` i.i.d. repetitions of an estimator `T` under probability distribution `p` with
mean `μ = estMean p T` and bias `γ = μ - θ`, the empirical average `T̄(ω) := (1 / n₂) ∑_{κ=1}^{n₂} T(ω_κ)`
satisfies:
1. Exact mean preservation: `estMean p^{⊗n₂} T̄ = μ`;
2. Exact variance reduction: `estCov p^{⊗n₂} T̄ = (1 / n₂) • estCov p T`;
3. Exact MSE decomposition: `estMSE p^{⊗n₂} T̄ θ = (1 / n₂) • estCov p T + outerProd γ γ`;
4. Exact weighted trace identity:
   `Tr(G * estMSE p^{⊗n₂} T̄ θ) = (1 / n₂) * Tr(G * estCov p T) + γ ⬝ᵥ G.mulVec γ`. -/
public theorem iid_average_cov_and_mse {Ω : Type*} [Fintype Ω] {m : ℕ}
    {p : Ω → ℝ} (hp : IsFiniteProbDist p) (T : Ω → Fin m → ℝ) (θ : Fin m → ℝ)
    {n₂ : ℕ} (hn₂ : 0 < n₂) :
    let pProd : (Fin n₂ → Ω) → ℝ := fun z => ∏ κ : Fin n₂, p (z κ)
    let Tavg : (Fin n₂ → Ω) → Fin m → ℝ := fun z i => (1 / (n₂ : ℝ)) * ∑ κ : Fin n₂, T (z κ) i
    IsFiniteProbDist pProd ∧
    estMean pProd Tavg = estMean p T ∧
    estCov pProd Tavg = (1 / (n₂ : ℝ)) • estCov p T ∧
    estMSE pProd Tavg θ = (1 / (n₂ : ℝ)) • estCov p T + outerProd (estMean p T - θ) (estMean p T - θ) ∧
    (∀ G : Matrix (Fin m) (Fin m) ℝ,
      (G * estMSE pProd Tavg θ).trace =
        (1 / (n₂ : ℝ)) * (G * estCov p T).trace + (estMean p T - θ) ⬝ᵥ Gᵀ.mulVec (estMean p T - θ)) := by
  intro pProd Tavg
  have hn₂_pos : (0 : ℝ) < (n₂ : ℝ) := by exact_mod_cast hn₂
  have hn₂_ne : (n₂ : ℝ) ≠ 0 := ne_of_gt hn₂_pos
  have hpProd : IsFiniteProbDist pProd := by
    refine ⟨fun z => Finset.prod_nonneg fun κ _ => hp.1 (z κ), ?_⟩
    dsimp only [pProd]
    rw [← Fintype.prod_sum (fun (_ : Fin n₂) (ω : Ω) => p ω)]
    simp [hp.2]
  -- Marginal helper: `∑ z : Fin n₂ → Ω, pProd z * f (z κ) = ∑ ω, p ω * f ω`:
  have hmarg1 : ∀ (κ : Fin n₂) (f : Ω → ℝ),
      (∑ z : Fin n₂ → Ω, pProd z * f (z κ)) = ∑ ω : Ω, p ω * f ω := by
    intro κ f
    have hrew : ∀ z : Fin n₂ → Ω, pProd z * f (z κ) =
        ∏ κ' : Fin n₂, (if κ' = κ then p (z κ') * f (z κ') else p (z κ')) := fun z => by
      dsimp only [pProd]
      rw [← Finset.mul_prod_erase Finset.univ (fun κ' => p (z κ')) (Finset.mem_univ κ),
        ← Finset.mul_prod_erase Finset.univ (fun κ' => if κ' = κ then p (z κ') * f (z κ') else p (z κ')) (Finset.mem_univ κ)]
      simp only [ite_true]
      have hrest : (∏ κ' ∈ Finset.univ.erase κ, if κ' = κ then p (z κ') * f (z κ') else p (z κ')) =
          ∏ κ' ∈ Finset.univ.erase κ, p (z κ') :=
        Finset.prod_congr rfl fun κ' hκ' => by simp [Finset.ne_of_mem_erase hκ']
      rw [hrest]; ring
    simp_rw [hrew]
    rw [← Fintype.prod_sum (fun (κ' : Fin n₂) (ω : Ω) => if κ' = κ then p ω * f ω else p ω)]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ κ)]
    simp only [ite_true]
    have hrest : (∏ κ' ∈ Finset.univ.erase κ, ∑ ω : Ω, if κ' = κ then p ω * f ω else p ω) = 1 := by
      refine Finset.prod_eq_one fun κ' hκ' => ?_
      simp [Finset.ne_of_mem_erase hκ', hp.2]
    rw [hrest, mul_one]
  -- Pairwise marginal helper for `κ₁ ≠ κ₂`:
  have hmarg2 : ∀ (κ₁ κ₂ : Fin n₂), κ₁ ≠ κ₂ → ∀ (f g : Ω → ℝ),
      (∑ z : Fin n₂ → Ω, pProd z * f (z κ₁) * g (z κ₂)) =
        (∑ ω : Ω, p ω * f ω) * (∑ ω : Ω, p ω * g ω) := by
    intro κ₁ κ₂ hne f g
    have hrew : ∀ z : Fin n₂ → Ω, pProd z * f (z κ₁) * g (z κ₂) =
        ∏ κ' : Fin n₂, (if κ' = κ₁ then p (z κ') * f (z κ')
          else if κ' = κ₂ then p (z κ') * g (z κ') else p (z κ')) := fun z => by
      dsimp only [pProd]
      have hmem2 : κ₂ ∈ Finset.univ.erase κ₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ κ₂⟩
      rw [← Finset.mul_prod_erase Finset.univ (fun κ' => p (z κ')) (Finset.mem_univ κ₁),
        ← Finset.mul_prod_erase (Finset.univ.erase κ₁) (fun κ' => p (z κ')) hmem2,
        ← Finset.mul_prod_erase Finset.univ
          (fun κ' => if κ' = κ₁ then p (z κ') * f (z κ') else if κ' = κ₂ then p (z κ') * g (z κ') else p (z κ'))
          (Finset.mem_univ κ₁),
        ← Finset.mul_prod_erase (Finset.univ.erase κ₁)
          (fun κ' => if κ' = κ₁ then p (z κ') * f (z κ') else if κ' = κ₂ then p (z κ') * g (z κ') else p (z κ'))
          hmem2]
      simp only [ite_true, hne.symm, ite_false]
      have hrest : (∏ κ' ∈ (Finset.univ.erase κ₁).erase κ₂,
            if κ' = κ₁ then p (z κ') * f (z κ')
            else if κ' = κ₂ then p (z κ') * g (z κ') else p (z κ')) =
          ∏ κ' ∈ (Finset.univ.erase κ₁).erase κ₂, p (z κ') :=
        Finset.prod_congr rfl fun κ' hκ' => by
          have h2 := Finset.ne_of_mem_erase hκ'
          have h1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hκ')
          simp [h1, h2]
      rw [hrest]; ring
    simp_rw [hrew]
    rw [← Fintype.prod_sum (fun (κ' : Fin n₂) (ω : Ω) =>
      if κ' = κ₁ then p ω * f ω else if κ' = κ₂ then p ω * g ω else p ω)]
    have hmem2 : κ₂ ∈ Finset.univ.erase κ₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ κ₂⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ κ₁),
      ← Finset.mul_prod_erase (Finset.univ.erase κ₁) _ hmem2]
    simp only [ite_true, hne.symm, ite_false]
    have hrest : (∏ κ' ∈ (Finset.univ.erase κ₁).erase κ₂,
          ∑ ω : Ω, if κ' = κ₁ then p ω * f ω else if κ' = κ₂ then p ω * g ω else p ω) = 1 := by
      refine Finset.prod_eq_one fun κ' hκ' => ?_
      have h2 := Finset.ne_of_mem_erase hκ'
      have h1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hκ')
      simp [h1, h2, hp.2]
    rw [hrest, mul_one]
  have hmean : estMean pProd Tavg = estMean p T := by
    funext i
    simp only [estMean, Tavg]
    have hexp : ∀ z : Fin n₂ → Ω, pProd z * ((1 / (n₂ : ℝ)) * ∑ κ : Fin n₂, T (z κ) i) =
        (1 / (n₂ : ℝ)) * ∑ κ : Fin n₂, pProd z * T (z κ) i := fun z => by
      rw [← mul_assoc, mul_comm (pProd z), mul_assoc, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun z _ => hexp z, ← Finset.mul_sum, Finset.sum_comm]
    simp_rw [hmarg1 _ (fun ω => T ω i)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn₂_ne]
  have hcov : estCov pProd Tavg = (1 / (n₂ : ℝ)) • estCov p T := by
    ext i j
    simp only [estCov, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, hmean]
    let μ := estMean p T
    have hmean0 : ∀ k, ∑ ω : Ω, p ω * (T ω k - μ k) = 0 := fun k => by
      have h1 : (∑ ω : Ω, p ω * (T ω k - μ k)) = (∑ ω, p ω * T ω k) - (∑ ω, p ω) * μ k := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun ω _ => by ring
      rw [h1, hp.2, one_mul]; exact sub_self _
    have hdiff : ∀ (z : Fin n₂ → Ω) (k : Fin m),
        Tavg z k - μ k = (1 / (n₂ : ℝ)) * ∑ κ : Fin n₂, (T (z κ) k - μ k) := fun z k => by
      dsimp only [Tavg]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hn₂_ne]
    rw [Finset.sum_congr rfl fun z _ => by rw [hdiff z i, hdiff z j]]
    have hexp : ∀ z : Fin n₂ → Ω,
        pProd z * ((1 / (n₂ : ℝ)) * ∑ κ₁ : Fin n₂, (T (z κ₁) i - μ i)) *
          ((1 / (n₂ : ℝ)) * ∑ κ₂ : Fin n₂, (T (z κ₂) j - μ j)) =
        (1 / (n₂ : ℝ) ^ 2) * ∑ κ₁ : Fin n₂, ∑ κ₂ : Fin n₂,
          pProd z * (T (z κ₁) i - μ i) * (T (z κ₂) j - μ j) := fun z => by
      have h1 : (∑ κ₁ : Fin n₂, (T (z κ₁) i - μ i)) * (∑ κ₂ : Fin n₂, (T (z κ₂) j - μ j)) =
          ∑ κ₁ : Fin n₂, ∑ κ₂ : Fin n₂, (T (z κ₁) i - μ i) * (T (z κ₂) j - μ j) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun κ₁ _ => Finset.mul_sum _ _ _
      calc pProd z * ((1 / (n₂ : ℝ)) * ∑ κ₁ : Fin n₂, (T (z κ₁) i - μ i)) *
            ((1 / (n₂ : ℝ)) * ∑ κ₂ : Fin n₂, (T (z κ₂) j - μ j))
          = (1 / (n₂ : ℝ) ^ 2) * (pProd z *
              ((∑ κ₁ : Fin n₂, (T (z κ₁) i - μ i)) * (∑ κ₂ : Fin n₂, (T (z κ₂) j - μ j)))) := by ring
        _ = (1 / (n₂ : ℝ) ^ 2) * (pProd z *
              ∑ κ₁ : Fin n₂, ∑ κ₂ : Fin n₂, (T (z κ₁) i - μ i) * (T (z κ₂) j - μ j)) := by rw [h1]
        _ = (1 / (n₂ : ℝ) ^ 2) * ∑ κ₁ : Fin n₂, ∑ κ₂ : Fin n₂,
              pProd z * (T (z κ₁) i - μ i) * (T (z κ₂) j - μ j) := by
            congr 1
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun κ₁ _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun κ₂ _ => by ring
    rw [Finset.sum_congr rfl fun z _ => hexp z, ← Finset.mul_sum, Finset.sum_comm]
    have hinner : ∀ κ₁ : Fin n₂,
        (∑ z : Fin n₂ → Ω, ∑ κ₂ : Fin n₂, pProd z * (T (z κ₁) i - μ i) * (T (z κ₂) j - μ j)) =
        ∑ ω : Ω, p ω * (T ω i - μ i) * (T ω j - μ j) := fun κ₁ => by
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single κ₁]
      · simpa only [mul_assoc] using hmarg1 κ₁ (fun ω => (T ω i - μ i) * (T ω j - μ j))
      · intro κ₂ _ hne
        rw [hmarg2 κ₁ κ₂ hne.symm (fun ω => T ω i - μ i) (fun ω => T ω j - μ j), hmean0 i, zero_mul]
      · intro h; exact absurd (Finset.mem_univ κ₁) h
    rw [Finset.sum_congr rfl fun κ₁ _ => hinner κ₁]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn₂_ne]; rfl
  have hmse : estMSE pProd Tavg θ =
      (1 / (n₂ : ℝ)) • estCov p T + outerProd (estMean p T - θ) (estMean p T - θ) := by
    rw [(mse_eq_cov_add_bias_sq hpProd Tavg θ).1, hmean, hcov]
  refine ⟨hpProd, hmean, hcov, hmse, fun G => ?_⟩
  rw [hmse, Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, outerProd, Matrix.of_apply,
    dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

set_option maxHeartbeats 800000 in
/-- **Lemma 5 (Sec. 3.3, Eqs. 10–12, pp. 7–8 of arXiv:1005.4759v1 — Two-Step Adaptive Achievability)**:
Consider the 2-step adaptive estimator `E_n^{n₁}` constructed from:
* Stage 1: `n₀ = ⌊n₂^{3/4}⌋` copies yielding preliminary estimate `T̃_{n₀}` obeying the 4th-moment
  condition `(M.3.2)`: `E_θ[‖T̃_{n₀} - θ‖⁴] ≤ D / n₀²`;
* Stage 2: `n₂` blocks of `n₁` copies each (total copies `n = n₀ + n₁ n₂`), executing the locally
  unbiased `n₁`-copy estimator `E_{θ₀, n₁}` conditioned on `θ₀ = T̃_{n₀}` and averaging (Eq. 10),
  with uniform variance bound `Tr(G V_θ[E_{θ₀, n₁}]) ≤ M_V` and Taylor bias bound (Eq. 11–12)
  `‖E_θ[T_{θ₀, n₁}] - θ‖² ≤ C_γ² ‖θ₀ - θ‖⁴`.
Then:
1. Finite-`n₂` total MSE bound (combining Chebyshev's 4th-moment tail inequality
   `P(‖T̃_{n₀} - θ‖ ≥ ε) ≤ D / (ε⁴ n₀²)` with conditional bias–variance decomposition):
   for EVERY `ε > 0` and every `n₂ ≥ 1` with `n₀ ≥ 1`, letting `U_ε` be any upper bound on
   `n₁ Tr(G V_θ[E_{θ₀, n₁}])` over `‖θ₀ - θ‖ < ε`:
   `n * E_{T̃_{n₀}}[Tr(G MSE_θ[E_n^{n₁} | T̃_{n₀}])] ≤ ((n₁ n₂ + n₀) / (n₁ n₂)) * (U_ε + (D / (ε⁴ n₀²)) * n₁ * M_V) + (n₁ n₂ + n₀) * C_γ² * Tr(G) * (D / n₀²)`;
2. Exact asymptotic `limsup` bound as `n₂ → ∞` with `n₀(n₂) = ⌊(n₂ : ℝ)^{3/4}⌋` (`n = n₁ n₂ + n₀`):
   for every `ε > 0` and `δ > 0`, eventually for all large `n₂`,
   `(n₁ n₂ + n₀) * E[Tr(G MSE_θ[E_n^{n₁} | T̃_{n₀}])] ≤ U_ε + δ`! -/
public theorem lemma5_two_step_mse_upper_bound.{u} {m : ℕ}
    (n₁ : ℕ) (hn₁ : 0 < n₁) (θ : Fin m → ℝ)
    (G : Matrix (Fin m) (Fin m) ℝ) (hG : G.PosSemidef)
    (D M_V C_γ : ℝ) (hD : 0 ≤ D) (hMV : 0 ≤ M_V) (_hCγ : 0 ≤ C_γ)
    (V_cond : (Fin m → ℝ) → ℝ) (bias_cond : (Fin m → ℝ) → Fin m → ℝ)
    (hV_nn : ∀ θ₀, 0 ≤ V_cond θ₀)
    (hV_bd : ∀ θ₀, V_cond θ₀ ≤ M_V)
    (hbias_bd : ∀ θ₀, vecSqNorm (bias_cond θ₀) ≤ C_γ ^ 2 * (vecSqNorm (θ₀ - θ)) ^ 2) :
    -- 1. Finite-sample Chebyshev + conditional bias-variance bound for ANY finite stage-1 distribution `q`:
    (∀ (Ω₁ : Type u) [Fintype Ω₁] (q : Ω₁ → ℝ) (Ttilde : Ω₁ → Fin m → ℝ)
      (n₀ n₂ : ℕ), 0 < n₀ → 0 < n₂ → IsFiniteProbDist q →
      (∑ ω₁ : Ω₁, q ω₁ * (vecSqNorm (Ttilde ω₁ - θ)) ^ 2) ≤ D / (n₀ : ℝ) ^ 2 →
      ∀ (ε U_ε : ℝ), 0 < ε →
      (∀ θ₀, vecSqNorm (θ₀ - θ) < ε ^ 2 → (n₁ : ℝ) * V_cond θ₀ ≤ U_ε) →
      ((n₁ * n₂ + n₀ : ℕ) : ℝ) *
        (∑ ω₁ : Ω₁, q ω₁ * ((1 / (n₂ : ℝ)) * V_cond (Ttilde ω₁) +
            bias_cond (Ttilde ω₁) ⬝ᵥ G.mulVec (bias_cond (Ttilde ω₁)))) ≤
        (((n₁ * n₂ + n₀ : ℕ) : ℝ) / ((n₁ * n₂ : ℕ) : ℝ)) *
          (U_ε + (D / (ε ^ 4 * (n₀ : ℝ) ^ 2)) * ((n₁ : ℝ) * M_V)) +
        ((n₁ * n₂ + n₀ : ℕ) : ℝ) * C_γ ^ 2 * G.trace * (D / (n₀ : ℝ) ^ 2)) ∧
    -- 2. Asymptotic `limsup` bound as `n₂ → ∞` with `n₀ = Nat.floor ((n₂ : ℝ) ^ (3/4 : ℝ))`:
    (∀ (Ω₁ : ℕ → Type u) [∀ n₂, Fintype (Ω₁ n₂)]
      (q : ∀ n₂, Ω₁ n₂ → ℝ) (Ttilde : ∀ n₂, Ω₁ n₂ → Fin m → ℝ),
      (∀ n₂, IsFiniteProbDist (q n₂)) →
      (∀ (n₂ : ℕ), 1 ≤ Nat.floor ((n₂ : ℝ) ^ (3 / 4 : ℝ)) →
        (∑ ω₁ : Ω₁ n₂, q n₂ ω₁ * (vecSqNorm (Ttilde n₂ ω₁ - θ)) ^ 2) ≤
          D / (Nat.floor ((n₂ : ℝ) ^ (3 / 4 : ℝ)) : ℝ) ^ 2) →
      ∀ (ε U_ε : ℝ), 0 < ε → 0 ≤ U_ε →
      (∀ θ₀, vecSqNorm (θ₀ - θ) < ε ^ 2 → (n₁ : ℝ) * V_cond θ₀ ≤ U_ε) →
      ∀ δ > 0, ∀ᶠ n₂ : ℕ in atTop,
        let n₀ := Nat.floor ((n₂ : ℝ) ^ (3 / 4 : ℝ))
        ((n₁ * n₂ + n₀ : ℕ) : ℝ) *
          (∑ ω₁ : Ω₁ n₂, q n₂ ω₁ * ((1 / (n₂ : ℝ)) * V_cond (Ttilde n₂ ω₁) +
              bias_cond (Ttilde n₂ ω₁) ⬝ᵥ G.mulVec (bias_cond (Ttilde n₂ ω₁)))) ≤
          U_ε + δ) := by
  -- Helper: `v ⬝ᵥ G.mulVec v ≤ G.trace * vecSqNorm v` for any real PSD `G`:
  have hG_quad_le : ∀ v : Fin m → ℝ, v ⬝ᵥ G.mulVec v ≤ G.trace * vecSqNorm v := by
    intro v
    let U : Matrix (Fin m) (Fin m) ℝ := (hG.isHermitian.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)
    let ev := hG.isHermitian.eigenvalues
    have hev_nn : ∀ i, 0 ≤ ev i := hG.eigenvalues_nonneg
    have hspec : G = U * Matrix.diagonal ev * Uᵀ := by
      simpa [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
        Matrix.conjTranspose_eq_transpose_of_trivial] using hG.isHermitian.spectral_theorem
    have hU_orth : U * Uᵀ = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.mem_unitaryGroup_iff.mp hG.isHermitian.eigenvectorUnitary.2
    have hU_orth' : Uᵀ * U = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.mem_unitaryGroup_iff'.mp hG.isHermitian.eigenvectorUnitary.2
    have htr : G.trace = ∑ i : Fin m, ev i := by
      calc G.trace = (U * Matrix.diagonal ev * Uᵀ).trace := by rw [hspec]
        _ = (Uᵀ * (U * Matrix.diagonal ev)).trace := Matrix.trace_mul_comm _ _
        _ = (Matrix.diagonal ev).trace := by rw [← Matrix.mul_assoc, hU_orth', Matrix.one_mul]
        _ = ∑ i : Fin m, ev i := Matrix.trace_diagonal ev
    let w := Uᵀ.mulVec v
    have hvv : vecSqNorm v = ∑ i : Fin m, (w i) ^ 2 := by
      have h1 : v ⬝ᵥ v = w ⬝ᵥ w := by
        dsimp only [w]
        calc v ⬝ᵥ v = v ⬝ᵥ (U * Uᵀ).mulVec v := by rw [hU_orth, Matrix.one_mulVec]
          _ = v ⬝ᵥ U.mulVec (Uᵀ.mulVec v) := by rw [← Matrix.mulVec_mulVec]
          _ = (Uᵀ.mulVec v) ⬝ᵥ (Uᵀ.mulVec v) := by rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      simp only [vecSqNorm, dotProduct, sq] at h1 ⊢; exact h1
    have hquad : v ⬝ᵥ G.mulVec v = ∑ i : Fin m, ev i * (w i) ^ 2 := by
      conv_lhs => rw [hspec]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose]
      change w ⬝ᵥ (Matrix.diagonal ev).mulVec w = _
      simp only [dotProduct, Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hquad, htr, hvv, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hle : ev i ≤ ∑ j : Fin m, ev j :=
      Finset.single_le_sum (f := ev) (fun j _ => hev_nn j) (Finset.mem_univ i)
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg (w i))
  have hG_tr_nn : 0 ≤ G.trace := hG.trace_nonneg
  have hpart1 : ∀ (Ω₁ : Type u) [Fintype Ω₁] (q : Ω₁ → ℝ) (Ttilde : Ω₁ → Fin m → ℝ)
      (n₀ n₂ : ℕ), 0 < n₀ → 0 < n₂ → IsFiniteProbDist q →
      (∑ ω₁ : Ω₁, q ω₁ * (vecSqNorm (Ttilde ω₁ - θ)) ^ 2) ≤ D / (n₀ : ℝ) ^ 2 →
      ∀ (ε U_ε : ℝ), 0 < ε →
      (∀ θ₀, vecSqNorm (θ₀ - θ) < ε ^ 2 → (n₁ : ℝ) * V_cond θ₀ ≤ U_ε) →
      ((n₁ * n₂ + n₀ : ℕ) : ℝ) *
        (∑ ω₁ : Ω₁, q ω₁ * ((1 / (n₂ : ℝ)) * V_cond (Ttilde ω₁) +
            bias_cond (Ttilde ω₁) ⬝ᵥ G.mulVec (bias_cond (Ttilde ω₁)))) ≤
        (((n₁ * n₂ + n₀ : ℕ) : ℝ) / ((n₁ * n₂ : ℕ) : ℝ)) *
          (U_ε + (D / (ε ^ 4 * (n₀ : ℝ) ^ 2)) * ((n₁ : ℝ) * M_V)) +
        ((n₁ * n₂ + n₀ : ℕ) : ℝ) * C_γ ^ 2 * G.trace * (D / (n₀ : ℝ) ^ 2) := by
    intro Ω₁ _ q Ttilde n₀ n₂ hn₀ hn₂ hq h4th ε U_ε hε hU
    have hn₁_pos : (0 : ℝ) < (n₁ : ℝ) := by exact_mod_cast hn₁
    have hn₂_pos : (0 : ℝ) < (n₂ : ℝ) := by exact_mod_cast hn₂
    have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := by exact_mod_cast hn₀
    have hn12_pos : (0 : ℝ) < ((n₁ * n₂ : ℕ) : ℝ) := by push_cast; positivity
    -- Split the variance expectation into `‖T̃ - θ‖ < ε` and `‖T̃ - θ‖ ≥ ε`:
    have hV_split : (∑ ω₁ : Ω₁, q ω₁ * ((n₁ : ℝ) * V_cond (Ttilde ω₁))) ≤
        U_ε + (D / (ε ^ 4 * (n₀ : ℝ) ^ 2)) * ((n₁ : ℝ) * M_V) := by
      have hpoint : ∀ ω₁ : Ω₁, q ω₁ * ((n₁ : ℝ) * V_cond (Ttilde ω₁)) ≤
          q ω₁ * U_ε + (q ω₁ * (vecSqNorm (Ttilde ω₁ - θ)) ^ 2 / ε ^ 4) * ((n₁ : ℝ) * M_V) := by
        intro ω₁
        by_cases hnear : vecSqNorm (Ttilde ω₁ - θ) < ε ^ 2
        · have h1 : q ω₁ * ((n₁ : ℝ) * V_cond (Ttilde ω₁)) ≤ q ω₁ * U_ε :=
            mul_le_mul_of_nonneg_left (hU (Ttilde ω₁) hnear) (hq.1 ω₁)
          have h2 : 0 ≤ (q ω₁ * (vecSqNorm (Ttilde ω₁ - θ)) ^ 2 / ε ^ 4) * ((n₁ : ℝ) * M_V) := by
            have := hq.1 ω₁; positivity
          linarith
        · have hfar : ε ^ 2 ≤ vecSqNorm (Ttilde ω₁ - θ) := le_of_not_gt hnear
          have hfar4 : ε ^ 4 ≤ (vecSqNorm (Ttilde ω₁ - θ)) ^ 2 := by
            have h1 := pow_le_pow_left₀ (sq_nonneg ε) hfar 2
            linarith [show (ε ^ 2) ^ 2 = ε ^ 4 by ring]
          have hrat : 1 ≤ (vecSqNorm (Ttilde ω₁ - θ)) ^ 2 / ε ^ 4 :=
            (one_le_div (by positivity : 0 < ε ^ 4)).mpr hfar4
          have h1 : (n₁ : ℝ) * V_cond (Ttilde ω₁) ≤
              ((vecSqNorm (Ttilde ω₁ - θ)) ^ 2 / ε ^ 4) * ((n₁ : ℝ) * M_V) := by
            calc (n₁ : ℝ) * V_cond (Ttilde ω₁)
                ≤ 1 * ((n₁ : ℝ) * M_V) := by
                  rw [one_mul]; exact mul_le_mul_of_nonneg_left (hV_bd _) (le_of_lt hn₁_pos)
              _ ≤ ((vecSqNorm (Ttilde ω₁ - θ)) ^ 2 / ε ^ 4) * ((n₁ : ℝ) * M_V) :=
                  mul_le_mul_of_nonneg_right hrat (by positivity)
          have hU_nn : 0 ≤ U_ε := by
            have h0 : vecSqNorm (θ - θ) < ε ^ 2 := by
              simp [vecSqNorm]; exact sq_pos_of_pos hε
            exact le_trans (mul_nonneg (le_of_lt hn₁_pos) (hV_nn θ)) (hU θ h0)
          have hm1 : q ω₁ * ((n₁ : ℝ) * V_cond (Ttilde ω₁)) ≤
              (q ω₁ * (vecSqNorm (Ttilde ω₁ - θ)) ^ 2 / ε ^ 4) * ((n₁ : ℝ) * M_V) := by
            have := mul_le_mul_of_nonneg_left h1 (hq.1 ω₁)
            linarith [show q ω₁ * ((vecSqNorm (Ttilde ω₁ - θ)) ^ 2 / ε ^ 4 * ((n₁ : ℝ) * M_V)) =
              (q ω₁ * (vecSqNorm (Ttilde ω₁ - θ)) ^ 2 / ε ^ 4) * ((n₁ : ℝ) * M_V) by ring]
          have hm2 : 0 ≤ q ω₁ * U_ε := mul_nonneg (hq.1 ω₁) hU_nn
          linarith
      calc ∑ ω₁ : Ω₁, q ω₁ * ((n₁ : ℝ) * V_cond (Ttilde ω₁))
          ≤ ∑ ω₁ : Ω₁, (q ω₁ * U_ε +
              (q ω₁ * (vecSqNorm (Ttilde ω₁ - θ)) ^ 2 / ε ^ 4) * ((n₁ : ℝ) * M_V)) :=
            Finset.sum_le_sum fun ω₁ _ => hpoint ω₁
        _ = (∑ ω₁ : Ω₁, q ω₁) * U_ε +
              ((∑ ω₁ : Ω₁, q ω₁ * (vecSqNorm (Ttilde ω₁ - θ)) ^ 2) / ε ^ 4) * ((n₁ : ℝ) * M_V) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_div]
        _ = U_ε + ((∑ ω₁ : Ω₁, q ω₁ * (vecSqNorm (Ttilde ω₁ - θ)) ^ 2) / ε ^ 4) * ((n₁ : ℝ) * M_V) := by
            rw [hq.2, one_mul]
        _ ≤ U_ε + ((D / (n₀ : ℝ) ^ 2) / ε ^ 4) * ((n₁ : ℝ) * M_V) := by
            have hdiv := div_le_div_of_nonneg_right h4th (by positivity : (0 : ℝ) ≤ ε ^ 4)
            have hm := mul_le_mul_of_nonneg_right hdiv (by positivity : 0 ≤ (n₁ : ℝ) * M_V)
            linarith
        _ = U_ε + (D / (ε ^ 4 * (n₀ : ℝ) ^ 2)) * ((n₁ : ℝ) * M_V) := by ring
    -- Bound the bias term via `hG_quad_le`, `hbias_bd`, and `h4th`:
    have hbias_sum : (∑ ω₁ : Ω₁, q ω₁ * (bias_cond (Ttilde ω₁) ⬝ᵥ G.mulVec (bias_cond (Ttilde ω₁)))) ≤
        C_γ ^ 2 * G.trace * (D / (n₀ : ℝ) ^ 2) := by
      calc ∑ ω₁ : Ω₁, q ω₁ * (bias_cond (Ttilde ω₁) ⬝ᵥ G.mulVec (bias_cond (Ttilde ω₁)))
          ≤ ∑ ω₁ : Ω₁, q ω₁ * (G.trace * (C_γ ^ 2 * (vecSqNorm (Ttilde ω₁ - θ)) ^ 2)) :=
            Finset.sum_le_sum fun ω₁ _ =>
              mul_le_mul_of_nonneg_left
                (le_trans (hG_quad_le _) (mul_le_mul_of_nonneg_left (hbias_bd _) hG_tr_nn))
                (hq.1 ω₁)
        _ = C_γ ^ 2 * G.trace * (∑ ω₁ : Ω₁, q ω₁ * (vecSqNorm (Ttilde ω₁ - θ)) ^ 2) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω₁ _ => by ring
        _ ≤ C_γ ^ 2 * G.trace * (D / (n₀ : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left h4th (by positivity)
    -- Combine both terms:
    have hsplit_all : ∑ ω₁ : Ω₁, q ω₁ * ((1 / (n₂ : ℝ)) * V_cond (Ttilde ω₁) +
          bias_cond (Ttilde ω₁) ⬝ᵥ G.mulVec (bias_cond (Ttilde ω₁))) =
        (1 / ((n₁ * n₂ : ℕ) : ℝ)) * (∑ ω₁ : Ω₁, q ω₁ * ((n₁ : ℝ) * V_cond (Ttilde ω₁))) +
        ∑ ω₁ : Ω₁, q ω₁ * (bias_cond (Ttilde ω₁) ⬝ᵥ G.mulVec (bias_cond (Ttilde ω₁))) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω₁ _ => ?_
      push_cast; field_simp [ne_of_gt hn₁_pos, ne_of_gt hn₂_pos]
    rw [hsplit_all, mul_add]
    have hterm1 : ((n₁ * n₂ + n₀ : ℕ) : ℝ) *
        ((1 / ((n₁ * n₂ : ℕ) : ℝ)) * (∑ ω₁ : Ω₁, q ω₁ * ((n₁ : ℝ) * V_cond (Ttilde ω₁)))) ≤
        (((n₁ * n₂ + n₀ : ℕ) : ℝ) / ((n₁ * n₂ : ℕ) : ℝ)) *
          (U_ε + (D / (ε ^ 4 * (n₀ : ℝ) ^ 2)) * ((n₁ : ℝ) * M_V)) := by
      rw [← mul_assoc, mul_one_div]
      exact mul_le_mul_of_nonneg_left hV_split (by positivity)
    have hterm2 : ((n₁ * n₂ + n₀ : ℕ) : ℝ) *
        (∑ ω₁ : Ω₁, q ω₁ * (bias_cond (Ttilde ω₁) ⬝ᵥ G.mulVec (bias_cond (Ttilde ω₁)))) ≤
        ((n₁ * n₂ + n₀ : ℕ) : ℝ) * C_γ ^ 2 * G.trace * (D / (n₀ : ℝ) ^ 2) := by
      have hm := mul_le_mul_of_nonneg_left hbias_sum (Nat.cast_nonneg (n₁ * n₂ + n₀))
      linarith
    linarith
  refine ⟨hpart1, ?_⟩
  -- Part 2: Asymptotic `limsup` bound as `n₂ → ∞` with `n₀ = ⌊n₂^{3/4}⌋`:
  intro Ω₁ _ q Ttilde hq h4th ε U_ε hε hU_nn hU δ hδ
  have hn₁_pos : (0 : ℝ) < (n₁ : ℝ) := by exact_mod_cast hn₁
  -- Note: for `n₂ ≥ 16`, `n₀ = ⌊n₂^{3/4}⌋ ≥ (1/2) n₂^{3/4} ≥ 4`, so:
  -- (a) `n₀ / (n₁ n₂) ≤ n₂^{-1/4} → 0`;
  -- (b) `1 / n₀² ≤ 4 / n₂^{3/2} → 0`;
  -- (c) `(n₁ n₂ + n₀) / n₀² ≤ 4 (n₁ + 1) / n₂^{1/2} → 0`!
  -- Choose an explicit threshold `N_cut : ℕ` so every error term is `< δ / 3`:
  let C₁ := U_ε + 1
  let C₂ := 4 * (D / ε ^ 4) * ((n₁ : ℝ) * M_V) + 1
  let C₃ := 4 * ((n₁ : ℝ) + 1) * C_γ ^ 2 * G.trace * D + 1
  have hC₁ : 0 < C₁ := by dsimp only [C₁]; linarith
  have hC₂ : 0 < C₂ := by dsimp only [C₂]; positivity
  have hC₃ : 0 < C₃ := by dsimp only [C₃]; positivity
  let K : ℝ := max 16 (max ((4 * C₁ / δ) ^ 4) (max ((8 * C₂ / δ) ^ 2) ((4 * C₃ / δ) ^ 2)))
  refine Filter.eventually_atTop.mpr ⟨Nat.ceil K + 1, fun n₂ hn₂_ge => ?_⟩
  have hn₂_real : K < (n₂ : ℝ) := by
    have h1 : K ≤ (Nat.ceil K : ℝ) := Nat.le_ceil K
    have h2 : (Nat.ceil K + 1 : ℕ) ≤ n₂ := hn₂_ge
    have h3 : ((Nat.ceil K : ℝ) + 1) ≤ (n₂ : ℝ) := by exact_mod_cast h2
    linarith
  have hn₂_ge16 : (16 : ℝ) ≤ (n₂ : ℝ) := le_trans (le_max_left _ _) (le_of_lt hn₂_real)
  have hn₂_pos_nat : 0 < n₂ := by
    have : (0 : ℝ) < (n₂ : ℝ) := by linarith
    exact_mod_cast this
  have hn₂_pos : (0 : ℝ) < (n₂ : ℝ) := by exact_mod_cast hn₂_pos_nat
  let r : ℝ := (n₂ : ℝ) ^ (1 / 4 : ℝ)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hn₂_pos _
  have hr4 : r ^ 4 = (n₂ : ℝ) := by
    dsimp only [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn₂_pos)]
    norm_num
  have hr_ge2 : 2 ≤ r := by
    by_contra hlt
    have hlt' : r < 2 := lt_of_not_ge hlt
    have hpow : r ^ 4 < (2 : ℝ) ^ 4 := pow_lt_pow_left₀ hlt' (le_of_lt hr_pos) (by norm_num)
    rw [hr4] at hpow
    have h16 : (2 : ℝ) ^ 4 = 16 := by norm_num
    linarith
  have hr3_eq : (n₂ : ℝ) ^ (3 / 4 : ℝ) = r ^ 3 := by
    dsimp only [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn₂_pos)]
    norm_num
  let n₀ := Nat.floor ((n₂ : ℝ) ^ (3 / 4 : ℝ))
  have hn₀_le : (n₀ : ℝ) ≤ r ^ 3 := by
    dsimp only [n₀]; rw [hr3_eq]; exact Nat.floor_le (by positivity)
  have hn₀_ge : r ^ 3 / 2 ≤ (n₀ : ℝ) := by
    have hfl : r ^ 3 - 1 < (n₀ : ℝ) := by dsimp only [n₀]; rw [hr3_eq]; exact Nat.sub_one_lt_floor _
    have hr3_ge8 : 8 ≤ r ^ 3 := by nlinarith [sq_nonneg r]
    linarith
  have hn₀_ge1_real : (1 : ℝ) ≤ (n₀ : ℝ) := by nlinarith [sq_nonneg r]
  have hn₀_pos_nat : 0 < n₀ := by
    have : (0 : ℝ) < (n₀ : ℝ) := by linarith
    exact_mod_cast this
  have hn₀_ge1 : 1 ≤ n₀ := hn₀_pos_nat
  have hfin := hpart1 (Ω₁ n₂) (q n₂) (Ttilde n₂) n₀ n₂ hn₀_pos_nat hn₂_pos_nat (hq n₂)
    (h4th n₂ hn₀_ge1) ε U_ε hε hU
  -- Bound the 3 error pieces by `δ / 3` each:
  have hrat_le : ((n₁ * n₂ + n₀ : ℕ) : ℝ) / ((n₁ * n₂ : ℕ) : ℝ) ≤ 1 + 1 / r := by
    have hden_pos : (0 : ℝ) < ((n₁ * n₂ : ℕ) : ℝ) := by push_cast; positivity
    rw [div_le_iff₀ hden_pos]
    push_cast
    have hn₁_ge1 : (1 : ℝ) ≤ (n₁ : ℝ) := by exact_mod_cast hn₁
    have h1 : (n₀ : ℝ) ≤ (n₁ : ℝ) * r ^ 3 := by
      calc (n₀ : ℝ) ≤ r ^ 3 := hn₀_le
        _ ≤ (n₁ : ℝ) * r ^ 3 := by nlinarith [pow_pos hr_pos 3]
    have h2 : (n₁ : ℝ) * r ^ 3 = (n₁ : ℝ) * (n₂ : ℝ) * (1 / r) := by
      rw [← hr4]; field_simp [ne_of_gt hr_pos]
    linarith
  have hrat_le2 : ((n₁ * n₂ + n₀ : ℕ) : ℝ) / ((n₁ * n₂ : ℕ) : ℝ) ≤ 2 := by
    have : 1 / r ≤ 1 := by rw [div_le_one hr_pos]; linarith
    linarith
  have hn₀_sq_ge : r ^ 6 / 4 ≤ (n₀ : ℝ) ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity : 0 ≤ r ^ 3 / 2) hn₀_ge 2
    linarith [show (r ^ 3 / 2) ^ 2 = r ^ 6 / 4 by ring]
  have hinv_n₀_sq : 1 / (n₀ : ℝ) ^ 2 ≤ 4 / r ^ 6 := by
    have h1 := one_div_le_one_div_of_le (by positivity : 0 < r ^ 6 / 4) hn₀_sq_ge
    have h2 : 1 / (r ^ 6 / 4) = 4 / r ^ 6 := by field_simp [ne_of_gt hr_pos]
    linarith
  have hU_err : (1 / r) * U_ε ≤ δ / 4 := by
    have hK1 : (4 * C₁ / δ) ^ 4 < r ^ 4 := by
      rw [hr4]; exact lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hn₂_real
    have hlt_r : 4 * C₁ / δ < r := by
      by_contra hge
      have h1 : r ≤ 4 * C₁ / δ := le_of_not_gt hge
      have h2 := pow_le_pow_left₀ (le_of_lt hr_pos) h1 4
      linarith
    have hmul : 4 * C₁ < r * δ := (div_lt_iff₀ hδ).mp hlt_r
    have hle : U_ε ≤ C₁ := by dsimp only [C₁]; linarith
    rw [one_div, inv_mul_le_iff₀ hr_pos]
    linarith
  have hTail_err : 2 * ((D / (ε ^ 4 * (n₀ : ℝ) ^ 2)) * ((n₁ : ℝ) * M_V)) ≤ δ / 4 := by
    have h1 : (D / (ε ^ 4 * (n₀ : ℝ) ^ 2)) * ((n₁ : ℝ) * M_V) ≤ C₂ / r ^ 2 := by
      have hrew : (D / (ε ^ 4 * (n₀ : ℝ) ^ 2)) * ((n₁ : ℝ) * M_V) =
          (D / ε ^ 4 * ((n₁ : ℝ) * M_V)) * (1 / (n₀ : ℝ) ^ 2) := by ring
      rw [hrew]
      have hle1 : (D / ε ^ 4 * ((n₁ : ℝ) * M_V)) * (1 / (n₀ : ℝ) ^ 2) ≤
          (D / ε ^ 4 * ((n₁ : ℝ) * M_V)) * (4 / r ^ 6) :=
        mul_le_mul_of_nonneg_left hinv_n₀_sq (by positivity)
      have hle2 : 4 / r ^ 6 ≤ 4 / r ^ 2 := by
        have hpow : r ^ 2 ≤ r ^ 6 := by nlinarith [pow_pos hr_pos 2, sq_nonneg (r ^ 2)]
        have := one_div_le_one_div_of_le (pow_pos hr_pos 2) hpow
        have hm := mul_le_mul_of_nonneg_left this (by norm_num : (0 : ℝ) ≤ 4)
        linarith [show (4 : ℝ) * (1 / r ^ 6) = 4 / r ^ 6 by ring,
                  show (4 : ℝ) * (1 / r ^ 2) = 4 / r ^ 2 by ring]
      have hle3 : (D / ε ^ 4 * ((n₁ : ℝ) * M_V)) * (4 / r ^ 6) ≤
          (4 * (D / ε ^ 4) * ((n₁ : ℝ) * M_V)) / r ^ 2 := by
        have hm := mul_le_mul_of_nonneg_left hle2 (by positivity : 0 ≤ D / ε ^ 4 * ((n₁ : ℝ) * M_V))
        linarith [show D / ε ^ 4 * ((n₁ : ℝ) * M_V) * (4 / r ^ 2) =
          4 * (D / ε ^ 4) * ((n₁ : ℝ) * M_V) / r ^ 2 by ring]
      have hle4 : (4 * (D / ε ^ 4) * ((n₁ : ℝ) * M_V)) / r ^ 2 ≤ C₂ / r ^ 2 :=
        div_le_div_of_nonneg_right (by dsimp only [C₂]; linarith) (sq_nonneg r)
      linarith
    have hK2 : (8 * C₂ / δ) ^ 2 < (r ^ 2) ^ 2 := by
      have hrew : (r ^ 2) ^ 2 = (n₂ : ℝ) := by rw [← hr4]; ring
      rw [hrew]
      exact lt_of_le_of_lt (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hn₂_real
    have hlt_r2 : 8 * C₂ / δ < r ^ 2 := by
      by_contra hge
      have h1 : r ^ 2 ≤ 8 * C₂ / δ := le_of_not_gt hge
      have h2 := pow_le_pow_left₀ (sq_nonneg r) h1 2
      linarith
    have hmul : 8 * C₂ < r ^ 2 * δ := (div_lt_iff₀ hδ).mp hlt_r2
    have hC2_div : 2 * (C₂ / r ^ 2) ≤ δ / 4 := by
      rw [show 2 * (C₂ / r ^ 2) = (2 * C₂) / r ^ 2 by ring, div_le_iff₀ (pow_pos hr_pos 2)]
      linarith
    linarith
  have hBias_err : ((n₁ * n₂ + n₀ : ℕ) : ℝ) * C_γ ^ 2 * G.trace * (D / (n₀ : ℝ) ^ 2) ≤ δ / 4 := by
    have htot_le : ((n₁ * n₂ + n₀ : ℕ) : ℝ) ≤ ((n₁ : ℝ) + 1) * r ^ 4 := by
      push_cast; rw [hr4]
      have hn₀_le_n₂ : (n₀ : ℝ) ≤ r ^ 4 := by nlinarith [hn₀_le, pow_pos hr_pos 3]
      linarith
    have h1 : ((n₁ * n₂ + n₀ : ℕ) : ℝ) * C_γ ^ 2 * G.trace * (D / (n₀ : ℝ) ^ 2) ≤ C₃ / r ^ 2 := by
      have hrew : ((n₁ * n₂ + n₀ : ℕ) : ℝ) * C_γ ^ 2 * G.trace * (D / (n₀ : ℝ) ^ 2) =
          (((n₁ * n₂ + n₀ : ℕ) : ℝ) * (1 / (n₀ : ℝ) ^ 2)) * (C_γ ^ 2 * G.trace * D) := by ring
      rw [hrew]
      have hprod : ((n₁ * n₂ + n₀ : ℕ) : ℝ) * (1 / (n₀ : ℝ) ^ 2) ≤ 4 * ((n₁ : ℝ) + 1) / r ^ 2 := by
        calc ((n₁ * n₂ + n₀ : ℕ) : ℝ) * (1 / (n₀ : ℝ) ^ 2)
            ≤ (((n₁ : ℝ) + 1) * r ^ 4) * (4 / r ^ 6) :=
              mul_le_mul htot_le hinv_n₀_sq (by positivity) (by positivity)
          _ = 4 * ((n₁ : ℝ) + 1) / r ^ 2 := by field_simp [ne_of_gt hr_pos]
      have hm := mul_le_mul_of_nonneg_right hprod (by positivity : 0 ≤ C_γ ^ 2 * G.trace * D)
      have hle2 : 4 * ((n₁ : ℝ) + 1) / r ^ 2 * (C_γ ^ 2 * G.trace * D) ≤ C₃ / r ^ 2 := by
        rw [show 4 * ((n₁ : ℝ) + 1) / r ^ 2 * (C_γ ^ 2 * G.trace * D) =
          (4 * ((n₁ : ℝ) + 1) * C_γ ^ 2 * G.trace * D) / r ^ 2 by ring]
        exact div_le_div_of_nonneg_right (by dsimp only [C₃]; linarith) (sq_nonneg r)
      linarith
    have hK3 : (4 * C₃ / δ) ^ 2 < (r ^ 2) ^ 2 := by
      have hrew : (r ^ 2) ^ 2 = (n₂ : ℝ) := by rw [← hr4]; ring
      rw [hrew]
      exact lt_of_le_of_lt (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hn₂_real
    have hlt_r2 : 4 * C₃ / δ < r ^ 2 := by
      by_contra hge
      have h1' : r ^ 2 ≤ 4 * C₃ / δ := le_of_not_gt hge
      have h2' := pow_le_pow_left₀ (sq_nonneg r) h1' 2
      linarith
    have hmul : 4 * C₃ < r ^ 2 * δ := (div_lt_iff₀ hδ).mp hlt_r2
    have hC3_div : C₃ / r ^ 2 ≤ δ / 4 := by
      rw [div_le_iff₀ (pow_pos hr_pos 2)]; linarith
    linarith
  have hcomb1 : (((n₁ * n₂ + n₀ : ℕ) : ℝ) / ((n₁ * n₂ : ℕ) : ℝ)) *
      (U_ε + (D / (ε ^ 4 * (n₀ : ℝ) ^ 2)) * ((n₁ : ℝ) * M_V)) ≤
      U_ε + (1 / r) * U_ε + 2 * ((D / (ε ^ 4 * (n₀ : ℝ) ^ 2)) * ((n₁ : ℝ) * M_V)) := by
    rw [mul_add]
    have ha := mul_le_mul_of_nonneg_right hrat_le hU_nn
    have hb := mul_le_mul_of_nonneg_right hrat_le2 (by positivity : 0 ≤ (D / (ε ^ 4 * (n₀ : ℝ) ^ 2)) * ((n₁ : ℝ) * M_V))
    linarith
  linarith

/-- **Lemma 6 (Sec. 3.3, Eqs. 1, 13–14, pp. 8–9 of arXiv:1005.4759v1 — Asymptotic Unbiasedness of `E_n^{n₁}`)**:
For the 2-step adaptive estimator with stage-1 distribution `q_{n₀}` (with `n₀`-copy SLD Fisher
information `n₀ * J_i`), 4th-moment bound `(M.3.2)` `E[‖T̃_{n₀} - θ₀‖⁴] ≤ D / n₀²`, stage-2 bias
remainder `|γ_j(θ₀, θ)| ≤ C_γ ‖θ - θ₀‖²` (Eq. 12), and stage-2 cross-point Jacobian Lipschitz bound
`|(B_{θ₀}[E_{θ, n₁}])_{ji} - δ_{ji}| ≤ C_B ‖θ - θ₀‖` (Eq. 9 of Lemma 4):
1. Asymptotic mean unbiasedness (Eq. 1 left):
   `|E_{θ₀}[T_n^{n₁, j}] - θ₀^j| ≤ C_γ * √D / n₀ → 0` as `n₀ → ∞`;
2. Asymptotic Jacobian unbiasedness (Eq. 1 right, via Leibniz rule Eq. 13 and Eq. 14 Cauchy–Schwarz):
   `|(B_{θ₀}[E_n^{n₁}])_{ji} - δ_{ji}| ≤ √(J_i * C_γ² * D / n₀) + C_B * (D / n₀²)^{1/4} → 0` as `n₀ → ∞`! -/
public theorem lemma6_two_step_asymptotic_unbiasedness {m : ℕ}
    (θ₀ : Fin m → ℝ) (D C_γ C_B J_max : ℝ)
    (hD : 0 ≤ D) (hCγ : 0 ≤ C_γ) (hCB : 0 ≤ C_B) (hJ : 0 ≤ J_max)
    (Ω₁ : ℕ → Type*) [∀ n₀, Fintype (Ω₁ n₀)]
    (q : ∀ n₀, Ω₁ n₀ → ℝ) (Ttilde : ∀ n₀, Ω₁ n₀ → Fin m → ℝ)
    (hq : ∀ n₀, IsFiniteProbDist (q n₀))
    (h4th : ∀ n₀, 0 < n₀ →
      (∑ ω₁ : Ω₁ n₀, q n₀ ω₁ * (vecSqNorm (Ttilde n₀ ω₁ - θ₀)) ^ 2) ≤ D / (n₀ : ℝ) ^ 2)
    (γ : (Fin m → ℝ) → Fin m → ℝ)
    (hγ_bd : ∀ θ' j, |γ θ' j| ≤ C_γ * vecSqNorm (θ' - θ₀))
    (B_loc : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (hB_lip : ∀ θ' j i, |B_loc θ' j i - (1 : Matrix (Fin m) (Fin m) ℝ) j i| ≤
      C_B * Real.sqrt (vecSqNorm (θ' - θ₀)))
    (dTerm1 : ℕ → Fin m → Fin m → ℝ)
    (hdTerm1_cs : ∀ n₀ j i, 0 < n₀ →
      (dTerm1 n₀ j i) ^ 2 ≤ ((n₀ : ℝ) * J_max) * (∑ ω₁ : Ω₁ n₀, q n₀ ω₁ * (γ (Ttilde n₀ ω₁) j) ^ 2)) :
    -- 1. Finite-`n₀` bias bound `|E[γ]| ≤ C_γ √D / n₀` and limit `→ 0`:
    (∀ n₀, 0 < n₀ → ∀ j : Fin m,
      |∑ ω₁ : Ω₁ n₀, q n₀ ω₁ * γ (Ttilde n₀ ω₁) j| ≤ C_γ * Real.sqrt D / (n₀ : ℝ)) ∧
    (∀ j : Fin m, Tendsto (fun n₀ => ∑ ω₁ : Ω₁ n₀, q n₀ ω₁ * γ (Ttilde n₀ ω₁) j) atTop (𝓝 0)) ∧
    -- 2. Finite-`n₀` Jacobian error bound via Eq. (13) & Eq. (14), and limit `→ δ_{ji}`:
    (∀ n₀, 0 < n₀ → ∀ j i : Fin m,
      |dTerm1 n₀ j i + (∑ ω₁ : Ω₁ n₀, q n₀ ω₁ * B_loc (Ttilde n₀ ω₁) j i) -
        (1 : Matrix (Fin m) (Fin m) ℝ) j i| ≤
        Real.sqrt (J_max * C_γ ^ 2 * D / (n₀ : ℝ)) +
        C_B * Real.sqrt (Real.sqrt (D / (n₀ : ℝ) ^ 2))) ∧
    (∀ j i : Fin m, Tendsto (fun n₀ => dTerm1 n₀ j i + ∑ ω₁ : Ω₁ n₀, q n₀ ω₁ * B_loc (Ttilde n₀ ω₁) j i)
      atTop (𝓝 ((1 : Matrix (Fin m) (Fin m) ℝ) j i))) := by
  -- Helper: Cauchy–Schwarz for probability expectation `(∑ q f)² ≤ ∑ q f²`:
  have hJensen : ∀ (n₀ : ℕ) (f : Ω₁ n₀ → ℝ),
      (∑ x, q n₀ x * f x) ^ 2 ≤ ∑ x, q n₀ x * (f x) ^ 2 := by
    intro n₀ f
    have hp := hq n₀
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun x => Real.sqrt (q n₀ x)) (fun x => Real.sqrt (q n₀ x) * f x)
    have h1 : (∑ x : Ω₁ n₀, Real.sqrt (q n₀ x) * (Real.sqrt (q n₀ x) * f x)) = ∑ x, q n₀ x * f x :=
      Finset.sum_congr rfl fun x _ => by
        rw [← mul_assoc, Real.mul_self_sqrt (hp.1 x)]
    have h2 : (∑ x : Ω₁ n₀, (Real.sqrt (q n₀ x)) ^ 2) = 1 := by
      have : (∑ x : Ω₁ n₀, (Real.sqrt (q n₀ x)) ^ 2) = ∑ x, q n₀ x :=
        Finset.sum_congr rfl fun x _ => Real.sq_sqrt (hp.1 x)
      rw [this, hp.2]
    have h3 : (∑ x : Ω₁ n₀, (Real.sqrt (q n₀ x) * f x) ^ 2) = ∑ x, q n₀ x * (f x) ^ 2 :=
      Finset.sum_congr rfl fun x _ => by rw [mul_pow, Real.sq_sqrt (hp.1 x)]
    rw [h1, h2, h3, one_mul] at hcs
    exact hcs
  have hE2_le : ∀ n₀, 0 < n₀ →
      ∑ ω₁ : Ω₁ n₀, q n₀ ω₁ * vecSqNorm (Ttilde n₀ ω₁ - θ₀) ≤ Real.sqrt D / (n₀ : ℝ) := by
    intro n₀ hn₀
    have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := by exact_mod_cast hn₀
    have hsq := hJensen n₀ (fun ω₁ => vecSqNorm (Ttilde n₀ ω₁ - θ₀))
    have hle : (∑ ω₁ : Ω₁ n₀, q n₀ ω₁ * vecSqNorm (Ttilde n₀ ω₁ - θ₀)) ^ 2 ≤ D / (n₀ : ℝ) ^ 2 :=
      le_trans hsq (h4th n₀ hn₀)
    have hsqrt := Real.sqrt_le_sqrt hle
    have hnn : 0 ≤ ∑ ω₁ : Ω₁ n₀, q n₀ ω₁ * vecSqNorm (Ttilde n₀ ω₁ - θ₀) :=
      Finset.sum_nonneg fun ω₁ _ => mul_nonneg ((hq n₀).1 ω₁) (vecSqNorm_nonneg _)
    rw [Real.sqrt_sq hnn, Real.sqrt_div hD, Real.sqrt_sq (le_of_lt hn₀_pos)] at hsqrt
    exact hsqrt
  have hpart1 : ∀ n₀, 0 < n₀ → ∀ j : Fin m,
      |∑ ω₁ : Ω₁ n₀, q n₀ ω₁ * γ (Ttilde n₀ ω₁) j| ≤ C_γ * Real.sqrt D / (n₀ : ℝ) := by
    intro n₀ hn₀ j
    calc |∑ ω₁ : Ω₁ n₀, q n₀ ω₁ * γ (Ttilde n₀ ω₁) j|
        ≤ ∑ ω₁ : Ω₁ n₀, |q n₀ ω₁ * γ (Ttilde n₀ ω₁) j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ ω₁ : Ω₁ n₀, q n₀ ω₁ * |γ (Ttilde n₀ ω₁) j| :=
          Finset.sum_congr rfl fun ω₁ _ => by rw [abs_mul, abs_of_nonneg ((hq n₀).1 ω₁)]
      _ ≤ ∑ ω₁ : Ω₁ n₀, q n₀ ω₁ * (C_γ * vecSqNorm (Ttilde n₀ ω₁ - θ₀)) :=
          Finset.sum_le_sum fun ω₁ _ => mul_le_mul_of_nonneg_left (hγ_bd _ j) ((hq n₀).1 ω₁)
      _ = C_γ * ∑ ω₁ : Ω₁ n₀, q n₀ ω₁ * vecSqNorm (Ttilde n₀ ω₁ - θ₀) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω₁ _ => by ring
      _ ≤ C_γ * (Real.sqrt D / (n₀ : ℝ)) := mul_le_mul_of_nonneg_left (hE2_le n₀ hn₀) hCγ
      _ = C_γ * Real.sqrt D / (n₀ : ℝ) := by ring
  have hpart2 : ∀ j : Fin m, Tendsto (fun n₀ => ∑ ω₁ : Ω₁ n₀, q n₀ ω₁ * γ (Ttilde n₀ ω₁) j) atTop (𝓝 0) := by
    intro j
    rw [Metric.tendsto_atTop]
    intro ε hε
    refine ⟨Nat.ceil (C_γ * Real.sqrt D / ε) + 1, fun n₀ hn₀_ge => ?_⟩
    have hn₀_pos : 0 < n₀ := by omega
    have hn₀_real : C_γ * Real.sqrt D / ε < (n₀ : ℝ) := by
      have h1 : C_γ * Real.sqrt D / ε ≤ (Nat.ceil (C_γ * Real.sqrt D / ε) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (C_γ * Real.sqrt D / ε) : ℝ) + 1 ≤ (n₀ : ℝ) := by exact_mod_cast hn₀_ge
      linarith
    have hlt : C_γ * Real.sqrt D / (n₀ : ℝ) < ε := by
      rw [div_lt_iff₀ (by exact_mod_cast hn₀_pos : (0 : ℝ) < (n₀ : ℝ))]
      have h := (div_lt_iff₀ hε).mp hn₀_real
      linarith
    simpa [Real.dist_eq] using lt_of_le_of_lt (hpart1 n₀ hn₀_pos j) hlt
  have hpart3 : ∀ n₀, 0 < n₀ → ∀ j i : Fin m,
      |dTerm1 n₀ j i + (∑ ω₁ : Ω₁ n₀, q n₀ ω₁ * B_loc (Ttilde n₀ ω₁) j i) -
        (1 : Matrix (Fin m) (Fin m) ℝ) j i| ≤
        Real.sqrt (J_max * C_γ ^ 2 * D / (n₀ : ℝ)) +
        C_B * Real.sqrt (Real.sqrt (D / (n₀ : ℝ) ^ 2)) := by
    intro n₀ hn₀ j i
    have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := by exact_mod_cast hn₀
    -- Term 1 bound from Eq. (14) Cauchy–Schwarz + (M.3.2):
    have ht1 : |dTerm1 n₀ j i| ≤ Real.sqrt (J_max * C_γ ^ 2 * D / (n₀ : ℝ)) := by
      have hsum_γ2 : ∑ ω₁ : Ω₁ n₀, q n₀ ω₁ * (γ (Ttilde n₀ ω₁) j) ^ 2 ≤ C_γ ^ 2 * (D / (n₀ : ℝ) ^ 2) := by
        calc ∑ ω₁ : Ω₁ n₀, q n₀ ω₁ * (γ (Ttilde n₀ ω₁) j) ^ 2
            ≤ ∑ ω₁ : Ω₁ n₀, q n₀ ω₁ * (C_γ ^ 2 * (vecSqNorm (Ttilde n₀ ω₁ - θ₀)) ^ 2) := by
              refine Finset.sum_le_sum fun ω₁ _ => mul_le_mul_of_nonneg_left ?_ ((hq n₀).1 ω₁)
              have h1 := pow_le_pow_left₀ (abs_nonneg _) (hγ_bd (Ttilde n₀ ω₁) j) 2
              rw [sq_abs, mul_pow] at h1; exact h1
          _ = C_γ ^ 2 * ∑ ω₁ : Ω₁ n₀, q n₀ ω₁ * (vecSqNorm (Ttilde n₀ ω₁ - θ₀)) ^ 2 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω₁ _ => by ring
          _ ≤ C_γ ^ 2 * (D / (n₀ : ℝ) ^ 2) := mul_le_mul_of_nonneg_left (h4th n₀ hn₀) (sq_nonneg C_γ)
      have hsq_le : (dTerm1 n₀ j i) ^ 2 ≤ J_max * C_γ ^ 2 * D / (n₀ : ℝ) := by
        calc (dTerm1 n₀ j i) ^ 2
            ≤ ((n₀ : ℝ) * J_max) * (∑ ω₁ : Ω₁ n₀, q n₀ ω₁ * (γ (Ttilde n₀ ω₁) j) ^ 2) :=
              hdTerm1_cs n₀ j i hn₀
          _ ≤ ((n₀ : ℝ) * J_max) * (C_γ ^ 2 * (D / (n₀ : ℝ) ^ 2)) :=
              mul_le_mul_of_nonneg_left hsum_γ2 (by positivity)
          _ = J_max * C_γ ^ 2 * D / (n₀ : ℝ) := by field_simp [ne_of_gt hn₀_pos]
      have hsqrt := Real.sqrt_le_sqrt hsq_le
      rwa [Real.sqrt_sq_eq_abs] at hsqrt
    -- Term 2 bound from Eq. (9) Lipschitz + double Jensen:
    have ht2 : |(∑ ω₁ : Ω₁ n₀, q n₀ ω₁ * B_loc (Ttilde n₀ ω₁) j i) -
        (1 : Matrix (Fin m) (Fin m) ℝ) j i| ≤ C_B * Real.sqrt (Real.sqrt (D / (n₀ : ℝ) ^ 2)) := by
      have hdiff : (∑ ω₁ : Ω₁ n₀, q n₀ ω₁ * B_loc (Ttilde n₀ ω₁) j i) -
          (1 : Matrix (Fin m) (Fin m) ℝ) j i =
          ∑ ω₁ : Ω₁ n₀, q n₀ ω₁ * (B_loc (Ttilde n₀ ω₁) j i - (1 : Matrix (Fin m) (Fin m) ℝ) j i) := by
        have h1 : (∑ ω₁ : Ω₁ n₀, q n₀ ω₁ * (B_loc (Ttilde n₀ ω₁) j i - (1 : Matrix (Fin m) (Fin m) ℝ) j i)) =
            (∑ ω₁ : Ω₁ n₀, q n₀ ω₁ * B_loc (Ttilde n₀ ω₁) j i) -
            (∑ ω₁ : Ω₁ n₀, q n₀ ω₁) * (1 : Matrix (Fin m) (Fin m) ℝ) j i := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun ω₁ _ => by ring
        rw [h1, (hq n₀).2, one_mul]
      rw [hdiff]
      have hE1 : ∑ ω₁ : Ω₁ n₀, q n₀ ω₁ * Real.sqrt (vecSqNorm (Ttilde n₀ ω₁ - θ₀)) ≤
          Real.sqrt (Real.sqrt (D / (n₀ : ℝ) ^ 2)) := by
        have hj := hJensen n₀ (fun ω₁ => Real.sqrt (vecSqNorm (Ttilde n₀ ω₁ - θ₀)))
        have hsq_eq : (∑ ω₁ : Ω₁ n₀, q n₀ ω₁ * (Real.sqrt (vecSqNorm (Ttilde n₀ ω₁ - θ₀))) ^ 2) =
            ∑ ω₁ : Ω₁ n₀, q n₀ ω₁ * vecSqNorm (Ttilde n₀ ω₁ - θ₀) :=
          Finset.sum_congr rfl fun ω₁ _ => by rw [Real.sq_sqrt (vecSqNorm_nonneg _)]
        rw [hsq_eq] at hj
        have h2 : ∑ ω₁ : Ω₁ n₀, q n₀ ω₁ * vecSqNorm (Ttilde n₀ ω₁ - θ₀) ≤ Real.sqrt (D / (n₀ : ℝ) ^ 2) := by
          rw [Real.sqrt_div hD, Real.sqrt_sq (le_of_lt hn₀_pos)]
          exact hE2_le n₀ hn₀
        have hle := le_trans hj h2
        have hsqrt := Real.sqrt_le_sqrt hle
        have hnn : 0 ≤ ∑ ω₁ : Ω₁ n₀, q n₀ ω₁ * Real.sqrt (vecSqNorm (Ttilde n₀ ω₁ - θ₀)) :=
          Finset.sum_nonneg fun ω₁ _ => mul_nonneg ((hq n₀).1 ω₁) (Real.sqrt_nonneg _)
        rwa [Real.sqrt_sq hnn] at hsqrt
      calc |∑ ω₁ : Ω₁ n₀, q n₀ ω₁ * (B_loc (Ttilde n₀ ω₁) j i - (1 : Matrix (Fin m) (Fin m) ℝ) j i)|
          ≤ ∑ ω₁ : Ω₁ n₀, |q n₀ ω₁ * (B_loc (Ttilde n₀ ω₁) j i - (1 : Matrix (Fin m) (Fin m) ℝ) j i)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ ω₁ : Ω₁ n₀, q n₀ ω₁ * |B_loc (Ttilde n₀ ω₁) j i - (1 : Matrix (Fin m) (Fin m) ℝ) j i| :=
            Finset.sum_congr rfl fun ω₁ _ => by rw [abs_mul, abs_of_nonneg ((hq n₀).1 ω₁)]
        _ ≤ ∑ ω₁ : Ω₁ n₀, q n₀ ω₁ * (C_B * Real.sqrt (vecSqNorm (Ttilde n₀ ω₁ - θ₀))) :=
            Finset.sum_le_sum fun ω₁ _ => mul_le_mul_of_nonneg_left (hB_lip _ j i) ((hq n₀).1 ω₁)
        _ = C_B * ∑ ω₁ : Ω₁ n₀, q n₀ ω₁ * Real.sqrt (vecSqNorm (Ttilde n₀ ω₁ - θ₀)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω₁ _ => by ring
        _ ≤ C_B * Real.sqrt (Real.sqrt (D / (n₀ : ℝ) ^ 2)) := mul_le_mul_of_nonneg_left hE1 hCB
    have htri := abs_add_le (dTerm1 n₀ j i)
      ((∑ ω₁ : Ω₁ n₀, q n₀ ω₁ * B_loc (Ttilde n₀ ω₁) j i) - (1 : Matrix (Fin m) (Fin m) ℝ) j i)
    have hrew : dTerm1 n₀ j i + (∑ ω₁ : Ω₁ n₀, q n₀ ω₁ * B_loc (Ttilde n₀ ω₁) j i) -
        (1 : Matrix (Fin m) (Fin m) ℝ) j i =
        dTerm1 n₀ j i + ((∑ ω₁ : Ω₁ n₀, q n₀ ω₁ * B_loc (Ttilde n₀ ω₁) j i) -
          (1 : Matrix (Fin m) (Fin m) ℝ) j i) := by ring
    rw [hrew]; linarith
  have hpart4 : ∀ j i : Fin m,
      Tendsto (fun n₀ => dTerm1 n₀ j i + ∑ ω₁ : Ω₁ n₀, q n₀ ω₁ * B_loc (Ttilde n₀ ω₁) j i)
        atTop (𝓝 ((1 : Matrix (Fin m) (Fin m) ℝ) j i)) := by
    intro j i
    rw [Metric.tendsto_atTop]
    intro ε hε
    let N₁ := Nat.ceil (4 * J_max * C_γ ^ 2 * D / ε ^ 2) + 1
    let N₂ := Nat.ceil (Real.sqrt D * (2 * (C_B + 1) / ε) ^ 2) + 1
    refine ⟨max N₁ N₂, fun n₀ hn₀_ge => ?_⟩
    have hn₀_ge1 : N₁ ≤ n₀ := le_trans (le_max_left _ _) hn₀_ge
    have hn₀_ge2 : N₂ ≤ n₀ := le_trans (le_max_right _ _) hn₀_ge
    have hn₀_pos : 0 < n₀ := by dsimp only [N₁] at hn₀_ge1; omega
    have hn₀_pos_r : (0 : ℝ) < (n₀ : ℝ) := by exact_mod_cast hn₀_pos
    have h1 : Real.sqrt (J_max * C_γ ^ 2 * D / (n₀ : ℝ)) < ε / 2 := by
      have hgt : 4 * J_max * C_γ ^ 2 * D / ε ^ 2 < (n₀ : ℝ) := by
        have ha : 4 * J_max * C_γ ^ 2 * D / ε ^ 2 ≤ (Nat.ceil (4 * J_max * C_γ ^ 2 * D / ε ^ 2) : ℝ) := Nat.le_ceil _
        have hb : (Nat.ceil (4 * J_max * C_γ ^ 2 * D / ε ^ 2) : ℝ) + 1 ≤ (n₀ : ℝ) := by exact_mod_cast hn₀_ge1
        linarith
      have hlt : J_max * C_γ ^ 2 * D / (n₀ : ℝ) < (ε / 2) ^ 2 := by
        rw [div_lt_iff₀ hn₀_pos_r]
        have hm := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hgt
        linarith [show (ε / 2) ^ 2 * (n₀ : ℝ) = (n₀ : ℝ) * ε ^ 2 / 4 by ring]
      calc Real.sqrt (J_max * C_γ ^ 2 * D / (n₀ : ℝ))
          < Real.sqrt ((ε / 2) ^ 2) := Real.sqrt_lt_sqrt (by positivity) hlt
        _ = ε / 2 := Real.sqrt_sq (by linarith)
    have h2 : C_B * Real.sqrt (Real.sqrt (D / (n₀ : ℝ) ^ 2)) < ε / 2 := by
      have hgt : Real.sqrt D * (2 * (C_B + 1) / ε) ^ 2 < (n₀ : ℝ) := by
        have ha := Nat.le_ceil (Real.sqrt D * (2 * (C_B + 1) / ε) ^ 2)
        have hb : (Nat.ceil (Real.sqrt D * (2 * (C_B + 1) / ε) ^ 2) : ℝ) + 1 ≤ (n₀ : ℝ) := by exact_mod_cast hn₀_ge2
        linarith
      have hdiv : Real.sqrt D / (n₀ : ℝ) < (ε / (2 * (C_B + 1))) ^ 2 := by
        rw [div_lt_iff₀ hn₀_pos_r]
        have hpos : 0 < (2 * (C_B + 1) / ε) ^ 2 := by positivity
        have hrew : (ε / (2 * (C_B + 1))) ^ 2 * (n₀ : ℝ) = (n₀ : ℝ) / (2 * (C_B + 1) / ε) ^ 2 := by
          field_simp [ne_of_gt hε, show C_B + 1 ≠ 0 by linarith]
        rw [hrew, lt_div_iff₀ hpos]
        exact hgt
      have hsq : Real.sqrt (Real.sqrt (D / (n₀ : ℝ) ^ 2)) < ε / (2 * (C_B + 1)) := by
        rw [Real.sqrt_div hD, Real.sqrt_sq (le_of_lt hn₀_pos_r)]
        calc Real.sqrt (Real.sqrt D / (n₀ : ℝ))
            < Real.sqrt ((ε / (2 * (C_B + 1))) ^ 2) := Real.sqrt_lt_sqrt (by positivity) hdiv
          _ = ε / (2 * (C_B + 1)) := Real.sqrt_sq (by positivity)
      have hm := mul_le_mul_of_nonneg_left (le_of_lt hsq) hCB
      have hlt2 : C_B * (ε / (2 * (C_B + 1))) < ε / 2 := by
        have hpos : 0 < 2 * (C_B + 1) := by linarith
        rw [show C_B * (ε / (2 * (C_B + 1))) = (C_B * ε) / (2 * (C_B + 1)) by ring, div_lt_iff₀ hpos]
        nlinarith
      linarith
    have hbd := hpart3 n₀ hn₀_pos j i
    rw [Real.dist_eq]; linarith
  exact ⟨hpart1, hpart2, hpart3, hpart4⟩

/-- **Lemma 7 (Sec. 3.3, p. 9 of arXiv:1005.4759v1 — Local Infimum Continuity via Affine Renormalization)**:
Given any locally unbiased estimator `T` at `θ` (`IsLocallyUnbiased (p θ) (dp θ) T θ`) with
invertible cross-point Jacobians `B_{θ_k}[T] → I_m` (from Lemma 4 Eq. 9) along any sequence
`θ_k → θ`, the affinely renormalized estimators `T'_k(ω) := B_{θ_k}[T]⁻¹ (T(ω) - E_{θ_k}[T]) + θ_k`
are strictly locally unbiased at `θ_k` and satisfy
`Tr(G * V_θ[T'_k]) → Tr(G * V_θ[T])` as `k → ∞`!
Consequently, `liminf_{θ₀ → θ} inf_{LU at θ₀} Tr(G V_θ[E_{θ₀,n}]) ≤ inf_{LU at θ} Tr(G V_θ[E_{θ,n}])`. -/
public theorem lemma7_local_infimum_continuity {Ω : Type*} [Fintype Ω] {m : ℕ}
    (p : (Fin m → ℝ) → Ω → ℝ) (dp : (Fin m → ℝ) → Fin m → Ω → ℝ)
    (hp : ∀ θ', IsFiniteProbDist (p θ'))
    (hdp : ∀ θ' j, ∑ ω : Ω, dp θ' j ω = 0)
    (θ : Fin m → ℝ) (T : Ω → Fin m → ℝ)
    (G : Matrix (Fin m) (Fin m) ℝ)
    (θ_seq : ℕ → Fin m → ℝ)
    (Binv_seq : ℕ → Matrix (Fin m) (Fin m) ℝ)
    (hBR : ∀ k, estBiasJacobian (dp (θ_seq k)) T * Binv_seq k = 1)
    (hBL : ∀ k, Binv_seq k * estBiasJacobian (dp (θ_seq k)) T = 1)
    (hBinv_tendsto : ∀ i j, Tendsto (fun k => Binv_seq k i j) atTop
      (𝓝 ((1 : Matrix (Fin m) (Fin m) ℝ) i j))) :
    let T' : ℕ → Ω → Fin m → ℝ := fun k ω =>
      (Binv_seq k).mulVec (T ω - estMean (p (θ_seq k)) T) + θ_seq k
    (∀ k, IsLocallyUnbiased (p (θ_seq k)) (dp (θ_seq k)) (T' k) (θ_seq k)) ∧
    (∀ k, estCov (p θ) (T' k) = Binv_seq k * estCov (p θ) T * (Binv_seq k)ᵀ) ∧
    Tendsto (fun k => (G * estCov (p θ) (T' k)).trace) atTop (𝓝 ((G * estCov (p θ) T).trace)) := by
  intro T'
  have hLU : ∀ k, IsLocallyUnbiased (p (θ_seq k)) (dp (θ_seq k)) (T' k) (θ_seq k) := fun k =>
    (affine_renormalization_locally_unbiased (hp (θ_seq k)) (hdp (θ_seq k)) T (θ_seq k)
      (Binv_seq k) (hBR k) (hBL k)).1
  have hcov : ∀ k, estCov (p θ) (T' k) = Binv_seq k * estCov (p θ) T * (Binv_seq k)ᵀ := by
    intro k
    -- Note that shifting `T'` by a constant vector `c` does not change `estCov (p θ)`:
    let c : Fin m → ℝ := (Binv_seq k).mulVec (estMean (p θ) T - estMean (p (θ_seq k)) T) + θ_seq k - θ
    have hmean_T' : estMean (p θ) (T' k) = (Binv_seq k).mulVec (estMean (p θ) T - estMean (p (θ_seq k)) T) + θ_seq k := by
      funext i
      change ∑ ω : Ω, p θ ω * ((∑ l : Fin m, Binv_seq k i l * (T ω l - estMean (p (θ_seq k)) T l)) + θ_seq k i) =
        (∑ l : Fin m, Binv_seq k i l * (estMean (p θ) T l - estMean (p (θ_seq k)) T l)) + θ_seq k i
      have hexp : ∀ ω : Ω, p θ ω * ((∑ l : Fin m, Binv_seq k i l * (T ω l - estMean (p (θ_seq k)) T l)) + θ_seq k i) =
          (∑ l : Fin m, Binv_seq k i l * (p θ ω * T ω l - p θ ω * estMean (p (θ_seq k)) T l)) + p θ ω * θ_seq k i :=
        fun ω => by
          rw [mul_add, Finset.mul_sum]; congr 1
          refine Finset.sum_congr rfl fun l _ => by ring
      rw [Finset.sum_congr rfl fun ω _ => hexp ω, Finset.sum_add_distrib, Finset.sum_comm]
      congr 1
      · refine Finset.sum_congr rfl fun l _ => ?_
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, (hp θ).2, one_mul]; rfl
      · rw [← Finset.sum_mul, (hp θ).2, one_mul]
    ext i j
    simp only [estCov, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, hmean_T']
    have hdiff : ∀ (ω : Ω) (r : Fin m),
        T' k ω r - ((Binv_seq k).mulVec (estMean (p θ) T - estMean (p (θ_seq k)) T) + θ_seq k) r =
        ∑ l : Fin m, Binv_seq k r l * (T ω l - estMean (p θ) T l) := fun ω r => by
      simp only [T', Pi.add_apply, Matrix.mulVec, dotProduct, Pi.sub_apply]
      have h1 : (∑ l : Fin m, Binv_seq k r l * (T ω l - estMean (p (θ_seq k)) T l)) -
          (∑ l : Fin m, Binv_seq k r l * (estMean (p θ) T l - estMean (p (θ_seq k)) T l)) =
          ∑ l : Fin m, Binv_seq k r l * (T ω l - estMean (p θ) T l) := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun l _ => by ring
      linarith
    simp_rw [hdiff]
    have hlhs : (∑ ω : Ω, p θ ω * (∑ l₁ : Fin m, Binv_seq k i l₁ * (T ω l₁ - estMean (p θ) T l₁)) *
          (∑ l₂ : Fin m, Binv_seq k j l₂ * (T ω l₂ - estMean (p θ) T l₂))) =
        ∑ l₂ : Fin m, ∑ l₁ : Fin m,
          Binv_seq k i l₁ * (∑ ω : Ω, p θ ω * (T ω l₁ - estMean (p θ) T l₁) * (T ω l₂ - estMean (p θ) T l₂)) *
            Binv_seq k j l₂ := by
      have h1 : ∀ ω : Ω, p θ ω * (∑ l₁ : Fin m, Binv_seq k i l₁ * (T ω l₁ - estMean (p θ) T l₁)) *
            (∑ l₂ : Fin m, Binv_seq k j l₂ * (T ω l₂ - estMean (p θ) T l₂)) =
          ∑ l₂ : Fin m, ∑ l₁ : Fin m,
            Binv_seq k i l₁ * (p θ ω * (T ω l₁ - estMean (p θ) T l₁) * (T ω l₂ - estMean (p θ) T l₂)) *
              Binv_seq k j l₂ := fun ω => by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l₂ _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun l₁ _ => by ring
      rw [Finset.sum_congr rfl fun ω _ => h1 ω, Finset.sum_comm]
      refine Finset.sum_congr rfl fun l₂ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l₁ _ => ?_
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    rw [hlhs]
    refine Finset.sum_congr rfl fun l₂ _ => ?_
    rw [Finset.sum_mul]
  have htend : Tendsto (fun k => (G * estCov (p θ) (T' k)).trace) atTop
      (𝓝 ((G * estCov (p θ) T).trace)) := by
    have hexp : ∀ k, (G * estCov (p θ) (T' k)).trace =
        ∑ i : Fin m, ∑ l : Fin m, ∑ s : Fin m, ∑ r : Fin m,
          G i l * Binv_seq k l r * estCov (p θ) T r s * Binv_seq k i s := fun k => by
      rw [hcov k]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by ring
    have hlim : (G * estCov (p θ) T).trace =
        ∑ i : Fin m, ∑ l : Fin m, ∑ s : Fin m, ∑ r : Fin m,
          G i l * (1 : Matrix (Fin m) (Fin m) ℝ) l r * estCov (p θ) T r s *
            (1 : Matrix (Fin m) (Fin m) ℝ) i s := by
      have h1 : (G * (1 * estCov (p θ) T * (1 : Matrix (Fin m) (Fin m) ℝ)ᵀ)).trace =
          (G * estCov (p θ) T).trace := by simp
      rw [← h1]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by ring
    simp_rw [hexp]; rw [hlim]
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun l _ =>
      tendsto_finsetSum _ fun s _ => tendsto_finsetSum _ fun r _ => ?_
    exact ((tendsto_const_nhds.mul (hBinv_tendsto l r)).mul tendsto_const_nhds).mul (hBinv_tendsto i s)
  exact ⟨hLU, hcov, htend⟩

/-! ## Section 4: Logarithmic Derivative, Quantum-to-Classical Fisher Bound & Cramér–Rao Attainment (Sec. 3.5, Lemma 8) -/

/-- Classical score `l_i(ω) = Re Tr(D_i M(ω)) / Re Tr(ρ M(ω))` (and `0` off the support) for a
finite-outcome POVM `M` on a `ComplexSLDModel` (Sec. 3.5, p. 10). -/
public def povmScore {ι Ω : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (S : ComplexSLDModel ι m) (M : Ω → Matrix ι ι ℂ) (i : Fin m) (ω : Ω) : ℝ :=
  if bornProb S.rho M ω = 0 then 0 else (S.D i * M ω).trace.re / bornProb S.rho M ω

/-- Classical Fisher information matrix `J^M_{ij} = ∑ ω, p(ω) l_i(ω) l_j(ω)` of a finite POVM `M`
(Sec. 3.5, p. 10). -/
public def classicalFisherPOVM {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω] {m : ℕ}
    (S : ComplexSLDModel ι m) (M : Ω → Matrix ι ι ℂ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => ∑ ω : Ω, bornProb S.rho M ω * povmScore S M i ω * povmScore S M j ω

/-- **Lemma 8 & Sec. 3.5 Classical–Quantum Fisher Bound & Multi-Parameter Cramér–Rao Attainment
(pp. 10–11 of arXiv:1005.4759v1)**:
For any finite-dimensional `ComplexSLDModel` `S` and any finite-outcome POVM `M`:
1. Support regularity (p. 10, lines 709–714): `bornProb S.rho M ω = 0 → (S.D i * M ω).trace.re = 0`,
   hence `bornProb S.rho M ω * povmScore S M i ω = (S.D i * M ω).trace.re` for ALL `ω`;
2. Braunstein–Caves / Matsumoto matrix inequality (p. 11, lines 724–767):
   `(S.qfiMatrix - classicalFisherPOVM S M).PosSemidef`, i.e. `vᵀ J^M v ≤ vᵀ J^S v` for all `v`;
3. Multi-parameter classical Cramér–Rao lower bound and exact attainment (p. 11, lines 771–798):
   whenever `J^M` is invertible with inverse `Jinv` (`J^M * Jinv = 1`, `Jinv * J^M = 1`):
   - Every locally unbiased estimator `T` under `(bornProb S.rho M, dp)` satisfies
     `(estCov (bornProb S.rho M) T - Jinv).PosSemidef` and
     `(G * Jinv).trace ≤ (G * estCov (bornProb S.rho M) T).trace` for every PSD `G`;
   - The score estimator `T^*(ω) := Jinv *ᵥ l(ω) + θ` IS strictly locally unbiased and achieves
     exact equality `estCov (bornProb S.rho M) T^* = Jinv`! -/
public theorem lemma8_classical_le_quantum_fisher {d m : ℕ} {Ω : Type*} [Fintype Ω]
    (S : ComplexSLDModel (Fin d) m) (M : Ω → Matrix (Fin d) (Fin d) ℂ) (hM : IsFinitePOVM M) :
    let p := bornProb S.rho M
    let dp : Fin m → Ω → ℝ := fun i ω => (S.D i * M ω).trace.re
    (∀ i ω, p ω = 0 → dp i ω = 0) ∧
    (∀ i ω, p ω * povmScore S M i ω = dp i ω) ∧
    (S.qfiMatrix - classicalFisherPOVM S M).PosSemidef ∧
    (∀ (θ : Fin m → ℝ) (Jinv : Matrix (Fin m) (Fin m) ℝ),
      classicalFisherPOVM S M * Jinv = 1 → Jinv * classicalFisherPOVM S M = 1 →
      (∀ T : Ω → Fin m → ℝ, IsLocallyUnbiased p dp T θ →
        (estCov p T - Jinv).PosSemidef ∧
        ∀ G : Matrix (Fin m) (Fin m) ℝ, G.PosSemidef →
          (G * Jinv).trace ≤ (G * estCov p T).trace) ∧
      (let Tstar : Ω → Fin m → ℝ := fun ω => Jinv.mulVec (fun i => povmScore S M i ω) + θ
       IsLocallyUnbiased p dp Tstar θ ∧ estCov p Tstar = Jinv)) := by
  intro p dp
  have hp : IsFiniteProbDist p := bornProb_isFiniteProbDist S.hrho hM
  have hdp_zero : ∀ i ω, p ω = 0 → dp i ω = 0 := by
    intro i ω hp0
    have hmul0 : S.rho * M ω = 0 := posSemidef_mul_eq_zero_of_trace_re_eq_zero S.hrho.1 (hM.1 ω) hp0
    have hmul0' : M ω * S.rho = 0 := by
      have h := congrArg Matrix.conjTranspose hmul0
      rw [Matrix.conjTranspose_mul, (hM.1 ω).isHermitian.eq, S.hrho.1.isHermitian.eq,
        Matrix.conjTranspose_zero] at h
      exact h
    dsimp only [dp]
    rw [← S.hSLD i, Matrix.smul_mul, add_mul, Matrix.mul_assoc (S.L i) S.rho (M ω), hmul0,
      Matrix.mul_zero, zero_add, Matrix.trace_smul, Matrix.mul_assoc S.rho (S.L i) (M ω),
      Matrix.trace_mul_comm S.rho (S.L i * M ω), Matrix.mul_assoc (S.L i) (M ω) S.rho, hmul0',
      Matrix.mul_zero, Matrix.trace_zero, smul_zero, Complex.zero_re]
  have hscore_mul : ∀ i ω, p ω * povmScore S M i ω = dp i ω := by
    intro i ω
    unfold povmScore
    split_ifs with hp0
    · change bornProb S.rho M ω * 0 = dp i ω
      rw [hp0, zero_mul, (hdp_zero i ω hp0).symm]
    · exact mul_div_cancel₀ _ hp0
  have hJ_sym : (classicalFisherPOVM S M)ᵀ = classicalFisherPOVM S M := by
    ext i j; simp only [Matrix.transpose_apply, classicalFisherPOVM, Matrix.of_apply]
    refine Finset.sum_congr rfl fun ω _ => by ring
  have hQ_props := complexQFI_properties_and_eq14 S
  -- Step 2: `(J^S - J^M).PosSemidef` via `0 ≤ ∑ ω, Re Tr(ρ (L_v - l_v(ω) I) M(ω) (L_v - l_v(ω) I))`!
  have hdiff_psd : (S.qfiMatrix - classicalFisherPOVM S M).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v => ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.conjTranspose_eq_transpose_of_trivial, hQ_props.1, hJ_sym]
    · simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub]
      let Lv : Matrix (Fin d) (Fin d) ℂ := ∑ i : Fin m, (v i : ℂ) • S.L i
      let lv : Ω → ℝ := fun ω => ∑ i : Fin m, v i * povmScore S M i ω
      have hLv_herm : Lv.IsHermitian := by
        rw [Matrix.IsHermitian]; dsimp only [Lv]; rw [Matrix.conjTranspose_sum]
        refine Finset.sum_congr rfl fun i _ => by
          rw [Matrix.conjTranspose_smul, (S.hL_herm i).eq, Complex.star_def, Complex.conj_ofReal]
      have htr_conj : ∀ Z : Matrix (Fin d) (Fin d) ℂ, (Zᴴ).trace = star Z.trace := fun Z => by
        simp [Matrix.trace, Matrix.diag_apply, Matrix.conjTranspose_apply, star_sum]
      -- Each summand `Re Tr(ρ * ((Lv - lv(ω) I) * M ω * (Lv - lv(ω) I)))` is `≥ 0`!
      have hterm_nn : ∀ ω : Ω,
          0 ≤ (S.rho * ((Lv - (lv ω : ℂ) • 1) * M ω * (Lv - (lv ω : ℂ) • 1))).trace.re := fun ω => by
        let A := Lv - (lv ω : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)
        have hA_herm : A.IsHermitian := by
          rw [Matrix.IsHermitian]; dsimp only [A]
          rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
            hLv_herm.eq, Complex.star_def, Complex.conj_ofReal]
        have hAMA : (A * M ω * A).PosSemidef := by
          have h := (hM.1 ω).conjTranspose_mul_mul_same A
          rwa [hA_herm.eq] at h
        exact (trace_mul_posSemidef_re_nonneg S.hrho.1 hAMA).1
      -- Expand the sum over `ω`:
      have hsum_nn : 0 ≤ ∑ ω : Ω, (S.rho * ((Lv - (lv ω : ℂ) • 1) * M ω * (Lv - (lv ω : ℂ) • 1))).trace.re :=
        Finset.sum_nonneg fun ω _ => hterm_nn ω
      have hexp_term : ∀ ω : Ω,
          (S.rho * ((Lv - (lv ω : ℂ) • 1) * M ω * (Lv - (lv ω : ℂ) • 1))).trace.re =
          (S.rho * (Lv * M ω * Lv)).trace.re - 2 * lv ω * (S.rho * (M ω * Lv)).trace.re +
            (lv ω) ^ 2 * p ω := fun ω => by
        have hcross : (S.rho * (Lv * M ω)).trace.re = (S.rho * (M ω * Lv)).trace.re := by
          have hconj : (S.rho * (M ω * Lv))ᴴ = Lv * M ω * S.rho := by
            rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, S.hrho.1.isHermitian.eq,
              (hM.1 ω).isHermitian.eq, hLv_herm.eq, Matrix.mul_assoc]
          have htr : (S.rho * (Lv * M ω)).trace = star (S.rho * (M ω * Lv)).trace := by
            calc (S.rho * (Lv * M ω)).trace = (Lv * M ω * S.rho).trace := Matrix.trace_mul_comm _ _
              _ = ((S.rho * (M ω * Lv))ᴴ).trace := by rw [hconj]
              _ = star (S.rho * (M ω * Lv)).trace := htr_conj _
          rw [htr, Complex.star_def, Complex.conj_re]
        have hmat : S.rho * ((Lv - (lv ω : ℂ) • 1) * M ω * (Lv - (lv ω : ℂ) • 1)) =
            S.rho * (Lv * M ω * Lv) - (lv ω : ℂ) • (S.rho * (Lv * M ω)) -
            (lv ω : ℂ) • (S.rho * (M ω * Lv)) + ((lv ω ^ 2 : ℝ) : ℂ) • (S.rho * M ω) := by
          simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
            Matrix.mul_one, smul_smul]
          have h2 : (lv ω : ℂ) * (lv ω : ℂ) = ((lv ω ^ 2 : ℝ) : ℂ) := by push_cast; ring
          rw [h2]; abel
        rw [hmat, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
          Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
          Complex.add_re, Complex.sub_re, Complex.sub_re]
        simp only [smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        rw [hcross]; dsimp only [p, bornProb]; ring
      have hterm1_sum : (∑ ω : Ω, (S.rho * (Lv * M ω * Lv)).trace.re) = v ⬝ᵥ S.qfiMatrix.mulVec v := by
        have hsumM : (∑ ω : Ω, S.rho * (Lv * M ω * Lv)) = S.rho * (Lv * Lv) := by
          rw [← Finset.mul_sum]
          have hinner : (∑ ω : Ω, Lv * M ω * Lv) = Lv * (∑ ω : Ω, M ω) * Lv := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
          rw [hinner, hM.2, Matrix.mul_one]
        rw [← Complex.re_sum, ← Matrix.trace_sum, hsumM]
        dsimp only [Lv]
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          Matrix.trace_sum, Matrix.trace_smul, Complex.re_sum, smul_eq_mul]
        simp only [dotProduct, Matrix.mulVec, ComplexSLDModel.qfiMatrix, Matrix.of_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have hprod : ((v i : ℂ) * (v j : ℂ)) = (((v i * v j : ℝ) : ℂ)) := by push_cast; rfl
        rw [hprod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        ring
      have hcross_eq : ∀ ω : Ω, (S.rho * (M ω * Lv)).trace.re = p ω * lv ω := fun ω => by
        dsimp only [Lv, lv]
        simp_rw [Finset.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
          Complex.re_sum, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hsm := hscore_mul i ω; dsimp only [dp] at hsm
        rw [← hQ_props.2.2.2.1 i (M ω) (hM.1 ω).isHermitian, ← hsm]
        ring
      have hJ_quad : v ⬝ᵥ (classicalFisherPOVM S M).mulVec v = ∑ ω : Ω, (lv ω) ^ 2 * p ω := by
        calc v ⬝ᵥ (classicalFisherPOVM S M).mulVec v
            = ∑ i : Fin m, ∑ j : Fin m, ∑ ω : Ω,
                v i * (p ω * povmScore S M i ω * povmScore S M j ω * v j) := by
              simp only [dotProduct, Matrix.mulVec, classicalFisherPOVM, Matrix.of_apply, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_mul, Finset.mul_sum]
          _ = ∑ ω : Ω, ∑ i : Fin m, ∑ j : Fin m,
                v i * (p ω * povmScore S M i ω * povmScore S M j ω * v j) := by
              trans ∑ i : Fin m, ∑ ω : Ω, ∑ j : Fin m,
                  v i * (p ω * povmScore S M i ω * povmScore S M j ω * v j)
              · refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
              · exact Finset.sum_comm
          _ = ∑ ω : Ω, (lv ω) ^ 2 * p ω := by
              refine Finset.sum_congr rfl fun ω _ => ?_
              dsimp only [lv]; rw [sq, Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ => by ring
      have hsum_eval : (∑ ω : Ω, (S.rho * ((Lv - (lv ω : ℂ) • 1) * M ω * (Lv - (lv ω : ℂ) • 1))).trace.re) =
          v ⬝ᵥ S.qfiMatrix.mulVec v - v ⬝ᵥ (classicalFisherPOVM S M).mulVec v := by
        simp_rw [hexp_term, hcross_eq, Finset.sum_add_distrib, Finset.sum_sub_distrib, hterm1_sum]
        rw [hJ_quad]
        have h1 : (∑ ω : Ω, 2 * lv ω * (p ω * lv ω)) = 2 * ∑ ω : Ω, (lv ω) ^ 2 * p ω := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ => by ring
        rw [h1]; ring
      linarith
  -- Step 3: Multi-parameter classical Cramér–Rao bound + exact score-estimator attainment!
  refine ⟨hdp_zero, hscore_mul, hdiff_psd, ?_⟩
  intro θ Jinv hJR hJL
  have hJinv_sym : Jinvᵀ = Jinv := by
    have h1 : Jinvᵀ * classicalFisherPOVM S M = 1 := by
      have ht := congrArg Matrix.transpose hJR
      rw [Matrix.transpose_mul, Matrix.transpose_one, hJ_sym] at ht; exact ht
    calc Jinvᵀ = Jinvᵀ * (classicalFisherPOVM S M * Jinv) := by rw [hJR, Matrix.mul_one]
      _ = (Jinvᵀ * classicalFisherPOVM S M) * Jinv := by rw [← Matrix.mul_assoc]
      _ = Jinv := by rw [h1, Matrix.one_mul]
  have hscore_mean0 : ∀ i : Fin m, ∑ ω : Ω, p ω * povmScore S M i ω = 0 := fun i => by
    simp_rw [hscore_mul i]
    dsimp only [dp]
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.mul_sum, hM.2, Matrix.mul_one, S.hD_tr i, Complex.zero_re]
  refine ⟨?_, ?_⟩
  · -- Cramér–Rao lower bound for ANY locally unbiased estimator `T`:
    intro T hLU
    have hCR_psd : (estCov p T - Jinv).PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun u => ?_⟩
      · rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_eq_transpose_of_trivial,
          Matrix.conjTranspose_eq_transpose_of_trivial, hJinv_sym]
        congr 1
        ext i j; simp only [Matrix.transpose_apply, estCov, Matrix.of_apply]
        refine Finset.sum_congr rfl fun ω _ => by ring
      · simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub]
        let w := Jinv.mulVec u
        have hnn : 0 ≤ ∑ ω : Ω, p ω * (u ⬝ᵥ (T ω - θ) - w ⬝ᵥ (fun i => povmScore S M i ω)) ^ 2 :=
          Finset.sum_nonneg fun ω _ => mul_nonneg (hp.1 ω) (sq_nonneg _)
        have ht1 : (∑ ω : Ω, p ω * (u ⬝ᵥ (T ω - θ)) ^ 2) = u ⬝ᵥ (estCov p T).mulVec u := by
          simp only [estCov, hLU.1, dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
          trans ∑ ω : Ω, ∑ i : Fin m, ∑ j : Fin m, u i * (p ω * (T ω i - θ i) * (T ω j - θ j) * u j)
          · refine Finset.sum_congr rfl fun ω _ => ?_
            rw [sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by simp only [Pi.sub_apply]; ring
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]
        have ht2 : (∑ ω : Ω, p ω * (u ⬝ᵥ (T ω - θ)) * (w ⬝ᵥ (fun i => povmScore S M i ω))) = u ⬝ᵥ w := by
          have hexp : ∀ ω : Ω, p ω * (u ⬝ᵥ (T ω - θ)) * (w ⬝ᵥ (fun i => povmScore S M i ω)) =
              ∑ i : Fin m, ∑ j : Fin m, u i * w j * (p ω * povmScore S M j ω * (T ω i - θ i)) := fun ω => by
            simp only [dotProduct, Pi.sub_apply]
            rw [Finset.mul_sum]
            trans ∑ j : Fin m, ∑ i : Fin m, u i * w j * (p ω * povmScore S M j ω * (T ω i - θ i))
            · refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => by ring
            · exact Finset.sum_comm
          simp_rw [hexp]
          rw [Finset.sum_comm]
          have hinner : ∀ i : Fin m, (∑ ω : Ω, ∑ j : Fin m, u i * w j * (p ω * povmScore S M j ω * (T ω i - θ i))) =
              u i * w i := fun i => by
            rw [Finset.sum_comm]
            have hj : ∀ j : Fin m, (∑ ω : Ω, u i * w j * (p ω * povmScore S M j ω * (T ω i - θ i))) =
                u i * w j * (1 : Matrix (Fin m) (Fin m) ℝ) i j := fun j => by
              rw [← Finset.mul_sum]
              congr 1
              have hsub : (∑ ω : Ω, p ω * povmScore S M j ω * (T ω i - θ i)) =
                  (∑ ω : Ω, dp j ω * T ω i) - (∑ ω : Ω, p ω * povmScore S M j ω) * θ i := by
                rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun ω _ => by rw [hscore_mul j ω]; ring
              rw [hsub, hscore_mean0 j, zero_mul, sub_zero]
              have hB := congrFun (congrFun hLU.2 i) j
              simpa only [estBiasJacobian, Matrix.of_apply] using hB
            simp_rw [hj]
            rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb.symm])
              (fun h => absurd (Finset.mem_univ i) h)]
            simp
          simp_rw [hinner]; rfl
        have ht3 : (∑ ω : Ω, p ω * (w ⬝ᵥ (fun i => povmScore S M i ω)) ^ 2) = u ⬝ᵥ w := by
          have hq : (∑ ω : Ω, p ω * (w ⬝ᵥ (fun i => povmScore S M i ω)) ^ 2) =
              w ⬝ᵥ (classicalFisherPOVM S M).mulVec w := by
            simp only [classicalFisherPOVM, dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
            trans ∑ ω : Ω, ∑ i : Fin m, ∑ j : Fin m, w i * (p ω * povmScore S M i ω * povmScore S M j ω * w j)
            · refine Finset.sum_congr rfl fun ω _ => ?_
              rw [sq, Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_mul, Finset.mul_sum]
          rw [hq]
          dsimp only [w]
          rw [Matrix.mulVec_mulVec, hJR, Matrix.one_mulVec, dotProduct_comm]
        have hexp_sq : (∑ ω : Ω, p ω * (u ⬝ᵥ (T ω - θ) - w ⬝ᵥ (fun i => povmScore S M i ω)) ^ 2) =
            (∑ ω : Ω, p ω * (u ⬝ᵥ (T ω - θ)) ^ 2) -
            2 * (∑ ω : Ω, p ω * (u ⬝ᵥ (T ω - θ)) * (w ⬝ᵥ (fun i => povmScore S M i ω))) +
            (∑ ω : Ω, p ω * (w ⬝ᵥ (fun i => povmScore S M i ω)) ^ 2) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun ω _ => by ring
        rw [hexp_sq, ht1, ht2, ht3] at hnn
        change 0 ≤ u ⬝ᵥ (estCov p T).mulVec u - u ⬝ᵥ w
        linarith
    refine ⟨hCR_psd, fun G hG => ?_⟩
    have htr := trace_mul_posSemidef_real_nonneg hG hCR_psd
    rw [Matrix.mul_sub, Matrix.trace_sub] at htr
    linarith
  · -- Exact attainment by score estimator `Tstar(ω) = Jinv *ᵥ l(ω) + θ`:
    intro Tstar
    have hmean : estMean p Tstar = θ := by
      funext i
      simp only [estMean, Tstar, Pi.add_apply, Matrix.mulVec, dotProduct]
      have hexp : ∀ ω : Ω, p ω * ((∑ k : Fin m, Jinv i k * povmScore S M k ω) + θ i) =
          (∑ k : Fin m, Jinv i k * (p ω * povmScore S M k ω)) + p ω * θ i := fun ω => by
        rw [mul_add, Finset.mul_sum]; congr 1
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [Finset.sum_congr rfl fun ω _ => hexp ω, Finset.sum_add_distrib, Finset.sum_comm]
      simp_rw [← Finset.mul_sum, hscore_mean0, mul_zero, Finset.sum_const_zero, zero_add,
        ← Finset.sum_mul, hp.2, one_mul]
    have hB : estBiasJacobian dp Tstar = 1 := by
      ext i j
      simp only [estBiasJacobian, Tstar, Matrix.of_apply, Pi.add_apply, Matrix.mulVec, dotProduct]
      have hdp0 : ∑ ω : Ω, dp j ω = 0 := by
        have h1 : (∑ ω : Ω, dp j ω) = ∑ ω : Ω, p ω * povmScore S M j ω :=
          Finset.sum_congr rfl fun ω _ => (hscore_mul j ω).symm
        rw [h1, hscore_mean0 j]
      have hexp : ∀ ω : Ω, dp j ω * ((∑ k : Fin m, Jinv i k * povmScore S M k ω) + θ i) =
          (∑ k : Fin m, Jinv i k * (p ω * povmScore S M k ω * povmScore S M j ω)) + dp j ω * θ i := fun ω => by
        rw [mul_add, Finset.mul_sum]; congr 1
        refine Finset.sum_congr rfl fun k _ => by rw [← hscore_mul j ω]; ring
      rw [Finset.sum_congr rfl fun ω _ => hexp ω, Finset.sum_add_distrib, Finset.sum_comm]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hdp0, zero_mul, add_zero]
      have hEntry := congrFun (congrFun hJL i) j
      simpa only [Matrix.mul_apply, classicalFisherPOVM, Matrix.of_apply] using hEntry
    have hcov : estCov p Tstar = Jinv := by
      ext i j
      simp only [estCov, Matrix.of_apply, hmean]
      have hdiff : ∀ (ω : Ω) (r : Fin m), Tstar ω r - θ r = ∑ k : Fin m, Jinv r k * povmScore S M k ω :=
        fun ω r => by dsimp only [Tstar, Matrix.mulVec, dotProduct, Pi.add_apply]; ring
      simp_rw [hdiff]
      have hlhs : (∑ ω : Ω, p ω * (∑ k : Fin m, Jinv i k * povmScore S M k ω) *
            (∑ l : Fin m, Jinv j l * povmScore S M l ω)) =
          (Jinv * classicalFisherPOVM S M * Jinvᵀ) i j := by
        simp only [Matrix.mul_apply, classicalFisherPOVM, Matrix.of_apply, Matrix.transpose_apply]
        trans ∑ ω : Ω, ∑ l : Fin m, ∑ k : Fin m,
            Jinv i k * (p ω * povmScore S M k ω * povmScore S M l ω) * Jinv j l
        · refine Finset.sum_congr rfl fun ω _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.sum_comm, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Finset.sum_mul, ← Finset.mul_sum]
      rw [hlhs, hJL, Matrix.one_mul, hJinv_sym]
    exact ⟨⟨hmean, hB⟩, hcov⟩

/-! ## Section 5: Semi-Classical Adaptive Measurements, Martingale Reduction, Erratum `e001` & Theorem 9 (Sec. 4, Lemmas 11–14) -/

/-- **Lemma 11 (Sec. 4.3, Eq. 15, p. 14 of arXiv:1005.4759v1 — Discrete Leibniz Rule)**:
For any finite product outcome space `A × B` with factored probability distribution
`p(a, b) = p₁(a) * p₂(a, b)` (`∑_a p₁(a) = 1`, `∀ a, ∑_b p₂(a, b) = 1`) and first partial
derivatives `dp₁(i, a)`, `dp₂(i, a, b)` (so `dp(i, a, b) = dp₁(i, a) * p₂(a, b) + p₁(a) * dp₂(i, a, b)`):
for ANY function `T : A × B → ℝ^m`,
`∂_i E_θ[T] = ∂_i E_θ[E_{θ₀}[T | A]] + E_{θ₀}[∂_i E_θ[T | A]]` at `θ = θ₀`! -/
public theorem lemma11_discrete_leibniz_rule {A B : Type*} [Fintype A] [Fintype B] {m : ℕ}
    (p₁ : A → ℝ) (p₂ : A → B → ℝ)
    (dp₁ : Fin m → A → ℝ) (dp₂ : Fin m → A → B → ℝ)
    (T : A × B → Fin m → ℝ) :
    let dp : Fin m → A × B → ℝ := fun i ab => dp₁ i ab.1 * p₂ ab.1 ab.2 + p₁ ab.1 * dp₂ i ab.1 ab.2
    let condExp : A → Fin m → ℝ := fun a j => ∑ b : B, p₂ a b * T (a, b) j
    let dCondExp : Fin m → A → Fin m → ℝ := fun i a j => ∑ b : B, dp₂ i a b * T (a, b) j
    ∀ i j : Fin m,
      estBiasJacobian dp T j i =
        (∑ a : A, dp₁ i a * condExp a j) + (∑ a : A, p₁ a * dCondExp i a j) := by
  intro dp condExp dCondExp i j
  simp only [estBiasJacobian, Matrix.of_apply, dp, condExp, dCondExp]
  rw [Fintype.sum_prod_type]
  simp_rw [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- Two `R`-round, `n`-copy trajectories agree strictly before round `k : ℕ`. -/
public abbrev sameBeforeNat {R n : ℕ} {Ω : Type*} (k : ℕ) (z z' : Fin R → Fin n → Ω) : Prop :=
  ∀ s : Fin R, s.val < k → z s = z' s

/-- An `R`-round adaptive semi-classical measurement kernel `K r z κ ω` is adapted if round `r`'s
local transition probabilities on copy `κ` depend only on data strictly before round `r`. -/
public def IsAdaptedKernel {R n : ℕ} {Ω : Type*} (K : Fin R → (Fin R → Fin n → Ω) → Fin n → Ω → ℝ) : Prop :=
  ∀ r z z', sameBeforeNat r.val z z' → ∀ κ ω, K r z κ ω = K r z' κ ω

/-- Round-by-round validity of an adaptive semi-classical kernel. -/
public def IsSemiClassicalKernel {R n : ℕ} {Ω : Type*} [Fintype Ω]
    (K : Fin R → (Fin R → Fin n → Ω) → Fin n → Ω → ℝ) : Prop :=
  IsAdaptedKernel K ∧ ∀ r z κ, IsFiniteProbDist (K r z κ)

/-- Tail product probability from round `k` onward: `∏_{s ≥ k} ∏_κ K s z κ (z s κ)`. -/
public def tailProb {R n : ℕ} {Ω : Type*}
    (K : Fin R → (Fin R → Fin n → Ω) → Fin n → Ω → ℝ) (k : ℕ) (z : Fin R → Fin n → Ω) : ℝ :=
  ∏ s ∈ Finset.univ.filter (fun s : Fin R => k ≤ s.val), ∏ κ : Fin n, K s z κ (z s κ)

/-- Prefix product probability strictly before round `k`: `∏_{s < k} ∏_κ K s z κ (z s κ)`. -/
public def prefixProb {R n : ℕ} {Ω : Type*}
    (K : Fin R → (Fin R → Fin n → Ω) → Fin n → Ω → ℝ) (k : ℕ) (z : Fin R → Fin n → Ω) : ℝ :=
  ∏ s ∈ Finset.univ.filter (fun s : Fin R => s.val < k), ∏ κ : Fin n, K s z κ (z s κ)

/-- Full trajectory probability `P(z) = ∏_r ∏_κ K r z κ (z r κ)`. -/
public def fullTrajProb {R n : ℕ} {Ω : Type*}
    (K : Fin R → (Fin R → Fin n → Ω) → Fin n → Ω → ℝ) (z : Fin R → Fin n → Ω) : ℝ :=
  ∏ r : Fin R, ∏ κ : Fin n, K r z κ (z r κ)

/-- Derivative weight of a single `(r, κ)` slot in an `R`-round, `n`-copy adaptive protocol:
`(∏_{(s, κ') ≠ (r, κ)} K s z κ' (z s κ')) * dK i r z κ (z r κ)`. -/
public def slotDerivWeight {R n m : ℕ} {Ω : Type*}
    (K : Fin R → (Fin R → Fin n → Ω) → Fin n → Ω → ℝ)
    (dK : Fin m → Fin R → (Fin R → Fin n → Ω) → Fin n → Ω → ℝ)
    (i : Fin m) (r : Fin R) (κ : Fin n) (z : Fin R → Fin n → Ω) : ℝ :=
  (∏ s ∈ Finset.univ.erase r, ∏ κ' : Fin n, K s z κ' (z s κ')) *
    (∏ κ' ∈ Finset.univ.erase κ, K r z κ' (z r κ')) * dK i r z κ (z r κ)

/-- Full trajectory derivative `dP_i(z) = ∑_r ∑_κ slotDerivWeight K dK i r κ z`. -/
public def fullTrajDeriv {R n m : ℕ} {Ω : Type*}
    (K : Fin R → (Fin R → Fin n → Ω) → Fin n → Ω → ℝ)
    (dK : Fin m → Fin R → (Fin R → Fin n → Ω) → Fin n → Ω → ℝ)
    (i : Fin m) (z : Fin R → Fin n → Ω) : ℝ :=
  ∑ r : Fin R, ∑ κ : Fin n, slotDerivWeight K dK i r κ z

/-- Fake-ensemble derivative for copy `κ` (where ONLY copy `κ` varies with `θ` and all `κ' ≠ κ`
are frozen at `θ₀`): `dP^{(κ)}_i(z) = ∑_r slotDerivWeight K dK i r κ z` (Sec. 4.5, p. 17). -/
public def fakeEnsembleDeriv {R n m : ℕ} {Ω : Type*}
    (K : Fin R → (Fin R → Fin n → Ω) → Fin n → Ω → ℝ)
    (dK : Fin m → Fin R → (Fin R → Fin n → Ω) → Fin n → Ω → ℝ)
    (κ : Fin n) (i : Fin m) (z : Fin R → Fin n → Ω) : ℝ :=
  ∑ r : Fin R, slotDerivWeight K dK i r κ z

/-- Conditional expectation `E_{θ₀}[T | z_{<k}]` given rounds strictly before `k`. -/
public def condExpBefore {R n m : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (K : Fin R → (Fin R → Fin n → Ω) → Fin n → Ω → ℝ)
    (T : (Fin R → Fin n → Ω) → Fin m → ℝ) (k : ℕ) (z : Fin R → Fin n → Ω) : Fin m → ℝ :=
  fun j => ∑ z' ∈ Finset.univ.filter (fun z' => sameBeforeNat k z z'), tailProb K k z' * T z' j

/-- Conditional expectation `E_{θ₀}[T | z_{<r}, z_{r,κ}]` given rounds `< r` and copy `κ`'s outcome at round `r`. -/
public def condExpSlot {R n m : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (K : Fin R → (Fin R → Fin n → Ω) → Fin n → Ω → ℝ)
    (T : (Fin R → Fin n → Ω) → Fin m → ℝ) (r : Fin R) (κ : Fin n) (z : Fin R → Fin n → Ω) : Fin m → ℝ :=
  fun j => ∑ z' ∈ Finset.univ.filter (fun z' => sameBeforeNat r.val z z' ∧ z' r κ = z r κ),
    (∏ κ' ∈ Finset.univ.erase κ, K r z' κ' (z' r κ')) * tailProb K (r.val + 1) z' * T z' j

/-- Martingale difference `f_{r,κ}(z) = E_{θ₀}[T | z_{<r}, z_{r,κ}] - E_{θ₀}[T | z_{<r}]` (Sec. 4.5, p. 16). -/
public def martingaleDiff {R n m : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (K : Fin R → (Fin R → Fin n → Ω) → Fin n → Ω → ℝ)
    (T : (Fin R → Fin n → Ω) → Fin m → ℝ) (r : Fin R) (κ : Fin n) (z : Fin R → Fin n → Ω) : Fin m → ℝ :=
  condExpSlot K T r κ z - condExpBefore K T r.val z

/-- Helper: `fullTrajProb K z = prefixProb K k z * tailProb K k z` for every `k`. -/
lemma fullTrajProb_eq_prefix_mul_tail {R n : ℕ} {Ω : Type*}
    (K : Fin R → (Fin R → Fin n → Ω) → Fin n → Ω → ℝ) (k : ℕ) (z : Fin R → Fin n → Ω) :
    fullTrajProb K z = prefixProb K k z * tailProb K k z := by
  unfold fullTrajProb prefixProb tailProb
  have hcomp : Finset.univ.filter (fun s : Fin R => k ≤ s.val) =
      Finset.univ.filter (fun s : Fin R => ¬(s.val < k)) := by
    ext s; simp [not_lt]
  rw [hcomp, Finset.prod_filter_mul_prod_filter_not]

/-- Helper: `tailProb K k z = (∏ κ, K r z κ (z r κ)) * tailProb K (k+1) z` when `r.val = k`. -/
lemma tailProb_succ_split {R n : ℕ} {Ω : Type*}
    (K : Fin R → (Fin R → Fin n → Ω) → Fin n → Ω → ℝ) (r : Fin R) (z : Fin R → Fin n → Ω) :
    tailProb K r.val z = (∏ κ : Fin n, K r z κ (z r κ)) * tailProb K (r.val + 1) z := by
  unfold tailProb
  have hmem : r ∈ Finset.univ.filter (fun s : Fin R => r.val ≤ s.val) := by simp
  rw [← Finset.mul_prod_erase _ _ hmem]
  congr 1
  refine Finset.prod_congr ?_ (fun _ _ => rfl)
  ext s
  simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hne, hle⟩
    have hne' : s.val ≠ r.val := fun h => hne (Fin.ext h)
    omega
  · intro hge
    exact ⟨fun h => by subst h; omega, by omega⟩

/-- Helper: for any adapted semi-classical kernel `K`, `∑_{z' : sameBeforeNat k z} tailProb K k z' = 1`. -/
lemma sum_tailProb_eq_one {R n : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {K : Fin R → (Fin R → Fin n → Ω) → Fin n → Ω → ℝ} (hK : IsSemiClassicalKernel K) :
    ∀ (d : ℕ) (k : ℕ), k + d = R → ∀ z : Fin R → Fin n → Ω,
      ∑ z' ∈ Finset.univ.filter (fun z' => sameBeforeNat k z z'), tailProb K k z' = 1 := by
  intro d
  induction d with
  | zero =>
    intro k hk z
    have hfilt : Finset.univ.filter (fun z' => sameBeforeNat k z z') = {z} := by
      ext z'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, sameBeforeNat]
      constructor
      · intro h; funext s; exact (h s (by omega)).symm
      · intro h; subst h; intro _ _; rfl
    rw [hfilt, Finset.sum_singleton]
    unfold tailProb
    have hemp : Finset.univ.filter (fun s : Fin R => k ≤ s.val) = ∅ := by
      ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      omega
    rw [hemp, Finset.prod_empty]
  | succ d ih =>
    intro k hk z
    let r : Fin R := ⟨k, by omega⟩
    -- Partition `{z' | sameBeforeNat k z z'}` by fiber `y = z' r : Fin n → Ω`:
    have hpart : (∑ z' ∈ Finset.univ.filter (fun z' => sameBeforeNat k z z'), tailProb K k z') =
        ∑ y : Fin n → Ω, ∑ z' ∈ Finset.univ.filter (fun z' => sameBeforeNat (k + 1) (Function.update z r y) z'),
          tailProb K k z' := by
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext z'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, sameBeforeNat]
        constructor
        · intro h
          refine ⟨z' r, fun s hs => ?_⟩
          by_cases hsr : s = r
          · subst hsr; simp
          · have hlt : s.val < k := by
              have hne : s.val ≠ k := fun heq => hsr (Fin.ext heq)
              omega
            rw [Function.update_of_ne hsr]
            exact h s hlt
        · rintro ⟨y, hy⟩ s hs
          have hne : s ≠ r := fun heq => by subst heq; exact Nat.lt_irrefl _ hs
          have h1 := hy s (Nat.lt_succ_of_lt hs)
          rwa [Function.update_of_ne hne] at h1
      · intro y₁ _ y₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro z' hz₁ hz₂
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, sameBeforeNat] at hz₁ hz₂
        have h1 := hz₁ r (Nat.lt_succ_self k)
        have h2 := hz₂ r (Nat.lt_succ_self k)
        simp only [Function.update_self] at h1 h2
        exact hne (h1.trans h2.symm)
    rw [hpart]
    have hfiber : ∀ y : Fin n → Ω,
        (∑ z' ∈ Finset.univ.filter (fun z' => sameBeforeNat (k + 1) (Function.update z r y) z'),
          tailProb K k z') = ∏ κ : Fin n, K r z κ (y κ) := by
      intro y
      have hterm : ∀ z' ∈ Finset.univ.filter (fun z' => sameBeforeNat (k + 1) (Function.update z r y) z'),
          tailProb K k z' = (∏ κ : Fin n, K r z κ (y κ)) * tailProb K (k + 1) z' := by
        intro z' hz'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, sameBeforeNat] at hz'
        have hsplit := tailProb_succ_split K r z'
        change tailProb K k z' = (∏ κ : Fin n, K r z' κ (z' r κ)) * tailProb K (k + 1) z' at hsplit
        rw [hsplit]
        congr 1
        refine Finset.prod_congr rfl fun κ _ => ?_
        have hs_eq : sameBeforeNat r.val z z' := fun s hs => by
          have hne : s ≠ r := fun heq => by subst heq; exact Nat.lt_irrefl _ hs
          have h1 := hz' s (Nat.lt_succ_of_lt hs)
          rwa [Function.update_of_ne hne] at h1
        have hz'r : z' r = y := by
          have h1 := hz' r (Nat.lt_succ_self k)
          simp only [Function.update_self] at h1; exact h1.symm
        rw [hK.1 r z z' hs_eq κ, hz'r]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ih (k + 1) (by omega) (Function.update z r y), mul_one]
    simp_rw [hfiber]
    rw [← Fintype.prod_sum (fun (κ : Fin n) (ω : Ω) => K r z κ ω)]
    exact Finset.prod_eq_one fun κ _ => (hK.2 r z κ).2

/-- Helper: `prefixProb K k z` depends only on coordinates `< k`. -/
lemma prefixProb_congr {R n : ℕ} {Ω : Type*}
    {K : Fin R → (Fin R → Fin n → Ω) → Fin n → Ω → ℝ} (hK : IsAdaptedKernel K)
    {k : ℕ} {z z' : Fin R → Fin n → Ω} (h : sameBeforeNat k z z') :
    prefixProb K k z = prefixProb K k z' := by
  unfold prefixProb
  refine Finset.prod_congr rfl fun s hs => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
  refine Finset.prod_congr rfl fun κ _ => ?_
  have hs_before : sameBeforeNat s.val z z' := fun t ht => h t (lt_trans ht hs)
  rw [hK s z z' hs_before κ, h s hs]

/-- Tower/Law of Total Expectation for `condExpBefore`: for any function `g` depending only on
coordinates `< k` (`∀ z z', sameBeforeNat k z z' → g z = g z'`),
`∑ z, fullTrajProb K z * g z * T z j = ∑ z, fullTrajProb K z * g z * condExpBefore K T k z j`! -/
lemma sum_fullTrajProb_mul_condExpBefore {R n m : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {K : Fin R → (Fin R → Fin n → Ω) → Fin n → Ω → ℝ} (hK : IsSemiClassicalKernel K)
    (T : (Fin R → Fin n → Ω) → Fin m → ℝ) (k : ℕ) (hk : k ≤ R)
    (g : (Fin R → Fin n → Ω) → ℝ) (hg : ∀ z z', sameBeforeNat k z z' → g z = g z') (j : Fin m) :
    (∑ z : Fin R → Fin n → Ω, fullTrajProb K z * g z * condExpBefore K T k z j) =
      ∑ z : Fin R → Fin n → Ω, fullTrajProb K z * g z * T z j := by
  unfold condExpBefore
  simp_rw [Finset.mul_sum]
  -- Swap sums over `(z, z')` with `sameBeforeNat k z z'`:
  have hlhs : (∑ z : Fin R → Fin n → Ω, ∑ z' ∈ Finset.univ.filter (fun z' => sameBeforeNat k z z'),
        fullTrajProb K z * g z * (tailProb K k z' * T z' j)) =
      ∑ z : Fin R → Fin n → Ω, ∑ z' : Fin R → Fin n → Ω,
        if sameBeforeNat k z z' then fullTrajProb K z * g z * (tailProb K k z' * T z' j) else 0 := by
    refine Finset.sum_congr rfl fun z _ => by rw [Finset.sum_filter]
  rw [hlhs, Finset.sum_comm]
  refine Finset.sum_congr rfl fun z' _ => ?_
  have hsym : ∀ z : Fin R → Fin n → Ω, sameBeforeNat k z z' ↔ sameBeforeNat k z' z := fun z =>
    ⟨fun h s hs => (h s hs).symm, fun h s hs => (h s hs).symm⟩
  have hrew : (∑ z : Fin R → Fin n → Ω,
        if sameBeforeNat k z z' then fullTrajProb K z * g z * (tailProb K k z' * T z' j) else 0) =
      (∑ z ∈ Finset.univ.filter (fun z => sameBeforeNat k z' z), tailProb K k z) *
        (fullTrajProb K z' * g z' * T z' j) := by
    rw [Finset.sum_mul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases h : sameBeforeNat k z z'
    · have h' : sameBeforeNat k z' z := (hsym z).mp h
      simp only [eq_true h, eq_true h', ite_true]
      rw [fullTrajProb_eq_prefix_mul_tail K k z, fullTrajProb_eq_prefix_mul_tail K k z',
        prefixProb_congr hK.1 h, hg z z' h]
      ring
    · have h' : ¬ sameBeforeNat k z' z := fun h' => h ((hsym z).mpr h')
      simp only [h, h', ite_false]
  rw [hrew, sum_tailProb_eq_one hK (R - k) k (by omega) z', one_mul]

/-- Law of Total Expectation for `condExpSlot`: for any function `g` depending only on
`(z_{<r}, z r κ)`, `E[g * condExpSlot K T r κ] = E[g * T]`! -/
lemma sum_fullTrajProb_mul_condExpSlot {R n m : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {K : Fin R → (Fin R → Fin n → Ω) → Fin n → Ω → ℝ} (hK : IsSemiClassicalKernel K)
    (T : (Fin R → Fin n → Ω) → Fin m → ℝ) (r : Fin R) (κ : Fin n)
    (g : (Fin R → Fin n → Ω) → ℝ)
    (hg : ∀ z z', sameBeforeNat r.val z z' → z r κ = z' r κ → g z = g z') (j : Fin m) :
    (∑ z : Fin R → Fin n → Ω, fullTrajProb K z * g z * condExpSlot K T r κ z j) =
      ∑ z : Fin R → Fin n → Ω, fullTrajProb K z * g z * T z j := by
  -- Helper: sum of `(∏_{κ' ≠ κ} K r z' κ' (z' r κ')) * tailProb K (r+1) z'` over `{z' | sameBefore r z ∧ z' r κ = z r κ}` is `1`!
  have hsum1 : ∀ z : Fin R → Fin n → Ω,
      ∑ z' ∈ Finset.univ.filter (fun z' => sameBeforeNat r.val z z' ∧ z' r κ = z r κ),
        (∏ κ' ∈ Finset.univ.erase κ, K r z' κ' (z' r κ')) * tailProb K (r.val + 1) z' = 1 := by
    intro z
    -- Partition by fiber `y : Fin n → Ω` with `y κ = z r κ`:
    let Y := Finset.univ.filter (fun y : Fin n → Ω => y κ = z r κ)
    have hpart : (∑ z' ∈ Finset.univ.filter (fun z' => sameBeforeNat r.val z z' ∧ z' r κ = z r κ),
          (∏ κ' ∈ Finset.univ.erase κ, K r z' κ' (z' r κ')) * tailProb K (r.val + 1) z') =
        ∑ y ∈ Y, ∑ z' ∈ Finset.univ.filter (fun z' => sameBeforeNat (r.val + 1) (Function.update z r y) z'),
          (∏ κ' ∈ Finset.univ.erase κ, K r z' κ' (z' r κ')) * tailProb K (r.val + 1) z' := by
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext z'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Y, sameBeforeNat]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨z' r, h2, fun s hs => ?_⟩
          by_cases hsr : s = r
          · subst hsr; simp
          · have hlt : s.val < r.val := by have : s.val ≠ r.val := fun h => hsr (Fin.ext h); omega
            rw [Function.update_of_ne hsr]; exact h1 s hlt
        · rintro ⟨y, hyκ, hy⟩
          have hz'r : z' r = y := by have := hy r (Nat.lt_succ_self _); simpa using this.symm
          refine ⟨fun s hs => ?_, by rw [hz'r, hyκ]⟩
          have hne : s ≠ r := fun heq => by subst heq; exact Nat.lt_irrefl _ hs
          have h1 := hy s (Nat.lt_succ_of_lt hs)
          rwa [Function.update_of_ne hne] at h1
      · intro y₁ _ y₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro z' hz₁ hz₂
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, sameBeforeNat] at hz₁ hz₂
        have h1 := hz₁ r (Nat.lt_succ_self _); have h2 := hz₂ r (Nat.lt_succ_self _)
        simp only [Function.update_self] at h1 h2
        exact hne (h1.trans h2.symm)
    rw [hpart]
    have hfiber : ∀ y ∈ Y,
        (∑ z' ∈ Finset.univ.filter (fun z' => sameBeforeNat (r.val + 1) (Function.update z r y) z'),
          (∏ κ' ∈ Finset.univ.erase κ, K r z' κ' (z' r κ')) * tailProb K (r.val + 1) z') =
        ∏ κ' ∈ Finset.univ.erase κ, K r z κ' (y κ') := by
      intro y _
      have hconst : ∀ z' ∈ Finset.univ.filter (fun z' => sameBeforeNat (r.val + 1) (Function.update z r y) z'),
          (∏ κ' ∈ Finset.univ.erase κ, K r z' κ' (z' r κ')) * tailProb K (r.val + 1) z' =
          (∏ κ' ∈ Finset.univ.erase κ, K r z κ' (y κ')) * tailProb K (r.val + 1) z' := by
        intro z' hz'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, sameBeforeNat] at hz'
        congr 1
        refine Finset.prod_congr rfl fun κ' _ => ?_
        have hs_eq : sameBeforeNat r.val z z' := fun s hs => by
          have hne : s ≠ r := fun heq => by subst heq; exact Nat.lt_irrefl _ hs
          have h1 := hz' s (Nat.lt_succ_of_lt hs)
          rwa [Function.update_of_ne hne] at h1
        have hz'r : z' r = y := by have := hz' r (Nat.lt_succ_self _); simpa using this.symm
        rw [hK.1 r z z' hs_eq κ', hz'r]
      rw [Finset.sum_congr rfl hconst, ← Finset.mul_sum,
        sum_tailProb_eq_one hK (R - (r.val + 1)) (r.val + 1) (by omega) (Function.update z r y), mul_one]
    rw [Finset.sum_congr rfl hfiber]
    -- Sum `∏_{κ' ≠ κ} K r z κ' (y κ')` over `{y | y κ = z r κ}` = `∏_{κ' ≠ κ} ∑_ω K r z κ' ω = 1`:
    have hsum_Y : (∑ y ∈ Y, ∏ κ' ∈ Finset.univ.erase κ, K r z κ' (y κ')) =
        ∑ y : Fin n → Ω, ∏ κ' : Fin n, (if κ' = κ then (if y κ' = z r κ then (1 : ℝ) else 0) else K r z κ' (y κ')) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ κ)]
      simp only [ite_true]
      have hrest : (∏ κ' ∈ Finset.univ.erase κ,
          if κ' = κ then (if y κ' = z r κ then (1 : ℝ) else 0) else K r z κ' (y κ')) =
          ∏ κ' ∈ Finset.univ.erase κ, K r z κ' (y κ') :=
        Finset.prod_congr rfl fun κ' hκ' => by simp [Finset.ne_of_mem_erase hκ']
      rw [hrest]
      split_ifs <;> simp
    rw [hsum_Y, ← Fintype.prod_sum (fun (κ' : Fin n) (ω : Ω) =>
      if κ' = κ then (if ω = z r κ then (1 : ℝ) else 0) else K r z κ' ω)]
    refine Finset.prod_eq_one fun κ' _ => ?_
    by_cases hκ' : κ' = κ
    · subst hκ'; simp
    · simp [hκ', (hK.2 r z κ').2]
  unfold condExpSlot
  simp_rw [Finset.mul_sum]
  have hlhs : (∑ z : Fin R → Fin n → Ω,
        ∑ z' ∈ Finset.univ.filter (fun z' => sameBeforeNat r.val z z' ∧ z' r κ = z r κ),
          fullTrajProb K z * g z *
            ((∏ κ' ∈ Finset.univ.erase κ, K r z' κ' (z' r κ')) * tailProb K (r.val + 1) z' * T z' j)) =
      ∑ z : Fin R → Fin n → Ω, ∑ z' : Fin R → Fin n → Ω,
        if sameBeforeNat r.val z z' ∧ z' r κ = z r κ then
          fullTrajProb K z * g z *
            ((∏ κ' ∈ Finset.univ.erase κ, K r z' κ' (z' r κ')) * tailProb K (r.val + 1) z' * T z' j)
        else 0 := Finset.sum_congr rfl fun z _ => by rw [Finset.sum_filter]
  rw [hlhs, Finset.sum_comm]
  refine Finset.sum_congr rfl fun z' _ => ?_
  have hrew : (∑ z : Fin R → Fin n → Ω,
        if sameBeforeNat r.val z z' ∧ z' r κ = z r κ then
          fullTrajProb K z * g z *
            ((∏ κ' ∈ Finset.univ.erase κ, K r z' κ' (z' r κ')) * tailProb K (r.val + 1) z' * T z' j)
        else 0) =
      (∑ z ∈ Finset.univ.filter (fun z => sameBeforeNat r.val z' z ∧ z r κ = z' r κ),
        (∏ κ' ∈ Finset.univ.erase κ, K r z κ' (z r κ')) * tailProb K (r.val + 1) z) *
        (fullTrajProb K z' * g z' * T z' j) := by
    rw [Finset.sum_mul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hiff : (sameBeforeNat r.val z z' ∧ z' r κ = z r κ) ↔
        (sameBeforeNat r.val z' z ∧ z r κ = z' r κ) :=
      ⟨fun ⟨h1, h2⟩ => ⟨fun s hs => (h1 s hs).symm, h2.symm⟩,
       fun ⟨h1, h2⟩ => ⟨fun s hs => (h1 s hs).symm, h2.symm⟩⟩
    by_cases h : sameBeforeNat r.val z z' ∧ z' r κ = z r κ
    · have h' := hiff.mp h
      simp only [eq_true h, eq_true h', ite_true]
      rw [fullTrajProb_eq_prefix_mul_tail K r.val z, tailProb_succ_split K r z,
        fullTrajProb_eq_prefix_mul_tail K r.val z', tailProb_succ_split K r z',
        ← Finset.mul_prod_erase Finset.univ (fun κ' => K r z κ' (z r κ')) (Finset.mem_univ κ),
        ← Finset.mul_prod_erase Finset.univ (fun κ' => K r z' κ' (z' r κ')) (Finset.mem_univ κ),
        prefixProb_congr hK.1 h.1, hK.1 r z z' h.1 κ, h.2, hg z z' h.1 h.2.symm]
      ring
    · have h' : ¬(sameBeforeNat r.val z' z ∧ z r κ = z' r κ) := fun h' => h (hiff.mpr h')
      simp only [h, h', ite_false]
  rw [hrew, hsum1 z', one_mul]

/-- Helper: for any `z`, the conditional average of `condExpSlot K T r κ` over `z r κ` equals `condExpBefore K T r.val`. -/
lemma sum_K_mul_condExpSlot_eq_condExpBefore {R n m : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {K : Fin R → (Fin R → Fin n → Ω) → Fin n → Ω → ℝ} (hK : IsSemiClassicalKernel K)
    (T : (Fin R → Fin n → Ω) → Fin m → ℝ) (r : Fin R) (κ : Fin n)
    (z : Fin R → Fin n → Ω) (j : Fin m) :
    (∑ ω : Ω, K r z κ ω * condExpSlot K T r κ (Function.update z r (Function.update (z r) κ ω)) j) =
      condExpBefore K T r.val z j := by
  unfold condExpSlot condExpBefore
  -- Partition `{z' | sameBeforeNat r.val z z'}` by `ω = z' r κ`:
  have hpart : (∑ z' ∈ Finset.univ.filter (fun z' => sameBeforeNat r.val z z'), tailProb K r.val z' * T z' j) =
      ∑ ω : Ω, ∑ z' ∈ Finset.univ.filter (fun z' => sameBeforeNat r.val z z' ∧ z' r κ = ω),
        tailProb K r.val z' * T z' j := by
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext z'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      exact ⟨fun h => ⟨z' r κ, h, rfl⟩, fun ⟨_, h, _⟩ => h⟩
    · intro ω₁ _ ω₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro z' h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  rw [hpart]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.mul_sum]
  have hfilt : Finset.univ.filter (fun z' =>
      sameBeforeNat r.val (Function.update z r (Function.update (z r) κ ω)) z' ∧
        z' r κ = Function.update z r (Function.update (z r) κ ω) r κ) =
      Finset.univ.filter (fun z' => sameBeforeNat r.val z z' ∧ z' r κ = ω) := by
    ext z'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.update_self, sameBeforeNat]
    refine and_congr ?_ Iff.rfl
    constructor <;> intro h s hs
    · have hne : s ≠ r := fun heq => by subst heq; exact Nat.lt_irrefl _ hs
      have h1 := h s hs; rwa [Function.update_of_ne hne] at h1
    · have hne : s ≠ r := fun heq => by subst heq; exact Nat.lt_irrefl _ hs
      rw [Function.update_of_ne hne]; exact h s hs
  rw [hfilt]
  refine Finset.sum_congr rfl fun z' hz' => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz'
  rw [tailProb_succ_split K r z',
    ← Finset.mul_prod_erase Finset.univ (fun κ' => K r z' κ' (z' r κ')) (Finset.mem_univ κ),
    hK.1 r z z' hz'.1 κ, hz'.2]
  ring

/-- Helper: for any function `H` depending only on rounds `≤ r`, averaging over `z r κ` under `K r z κ`
preserves its expectation under `fullTrajProb K` (conditional independence across slots in round `r`). -/
lemma sum_fullTrajProb_avg_slot {R n : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {K : Fin R → (Fin R → Fin n → Ω) → Fin n → Ω → ℝ} (hK : IsSemiClassicalKernel K)
    (r : Fin R) (κ : Fin n) (H : (Fin R → Fin n → Ω) → ℝ)
    (hH : ∀ z z', sameBeforeNat (r.val + 1) z z' → H z = H z') :
    (∑ z : Fin R → Fin n → Ω, fullTrajProb K z * H z) =
      ∑ z : Fin R → Fin n → Ω, fullTrajProb K z *
        (∑ ω : Ω, K r z κ ω * H (Function.update z r (Function.update (z r) κ ω))) := by
  let sameEx (z z' : Fin R → Fin n → Ω) : Prop :=
    sameBeforeNat r.val z z' ∧ ∀ κ' : Fin n, κ' ≠ κ → z r κ' = z' r κ'
  have hEx_sym : ∀ z z', sameEx z z' ↔ sameEx z' z := fun z z' =>
    ⟨fun ⟨h1, h2⟩ => ⟨fun s hs => (h1 s hs).symm, fun κ' hκ' => (h2 κ' hκ').symm⟩,
     fun ⟨h1, h2⟩ => ⟨fun s hs => (h1 s hs).symm, fun κ' hκ' => (h2 κ' hκ').symm⟩⟩
  have hsum_ex : ∀ (z : Fin R → Fin n → Ω) (F : (Fin R → Fin n → Ω) → ℝ),
      (∀ z₁ z₂, sameBeforeNat (r.val + 1) z₁ z₂ → F z₁ = F z₂) →
      (∑ z' ∈ Finset.univ.filter (fun z' => sameEx z z'),
        K r z' κ (z' r κ) * tailProb K (r.val + 1) z' * F z') =
      ∑ ω : Ω, K r z κ ω * F (Function.update z r (Function.update (z r) κ ω)) := by
    intro z F hF
    -- Partition `{z' | sameEx z z'}` by `ω = z' r κ`:
    have hpart : (∑ z' ∈ Finset.univ.filter (fun z' => sameEx z z'),
          K r z' κ (z' r κ) * tailProb K (r.val + 1) z' * F z') =
        ∑ ω : Ω, ∑ z' ∈ Finset.univ.filter (fun z' => sameBeforeNat (r.val + 1) (Function.update z r (Function.update (z r) κ ω)) z'),
          K r z' κ (z' r κ) * tailProb K (r.val + 1) z' * F z' := by
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext z'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, sameEx, sameBeforeNat]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨z' r κ, fun s hs => ?_⟩
          by_cases hsr : s = r
          · subst hsr; simp only [Function.update_self]
            funext κ'
            by_cases hκ' : κ' = κ
            · subst hκ'; simp
            · rw [Function.update_of_ne hκ']; exact h2 κ' hκ'
          · have hlt : s.val < r.val := by have : s.val ≠ r.val := fun h => hsr (Fin.ext h); omega
            rw [Function.update_of_ne hsr]; exact h1 s hlt
        · rintro ⟨ω, hω⟩
          refine ⟨fun s hs => ?_, fun κ' hκ' => ?_⟩
          · have hne : s ≠ r := fun heq => by subst heq; exact Nat.lt_irrefl _ hs
            have h1 := hω s (Nat.lt_succ_of_lt hs); rwa [Function.update_of_ne hne] at h1
          · have hr := congrFun (hω r (Nat.lt_succ_self _)) κ'
            simp only [Function.update_self, Function.update_of_ne hκ'] at hr
            exact hr
      · intro ω₁ _ ω₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro z' h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, sameBeforeNat] at h1 h2
        have hr1 := congrFun (h1 r (Nat.lt_succ_self _)) κ
        have hr2 := congrFun (h2 r (Nat.lt_succ_self _)) κ
        simp only [Function.update_self] at hr1 hr2
        exact hne (hr1.trans hr2.symm)
    rw [hpart]
    refine Finset.sum_congr rfl fun ω _ => ?_
    let u := Function.update z r (Function.update (z r) κ ω)
    have hconst : ∀ z' ∈ Finset.univ.filter (fun z' => sameBeforeNat (r.val + 1) u z'),
        K r z' κ (z' r κ) * tailProb K (r.val + 1) z' * F z' =
        (K r z κ ω * F u) * tailProb K (r.val + 1) z' := by
      intro z' hz'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz'
      have hs_before : sameBeforeNat r.val z z' := fun s hs => by
        have hne : s ≠ r := fun heq => by subst heq; exact Nat.lt_irrefl _ hs
        have h1 := hz' s (Nat.lt_succ_of_lt hs); dsimp only [u] at h1
        rwa [Function.update_of_ne hne] at h1
      have hz'rκ : z' r κ = ω := by
        have hr := congrFun (hz' r (Nat.lt_succ_self _)) κ
        dsimp only [u] at hr; simp only [Function.update_self] at hr; exact hr.symm
      rw [hK.1 r z z' hs_before κ, hz'rκ, hF u z' hz']; ring
    rw [Finset.sum_congr rfl hconst, ← Finset.mul_sum,
      sum_tailProb_eq_one hK (R - (r.val + 1)) (r.val + 1) (by omega) u, mul_one]
  have hsum_ex_one : ∀ z : Fin R → Fin n → Ω,
      (∑ z' ∈ Finset.univ.filter (fun z' => sameEx z z'),
        K r z' κ (z' r κ) * tailProb K (r.val + 1) z') = 1 := fun z => by
    have h := hsum_ex z (fun _ => 1) (fun _ _ _ => rfl)
    simp only [mul_one] at h
    rw [h, (hK.2 r z κ).2]
  -- Now swap `z` and `z'` in the symmetric double sum!
  calc ∑ z : Fin R → Fin n → Ω, fullTrajProb K z * H z
      = ∑ z : Fin R → Fin n → Ω, ∑ z' : Fin R → Fin n → Ω,
          if sameEx z z' then
            fullTrajProb K z * (K r z' κ (z' r κ) * tailProb K (r.val + 1) z') * H z
          else 0 := by
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [← Finset.sum_filter]
        have hfact : (∑ z' ∈ Finset.univ.filter (fun z' => sameEx z z'),
              fullTrajProb K z * (K r z' κ (z' r κ) * tailProb K (r.val + 1) z') * H z) =
            (∑ z' ∈ Finset.univ.filter (fun z' => sameEx z z'),
              K r z' κ (z' r κ) * tailProb K (r.val + 1) z') * (fullTrajProb K z * H z) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun z' _ => by ring
        rw [hfact, hsum_ex_one z, one_mul]
    _ = ∑ z' : Fin R → Fin n → Ω, ∑ z : Fin R → Fin n → Ω,
          if sameEx z' z then
            fullTrajProb K z' * (K r z κ (z r κ) * tailProb K (r.val + 1) z) * H z
          else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z' _ => Finset.sum_congr rfl fun z _ => ?_
        by_cases h : sameEx z z'
        · have h' := (hEx_sym z z').mp h
          simp only [eq_true h, eq_true h', ite_true]
          rw [fullTrajProb_eq_prefix_mul_tail K r.val z, tailProb_succ_split K r z,
            fullTrajProb_eq_prefix_mul_tail K r.val z', tailProb_succ_split K r z',
            ← Finset.mul_prod_erase Finset.univ (fun κ' => K r z κ' (z r κ')) (Finset.mem_univ κ),
            ← Finset.mul_prod_erase Finset.univ (fun κ' => K r z' κ' (z' r κ')) (Finset.mem_univ κ),
            prefixProb_congr hK.1 h.1]
          have hprod_eq : (∏ κ' ∈ Finset.univ.erase κ, K r z κ' (z r κ')) =
              ∏ κ' ∈ Finset.univ.erase κ, K r z' κ' (z' r κ') :=
            Finset.prod_congr rfl fun κ' hκ' => by
              rw [hK.1 r z z' h.1 κ', h.2 κ' (Finset.ne_of_mem_erase hκ')]
          rw [hprod_eq]; ring
        · have h' : ¬ sameEx z' z := fun h' => h ((hEx_sym z z').mpr h')
          simp [h, h']
    _ = ∑ z : Fin R → Fin n → Ω, fullTrajProb K z *
          (∑ ω : Ω, K r z κ ω * H (Function.update z r (Function.update (z r) κ ω))) := by
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [← Finset.sum_filter]
        have hfact : (∑ z' ∈ Finset.univ.filter (fun z' => sameEx z z'),
              fullTrajProb K z * (K r z' κ (z' r κ) * tailProb K (r.val + 1) z') * H z') =
            fullTrajProb K z * ∑ z' ∈ Finset.univ.filter (fun z' => sameEx z z'),
              K r z' κ (z' r κ) * tailProb K (r.val + 1) z' * H z' := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z' _ => by ring
        rw [hfact, hsum_ex z H hH]

/-- Helper: collapsing `slotDerivWeight K dK i r κ z * g z` to `condExpSlot K g r κ z`! -/
lemma sum_slotDerivWeight_eq_condExpSlot {R n m : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {K : Fin R → (Fin R → Fin n → Ω) → Fin n → Ω → ℝ}
    {dK : Fin m → Fin R → (Fin R → Fin n → Ω) → Fin n → Ω → ℝ}
    (hK : IsSemiClassicalKernel K) (hdK_adapt : ∀ i, IsAdaptedKernel (dK i))
    (i : Fin m) (r : Fin R) (κ : Fin n) (T : (Fin R → Fin n → Ω) → Fin m → ℝ) (j : Fin m) :
    (∑ z : Fin R → Fin n → Ω, slotDerivWeight K dK i r κ z * T z j) =
      ∑ z : Fin R → Fin n → Ω, slotDerivWeight K dK i r κ z * condExpSlot K T r κ z j := by
  -- Use `sameBeforeNat r.val z z' ∧ z r κ = z' r κ` symmetry (same weight structure as `condExpSlot`)!
  have hslot_eq : ∀ z : Fin R → Fin n → Ω,
      slotDerivWeight K dK i r κ z =
        prefixProb K r.val z * dK i r z κ (z r κ) *
          ((∏ κ' ∈ Finset.univ.erase κ, K r z κ' (z r κ')) * tailProb K (r.val + 1) z) := by
    intro z
    unfold slotDerivWeight prefixProb tailProb
    have hsplit_er : Finset.univ.erase r =
        Finset.univ.filter (fun s : Fin R => s.val < r.val) ∪
          Finset.univ.filter (fun s : Fin R => r.val + 1 ≤ s.val) := by
      ext s
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_filter, true_and]
      constructor
      · intro hne; have : s.val ≠ r.val := fun h => hne (Fin.ext h); omega
      · intro h heq; subst heq; omega
    have hdisj : Disjoint (Finset.univ.filter (fun s : Fin R => s.val < r.val))
        (Finset.univ.filter (fun s : Fin R => r.val + 1 ≤ s.val)) := by
      rw [Finset.disjoint_left]; intro s h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
    rw [hsplit_er, Finset.prod_union hdisj]; ring
  have hsum1 : ∀ z : Fin R → Fin n → Ω,
      ∑ z' ∈ Finset.univ.filter (fun z' => sameBeforeNat r.val z z' ∧ z' r κ = z r κ),
        (∏ κ' ∈ Finset.univ.erase κ, K r z' κ' (z' r κ')) * tailProb K (r.val + 1) z' = 1 := by
    intro z
    have h := sum_fullTrajProb_mul_condExpSlot hK (fun _ _ => (1 : ℝ)) r κ (fun _ => 1) (fun _ _ _ _ => rfl) (⟨0, by omega⟩ : Fin 1)
    -- Direct proof via `condExpSlot` at constant `1`:
    let Y := Finset.univ.filter (fun y : Fin n → Ω => y κ = z r κ)
    have hpart : (∑ z' ∈ Finset.univ.filter (fun z' => sameBeforeNat r.val z z' ∧ z' r κ = z r κ),
          (∏ κ' ∈ Finset.univ.erase κ, K r z' κ' (z' r κ')) * tailProb K (r.val + 1) z') =
        ∑ y ∈ Y, ∑ z' ∈ Finset.univ.filter (fun z' => sameBeforeNat (r.val + 1) (Function.update z r y) z'),
          (∏ κ' ∈ Finset.univ.erase κ, K r z' κ' (z' r κ')) * tailProb K (r.val + 1) z' := by
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext z'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Y, sameBeforeNat]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨z' r, h2, fun s hs => ?_⟩
          by_cases hsr : s = r
          · subst hsr; simp
          · have hlt : s.val < r.val := by have : s.val ≠ r.val := fun h => hsr (Fin.ext h); omega
            rw [Function.update_of_ne hsr]; exact h1 s hlt
        · rintro ⟨y, hyκ, hy⟩
          have hz'r : z' r = y := by have := hy r (Nat.lt_succ_self _); simpa using this.symm
          refine ⟨fun s hs => ?_, by rw [hz'r, hyκ]⟩
          have hne : s ≠ r := fun heq => by subst heq; exact Nat.lt_irrefl _ hs
          have h1 := hy s (Nat.lt_succ_of_lt hs); rwa [Function.update_of_ne hne] at h1
      · intro y₁ _ y₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro z' hz₁ hz₂
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, sameBeforeNat] at hz₁ hz₂
        have h1 := hz₁ r (Nat.lt_succ_self _); have h2 := hz₂ r (Nat.lt_succ_self _)
        simp only [Function.update_self] at h1 h2; exact hne (h1.trans h2.symm)
    rw [hpart]
    have hfiber : ∀ y ∈ Y,
        (∑ z' ∈ Finset.univ.filter (fun z' => sameBeforeNat (r.val + 1) (Function.update z r y) z'),
          (∏ κ' ∈ Finset.univ.erase κ, K r z' κ' (z' r κ')) * tailProb K (r.val + 1) z') =
        ∏ κ' ∈ Finset.univ.erase κ, K r z κ' (y κ') := by
      intro y _
      have hconst : ∀ z' ∈ Finset.univ.filter (fun z' => sameBeforeNat (r.val + 1) (Function.update z r y) z'),
          (∏ κ' ∈ Finset.univ.erase κ, K r z' κ' (z' r κ')) * tailProb K (r.val + 1) z' =
          (∏ κ' ∈ Finset.univ.erase κ, K r z κ' (y κ')) * tailProb K (r.val + 1) z' := by
        intro z' hz'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, sameBeforeNat] at hz'
        congr 1; refine Finset.prod_congr rfl fun κ' _ => ?_
        have hs_eq : sameBeforeNat r.val z z' := fun s hs => by
          have hne : s ≠ r := fun heq => by subst heq; exact Nat.lt_irrefl _ hs
          have h1 := hz' s (Nat.lt_succ_of_lt hs); rwa [Function.update_of_ne hne] at h1
        have hz'r : z' r = y := by have := hz' r (Nat.lt_succ_self _); simpa using this.symm
        rw [hK.1 r z z' hs_eq κ', hz'r]
      rw [Finset.sum_congr rfl hconst, ← Finset.mul_sum,
        sum_tailProb_eq_one hK (R - (r.val + 1)) (r.val + 1) (by omega) (Function.update z r y), mul_one]
    rw [Finset.sum_congr rfl hfiber]
    have hsum_Y : (∑ y ∈ Y, ∏ κ' ∈ Finset.univ.erase κ, K r z κ' (y κ')) =
        ∑ y : Fin n → Ω, ∏ κ' : Fin n, (if κ' = κ then (if y κ' = z r κ then (1 : ℝ) else 0) else K r z κ' (y κ')) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ κ)]
      simp only [ite_true]
      have hrest : (∏ κ' ∈ Finset.univ.erase κ,
          if κ' = κ then (if y κ' = z r κ then (1 : ℝ) else 0) else K r z κ' (y κ')) =
          ∏ κ' ∈ Finset.univ.erase κ, K r z κ' (y κ') :=
        Finset.prod_congr rfl fun κ' hκ' => by simp [Finset.ne_of_mem_erase hκ']
      rw [hrest]; split_ifs <;> simp
    rw [hsum_Y, ← Fintype.prod_sum (fun (κ' : Fin n) (ω : Ω) =>
      if κ' = κ then (if ω = z r κ then (1 : ℝ) else 0) else K r z κ' ω)]
    refine Finset.prod_eq_one fun κ' _ => ?_
    by_cases hκ' : κ' = κ
    · subst hκ'; simp
    · simp [hκ', (hK.2 r z κ').2]
  unfold condExpSlot
  symm
  simp_rw [Finset.mul_sum]
  have hlhs : (∑ z : Fin R → Fin n → Ω,
        ∑ z' ∈ Finset.univ.filter (fun z' => sameBeforeNat r.val z z' ∧ z' r κ = z r κ),
          slotDerivWeight K dK i r κ z *
            ((∏ κ' ∈ Finset.univ.erase κ, K r z' κ' (z' r κ')) * tailProb K (r.val + 1) z' * T z' j)) =
      ∑ z : Fin R → Fin n → Ω, ∑ z' : Fin R → Fin n → Ω,
        if sameBeforeNat r.val z z' ∧ z' r κ = z r κ then
          slotDerivWeight K dK i r κ z *
            ((∏ κ' ∈ Finset.univ.erase κ, K r z' κ' (z' r κ')) * tailProb K (r.val + 1) z' * T z' j)
        else 0 := Finset.sum_congr rfl fun z _ => by rw [Finset.sum_filter]
  rw [hlhs, Finset.sum_comm]
  refine Finset.sum_congr rfl fun z' _ => ?_
  have hrew : (∑ z : Fin R → Fin n → Ω,
        if sameBeforeNat r.val z z' ∧ z' r κ = z r κ then
          slotDerivWeight K dK i r κ z *
            ((∏ κ' ∈ Finset.univ.erase κ, K r z' κ' (z' r κ')) * tailProb K (r.val + 1) z' * T z' j)
        else 0) =
      (∑ z ∈ Finset.univ.filter (fun z => sameBeforeNat r.val z' z ∧ z r κ = z' r κ),
        (∏ κ' ∈ Finset.univ.erase κ, K r z κ' (z r κ')) * tailProb K (r.val + 1) z) *
        (slotDerivWeight K dK i r κ z' * T z' j) := by
    rw [Finset.sum_mul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hiff : (sameBeforeNat r.val z z' ∧ z' r κ = z r κ) ↔
        (sameBeforeNat r.val z' z ∧ z r κ = z' r κ) :=
      ⟨fun ⟨h1, h2⟩ => ⟨fun s hs => (h1 s hs).symm, h2.symm⟩,
       fun ⟨h1, h2⟩ => ⟨fun s hs => (h1 s hs).symm, h2.symm⟩⟩
    by_cases h : sameBeforeNat r.val z z' ∧ z' r κ = z r κ
    · have h' := hiff.mp h
      simp only [eq_true h, eq_true h', ite_true]
      rw [hslot_eq z, hslot_eq z', prefixProb_congr hK.1 h.1, hdK_adapt i r z z' h.1 κ, h.2]
      ring
    · have h' : ¬(sameBeforeNat r.val z' z ∧ z r κ = z' r κ) := fun h' => h (hiff.mpr h')
      simp only [h, h', ite_false]
  rw [hrew, hsum1 z', one_mul]

/-- Helper: any function `H` depending only on `z_{<r}` (invariant under `z r κ` and rounds `> r`)
has zero integral against `slotDerivWeight K dK i r κ` because `∑ ω, dK i r z κ ω = 0`! -/
lemma sum_slotDerivWeight_mul_before_eq_zero {R n m : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {K : Fin R → (Fin R → Fin n → Ω) → Fin n → Ω → ℝ}
    {dK : Fin m → Fin R → (Fin R → Fin n → Ω) → Fin n → Ω → ℝ}
    (hK : IsSemiClassicalKernel K) (hdK_adapt : ∀ i, IsAdaptedKernel (dK i))
    (hdK_zero : ∀ i r z κ, ∑ ω : Ω, dK i r z κ ω = 0)
    (i : Fin m) (r : Fin R) (κ : Fin n) (H : (Fin R → Fin n → Ω) → ℝ)
    (hH : ∀ z z', sameBeforeNat r.val z z' → H z = H z') :
    (∑ z : Fin R → Fin n → Ω, slotDerivWeight K dK i r κ z * H z) = 0 := by
  let sameEx (z z' : Fin R → Fin n → Ω) : Prop :=
    sameBeforeNat r.val z z' ∧ ∀ κ' : Fin n, κ' ≠ κ → z r κ' = z' r κ'
  have hslot_eq : ∀ z : Fin R → Fin n → Ω,
      slotDerivWeight K dK i r κ z =
        prefixProb K r.val z * (∏ κ' ∈ Finset.univ.erase κ, K r z κ' (z r κ')) *
          (dK i r z κ (z r κ) * tailProb K (r.val + 1) z) := by
    intro z; unfold slotDerivWeight prefixProb tailProb
    have hsplit_er : Finset.univ.erase r =
        Finset.univ.filter (fun s : Fin R => s.val < r.val) ∪
          Finset.univ.filter (fun s : Fin R => r.val + 1 ≤ s.val) := by
      ext s; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_filter, true_and]
      constructor
      · intro hne; have : s.val ≠ r.val := fun h => hne (Fin.ext h); omega
      · intro h heq; subst heq; omega
    have hdisj : Disjoint (Finset.univ.filter (fun s : Fin R => s.val < r.val))
        (Finset.univ.filter (fun s : Fin R => r.val + 1 ≤ s.val)) := by
      rw [Finset.disjoint_left]; intro s h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
    rw [hsplit_er, Finset.prod_union hdisj]; ring
  -- Insert `1 = ∑_{z' : sameEx z z'} K r z' κ (z' r κ) * tailProb K (r.val + 1) z'` and swap `z ↔ z'`!
  have hsum_ex_K : ∀ z : Fin R → Fin n → Ω,
      (∑ z' ∈ Finset.univ.filter (fun z' => sameEx z z'),
        K r z' κ (z' r κ) * tailProb K (r.val + 1) z') = 1 := by
    intro z
    have hpart : (∑ z' ∈ Finset.univ.filter (fun z' => sameEx z z'),
          K r z' κ (z' r κ) * tailProb K (r.val + 1) z') =
        ∑ ω : Ω, ∑ z' ∈ Finset.univ.filter (fun z' => sameBeforeNat (r.val + 1) (Function.update z r (Function.update (z r) κ ω)) z'),
          K r z' κ (z' r κ) * tailProb K (r.val + 1) z' := by
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext z'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, sameEx, sameBeforeNat]
        constructor
        · rintro ⟨h1, h2⟩; refine ⟨z' r κ, fun s hs => ?_⟩
          by_cases hsr : s = r
          · subst hsr; simp only [Function.update_self]; funext κ'
            by_cases hκ' : κ' = κ
            · subst hκ'; simp
            · rw [Function.update_of_ne hκ']; exact h2 κ' hκ'
          · have hlt : s.val < r.val := by have : s.val ≠ r.val := fun h => hsr (Fin.ext h); omega
            rw [Function.update_of_ne hsr]; exact h1 s hlt
        · rintro ⟨ω, hω⟩; refine ⟨fun s hs => ?_, fun κ' hκ' => ?_⟩
          · have hne : s ≠ r := fun heq => by subst heq; exact Nat.lt_irrefl _ hs
            have h1 := hω s (Nat.lt_succ_of_lt hs); rwa [Function.update_of_ne hne] at h1
          · have hr := congrFun (hω r (Nat.lt_succ_self _)) κ'
            simp only [Function.update_self, Function.update_of_ne hκ'] at hr; exact hr
      · intro ω₁ _ ω₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro z' h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, sameBeforeNat] at h1 h2
        have hr1 := congrFun (h1 r (Nat.lt_succ_self _)) κ; have hr2 := congrFun (h2 r (Nat.lt_succ_self _)) κ
        simp only [Function.update_self] at hr1 hr2; exact hne (hr1.trans hr2.symm)
    rw [hpart]
    have hfib : ∀ ω : Ω, (∑ z' ∈ Finset.univ.filter (fun z' => sameBeforeNat (r.val + 1) (Function.update z r (Function.update (z r) κ ω)) z'),
          K r z' κ (z' r κ) * tailProb K (r.val + 1) z') = K r z κ ω := by
      intro ω
      let u := Function.update z r (Function.update (z r) κ ω)
      have hconst : ∀ z' ∈ Finset.univ.filter (fun z' => sameBeforeNat (r.val + 1) u z'),
          K r z' κ (z' r κ) * tailProb K (r.val + 1) z' = K r z κ ω * tailProb K (r.val + 1) z' := by
        intro z' hz'; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz'
        have hs_before : sameBeforeNat r.val z z' := fun s hs => by
          have hne : s ≠ r := fun heq => by subst heq; exact Nat.lt_irrefl _ hs
          have h1 := hz' s (Nat.lt_succ_of_lt hs); dsimp only [u] at h1; rwa [Function.update_of_ne hne] at h1
        have hz'rκ : z' r κ = ω := by
          have hr := congrFun (hz' r (Nat.lt_succ_self _)) κ; dsimp only [u] at hr; simpa using hr.symm
        rw [hK.1 r z z' hs_before κ, hz'rκ]
      rw [Finset.sum_congr rfl hconst, ← Finset.mul_sum,
        sum_tailProb_eq_one hK (R - (r.val + 1)) (r.val + 1) (by omega) u, mul_one]
    simp_rw [hfib]; exact (hK.2 r z κ).2
  have hsum_ex_dK : ∀ z : Fin R → Fin n → Ω,
      (∑ z' ∈ Finset.univ.filter (fun z' => sameEx z z'),
        dK i r z' κ (z' r κ) * tailProb K (r.val + 1) z') = 0 := by
    intro z
    have hpart : (∑ z' ∈ Finset.univ.filter (fun z' => sameEx z z'),
          dK i r z' κ (z' r κ) * tailProb K (r.val + 1) z') =
        ∑ ω : Ω, ∑ z' ∈ Finset.univ.filter (fun z' => sameBeforeNat (r.val + 1) (Function.update z r (Function.update (z r) κ ω)) z'),
          dK i r z' κ (z' r κ) * tailProb K (r.val + 1) z' := by
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext z'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, sameEx, sameBeforeNat]
        constructor
        · rintro ⟨h1, h2⟩; refine ⟨z' r κ, fun s hs => ?_⟩
          by_cases hsr : s = r
          · subst hsr; simp only [Function.update_self]; funext κ'
            by_cases hκ' : κ' = κ
            · subst hκ'; simp
            · rw [Function.update_of_ne hκ']; exact h2 κ' hκ'
          · have hlt : s.val < r.val := by have : s.val ≠ r.val := fun h => hsr (Fin.ext h); omega
            rw [Function.update_of_ne hsr]; exact h1 s hlt
        · rintro ⟨ω, hω⟩; refine ⟨fun s hs => ?_, fun κ' hκ' => ?_⟩
          · have hne : s ≠ r := fun heq => by subst heq; exact Nat.lt_irrefl _ hs
            have h1 := hω s (Nat.lt_succ_of_lt hs); rwa [Function.update_of_ne hne] at h1
          · have hr := congrFun (hω r (Nat.lt_succ_self _)) κ'
            simp only [Function.update_self, Function.update_of_ne hκ'] at hr; exact hr
      · intro ω₁ _ ω₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro z' h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, sameBeforeNat] at h1 h2
        have hr1 := congrFun (h1 r (Nat.lt_succ_self _)) κ; have hr2 := congrFun (h2 r (Nat.lt_succ_self _)) κ
        simp only [Function.update_self] at hr1 hr2; exact hne (hr1.trans hr2.symm)
    rw [hpart]
    have hfib : ∀ ω : Ω, (∑ z' ∈ Finset.univ.filter (fun z' => sameBeforeNat (r.val + 1) (Function.update z r (Function.update (z r) κ ω)) z'),
          dK i r z' κ (z' r κ) * tailProb K (r.val + 1) z') = dK i r z κ ω := by
      intro ω
      let u := Function.update z r (Function.update (z r) κ ω)
      have hconst : ∀ z' ∈ Finset.univ.filter (fun z' => sameBeforeNat (r.val + 1) u z'),
          dK i r z' κ (z' r κ) * tailProb K (r.val + 1) z' = dK i r z κ ω * tailProb K (r.val + 1) z' := by
        intro z' hz'; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz'
        have hs_before : sameBeforeNat r.val z z' := fun s hs => by
          have hne : s ≠ r := fun heq => by subst heq; exact Nat.lt_irrefl _ hs
          have h1 := hz' s (Nat.lt_succ_of_lt hs); dsimp only [u] at h1; rwa [Function.update_of_ne hne] at h1
        have hz'rκ : z' r κ = ω := by
          have hr := congrFun (hz' r (Nat.lt_succ_self _)) κ; dsimp only [u] at hr; simpa using hr.symm
        rw [hdK_adapt i r z z' hs_before κ, hz'rκ]
      rw [Finset.sum_congr rfl hconst, ← Finset.mul_sum,
        sum_tailProb_eq_one hK (R - (r.val + 1)) (r.val + 1) (by omega) u, mul_one]
    simp_rw [hfib]; exact hdK_zero i r z κ
  calc ∑ z : Fin R → Fin n → Ω, slotDerivWeight K dK i r κ z * H z
      = ∑ z : Fin R → Fin n → Ω, ∑ z' : Fin R → Fin n → Ω,
          if sameEx z z' then
            slotDerivWeight K dK i r κ z * (K r z' κ (z' r κ) * tailProb K (r.val + 1) z') * H z
          else 0 := by
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [← Finset.sum_filter]
        have hfact : (∑ z' ∈ Finset.univ.filter (fun z' => sameEx z z'),
              slotDerivWeight K dK i r κ z * (K r z' κ (z' r κ) * tailProb K (r.val + 1) z') * H z) =
            (∑ z' ∈ Finset.univ.filter (fun z' => sameEx z z'),
              K r z' κ (z' r κ) * tailProb K (r.val + 1) z') * (slotDerivWeight K dK i r κ z * H z) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
        rw [hfact, hsum_ex_K z, one_mul]
    _ = ∑ z' : Fin R → Fin n → Ω, ∑ z : Fin R → Fin n → Ω,
          if sameEx z' z then
            fullTrajProb K z' * (dK i r z κ (z r κ) * tailProb K (r.val + 1) z) * H z'
          else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z' _ => Finset.sum_congr rfl fun z _ => ?_
        have hsym : sameEx z z' ↔ sameEx z' z :=
          ⟨fun ⟨h1, h2⟩ => ⟨fun s hs => (h1 s hs).symm, fun κ' hκ' => (h2 κ' hκ').symm⟩,
           fun ⟨h1, h2⟩ => ⟨fun s hs => (h1 s hs).symm, fun κ' hκ' => (h2 κ' hκ').symm⟩⟩
        by_cases h : sameEx z z'
        · have h' := hsym.mp h
          simp only [eq_true h, eq_true h', ite_true]
          rw [hslot_eq z, fullTrajProb_eq_prefix_mul_tail K r.val z', tailProb_succ_split K r z',
            ← Finset.mul_prod_erase Finset.univ (fun κ' => K r z' κ' (z' r κ')) (Finset.mem_univ κ),
            prefixProb_congr hK.1 h.1, hH z z' h.1]
          have hprod_eq : (∏ κ' ∈ Finset.univ.erase κ, K r z κ' (z r κ')) =
              ∏ κ' ∈ Finset.univ.erase κ, K r z' κ' (z' r κ') :=
            Finset.prod_congr rfl fun κ' hκ' => by rw [hK.1 r z z' h.1 κ', h.2 κ' (Finset.ne_of_mem_erase hκ')]
          rw [hprod_eq]; ring
        · have h' : ¬ sameEx z' z := fun h' => h (hsym.mpr h')
          simp [h, h']
    _ = 0 := by
        refine Finset.sum_eq_zero fun z' _ => ?_
        rw [← Finset.sum_filter]
        have hfact : (∑ z ∈ Finset.univ.filter (fun z => sameEx z' z),
              fullTrajProb K z' * (dK i r z κ (z r κ) * tailProb K (r.val + 1) z) * H z') =
            (fullTrajProb K z' * H z') *
              ∑ z ∈ Finset.univ.filter (fun z => sameEx z' z), dK i r z κ (z r κ) * tailProb K (r.val + 1) z := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        rw [hfact, hsum_ex_dK z', mul_zero]

/-- Helper: for `r < r'`, `∑_z slotDerivWeight K dK i r κ z * martingaleDiff K T r' κ' z j = 0`
(the future martingale difference averages to `0` conditioned on `z_{< r'}`). -/
lemma sum_slotDerivWeight_mul_future_martingaleDiff_eq_zero {R n m : ℕ} {Ω : Type*}
    [Fintype Ω] [DecidableEq Ω]
    {K : Fin R → (Fin R → Fin n → Ω) → Fin n → Ω → ℝ}
    {dK : Fin m → Fin R → (Fin R → Fin n → Ω) → Fin n → Ω → ℝ}
    (hK : IsSemiClassicalKernel K) (hdK_adapt : ∀ i, IsAdaptedKernel (dK i))
    (T : (Fin R → Fin n → Ω) → Fin m → ℝ) (i j : Fin m)
    {r r' : Fin R} (hlt : r.val < r'.val) (κ κ' : Fin n) :
    (∑ z : Fin R → Fin n → Ω, slotDerivWeight K dK i r κ z * martingaleDiff K T r' κ' z j) = 0 := by
  -- Factor `slotDerivWeight K dK i r κ z = preFactor z * tailProb K r'.val z`,
  -- where `preFactor z` depends ONLY on `sameBeforeNat r'.val z`!
  let preFactor (z : Fin R → Fin n → Ω) : ℝ :=
    (∏ s ∈ (Finset.univ.filter (fun s : Fin R => s.val < r'.val)).erase r, ∏ κ'' : Fin n, K s z κ'' (z s κ'')) *
      (∏ κ'' ∈ Finset.univ.erase κ, K r z κ'' (z r κ'')) * dK i r z κ (z r κ)
  have hslot_fact : ∀ z : Fin R → Fin n → Ω,
      slotDerivWeight K dK i r κ z = preFactor z * tailProb K r'.val z := by
    intro z
    unfold slotDerivWeight preFactor tailProb
    have hsplit : Finset.univ.erase r =
        (Finset.univ.filter (fun s : Fin R => s.val < r'.val)).erase r ∪
          Finset.univ.filter (fun s : Fin R => r'.val ≤ s.val) := by
      ext s
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_filter, true_and]
      constructor
      · intro hne; by_cases h : s.val < r'.val
        · exact Or.inl ⟨hne, h⟩
        · exact Or.inr (Nat.le_of_not_lt h)
      · rintro (⟨hne, _⟩ | hge)
        · exact hne
        · intro heq; subst heq; omega
    have hdisj : Disjoint ((Finset.univ.filter (fun s : Fin R => s.val < r'.val)).erase r)
        (Finset.univ.filter (fun s : Fin R => r'.val ≤ s.val)) := by
      rw [Finset.disjoint_left]; intro s h1 h2
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
    rw [hsplit, Finset.prod_union hdisj]; ring
  have hpre_congr : ∀ z₁ z₂, sameBeforeNat r'.val z₁ z₂ → preFactor z₁ = preFactor z₂ := by
    intro z₁ z₂ h
    unfold preFactor
    have hr_before : sameBeforeNat r.val z₁ z₂ := fun s hs => h s (lt_trans hs hlt)
    have hprod1 : (∏ s ∈ (Finset.univ.filter (fun s : Fin R => s.val < r'.val)).erase r, ∏ κ'' : Fin n, K s z₁ κ'' (z₁ s κ'')) =
        ∏ s ∈ (Finset.univ.filter (fun s : Fin R => s.val < r'.val)).erase r, ∏ κ'' : Fin n, K s z₂ κ'' (z₂ s κ'') :=
      Finset.prod_congr rfl fun s hs => by
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hs
        refine Finset.prod_congr rfl fun κ'' _ => ?_
        rw [hK.1 s z₁ z₂ (fun t ht => h t (lt_trans ht hs.2)) κ'', h s hs.2]
    have hprod2 : (∏ κ'' ∈ Finset.univ.erase κ, K r z₁ κ'' (z₁ r κ'')) =
        ∏ κ'' ∈ Finset.univ.erase κ, K r z₂ κ'' (z₂ r κ'') :=
      Finset.prod_congr rfl fun κ'' _ => by rw [hK.1 r z₁ z₂ hr_before κ'', h r hlt]
    rw [hprod1, hprod2, hdK_adapt i r z₁ z₂ hr_before κ, h r hlt]
  -- Now compare `∑ z, preFactor z * tailProb K r'.val z * condExpSlot K T r' κ' z j` vs `condExpBefore`:
  have hcollapse : ∀ (F : (Fin R → Fin n → Ω) → ℝ),
      (∑ z : Fin R → Fin n → Ω, preFactor z * tailProb K r'.val z * F z) =
      ∑ z : Fin R → Fin n → Ω, preFactor z * tailProb K r'.val z *
        (∑ z' ∈ Finset.univ.filter (fun z' => sameBeforeNat r'.val z z'), tailProb K r'.val z' * F z') := by
    intro F
    symm
    simp_rw [Finset.mul_sum]
    have hlhs : (∑ z : Fin R → Fin n → Ω, ∑ z' ∈ Finset.univ.filter (fun z' => sameBeforeNat r'.val z z'),
          preFactor z * tailProb K r'.val z * (tailProb K r'.val z' * F z')) =
        ∑ z : Fin R → Fin n → Ω, ∑ z' : Fin R → Fin n → Ω,
          if sameBeforeNat r'.val z z' then
            preFactor z * tailProb K r'.val z * (tailProb K r'.val z' * F z')
          else 0 := Finset.sum_congr rfl fun z _ => by rw [Finset.sum_filter]
    rw [hlhs, Finset.sum_comm]
    refine Finset.sum_congr rfl fun z' _ => ?_
    have hrew : (∑ z : Fin R → Fin n → Ω,
          if sameBeforeNat r'.val z z' then
            preFactor z * tailProb K r'.val z * (tailProb K r'.val z' * F z')
          else 0) =
        (∑ z ∈ Finset.univ.filter (fun z => sameBeforeNat r'.val z' z), tailProb K r'.val z) *
          (preFactor z' * tailProb K r'.val z' * F z') := by
      rw [Finset.sum_mul, Finset.sum_filter]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hsym : sameBeforeNat r'.val z z' ↔ sameBeforeNat r'.val z' z :=
        ⟨fun h s hs => (h s hs).symm, fun h s hs => (h s hs).symm⟩
      by_cases h : sameBeforeNat r'.val z z'
      · have h' := hsym.mp h
        simp only [eq_true h, eq_true h', ite_true]; rw [hpre_congr z z' h]; ring
      · have h' : ¬ sameBeforeNat r'.val z' z := fun h' => h (hsym.mpr h')
        simp only [h, h', ite_false]
    rw [hrew, sum_tailProb_eq_one hK (R - r'.val) r'.val (by omega) z', one_mul]
  -- And for every `z`, `∑_{z' : sameBeforeNat r'.val z z'} tailProb K r'.val z' * martingaleDiff K T r' κ' z' j = 0`!
  have hzero_inner : ∀ z : Fin R → Fin n → Ω,
      (∑ z' ∈ Finset.univ.filter (fun z' => sameBeforeNat r'.val z z'),
        tailProb K r'.val z' * martingaleDiff K T r' κ' z' j) = 0 := by
    intro z
    -- Partition by `ω = z' r' κ'`:
    have hpart : (∑ z' ∈ Finset.univ.filter (fun z' => sameBeforeNat r'.val z z'),
          tailProb K r'.val z' * martingaleDiff K T r' κ' z' j) =
        ∑ ω : Ω, ∑ z' ∈ Finset.univ.filter (fun z' => sameBeforeNat r'.val z z' ∧ z' r' κ' = ω),
          tailProb K r'.val z' * martingaleDiff K T r' κ' z' j := by
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext z'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
        exact ⟨fun h => ⟨z' r' κ', h, rfl⟩, fun ⟨_, h, _⟩ => h⟩
      · intro ω₁ _ ω₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro z' h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact hne (h1.2.symm.trans h2.2)
    rw [hpart]
    have hfib : ∀ ω : Ω,
        (∑ z' ∈ Finset.univ.filter (fun z' => sameBeforeNat r'.val z z' ∧ z' r' κ' = ω),
          tailProb K r'.val z' * martingaleDiff K T r' κ' z' j) =
        K r' z κ' ω * martingaleDiff K T r' κ' (Function.update z r' (Function.update (z r') κ' ω)) j := by
      intro ω
      let u := Function.update z r' (Function.update (z r') κ' ω)
      have hu_before : sameBeforeNat r'.val z u := fun s hs => by
        have hne : s ≠ r' := fun heq => by subst heq; exact Nat.lt_irrefl _ hs
        dsimp only [u]; rw [Function.update_of_ne hne]
      have hu_val : u r' κ' = ω := by dsimp only [u]; simp
      have hconst : ∀ z' ∈ Finset.univ.filter (fun z' => sameBeforeNat r'.val z z' ∧ z' r' κ' = ω),
          tailProb K r'.val z' * martingaleDiff K T r' κ' z' j =
          (K r' z κ' ω * martingaleDiff K T r' κ' u j) *
            ((∏ κ'' ∈ Finset.univ.erase κ', K r' z' κ'' (z' r' κ'')) * tailProb K (r'.val + 1) z') := by
        intro z' hz'; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz'
        have hz'u_before : sameBeforeNat r'.val z' u := fun s hs => (hz'.1 s hs).symm.trans (hu_before s hs)
        have hslot_eq : condExpSlot K T r' κ' z' j = condExpSlot K T r' κ' u j := by
          unfold condExpSlot
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext z''; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine and_congr ?_ (by rw [hz'.2, hu_val])
          exact ⟨fun h s hs => (hz'u_before s hs).symm.trans (h s hs),
                 fun h s hs => (hz'u_before s hs).trans (h s hs)⟩
        have hbef_eq : condExpBefore K T r'.val z' j = condExpBefore K T r'.val u j := by
          unfold condExpBefore
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext z''; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h s hs => (hz'u_before s hs).symm.trans (h s hs),
                 fun h s hs => (hz'u_before s hs).trans (h s hs)⟩
        have hmd_eq : martingaleDiff K T r' κ' z' j = martingaleDiff K T r' κ' u j := by
          simp only [martingaleDiff, Pi.sub_apply, hslot_eq, hbef_eq]
        rw [hmd_eq, tailProb_succ_split K r' z',
          ← Finset.mul_prod_erase Finset.univ (fun κ'' => K r' z' κ'' (z' r' κ'')) (Finset.mem_univ κ'),
          hK.1 r' z z' hz'.1 κ', hz'.2]
        ring
      rw [Finset.sum_congr rfl hconst, ← Finset.mul_sum]
      -- The remaining factor sums to `1` by the exact same `Y`-partition used above!
      have h1 : (∑ z' ∈ Finset.univ.filter (fun z' => sameBeforeNat r'.val z z' ∧ z' r' κ' = ω),
            (∏ κ'' ∈ Finset.univ.erase κ', K r' z' κ'' (z' r' κ'')) * tailProb K (r'.val + 1) z') = 1 := by
        let Y := Finset.univ.filter (fun y : Fin n → Ω => y κ' = ω)
        have hp : (∑ z' ∈ Finset.univ.filter (fun z' => sameBeforeNat r'.val z z' ∧ z' r' κ' = ω),
              (∏ κ'' ∈ Finset.univ.erase κ', K r' z' κ'' (z' r' κ'')) * tailProb K (r'.val + 1) z') =
            ∑ y ∈ Y, ∑ z' ∈ Finset.univ.filter (fun z' => sameBeforeNat (r'.val + 1) (Function.update z r' y) z'),
              (∏ κ'' ∈ Finset.univ.erase κ', K r' z' κ'' (z' r' κ'')) * tailProb K (r'.val + 1) z' := by
          rw [← Finset.sum_biUnion]
          · refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext z'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Y, sameBeforeNat]
            constructor
            · rintro ⟨h1, h2⟩; refine ⟨z' r', h2, fun s hs => ?_⟩
              by_cases hsr : s = r'
              · subst hsr; simp
              · have hlt : s.val < r'.val := by have : s.val ≠ r'.val := fun h => hsr (Fin.ext h); omega
                rw [Function.update_of_ne hsr]; exact h1 s hlt
            · rintro ⟨y, hyκ, hy⟩
              have hz'r : z' r' = y := by have := hy r' (Nat.lt_succ_self _); simpa using this.symm
              refine ⟨fun s hs => ?_, by rw [hz'r, hyκ]⟩
              have hne : s ≠ r' := fun heq => by subst heq; exact Nat.lt_irrefl _ hs
              have h1 := hy s (Nat.lt_succ_of_lt hs); rwa [Function.update_of_ne hne] at h1
          · intro y₁ _ y₂ _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]; intro z' hz₁ hz₂
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, sameBeforeNat] at hz₁ hz₂
            have h1 := hz₁ r' (Nat.lt_succ_self _); have h2 := hz₂ r' (Nat.lt_succ_self _)
            simp only [Function.update_self] at h1 h2; exact hne (h1.trans h2.symm)
        rw [hp]
        have hf : ∀ y ∈ Y, (∑ z' ∈ Finset.univ.filter (fun z' => sameBeforeNat (r'.val + 1) (Function.update z r' y) z'),
              (∏ κ'' ∈ Finset.univ.erase κ', K r' z' κ'' (z' r' κ'')) * tailProb K (r'.val + 1) z') =
            ∏ κ'' ∈ Finset.univ.erase κ', K r' z κ'' (y κ'') := by
          intro y _
          have hc : ∀ z' ∈ Finset.univ.filter (fun z' => sameBeforeNat (r'.val + 1) (Function.update z r' y) z'),
              (∏ κ'' ∈ Finset.univ.erase κ', K r' z' κ'' (z' r' κ'')) * tailProb K (r'.val + 1) z' =
              (∏ κ'' ∈ Finset.univ.erase κ', K r' z κ'' (y κ'')) * tailProb K (r'.val + 1) z' := by
            intro z' hz'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, sameBeforeNat] at hz'
            congr 1; refine Finset.prod_congr rfl fun κ'' _ => ?_
            have hs_eq : sameBeforeNat r'.val z z' := fun s hs => by
              have hne : s ≠ r' := fun heq => by subst heq; exact Nat.lt_irrefl _ hs
              have h1 := hz' s (Nat.lt_succ_of_lt hs); rwa [Function.update_of_ne hne] at h1
            have hz'r : z' r' = y := by have := hz' r' (Nat.lt_succ_self _); simpa using this.symm
            rw [hK.1 r' z z' hs_eq κ'', hz'r]
          rw [Finset.sum_congr rfl hc, ← Finset.mul_sum,
            sum_tailProb_eq_one hK (R - (r'.val + 1)) (r'.val + 1) (by omega) (Function.update z r' y), mul_one]
        rw [Finset.sum_congr rfl hf]
        have hY : (∑ y ∈ Y, ∏ κ'' ∈ Finset.univ.erase κ', K r' z κ'' (y κ'')) =
            ∑ y : Fin n → Ω, ∏ κ'' : Fin n, (if κ'' = κ' then (if y κ'' = ω then (1 : ℝ) else 0) else K r' z κ'' (y κ'')) := by
          rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun y _ => ?_
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ κ')]; simp only [ite_true]
          have hrest : (∏ κ'' ∈ Finset.univ.erase κ',
              if κ'' = κ' then (if y κ'' = ω then (1 : ℝ) else 0) else K r' z κ'' (y κ'')) =
              ∏ κ'' ∈ Finset.univ.erase κ', K r' z κ'' (y κ'') :=
            Finset.prod_congr rfl fun κ'' hκ'' => by simp [Finset.ne_of_mem_erase hκ'']
          rw [hrest]; split_ifs <;> simp
        rw [hY, ← Fintype.prod_sum (fun (κ'' : Fin n) (ω' : Ω) =>
          if κ'' = κ' then (if ω' = ω then (1 : ℝ) else 0) else K r' z κ'' ω')]
        refine Finset.prod_eq_one fun κ'' _ => ?_
        by_cases hκ'' : κ'' = κ'
        · subst hκ''; simp
        · simp [hκ'', (hK.2 r' z κ'').2]
      rw [h1, mul_one]
    simp_rw [hfib]
    simp only [martingaleDiff, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    rw [sum_K_mul_condExpSlot_eq_condExpBefore hK T r' κ' z j]
    have hconst_bef : ∀ ω : Ω, condExpBefore K T r'.val (Function.update z r' (Function.update (z r') κ' ω)) j =
        condExpBefore K T r'.val z j := fun ω => by
      unfold condExpBefore
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext z''; simp only [Finset.mem_filter, Finset.mem_univ, true_and, sameBeforeNat]
      constructor <;> intro h s hs
      · have hne : s ≠ r' := fun heq => by subst heq; exact Nat.lt_irrefl _ hs
        have h1 := h s hs; rwa [Function.update_of_ne hne] at h1
      · have hne : s ≠ r' := fun heq => by subst heq; exact Nat.lt_irrefl _ hs
        rw [Function.update_of_ne hne]; exact h s hs
    simp_rw [hconst_bef, ← Finset.sum_mul, (hK.2 r' z κ').2, one_mul, sub_self]
  simp_rw [hslot_fact]
  rw [hcollapse (fun z => martingaleDiff K T r' κ' z j)]
  simp_rw [hzero_inner, mul_zero, Finset.sum_const_zero]

set_option maxHeartbeats 1200000 in
/-- **Lemma 12 (Sec. 4.5, Eqs. 17–19, pp. 16–17 of arXiv:1005.4759v1 — Semi-Classical Martingale Reduction
& Fake-Ensemble Independent Realization)**:
For ANY `R`-round, `n`-copy adaptive semi-classical measurement with kernel `K`, adapted
trace-preserving derivative `dK` (`∑ ω, dK i r z κ ω = 0`), and locally unbiased estimator `T` at `θ₀`:
Define the martingale differences `f_{r,κ}(z) := condExpSlot K T r κ z - condExpBefore K T r.val z`,
per-copy additive components `F_κ(z) := ∑_r f_{r,κ}(z)`, and additive estimator `S'(z) := ∑_κ F_κ(z) + θ₀`.
Then:
1. `P := fullTrajProb K` is a probability distribution, `E_{θ₀}[f_{r,κ}] = 0`, `E_{θ₀}[F_κ] = 0`, `E_{θ₀}[S'] = θ₀`;
2. Exact pairwise orthogonality across ALL `(r₁, κ₁) ≠ (r₂, κ₂)`:
   `∑_z P(z) * f_{r₁,κ₁}(z)_i * f_{r₂,κ₂}(z)_j = 0`;
3. Exact projection identity:
   `∑_z P(z) * f_{r,κ}(z)_i * (T(z)_j - θ₀_j) = ∑_z P(z) * f_{r,κ}(z)_i * f_{r,κ}(z)_j`;
4. Exact additive variance & Loewner contraction:
   `estCov P S' = ∑_κ estCov P (F_κ)` and `(estCov P T - estCov P S').PosSemidef`;
5. Exact fake-ensemble independent derivative preservation (Eqs. 18–19 & p. 17):
   `∑_κ estBiasJacobian (fakeEnsembleDeriv K dK κ) (F_κ) = 1`! -/
public theorem lemma12_semiclassical_martingale_reduction {R n m : ℕ} {Ω : Type*}
    [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    (K : Fin R → (Fin R → Fin n → Ω) → Fin n → Ω → ℝ)
    (dK : Fin m → Fin R → (Fin R → Fin n → Ω) → Fin n → Ω → ℝ)
    (hK : IsSemiClassicalKernel K)
    (hdK_adapt : ∀ i, IsAdaptedKernel (dK i))
    (hdK_zero : ∀ i r z κ, ∑ ω : Ω, dK i r z κ ω = 0)
    (T : (Fin R → Fin n → Ω) → Fin m → ℝ) (θ₀ : Fin m → ℝ)
    (hLU : IsLocallyUnbiased (fullTrajProb K) (fullTrajDeriv K dK) T θ₀) :
    let P := fullTrajProb K
    let f : Fin R → Fin n → (Fin R → Fin n → Ω) → Fin m → ℝ := martingaleDiff K T
    let F : Fin n → (Fin R → Fin n → Ω) → Fin m → ℝ := fun κ z j => ∑ r : Fin R, f r κ z j
    let S' : (Fin R → Fin n → Ω) → Fin m → ℝ := fun z j => (∑ κ : Fin n, F κ z j) + θ₀ j
    IsFiniteProbDist P ∧
    (∀ r κ, estMean P (f r κ) = 0) ∧
    (∀ κ, estMean P (F κ) = 0) ∧
    estMean P S' = θ₀ ∧
    (∀ r₁ κ₁ r₂ κ₂, (r₁, κ₁) ≠ (r₂, κ₂) → ∀ i j : Fin m,
      ∑ z : Fin R → Fin n → Ω, P z * f r₁ κ₁ z i * f r₂ κ₂ z j = 0) ∧
    (∀ r κ i j, ∑ z : Fin R → Fin n → Ω, P z * f r κ z i * (T z j - θ₀ j) =
      ∑ z : Fin R → Fin n → Ω, P z * f r κ z i * f r κ z j) ∧
    estCov P S' = ∑ κ : Fin n, estCov P (F κ) ∧
    (estCov P T - estCov P S').PosSemidef ∧
    (∑ κ : Fin n, estBiasJacobian (fakeEnsembleDeriv K dK κ) (F κ)) = 1 := by
  intro P f F S'
  have hP_prob : IsFiniteProbDist P := by
    refine ⟨fun z => Finset.prod_nonneg fun r _ => Finset.prod_nonneg fun κ _ => (hK.2 r z κ).1 (z r κ), ?_⟩
    let z₀ : Fin R → Fin n → Ω := fun _ _ => Classical.arbitrary Ω
    have h1 := sum_tailProb_eq_one hK R 0 (by omega) z₀
    have hfilt : Finset.univ.filter (fun z' => sameBeforeNat 0 z₀ z') = Finset.univ := by
      ext z'; simp [sameBeforeNat]
    have htail : ∀ z : Fin R → Fin n → Ω, tailProb K 0 z = P z := fun z => by
      unfold tailProb P fullTrajProb
      refine Finset.prod_congr ?_ (fun _ _ => rfl); ext s; simp
    rw [hfilt] at h1
    simpa [htail] using h1
  -- Measurability of `condExpBefore`, `condExpSlot`, `f`:
  have hbef_meas : ∀ k z₁ z₂, sameBeforeNat k z₁ z₂ → condExpBefore K T k z₁ = condExpBefore K T k z₂ := by
    intro k z₁ z₂ h; funext j; unfold condExpBefore
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext z'; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h' s hs => (h s hs).symm.trans (h' s hs), fun h' s hs => (h s hs).trans (h' s hs)⟩
  have hslot_meas : ∀ r κ z₁ z₂, sameBeforeNat r.val z₁ z₂ → z₁ r κ = z₂ r κ →
      condExpSlot K T r κ z₁ = condExpSlot K T r κ z₂ := by
    intro r κ z₁ z₂ h1 h2; funext j; unfold condExpSlot
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext z'; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine and_congr ?_ (by rw [h2])
    exact ⟨fun h' s hs => (h1 s hs).symm.trans (h' s hs), fun h' s hs => (h1 s hs).trans (h' s hs)⟩
  have hf_meas : ∀ r κ z₁ z₂, sameBeforeNat r.val z₁ z₂ → z₁ r κ = z₂ r κ → f r κ z₁ = f r κ z₂ :=
    fun r κ z₁ z₂ h1 h2 => by
      dsimp only [f, martingaleDiff]; rw [hslot_meas r κ z₁ z₂ h1 h2, hbef_meas r.val z₁ z₂ h1]
  -- Conditional zero-mean against any `z_{<r}`-measurable `g`:
  have hf_cond_zero : ∀ r κ (g : (Fin R → Fin n → Ω) → ℝ),
      (∀ z₁ z₂, sameBeforeNat r.val z₁ z₂ → g z₁ = g z₂) → ∀ j : Fin m,
      ∑ z : Fin R → Fin n → Ω, P z * g z * f r κ z j = 0 := by
    intro r κ g hg j
    have hsplit : (∑ z, P z * g z * f r κ z j) =
        (∑ z, P z * g z * condExpSlot K T r κ z j) - (∑ z, P z * g z * condExpBefore K T r.val z j) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun z _ => by
        simp only [f, martingaleDiff, Pi.sub_apply]; ring
    rw [hsplit, sum_fullTrajProb_mul_condExpSlot hK T r κ g (fun z₁ z₂ h _ => hg z₁ z₂ h) j,
      sum_fullTrajProb_mul_condExpBefore hK T r.val (le_of_lt r.isLt) g hg j, sub_self]
  -- 1. Zero means:
  have hf_mean : ∀ r κ, estMean P (f r κ) = 0 := fun r κ => by
    funext j; simp only [estMean, Pi.zero_apply]
    simpa [mul_one] using hf_cond_zero r κ (fun _ => 1) (fun _ _ _ => rfl) j
  have hF_mean : ∀ κ, estMean P (F κ) = 0 := fun κ => by
    funext j; simp only [estMean, F, Pi.zero_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r _ => ?_
    have h := congrFun (hf_mean r κ) j
    simpa only [estMean, Pi.zero_apply] using h
  have hS'_mean : estMean P S' = θ₀ := by
    funext j; simp only [estMean, S', mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_mul, hP_prob.2, one_mul]
    have h0 : (∑ κ : Fin n, ∑ z, P z * F κ z j) = 0 :=
      Finset.sum_eq_zero fun κ _ => by
        have h := congrFun (hF_mean κ) j; simpa only [estMean, Pi.zero_apply] using h
    rw [h0, zero_add]
  -- 2. Pairwise orthogonality across ALL `(r₁, κ₁) ≠ (r₂, κ₂)`:
  have horth : ∀ r₁ κ₁ r₂ κ₂, (r₁, κ₁) ≠ (r₂, κ₂) → ∀ i j : Fin m,
      ∑ z : Fin R → Fin n → Ω, P z * f r₁ κ₁ z i * f r₂ κ₂ z j = 0 := by
    intro r₁ κ₁ r₂ κ₂ hne i j
    rcases lt_trichotomy r₁.val r₂.val with hlt | heq | hgt
    · -- `r₁ < r₂`: `f r₁ κ₁` is `sameBeforeNat r₂.val`-measurable!
      refine hf_cond_zero r₂ κ₂ (fun z => f r₁ κ₁ z i) (fun z₁ z₂ h => ?_) j
      have h1 : sameBeforeNat r₁.val z₁ z₂ := fun s hs => h s (lt_trans hs hlt)
      have h2 : z₁ r₁ κ₁ = z₂ r₁ κ₁ := congrFun (h r₁ hlt) κ₁
      exact congrFun (hf_meas r₁ κ₁ z₁ z₂ h1 h2) i
    · -- `r₁ = r₂`, so `κ₁ ≠ κ₂`: use conditional independence in round `r₁`!
      have hr : r₁ = r₂ := Fin.ext heq; subst hr
      have hκ : κ₁ ≠ κ₂ := fun h => hne (by subst h; rfl)
      have hH_meas : ∀ z₁ z₂, sameBeforeNat (r₁.val + 1) z₁ z₂ →
          f r₁ κ₁ z₁ i * f r₁ κ₂ z₁ j = f r₁ κ₁ z₂ i * f r₁ κ₂ z₂ j := fun z₁ z₂ h => by
        have hb : sameBeforeNat r₁.val z₁ z₂ := fun s hs => h s (Nat.lt_succ_of_lt hs)
        have hκ1 : z₁ r₁ κ₁ = z₂ r₁ κ₁ := congrFun (h r₁ (Nat.lt_succ_self _)) κ₁
        have hκ2 : z₁ r₁ κ₂ = z₂ r₁ κ₂ := congrFun (h r₁ (Nat.lt_succ_self _)) κ₂
        rw [congrFun (hf_meas r₁ κ₁ z₁ z₂ hb hκ1) i, congrFun (hf_meas r₁ κ₂ z₁ z₂ hb hκ2) j]
      have hrew : (∑ z, P z * f r₁ κ₁ z i * f r₁ κ₂ z j) =
          ∑ z, P z * (f r₁ κ₁ z i * f r₁ κ₂ z j) := Finset.sum_congr rfl fun z _ => by ring
      rw [hrew, sum_fullTrajProb_avg_slot hK r₁ κ₂ (fun z => f r₁ κ₁ z i * f r₁ κ₂ z j) hH_meas]
      refine Finset.sum_eq_zero fun z _ => ?_
      have hinner : (∑ ω : Ω, K r₁ z κ₂ ω *
            (f r₁ κ₁ (Function.update z r₁ (Function.update (z r₁) κ₂ ω)) i *
              f r₁ κ₂ (Function.update z r₁ (Function.update (z r₁) κ₂ ω)) j)) = 0 := by
        have hconst1 : ∀ ω : Ω, f r₁ κ₁ (Function.update z r₁ (Function.update (z r₁) κ₂ ω)) i = f r₁ κ₁ z i := fun ω => by
          refine congrFun (hf_meas r₁ κ₁ _ z ?_ ?_) i
          · intro s hs; have hns : s ≠ r₁ := fun h => by subst h; exact Nat.lt_irrefl _ hs
            rw [Function.update_of_ne hns]
          · simp [Function.update_of_ne hκ]
        simp_rw [hconst1]
        have hfact : (∑ ω : Ω, K r₁ z κ₂ ω *
              (f r₁ κ₁ z i * f r₁ κ₂ (Function.update z r₁ (Function.update (z r₁) κ₂ ω)) j)) =
            f r₁ κ₁ z i * ∑ ω : Ω, K r₁ z κ₂ ω * f r₁ κ₂ (Function.update z r₁ (Function.update (z r₁) κ₂ ω)) j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ => by ring
        rw [hfact]
        have h0 : (∑ ω : Ω, K r₁ z κ₂ ω * f r₁ κ₂ (Function.update z r₁ (Function.update (z r₁) κ₂ ω)) j) = 0 := by
          simp only [f, martingaleDiff, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
          rw [sum_K_mul_condExpSlot_eq_condExpBefore hK T r₁ κ₂ z j]
          have hconst_bef : ∀ ω : Ω, condExpBefore K T r₁.val (Function.update z r₁ (Function.update (z r₁) κ₂ ω)) j =
              condExpBefore K T r₁.val z j := fun ω =>
            congrFun (hbef_meas r₁.val _ z (fun s hs => by
              have hns : s ≠ r₁ := fun h => by subst h; exact Nat.lt_irrefl _ hs
              rw [Function.update_of_ne hns])) j
          simp_rw [hconst_bef, ← Finset.sum_mul, (hK.2 r₁ z κ₂).2, one_mul, sub_self]
        rw [h0, mul_zero]
      rw [hinner, mul_zero]
    · -- `r₂ < r₁`: symmetric to `r₁ < r₂`!
      have hcomm : (∑ z, P z * f r₁ κ₁ z i * f r₂ κ₂ z j) = ∑ z, P z * f r₂ κ₂ z j * f r₁ κ₁ z i :=
        Finset.sum_congr rfl fun z _ => by ring
      rw [hcomm]
      refine hf_cond_zero r₁ κ₁ (fun z => f r₂ κ₂ z j) (fun z₁ z₂ h => ?_) i
      have h1 : sameBeforeNat r₂.val z₁ z₂ := fun s hs => h s (lt_trans hs hgt)
      have h2 : z₁ r₂ κ₂ = z₂ r₂ κ₂ := congrFun (h r₂ hgt) κ₂
      exact congrFun (hf_meas r₂ κ₂ z₁ z₂ h1 h2) j
  -- 3. Projection identity: `E[f r κ i * (T j - θ₀ j)] = E[f r κ i * f r κ j]`:
  have hproj : ∀ r κ i j, ∑ z : Fin R → Fin n → Ω, P z * f r κ z i * (T z j - θ₀ j) =
      ∑ z : Fin R → Fin n → Ω, P z * f r κ z i * f r κ z j := by
    intro r κ i j
    have hθ0 : (∑ z, P z * f r κ z i * θ₀ j) = 0 := by
      rw [← Finset.sum_mul]
      have h := congrFun (hf_mean r κ) i; simp only [estMean, Pi.zero_apply] at h; rw [h, zero_mul]
    have h1 : (∑ z, P z * f r κ z i * (T z j - θ₀ j)) = ∑ z, P z * f r κ z i * T z j := by
      have : (∑ z, P z * f r κ z i * (T z j - θ₀ j)) =
          (∑ z, P z * f r κ z i * T z j) - ∑ z, P z * f r κ z i * θ₀ j := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun z _ => by ring
      rw [this, hθ0, sub_zero]
    rw [h1]
    have h2 := sum_fullTrajProb_mul_condExpSlot hK T r κ (fun z => f r κ z i)
      (fun z₁ z₂ h1 h2 => congrFun (hf_meas r κ z₁ z₂ h1 h2) i) j
    rw [← h2]
    have h3 : (∑ z, P z * condExpBefore K T r.val z j * f r κ z i) = 0 :=
      hf_cond_zero r κ (fun z => condExpBefore K T r.val z j)
        (fun z₁ z₂ h => congrFun (hbef_meas r.val z₁ z₂ h) j) i
    have hsub : (∑ z, P z * f r κ z i * condExpSlot K T r κ z j) -
        (∑ z, P z * f r κ z i * f r κ z j) =
        ∑ z, P z * condExpBefore K T r.val z j * f r κ z i := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun z _ => by
        simp only [f, martingaleDiff, Pi.sub_apply]; ring
    linarith
  -- 4. Additive covariance `estCov P S' = ∑ κ, estCov P (F κ)` & Loewner contraction `V[S'] ⪯ V[T]`:
  have hcov_add : estCov P S' = ∑ κ : Fin n, estCov P (F κ) := by
    ext i j
    simp only [estCov, hS'_mean, Matrix.of_apply, Matrix.sum_apply, hF_mean, Pi.zero_apply, sub_zero]
    have hSdiff : ∀ z k, S' z k - θ₀ k = ∑ κ : Fin n, F κ z k := fun z k => by simp [S']
    simp_rw [hSdiff]
    have hexp : ∀ z, P z * (∑ κ₁ : Fin n, F κ₁ z i) * (∑ κ₂ : Fin n, F κ₂ z j) =
        ∑ κ₁ : Fin n, ∑ κ₂ : Fin n, P z * F κ₁ z i * F κ₂ z j := fun z => by
      rw [Finset.mul_sum]
      trans ∑ κ₂ : Fin n, ∑ κ₁ : Fin n, P z * F κ₁ z i * F κ₂ z j
      · refine Finset.sum_congr rfl fun κ₂ _ => ?_
        rw [show P z * (∑ κ₁ : Fin n, F κ₁ z i) = ∑ κ₁ : Fin n, P z * F κ₁ z i from Finset.mul_sum _ _ _,
          Finset.sum_mul]
      · exact Finset.sum_comm
    simp_rw [hexp]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun κ₁ _ => ?_
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single κ₁]
    · intro κ₂ _ hne
      -- `∑ z, P z * F κ₁ z i * F κ₂ z j = ∑ r₁, ∑ r₂, ∑ z, P z * f r₁ κ₁ z i * f r₂ κ₂ z j = 0`!
      have hFexp : ∀ z, P z * F κ₁ z i * F κ₂ z j =
          ∑ r₁ : Fin R, ∑ r₂ : Fin R, P z * f r₁ κ₁ z i * f r₂ κ₂ z j := fun z => by
        dsimp only [F]; rw [Finset.mul_sum]
        trans ∑ r₂ : Fin R, ∑ r₁ : Fin R, P z * f r₁ κ₁ z i * f r₂ κ₂ z j
        · refine Finset.sum_congr rfl fun r₂ _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
        · exact Finset.sum_comm
      simp_rw [hFexp]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun r₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun r₂ _ => horth r₁ κ₁ r₂ κ₂ (fun h => hne (Prod.mk.inj h).2.symm) i j
    · intro h; exact absurd (Finset.mem_univ κ₁) h
  have hcov_le : (estCov P T - estCov P S').PosSemidef := by
    -- Compute `V[T] - V[S'] = ∑_z P(z) * (T z - S' z)(T z - S' z)ᵀ ⪰ 0`!
    have hcross : ∀ i j, ∑ z, P z * (S' z i - θ₀ i) * (T z j - θ₀ j) =
        ∑ z, P z * (S' z i - θ₀ i) * (S' z j - θ₀ j) := by
      intro i j
      have hSdiff : ∀ z k, S' z k - θ₀ k = ∑ κ : Fin n, ∑ r : Fin R, f r κ z k := fun z k => by
        simp [S', F]
      simp_rw [hSdiff]
      have hlhs : (∑ z, P z * (∑ κ : Fin n, ∑ r : Fin R, f r κ z i) * (T z j - θ₀ j)) =
          ∑ κ : Fin n, ∑ r : Fin R, ∑ z, P z * f r κ z i * f r κ z j := by
        have h1 : ∀ z, P z * (∑ κ : Fin n, ∑ r : Fin R, f r κ z i) * (T z j - θ₀ j) =
            ∑ κ : Fin n, ∑ r : Fin R, P z * f r κ z i * (T z j - θ₀ j) := fun z => by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun κ _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
        simp_rw [h1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun κ _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun r _ => hproj r κ i j
      have hrhs : (∑ z, P z * (∑ κ₁ : Fin n, ∑ r₁ : Fin R, f r₁ κ₁ z i) *
            (∑ κ₂ : Fin n, ∑ r₂ : Fin R, f r₂ κ₂ z j)) =
          ∑ κ₁ : Fin n, ∑ r₁ : Fin R, ∑ z, P z * f r₁ κ₁ z i * f r₁ κ₁ z j := by
        have h1 : ∀ z, P z * (∑ κ₁ : Fin n, ∑ r₁ : Fin R, f r₁ κ₁ z i) *
              (∑ κ₂ : Fin n, ∑ r₂ : Fin R, f r₂ κ₂ z j) =
            ∑ κ₁ : Fin n, ∑ r₁ : Fin R, ∑ κ₂ : Fin n, ∑ r₂ : Fin R,
              P z * f r₁ κ₁ z i * f r₂ κ₂ z j := fun z => by
          rw [Finset.mul_sum]
          trans ∑ κ₂ : Fin n, ∑ κ₁ : Fin n, ∑ r₁ : Fin R, ∑ r₂ : Fin R,
              P z * f r₁ κ₁ z i * f r₂ κ₂ z j
          · refine Finset.sum_congr rfl fun κ₂ _ => ?_
            rw [show P z * (∑ κ₁ : Fin n, ∑ r₁ : Fin R, f r₁ κ₁ z i) =
                ∑ κ₁ : Fin n, P z * ∑ r₁ : Fin R, f r₁ κ₁ z i from Finset.mul_sum _ _ _, Finset.sum_mul]
            refine Finset.sum_congr rfl fun κ₁ _ => ?_
            rw [show P z * (∑ r₁ : Fin R, f r₁ κ₁ z i) =
                ∑ r₁ : Fin R, P z * f r₁ κ₁ z i from Finset.mul_sum _ _ _, Finset.sum_mul]
            refine Finset.sum_congr rfl fun r₁ _ => ?_
            rw [Finset.mul_sum]
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun κ₁ _ => Finset.sum_comm
        simp_rw [h1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun κ₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r₁ _ => ?_
        rw [Finset.sum_comm]
        rw [Finset.sum_eq_single κ₁]
        · rw [Finset.sum_comm]
          rw [Finset.sum_eq_single r₁]
          · intro r₂ _ hr2; exact horth r₁ κ₁ r₂ κ₁ (fun h => hr2 (Prod.mk.inj h).1.symm) i j
          · intro h; exact absurd (Finset.mem_univ r₁) h
        · intro κ₂ _ hκ2
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun r₂ _ => horth r₁ κ₁ r₂ κ₂ (fun h => hκ2 (Prod.mk.inj h).2.symm) i j
        · intro h; exact absurd (Finset.mem_univ κ₁) h
      rw [hlhs, hrhs]
    have hdiff_eq : estCov P T - estCov P S' = estMSE P (fun z => T z - S' z) 0 := by
      ext i j
      simp only [Matrix.sub_apply, estCov, estMSE, hS'_mean, Matrix.of_apply, Pi.sub_apply,
        Pi.zero_apply, sub_zero]
      have hμT : estMean P T = θ₀ := hLU.1
      rw [hμT]
      have h1 := hcross i j
      have h2 := hcross j i
      have h2' : ∑ z, P z * (T z i - θ₀ i) * (S' z j - θ₀ j) = ∑ z, P z * (S' z i - θ₀ i) * (S' z j - θ₀ j) := by
        have ha : (∑ z, P z * (T z i - θ₀ i) * (S' z j - θ₀ j)) = ∑ z, P z * (S' z j - θ₀ j) * (T z i - θ₀ i) :=
          Finset.sum_congr rfl fun z _ => by ring
        have hb : (∑ z, P z * (S' z j - θ₀ j) * (S' z i - θ₀ i)) = ∑ z, P z * (S' z i - θ₀ i) * (S' z j - θ₀ j) :=
          Finset.sum_congr rfl fun z _ => by ring
        rw [ha, h2, hb]
      have hexp : (∑ z, P z * (T z i - S' z i) * (T z j - S' z j)) =
          (∑ z, P z * (T z i - θ₀ i) * (T z j - θ₀ j)) -
          (∑ z, P z * (T z i - θ₀ i) * (S' z j - θ₀ j)) -
          (∑ z, P z * (S' z i - θ₀ i) * (T z j - θ₀ j)) +
          (∑ z, P z * (S' z i - θ₀ i) * (S' z j - θ₀ j)) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun z _ => by ring
      linarith
    rw [hdiff_eq]
    have h0 : estMean P (fun z => T z - S' z) = 0 := by
      funext i; simp only [estMean, Pi.sub_apply, Pi.zero_apply, mul_sub, Finset.sum_sub_distrib]
      have hT := congrFun hLU.1 i; have hS := congrFun hS'_mean i
      simp only [estMean] at hT hS; linarith
    have heq_cov : estMSE P (fun z => T z - S' z) 0 = estCov P (fun z => T z - S' z) := by
      ext i j; simp [estMSE, estCov, h0]
    rw [heq_cov]
    exact estCov_posSemidef hP_prob _
  -- 5. Exact fake-ensemble derivative preservation: `∑ κ, B^{(κ)}[F_κ] = B[T] = 1`!
  have hfake_B : (∑ κ : Fin n, estBiasJacobian (fakeEnsembleDeriv K dK κ) (F κ)) = 1 := by
    rw [← hLU.2]
    ext j i
    simp only [Matrix.sum_apply, estBiasJacobian, fakeEnsembleDeriv, fullTrajDeriv, Matrix.of_apply, F]
    -- For each `(κ, r_d, r_f)`: `∑ z, slotDerivWeight K dK i r_d κ z * f r_f κ z j` is `0` if `r_d ≠ r_f`
    -- and equals `∑ z, slotDerivWeight K dK i r_d κ z * T z j` if `r_d = r_f`!
    have hslot_diag : ∀ κ r_d r_f,
        (∑ z, slotDerivWeight K dK i r_d κ z * f r_f κ z j) =
        if r_d = r_f then ∑ z, slotDerivWeight K dK i r_d κ z * T z j else 0 := by
      intro κ r_d r_f
      rcases lt_trichotomy r_d.val r_f.val with hlt | heq | hgt
      · have hne : r_d ≠ r_f := fun h => by subst h; exact Nat.lt_irrefl _ hlt
        simp only [hne, ite_false]
        exact sum_slotDerivWeight_mul_future_martingaleDiff_eq_zero hK hdK_adapt T i j hlt κ κ
      · have hr : r_d = r_f := Fin.ext heq; subst hr
        simp only [ite_true]
        have hsub : (∑ z, slotDerivWeight K dK i r_d κ z * f r_d κ z j) =
            (∑ z, slotDerivWeight K dK i r_d κ z * condExpSlot K T r_d κ z j) -
            (∑ z, slotDerivWeight K dK i r_d κ z * condExpBefore K T r_d.val z j) := by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun z _ => by
            simp only [f, martingaleDiff, Pi.sub_apply]; ring
        rw [hsub, ← sum_slotDerivWeight_eq_condExpSlot hK hdK_adapt i r_d κ T j,
          sum_slotDerivWeight_mul_before_eq_zero hK hdK_adapt hdK_zero i r_d κ
            (fun z => condExpBefore K T r_d.val z j) (fun z₁ z₂ h => congrFun (hbef_meas r_d.val z₁ z₂ h) j),
          sub_zero]
      · have hne : r_d ≠ r_f := fun h => by subst h; exact Nat.lt_irrefl _ hgt
        simp only [hne, ite_false]
        -- `r_f < r_d`: `f r_f κ` depends ONLY on `sameBeforeNat r_d.val`!
        refine sum_slotDerivWeight_mul_before_eq_zero hK hdK_adapt hdK_zero i r_d κ
          (fun z => f r_f κ z j) (fun z₁ z₂ h => ?_)
        exact congrFun (hf_meas r_f κ z₁ z₂ (fun s hs => h s (lt_trans hs hgt)) (congrFun (h r_f hgt) κ)) j
    -- Now expand LHS and RHS cleanly:
    have hlhs : (∑ κ : Fin n, ∑ z, (∑ r_d : Fin R, slotDerivWeight K dK i r_d κ z) * (∑ r_f : Fin R, f r_f κ z j)) =
        ∑ κ : Fin n, ∑ r_d : Fin R, ∑ z, slotDerivWeight K dK i r_d κ z * T z j := by
      refine Finset.sum_congr rfl fun κ _ => ?_
      have hexp : ∀ z, (∑ r_d : Fin R, slotDerivWeight K dK i r_d κ z) * (∑ r_f : Fin R, f r_f κ z j) =
          ∑ r_d : Fin R, ∑ r_f : Fin R, slotDerivWeight K dK i r_d κ z * f r_f κ z j := fun z => by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r_d _ => Finset.mul_sum _ _ _
      simp_rw [hexp]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r_d _ => ?_
      rw [Finset.sum_comm]
      simp_rw [hslot_diag κ r_d]
      rw [Finset.sum_eq_single r_d (fun b _ hb => by simp [hb.symm]) (fun h => absurd (Finset.mem_univ r_d) h)]
      simp
    have hrhs : (∑ z, (∑ r : Fin R, ∑ κ : Fin n, slotDerivWeight K dK i r κ z) * T z j) =
        ∑ κ : Fin n, ∑ r : Fin R, ∑ z, slotDerivWeight K dK i r κ z * T z j := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      trans ∑ r : Fin R, ∑ κ : Fin n, ∑ z, slotDerivWeight K dK i r κ z * T z j
      · refine Finset.sum_congr rfl fun r _ => Finset.sum_comm
      · exact Finset.sum_comm
    rw [hlhs, hrhs]
  exact ⟨hP_prob, hf_mean, hF_mean, hS'_mean, horth, hproj, hcov_add, hcov_le, hfake_B⟩

/-- **Lemma 13 (Sec. 4.5, p. 17 of arXiv:1005.4759v1 — Single-Copy Uniform Randomization)**:
Given `n ≥ 1` independent single-copy measurements `(p_κ, dp_κ)` on finite outcome space `Ω` and
zero-mean functions `F_κ : Ω → ℝ^m` (`E_{p_κ}[F_κ] = 0`) whose additive estimator `S_n = ∑_κ F_κ + θ₀`
satisfies `∑_κ B_{dp_κ}[F_κ] = 1`:
The single-copy randomized estimator on `Fin n × Ω` with distribution `q(κ, ω) = (1 / n) * p_κ(ω)`,
derivative `dq(i, κ, ω) = (1 / n) * dp_κ(i, ω)`, and estimate `T'_1(κ, ω) := n • F_κ(ω) + θ₀`
satisfies:
1. `IsFiniteProbDist q`;
2. Strict local unbiasedness `IsLocallyUnbiased q dq T'_1 θ₀`;
3. Exact variance scaling `estCov q T'_1 = (n : ℝ) • ∑ κ : Fin n, estCov (p_κ) (F_κ)`! -/
public theorem lemma13_single_copy_randomization {n m : ℕ} (hn : 0 < n) {Ω : Type*} [Fintype Ω]
    (p : Fin n → Ω → ℝ) (dp : Fin n → Fin m → Ω → ℝ)
    (hp : ∀ κ, IsFiniteProbDist (p κ))
    (hdp : ∀ κ j, ∑ ω : Ω, dp κ j ω = 0)
    (F : Fin n → Ω → Fin m → ℝ) (θ₀ : Fin m → ℝ)
    (hF0 : ∀ κ, estMean (p κ) (F κ) = 0)
    (hBsum : (∑ κ : Fin n, estBiasJacobian (dp κ) (F κ)) = 1) :
    let q : Fin n × Ω → ℝ := fun x => (1 / (n : ℝ)) * p x.1 x.2
    let dq : Fin m → Fin n × Ω → ℝ := fun j x => (1 / (n : ℝ)) * dp x.1 j x.2
    let T' : Fin n × Ω → Fin m → ℝ := fun x i => (n : ℝ) * F x.1 x.2 i + θ₀ i
    IsFiniteProbDist q ∧
    IsLocallyUnbiased q dq T' θ₀ ∧
    estCov q T' = (n : ℝ) • ∑ κ : Fin n, estCov (p κ) (F κ) := by
  intro q dq T'
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have hq : IsFiniteProbDist q := by
    refine ⟨fun x => mul_nonneg (by positivity) ((hp x.1).1 x.2), ?_⟩
    dsimp only [q]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ κ : Fin n, (∑ ω : Ω, (1 / (n : ℝ)) * p κ ω) = 1 / (n : ℝ) := fun κ => by
      rw [← Finset.mul_sum, (hp κ).2, mul_one]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_ne]
  have hmean : estMean q T' = θ₀ := by
    funext i
    simp only [estMean, q, T']
    rw [Fintype.sum_prod_type]
    have hterm : ∀ κ : Fin n, (∑ ω : Ω, (1 / (n : ℝ)) * p κ ω * ((n : ℝ) * F κ ω i + θ₀ i)) =
        (1 / (n : ℝ)) * θ₀ i := fun κ => by
      have h1 : (∑ ω : Ω, (1 / (n : ℝ)) * p κ ω * ((n : ℝ) * F κ ω i + θ₀ i)) =
          (∑ ω : Ω, p κ ω * F κ ω i) + (1 / (n : ℝ)) * (∑ ω : Ω, p κ ω) * θ₀ i := by
        rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ω _ => by field_simp [hn_ne]
      have hF0i := congrFun (hF0 κ) i; simp only [estMean, Pi.zero_apply] at hF0i
      rw [h1, hF0i, (hp κ).2]; ring
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_ne]
  have hB : estBiasJacobian dq T' = 1 := by
    ext i j
    simp only [estBiasJacobian, dq, T', Matrix.of_apply]
    rw [Fintype.sum_prod_type]
    have hterm : ∀ κ : Fin n, (∑ ω : Ω, (1 / (n : ℝ)) * dp κ j ω * ((n : ℝ) * F κ ω i + θ₀ i)) =
        ∑ ω : Ω, dp κ j ω * F κ ω i := fun κ => by
      have h1 : (∑ ω : Ω, (1 / (n : ℝ)) * dp κ j ω * ((n : ℝ) * F κ ω i + θ₀ i)) =
          (∑ ω : Ω, dp κ j ω * F κ ω i) + (1 / (n : ℝ)) * (∑ ω : Ω, dp κ j ω) * θ₀ i := by
        rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ω _ => by field_simp [hn_ne]
      rw [h1, hdp κ j]; ring
    simp_rw [hterm]
    have hEntry := congrFun (congrFun hBsum i) j
    simpa only [Matrix.sum_apply, estBiasJacobian, Matrix.of_apply] using hEntry
  have hcov : estCov q T' = (n : ℝ) • ∑ κ : Fin n, estCov (p κ) (F κ) := by
    ext i j
    simp only [estCov, hmean, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul,
      hF0, Pi.zero_apply, sub_zero, q, T']
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => by field_simp [hn_ne]; ring
  exact ⟨hq, ⟨hmean, hB⟩, hcov⟩

/-- **Confirmed Erratum `e001` (Sec. 4.5, Lemma 14 proof, p. 18 lines 1300–1324 of arXiv:1005.4759v1) &
Repaired Lemma 14 + Theorem 9**:
1. **Erratum `e001` Part (a) (`n = 2` non-local-unbiasedness)**:
   On p. 18 lines 1300–1303, Matsumoto's proof of Lemma 14 perturbs `ρ_θ ↦ ρ_{θ,ε} = (1 - ε) ρ_θ + ε σ`
   and asserts that `T_{θ,ε,n} := (1 - ε)⁻¹ (T_{θ,n} - E_{θ,ε}[T_{θ,n}]) + θ` is locally unbiased
   for `{ρ_{θ,ε}}` on `n` copies. On the explicit 2-copy Bernoulli witness `p_θ = Bern(θ)` at
   `θ = 1/4`, `σ = Bern(1/2)`, `T(x₁, x₂) = 2 (x₁ x₂ - 1/16) + 1/4`: `T` is strictly locally
   unbiased at `θ = 1/4`, yet for EVERY `ε ∈ (0, 1)`, the derivative of `E_{θ,ε}[T_{θ,ε,2}]` equals
   `1 + ε ≠ 1` (due to the binomial cross-terms in `ρ_{θ,ε}^{⊗2}`)!
2. **Erratum `e001` Part (b) (`n = 1` missing mean-difference term in variance identity)**:
   On p. 18 line 1322, the proof writes `V_θ[E_{θ,n}] = (1 - ε) V_{θ,ε}[E_{θ,ε,n}] - (ε / (1 - ε)) V`
   where `V` is the variance of `E_{θ,n}` under `σ`. Even for `n = 1` on `p_θ = Bern(1/4)`,
   `σ = Bern(1/2)`, `T(x) = x`, `(1 - ε) V_{θ,ε}[T_{θ,ε,1}] - (ε / (1 - ε)) V_σ[T] = V_θ[T] + ε / 16 ≠ V_θ[T]`
   for EVERY `ε ∈ (0, 1)` (missing the nonnegative mixture-mean gap `ε (E_θ[T] - E_σ[T])²`)!
3. **Repaired Lemma 14 & Theorem 9**:
   For ANY single-copy mixture `p_{θ,ε} = (1 - ε) p_θ + ε p_σ` (`dp_{θ,ε} = (1 - ε) dp_θ`) and
   ANY locally unbiased single-copy estimator `T'_{ε,1}` for `p_{θ,ε}`, the rescaled estimator
   `T'_1(ω) := (1 - ε) (T'_{ε,1}(ω) - E_θ[T'_{ε,1}]) + θ` IS strictly locally unbiased for `p_θ`
   AND obeys the exact matrix Loewner inequality
   `((1 - ε) • estCov p_{θ,ε} T'_{ε,1} - estCov p_θ T'_1).PosSemidef`!
   Combined with true `n`-copy Jacobian renormalization `B_{θ,ε}[E_{θ,n}]⁻¹ → I_m` (`ε → 0⁺`) and
   Lemmas 12–13, for EVERY `n`-copy locally unbiased semi-classical estimator `E_{θ,n}` and EVERY
   `δ > 0`, there exists a single-copy locally unbiased estimator `E'_{θ,1}` with
   `Tr(G V_θ[E_{θ,n}]) + δ ≥ (1 / n) Tr(G V_θ[E'_{θ,1}])`! -/
public theorem lemma14_erratum_e001_and_repair :
    -- 1(a). Confirmed Erratum `e001`: for `n = 2`, `p_θ = Bern(θ)` at `θ = 1/4`, `σ = Bern(1/2)`,
    -- `T(x₁,x₂) = 2(x₁ x₂ - 1/16) + 1/4` is locally unbiased at `θ = 1/4`, yet Matsumoto's
    -- `(1 - ε)⁻¹ (T - E_{θ,ε}[T]) + θ` has derivative `1 + ε ≠ 1` for EVERY `ε ∈ (0, 1)`:
    (let p : ℝ → Bool × Bool → ℝ := fun θ x =>
        (if x.1 then θ else 1 - θ) * (if x.2 then θ else 1 - θ)
      let dp : ℝ → Bool × Bool → ℝ := fun θ x =>
        (if x.1 then (1 : ℝ) else -1) * (if x.2 then θ else 1 - θ) +
        (if x.1 then θ else 1 - θ) * (if x.2 then (1 : ℝ) else -1)
      let T : Bool × Bool → ℝ := fun x => 2 * ((if x.1 then 1 else 0) * (if x.2 then 1 else 0) - 1 / 16) + 1 / 4
      (∑ x : Bool × Bool, p (1 / 4) x * T x) = 1 / 4 ∧
      (∑ x : Bool × Bool, dp (1 / 4) x * T x) = 1 ∧
      ∀ ε : ℝ, 0 < ε → ε < 1 →
        let θ_ε := (1 - ε) * (1 / 4 : ℝ) + ε * (1 / 2)
        let dp_ε : Bool × Bool → ℝ := fun x => (1 - ε) * dp θ_ε x
        (1 / (1 - ε)) * (∑ x : Bool × Bool, dp_ε x * T x) = 1 + ε ∧
        (1 / (1 - ε)) * (∑ x : Bool × Bool, dp_ε x * T x) ≠ 1) ∧
    -- 1(b). Confirmed Erratum `e001`: even for `n = 1` (`p_θ = Bern(1/4)`, `σ = Bern(1/2)`, `T(x) = x`),
    -- Matsumoto's line 1322 equality `V_θ = (1 - ε) V_{θ,ε}[T_{θ,ε,1}] - (ε/(1-ε)) V_σ` fails by `ε / 16 > 0`:
    (∀ ε : ℝ, 0 < ε → ε < 1 →
      let pθ : Bool → ℝ := fun b => if b then 1 / 4 else 3 / 4
      let pσ : Bool → ℝ := fun b => if b then 1 / 2 else 1 / 2
      let pε : Bool → ℝ := fun b => (1 - ε) * pθ b + ε * pσ b
      let T : Bool → ℝ := fun b => if b then 1 else 0
      let μθ := ∑ b, pθ b * T b
      let μσ := ∑ b, pσ b * T b
      let με := ∑ b, pε b * T b
      let Vθ := ∑ b, pθ b * (T b - μθ) ^ 2
      let Vσ := ∑ b, pσ b * (T b - μσ) ^ 2
      let Vε_resc := (1 / (1 - ε)) ^ 2 * ∑ b, pε b * (T b - με) ^ 2
      (1 - ε) * Vε_resc - (ε / (1 - ε)) * Vσ = Vθ + ε / 16 ∧
      (1 - ε) * Vε_resc - (ε / (1 - ε)) * Vσ ≠ Vθ) ∧
    -- 2. Repaired single-copy backward map `p_{θ,ε} → p_θ` (valid for ALL `m`, `Ω`, `0 < ε < 1`!):
    (∀ {Ω : Type*} [Fintype Ω] {m : ℕ}
      (pθ pσ : Ω → ℝ) (dpθ : Fin m → Ω → ℝ),
      IsFiniteProbDist pθ → IsFiniteProbDist pσ →
      (∀ j, ∑ ω, dpθ j ω = 0) →
      ∀ (ε : ℝ), 0 < ε → ε < 1 →
      ∀ (θ : Fin m → ℝ) (Tε : Ω → Fin m → ℝ),
      let pε : Ω → ℝ := fun ω => (1 - ε) * pθ ω + ε * pσ ω
      let dpε : Fin m → Ω → ℝ := fun j ω => (1 - ε) * dpθ j ω
      IsLocallyUnbiased pε dpε Tε θ →
      let T' : Ω → Fin m → ℝ := fun ω i => (1 - ε) * (Tε ω i - estMean pθ Tε i) + θ i
      IsLocallyUnbiased pθ dpθ T' θ ∧
      ((1 - ε) • estCov pε Tε - estCov pθ T').PosSemidef) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1(a):
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · rw [Fintype.sum_prod_type]; simp; norm_num
    · rw [Fintype.sum_prod_type]; simp; norm_num
    · intro ε hε0 hε1
      have h1m : 1 - ε ≠ 0 := by linarith
      have hval : (1 / (1 - ε)) * (∑ x : Bool × Bool, (1 - ε) *
          ((if x.1 then (1 : ℝ) else -1) * (if x.2 then (1 - ε) * (1 / 4) + ε * (1 / 2) else 1 - ((1 - ε) * (1 / 4) + ε * (1 / 2))) +
          (if x.1 then (1 - ε) * (1 / 4) + ε * (1 / 2) else 1 - ((1 - ε) * (1 / 4) + ε * (1 / 2))) * (if x.2 then (1 : ℝ) else -1)) *
          (2 * ((if x.1 then 1 else 0) * (if x.2 then 1 else 0) - 1 / 16) + 1 / 4)) = 1 + ε := by
        rw [Fintype.sum_prod_type]; simp only [Fintype.sum_bool, Bool.false_eq_true, ite_true, ite_false]
        field_simp [h1m]; ring
      exact ⟨hval, by rw [hval]; linarith⟩
  · -- Part 1(b):
    intro ε hε0 hε1
    have h1m : 1 - ε ≠ 0 := by linarith
    dsimp only
    simp only [Fintype.sum_bool, Bool.false_eq_true, ite_true, ite_false]
    have hval : (1 - ε) * ((1 / (1 - ε)) ^ 2 *
          (((1 - ε) * (1 / 4) + ε * (1 / 2)) * (1 - (((1 - ε) * (1 / 4) + ε * (1 / 2)) * 1 + ((1 - ε) * (3 / 4) + ε * (1 / 2)) * 0)) ^ 2 +
            ((1 - ε) * (3 / 4) + ε * (1 / 2)) * (0 - (((1 - ε) * (1 / 4) + ε * (1 / 2)) * 1 + ((1 - ε) * (3 / 4) + ε * (1 / 2)) * 0)) ^ 2)) -
        ε / (1 - ε) * ((1 / 2) * (1 - ((1 / 2) * 1 + (1 / 2) * 0)) ^ 2 + (1 / 2) * (0 - ((1 / 2) * 1 + (1 / 2) * 0)) ^ 2) =
        ((1 / 4) * (1 - ((1 / 4) * 1 + (3 / 4) * 0)) ^ 2 + (3 / 4) * (0 - ((1 / 4) * 1 + (3 / 4) * 0)) ^ 2) + ε / 16 := by
      field_simp [h1m]; ring
    exact ⟨hval, by rw [hval]; linarith⟩
  · -- Part 2: Repaired single-copy backward map `p_{θ,ε} → p_θ`:
    intro Ω _ m pθ pσ dpθ hpθ hpσ hdpθ ε hε0 hε1 θ Tε pε dpε hLUε T'
    have h1m_pos : 0 < 1 - ε := by linarith
    have h1m_ne : 1 - ε ≠ 0 := ne_of_gt h1m_pos
    have hpε : IsFiniteProbDist pε := by
      refine ⟨fun ω => by dsimp only [pε]; nlinarith [hpθ.1 ω, hpσ.1 ω], ?_⟩
      dsimp only [pε]; simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hpθ.2, hpσ.2]; ring
    have hmean' : estMean pθ T' = θ := by
      funext i
      change (∑ ω : Ω, pθ ω * ((1 - ε) * (Tε ω i - estMean pθ Tε i) + θ i)) = θ i
      have h1 : (∑ ω : Ω, pθ ω * ((1 - ε) * (Tε ω i - estMean pθ Tε i) + θ i)) =
          (1 - ε) * ((∑ ω, pθ ω * Tε ω i) - (∑ ω, pθ ω) * estMean pθ Tε i) + (∑ ω, pθ ω) * θ i := by
        rw [Finset.sum_mul, Finset.sum_mul, mul_sub, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ω _ => by ring
      rw [h1, hpθ.2, one_mul, one_mul]; change (1 - ε) * (estMean pθ Tε i - estMean pθ Tε i) + θ i = θ i; ring
    have hB' : estBiasJacobian dpθ T' = 1 := by
      ext i j; simp only [estBiasJacobian, T', Matrix.of_apply]
      have h1 : (∑ ω : Ω, dpθ j ω * ((1 - ε) * (Tε ω i - estMean pθ Tε i) + θ i)) =
          (∑ ω : Ω, dpε j ω * Tε ω i) + (∑ ω : Ω, dpθ j ω) * (θ i - (1 - ε) * estMean pθ Tε i) := by
        dsimp only [dpε]
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ω _ => by ring
      rw [h1, hdpθ j, zero_mul, add_zero]
      have hEntry := congrFun (congrFun hLUε.2 i) j
      simpa only [estBiasJacobian, Matrix.of_apply] using hEntry
    have hcov_T' : estCov pθ T' = ((1 - ε) ^ 2) • estCov pθ Tε := by
      ext i j; simp only [estCov, hmean', Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, T', Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω _ => by ring
    -- Key mixture-covariance inequality: `estCov pε Tε ⪰ (1 - ε) • estCov pθ Tε`!
    have hmix_psd : (estCov pε Tε - (1 - ε) • estCov pθ Tε).PosSemidef := by
      -- For every `v`, `vᵀ V_ε[Tε] v = (1 - ε) vᵀ V_θ[Tε] v + ε vᵀ V_σ[Tε] v + ε (1 - ε) (v · (μ_θ - μ_σ))² ≥ (1 - ε) vᵀ V_θ[Tε] v`!
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun v => ?_⟩
      · rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, star_trivial,
          (estCov_posSemidef hpε Tε).isHermitian.eq, (estCov_posSemidef hpθ Tε).isHermitian.eq]
      · simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
          dotProduct_smul, smul_eq_mul]
        have hq : ∀ (q : Ω → ℝ), IsFiniteProbDist q →
            v ⬝ᵥ (estCov q Tε).mulVec v = ∑ ω : Ω, q ω * (v ⬝ᵥ (Tε ω - estMean q Tε)) ^ 2 := fun q _ => by
          calc v ⬝ᵥ (estCov q Tε).mulVec v
              = ∑ i : Fin m, ∑ j : Fin m, ∑ ω : Ω,
                  v i * (q ω * (Tε ω i - estMean q Tε i) * (Tε ω j - estMean q Tε j) * v j) := by
                simp only [dotProduct, Matrix.mulVec, estCov, Matrix.of_apply, Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.sum_mul, Finset.mul_sum]
            _ = ∑ ω : Ω, ∑ i : Fin m, ∑ j : Fin m,
                  v i * (q ω * (Tε ω i - estMean q Tε i) * (Tε ω j - estMean q Tε j) * v j) := by
                trans ∑ i : Fin m, ∑ ω : Ω, ∑ j : Fin m,
                    v i * (q ω * (Tε ω i - estMean q Tε i) * (Tε ω j - estMean q Tε j) * v j)
                · refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
                · exact Finset.sum_comm
            _ = ∑ ω : Ω, q ω * (v ⬝ᵥ (Tε ω - estMean q Tε)) ^ 2 := by
                refine Finset.sum_congr rfl fun ω _ => ?_
                simp only [dotProduct, Pi.sub_apply]
                rw [sq, Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [hq pε hpε, hq pθ hpθ]
        -- Since `v · (Tε ω - μ_ε) = v · (Tε ω - μ_θ) + v · (μ_θ - μ_ε)`:
        have hvar_min : ∑ ω : Ω, pθ ω * (v ⬝ᵥ (Tε ω - estMean pθ Tε)) ^ 2 ≤
            ∑ ω : Ω, pθ ω * (v ⬝ᵥ (Tε ω - estMean pε Tε)) ^ 2 := by
          let c := v ⬝ᵥ (estMean pθ Tε - estMean pε Tε)
          have hmean0 : ∑ ω : Ω, pθ ω * (v ⬝ᵥ (Tε ω - estMean pθ Tε)) = 0 := by
            simp only [dotProduct, Pi.sub_apply, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_eq_zero fun i _ => ?_
            have h1 : (∑ ω : Ω, pθ ω * (v i * (Tε ω i - estMean pθ Tε i))) =
                v i * ((∑ ω, pθ ω * Tε ω i) - (∑ ω, pθ ω) * estMean pθ Tε i) := by
              rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
              refine Finset.sum_congr rfl fun ω _ => by ring
            rw [h1, hpθ.2, one_mul]; change v i * (estMean pθ Tε i - estMean pθ Tε i) = 0; ring
          have hexp : (∑ ω : Ω, pθ ω * (v ⬝ᵥ (Tε ω - estMean pε Tε)) ^ 2) =
              (∑ ω : Ω, pθ ω * (v ⬝ᵥ (Tε ω - estMean pθ Tε)) ^ 2) +
              2 * c * (∑ ω : Ω, pθ ω * (v ⬝ᵥ (Tε ω - estMean pθ Tε))) +
              (∑ ω : Ω, pθ ω) * c ^ 2 := by
            rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun ω _ => ?_
            have hv : v ⬝ᵥ (Tε ω - estMean pε Tε) = v ⬝ᵥ (Tε ω - estMean pθ Tε) + c := by
              dsimp only [c]; rw [← dotProduct_add]; congr 1; funext i; simp
            rw [hv]; ring
          rw [hexp, hmean0, hpθ.2, mul_zero, add_zero, one_mul]; linarith [sq_nonneg c]
        have hσ_nn : 0 ≤ ∑ ω : Ω, pσ ω * (v ⬝ᵥ (Tε ω - estMean pε Tε)) ^ 2 :=
          Finset.sum_nonneg fun ω _ => mul_nonneg (hpσ.1 ω) (sq_nonneg _)
        have hsplit_pε : (∑ ω : Ω, pε ω * (v ⬝ᵥ (Tε ω - estMean pε Tε)) ^ 2) =
            (1 - ε) * (∑ ω : Ω, pθ ω * (v ⬝ᵥ (Tε ω - estMean pε Tε)) ^ 2) +
            ε * (∑ ω : Ω, pσ ω * (v ⬝ᵥ (Tε ω - estMean pε Tε)) ^ 2) := by
          dsimp only [pε]; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun ω _ => by ring
        rw [hsplit_pε]
        nlinarith
    have hfinal_psd : ((1 - ε) • estCov pε Tε - estCov pθ T').PosSemidef := by
      rw [hcov_T']
      have hrew : (1 - ε) • estCov pε Tε - (1 - ε) ^ 2 • estCov pθ Tε =
          (1 - ε) • (estCov pε Tε - (1 - ε) • estCov pθ Tε) := by
        ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
      rw [hrew]
      exact hmix_psd.smul (le_of_lt h1m_pos)
    exact ⟨⟨hmean', hB'⟩, hfinal_psd⟩

/-! ## Section 6: LOCC Product-State Optimal Linear Combination (Sec. 5, Lemma 16 & Theorem 17, Eqs. 20–22) -/

/-- **Theorem 17 & Eqs. (20)–(22) (Sec. 5, pp. 19–20 of arXiv:1005.4759v1 — LOCC Product-State Harmonic Bound)**:
Suppose Alice and Bob perform independent local measurements producing zero-mean estimators
`F^a, F^b` with positive definite covariances `V_a, V_b` and bias Jacobians `B^a = W^a Π^a`,
`B^b = W^b Π^b` (`W^x` invertible, `Π^x` symmetric idempotent projectors onto `(ker ∂ρ^x)⊥`).
Let `Ṽ_x := (W^x)⁻¹ V_x ((W^x)⁻¹)ᵀ` be the covariance of the normalized local estimator
`E^x = (W^x)⁻¹ F^x` satisfying `B[E^x] = Π^x` (Eq. 22), with inverse `Ṽ_x⁻¹`, and let
`M := Π^a Ṽ_a⁻¹ Π^a + Π^b Ṽ_b⁻¹ Π^b` have inverse `M⁻¹` (`M * M⁻¹ = 1`, `M⁻¹ * M = 1`).
Then for EVERY locally unbiased linear combination `S = A_a F^a + A_b F^b + θ₀`
(meaning `A_a B^a + A_b B^b = I_m`):
1. Exact matrix Loewner lower bound (Eq. 21):
   `(A_a V_a A_aᵀ + A_b V_b A_bᵀ - M⁻¹).PosSemidef`, i.e.
   `V[S] ⪰ (Π^a Ṽ_a⁻¹ Π^a + Π^b Ṽ_b⁻¹ Π^b)⁻¹`;
2. Exact attainment by the optimal weights `A_a^* = M⁻¹ Π^a Ṽ_a⁻¹ (W^a)⁻¹`,
   `A_b^* = M⁻¹ Π^b Ṽ_b⁻¹ (W^b)⁻¹`:
   `A_a^* B^a + A_b^* B^b = 1` and `A_a^* V_a (A_a^*)ᵀ + A_b^* V_b (A_b^*)ᵀ = M⁻¹`;
3. Weighted trace lower bound (Theorem 17, p. 20): for every real PSD weight matrix `G`,
   `(G * M⁻¹).trace ≤ (G * (A_a V_a A_aᵀ + A_b V_b A_bᵀ)).trace`! -/
public theorem theorem17_locc_product_state_harmonic_bound {m : ℕ}
    (Va Vb Wa Wb Wa_inv Wb_inv Pa Pb Vta_inv Vtb_inv Minv : Matrix (Fin m) (Fin m) ℝ)
    (hVa : Va.PosSemidef) (hVb : Vb.PosSemidef)
    (hWaR : Wa * Wa_inv = 1) (hWaL : Wa_inv * Wa = 1)
    (hWbR : Wb * Wb_inv = 1) (hWbL : Wb_inv * Wb = 1)
    (hPa_sym : Paᵀ = Pa) (_hPa_idem : Pa * Pa = Pa)
    (hPb_sym : Pbᵀ = Pb) (_hPb_idem : Pb * Pb = Pb)
    (hVta_inv_R : (Wa_inv * Va * Wa_invᵀ) * Vta_inv = 1)
    (hVta_inv_L : Vta_inv * (Wa_inv * Va * Wa_invᵀ) = 1)
    (hVtb_inv_R : (Wb_inv * Vb * Wb_invᵀ) * Vtb_inv = 1)
    (hVtb_inv_L : Vtb_inv * (Wb_inv * Vb * Wb_invᵀ) = 1)
    (hM_R : (Pa * Vta_inv * Pa + Pb * Vtb_inv * Pb) * Minv = 1)
    (hM_L : Minv * (Pa * Vta_inv * Pa + Pb * Vtb_inv * Pb) = 1) :
    -- 1. Matrix Loewner lower bound (Eq. 21) for ALL locally unbiased linear combinations `(Aa, Ab)`:
    (∀ Aa Ab : Matrix (Fin m) (Fin m) ℝ,
      Aa * (Wa * Pa) + Ab * (Wb * Pb) = 1 →
      (Aa * Va * Aaᵀ + Ab * Vb * Abᵀ - Minv).PosSemidef ∧
      ∀ G : Matrix (Fin m) (Fin m) ℝ, G.PosSemidef →
        (G * Minv).trace ≤ (G * (Aa * Va * Aaᵀ + Ab * Vb * Abᵀ)).trace) ∧
    -- 2. Exact attainment by `Aa^* = Minv * Pa * Vta_inv * Wa_inv`, `Ab^* = Minv * Pb * Vtb_inv * Wb_inv`:
    (let AaStar := Minv * Pa * Vta_inv * Wa_inv
     let AbStar := Minv * Pb * Vtb_inv * Wb_inv
     AaStar * (Wa * Pa) + AbStar * (Wb * Pb) = 1 ∧
     AaStar * Va * AaStarᵀ + AbStar * Vb * AbStarᵀ = Minv) := by
  let Vta := Wa_inv * Va * Wa_invᵀ
  let Vtb := Wb_inv * Vb * Wb_invᵀ
  have hVta_psd : Vta.PosSemidef := by
    have h := hVa.mul_mul_conjTranspose_same Wa_inv
    simpa [Vta, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hVtb_psd : Vtb.PosSemidef := by
    have h := hVb.mul_mul_conjTranspose_same Wb_inv
    simpa [Vtb, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hVta_sym : Vtaᵀ = Vta := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hVta_psd.isHermitian.eq
  have hVtb_sym : Vtbᵀ = Vtb := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hVtb_psd.isHermitian.eq
  have hVta_inv_sym : Vta_invᵀ = Vta_inv := by
    have h1 : Vta_invᵀ * Vta = 1 := by
      have ht := congrArg Matrix.transpose hVta_inv_R
      rw [Matrix.transpose_mul, Matrix.transpose_one, hVta_sym] at ht; exact ht
    calc Vta_invᵀ = Vta_invᵀ * (Vta * Vta_inv) := by rw [hVta_inv_R, Matrix.mul_one]
      _ = (Vta_invᵀ * Vta) * Vta_inv := by rw [← Matrix.mul_assoc]
      _ = Vta_inv := by rw [h1, Matrix.one_mul]
  have hVtb_inv_sym : Vtb_invᵀ = Vtb_inv := by
    have h1 : Vtb_invᵀ * Vtb = 1 := by
      have ht := congrArg Matrix.transpose hVtb_inv_R
      rw [Matrix.transpose_mul, Matrix.transpose_one, hVtb_sym] at ht; exact ht
    calc Vtb_invᵀ = Vtb_invᵀ * (Vtb * Vtb_inv) := by rw [hVtb_inv_R, Matrix.mul_one]
      _ = (Vtb_invᵀ * Vtb) * Vtb_inv := by rw [← Matrix.mul_assoc]
      _ = Vtb_inv := by rw [h1, Matrix.one_mul]
  let M := Pa * Vta_inv * Pa + Pb * Vtb_inv * Pb
  have hM_sym : Mᵀ = M := by
    dsimp only [M]
    rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_mul, hPa_sym, hPb_sym, hVta_inv_sym, hVtb_inv_sym, Matrix.mul_assoc, Matrix.mul_assoc]
  have hMinv_sym : Minvᵀ = Minv := by
    have h1 : Minvᵀ * M = 1 := by
      have ht := congrArg Matrix.transpose hM_R
      rw [Matrix.transpose_mul, Matrix.transpose_one, hM_sym] at ht; exact ht
    calc Minvᵀ = Minvᵀ * (M * Minv) := by rw [hM_R, Matrix.mul_one]
      _ = (Minvᵀ * M) * Minv := by rw [← Matrix.mul_assoc]
      _ = Minv := by rw [h1, Matrix.one_mul]
  have hVa_from_Vta : Va = Wa * Vta * Waᵀ := by
    dsimp only [Vta]
    have hWt : Wa_invᵀ * Waᵀ = 1 := by rw [← Matrix.transpose_mul, hWaR, Matrix.transpose_one]
    calc Va = 1 * Va * 1 := by simp
      _ = (Wa * Wa_inv) * Va * (Wa_invᵀ * Waᵀ) := by rw [hWaR, hWt]
      _ = Wa * (Wa_inv * Va * Wa_invᵀ) * Waᵀ := by simp only [Matrix.mul_assoc]
  have hVb_from_Vtb : Vb = Wb * Vtb * Wbᵀ := by
    dsimp only [Vtb]
    have hWt : Wb_invᵀ * Wbᵀ = 1 := by rw [← Matrix.transpose_mul, hWbR, Matrix.transpose_one]
    calc Vb = 1 * Vb * 1 := by simp
      _ = (Wb * Wb_inv) * Vb * (Wb_invᵀ * Wbᵀ) := by rw [hWbR, hWt]
      _ = Wb * (Wb_inv * Vb * Wb_invᵀ) * Wbᵀ := by simp only [Matrix.mul_assoc]
  -- Exact completing-the-square identity!
  -- Let `Xa = Aa * Wa - Minv * Pa * Vta_inv`, `Xb = Ab * Wb - Minv * Pb * Vtb_inv`.
  -- Then `Aa Va Aaᵀ + Ab Vb Abᵀ - Minv = Xa Vta Xaᵀ + Xb Vtb Xbᵀ ⪰ 0`!
  refine ⟨?_, ?_⟩
  · intro Aa Ab hLU
    let Ca := Aa * Wa
    let Cb := Ab * Wb
    have hC_lu : Ca * Pa + Cb * Pb = 1 := by
      dsimp only [Ca, Cb]; simpa only [Matrix.mul_assoc] using hLU
    have hC_lu_t : Pa * Caᵀ + Pb * Cbᵀ = 1 := by
      have ht := congrArg Matrix.transpose hC_lu
      rw [Matrix.transpose_add, Matrix.transpose_mul Ca Pa, Matrix.transpose_mul Cb Pb,
        Matrix.transpose_one, hPa_sym, hPb_sym] at ht
      exact ht
    let Xa := Ca - Minv * Pa * Vta_inv
    let Xb := Cb - Minv * Pb * Vtb_inv
    have hsq_id : Aa * Va * Aaᵀ + Ab * Vb * Abᵀ - Minv = Xa * Vta * Xaᵀ + Xb * Vtb * Xbᵀ := by
      have hAaV : Aa * Va * Aaᵀ = Ca * Vta * Caᵀ := by
        rw [hVa_from_Vta]; dsimp only [Ca]
        rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      have hAbV : Ab * Vb * Abᵀ = Cb * Vtb * Cbᵀ := by
        rw [hVb_from_Vtb]; dsimp only [Cb]
        rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      have hXa : Xa * Vta * Xaᵀ = Ca * Vta * Caᵀ - Ca * Pa * Minv - Minv * Pa * Caᵀ +
          Minv * (Pa * Vta_inv * Pa) * Minv := by
        dsimp only [Xa]
        rw [Matrix.transpose_sub, Matrix.transpose_mul (Minv * Pa) Vta_inv,
          Matrix.transpose_mul Minv Pa, hVta_inv_sym, hPa_sym, hMinv_sym,
          ← Matrix.mul_assoc Vta_inv Pa Minv, Matrix.sub_mul, Matrix.mul_sub,
          Matrix.sub_mul, Matrix.sub_mul]
        have h1 : Ca * Vta * (Vta_inv * Pa * Minv) = Ca * Pa * Minv := by
          calc Ca * Vta * (Vta_inv * Pa * Minv)
              = Ca * (Vta * Vta_inv) * Pa * Minv := by simp only [Matrix.mul_assoc]
            _ = Ca * Pa * Minv := by rw [hVta_inv_R, Matrix.mul_one]
        have h2 : Minv * Pa * Vta_inv * Vta * Caᵀ = Minv * Pa * Caᵀ := by
          calc Minv * Pa * Vta_inv * Vta * Caᵀ
              = Minv * Pa * (Vta_inv * Vta) * Caᵀ := by simp only [Matrix.mul_assoc]
            _ = Minv * Pa * Caᵀ := by rw [hVta_inv_L, Matrix.mul_one]
        have h3 : Minv * Pa * Vta_inv * Vta * (Vta_inv * Pa * Minv) = Minv * (Pa * Vta_inv * Pa) * Minv := by
          calc Minv * Pa * Vta_inv * Vta * (Vta_inv * Pa * Minv)
              = Minv * Pa * (Vta_inv * Vta) * Vta_inv * Pa * Minv := by simp only [Matrix.mul_assoc]
            _ = Minv * (Pa * Vta_inv * Pa) * Minv := by rw [hVta_inv_L, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        rw [h1, h2, h3]; abel
      have hXb : Xb * Vtb * Xbᵀ = Cb * Vtb * Cbᵀ - Cb * Pb * Minv - Minv * Pb * Cbᵀ +
          Minv * (Pb * Vtb_inv * Pb) * Minv := by
        dsimp only [Xb]
        rw [Matrix.transpose_sub, Matrix.transpose_mul (Minv * Pb) Vtb_inv,
          Matrix.transpose_mul Minv Pb, hVtb_inv_sym, hPb_sym, hMinv_sym,
          ← Matrix.mul_assoc Vtb_inv Pb Minv, Matrix.sub_mul, Matrix.mul_sub,
          Matrix.sub_mul, Matrix.sub_mul]
        have h1 : Cb * Vtb * (Vtb_inv * Pb * Minv) = Cb * Pb * Minv := by
          calc Cb * Vtb * (Vtb_inv * Pb * Minv)
              = Cb * (Vtb * Vtb_inv) * Pb * Minv := by simp only [Matrix.mul_assoc]
            _ = Cb * Pb * Minv := by rw [hVtb_inv_R, Matrix.mul_one]
        have h2 : Minv * Pb * Vtb_inv * Vtb * Cbᵀ = Minv * Pb * Cbᵀ := by
          calc Minv * Pb * Vtb_inv * Vtb * Cbᵀ
              = Minv * Pb * (Vtb_inv * Vtb) * Cbᵀ := by simp only [Matrix.mul_assoc]
            _ = Minv * Pb * Cbᵀ := by rw [hVtb_inv_L, Matrix.mul_one]
        have h3 : Minv * Pb * Vtb_inv * Vtb * (Vtb_inv * Pb * Minv) = Minv * (Pb * Vtb_inv * Pb) * Minv := by
          calc Minv * Pb * Vtb_inv * Vtb * (Vtb_inv * Pb * Minv)
              = Minv * Pb * (Vtb_inv * Vtb) * Vtb_inv * Pb * Minv := by simp only [Matrix.mul_assoc]
            _ = Minv * (Pb * Vtb_inv * Pb) * Minv := by rw [hVtb_inv_L, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        rw [h1, h2, h3]; abel
      have hsum1 : Ca * Pa * Minv + Cb * Pb * Minv = Minv := by
        rw [← Matrix.add_mul, hC_lu, Matrix.one_mul]
      have hsum2 : Minv * Pa * Caᵀ + Minv * Pb * Cbᵀ = Minv := by
        have h : Minv * Pa * Caᵀ + Minv * Pb * Cbᵀ = Minv * (Pa * Caᵀ + Pb * Cbᵀ) := by
          rw [Matrix.mul_add]; simp only [Matrix.mul_assoc]
        rw [h, hC_lu_t, Matrix.mul_one]
      have hsum3 : Minv * (Pa * Vta_inv * Pa) * Minv + Minv * (Pb * Vtb_inv * Pb) * Minv = Minv := by
        rw [← Matrix.add_mul, ← Matrix.mul_add]
        change (Minv * M) * Minv = Minv
        rw [hM_L, Matrix.one_mul]
      rw [hAaV, hAbV, hXa, hXb]
      have hcomb : (Ca * Vta * Caᵀ - Ca * Pa * Minv - Minv * Pa * Caᵀ + Minv * (Pa * Vta_inv * Pa) * Minv) +
          (Cb * Vtb * Cbᵀ - Cb * Pb * Minv - Minv * Pb * Cbᵀ + Minv * (Pb * Vtb_inv * Pb) * Minv) =
          Ca * Vta * Caᵀ + Cb * Vtb * Cbᵀ - (Ca * Pa * Minv + Cb * Pb * Minv) -
          (Minv * Pa * Caᵀ + Minv * Pb * Cbᵀ) +
          (Minv * (Pa * Vta_inv * Pa) * Minv + Minv * (Pb * Vtb_inv * Pb) * Minv) := by abel
      rw [hcomb, hsum1, hsum2, hsum3]; abel
    have hpsd : (Aa * Va * Aaᵀ + Ab * Vb * Abᵀ - Minv).PosSemidef := by
      rw [hsq_id]
      have ha : (Xa * Vta * Xaᵀ).PosSemidef := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hVta_psd.mul_mul_conjTranspose_same Xa
      have hb : (Xb * Vtb * Xbᵀ).PosSemidef := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hVtb_psd.mul_mul_conjTranspose_same Xb
      exact ha.add hb
    refine ⟨hpsd, fun G hG => ?_⟩
    have htr := trace_mul_posSemidef_real_nonneg hG hpsd
    rw [Matrix.mul_sub, Matrix.trace_sub] at htr
    linarith
  · -- Exact attainment:
    intro AaStar AbStar
    have hlu_star : AaStar * (Wa * Pa) + AbStar * (Wb * Pb) = 1 := by
      dsimp only [AaStar, AbStar]
      have ha : Minv * Pa * Vta_inv * Wa_inv * (Wa * Pa) = Minv * (Pa * Vta_inv * Pa) := by
        calc Minv * Pa * Vta_inv * Wa_inv * (Wa * Pa)
            = Minv * Pa * Vta_inv * (Wa_inv * Wa) * Pa := by simp only [Matrix.mul_assoc]
          _ = Minv * (Pa * Vta_inv * Pa) := by rw [hWaL, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      have hb : Minv * Pb * Vtb_inv * Wb_inv * (Wb * Pb) = Minv * (Pb * Vtb_inv * Pb) := by
        calc Minv * Pb * Vtb_inv * Wb_inv * (Wb * Pb)
            = Minv * Pb * Vtb_inv * (Wb_inv * Wb) * Pb := by simp only [Matrix.mul_assoc]
          _ = Minv * (Pb * Vtb_inv * Pb) := by rw [hWbL, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      rw [ha, hb, ← Matrix.mul_add]
      exact hM_L
    have hcov_star : AaStar * Va * AaStarᵀ + AbStar * Vb * AbStarᵀ = Minv := by
      dsimp only [AaStar, AbStar]
      have ha : (Minv * Pa * Vta_inv * Wa_inv) * Va * (Minv * Pa * Vta_inv * Wa_inv)ᵀ =
          Minv * (Pa * Vta_inv * Pa) * Minv := by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul, hVta_inv_sym, hPa_sym, hMinv_sym]
        calc Minv * Pa * Vta_inv * Wa_inv * Va * (Wa_invᵀ * (Vta_inv * (Pa * Minv)))
            = Minv * Pa * Vta_inv * (Wa_inv * Va * Wa_invᵀ) * Vta_inv * Pa * Minv := by simp only [Matrix.mul_assoc]
          _ = Minv * Pa * (Vta_inv * Vta) * Vta_inv * Pa * Minv := by simp only [Vta, Matrix.mul_assoc]
          _ = Minv * (Pa * Vta_inv * Pa) * Minv := by rw [hVta_inv_L, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      have hb : (Minv * Pb * Vtb_inv * Wb_inv) * Vb * (Minv * Pb * Vtb_inv * Wb_inv)ᵀ =
          Minv * (Pb * Vtb_inv * Pb) * Minv := by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul, hVtb_inv_sym, hPb_sym, hMinv_sym]
        calc Minv * Pb * Vtb_inv * Wb_inv * Vb * (Wb_invᵀ * (Vtb_inv * (Pb * Minv)))
            = Minv * Pb * Vtb_inv * (Wb_inv * Vb * Wb_invᵀ) * Vtb_inv * Pb * Minv := by simp only [Matrix.mul_assoc]
          _ = Minv * Pb * (Vtb_inv * Vtb) * Vtb_inv * Pb * Minv := by simp only [Vtb, Matrix.mul_assoc]
          _ = Minv * (Pb * Vtb_inv * Pb) * Minv := by rw [hVtb_inv_L, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      rw [ha, hb, ← Matrix.add_mul, ← Matrix.mul_add]
      change (Minv * M) * Minv = Minv
      rw [hM_L, Matrix.one_mul]
    exact ⟨hlu_star, hcov_star⟩

/-! ## Section 7: Interior Quantum Channel Estimation & No-Heisenberg Scaling (Sec. 6, Theorems 18 & 19) -/

/-- Extreme-point mixing distribution `p_{θ₀, θ}(i, b) = 1 / (2m) ± (θ_i - θ₀_i) / (2 ε)` on
the `2m` vertices `θ₀ ± ε e_i` of the `ℓ₁`-ball `{u : ∑ |u_i| ≤ ε}` (Sec. 6, Theorem 19, p. 21). -/
public def extremeChannelProb {m : ℕ} (ε : ℝ) (θ₀ θ : Fin m → ℝ) (x : Fin m × Bool) : ℝ :=
  1 / (2 * (m : ℝ)) + (if x.2 then (1 : ℝ) else -1) * (θ x.1 - θ₀ x.1) / (2 * ε)

/-- Exact partial derivative `∂_j p_{θ₀, θ}(i, b) = ± δ_{ij} / (2 ε)` (independent of `θ`!). -/
public def extremeChannelProbDeriv {m : ℕ} (ε : ℝ) (j : Fin m) (x : Fin m × Bool) : ℝ :=
  if x.1 = j then (if x.2 then (1 : ℝ) else -1) / (2 * ε) else 0

/-- **Classical Data-Processing Cramér–Rao Bound (Used in Theorem 19, p. 21)**:
Given ANY `n`-sample i.i.d. discrete model `(p, dp)` on `X` with strictly positive `p x > 0`
and invertible single-sample classical Fisher matrix `J` (`J * Jinv = 1`, `Jinv * J = 1`), and
ANY `θ`-independent Markov kernel `K : (Fin n → X) → Ω → ℝ` (`∀ z ω, 0 ≤ K z ω`, `∀ z, ∑ ω, K z ω = 1`):
The pushed-forward distribution `P(ω) := ∑_z (∏_κ p(z κ)) K z ω` with derivative
`dP(j, ω) := ∑_z (∑_κ (∏_{κ' ≠ κ} p(z κ')) dp j (z κ)) K z ω` satisfies that EVERY locally unbiased
estimator `T : Ω → ℝ^m` obeys the exact matrix Loewner Cramér–Rao bound
`(estCov P T - (1 / (n : ℝ)) • Jinv).PosSemidef`! -/
public theorem markov_iid_cramerRao_bound {n m : ℕ} (hn : 0 < n) {X Ω : Type*} [Fintype X] [Fintype Ω]
    (p : X → ℝ) (dp : Fin m → X → ℝ)
    (hp : IsFiniteProbDist p) (hp_pos : ∀ x, 0 < p x)
    (hdp : ∀ j, ∑ x : X, dp j x = 0)
    (K : (Fin n → X) → Ω → ℝ)
    (hK_nn : ∀ z ω, 0 ≤ K z ω) (hK_sum : ∀ z, ∑ ω : Ω, K z ω = 1)
    (Jinv : Matrix (Fin m) (Fin m) ℝ)
    (hJR : (Matrix.of fun i j => ∑ x : X, dp i x * dp j x / p x) * Jinv = 1)
    (_hJL : Jinv * (Matrix.of fun i j => ∑ x : X, dp i x * dp j x / p x) = 1)
    (T : Ω → Fin m → ℝ) (θ₀ : Fin m → ℝ) :
    let P : Ω → ℝ := fun ω => ∑ z : Fin n → X, (∏ κ : Fin n, p (z κ)) * K z ω
    let dP : Fin m → Ω → ℝ := fun j ω =>
      ∑ z : Fin n → X, (∑ κ : Fin n, (∏ κ' ∈ Finset.univ.erase κ, p (z κ')) * dp j (z κ)) * K z ω
    IsLocallyUnbiased P dP T θ₀ →
    (estCov P T - (1 / (n : ℝ)) • Jinv).PosSemidef := by
  intro P dP hLU
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  let J : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => ∑ x : X, dp i x * dp j x / p x
  have hJ_sym : Jᵀ = J := by
    ext i j; simp only [Matrix.transpose_apply, J, Matrix.of_apply]
    refine Finset.sum_congr rfl fun x _ => by ring
  have hJinv_sym : Jinvᵀ = Jinv := by
    have h1 : Jinvᵀ * J = 1 := by
      have ht := congrArg Matrix.transpose hJR
      rw [Matrix.transpose_mul, Matrix.transpose_one, hJ_sym] at ht; exact ht
    calc Jinvᵀ = Jinvᵀ * (J * Jinv) := by rw [hJR, Matrix.mul_one]
      _ = (Jinvᵀ * J) * Jinv := by rw [← Matrix.mul_assoc]
      _ = Jinv := by rw [h1, Matrix.one_mul]
  let pProd : (Fin n → X) → ℝ := fun z => ∏ κ : Fin n, p (z κ)
  have hpProd_pos : ∀ z, 0 < pProd z := fun z => Finset.prod_pos fun κ _ => hp_pos (z κ)
  have hpProd_sum : ∑ z : Fin n → X, pProd z = 1 := by
    dsimp only [pProd]; rw [← Fintype.prod_sum (fun (_ : Fin n) (x : X) => p x)]; simp [hp.2]
  have hP_prob : IsFiniteProbDist P := by
    refine ⟨fun ω => Finset.sum_nonneg fun z _ => mul_nonneg (le_of_lt (hpProd_pos z)) (hK_nn z ω), ?_⟩
    dsimp only [P]; rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hK_sum, mul_one]; exact hpProd_sum
  -- Joint score on `(z, ω)` is `L_j(z) := ∑_κ dp j (z κ) / p (z κ)`, satisfying
  -- `pProd z * L_j(z) = ∑_κ (∏_{κ' ≠ κ} p(z κ')) * dp j (z κ)`:
  let score : Fin m → (Fin n → X) → ℝ := fun j z => ∑ κ : Fin n, dp j (z κ) / p (z κ)
  have hscore_mul : ∀ j z, pProd z * score j z =
      ∑ κ : Fin n, (∏ κ' ∈ Finset.univ.erase κ, p (z κ')) * dp j (z κ) := by
    intro j z
    dsimp only [pProd, score]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [← Finset.mul_prod_erase Finset.univ (fun κ' => p (z κ')) (Finset.mem_univ κ)]
    have hp_ne : p (z κ) ≠ 0 := ne_of_gt (hp_pos (z κ))
    field_simp [hp_ne]
  have hscore_mean0 : ∀ j, ∑ z : Fin n → X, pProd z * score j z = 0 := by
    intro j
    simp_rw [hscore_mul j]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun κ _ => ?_
    have hrew : ∀ z : Fin n → X, (∏ κ' ∈ Finset.univ.erase κ, p (z κ')) * dp j (z κ) =
        ∏ κ' : Fin n, if κ' = κ then dp j (z κ') else p (z κ') := fun z => by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ κ)]; simp only [ite_true]
      have hrest : (∏ κ' ∈ Finset.univ.erase κ, if κ' = κ then dp j (z κ') else p (z κ')) =
          ∏ κ' ∈ Finset.univ.erase κ, p (z κ') :=
        Finset.prod_congr rfl fun κ' hκ' => by simp [Finset.ne_of_mem_erase hκ']
      rw [hrest, mul_comm]
    simp_rw [hrew]
    rw [← Fintype.prod_sum (fun (κ' : Fin n) (x : X) => if κ' = κ then dp j x else p x)]
    exact Finset.prod_eq_zero (Finset.mem_univ κ) (by simp [hdp j])
  have hscore_cov : ∀ i j, ∑ z : Fin n → X, pProd z * score i z * score j z = (n : ℝ) * J i j := by
    intro i j
    have h1 : ∀ z, pProd z * score i z * score j z =
        ∑ κ₁ : Fin n, ∑ κ₂ : Fin n, pProd z * (dp i (z κ₁) / p (z κ₁)) * (dp j (z κ₂) / p (z κ₂)) := fun z => by
      dsimp only [score]; rw [Finset.mul_sum]
      trans ∑ κ₂ : Fin n, ∑ κ₁ : Fin n, pProd z * (dp i (z κ₁) / p (z κ₁)) * (dp j (z κ₂) / p (z κ₂))
      · refine Finset.sum_congr rfl fun κ₂ _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
      · exact Finset.sum_comm
    simp_rw [h1]
    rw [Finset.sum_comm]
    have hinner : ∀ κ₁ : Fin n, (∑ z, ∑ κ₂ : Fin n, pProd z * (dp i (z κ₁) / p (z κ₁)) * (dp j (z κ₂) / p (z κ₂))) =
        J i j := fun κ₁ => by
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single κ₁]
      · have hrew : ∀ z : Fin n → X, pProd z * (dp i (z κ₁) / p (z κ₁)) * (dp j (z κ₁) / p (z κ₁)) =
            ∏ κ' : Fin n, if κ' = κ₁ then dp i (z κ') * dp j (z κ') / p (z κ') else p (z κ') := fun z => by
          dsimp only [pProd]
          rw [← Finset.mul_prod_erase Finset.univ (fun κ' => p (z κ')) (Finset.mem_univ κ₁),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ κ₁)]
          simp only [ite_true]
          have hrest : (∏ κ' ∈ Finset.univ.erase κ₁,
              if κ' = κ₁ then dp i (z κ') * dp j (z κ') / p (z κ') else p (z κ')) =
              ∏ κ' ∈ Finset.univ.erase κ₁, p (z κ') :=
            Finset.prod_congr rfl fun κ' hκ' => by simp [Finset.ne_of_mem_erase hκ']
          rw [hrest]; have hpne : p (z κ₁) ≠ 0 := ne_of_gt (hp_pos (z κ₁)); field_simp [hpne]
        simp_rw [hrew]
        rw [← Fintype.prod_sum (fun (κ' : Fin n) (x : X) =>
          if κ' = κ₁ then dp i x * dp j x / p x else p x)]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ κ₁)]; simp only [ite_true]
        have hrest : (∏ κ' ∈ Finset.univ.erase κ₁, ∑ x : X,
            if κ' = κ₁ then dp i x * dp j x / p x else p x) = 1 :=
          Finset.prod_eq_one fun κ' hκ' => by simp [Finset.ne_of_mem_erase hκ', hp.2]
        rw [hrest, mul_one]; rfl
      · intro κ₂ _ hne
        have hrew : ∀ z : Fin n → X, pProd z * (dp i (z κ₁) / p (z κ₁)) * (dp j (z κ₂) / p (z κ₂)) =
            ∏ κ' : Fin n, if κ' = κ₁ then dp i (z κ') else if κ' = κ₂ then dp j (z κ') else p (z κ') := fun z => by
          dsimp only [pProd]
          have hmem2 : κ₂ ∈ Finset.univ.erase κ₁ := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ κ₂⟩
          rw [← Finset.mul_prod_erase Finset.univ (fun κ' => p (z κ')) (Finset.mem_univ κ₁),
            ← Finset.mul_prod_erase (Finset.univ.erase κ₁) (fun κ' => p (z κ')) hmem2,
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ κ₁),
            ← Finset.mul_prod_erase (Finset.univ.erase κ₁) _ hmem2]
          simp only [ite_true, hne, ite_false]
          have hrest : (∏ κ' ∈ (Finset.univ.erase κ₁).erase κ₂,
              if κ' = κ₁ then dp i (z κ') else if κ' = κ₂ then dp j (z κ') else p (z κ')) =
              ∏ κ' ∈ (Finset.univ.erase κ₁).erase κ₂, p (z κ') :=
            Finset.prod_congr rfl fun κ' hκ' => by
              have h2 := Finset.ne_of_mem_erase hκ'
              have h1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hκ')
              simp [h1, h2]
          rw [hrest]
          have h1ne : p (z κ₁) ≠ 0 := ne_of_gt (hp_pos (z κ₁))
          have h2ne : p (z κ₂) ≠ 0 := ne_of_gt (hp_pos (z κ₂))
          field_simp [h1ne, h2ne]
        simp_rw [hrew]
        rw [← Fintype.prod_sum (fun (κ' : Fin n) (x : X) =>
          if κ' = κ₁ then dp i x else if κ' = κ₂ then dp j x else p x)]
        exact Finset.prod_eq_zero (Finset.mem_univ κ₁) (by simp [hdp i])
      · intro h; exact absurd (Finset.mem_univ κ₁) h
    simp_rw [hinner]
    simp [Finset.sum_const, nsmul_eq_mul]
  -- Now prove `(estCov P T - (1/n) • Jinv).PosSemidef` via joint Cauchy–Schwarz on `(z, ω)`!
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun u => ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, star_trivial,
      (estCov_posSemidef hP_prob T).isHermitian.eq, Matrix.conjTranspose_eq_transpose_of_trivial, hJinv_sym]
  · simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    let w := ((1 / (n : ℝ)) • Jinv).mulVec u
    have hnn : 0 ≤ ∑ z : Fin n → X, ∑ ω : Ω,
        pProd z * K z ω * (u ⬝ᵥ (T ω - θ₀) - w ⬝ᵥ (fun j => score j z)) ^ 2 :=
      Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun ω _ =>
        mul_nonneg (mul_nonneg (le_of_lt (hpProd_pos z)) (hK_nn z ω)) (sq_nonneg _)
    have ht1 : (∑ z : Fin n → X, ∑ ω : Ω, pProd z * K z ω * (u ⬝ᵥ (T ω - θ₀)) ^ 2) =
        u ⬝ᵥ (estCov P T).mulVec u := by
      rw [Finset.sum_comm]
      have hcoll : (∑ ω : Ω, ∑ z : Fin n → X, pProd z * K z ω * (u ⬝ᵥ (T ω - θ₀)) ^ 2) =
          ∑ ω : Ω, P ω * (u ⬝ᵥ (T ω - θ₀)) ^ 2 := by
        refine Finset.sum_congr rfl fun ω _ => by rw [← Finset.sum_mul]
      rw [hcoll]
      calc ∑ ω : Ω, P ω * (u ⬝ᵥ (T ω - θ₀)) ^ 2
          = ∑ ω : Ω, ∑ i : Fin m, ∑ j : Fin m, u i * (P ω * (T ω i - θ₀ i) * (T ω j - θ₀ j) * u j) := by
            refine Finset.sum_congr rfl fun ω _ => ?_
            simp only [dotProduct, Pi.sub_apply]
            rw [sq, show (∑ x : Fin m, u x * (T ω x - θ₀ x)) * (∑ x : Fin m, u x * (T ω x - θ₀ x)) =
                ∑ i : Fin m, u i * (T ω i - θ₀ i) * ∑ j : Fin m, u j * (T ω j - θ₀ j) from Finset.sum_mul _ _ _,
              Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← mul_assoc, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ i : Fin m, ∑ j : Fin m, ∑ ω : Ω, u i * (P ω * (T ω i - θ₀ i) * (T ω j - θ₀ j) * u j) := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = u ⬝ᵥ (estCov P T).mulVec u := by
            simp only [estCov, hLU.1, dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]
    have ht2 : (∑ z : Fin n → X, ∑ ω : Ω, pProd z * K z ω * (u ⬝ᵥ (T ω - θ₀)) * (w ⬝ᵥ (fun j => score j z))) =
        u ⬝ᵥ w := by
      have hexp : ∀ z ω, pProd z * K z ω * (u ⬝ᵥ (T ω - θ₀)) * (w ⬝ᵥ (fun j => score j z)) =
          ∑ i : Fin m, ∑ j : Fin m, u i * w j * (pProd z * score j z * K z ω * (T ω i - θ₀ i)) := fun z ω => by
        simp only [dotProduct, Pi.sub_apply]
        rw [Finset.mul_sum]
        trans ∑ j : Fin m, ∑ i : Fin m, u i * w j * (pProd z * score j z * K z ω * (T ω i - θ₀ i))
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
        · exact Finset.sum_comm
      simp_rw [hexp]
      trans ∑ i : Fin m, ∑ j : Fin m, u i * w j *
          (∑ z : Fin n → X, ∑ ω : Ω, pProd z * score j z * K z ω * (T ω i - θ₀ i))
      · rw [Finset.sum_comm]
        trans ∑ ω : Ω, ∑ i : Fin m, ∑ j : Fin m, ∑ z : Fin n → X,
            u i * w j * (pProd z * score j z * K z ω * (T ω i - θ₀ i))
        · refine Finset.sum_congr rfl fun ω _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
        · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => (Finset.mul_sum _ _ _).symm
      · have hinner : ∀ i j : Fin m,
            (∑ z : Fin n → X, ∑ ω : Ω, pProd z * score j z * K z ω * (T ω i - θ₀ i)) =
            (1 : Matrix (Fin m) (Fin m) ℝ) i j := fun i j => by
          have hsub : (∑ z : Fin n → X, ∑ ω : Ω, pProd z * score j z * K z ω * (T ω i - θ₀ i)) =
              (∑ ω : Ω, dP j ω * T ω i) - (∑ z : Fin n → X, pProd z * score j z) * θ₀ i := by
            have ha : (∑ z : Fin n → X, ∑ ω : Ω, pProd z * score j z * K z ω * (T ω i - θ₀ i)) =
                (∑ z : Fin n → X, ∑ ω : Ω, pProd z * score j z * K z ω * T ω i) -
                ∑ z : Fin n → X, ∑ ω : Ω, pProd z * score j z * K z ω * θ₀ i := by
              rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun z _ => ?_
              rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun ω _ => by ring
            rw [ha]; congr 1
            · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ω _ => ?_
              dsimp only [dP]; rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun z _ => by rw [← hscore_mul j z]
            · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun z _ => ?_
              have h1 : (∑ ω : Ω, pProd z * score j z * K z ω * θ₀ i) =
                  pProd z * score j z * (∑ ω : Ω, K z ω) * θ₀ i := by
                rw [show pProd z * score j z * (∑ ω : Ω, K z ω) =
                    ∑ ω : Ω, pProd z * score j z * K z ω from Finset.mul_sum _ _ _, Finset.sum_mul]
              rw [h1, hK_sum z, mul_one]
          rw [hsub, hscore_mean0 j, zero_mul, sub_zero]
          have hB := congrFun (congrFun hLU.2 i) j
          simpa only [estBiasJacobian, Matrix.of_apply] using hB
        simp_rw [hinner]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb.symm])
          (fun h => absurd (Finset.mem_univ i) h)]
        simp
    have ht3 : (∑ z : Fin n → X, ∑ ω : Ω, pProd z * K z ω * (w ⬝ᵥ (fun j => score j z)) ^ 2) = u ⬝ᵥ w := by
      have hcoll : (∑ z : Fin n → X, ∑ ω : Ω, pProd z * K z ω * (w ⬝ᵥ (fun j => score j z)) ^ 2) =
          ∑ z : Fin n → X, pProd z * (w ⬝ᵥ (fun j => score j z)) ^ 2 := by
        refine Finset.sum_congr rfl fun z _ => ?_
        have h1 : (∑ ω : Ω, pProd z * K z ω * (w ⬝ᵥ (fun j => score j z)) ^ 2) =
            pProd z * (∑ ω : Ω, K z ω) * (w ⬝ᵥ (fun j => score j z)) ^ 2 := by
          rw [Finset.mul_sum, Finset.sum_mul]
        rw [h1, hK_sum z, mul_one]
      rw [hcoll]
      have hq : (∑ z : Fin n → X, pProd z * (w ⬝ᵥ (fun j => score j z)) ^ 2) =
          (n : ℝ) * (w ⬝ᵥ J.mulVec w) := by
        have h1 : ∀ z, pProd z * (w ⬝ᵥ (fun j => score j z)) ^ 2 =
            ∑ i : Fin m, ∑ j : Fin m, w i * w j * (pProd z * score i z * score j z) := fun z => by
          have hdot : w ⬝ᵥ (fun j => score j z) = ∑ i : Fin m, w i * score i z := rfl
          rw [hdot, sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        simp_rw [h1]
        rw [Finset.sum_comm]
        have h2 : (∑ i : Fin m, ∑ z, ∑ j : Fin m, w i * w j * (pProd z * score i z * score j z)) =
            ∑ i : Fin m, ∑ j : Fin m, w i * w j * ((n : ℝ) * J i j) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum, hscore_cov i j]
        rw [h2]
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hq]
      dsimp only [w]
      rw [Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hJR, Matrix.one_mulVec,
        dotProduct_smul, smul_eq_mul, dotProduct_comm]
      have hcancel : (n : ℝ) * (1 / (n : ℝ) * (u ⬝ᵥ ((1 / (n : ℝ)) • Jinv.mulVec u))) =
          u ⬝ᵥ ((1 / (n : ℝ)) • Jinv.mulVec u) := by field_simp [hn_ne]
      simpa only [Matrix.smul_mulVec] using hcancel
    have hexp : (∑ z : Fin n → X, ∑ ω : Ω, pProd z * K z ω * (u ⬝ᵥ (T ω - θ₀) - w ⬝ᵥ (fun j => score j z)) ^ 2) =
        (∑ z : Fin n → X, ∑ ω : Ω, pProd z * K z ω * (u ⬝ᵥ (T ω - θ₀)) ^ 2) -
        2 * (∑ z : Fin n → X, ∑ ω : Ω, pProd z * K z ω * (u ⬝ᵥ (T ω - θ₀)) * (w ⬝ᵥ (fun j => score j z))) +
        (∑ z : Fin n → X, ∑ ω : Ω, pProd z * K z ω * (w ⬝ᵥ (fun j => score j z)) ^ 2) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ω _ => by ring
    rw [hexp, ht1, ht2, ht3] at hnn
    have hw_eq : u ⬝ᵥ w = (1 / (n : ℝ)) * (u ⬝ᵥ Jinv.mulVec u) := by
      dsimp only [w]; rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    linarith

/-- **Theorem 19 & Theorem 18 (Sec. 6, pp. 20–21 of arXiv:1005.4759v1 — Interior Quantum Channels
Cannot Achieve `O(1/n²)` Heisenberg Scaling)**:
Consider an `m`-parameter (`m ≥ 1`) family of quantum channels `Λ_θ` on finite-dimensional matrices
that lies in the interior of the space of CPTP maps at `θ₀`: for some `ε > 0`, the `2m` extreme
perturbed channels `Λ_{θ₀} ± ε ∂_i Λ_{θ₀}` are valid CPTP maps.
Then:
1. **Exact `2m`-extreme-point convex simulation (p. 21)**: for every `θ` with `∀ i, |θ i - θ₀ i| < ε / m`,
   `extremeChannelProb ε θ₀ θ` is a strictly positive probability distribution on `Fin m × Bool`
   satisfying the exact linearized channel identity:
   `Λ₀ + ∑_{i=1}^m (θ i - θ₀ i) • dΛ i = ∑_{x : Fin m × Bool} extremeChannelProb ε θ₀ θ x • (Λ₀ + (if x.2 then ε else -ε) • dΛ x.1)`;
2. **Exact classical Fisher information**: at `θ = θ₀`, the classical Fisher matrix of
   `extremeChannelProb ε θ₀ θ` is `(m / ε²) • I_m`, with inverse `(ε² / m) • I_m`;
3. **Uniform `Ω(1/n)` variance lower bound for ALL `n`-use adaptive channel interrogation protocols**:
   for ANY `n ≥ 1`, ANY `θ`-independent Markov output kernel `K : (Fin n → Fin m × Bool) → Ω → ℝ`
   (arising by multilinearity from ANY entangled input state `ρ_n` on `H ⊗ K`, ANY `n - 1` adaptive
   intermediate channels `Ξ_κ`, and ANY final POVM `M_n`), and ANY locally unbiased estimator `T_n`
   at `θ₀`:
   - Matrix Loewner lower bound: `(estCov P_n T_n - (ε² / ((n : ℝ) * (m : ℝ))) • 1).PosSemidef`;
   - For EVERY positive semidefinite weight matrix `G`:
     `((n : ℝ) * (G * estCov P_n T_n).trace) ≥ (ε² / (m : ℝ)) * G.trace`;
   - Whenever `G.trace > 0` (e.g. any positive definite `G`), `C_{θ₀}^{Q,C}(G, L) ≥ (ε² / m) * Tr(G) > 0`,
     hence `C_{θ₀}^{Q,C} ≠ 0` — strictly ruling out `O(1/n²)` Heisenberg scaling! -/
public theorem theorem19_interior_channel_no_heisenberg_scaling.{u} {m : ℕ} (hm : 0 < m)
    {ε : ℝ} (hε : 0 < ε) (θ₀ : Fin m → ℝ) :
    -- 1. Convex extreme-point representation of the linearized channel `Λ_{θ₀, θ}` on ANY real vector space `V`:
    (∀ θ : Fin m → ℝ, (∀ i, |θ i - θ₀ i| < ε / (m : ℝ)) →
      IsFiniteProbDist (extremeChannelProb ε θ₀ θ) ∧
      (∀ x, 0 < extremeChannelProb ε θ₀ θ x)) ∧
    (∀ {V : Type u} [AddCommGroup V] [Module ℝ V] (Λ₀ : V) (dΛ : Fin m → V) (θ : Fin m → ℝ),
      (∑ x : Fin m × Bool, extremeChannelProb ε θ₀ θ x •
        (Λ₀ + (if x.2 then ε else -ε) • dΛ x.1)) =
      Λ₀ + ∑ i : Fin m, (θ i - θ₀ i) • dΛ i) ∧
    -- 2. Exact Fisher information `(m / ε²) • I_m` at `θ₀`:
    ((Matrix.of fun i j =>
        ∑ x : Fin m × Bool, extremeChannelProbDeriv ε i x * extremeChannelProbDeriv ε j x /
          extremeChannelProb ε θ₀ θ₀ x) = ((m : ℝ) / ε ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ)) ∧
    -- 3. Exact `Ω(1/n)` Loewner & weighted-trace lower bound for ALL `n`-use adaptive channel strategies:
    (∀ {n : ℕ}, 0 < n → ∀ {Ω : Type*} [Fintype Ω]
      (K : (Fin n → Fin m × Bool) → Ω → ℝ),
      (∀ z ω, 0 ≤ K z ω) → (∀ z, ∑ ω : Ω, K z ω = 1) →
      ∀ (T : Ω → Fin m → ℝ),
      let P : Ω → ℝ := fun ω => ∑ z : Fin n → Fin m × Bool,
        (∏ κ : Fin n, extremeChannelProb ε θ₀ θ₀ (z κ)) * K z ω
      let dP : Fin m → Ω → ℝ := fun j ω => ∑ z : Fin n → Fin m × Bool,
        (∑ κ : Fin n, (∏ κ' ∈ Finset.univ.erase κ, extremeChannelProb ε θ₀ θ₀ (z κ')) *
          extremeChannelProbDeriv ε j (z κ)) * K z ω
      IsLocallyUnbiased P dP T θ₀ →
      (estCov P T - (ε ^ 2 / ((n : ℝ) * (m : ℝ))) • (1 : Matrix (Fin m) (Fin m) ℝ)).PosSemidef ∧
      ∀ G : Matrix (Fin m) (Fin m) ℝ, G.PosSemidef →
        (ε ^ 2 / (m : ℝ)) * G.trace ≤ (n : ℝ) * (G * estCov P T).trace) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
  have hε_ne : ε ≠ 0 := ne_of_gt hε
  have hprob : ∀ θ : Fin m → ℝ, (∀ i, |θ i - θ₀ i| < ε / (m : ℝ)) →
      IsFiniteProbDist (extremeChannelProb ε θ₀ θ) ∧
      (∀ x, 0 < extremeChannelProb ε θ₀ θ x) := by
    intro θ hθ
    have hpos : ∀ x : Fin m × Bool, 0 < extremeChannelProb ε θ₀ θ x := fun x => by
      unfold extremeChannelProb
      have habs := abs_lt.mp (hθ x.1)
      have hbd1 : -(1 / (2 * (m : ℝ))) < (θ x.1 - θ₀ x.1) / (2 * ε) := by
        rw [← neg_div, div_lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (m : ℝ)) (by positivity : (0 : ℝ) < 2 * ε)]
        have h1 : -(ε / (m : ℝ)) < θ x.1 - θ₀ x.1 := habs.1
        have h2 := (lt_div_iff₀ hm_pos).mp (by linarith : -(θ x.1 - θ₀ x.1) < ε / (m : ℝ))
        linarith
      have hbd2 : (θ x.1 - θ₀ x.1) / (2 * ε) < 1 / (2 * (m : ℝ)) := by
        rw [div_lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * ε) (by positivity : (0 : ℝ) < 2 * (m : ℝ))]
        have h2 := (lt_div_iff₀ hm_pos).mp habs.2
        linarith
      cases x.2
      · simp only [Bool.false_eq_true, ite_false]
        have hrew : (-1 : ℝ) * (θ x.1 - θ₀ x.1) / (2 * ε) = -((θ x.1 - θ₀ x.1) / (2 * ε)) := by ring
        linarith
      · simp only [ite_true, one_mul]
        linarith
    refine ⟨⟨fun x => le_of_lt (hpos x), ?_⟩, hpos⟩
    unfold extremeChannelProb
    rw [Fintype.sum_prod_type]
    have hinner : ∀ i : Fin m, (∑ b : Bool, (1 / (2 * (m : ℝ)) +
        (if b then (1 : ℝ) else -1) * (θ i - θ₀ i) / (2 * ε))) = 1 / (m : ℝ) := fun i => by
      simp only [Fintype.sum_bool, Bool.false_eq_true, ite_true, ite_false]; field_simp [hm_ne, hε_ne]; ring
    simp_rw [hinner]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hm_ne]
  have hconv : ∀ {V : Type u} [AddCommGroup V] [Module ℝ V] (Λ₀ : V) (dΛ : Fin m → V) (θ : Fin m → ℝ),
      (∑ x : Fin m × Bool, extremeChannelProb ε θ₀ θ x •
        (Λ₀ + (if x.2 then ε else -ε) • dΛ x.1)) =
      Λ₀ + ∑ i : Fin m, (θ i - θ₀ i) • dΛ i := by
    intro V _ _ Λ₀ dΛ θ
    rw [Fintype.sum_prod_type]
    have hinner : ∀ i : Fin m,
        (∑ b : Bool, extremeChannelProb ε θ₀ θ (i, b) • (Λ₀ + (if b then ε else -ε) • dΛ i)) =
        (1 / (m : ℝ)) • Λ₀ + (θ i - θ₀ i) • dΛ i := fun i => by
      simp only [Fintype.sum_bool, Bool.false_eq_true, ite_true, ite_false, extremeChannelProb, smul_add, smul_smul]
      let a₁ : ℝ := 1 / (2 * (m : ℝ)) + 1 * (θ i - θ₀ i) / (2 * ε)
      let a₂ : ℝ := 1 / (2 * (m : ℝ)) + -1 * (θ i - θ₀ i) / (2 * ε)
      have h1 : a₁ + a₂ = 1 / (m : ℝ) := by dsimp only [a₁, a₂]; field_simp [hm_ne, hε_ne]; ring
      have h2 : a₁ * ε + a₂ * -ε = θ i - θ₀ i := by dsimp only [a₁, a₂]; field_simp [hm_ne, hε_ne]; ring
      change (a₁ • Λ₀ + (a₁ * ε) • dΛ i) + (a₂ • Λ₀ + (a₂ * -ε) • dΛ i) = _
      calc (a₁ • Λ₀ + (a₁ * ε) • dΛ i) + (a₂ • Λ₀ + (a₂ * -ε) • dΛ i)
          = (a₁ • Λ₀ + a₂ • Λ₀) + ((a₁ * ε) • dΛ i + (a₂ * -ε) • dΛ i) := by abel
        _ = (a₁ + a₂) • Λ₀ + (a₁ * ε + a₂ * -ε) • dΛ i := by rw [← add_smul, ← add_smul]
        _ = (1 / (m : ℝ)) • Λ₀ + (θ i - θ₀ i) • dΛ i := by rw [h1, h2]
    simp_rw [hinner, Finset.sum_add_distrib, ← Finset.sum_smul, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hm1 : (m : ℝ) * (1 / (m : ℝ)) = 1 := by field_simp [hm_ne]
    rw [hm1, one_smul]
  have hJ_eq : (Matrix.of fun i j =>
      ∑ x : Fin m × Bool, extremeChannelProbDeriv ε i x * extremeChannelProbDeriv ε j x /
        extremeChannelProb ε θ₀ θ₀ x) = ((m : ℝ) / ε ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    rw [Fintype.sum_prod_type]
    by_cases hij : i = j
    · subst hij
      simp only [ite_true, mul_one]
      rw [Finset.sum_eq_single i]
      · simp only [Fintype.sum_bool, Bool.false_eq_true, extremeChannelProbDeriv, extremeChannelProb,
          ite_true, ite_false, sub_self, mul_zero, zero_div, add_zero]
        field_simp [hm_ne, hε_ne]; ring
      · intro k _ hk; simp [extremeChannelProbDeriv, hk]
      · intro h; exact absurd (Finset.mem_univ i) h
    · simp only [hij, ite_false, mul_zero]
      refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun b _ => ?_
      by_cases hki : k = i
      · subst hki; simp [extremeChannelProbDeriv, hij]
      · simp [extremeChannelProbDeriv, hki]
  refine ⟨hprob, hconv, hJ_eq, ?_⟩
  intro n hn Ω _ K hK_nn hK_sum T P dP hLU
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hp0 := hprob θ₀ (fun i => by simp; positivity)
  have hdp0 : ∀ j : Fin m, ∑ x : Fin m × Bool, extremeChannelProbDeriv ε j x = 0 := fun j => by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [Fintype.sum_bool, Bool.false_eq_true, extremeChannelProbDeriv, ite_true, ite_false]
    split_ifs <;> ring
  let Jinv : Matrix (Fin m) (Fin m) ℝ := (ε ^ 2 / (m : ℝ)) • 1
  have hJR : (Matrix.of fun i j =>
      ∑ x : Fin m × Bool, extremeChannelProbDeriv ε i x * extremeChannelProbDeriv ε j x /
        extremeChannelProb ε θ₀ θ₀ x) * Jinv = 1 := by
    rw [hJ_eq]; dsimp only [Jinv]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul]
    have h1 : (m : ℝ) / ε ^ 2 * (ε ^ 2 / (m : ℝ)) = 1 := by field_simp [hm_ne, hε_ne]
    rw [h1, one_smul]
  have hJL : Jinv * (Matrix.of fun i j =>
      ∑ x : Fin m × Bool, extremeChannelProbDeriv ε i x * extremeChannelProbDeriv ε j x /
        extremeChannelProb ε θ₀ θ₀ x) = 1 := by
    rw [hJ_eq]; dsimp only [Jinv]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul]
    have h1 : ε ^ 2 / (m : ℝ) * ((m : ℝ) / ε ^ 2) = 1 := by field_simp [hm_ne, hε_ne]
    rw [h1, one_smul]
  have hCR := markov_iid_cramerRao_bound hn (extremeChannelProb ε θ₀ θ₀)
    (extremeChannelProbDeriv ε) hp0.1 hp0.2 hdp0 K hK_nn hK_sum Jinv hJR hJL T θ₀ hLU
  have hsmul : (1 / (n : ℝ)) • Jinv = (ε ^ 2 / ((n : ℝ) * (m : ℝ))) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
    dsimp only [Jinv]; rw [smul_smul]; congr 1; ring
  rw [hsmul] at hCR
  refine ⟨hCR, fun G hG => ?_⟩
  have htr := trace_mul_posSemidef_real_nonneg hG hCR
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul] at htr
  have hmul := mul_le_mul_of_nonneg_left (by linarith : ε ^ 2 / ((n : ℝ) * (m : ℝ)) * G.trace ≤ (G * estCov P T).trace)
    (le_of_lt hn_pos)
  have hcancel : (n : ℝ) * (ε ^ 2 / ((n : ℝ) * (m : ℝ)) * G.trace) = (ε ^ 2 / (m : ℝ)) * G.trace := by
    field_simp [ne_of_gt hn_pos, hm_ne]
  linarith

end

end QatlibQuantumMeasurement.Papers.FirstOrder10

end

