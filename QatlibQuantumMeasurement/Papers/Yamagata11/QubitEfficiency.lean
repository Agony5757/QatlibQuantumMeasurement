module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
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
public import QatlibQuantumMeasurement.Papers.Yamagata11.PauliFisher

/-!
# Efficiency of Quantum State Tomography for Qubits

Complete formalization of the main theorems, lemmas, and appendices of

  Koichi Yamagata, *Efficiency of quantum state tomography for qubits*,
  arXiv:1010.3813v2 (May 2011).

Extends `QatlibQuantumMeasurement.Papers.Yamagata11.PauliFisher` (preserving all existing
declarations unchanged) with:
- Section 2: Lemma 4 (exact qubit SLD `L_μ`), Lemma 5 (`J_x = (I - |x⟩⟨x|)⁻¹`),
  Lemma 6 (`Tr(J_x⁻¹ F_x) = 1` & unique weight `H_x = k F_x J_x⁻¹ F_x`), and Theorem 3
  (unique optimal weight `H_x^{(T)}` for Pauli tomography) together with **Confirmed Erratum `e001`**
  (Proof of Theorem 3, p. 6 prints `9 k H_x^{(T)}` in place of `(k / 9) H_x^{(T)}`);
- Section 3: Eqs. (17)–(21) exact weighted-risk comparison `c_x^{(T)} ≥ c_x` for every
  rotationally symmetric weight `H_x^{(f,g)}` and exact `r → 1⁻` limits for `H = J_x` and `H = I`;
- Appendix A: Lemmas 7–13 and Propositions 1–2 (Nagaoka–Hayashi–Gill–Massar theorem,
  general `d`-dimensional Gill–Massar trace bound `Tr(ĝ_θ(M)) ≤ dim H - 1`, POVM convexity,
  rank-1 spectral PVM realization, achievable Fisher-matrix set, global trace-inverse
  minimization, and explicit randomized optimal measurement);
- Appendix B: `SO(3)`-equivariant symmetric weight representation Eq. (29);
- Appendix C: Second-order expansion of the qubit Bures distance in terms of `J_x` Eq. (33).
-/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.Yamagata11

open scoped Matrix ComplexOrder
open Matrix Filter Topology
open QatlibQuantumMeasurement.Papers.Sugiyama13 (QubitBloch pauliSign)

/-! ## Section 1: Real Symmetric Matrix Square Roots & Lemma 13 -/

/-- Real symmetric square root `√A = U diag(√λ_i) Uᵀ` of a positive definite real matrix `A`. -/
noncomputable def symSqrt {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.PosDef) :
    Matrix (Fin d) (Fin d) ℝ :=
  let U : Matrix (Fin d) (Fin d) ℝ := (hA.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  U * Matrix.diagonal (fun i => Real.sqrt (hA.isHermitian.eigenvalues i)) * Uᵀ

/-- Real symmetric inverse square root `A^{-1/2} = U diag(1 / √λ_i) Uᵀ` of a positive definite
real matrix `A`. -/
noncomputable def symInvSqrt {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.PosDef) :
    Matrix (Fin d) (Fin d) ℝ :=
  let U : Matrix (Fin d) (Fin d) ℝ := (hA.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  U * Matrix.diagonal (fun i => (Real.sqrt (hA.isHermitian.eigenvalues i))⁻¹) * Uᵀ

private lemma real_eigenvectorUnitary_mul_transpose {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hH : A.IsHermitian) :
    let U : Matrix (Fin d) (Fin d) ℝ := (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
    U * Uᵀ = 1 ∧ Uᵀ * U = 1 := by
  intro U
  constructor
  · have h := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  · have h := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h

private lemma real_spectral_eq {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hH : A.IsHermitian) :
    let U : Matrix (Fin d) (Fin d) ℝ := (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
    A = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
  intro U
  simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using hH.spectral_theorem

private lemma real_transpose_eq_self {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hH : A.IsHermitian) :
    Aᵀ = A := by
  simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hH

private lemma posSemidef_of_orth_diag {d : ℕ} (U : Matrix (Fin d) (Fin d) ℝ)
    (lam : Fin d → ℝ) (hlam : ∀ i, 0 ≤ lam i) :
    (U * Matrix.diagonal lam * Uᵀ).PosSemidef := by
  have hd : (Matrix.diagonal lam).PosSemidef := Matrix.PosSemidef.diagonal hlam
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hd.mul_mul_conjTranspose_same U

private lemma posDef_of_orth_diag {d : ℕ} (U : Matrix (Fin d) (Fin d) ℝ)
    (hU : U * Uᵀ = 1) (lam : Fin d → ℝ) (hlam : ∀ i, 0 < lam i) :
    (U * Matrix.diagonal lam * Uᵀ).PosDef := by
  have hd : (Matrix.diagonal lam).PosDef := Matrix.PosDef.diagonal hlam
  have hinj : Function.Injective Uᵀ.mulVec := by
    intro x y hxy
    have h1 := congrArg U.mulVec hxy
    simp only [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec] at h1
    exact h1
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
    hd.conjTranspose_mul_mul_same hinj

lemma posDef_conj_same {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) : (B * A * B).PosDef := by
  have hBt : Bᵀ = B := real_transpose_eq_self hB.isHermitian
  have hinj : Function.Injective B.mulVec := by
    intro x y hxy
    have hsub : B *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
    by_contra hne
    have hne' : x - y ≠ 0 := sub_ne_zero.mpr hne
    have hpos := hB.dotProduct_mulVec_pos hne'
    rw [hsub, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial, hBt] using
    hA.conjTranspose_mul_mul_same hinj

/-- Core properties of `symSqrt` and `symInvSqrt`: symmetry, positive definiteness,
squaring to `A` and `A⁻¹`, mutual inverse, and `A` invertibility. -/
theorem symSqrt_and_symInvSqrt_props {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) :
    (symSqrt A hA).PosDef ∧
    (symInvSqrt A hA).PosDef ∧
    symSqrt A hA * symSqrt A hA = A ∧
    symSqrt A hA * symInvSqrt A hA = 1 ∧
    symInvSqrt A hA * symSqrt A hA = 1 ∧
    symInvSqrt A hA * symInvSqrt A hA = A⁻¹ ∧
    A * A⁻¹ = 1 ∧
    A⁻¹ * A = 1 ∧
    A⁻¹.PosDef := by
  let U : Matrix (Fin d) (Fin d) ℝ := (hA.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  let ev : Fin d → ℝ := hA.isHermitian.eigenvalues
  have hev : ∀ i, 0 < ev i := hA.eigenvalues_pos
  obtain ⟨hUU, hU'U⟩ := real_eigenvectorUnitary_mul_transpose hA.isHermitian
  have hspec : A = U * Matrix.diagonal ev * Uᵀ := real_spectral_eq hA.isHermitian
  have hS_def : symSqrt A hA = U * Matrix.diagonal (fun i => Real.sqrt (ev i)) * Uᵀ := rfl
  have hIS_def : symInvSqrt A hA = U * Matrix.diagonal (fun i => (Real.sqrt (ev i))⁻¹) * Uᵀ := rfl
  have hS_pd : (symSqrt A hA).PosDef := by
    rw [hS_def]; exact posDef_of_orth_diag U hUU _ (fun i => Real.sqrt_pos.mpr (hev i))
  have hIS_pd : (symInvSqrt A hA).PosDef := by
    rw [hIS_def]; exact posDef_of_orth_diag U hUU _ (fun i => inv_pos.mpr (Real.sqrt_pos.mpr (hev i)))
  have hSS : symSqrt A hA * symSqrt A hA = A := by
    rw [hS_def]
    calc U * Matrix.diagonal (fun i => Real.sqrt (ev i)) * Uᵀ *
            (U * Matrix.diagonal (fun i => Real.sqrt (ev i)) * Uᵀ)
        = U * Matrix.diagonal (fun i => Real.sqrt (ev i)) * (Uᵀ * U) *
            Matrix.diagonal (fun i => Real.sqrt (ev i)) * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => Real.sqrt (ev i)) *
            Matrix.diagonal (fun i => Real.sqrt (ev i))) * Uᵀ := by
              rw [hU'U, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal ev * Uᵀ := by
              rw [Matrix.diagonal_mul_diagonal]
              have hd_eq : (fun i => Real.sqrt (ev i) * Real.sqrt (ev i)) = ev :=
                funext fun i => Real.mul_self_sqrt (le_of_lt (hev i))
              rw [hd_eq]
      _ = A := hspec.symm
  have hS_IS : symSqrt A hA * symInvSqrt A hA = 1 := by
    rw [hS_def, hIS_def]
    calc U * Matrix.diagonal (fun i => Real.sqrt (ev i)) * Uᵀ *
            (U * Matrix.diagonal (fun i => (Real.sqrt (ev i))⁻¹) * Uᵀ)
        = U * Matrix.diagonal (fun i => Real.sqrt (ev i)) * (Uᵀ * U) *
            Matrix.diagonal (fun i => (Real.sqrt (ev i))⁻¹) * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => Real.sqrt (ev i)) *
            Matrix.diagonal (fun i => (Real.sqrt (ev i))⁻¹)) * Uᵀ := by
              rw [hU'U, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * 1 * Uᵀ := by
              rw [Matrix.diagonal_mul_diagonal]
              have hd1 : Matrix.diagonal (fun i => Real.sqrt (ev i) * (Real.sqrt (ev i))⁻¹) = 1 := by
                rw [← Matrix.diagonal_one]
                congr 1; funext i
                exact mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (hev i)))
              rw [hd1]
      _ = 1 := by rw [Matrix.mul_one, hUU]
  have hIS_S : symInvSqrt A hA * symSqrt A hA = 1 := by
    have htr := congrArg Matrix.transpose hS_IS
    have hSt : (symSqrt A hA)ᵀ = symSqrt A hA := real_transpose_eq_self hS_pd.isHermitian
    have hISt : (symInvSqrt A hA)ᵀ = symInvSqrt A hA := real_transpose_eq_self hIS_pd.isHermitian
    simpa [Matrix.transpose_mul, hSt, hISt, Matrix.transpose_one] using htr
  let B : Matrix (Fin d) (Fin d) ℝ := symInvSqrt A hA * symInvSqrt A hA
  have hAB : A * B = 1 := by
    calc A * B
        = (symSqrt A hA * symSqrt A hA) * (symInvSqrt A hA * symInvSqrt A hA) := by
            conv_lhs => rw [← hSS]
      _ = symSqrt A hA * (symSqrt A hA * symInvSqrt A hA) * symInvSqrt A hA := by
            simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hS_IS, Matrix.mul_one, hS_IS]
  have hBA : B * A = 1 := by
    calc B * A
        = (symInvSqrt A hA * symInvSqrt A hA) * (symSqrt A hA * symSqrt A hA) := by
            conv_lhs => rw [← hSS]
      _ = symInvSqrt A hA * (symInvSqrt A hA * symSqrt A hA) * symSqrt A hA := by
            simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hIS_S, Matrix.mul_one, hIS_S]
  have hAinv_eq : A⁻¹ = B := by
    have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr (by
      intro h0
      have h1 := congrArg Matrix.det hAB
      rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
      norm_num at h1)
    have hmul := Matrix.nonsing_inv_mul A hunit
    calc A⁻¹ = A⁻¹ * (A * B) := by rw [hAB, Matrix.mul_one]
      _ = (A⁻¹ * A) * B := by rw [Matrix.mul_assoc]
      _ = B := by rw [hmul, Matrix.one_mul]
  have hB_pd : B.PosDef := by
    have hB_diag : B = U * Matrix.diagonal (fun i => (ev i)⁻¹) * Uᵀ := by
      dsimp only [B]; rw [hIS_def]
      calc U * Matrix.diagonal (fun i => (Real.sqrt (ev i))⁻¹) * Uᵀ *
              (U * Matrix.diagonal (fun i => (Real.sqrt (ev i))⁻¹) * Uᵀ)
          = U * Matrix.diagonal (fun i => (Real.sqrt (ev i))⁻¹) * (Uᵀ * U) *
              Matrix.diagonal (fun i => (Real.sqrt (ev i))⁻¹) * Uᵀ := by simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun i => (Real.sqrt (ev i))⁻¹) *
                Matrix.diagonal (fun i => (Real.sqrt (ev i))⁻¹)) * Uᵀ := by
                  rw [hU'U, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i => (ev i)⁻¹) * Uᵀ := by
              rw [Matrix.diagonal_mul_diagonal]
              have hd_eq : (fun i => (Real.sqrt (ev i))⁻¹ * (Real.sqrt (ev i))⁻¹) =
                  (fun i => (ev i)⁻¹) := funext fun i => by
                rw [← mul_inv, Real.mul_self_sqrt (le_of_lt (hev i))]
              rw [hd_eq]
    rw [hB_diag]
    exact posDef_of_orth_diag U hUU _ (fun i => inv_pos.mpr (hev i))
  refine ⟨hS_pd, hIS_pd, hSS, hS_IS, hIS_S, hAinv_eq.symm, ?_, ?_, ?_⟩
  · rwa [hAinv_eq]
  · rwa [hAinv_eq]
  · rwa [hAinv_eq]

/-- Uniqueness of the positive-semidefinite real symmetric square root: if `X, Y` are real
symmetric positive-semidefinite and `X * X = Y * Y`, then `X = Y`. -/
theorem symSqrt_unique {d : ℕ} {X Y : Matrix (Fin d) (Fin d) ℝ}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) (hsq : X * X = Y * Y) : X = Y := by
  let UX : Matrix (Fin d) (Fin d) ℝ := (hX.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  let UY : Matrix (Fin d) (Fin d) ℝ := (hY.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  let μ : Fin d → ℝ := hX.isHermitian.eigenvalues
  let ν : Fin d → ℝ := hY.isHermitian.eigenvalues
  have hμ : ∀ i, 0 ≤ μ i := hX.eigenvalues_nonneg
  have hν : ∀ j, 0 ≤ ν j := hY.eigenvalues_nonneg
  obtain ⟨hUX1, hUX2⟩ := real_eigenvectorUnitary_mul_transpose hX.isHermitian
  obtain ⟨hUY1, hUY2⟩ := real_eigenvectorUnitary_mul_transpose hY.isHermitian
  have hXspec : X = UX * Matrix.diagonal μ * UXᵀ := real_spectral_eq hX.isHermitian
  have hYspec : Y = UY * Matrix.diagonal ν * UYᵀ := real_spectral_eq hY.isHermitian
  let W : Matrix (Fin d) (Fin d) ℝ := UXᵀ * UY
  have hXsq : X * X = UX * Matrix.diagonal (fun i => μ i ^ 2) * UXᵀ := by
    calc X * X = UX * Matrix.diagonal μ * (UXᵀ * UX) * Matrix.diagonal μ * UXᵀ := by
          rw [hXspec]; simp only [Matrix.mul_assoc]
      _ = UX * (Matrix.diagonal μ * Matrix.diagonal μ) * UXᵀ := by
          rw [hUX2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = UX * Matrix.diagonal (fun i => μ i ^ 2) * UXᵀ := by
          rw [Matrix.diagonal_mul_diagonal]
          have hd : (fun i => μ i * μ i) = (fun i => μ i ^ 2) := funext fun i => by ring
          rw [hd]
  have hYsq : Y * Y = UY * Matrix.diagonal (fun j => ν j ^ 2) * UYᵀ := by
    calc Y * Y = UY * Matrix.diagonal ν * (UYᵀ * UY) * Matrix.diagonal ν * UYᵀ := by
          rw [hYspec]; simp only [Matrix.mul_assoc]
      _ = UY * (Matrix.diagonal ν * Matrix.diagonal ν) * UYᵀ := by
          rw [hUY2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = UY * Matrix.diagonal (fun j => ν j ^ 2) * UYᵀ := by
          rw [Matrix.diagonal_mul_diagonal]
          have hd : (fun j => ν j * ν j) = (fun j => ν j ^ 2) := funext fun j => by ring
          rw [hd]
  have hWsq : Matrix.diagonal (fun i => μ i ^ 2) * W = W * Matrix.diagonal (fun j => ν j ^ 2) := by
    have h1 : UXᵀ * (X * X) * UY = UXᵀ * (Y * Y) * UY := by rw [hsq]
    rw [hXsq, hYsq] at h1
    have hl : UXᵀ * (UX * Matrix.diagonal (fun i => μ i ^ 2) * UXᵀ) * UY =
        Matrix.diagonal (fun i => μ i ^ 2) * W := by
      calc UXᵀ * (UX * Matrix.diagonal (fun i => μ i ^ 2) * UXᵀ) * UY
          = (UXᵀ * UX) * Matrix.diagonal (fun i => μ i ^ 2) * (UXᵀ * UY) := by
              simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun i => μ i ^ 2) * W := by
              rw [hUX2, Matrix.one_mul]
    have hr : UXᵀ * (UY * Matrix.diagonal (fun j => ν j ^ 2) * UYᵀ) * UY =
        W * Matrix.diagonal (fun j => ν j ^ 2) := by
      calc UXᵀ * (UY * Matrix.diagonal (fun j => ν j ^ 2) * UYᵀ) * UY
          = (UXᵀ * UY) * Matrix.diagonal (fun j => ν j ^ 2) * (UYᵀ * UY) := by
              simp only [Matrix.mul_assoc]
        _ = W * Matrix.diagonal (fun j => ν j ^ 2) := by
              rw [hUY2, Matrix.mul_one]
    rwa [hl, hr] at h1
  have hWlin : Matrix.diagonal μ * W = W * Matrix.diagonal ν := by
    ext i j
    have hij := congrFun (congrFun hWsq i) j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hij ⊢
    by_cases hwij : W i j = 0
    · simp [hwij]
    · have hij' : μ i ^ 2 * W i j = ν j ^ 2 * W i j := by linarith
      have hsq_eq : μ i ^ 2 = ν j ^ 2 := mul_right_cancel₀ hwij hij'
      have hmn : μ i = ν j := by nlinarith [hμ i, hν j]
      rw [hmn]; ring
  calc X = UX * Matrix.diagonal μ * UXᵀ := hXspec
    _ = UX * Matrix.diagonal μ * (UXᵀ * UY) * UYᵀ := by
        calc UX * Matrix.diagonal μ * UXᵀ
            = UX * Matrix.diagonal μ * UXᵀ * (UY * UYᵀ) := by rw [hUY1, Matrix.mul_one]
          _ = UX * Matrix.diagonal μ * (UXᵀ * UY) * UYᵀ := by simp only [Matrix.mul_assoc]
    _ = UX * (Matrix.diagonal μ * W) * UYᵀ := by simp only [W, Matrix.mul_assoc]
    _ = UX * (W * Matrix.diagonal ν) * UYᵀ := by rw [hWlin]
    _ = (UX * UXᵀ) * UY * Matrix.diagonal ν * UYᵀ := by simp only [W, Matrix.mul_assoc]
    _ = UY * Matrix.diagonal ν * UYᵀ := by rw [hUX1, Matrix.one_mul]
    _ = Y := hYspec.symm

/-- **Lemma 13 (Appendix A, p. 12 of arXiv:1010.3813v2)**:
For any `d > 0`, any positive definite real symmetric matrix `S`, and any positive definite `G`
with `Tr(G) ≤ 1`:
1. `0 < Tr(√S)` and `(Tr √S)² ≤ Tr(S G⁻¹)` (with strict inequality whenever `Tr(G) < 1`);
2. Equality `Tr(S G⁻¹) = (Tr √S)²` holds if and only if `G = √S / Tr √S`. -/
theorem trace_inv_minimization_lemma13 {d : ℕ} (hd : 0 < d)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    let R := symSqrt S hS
    (0 < R.trace) ∧
    (∀ G : Matrix (Fin d) (Fin d) ℝ, G.PosDef → G.trace ≤ 1 →
      R.trace ^ 2 ≤ (S * G⁻¹).trace ∧
      ((S * G⁻¹).trace = R.trace ^ 2 ↔ G = (R.trace)⁻¹ • R)) := by
  intro R
  obtain ⟨hR_pd, _, hRR, _, _, _, _, _, _⟩ := symSqrt_and_symInvSqrt_props hS
  have hRt : Rᵀ = R := real_transpose_eq_self hR_pd.isHermitian
  have hR_tr_pos : 0 < R.trace := by
    let UR : Matrix (Fin d) (Fin d) ℝ := (hR_pd.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
    let evR : Fin d → ℝ := hR_pd.isHermitian.eigenvalues
    have hspec : R = UR * Matrix.diagonal evR * URᵀ := real_spectral_eq hR_pd.isHermitian
    obtain ⟨_, hU'U⟩ := real_eigenvectorUnitary_mul_transpose hR_pd.isHermitian
    have htr : R.trace = ∑ i : Fin d, evR i := by
      conv_lhs => rw [hspec]
      rw [Matrix.trace_mul_cycle, hU'U, Matrix.one_mul, Matrix.trace_diagonal]
    rw [htr]
    exact Finset.sum_pos (fun i _ => hR_pd.eigenvalues_pos i) ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  refine ⟨hR_tr_pos, ?_⟩
  intro G hG hGtr
  obtain ⟨hGS_pd, hGIS_pd, hGS_sq, hGS_GIS, hGIS_GS, hGIS_sq, _, _, _⟩ :=
    symSqrt_and_symInvSqrt_props hG
  have hGSt : (symSqrt G hG)ᵀ = symSqrt G hG := real_transpose_eq_self hGS_pd.isHermitian
  have hGISt : (symInvSqrt G hG)ᵀ = symInvSqrt G hG := real_transpose_eq_self hGIS_pd.isHermitian
  let X : Matrix (Fin d) (Fin d) ℝ := R * symInvSqrt G hG
  let Y : Matrix (Fin d) (Fin d) ℝ := symSqrt G hG
  have htr_frob : ∀ A B : Matrix (Fin d) (Fin d) ℝ,
      ∑ i : Fin d, ∑ j : Fin d, A i j * B i j = (Aᵀ * B).trace := by
    intro A B
    rw [Matrix.trace, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  have hXX : (Xᵀ * X).trace = (S * G⁻¹).trace := by
    calc (Xᵀ * X).trace
        = ((symInvSqrt G hG * R) * (R * symInvSqrt G hG)).trace := by
            simp only [X, Matrix.transpose_mul, hRt, hGISt]
      _ = ((R * symInvSqrt G hG) * (symInvSqrt G hG * R)).trace := Matrix.trace_mul_comm _ _
      _ = ((R * (symInvSqrt G hG * symInvSqrt G hG)) * R).trace := by simp only [Matrix.mul_assoc]
      _ = (R * (R * (symInvSqrt G hG * symInvSqrt G hG))).trace := Matrix.trace_mul_comm _ _
      _ = ((R * R) * (symInvSqrt G hG * symInvSqrt G hG)).trace := by simp only [Matrix.mul_assoc]
      _ = (S * G⁻¹).trace := by rw [hRR, hGIS_sq]
  have hXY : (Xᵀ * Y).trace = R.trace := by
    calc (Xᵀ * Y).trace
        = ((symInvSqrt G hG * R) * symSqrt G hG).trace := by
            simp only [X, Y, Matrix.transpose_mul, hRt, hGISt]
      _ = (symSqrt G hG * (symInvSqrt G hG * R)).trace := Matrix.trace_mul_comm _ _
      _ = ((symSqrt G hG * symInvSqrt G hG) * R).trace := by simp only [Matrix.mul_assoc]
      _ = R.trace := by rw [hGS_GIS, Matrix.one_mul]
  have hYY : (Yᵀ * Y).trace = G.trace := by
    simp only [Y, hGSt, hGS_sq]
  have hexp :
      ∑ i : Fin d, ∑ j : Fin d, (X i j - R.trace * Y i j) ^ 2 =
        (S * G⁻¹).trace - 2 * R.trace ^ 2 + R.trace ^ 2 * G.trace := by
    have hterm : ∀ i j : Fin d,
        (X i j - R.trace * Y i j) ^ 2 =
          X i j * X i j - 2 * R.trace * (X i j * Y i j) + R.trace ^ 2 * (Y i j * Y i j) := by
      intro i j; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, htr_frob,
      hXX, hXY, hYY]
    ring
  have hsum_nn : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, (X i j - R.trace * Y i j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hineq : R.trace ^ 2 ≤ (S * G⁻¹).trace := by
    nlinarith [sq_nonneg R.trace]
  refine ⟨hineq, ?_⟩
  constructor
  · intro heq
    have hG1 : G.trace = 1 := by
      by_contra hne
      have hlt : G.trace < 1 := lt_of_le_of_ne hGtr hne
      have hR2 : 0 < R.trace ^ 2 := sq_pos_of_pos hR_tr_pos
      nlinarith
    have hsum0 : ∑ i : Fin d, ∑ j : Fin d, (X i j - R.trace * Y i j) ^ 2 = 0 := by
      rw [hG1, mul_one] at hexp; linarith
    have hall0 : ∀ i j : Fin d, X i j - R.trace * Y i j = 0 := by
      intro i j
      have hi : ∑ j' : Fin d, (X i j' - R.trace * Y i j') ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun i' _ => Finset.sum_nonneg fun j' _ => sq_nonneg _)).mp
          hsum0 i (Finset.mem_univ i)
      have hj : (X i j - R.trace * Y i j) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j' _ => sq_nonneg _)).mp hi j (Finset.mem_univ j)
      exact sq_eq_zero_iff.mp hj
    have hXY_eq : X = R.trace • Y := by
      ext i j; simp only [Matrix.smul_apply, smul_eq_mul]; linarith [hall0 i j]
    have hR_eq : R = R.trace • G := by
      calc R = R * (symInvSqrt G hG * symSqrt G hG) := by rw [hGIS_GS, Matrix.mul_one]
        _ = X * Y := by simp only [X, Y, Matrix.mul_assoc]
        _ = (R.trace • Y) * Y := by rw [hXY_eq]
        _ = R.trace • (Y * Y) := by rw [Matrix.smul_mul]
        _ = R.trace • G := by simp only [Y, hGS_sq]
    calc G = (R.trace)⁻¹ • (R.trace • G) := by
          rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hR_tr_pos), one_smul]
      _ = (R.trace)⁻¹ • R := by rw [← hR_eq]
  · intro hGeq
    have hGtr1 : G.trace = 1 := by
      rw [hGeq, Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ (ne_of_gt hR_tr_pos)]
    have hXY_mul : X * Y = (R.trace • Y) * Y := by
      calc X * Y = R * (symInvSqrt G hG * symSqrt G hG) := by simp only [X, Y, Matrix.mul_assoc]
        _ = R := by rw [hGIS_GS, Matrix.mul_one]
        _ = R.trace • ((R.trace)⁻¹ • R) := by
              rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hR_tr_pos), one_smul]
        _ = R.trace • G := by rw [← hGeq]
        _ = (R.trace • Y) * Y := by simp only [Y, Matrix.smul_mul, hGS_sq]
    have hXY_eq : X = R.trace • Y := by
      calc X = (X * Y) * symInvSqrt G hG := by
            simp only [Y, Matrix.mul_assoc, hGS_GIS, Matrix.mul_one]
        _ = ((R.trace • Y) * Y) * symInvSqrt G hG := by rw [hXY_mul]
        _ = R.trace • Y := by
            simp only [Y, Matrix.mul_assoc, hGS_GIS, Matrix.mul_one]
    have hsum0 : ∑ i : Fin d, ∑ j : Fin d, (X i j - R.trace * Y i j) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      have hij := congrFun (congrFun hXY_eq i) j
      simp only [Matrix.smul_apply, smul_eq_mul] at hij
      rw [hij, sub_self, zero_pow (by norm_num)]
    rw [hGtr1, mul_one] at hexp
    linarith

/-! ## Section 2: Qubit Bloch State, SLD Operator (Lemma 4), & SLD Fisher Matrix (Lemma 5) -/

/-- The three Pauli matrices `σ_1 = X, σ_2 = Y, σ_3 = Z` indexed by `Fin 3`. -/
def pauliMat : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => !![0, 1; 1, 0]
  | 1 => !![0, -Complex.I; Complex.I, 0]
  | 2 => !![1, 0; 0, -1]

/-- Squared Euclidean norm `r² = x₁² + x₂² + x₃²` of a Bloch vector `x`. -/
def blochNormSq (x : QubitBloch) : ℝ :=
  ∑ i : Fin 3, (x i) ^ 2

/-- Qubit density operator `τ_x = (1/2)(I + x₁ σ₁ + x₂ σ₂ + x₃ σ₃)` (Eq. 1, p. 1). -/
noncomputable def tauState (x : QubitBloch) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + ∑ i : Fin 3, (x i : ℂ) • pauliMat i)

/-- Qubit symmetric logarithmic derivative `L_μ = σ_μ - (x_μ / (2 det τ_x)) (I - τ_x)`
(Lemma 4, p. 4), where `2 det τ_x = (1 - r²) / 2`. -/
noncomputable def sldOp (x : QubitBloch) (μ : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  pauliMat μ - ((2 * x μ / (1 - blochNormSq x) : ℝ) : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) - tauState x)

/-- Qubit SLD quantum Fisher information matrix `J_x = I + (1 / (1 - r²)) |x⟩⟨x|` (Lemma 5, p. 4). -/
noncomputable def sldFisher (x : QubitBloch) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun μ ν => (if μ = ν then (1 : ℝ) else 0) + x μ * x ν / (1 - blochNormSq x)

/-- Inverse of the qubit SLD Fisher matrix `J_x⁻¹ = I - |x⟩⟨x|` (Lemma 5, p. 4). -/
def sldFisherInv (x : QubitBloch) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun μ ν => (if μ = ν then (1 : ℝ) else 0) - x μ * x ν

/-- **Lemma 4 (Sec. 2, p. 4 of arXiv:1010.3813v2)**:
For every interior Bloch vector `x` (`r² < 1`):
1. `τ_x` is Hermitian, unit-trace, positive definite, with `det τ_x = (1 - r²) / 4`;
2. Every `L_μ = sldOp x μ` is Hermitian with `Tr(τ_x L_μ) = 0`;
3. `L_μ` satisfies the SLD equation `(1/2)(L_μ τ_x + τ_x L_μ) = σ_μ / 2 = ∂_μ τ_x` (Eq. 7). -/
theorem sld_formula_lemma4 (x : QubitBloch) (hx : blochNormSq x < 1) :
    (tauState x).IsHermitian ∧
    (tauState x).trace = 1 ∧
    (tauState x).det = (((1 - blochNormSq x) / 4 : ℝ) : ℂ) ∧
    (tauState x).PosDef ∧
    (∀ μ : Fin 3,
      (sldOp x μ).IsHermitian ∧
      (tauState x * sldOp x μ).trace = 0 ∧
      (1 / 2 : ℂ) • (sldOp x μ * tauState x + tauState x * sldOp x μ) =
        (1 / 2 : ℂ) • pauliMat μ) := by
  have h1r : (1 - blochNormSq x : ℝ) ≠ 0 := by linarith
  have h1rC : (1 - ((x 0 : ℂ) ^ 2 + (x 1 : ℂ) ^ 2 + (x 2 : ℂ) ^ 2)) ≠ 0 := by
    have h : (1 - blochNormSq x : ℝ) = 1 - (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by
      unfold blochNormSq; rw [Fin.sum_univ_three]
    have h' : ((1 - (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) : ℝ) : ℂ) ≠ 0 := by
      rw [← h]; exact_mod_cast h1r
    simpa [add_assoc] using h'
  have htau_herm : (tauState x).IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [tauState, pauliMat, Fin.sum_univ_three, Matrix.conjTranspose_apply] <;> ring
  have htau_tr : (tauState x).trace = 1 := by
    simp [tauState, pauliMat, Matrix.trace, Fin.sum_univ_two, Fin.sum_univ_three]
    ring
  have htau_det : (tauState x).det = (((1 - blochNormSq x) / 4 : ℝ) : ℂ) := by
    simp only [Matrix.det_fin_two, tauState, pauliMat, blochNormSq, Fin.sum_univ_three,
      Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast
    ring_nf
    simp only [Complex.I_sq]
    ring
  have htau_pd : (tauState x).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨htau_herm, ?_⟩
    intro v hv
    have ha : (0 : ℝ) < (1 + x 2) / 2 := by
      have hx2 : x 2 ^ 2 ≤ blochNormSq x := by
        unfold blochNormSq; rw [Fin.sum_univ_three]; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      nlinarith
    have hdet_pos : (0 : ℝ) < (1 - blochNormSq x) / 4 := by linarith
    let a : ℝ := (1 + x 2) / 2
    let b : ℂ := ((x 0 : ℂ) - (x 1 : ℂ) * Complex.I) / 2
    let w : ℂ := v 0 + (b / (a : ℂ)) * v 1
    have hq_eq :
        star v ⬝ᵥ (tauState x *ᵥ v) =
          (((a * Complex.normSq w + ((1 - blochNormSq x) / 4 / a) * Complex.normSq (v 1) : ℝ)) : ℂ) := by
      have ha1 : (1 + (x 2 : ℂ)) ≠ 0 := by
        have hr : (1 + x 2 : ℝ) ≠ 0 := by linarith
        have hc : ((1 + x 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr
        simpa using hc
      have hnw : ((Complex.normSq w : ℝ) : ℂ) = star w * w := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj]
      have hnv1 : ((Complex.normSq (v 1) : ℝ) : ℂ) = star (v 1) * v 1 := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj]
      push_cast
      rw [hnw, hnv1]
      dsimp only [w, b, a]
      simp only [dotProduct, Matrix.mulVec, tauState, pauliMat, blochNormSq, Fin.sum_univ_two,
        Fin.sum_univ_three, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, Pi.star_apply,
        star_add, star_mul', star_div₀, star_sub, Complex.star_def, Complex.conj_ofReal,
        Complex.conj_I, Complex.conj_ofNat]
      push_cast
      field_simp [ha1]
      ring_nf
      simp only [Complex.I_sq]
      ring
    rw [hq_eq]
    have hre_pos : 0 < a * Complex.normSq w + ((1 - blochNormSq x) / 4 / a) * Complex.normSq (v 1) := by
      by_cases hv1 : v 1 = 0
      · have hv0 : v 0 ≠ 0 := by
          intro h0; apply hv; ext i; fin_cases i <;> assumption
        have hw : w = v 0 := by simp [w, hv1]
        rw [hw, hv1, map_zero, mul_zero, add_zero]
        exact mul_pos ha (Complex.normSq_pos.mpr hv0)
      · have h1 : 0 ≤ a * Complex.normSq w := mul_nonneg (le_of_lt ha) (Complex.normSq_nonneg w)
        have h2 : 0 < ((1 - blochNormSq x) / 4 / a) * Complex.normSq (v 1) :=
          mul_pos (div_pos hdet_pos ha) (Complex.normSq_pos.mpr hv1)
        linarith
    exact_mod_cast hre_pos
  refine ⟨htau_herm, htau_tr, htau_det, htau_pd, ?_⟩
  intro μ
  have hL_herm : (sldOp x μ).IsHermitian := by
    fin_cases μ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [sldOp, tauState, pauliMat, Fin.sum_univ_three, Matrix.conjTranspose_apply]
  have hden_ne : (1 - ((x 0 : ℂ) ^ 2 + (x 1 : ℂ) ^ 2 + (x 2 : ℂ) ^ 2)) ≠ 0 := h1rC
  have hL_tr : (tauState x * sldOp x μ).trace = 0 := by
    fin_cases μ <;>
      (simp only [sldOp, tauState, pauliMat, blochNormSq, Matrix.trace, Matrix.diag_apply,
        Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul];
       push_cast; rw [← add_assoc]; field_simp [hden_ne]; ring_nf; simp only [Complex.I_sq]; ring)
  have hL_eq : (1 / 2 : ℂ) • (sldOp x μ * tauState x + tauState x * sldOp x μ) =
      (1 / 2 : ℂ) • pauliMat μ := by
    fin_cases μ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      (simp only [sldOp, tauState, pauliMat, blochNormSq, Matrix.mul_apply, Fin.sum_univ_two,
        Fin.sum_univ_three, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
        Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul];
       push_cast; (try rw [← add_assoc]); field_simp [hden_ne]; ring_nf;
       (try simp only [Complex.I_sq]); try ring)
  exact ⟨hL_herm, hL_tr, hL_eq⟩

/-- **Lemma 5 (Sec. 2, p. 4 of arXiv:1010.3813v2)**:
For every interior Bloch vector `x` (`r² < 1`):
1. `((1/2) Tr(σ_μ L_ν)).re = (J_x)_{μν} = δ_{μν} + x_μ x_ν / (1 - r²)`;
2. `J_x` is real symmetric positive definite;
3. `(I - |x⟩⟨x|) J_x = I`, `J_x (I - |x⟩⟨x|) = I`, and `J_x⁻¹ = I - |x⟩⟨x|`. -/
theorem sld_fisher_matrix_lemma5 (x : QubitBloch) (hx : blochNormSq x < 1) :
    (∀ μ ν : Fin 3, (((1 / 2 : ℂ) * (pauliMat μ * sldOp x ν).trace).re) = sldFisher x μ ν) ∧
    (sldFisher x).PosDef ∧
    sldFisherInv x * sldFisher x = 1 ∧
    sldFisher x * sldFisherInv x = 1 ∧
    (sldFisher x)⁻¹ = sldFisherInv x := by
  have h1r : (1 - blochNormSq x : ℝ) ≠ 0 := by linarith
  have h1r_pos : 0 < 1 - blochNormSq x := by linarith
  have h1r_exp : (1 - (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) : ℝ) ≠ 0 := by
    have : blochNormSq x = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
      unfold blochNormSq; rw [Fin.sum_univ_three]
    linarith
  have hpauli_tr : ∀ μ : Fin 3, (pauliMat μ).trace = 0 := by
    intro μ; fin_cases μ <;> simp [pauliMat, Matrix.trace, Fin.sum_univ_two]
  have hpauli_mul_tr : ∀ μ ν : Fin 3, (pauliMat μ * pauliMat ν).trace = if μ = ν then 2 else 0 := by
    intro μ ν; fin_cases μ <;> fin_cases ν <;> simp [pauliMat, Matrix.trace, Fin.sum_univ_two] <;> norm_num
  have hpauli_tau_tr : ∀ μ : Fin 3, (pauliMat μ * tauState x).trace = (x μ : ℂ) := by
    intro μ
    have h1 : pauliMat μ * tauState x =
        (1 / 2 : ℂ) • (pauliMat μ + ∑ k : Fin 3, (x k : ℂ) • (pauliMat μ * pauliMat k)) := by
      simp only [tauState, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_sum]
    rw [h1, Matrix.trace_smul, Matrix.trace_add, hpauli_tr μ, zero_add, Matrix.trace_sum]
    have hterm : ∀ k : Fin 3, ((x k : ℂ) • (pauliMat μ * pauliMat k)).trace =
        if k = μ then 2 * (x μ : ℂ) else 0 := by
      intro k
      rw [Matrix.trace_smul, hpauli_mul_tr μ k, smul_eq_mul]
      by_cases h : k = μ
      · subst h; simp [mul_comm]
      · simp [h, Ne.symm h]
    rw [Finset.sum_congr rfl (fun k _ => hterm k), Finset.sum_ite_eq' Finset.univ μ]
    simp only [Finset.mem_univ, ↓reduceIte, smul_eq_mul]
    ring
  have hentry : ∀ μ ν : Fin 3,
      (((1 / 2 : ℂ) * (pauliMat μ * sldOp x ν).trace).re) = sldFisher x μ ν := by
    intro μ ν
    have htr : (pauliMat μ * sldOp x ν).trace =
        (if μ = ν then (2 : ℂ) else 0) + ((2 * x μ * x ν / (1 - blochNormSq x) : ℝ) : ℂ) := by
      have h1 : pauliMat μ * sldOp x ν =
          pauliMat μ * pauliMat ν -
            ((2 * x ν / (1 - blochNormSq x) : ℝ) : ℂ) • (pauliMat μ - pauliMat μ * tauState x) := by
        simp only [sldOp, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
      rw [h1, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_sub, hpauli_mul_tr μ ν,
        hpauli_tr μ, hpauli_tau_tr μ, zero_sub, smul_neg, sub_neg_eq_add, smul_eq_mul]
      push_cast; ring
    rw [htr, mul_add]
    have h1 : ((1 / 2 : ℂ) * (if μ = ν then (2 : ℂ) else 0)).re = if μ = ν then (1 : ℝ) else 0 := by
      by_cases h : μ = ν <;> simp [h]
    have h2 : ((1 / 2 : ℂ) * ((2 * x μ * x ν / (1 - blochNormSq x) : ℝ) : ℂ)).re =
        x μ * x ν / (1 - blochNormSq x) := by
      have hc : (1 / 2 : ℂ) * ((2 * x μ * x ν / (1 - blochNormSq x) : ℝ) : ℂ) =
          (((x μ * x ν / (1 - blochNormSq x) : ℝ)) : ℂ) := by push_cast; ring
      rw [hc, Complex.ofReal_re]
    rw [Complex.add_re, h1, h2]
    rfl
  have hJ_herm : (sldFisher x).IsHermitian := by
    ext μ ν
    simp [sldFisher, Matrix.conjTranspose_apply, mul_comm, eq_comm]
  have hJ_pd : (sldFisher x).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hJ_herm, ?_⟩
    intro v hv
    have hquad :
        star v ⬝ᵥ (sldFisher x *ᵥ v) =
          (∑ i : Fin 3, v i ^ 2) + (∑ i : Fin 3, x i * v i) ^ 2 / (1 - blochNormSq x) := by
      simp only [dotProduct, Matrix.mulVec, sldFisher, Matrix.of_apply, Pi.star_apply,
        star_trivial, Fin.sum_univ_three, ↓reduceIte, Fin.reduceEq]
      field_simp [h1r]
      ring
    rw [hquad]
    have hv_pos : 0 < ∑ i : Fin 3, v i ^ 2 := by
      have hex : ∃ i : Fin 3, v i ≠ 0 := by
        by_contra hall; push Not at hall; exact hv (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex
      calc (0 : ℝ) < v i₀ ^ 2 := sq_pos_of_ne_zero hi₀
        _ ≤ ∑ i : Fin 3, v i ^ 2 :=
          Finset.single_le_sum (fun i _ => sq_nonneg (v i)) (Finset.mem_univ i₀)
    have h2 : 0 ≤ (∑ i : Fin 3, x i * v i) ^ 2 / (1 - blochNormSq x) :=
      div_nonneg (sq_nonneg _) (le_of_lt h1r_pos)
    linarith
  have hInvJ : sldFisherInv x * sldFisher x = 1 := by
    ext μ ν
    fin_cases μ <;> fin_cases ν <;>
      (simp [sldFisherInv, sldFisher, blochNormSq, Matrix.mul_apply, Matrix.of_apply,
        Fin.sum_univ_three];
       field_simp [h1r_exp]; ring)
  have hJInv : sldFisher x * sldFisherInv x = 1 := by
    ext μ ν
    fin_cases μ <;> fin_cases ν <;>
      (simp [sldFisherInv, sldFisher, blochNormSq, Matrix.mul_apply, Matrix.of_apply,
        Fin.sum_univ_three];
       field_simp [h1r_exp]; ring)
  have hinv_eq : (sldFisher x)⁻¹ = sldFisherInv x := by
    obtain ⟨_, _, _, _, _, _, _, hinvL, _⟩ := symSqrt_and_symInvSqrt_props hJ_pd
    calc (sldFisher x)⁻¹ = (sldFisher x)⁻¹ * (sldFisher x * sldFisherInv x) := by
          rw [hJInv, Matrix.mul_one]
      _ = ((sldFisher x)⁻¹ * sldFisher x) * sldFisherInv x := by rw [Matrix.mul_assoc]
      _ = sldFisherInv x := by rw [hinvL, Matrix.one_mul]
  exact ⟨hentry, hJ_pd, hInvJ, hJInv, hinv_eq⟩

/-! ## Section 3: Appendix A — SLD Inner Product, Lemmas 7–12, & Propositions 1–2 -/

/-- Real SLD inner product `⟨A, B⟩_ρ = (1/2) Re Tr(ρ (A† B + B A†))` (Appendix A, p. 10). -/
noncomputable def sldInner {n : ℕ} (ρ A B : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ((1 / 2 : ℂ) * (ρ * (Aᴴ * B + B * Aᴴ)).trace).re

/-- Finite POVM validity on `ℂ^n` with strictly positive Born probabilities under `ρ`. -/
def IsValidPOVM {n s : ℕ} (ρ : Matrix (Fin n) (Fin n) ℂ)
    (M : Fin s → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  (∀ a : Fin s, (M a).PosSemidef) ∧
  (∑ a : Fin s, M a = 1) ∧
  (∀ a : Fin s, 0 < sldInner ρ 1 (M a))

/-- Classical Fisher matrix `g_θ(M)_{ij} = ∑_a ⟨L_i, M_a⟩_ρ ⟨L_j, M_a⟩_ρ / ⟨I, M_a⟩_ρ`
expressed via the SLD inner product (Appendix A, p. 10). -/
noncomputable def classicalFisherFromSLD {n d s : ℕ}
    (ρ : Matrix (Fin n) (Fin n) ℂ)
    (L : Fin d → Matrix (Fin n) (Fin n) ℂ)
    (M : Fin s → Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j =>
    ∑ a : Fin s, sldInner ρ (L i) (M a) * sldInner ρ (L j) (M a) / sldInner ρ 1 (M a)

/-- Randomized combination `p M₁ ⊕ (1 - p) M₂` of two finite POVMs (Sec. 1 & Lemma 9). -/
noncomputable def mixPOVM {n s₁ s₂ : ℕ} (p : ℝ)
    (M₁ : Fin s₁ → Matrix (Fin n) (Fin n) ℂ)
    (M₂ : Fin s₂ → Matrix (Fin n) (Fin n) ℂ) :
    Fin (s₁ + s₂) → Matrix (Fin n) (Fin n) ℂ :=
  Fin.append (fun a => (p : ℂ) • M₁ a) (fun b => ((1 - p : ℝ) : ℂ) • M₂ b)

/-- Set of achievable normalized classical Fisher matrices `ĝ_θ(M(H))` (Lemma 11). -/
def IsAchievableHatFisher {n d : ℕ} (ρ : Matrix (Fin n) (Fin n) ℂ)
    (Lhat : Fin d → Matrix (Fin n) (Fin n) ℂ) (G : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∃ (s : ℕ) (M : Fin s → Matrix (Fin n) (Fin n) ℂ),
    IsValidPOVM ρ M ∧ G = classicalFisherFromSLD ρ Lhat M

/-- Set of achievable classical Fisher matrices `g_θ(M(H))` (Lemma 12). -/
def IsAchievableFisher {n d : ℕ} (ρ : Matrix (Fin n) (Fin n) ℂ)
    (L : Fin d → Matrix (Fin n) (Fin n) ℂ) (F : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∃ (s : ℕ) (M : Fin s → Matrix (Fin n) (Fin n) ℂ),
    IsValidPOVM ρ M ∧ F = classicalFisherFromSLD ρ L M

private lemma sldInner_symm {n : ℕ} {ρ : Matrix (Fin n) (Fin n) ℂ} (hρ : ρ.IsHermitian)
    (A B : Matrix (Fin n) (Fin n) ℂ) : sldInner ρ A B = sldInner ρ B A := by
  unfold sldInner
  have hconj : star ((ρ * (Aᴴ * B + B * Aᴴ)).trace) = (ρ * (Bᴴ * A + A * Bᴴ)).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hρ.eq, Matrix.trace_mul_comm, add_comm]
  have hre := congrArg Complex.re hconj
  simp only [Complex.star_def, Complex.conj_re] at hre
  have hhalf : ∀ z : ℂ, ((1 / 2 : ℂ) * z).re = z.re / 2 := by
    intro z; simp [Complex.mul_re]; ring
  rw [hhalf, hhalf, hre]

private lemma sldInner_add_left {n : ℕ} (ρ A₁ A₂ B : Matrix (Fin n) (Fin n) ℂ) :
    sldInner ρ (A₁ + A₂) B = sldInner ρ A₁ B + sldInner ρ A₂ B := by
  unfold sldInner
  have h : ρ * ((A₁ + A₂)ᴴ * B + B * (A₁ + A₂)ᴴ) =
      ρ * (A₁ᴴ * B + B * A₁ᴴ) + ρ * (A₂ᴴ * B + B * A₂ᴴ) := by
    simp only [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add]
    abel
  rw [h, Matrix.trace_add, mul_add, Complex.add_re]

private lemma sldInner_add_right {n : ℕ} (ρ A B₁ B₂ : Matrix (Fin n) (Fin n) ℂ) :
    sldInner ρ A (B₁ + B₂) = sldInner ρ A B₁ + sldInner ρ A B₂ := by
  unfold sldInner
  have h : ρ * (Aᴴ * (B₁ + B₂) + (B₁ + B₂) * Aᴴ) =
      ρ * (Aᴴ * B₁ + B₁ * Aᴴ) + ρ * (Aᴴ * B₂ + B₂ * Aᴴ) := by
    simp only [Matrix.add_mul, Matrix.mul_add]
    abel
  rw [h, Matrix.trace_add, mul_add, Complex.add_re]

private lemma sldInner_real_smul_left {n : ℕ} (ρ : Matrix (Fin n) (Fin n) ℂ) (c : ℝ)
    (A B : Matrix (Fin n) (Fin n) ℂ) :
    sldInner ρ ((c : ℂ) • A) B = c * sldInner ρ A B := by
  unfold sldInner
  have h : ρ * (((c : ℂ) • A)ᴴ * B + B * ((c : ℂ) • A)ᴴ) =
      (c : ℂ) • (ρ * (Aᴴ * B + B * Aᴴ)) := by
    simp only [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.smul_mul, Matrix.mul_smul, ← smul_add]
  rw [h, Matrix.trace_smul, smul_eq_mul, ← mul_assoc, mul_comm (1 / 2 : ℂ) (c : ℂ), mul_assoc,
    Complex.re_ofReal_mul]

private lemma sldInner_real_smul_right {n : ℕ} (ρ : Matrix (Fin n) (Fin n) ℂ) (c : ℝ)
    (A B : Matrix (Fin n) (Fin n) ℂ) :
    sldInner ρ A ((c : ℂ) • B) = c * sldInner ρ A B := by
  unfold sldInner
  have h : ρ * (Aᴴ * ((c : ℂ) • B) + ((c : ℂ) • B) * Aᴴ) =
      (c : ℂ) • (ρ * (Aᴴ * B + B * Aᴴ)) := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, ← smul_add]
  rw [h, Matrix.trace_smul, smul_eq_mul, ← mul_assoc, mul_comm (1 / 2 : ℂ) (c : ℂ), mul_assoc,
    Complex.re_ofReal_mul]

private lemma sldInner_sum_left {n : ℕ} {ι : Type*} (s : Finset ι)
    (ρ : Matrix (Fin n) (Fin n) ℂ) (f : ι → Matrix (Fin n) (Fin n) ℂ)
    (B : Matrix (Fin n) (Fin n) ℂ) :
    sldInner ρ (∑ i ∈ s, f i) B = ∑ i ∈ s, sldInner ρ (f i) B := by
  classical
  induction s using Finset.induction with
  | empty => simp [sldInner]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, sldInner_add_left, ih]

private lemma sldInner_sub_left {n : ℕ} (ρ A₁ A₂ B : Matrix (Fin n) (Fin n) ℂ) :
    sldInner ρ (A₁ - A₂) B = sldInner ρ A₁ B - sldInner ρ A₂ B := by
  have h : A₁ - A₂ = A₁ + ((-1 : ℝ) : ℂ) • A₂ := by simp [sub_eq_add_neg]
  rw [h, sldInner_add_left, sldInner_real_smul_left]; ring

private lemma sldInner_sub_right {n : ℕ} (ρ A B₁ B₂ : Matrix (Fin n) (Fin n) ℂ) :
    sldInner ρ A (B₁ - B₂) = sldInner ρ A B₁ - sldInner ρ A B₂ := by
  have h : B₁ - B₂ = B₁ + ((-1 : ℝ) : ℂ) • B₂ := by simp [sub_eq_add_neg]
  rw [h, sldInner_add_right, sldInner_real_smul_right]; ring

private lemma sldInner_one_eq_trace_re {n : ℕ} (ρ M : Matrix (Fin n) (Fin n) ℂ) :
    sldInner ρ 1 M = (ρ * M).trace.re := by
  unfold sldInner
  have h : (1 / 2 : ℂ) * (ρ * ((1 : Matrix (Fin n) (Fin n) ℂ)ᴴ * M + M * (1 : Matrix (Fin n) (Fin n) ℂ)ᴴ)).trace =
      (ρ * M).trace := by
    rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, ← two_smul ℂ M,
      Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    ring
  rw [h]

private lemma sldInner_herm_eq_trace_re {n : ℕ} {ρ A B : Matrix (Fin n) (Fin n) ℂ}
    (hρ : ρ.IsHermitian) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    sldInner ρ A B = (ρ * (A * B)).trace.re := by
  unfold sldInner
  have hconj : star ((ρ * (A * B)).trace) = (ρ * (B * A)).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      hρ.eq, hA.eq, hB.eq, Matrix.trace_mul_comm]
  have hre : (ρ * (B * A)).trace.re = (ρ * (A * B)).trace.re := by
    have h := congrArg Complex.re hconj
    simpa [Complex.star_def, Complex.conj_re] using h.symm
  rw [hA.eq, Matrix.mul_add, Matrix.trace_add]
  have hhalf : ∀ z : ℂ, ((1 / 2 : ℂ) * z).re = z.re / 2 := by
    intro z; simp [Complex.mul_re]; ring
  rw [hhalf, Complex.add_re, hre]; ring

private lemma trace_posSemidef_mul_conjTranspose_self_nonneg {n : ℕ}
    {ρ : Matrix (Fin n) (Fin n) ℂ} (hρ : ρ.PosSemidef) (X : Matrix (Fin n) (Fin n) ℂ) :
    0 ≤ (ρ * (Xᴴ * X)).trace.re := by
  let U : Matrix (Fin n) (Fin n) ℂ := (hρ.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  let ev : Fin n → ℝ := hρ.isHermitian.eigenvalues
  have hev : ∀ i, 0 ≤ ev i := hρ.eigenvalues_nonneg
  have hspec : ρ = U * Matrix.diagonal (fun i => (ev i : ℂ)) * Uᴴ := by
    simpa [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hρ.isHermitian.spectral_theorem
  let Y : Matrix (Fin n) (Fin n) ℂ := X * U
  have htr : (ρ * (Xᴴ * X)).trace = ∑ i : Fin n, (ev i : ℂ) * ∑ j : Fin n, star (Y j i) * Y j i := by
    calc (ρ * (Xᴴ * X)).trace
        = ((U * (Matrix.diagonal (fun i => (ev i : ℂ)) * (Uᴴ * (Xᴴ * X))))).trace := by
            rw [hspec]; simp only [Matrix.mul_assoc]
      _ = ((Matrix.diagonal (fun i => (ev i : ℂ)) * (Uᴴ * (Xᴴ * X))) * U).trace :=
            Matrix.trace_mul_comm _ _
      _ = (Matrix.diagonal (fun i => (ev i : ℂ)) * (Yᴴ * Y)).trace := by
            simp only [Y, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = ∑ i : Fin n, (ev i : ℂ) * ∑ j : Fin n, star (Y j i) * Y j i := by
            rw [Matrix.trace]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul,
              zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.conjTranspose_apply]
  rw [htr, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  have hcol : ∑ j : Fin n, star (Y j i) * Y j i = ((∑ j : Fin n, Complex.normSq (Y j i) : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm, Complex.star_def, Complex.mul_conj]
  rw [hcol, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_nonneg (hev i) (Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _)

private lemma sldInner_self_nonneg {n : ℕ} {ρ : Matrix (Fin n) (Fin n) ℂ} (hρ : ρ.PosSemidef)
    (A : Matrix (Fin n) (Fin n) ℂ) : 0 ≤ sldInner ρ A A := by
  unfold sldInner
  have h1 := trace_posSemidef_mul_conjTranspose_self_nonneg hρ A
  have h2 := trace_posSemidef_mul_conjTranspose_self_nonneg hρ Aᴴ
  rw [Matrix.conjTranspose_conjTranspose] at h2
  have hhalf : ∀ z : ℂ, ((1 / 2 : ℂ) * z).re = z.re / 2 := by
    intro z; simp [Complex.mul_re]; ring
  rw [Matrix.mul_add, Matrix.trace_add, hhalf, Complex.add_re]
  linarith

private lemma sldInner_bessel {n m : ℕ} {ρ : Matrix (Fin n) (Fin n) ℂ} (hρ : ρ.PosSemidef)
    (E : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (horth : ∀ i j : Fin m, sldInner ρ (E i) (E j) = if i = j then 1 else 0)
    (M : Matrix (Fin n) (Fin n) ℂ) :
    ∑ i : Fin m, sldInner ρ (E i) M ^ 2 ≤ sldInner ρ M M := by
  let P : Matrix (Fin n) (Fin n) ℂ := ∑ i : Fin m, (sldInner ρ (E i) M : ℂ) • E i
  have h0 : 0 ≤ sldInner ρ (M - P) (M - P) := sldInner_self_nonneg hρ (M - P)
  have hPM : sldInner ρ P M = ∑ i : Fin m, sldInner ρ (E i) M ^ 2 := by
    dsimp only [P]
    rw [sldInner_sum_left]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sldInner_real_smul_left]; ring
  have hMP : sldInner ρ M P = ∑ i : Fin m, sldInner ρ (E i) M ^ 2 := by
    rw [sldInner_symm hρ.isHermitian, hPM]
  have hPP : sldInner ρ P P = ∑ i : Fin m, sldInner ρ (E i) M ^ 2 := by
    dsimp only [P]
    rw [sldInner_sum_left]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sldInner_real_smul_left,
      sldInner_symm hρ.isHermitian (E i) (∑ j : Fin m, (sldInner ρ (E j) M : ℂ) • E j),
      sldInner_sum_left]
    have hinner : ∑ j : Fin m, sldInner ρ ((sldInner ρ (E j) M : ℂ) • E j) (E i) =
        sldInner ρ (E i) M := by
      have hterm : ∀ j : Fin m,
          sldInner ρ ((sldInner ρ (E j) M : ℂ) • E j) (E i) =
            if j = i then sldInner ρ (E i) M else 0 := by
        intro j
        rw [sldInner_real_smul_left, horth j i]
        by_cases hji : j = i
        · subst hji; simp
        · simp [hji]
      rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_ite_eq' Finset.univ i]
      simp
    rw [hinner]; ring
  have hexp : sldInner ρ (M - P) (M - P) =
      sldInner ρ M M - ∑ i : Fin m, sldInner ρ (E i) M ^ 2 := by
    rw [sldInner_sub_left, sldInner_sub_right, sldInner_sub_right, hPM, hMP, hPP]
    ring
  linarith

private lemma trace_rho_mul_sq_le {n : ℕ} {ρ M : Matrix (Fin n) (Fin n) ℂ}
    (hρ : ρ.PosSemidef) (hM : M.PosSemidef) :
    (ρ * (M * M)).trace.re ≤ (ρ * M).trace.re * M.trace.re := by
  let V : Matrix (Fin n) (Fin n) ℂ := (hM.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  let μ : Fin n → ℝ := hM.isHermitian.eigenvalues
  have hμ : ∀ i, 0 ≤ μ i := hM.eigenvalues_nonneg
  have hV'V : Vᴴ * V = 1 := by
    simpa [V, Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hM.isHermitian.eigenvectorUnitary.2
  have hspec : M = V * Matrix.diagonal (fun i => (μ i : ℂ)) * Vᴴ := by
    simpa [V, μ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hM.isHermitian.spectral_theorem
  have hM2 : M * M = V * Matrix.diagonal (fun i => ((μ i ^ 2 : ℝ) : ℂ)) * Vᴴ := by
    calc M * M
        = V * Matrix.diagonal (fun i => (μ i : ℂ)) * (Vᴴ * V) *
            Matrix.diagonal (fun i => (μ i : ℂ)) * Vᴴ := by rw [hspec]; simp only [Matrix.mul_assoc]
      _ = V * (Matrix.diagonal (fun i => (μ i : ℂ)) * Matrix.diagonal (fun i => (μ i : ℂ))) * Vᴴ := by
            rw [hV'V, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = V * Matrix.diagonal (fun i => ((μ i ^ 2 : ℝ) : ℂ)) * Vᴴ := by
            rw [Matrix.diagonal_mul_diagonal]
            have hd : (fun i => (μ i : ℂ) * (μ i : ℂ)) = (fun i => ((μ i ^ 2 : ℝ) : ℂ)) :=
              funext fun i => by push_cast; ring
            rw [hd]
  let ρ' : Matrix (Fin n) (Fin n) ℂ := Vᴴ * ρ * V
  have hρ'_psd : ρ'.PosSemidef := by
    simpa [ρ', Matrix.mul_assoc] using hρ.conjTranspose_mul_mul_same V
  have hw_nn : ∀ i : Fin n, 0 ≤ (ρ' i i).re := by
    intro i
    have hdiag := hρ'_psd.diag_nonneg (i := i)
    exact (Complex.le_def.mp hdiag).1
  have htr_diag : ∀ f : Fin n → ℝ,
      (ρ * (V * Matrix.diagonal (fun i => (f i : ℂ)) * Vᴴ)).trace.re =
        ∑ i : Fin n, (ρ' i i).re * f i := by
    intro f
    have h1 : (ρ * (V * Matrix.diagonal (fun i => (f i : ℂ)) * Vᴴ)).trace =
        (ρ' * Matrix.diagonal (fun i => (f i : ℂ))).trace := by
      calc (ρ * (V * Matrix.diagonal (fun i => (f i : ℂ)) * Vᴴ)).trace
          = (Vᴴ * (ρ * (V * Matrix.diagonal (fun i => (f i : ℂ))))).trace := by
              rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
        _ = (ρ' * Matrix.diagonal (fun i => (f i : ℂ))).trace := by
              simp only [ρ', Matrix.mul_assoc]
    rw [h1, Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.diag_apply, Matrix.mul_diagonal, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
  have htrM : M.trace.re = ∑ i : Fin n, μ i := by
    have h1 : M.trace = ∑ i : Fin n, (μ i : ℂ) := by
      rw [hspec, Matrix.trace_mul_cycle, hV'V, Matrix.one_mul, Matrix.trace_diagonal]
    rw [h1, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Complex.ofReal_re _
  rw [hM2, htr_diag (fun i => μ i ^ 2), htrM, hspec, htr_diag μ, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have hle : μ i ≤ ∑ j : Fin n, μ j :=
    Finset.single_le_sum (fun j _ => hμ j) (Finset.mem_univ i)
  calc (ρ' i i).re * μ i ^ 2
      = ((ρ' i i).re * μ i) * μ i := by ring
    _ ≤ ((ρ' i i).re * μ i) * ∑ j : Fin n, μ j :=
        mul_le_mul_of_nonneg_left hle (mul_nonneg (hw_nn i) (hμ i))

/-- **Lemma 7 (Appendix A, p. 10 of arXiv:1010.3813v2)**:
Given Hermitian SLDs `L_1, …, L_d` with `Tr(ρ L_i) = 0` and positive definite Gram matrix
`J_{ij} = ⟨L_i, L_j⟩_ρ`, and any orthogonal `U` (`Uᵀ * U = 1`), setting `K = Uᵀ J^{-1/2}`
and `L̂_i = ∑_k K_{ik} L_k` produces an orthonormal set `{L̂_i} ∪ {I}` w.r.t. `⟨·, ·⟩_ρ`. -/
theorem orthonormal_sld_basis_lemma7 {n d : ℕ}
    {ρ : Matrix (Fin n) (Fin n) ℂ} (hρ_herm : ρ.IsHermitian) (hρ_tr : ρ.trace = 1)
    (L : Fin d → Matrix (Fin n) (Fin n) ℂ)
    (hL_tr : ∀ i : Fin d, sldInner ρ (L i) 1 = 0)
    (J : Matrix (Fin d) (Fin d) ℝ) (hJ_eq : ∀ i j, J i j = sldInner ρ (L i) (L j))
    (hJ_pd : J.PosDef)
    (U : Matrix (Fin d) (Fin d) ℝ) (hU'U : Uᵀ * U = 1) :
    let K : Matrix (Fin d) (Fin d) ℝ := Uᵀ * symInvSqrt J hJ_pd
    let Lhat : Fin d → Matrix (Fin n) (Fin n) ℂ := fun i => ∑ k : Fin d, (K i k : ℂ) • L k
    (∀ i j : Fin d, sldInner ρ (Lhat i) (Lhat j) = if i = j then 1 else 0) ∧
    (∀ i : Fin d, sldInner ρ (Lhat i) 1 = 0) ∧
    sldInner ρ 1 1 = 1 := by
  intro K Lhat
  obtain ⟨_, hJIS_pd, hJJ, hS_IS, hIS_S, _, _, _, _⟩ := symSqrt_and_symInvSqrt_props hJ_pd
  have hJISt : (symInvSqrt J hJ_pd)ᵀ = symInvSqrt J hJ_pd := real_transpose_eq_self hJIS_pd.isHermitian
  have hKJK : K * J * Kᵀ = 1 := by
    have hmid : symInvSqrt J hJ_pd * J * symInvSqrt J hJ_pd = 1 := by
      calc symInvSqrt J hJ_pd * J * symInvSqrt J hJ_pd
          = symInvSqrt J hJ_pd * (symSqrt J hJ_pd * symSqrt J hJ_pd) * symInvSqrt J hJ_pd := by
              conv_lhs => lhs; rhs; rw [← hJJ]
        _ = (symInvSqrt J hJ_pd * symSqrt J hJ_pd) * (symSqrt J hJ_pd * symInvSqrt J hJ_pd) := by
              simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hIS_S, hS_IS, Matrix.mul_one]
    calc K * J * Kᵀ
        = Uᵀ * (symInvSqrt J hJ_pd * J * symInvSqrt J hJ_pd) * U := by
            simp only [K, Matrix.transpose_mul, hJISt, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = 1 := by rw [hmid, Matrix.mul_one, hU'U]
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    have h1 : sldInner ρ (Lhat i) (Lhat j) = (K * J * Kᵀ) i j := by
      dsimp only [Lhat]
      rw [sldInner_sum_left]
      have hterm : ∀ k : Fin d,
          sldInner ρ ((K i k : ℂ) • L k) (∑ l : Fin d, (K j l : ℂ) • L l) =
            ∑ l : Fin d, K i k * J k l * K j l := by
        intro k
        rw [sldInner_real_smul_left, sldInner_symm hρ_herm, sldInner_sum_left, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [sldInner_real_smul_left, sldInner_symm hρ_herm, ← hJ_eq k l]
        ring
      rw [Finset.sum_congr rfl (fun k _ => hterm k)]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [h1, hKJK, Matrix.one_apply]
  · intro i
    dsimp only [Lhat]
    rw [sldInner_sum_left]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [sldInner_real_smul_left, hL_tr k, mul_zero]
  · rw [sldInner_one_eq_trace_re, Matrix.mul_one, hρ_tr, Complex.one_re]

/-- **Lemma 8 (Appendix A, Eqs. 22–23, p. 10 of arXiv:1010.3813v2)**:
For any finite-dimensional state `ρ` on `ℂ^n`, any orthonormal family `{L̂_1, …, L̂_d} ∪ {I}`
under `⟨·, ·⟩_ρ`, and any valid finite POVM `M`, `Tr(ĝ_θ(M)) ≤ n - 1`. -/
theorem gill_massar_trace_bound_lemma8 {n d s : ℕ}
    {ρ : Matrix (Fin n) (Fin n) ℂ} (hρ : ρ.PosSemidef) (hρ_tr : ρ.trace = 1)
    (Lhat : Fin d → Matrix (Fin n) (Fin n) ℂ)
    (horth : ∀ i j : Fin d, sldInner ρ (Lhat i) (Lhat j) = if i = j then 1 else 0)
    (hzero : ∀ i : Fin d, sldInner ρ (Lhat i) 1 = 0)
    (M : Fin s → Matrix (Fin n) (Fin n) ℂ) (hM : IsValidPOVM ρ M) :
    (classicalFisherFromSLD ρ Lhat M).trace ≤ (n : ℝ) - 1 := by
  let E : Fin (d + 1) → Matrix (Fin n) (Fin n) ℂ :=
    Fin.snoc Lhat (1 : Matrix (Fin n) (Fin n) ℂ)
  have hE_orth : ∀ i j : Fin (d + 1), sldInner ρ (E i) (E j) = if i = j then 1 else 0 := by
    intro i j
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp only [E, Fin.snoc_last, ↓reduceIte, sldInner_one_eq_trace_re, Matrix.mul_one, hρ_tr,
          Complex.one_re]
      · simp only [E, Fin.snoc_last, Fin.snoc_castSucc, (Fin.castSucc_lt_last j').ne', ↓reduceIte,
          sldInner_symm hρ.isHermitian, hzero j']
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp only [E, Fin.snoc_castSucc, Fin.snoc_last, (Fin.castSucc_lt_last i').ne, ↓reduceIte,
          hzero i']
      · simp only [E, Fin.snoc_castSucc, Fin.castSucc_inj, horth i' j']
  have htr_eq :
      (classicalFisherFromSLD ρ Lhat M).trace =
        ∑ a : Fin s, (∑ i : Fin d, sldInner ρ (Lhat i) (M a) ^ 2) / sldInner ρ 1 (M a) := by
    simp only [Matrix.trace, Matrix.diag_apply, classicalFisherFromSLD, Matrix.of_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Finset.sum_div, sq]
  have hstep : ∀ a : Fin s,
      (∑ i : Fin d, sldInner ρ (Lhat i) (M a) ^ 2) / sldInner ρ 1 (M a) ≤
        (M a).trace.re - sldInner ρ 1 (M a) := by
    intro a
    have hpa : 0 < sldInner ρ 1 (M a) := hM.2.2 a
    have hbessel := sldInner_bessel hρ E hE_orth (M a)
    rw [Fin.sum_univ_castSucc] at hbessel
    simp only [E, Fin.snoc_castSucc, Fin.snoc_last] at hbessel
    have hMM : sldInner ρ (M a) (M a) = (ρ * (M a * M a)).trace.re :=
      sldInner_herm_eq_trace_re hρ.isHermitian (hM.1 a).isHermitian (hM.1 a).isHermitian
    have htr_le := trace_rho_mul_sq_le hρ (hM.1 a)
    rw [← sldInner_one_eq_trace_re ρ (M a)] at htr_le
    have h1 : (∑ i : Fin d, sldInner ρ (Lhat i) (M a) ^ 2) ≤
        sldInner ρ 1 (M a) * (M a).trace.re - sldInner ρ 1 (M a) ^ 2 := by linarith
    rw [div_le_iff₀ hpa]
    nlinarith
  have hsum_tr : ∑ a : Fin s, (M a).trace.re = (n : ℝ) := by
    rw [← Complex.re_sum, ← Matrix.trace_sum, hM.2.1, Matrix.trace_one]
    simp
  have hsum_p : ∑ a : Fin s, sldInner ρ 1 (M a) = 1 := by
    simp_rw [sldInner_one_eq_trace_re]
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum, hM.2.1, Matrix.mul_one, hρ_tr,
      Complex.one_re]
  rw [htr_eq]
  calc ∑ a : Fin s, (∑ i : Fin d, sldInner ρ (Lhat i) (M a) ^ 2) / sldInner ρ 1 (M a)
      ≤ ∑ a : Fin s, ((M a).trace.re - sldInner ρ 1 (M a)) :=
          Finset.sum_le_sum fun a _ => hstep a
    _ = (n : ℝ) - 1 := by rw [Finset.sum_sub_distrib, hsum_tr, hsum_p]

/-- **Lemma 9 (Appendix A, Eq. 24, pp. 10–11 of arXiv:1010.3813v2)**:
The randomized POVM `p M₁ ⊕ (1 - p) M₂` (`0 < p < 1`) is valid and satisfies
`g_θ(p M₁ ⊕ (1 - p) M₂) = p g_θ(M₁) + (1 - p) g_θ(M₂)`. -/
theorem fisher_set_convex_lemma9 {n d s₁ s₂ : ℕ}
    {ρ : Matrix (Fin n) (Fin n) ℂ}
    (L : Fin d → Matrix (Fin n) (Fin n) ℂ)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (M₁ : Fin s₁ → Matrix (Fin n) (Fin n) ℂ) (hM₁ : IsValidPOVM ρ M₁)
    (M₂ : Fin s₂ → Matrix (Fin n) (Fin n) ℂ) (hM₂ : IsValidPOVM ρ M₂) :
    IsValidPOVM ρ (mixPOVM p M₁ M₂) ∧
    classicalFisherFromSLD ρ L (mixPOVM p M₁ M₂) =
      p • classicalFisherFromSLD ρ L M₁ + (1 - p) • classicalFisherFromSLD ρ L M₂ := by
  have h1p : 0 < 1 - p := by linarith
  have hp_ne : p ≠ 0 := ne_of_gt hp0
  have h1p_ne : 1 - p ≠ 0 := ne_of_gt h1p
  have hvalid : IsValidPOVM ρ (mixPOVM p M₁ M₂) := by
    refine ⟨?_, ?_, ?_⟩
    · intro a
      refine Fin.addCases (fun a₁ => ?_) (fun a₂ => ?_) a
      · simp only [mixPOVM, Fin.append_left]
        exact (hM₁.1 a₁).smul (by exact_mod_cast (le_of_lt hp0))
      · simp only [mixPOVM, Fin.append_right]
        exact (hM₂.1 a₂).smul (by exact_mod_cast (le_of_lt h1p))
    · rw [Fin.sum_univ_add]
      simp only [mixPOVM, Fin.append_left, Fin.append_right, ← Finset.smul_sum, hM₁.2.1, hM₂.2.1,
        ← add_smul]
      have hsum : (p : ℂ) + ((1 - p : ℝ) : ℂ) = 1 := by push_cast; ring
      rw [hsum, one_smul]
    · intro a
      refine Fin.addCases (fun a₁ => ?_) (fun a₂ => ?_) a
      · simp only [mixPOVM, Fin.append_left, sldInner_real_smul_right]
        exact mul_pos hp0 (hM₁.2.2 a₁)
      · simp only [mixPOVM, Fin.append_right, sldInner_real_smul_right]
        exact mul_pos h1p (hM₂.2.2 a₂)
  refine ⟨hvalid, ?_⟩
  ext i j
  simp only [classicalFisherFromSLD, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul]
  rw [Fin.sum_univ_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun a₁ _ => ?_
    simp only [mixPOVM, Fin.append_left, sldInner_real_smul_right]
    have hpa : sldInner ρ 1 (M₁ a₁) ≠ 0 := ne_of_gt (hM₁.2.2 a₁)
    field_simp [hp_ne, hpa]
  · refine Finset.sum_congr rfl fun a₂ _ => ?_
    simp only [mixPOVM, Fin.append_right, sldInner_real_smul_right]
    have hpa : sldInner ρ 1 (M₂ a₂) ≠ 0 := ne_of_gt (hM₂.2.2 a₂)
    field_simp [h1p_ne, hpa]

private lemma psd_eq_rankOne_of_trace_le_one {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ}
    (hG : G.PosSemidef) (hGtr : G.trace ≤ 1)
    (v : Fin d → ℝ) (hv : ∑ i : Fin d, v i ^ 2 = 1)
    (hvGv : v ⬝ᵥ (G *ᵥ v) = 1) :
    G = Matrix.of fun i j => v i * v j := by
  let P : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j => v i * v j
  let Q : Matrix (Fin d) (Fin d) ℝ := 1 - P
  have hPt : Pᵀ = P := by ext i j; simp [P, mul_comm]
  have hQt : Qᵀ = Q := by simp [Q, hPt]
  have hP2 : P * P = P := by
    ext i j
    simp only [P, Matrix.mul_apply, Matrix.of_apply]
    calc ∑ k : Fin d, v i * v k * (v k * v j)
        = v i * v j * ∑ k : Fin d, v k ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      _ = v i * v j := by rw [hv, mul_one]
  have hQ2 : Q * Q = Q := by simp [Q, Matrix.mul_sub, Matrix.sub_mul, hP2]
  have hGt : Gᵀ = G := real_transpose_eq_self hG.isHermitian
  have hPGP_tr : (P * G * P).trace = 1 := by
    have h1 : (P * G * P).trace = (G * P).trace := by
      rw [Matrix.trace_mul_comm (P * G) P, ← Matrix.mul_assoc, hP2, Matrix.trace_mul_comm]
    rw [h1]
    have h2 : (G * P).trace = v ⬝ᵥ (G *ᵥ v) := by
      rw [Matrix.trace]
      simp only [P, dotProduct, Matrix.mulVec, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        have hsym : G j i = G i j := congrFun (congrFun hGt i) j
        rw [hsym]; ring
    rw [h2, hvGv]
  have hQGQ_psd : (Q * G * Q).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, hQt] using hG.mul_mul_conjTranspose_same Q
  have htr_split : G.trace = (P * G * P).trace + (Q * G * Q).trace := by
    have hP_tr : (P * G * P).trace = (P * G).trace := by
      rw [Matrix.trace_mul_comm (P * G) P, ← Matrix.mul_assoc, hP2]
    have hQ_tr : (Q * G * Q).trace = (Q * G).trace := by
      rw [Matrix.trace_mul_comm (Q * G) Q, ← Matrix.mul_assoc, hQ2]
    rw [hP_tr, hQ_tr, ← Matrix.trace_add, ← Matrix.add_mul]
    have hPQ1 : P + Q = 1 := by simp [Q]
    rw [hPQ1, Matrix.one_mul]
  have hQGQ_zero : Q * G * Q = 0 :=
    (hQGQ_psd.trace_eq_zero_iff).mp (le_antisymm (by linarith) hQGQ_psd.trace_nonneg)
  have hGQ_zero : G * Q = 0 := by
    let U : Matrix (Fin d) (Fin d) ℝ := (hG.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
    let ev : Fin d → ℝ := hG.isHermitian.eigenvalues
    have hev : ∀ i, 0 ≤ ev i := hG.eigenvalues_nonneg
    have hGspec : G = U * Matrix.diagonal ev * Uᵀ := real_spectral_eq hG.isHermitian
    let Y : Matrix (Fin d) (Fin d) ℝ := Uᵀ * Q
    have hdiag_zero : ∀ k j : Fin d, ev k * Y k j = 0 := by
      intro k j
      have hjj : (Q * G * Q) j j = 0 := by rw [hQGQ_zero]; rfl
      have hexp : (Q * G * Q) j j = ∑ i : Fin d, ev i * Y i j ^ 2 := by
        calc (Q * G * Q) j j
            = ((Yᵀ * Matrix.diagonal ev) * Y) j j := by
                simp only [Y, Matrix.transpose_mul, Matrix.transpose_transpose, hQt, hGspec,
                  Matrix.mul_assoc]
          _ = ∑ i : Fin d, ev i * Y i j ^ 2 := by
                rw [Matrix.mul_apply]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Matrix.mul_diagonal, Matrix.transpose_apply]
                ring
      rw [hexp] at hjj
      have hk0 : ev k * Y k j ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (hev i) (sq_nonneg _))).mp
          hjj k (Finset.mem_univ k)
      rcases mul_eq_zero.mp hk0 with h1 | h2
      · rw [h1, zero_mul]
      · rw [sq_eq_zero_iff.mp h2, mul_zero]
    have hDY : Matrix.diagonal ev * Y = 0 := by
      ext k j; simp [Matrix.diagonal_mul, hdiag_zero k j]
    calc G * Q = U * (Matrix.diagonal ev * Y) := by
          rw [hGspec]; simp only [Y, Matrix.mul_assoc]
      _ = 0 := by rw [hDY, Matrix.mul_zero]
  have hQG_zero : Q * G = 0 := by
    have h := congrArg Matrix.transpose hGQ_zero
    simpa [Matrix.transpose_mul, hGt, hQt] using h
  have hGP_eq : G = P * G * P := by
    have hPQ1 : P + Q = 1 := by simp [Q]
    calc G = (P + Q) * G * (P + Q) := by rw [hPQ1, Matrix.one_mul, Matrix.mul_one]
      _ = P * G * P + P * (G * Q) + (Q * G) * P + (Q * G) * Q := by
            simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]; abel
      _ = P * G * P := by rw [hGQ_zero, hQG_zero]; simp
  have hPGP_eq : P * G * P = (v ⬝ᵥ (G *ᵥ v)) • P := by
    ext i j
    simp only [P, dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.of_apply,
      Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_mul]
    have hl : ∑ k : Fin d, (∑ l : Fin d, v i * v l * G l k) * (v k * v j) =
        ∑ l : Fin d, ∑ k : Fin d, v i * v l * G l k * (v k * v j) := by
      simp_rw [Finset.sum_mul]; exact Finset.sum_comm
    rw [hl]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hGP_eq, hPGP_eq, hvGv, one_smul]

/-- **Lemma 10 (Appendix A, Eqs. 25–28, p. 11 of arXiv:1010.3813v2)**:
For a qubit (`n = 2`) interior state `ρ` (`ρ.PosDef, ρ.trace = 1`), any orthonormal Hermitian SLD
basis `{L̂_1, …, L̂_d}` under `⟨·, ·⟩_ρ`, and any unit vector `v ∈ ℝ^d`, the spectral PVM `M^{(v)}`
of `L_v = ∑_i v_i L̂_i` is a valid 2-outcome projective measurement attaining `ĝ_θ(M^{(v)}) = |v⟩⟨v|`. -/
theorem rank_one_pvm_fisher_lemma10 {d : ℕ}
    {ρ : Matrix (Fin 2) (Fin 2) ℂ} (hρ : ρ.PosDef) (hρ_tr : ρ.trace = 1)
    (Lhat : Fin d → Matrix (Fin 2) (Fin 2) ℂ)
    (hLhat_herm : ∀ i : Fin d, (Lhat i).IsHermitian)
    (horth : ∀ i j : Fin d, sldInner ρ (Lhat i) (Lhat j) = if i = j then 1 else 0)
    (hzero : ∀ i : Fin d, sldInner ρ (Lhat i) 1 = 0)
    (v : Fin d → ℝ) (hv : ∑ i : Fin d, v i ^ 2 = 1) :
    let Lv : Matrix (Fin 2) (Fin 2) ℂ := ∑ i : Fin d, (v i : ℂ) • Lhat i
    ∃ Mv : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ,
      IsValidPOVM ρ Mv ∧
      (∀ a : Fin 2, Mv a * Mv a = Mv a) ∧
      (∃ lam : Fin 2 → ℝ, Lv = ∑ a : Fin 2, (lam a : ℂ) • Mv a) ∧
      classicalFisherFromSLD ρ Lhat Mv = Matrix.of fun i j => v i * v j := by
  intro Lv
  have hLv_herm : Lv.IsHermitian := by
    have : ∀ i : Fin d, ((v i : ℂ) • Lhat i).IsHermitian := fun i => by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        (hLhat_herm i).eq]
    dsimp only [Lv]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun i _ => (this i).eq
  let V : Matrix (Fin 2) (Fin 2) ℂ := (hLv_herm.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)
  let lam : Fin 2 → ℝ := hLv_herm.eigenvalues
  have hVV : V * Vᴴ = 1 := by
    simpa [V, Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff.mp hLv_herm.eigenvectorUnitary.2
  have hV'V : Vᴴ * V = 1 := by
    simpa [V, Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp hLv_herm.eigenvectorUnitary.2
  have hspec : Lv = V * Matrix.diagonal (fun a => (lam a : ℂ)) * Vᴴ := by
    simpa [V, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hLv_herm.spectral_theorem
  let Ea : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun a => Matrix.diagonal (fun b => if b = a then 1 else 0)
  let Mv : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun a => V * Ea a * Vᴴ
  have hMv_psd : ∀ a : Fin 2, (Mv a).PosSemidef := fun a => by
    have hEa : (Ea a).PosSemidef := Matrix.PosSemidef.diagonal fun b => by
      by_cases hba : b = a <;> simp [hba]
    exact hEa.mul_mul_conjTranspose_same V
  have hMv_idem : ∀ a : Fin 2, Mv a * Mv a = Mv a := fun a => by
    calc Mv a * Mv a = V * Ea a * (Vᴴ * V) * Ea a * Vᴴ := by simp only [Mv, Matrix.mul_assoc]
      _ = V * (Ea a * Ea a) * Vᴴ := by rw [hV'V, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Mv a := by
            have hE2 : Ea a * Ea a = Ea a := by
              rw [Matrix.diagonal_mul_diagonal]
              congr 1; funext b; by_cases h : b = a <;> simp [h]
            rw [hE2]
  have hMv_sum : ∑ a : Fin 2, Mv a = 1 := by
    have hEsum : ∑ a : Fin 2, Ea a = 1 := by
      ext r c; fin_cases r <;> fin_cases c <;> simp [Ea, Fin.sum_univ_two]
    calc ∑ a : Fin 2, V * Ea a * Vᴴ
        = V * (∑ a : Fin 2, Ea a) * Vᴴ := by rw [Matrix.mul_sum, Matrix.sum_mul]
      _ = 1 := by rw [hEsum, Matrix.mul_one, hVV]
  have hMv_prob_pos : ∀ a : Fin 2, 0 < sldInner ρ 1 (Mv a) := by
    intro a
    rw [sldInner_one_eq_trace_re]
    let col : Fin 2 → ℂ := fun r => V r a
    have hcol_ne : col ≠ 0 := by
      intro h0
      have h1 := congrFun (congrFun hV'V a) a
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h1
      have hz : ∑ r : Fin 2, star (V r a) * V r a = 0 :=
        Finset.sum_eq_zero fun r _ => by have := congrFun h0 r; simp [col] at this; simp [this]
      rw [hz] at h1; norm_num at h1
    have htr_eq : (ρ * Mv a).trace = star col ⬝ᵥ (ρ *ᵥ col) := by
      have h1 : (ρ * Mv a).trace = (Vᴴ * ρ * V * Ea a).trace := by
        calc (ρ * (V * Ea a * Vᴴ)).trace
            = (Vᴴ * (ρ * (V * Ea a))).trace := by
                rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
          _ = (Vᴴ * ρ * V * Ea a).trace := by simp only [Matrix.mul_assoc]
      rw [h1, Matrix.trace]
      simp only [Ea, Matrix.diag_apply, Matrix.mul_diagonal, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply, col,
        Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by ring
    rw [htr_eq]
    exact (Complex.pos_iff.mp (hρ.dotProduct_mulVec_pos hcol_ne)).1
  have hvalid : IsValidPOVM ρ Mv := ⟨hMv_psd, hMv_sum, hMv_prob_pos⟩
  have hLv_decomp : Lv = ∑ a : Fin 2, (lam a : ℂ) • Mv a := by
    have hdiag : Matrix.diagonal (fun a => (lam a : ℂ)) = ∑ a : Fin 2, (lam a : ℂ) • Ea a := by
      ext r c; fin_cases r <;> fin_cases c <;> simp [Ea, Fin.sum_univ_two]
    rw [hspec, hdiag, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Mv, Matrix.mul_smul, Matrix.smul_mul]
  have hLv_mul_Mv : ∀ a : Fin 2, Lv * Mv a = (lam a : ℂ) • Mv a := by
    intro a
    calc Lv * Mv a
        = V * Matrix.diagonal (fun b => (lam b : ℂ)) * (Vᴴ * V) * Ea a * Vᴴ := by
            rw [hspec]; simp only [Mv, Matrix.mul_assoc]
      _ = V * (Matrix.diagonal (fun b => (lam b : ℂ)) * Ea a) * Vᴴ := by
            rw [hV'V, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (lam a : ℂ) • Mv a := by
            have hd : Matrix.diagonal (fun b => (lam b : ℂ)) * Ea a = (lam a : ℂ) • Ea a := by
              rw [Matrix.diagonal_mul_diagonal]
              ext r c; by_cases hrc : r = c
              · subst hrc; by_cases hra : r = a <;> simp [Ea, hra]
              · simp [Ea, hrc]
            rw [hd]; simp only [Mv, Matrix.mul_smul, Matrix.smul_mul]
  have hLv_inner_Mv : ∀ a : Fin 2, sldInner ρ Lv (Mv a) = lam a * sldInner ρ 1 (Mv a) := by
    intro a
    rw [sldInner_herm_eq_trace_re hρ.isHermitian hLv_herm (hMv_psd a).isHermitian,
      hLv_mul_Mv a, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
      sldInner_one_eq_trace_re]
  have hLv_norm : sldInner ρ Lv Lv = 1 := by
    dsimp only [Lv]
    rw [sldInner_sum_left]
    have hterm : ∀ i : Fin d,
        sldInner ρ ((v i : ℂ) • Lhat i) (∑ j : Fin d, (v j : ℂ) • Lhat j) = v i ^ 2 := by
      intro i
      rw [sldInner_real_smul_left, sldInner_symm hρ.isHermitian, sldInner_sum_left]
      have hin : ∑ j : Fin d, sldInner ρ ((v j : ℂ) • Lhat j) (Lhat i) = v i := by
        have ht : ∀ j : Fin d,
            sldInner ρ ((v j : ℂ) • Lhat j) (Lhat i) = if j = i then v i else 0 := by
          intro j; rw [sldInner_real_smul_left, horth j i]
          by_cases hji : j = i
          · subst hji; simp
          · simp [hji]
        rw [Finset.sum_congr rfl (fun j _ => ht j), Finset.sum_ite_eq' Finset.univ i]; simp
      rw [hin]; ring
    rw [Finset.sum_congr rfl (fun i _ => hterm i), hv]
  let G : Matrix (Fin d) (Fin d) ℝ := classicalFisherFromSLD ρ Lhat Mv
  have hG_psd : G.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; simp [G, classicalFisherFromSLD, mul_comm], ?_⟩
    intro w
    have hquad : star w ⬝ᵥ (G *ᵥ w) =
        ∑ a : Fin 2, (∑ i : Fin d, w i * sldInner ρ (Lhat i) (Mv a)) ^ 2 / sldInner ρ 1 (Mv a) := by
      simp only [dotProduct, Matrix.mulVec, G, classicalFisherFromSLD, Matrix.of_apply,
        Pi.star_apply, star_trivial, Finset.mul_sum]
      have hl : ∑ i : Fin d, ∑ j : Fin d,
          w i * ((∑ a : Fin 2, sldInner ρ (Lhat i) (Mv a) * sldInner ρ (Lhat j) (Mv a) / sldInner ρ 1 (Mv a)) * w j) =
          ∑ a : Fin 2, ∑ i : Fin d, ∑ j : Fin d,
            w i * (sldInner ρ (Lhat i) (Mv a) * sldInner ρ (Lhat j) (Mv a) / sldInner ρ 1 (Mv a) * w j) := by
        have h1 : ∀ i : Fin d, ∑ j : Fin d,
            w i * ((∑ a : Fin 2, sldInner ρ (Lhat i) (Mv a) * sldInner ρ (Lhat j) (Mv a) / sldInner ρ 1 (Mv a)) * w j) =
            ∑ a : Fin 2, ∑ j : Fin d,
              w i * (sldInner ρ (Lhat i) (Mv a) * sldInner ρ (Lhat j) (Mv a) / sldInner ρ 1 (Mv a) * w j) := by
          intro i
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_comm
        rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_comm]
      rw [hl]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [sq, Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hquad]
    exact Finset.sum_nonneg fun a _ => div_nonneg (sq_nonneg _) (le_of_lt (hMv_prob_pos a))
  have hG_tr : G.trace ≤ 1 := by
    have h := gill_massar_trace_bound_lemma8 hρ.posSemidef hρ_tr Lhat horth hzero Mv hvalid
    have h2 : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
    rw [h2] at h
    exact h
  have hvGv : v ⬝ᵥ (G *ᵥ v) = 1 := by
    have hlin : ∀ a : Fin 2, ∑ i : Fin d, v i * sldInner ρ (Lhat i) (Mv a) = sldInner ρ Lv (Mv a) := by
      intro a
      dsimp only [Lv]
      rw [sldInner_sum_left]
      refine Finset.sum_congr rfl fun i _ => (sldInner_real_smul_left ρ (v i) (Lhat i) (Mv a)).symm
    have hquad : v ⬝ᵥ (G *ᵥ v) =
        ∑ a : Fin 2, sldInner ρ Lv (Mv a) ^ 2 / sldInner ρ 1 (Mv a) := by
      simp only [dotProduct, Matrix.mulVec, G, classicalFisherFromSLD, Matrix.of_apply,
        Finset.mul_sum]
      have hl : ∑ i : Fin d, ∑ j : Fin d,
          v i * ((∑ a : Fin 2, sldInner ρ (Lhat i) (Mv a) * sldInner ρ (Lhat j) (Mv a) / sldInner ρ 1 (Mv a)) * v j) =
          ∑ a : Fin 2, ∑ i : Fin d, ∑ j : Fin d,
            v i * (sldInner ρ (Lhat i) (Mv a) * sldInner ρ (Lhat j) (Mv a) / sldInner ρ 1 (Mv a) * v j) := by
        have h1 : ∀ i : Fin d, ∑ j : Fin d,
            v i * ((∑ a : Fin 2, sldInner ρ (Lhat i) (Mv a) * sldInner ρ (Lhat j) (Mv a) / sldInner ρ 1 (Mv a)) * v j) =
            ∑ a : Fin 2, ∑ j : Fin d,
              v i * (sldInner ρ (Lhat i) (Mv a) * sldInner ρ (Lhat j) (Mv a) / sldInner ρ 1 (Mv a) * v j) := by
          intro i
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_comm
        rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_comm]
      rw [hl]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← hlin a, sq, Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hquad]
    have hterm : ∀ a : Fin 2,
        sldInner ρ Lv (Mv a) ^ 2 / sldInner ρ 1 (Mv a) = lam a ^ 2 * sldInner ρ 1 (Mv a) := by
      intro a
      rw [hLv_inner_Mv a]
      have hpa : sldInner ρ 1 (Mv a) ≠ 0 := ne_of_gt (hMv_prob_pos a)
      field_simp [hpa]
    rw [Finset.sum_congr rfl (fun a _ => hterm a)]
    have hLv2 : Lv * Lv = ∑ a : Fin 2, ((lam a ^ 2 : ℝ) : ℂ) • Mv a := by
      have h1 : Lv * Lv = Lv * ∑ a : Fin 2, (lam a : ℂ) • Mv a := by conv_lhs => rhs; rw [hLv_decomp]
      rw [h1, Matrix.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.mul_smul, hLv_mul_Mv a, smul_smul]; push_cast; ring_nf
    have htr_Lv2 : (ρ * (Lv * Lv)).trace.re = ∑ a : Fin 2, lam a ^ 2 * sldInner ρ 1 (Mv a) := by
      rw [hLv2, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
        sldInner_one_eq_trace_re]
    rw [← htr_Lv2, ← sldInner_herm_eq_trace_re hρ.isHermitian hLv_herm hLv_herm, hLv_norm]
  exact ⟨Mv, hvalid, hMv_idem, ⟨lam, hLv_decomp⟩, psd_eq_rankOne_of_trace_le_one hG_psd hG_tr v hv hvGv⟩

private lemma classicalFisherFromSLD_posSemidef {n d s : ℕ}
    {ρ : Matrix (Fin n) (Fin n) ℂ}
    (L : Fin d → Matrix (Fin n) (Fin n) ℂ)
    (M : Fin s → Matrix (Fin n) (Fin n) ℂ) (hM : IsValidPOVM ρ M) :
    (classicalFisherFromSLD ρ L M).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; simp [classicalFisherFromSLD, mul_comm], ?_⟩
  intro w
  have hquad : star w ⬝ᵥ (classicalFisherFromSLD ρ L M *ᵥ w) =
      ∑ a : Fin s, (∑ i : Fin d, w i * sldInner ρ (L i) (M a)) ^ 2 / sldInner ρ 1 (M a) := by
    simp only [dotProduct, Matrix.mulVec, classicalFisherFromSLD, Matrix.of_apply,
      Pi.star_apply, star_trivial, Finset.mul_sum]
    have hl : ∑ i : Fin d, ∑ j : Fin d,
        w i * ((∑ a : Fin s, sldInner ρ (L i) (M a) * sldInner ρ (L j) (M a) / sldInner ρ 1 (M a)) * w j) =
        ∑ a : Fin s, ∑ i : Fin d, ∑ j : Fin d,
          w i * (sldInner ρ (L i) (M a) * sldInner ρ (L j) (M a) / sldInner ρ 1 (M a) * w j) := by
      have h1 : ∀ i : Fin d, ∑ j : Fin d,
          w i * ((∑ a : Fin s, sldInner ρ (L i) (M a) * sldInner ρ (L j) (M a) / sldInner ρ 1 (M a)) * w j) =
          ∑ a : Fin s, ∑ j : Fin d,
            w i * (sldInner ρ (L i) (M a) * sldInner ρ (L j) (M a) / sldInner ρ 1 (M a) * w j) := by
        intro i
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_comm
      rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_comm]
    rw [hl]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [sq, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hquad]
  exact Finset.sum_nonneg fun a _ => div_nonneg (sq_nonneg _) (le_of_lt (hM.2.2 a))

private lemma classicalFisherFromSLD_congruence {n d s : ℕ}
    {ρ : Matrix (Fin n) (Fin n) ℂ}
    (L : Fin d → Matrix (Fin n) (Fin n) ℂ)
    (K : Matrix (Fin d) (Fin d) ℝ)
    (M : Fin s → Matrix (Fin n) (Fin n) ℂ) :
    classicalFisherFromSLD ρ (fun i => ∑ k : Fin d, (K i k : ℂ) • L k) M =
      K * classicalFisherFromSLD ρ L M * Kᵀ := by
  ext i j
  have hlin : ∀ (r : Fin d) (a : Fin s),
      sldInner ρ (∑ k : Fin d, (K r k : ℂ) • L k) (M a) =
        ∑ k : Fin d, K r k * sldInner ρ (L k) (M a) := by
    intro r a
    rw [sldInner_sum_left]
    refine Finset.sum_congr rfl fun k _ => sldInner_real_smul_left ρ (K r k) (L k) (M a)
  simp only [classicalFisherFromSLD, Matrix.of_apply, hlin, Matrix.mul_apply, Matrix.transpose_apply]
  have hrhs :
      ∑ l : Fin d, (∑ k : Fin d, K i k *
        ∑ a : Fin s, sldInner ρ (L k) (M a) * sldInner ρ (L l) (M a) / sldInner ρ 1 (M a)) * K j l =
      ∑ a : Fin s, ∑ k : Fin d, ∑ l : Fin d,
        K i k * sldInner ρ (L k) (M a) * (K j l * sldInner ρ (L l) (M a)) / sldInner ρ 1 (M a) := by
    have hstep1 :
        ∑ l : Fin d, (∑ k : Fin d, K i k *
          ∑ a : Fin s, sldInner ρ (L k) (M a) * sldInner ρ (L l) (M a) / sldInner ρ 1 (M a)) * K j l =
        ∑ l : Fin d, ∑ k : Fin d, ∑ a : Fin s,
          K i k * sldInner ρ (L k) (M a) * (K j l * sldInner ρ (L l) (M a)) / sldInner ρ 1 (M a) := by
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [hstep1]
    have hswap1 :
        ∑ l : Fin d, ∑ k : Fin d, ∑ a : Fin s,
          K i k * sldInner ρ (L k) (M a) * (K j l * sldInner ρ (L l) (M a)) / sldInner ρ 1 (M a) =
        ∑ k : Fin d, ∑ l : Fin d, ∑ a : Fin s,
          K i k * sldInner ρ (L k) (M a) * (K j l * sldInner ρ (L l) (M a)) / sldInner ρ 1 (M a) :=
      Finset.sum_comm
    rw [hswap1]
    have hswap2 : ∀ k : Fin d,
        ∑ l : Fin d, ∑ a : Fin s,
          K i k * sldInner ρ (L k) (M a) * (K j l * sldInner ρ (L l) (M a)) / sldInner ρ 1 (M a) =
        ∑ a : Fin s, ∑ l : Fin d,
          K i k * sldInner ρ (L k) (M a) * (K j l * sldInner ρ (L l) (M a)) / sldInner ρ 1 (M a) :=
      fun _ => Finset.sum_comm
    rw [Finset.sum_congr rfl (fun k _ => hswap2 k)]
    exact Finset.sum_comm
  rw [hrhs]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum, Finset.sum_div]

private lemma classicalFisherFromSLD_convex_fin {n d : ℕ}
    {ρ : Matrix (Fin n) (Fin n) ℂ} (L : Fin d → Matrix (Fin n) (Fin n) ℂ) :
    ∀ (m : ℕ) (p : Fin (m + 1) → ℝ)
      (_hp : ∀ k, 0 < p k) (_hsum : ∑ k : Fin (m + 1), p k = 1)
      (s : Fin (m + 1) → ℕ) (M : ∀ k, Fin (s k) → Matrix (Fin n) (Fin n) ℂ)
      (_hM : ∀ k, IsValidPOVM ρ (M k)),
      ∃ (S : ℕ) (N : Fin S → Matrix (Fin n) (Fin n) ℂ),
        IsValidPOVM ρ N ∧
        classicalFisherFromSLD ρ L N =
          ∑ k : Fin (m + 1), p k • classicalFisherFromSLD ρ L (M k)
  | 0, p, _hp, hsum, s, M, hM => by
      have hp0 : p 0 = 1 := by simpa [Fin.sum_univ_one] using hsum
      refine ⟨s 0, M 0, hM 0, ?_⟩
      simp [hp0]
  | m + 1, p, hp, hsum, s, M, hM => by
      let q : ℝ := p (Fin.last (m + 1))
      have hq_pos : 0 < q := hp (Fin.last (m + 1))
      have hsplit : (∑ k : Fin (m + 1), p k.castSucc) + q = 1 := by
        simpa [q] using (Fin.sum_univ_castSucc p).symm.trans hsum
      have h1q_eq : ∑ k : Fin (m + 1), p k.castSucc = 1 - q := by linarith
      have h1q_pos : 0 < 1 - q := by
        rw [← h1q_eq]
        exact Finset.sum_pos (fun k _ => hp k.castSucc) ⟨0, Finset.mem_univ _⟩
      have hq_lt1 : q < 1 := by linarith
      have h1q_lt1 : 1 - q < 1 := by linarith
      let p' : Fin (m + 1) → ℝ := fun k => p k.castSucc / (1 - q)
      have hp'_pos : ∀ k, 0 < p' k := fun k => div_pos (hp k.castSucc) h1q_pos
      have hp'_sum : ∑ k : Fin (m + 1), p' k = 1 := by
        dsimp only [p']
        rw [← Finset.sum_div, h1q_eq, div_self (ne_of_gt h1q_pos)]
      obtain ⟨S₁, N₁, hN₁_valid, hN₁_eq⟩ :=
        classicalFisherFromSLD_convex_fin L m p' hp'_pos hp'_sum
          (fun k => s k.castSucc) (fun k => M k.castSucc) (fun k => hM k.castSucc)
      obtain ⟨hcomb_valid, hcomb_eq⟩ :=
        fisher_set_convex_lemma9 L h1q_pos h1q_lt1 N₁ hN₁_valid
          (M (Fin.last (m + 1))) (hM (Fin.last (m + 1)))
      refine ⟨S₁ + s (Fin.last (m + 1)), mixPOVM (1 - q) N₁ (M (Fin.last (m + 1))), hcomb_valid, ?_⟩
      rw [hcomb_eq, hN₁_eq, Finset.smul_sum]
      have hscale : ∀ k : Fin (m + 1),
          (1 - q) • (p' k • classicalFisherFromSLD ρ L (M k.castSucc)) =
            p k.castSucc • classicalFisherFromSLD ρ L (M k.castSucc) := by
        intro k
        rw [smul_smul]
        congr 1
        dsimp only [p']
        exact mul_div_cancel₀ _ (ne_of_gt h1q_pos)
      rw [Finset.sum_congr rfl (fun k _ => hscale k)]
      have hrem : (1 - (1 - q)) = q := by ring
      rw [hrem]
      exact (Fin.sum_univ_castSucc (fun k : Fin (m + 2) => p k • classicalFisherFromSLD ρ L (M k))).symm

/-- **Lemma 11 (Appendix A, p. 11 of arXiv:1010.3813v2)**:
For a qubit interior state `ρ` and any orthonormal Hermitian SLD basis `{L̂_1, …, L̂_d}` under
`⟨·, ·⟩_ρ`, the image `{ĝ_θ(M) | M ∈ M(ℂ²)}` equals `{G ∈ M⁺(d, ℝ) | Tr G ≤ 1}`. -/
theorem normalized_fisher_image_lemma11 {d : ℕ}
    {ρ : Matrix (Fin 2) (Fin 2) ℂ} (hρ : ρ.PosDef) (hρ_tr : ρ.trace = 1)
    (Lhat : Fin d → Matrix (Fin 2) (Fin 2) ℂ)
    (hLhat_herm : ∀ i : Fin d, (Lhat i).IsHermitian)
    (horth : ∀ i j : Fin d, sldInner ρ (Lhat i) (Lhat j) = if i = j then 1 else 0)
    (hzero : ∀ i : Fin d, sldInner ρ (Lhat i) 1 = 0)
    (G : Matrix (Fin d) (Fin d) ℝ) :
    (∃ (s : ℕ) (M : Fin s → Matrix (Fin 2) (Fin 2) ℂ),
        IsValidPOVM ρ M ∧ classicalFisherFromSLD ρ Lhat M = G) ↔
      G.PosSemidef ∧ G.trace ≤ 1 := by
  constructor
  · rintro ⟨s, M, hM, rfl⟩
    refine ⟨classicalFisherFromSLD_posSemidef Lhat M hM, ?_⟩
    have h := gill_massar_trace_bound_lemma8 hρ.posSemidef hρ_tr Lhat horth hzero M hM
    have h2 : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
    rwa [h2] at h
  · rintro ⟨hG_psd, hG_tr⟩
    let M₀ : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ => 1
    have hM₀_valid : IsValidPOVM ρ M₀ := by
      refine ⟨fun _ => Matrix.PosSemidef.one, by simp [M₀], fun _ => ?_⟩
      simp only [M₀, sldInner_one_eq_trace_re, Matrix.mul_one, hρ_tr, Complex.one_re]
      norm_num
    have hM₀_fisher : classicalFisherFromSLD ρ Lhat M₀ = 0 := by
      ext i j
      simp [M₀, classicalFisherFromSLD, hzero i]
    let U : Matrix (Fin d) (Fin d) ℝ := (hG_psd.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
    let μ : Fin d → ℝ := hG_psd.isHermitian.eigenvalues
    have hμ_nn : ∀ k, 0 ≤ μ k := hG_psd.eigenvalues_nonneg
    obtain ⟨_, hU'U⟩ := real_eigenvectorUnitary_mul_transpose hG_psd.isHermitian
    have hG_spec : G = U * Matrix.diagonal μ * Uᵀ := real_spectral_eq hG_psd.isHermitian
    have hG_tr_eq : G.trace = ∑ k : Fin d, μ k := by
      conv_lhs => rw [hG_spec]
      rw [Matrix.trace_mul_cycle, hU'U, Matrix.one_mul, Matrix.trace_diagonal]
    have hG_sum : G = ∑ k : Fin d, μ k • Matrix.of (fun i j => U i k * U j k) := by
      rw [hG_spec]
      ext i j
      rw [Matrix.mul_apply]
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mul_diagonal, Matrix.transpose_apply]
      ring
    have hcol_unit : ∀ k : Fin d, ∑ i : Fin d, U i k ^ 2 = 1 := by
      intro k
      have h := congrFun (congrFun hU'U k) k
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h
      simpa [sq, U] using h
    have hpvm : ∀ k : Fin d, ∃ Mv : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ,
        IsValidPOVM ρ Mv ∧
        classicalFisherFromSLD ρ Lhat Mv = Matrix.of (fun i j => U i k * U j k) := by
      intro k
      obtain ⟨Mv, hMv_valid, _, _, hMv_eq⟩ :=
        rank_one_pvm_fisher_lemma10 hρ hρ_tr Lhat hLhat_herm horth hzero (fun i => U i k) (hcol_unit k)
      exact ⟨Mv, hMv_valid, hMv_eq⟩
    choose Mk hMk_valid hMk_eq using hpvm
    let posFin : Finset (Fin d) := Finset.univ.filter (fun k => 0 < μ k)
    have hsum_pos_eq : ∑ k ∈ posFin, μ k = G.trace := by
      rw [hG_tr_eq]
      refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
      simp only [posFin, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk
      exact le_antisymm hk (hμ_nn k)
    have hG_pos_sum : G = ∑ k ∈ posFin, μ k • classicalFisherFromSLD ρ Lhat (Mk k) := by
      rw [hG_sum]
      have hsub : ∑ k ∈ posFin, μ k • classicalFisherFromSLD ρ Lhat (Mk k) =
          ∑ k : Fin d, μ k • classicalFisherFromSLD ρ Lhat (Mk k) := by
        refine Finset.sum_subset (Finset.subset_univ posFin) fun k _ hk => ?_
        simp only [posFin, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk
        have h0 : μ k = 0 := le_antisymm hk (hμ_nn k)
        simp [h0]
      rw [hsub]
      exact Finset.sum_congr rfl fun k _ => by rw [hMk_eq k]
    by_cases hne : posFin.Nonempty
    · have hcard_pos : 0 < posFin.card := Finset.card_pos.mpr hne
      let r : ℕ := posFin.card
      let e : Fin r ≃ posFin := (Fintype.equivFinOfCardEq (Fintype.card_coe posFin)).symm
      have hsum_e_μ : ∑ j : Fin r, μ (e j).1 = G.trace := by
        rw [← hsum_pos_eq, ← Finset.sum_coe_sort posFin]
        exact Equiv.sum_comp e (fun k : posFin => μ k.1)
      have hsum_e_G : ∑ j : Fin r, μ (e j).1 • classicalFisherFromSLD ρ Lhat (Mk (e j).1) = G := by
        rw [hG_pos_sum, ← Finset.sum_coe_sort posFin]
        exact Equiv.sum_comp e (fun k : posFin => μ k.1 • classicalFisherFromSLD ρ Lhat (Mk k.1))
      have hμ_e_pos : ∀ j : Fin r, 0 < μ (e j).1 := fun j =>
        (Finset.mem_filter.mp (e j).2).2
      have htr_pos : 0 < G.trace := by
        rw [← hsum_e_μ]
        exact Finset.sum_pos (fun j _ => hμ_e_pos j) ⟨⟨0, hcard_pos⟩, Finset.mem_univ _⟩
      let m : ℕ := r - 1
      have hrm : r = m + 1 := (Nat.sub_add_cancel hcard_pos).symm
      let eqFin : Fin (m + 1) ≃ Fin r := finCongr hrm.symm
      obtain ⟨S₁, N₁, hN₁_valid, hN₁_eq⟩ :=
        classicalFisherFromSLD_convex_fin Lhat m
          (fun j => μ (e (eqFin j)).1 / G.trace)
          (fun j => div_pos (hμ_e_pos (eqFin j)) htr_pos)
          (by
            rw [← Finset.sum_div, Equiv.sum_comp eqFin (fun j => μ (e j).1), hsum_e_μ,
              div_self (ne_of_gt htr_pos)])
          (fun _ => 2)
          (fun j => Mk (e (eqFin j)).1)
          (fun j => hMk_valid (e (eqFin j)).1)
      have hN₁_G : classicalFisherFromSLD ρ Lhat N₁ = (G.trace)⁻¹ • G := by
        rw [hN₁_eq, Equiv.sum_comp eqFin (fun j => (μ (e j).1 / G.trace) • classicalFisherFromSLD ρ Lhat (Mk (e j).1))]
        have hterm : ∀ j : Fin r,
            (μ (e j).1 / G.trace) • classicalFisherFromSLD ρ Lhat (Mk (e j).1) =
              (G.trace)⁻¹ • (μ (e j).1 • classicalFisherFromSLD ρ Lhat (Mk (e j).1)) := fun j => by
          rw [smul_smul, div_eq_inv_mul]
        rw [Finset.sum_congr rfl (fun j _ => hterm j), ← Finset.smul_sum, hsum_e_G]
      by_cases htr1 : G.trace = 1
      · refine ⟨S₁, N₁, hN₁_valid, ?_⟩
        rw [hN₁_G, htr1, inv_one, one_smul]
      · have htr_lt1 : G.trace < 1 := lt_of_le_of_ne hG_tr htr1
        obtain ⟨hcomb_valid, hcomb_eq⟩ :=
          fisher_set_convex_lemma9 Lhat htr_pos htr_lt1 N₁ hN₁_valid M₀ hM₀_valid
        refine ⟨S₁ + 1, mixPOVM G.trace N₁ M₀, hcomb_valid, ?_⟩
        rw [hcomb_eq, hN₁_G, hM₀_fisher, smul_zero, add_zero, smul_smul,
          mul_inv_cancel₀ (ne_of_gt htr_pos), one_smul]
    · have hempty : posFin = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      have hG0 : G = 0 := by rw [hG_pos_sum, hempty, Finset.sum_empty]
      exact ⟨1, M₀, hM₀_valid, by rw [hM₀_fisher, hG0]⟩

/-- **Lemma 12 (Appendix A, p. 12 of arXiv:1010.3813v2)**:
For a qubit interior state `ρ`, Hermitian SLDs `L_1, …, L_d` with `Tr(ρ L_i) = 0`, and positive
definite quantum Fisher information matrix `J_{ij} = ⟨L_i, L_j⟩_ρ`, the achievable classical
Fisher image `{g_θ(M) | M ∈ M(ℂ²)}` equals `{J^{1/2} G J^{1/2} | G ∈ M⁺(d, ℝ), Tr G ≤ 1}`. -/
theorem fisher_image_lemma12 {d : ℕ}
    {ρ : Matrix (Fin 2) (Fin 2) ℂ} (hρ : ρ.PosDef) (hρ_tr : ρ.trace = 1)
    (L : Fin d → Matrix (Fin 2) (Fin 2) ℂ)
    (hL_herm : ∀ i : Fin d, (L i).IsHermitian)
    (hL_tr : ∀ i : Fin d, sldInner ρ (L i) 1 = 0)
    (J : Matrix (Fin d) (Fin d) ℝ) (hJ_eq : ∀ i j, J i j = sldInner ρ (L i) (L j))
    (hJ_pd : J.PosDef)
    (F : Matrix (Fin d) (Fin d) ℝ) :
    (∃ (s : ℕ) (M : Fin s → Matrix (Fin 2) (Fin 2) ℂ),
        IsValidPOVM ρ M ∧ classicalFisherFromSLD ρ L M = F) ↔
      ∃ G : Matrix (Fin d) (Fin d) ℝ,
        G.PosSemidef ∧ G.trace ≤ 1 ∧ F = symSqrt J hJ_pd * G * symSqrt J hJ_pd := by
  obtain ⟨hJS_pd, hJIS_pd, _, hS_IS, hIS_S, _, _, _, _⟩ := symSqrt_and_symInvSqrt_props hJ_pd
  have hJSt : (symSqrt J hJ_pd)ᵀ = symSqrt J hJ_pd := real_transpose_eq_self hJS_pd.isHermitian
  have hJISt : (symInvSqrt J hJ_pd)ᵀ = symInvSqrt J hJ_pd := real_transpose_eq_self hJIS_pd.isHermitian
  let Lhat : Fin d → Matrix (Fin 2) (Fin 2) ℂ :=
    fun i => ∑ k : Fin d, (symInvSqrt J hJ_pd i k : ℂ) • L k
  have hLhat_herm : ∀ i : Fin d, (Lhat i).IsHermitian := fun i => by
    dsimp only [Lhat]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (hL_herm k).eq]
  have h1orth : (1 : Matrix (Fin d) (Fin d) ℝ)ᵀ * 1 = 1 := by simp
  obtain ⟨horth, hzero, _⟩ :=
    orthonormal_sld_basis_lemma7 hρ.isHermitian hρ_tr L hL_tr J hJ_eq hJ_pd 1 h1orth
  have hLhat_eq : Lhat = fun i =>
      ∑ k : Fin d, ((((1 : Matrix (Fin d) (Fin d) ℝ)ᵀ * symInvSqrt J hJ_pd) i k) : ℂ) • L k := by
    funext i; simp [Lhat]
  rw [← hLhat_eq] at horth hzero
  have hcong : ∀ (s : ℕ) (M : Fin s → Matrix (Fin 2) (Fin 2) ℂ),
      classicalFisherFromSLD ρ Lhat M =
        symInvSqrt J hJ_pd * classicalFisherFromSLD ρ L M * symInvSqrt J hJ_pd := by
    intro s M
    simpa [Lhat, hJISt] using classicalFisherFromSLD_congruence L (symInvSqrt J hJ_pd) M
  constructor
  · rintro ⟨s, M, hM, rfl⟩
    let G : Matrix (Fin d) (Fin d) ℝ := classicalFisherFromSLD ρ Lhat M
    have hG : G.PosSemidef ∧ G.trace ≤ 1 :=
      (normalized_fisher_image_lemma11 hρ hρ_tr Lhat hLhat_herm horth hzero G).mp ⟨s, M, hM, rfl⟩
    refine ⟨G, hG.1, hG.2, ?_⟩
    calc classicalFisherFromSLD ρ L M
        = (symSqrt J hJ_pd * symInvSqrt J hJ_pd) * classicalFisherFromSLD ρ L M *
            (symInvSqrt J hJ_pd * symSqrt J hJ_pd) := by
              rw [hS_IS, hIS_S, Matrix.one_mul, Matrix.mul_one]
      _ = symSqrt J hJ_pd * G * symSqrt J hJ_pd := by
            simp only [G, hcong s M, Matrix.mul_assoc]
  · rintro ⟨G, hG_psd, hG_tr, rfl⟩
    obtain ⟨s, M, hM, hMeq⟩ :=
      (normalized_fisher_image_lemma11 hρ hρ_tr Lhat hLhat_herm horth hzero G).mpr ⟨hG_psd, hG_tr⟩
    refine ⟨s, M, hM, ?_⟩
    calc classicalFisherFromSLD ρ L M
        = (symSqrt J hJ_pd * symInvSqrt J hJ_pd) * classicalFisherFromSLD ρ L M *
            (symInvSqrt J hJ_pd * symSqrt J hJ_pd) := by
              rw [hS_IS, hIS_S, Matrix.one_mul, Matrix.mul_one]
      _ = symSqrt J hJ_pd * classicalFisherFromSLD ρ Lhat M * symSqrt J hJ_pd := by
            simp only [hcong s M, Matrix.mul_assoc]
      _ = symSqrt J hJ_pd * G * symSqrt J hJ_pd := by rw [hMeq]

/-- **Proposition 1 (Section 1, Eqs. 8–9 & Appendix A, pp. 3, 12–13 of arXiv:1010.3813v2)**:
For a qubit interior state `ρ`, Hermitian SLDs `L_1, …, L_d` (`d > 0`) with `J.PosDef`, and any
positive definite weight `H`, let `R_θ = √(J_θ^{-1/2} H_θ J_θ^{-1/2})`. Then:
1. For every valid finite POVM `M` with `g_θ(M).PosDef`, `(Tr R_θ)² ≤ Tr(H_θ g_θ(M)⁻¹)`.
2. Equality `Tr(H_θ g_θ(M)⁻¹) = (Tr R_θ)²` holds iff `g_θ(M) = (Tr R_θ)⁻¹ • (J_θ^{1/2} R_θ J_θ^{1/2})`.
3. The minimum `(Tr R_θ)²` is attained by a valid finite qubit POVM `M`. -/
theorem optimal_weighted_risk_proposition1 {d : ℕ} (hd : 0 < d)
    {ρ : Matrix (Fin 2) (Fin 2) ℂ} (hρ : ρ.PosDef) (hρ_tr : ρ.trace = 1)
    (L : Fin d → Matrix (Fin 2) (Fin 2) ℂ)
    (hL_herm : ∀ i : Fin d, (L i).IsHermitian)
    (hL_tr : ∀ i : Fin d, sldInner ρ (L i) 1 = 0)
    (J : Matrix (Fin d) (Fin d) ℝ) (hJ_eq : ∀ i j, J i j = sldInner ρ (L i) (L j))
    (hJ_pd : J.PosDef)
    (H : Matrix (Fin d) (Fin d) ℝ) (hH_pd : H.PosDef) :
    let S : Matrix (Fin d) (Fin d) ℝ := symInvSqrt J hJ_pd * H * symInvSqrt J hJ_pd
    let hS_pd : S.PosDef := posDef_conj_same hH_pd (symSqrt_and_symInvSqrt_props hJ_pd).2.1
    let R : Matrix (Fin d) (Fin d) ℝ := symSqrt S hS_pd
    (0 < R.trace) ∧
    (∀ (s : ℕ) (M : Fin s → Matrix (Fin 2) (Fin 2) ℂ),
        IsValidPOVM ρ M → (classicalFisherFromSLD ρ L M).PosDef →
        R.trace ^ 2 ≤ (H * (classicalFisherFromSLD ρ L M)⁻¹).trace ∧
        ((H * (classicalFisherFromSLD ρ L M)⁻¹).trace = R.trace ^ 2 ↔
          classicalFisherFromSLD ρ L M = (R.trace)⁻¹ • (symSqrt J hJ_pd * R * symSqrt J hJ_pd))) ∧
    (∃ (s : ℕ) (M : Fin s → Matrix (Fin 2) (Fin 2) ℂ),
        IsValidPOVM ρ M ∧
        (classicalFisherFromSLD ρ L M).PosDef ∧
        classicalFisherFromSLD ρ L M = (R.trace)⁻¹ • (symSqrt J hJ_pd * R * symSqrt J hJ_pd) ∧
        (H * (classicalFisherFromSLD ρ L M)⁻¹).trace = R.trace ^ 2) := by
  intro S hS_pd R
  obtain ⟨hJS_pd, hJIS_pd, _, hS_IS, hIS_S, _, _, _, _⟩ := symSqrt_and_symInvSqrt_props hJ_pd
  obtain ⟨hR_pd, _, _, _, _, _, _, _, _⟩ := symSqrt_and_symInvSqrt_props hS_pd
  obtain ⟨hR_tr_pos, hlem13⟩ := trace_inv_minimization_lemma13 hd hS_pd
  have htr_eq : ∀ (F G : Matrix (Fin d) (Fin d) ℝ),
      F.PosDef → G.PosDef → F = symSqrt J hJ_pd * G * symSqrt J hJ_pd →
      (H * F⁻¹).trace = (S * G⁻¹).trace := by
    intro F G hF_pd hG_pd hFG
    obtain ⟨_, _, _, _, _, _, _, hFinv_F, _⟩ := symSqrt_and_symInvSqrt_props hF_pd
    obtain ⟨_, _, _, _, _, _, hG_Ginv, _, _⟩ := symSqrt_and_symInvSqrt_props hG_pd
    have hFinv_eq : F⁻¹ = symInvSqrt J hJ_pd * G⁻¹ * symInvSqrt J hJ_pd := by
      have hmul : F * (symInvSqrt J hJ_pd * G⁻¹ * symInvSqrt J hJ_pd) = 1 := by
        calc F * (symInvSqrt J hJ_pd * G⁻¹ * symInvSqrt J hJ_pd)
            = symSqrt J hJ_pd * G * (symSqrt J hJ_pd * symInvSqrt J hJ_pd) *
                G⁻¹ * symInvSqrt J hJ_pd := by rw [hFG]; simp only [Matrix.mul_assoc]
          _ = symSqrt J hJ_pd * (G * G⁻¹) * symInvSqrt J hJ_pd := by
                rw [hS_IS, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hG_Ginv, Matrix.mul_one, hS_IS]
      calc F⁻¹ = F⁻¹ * (F * (symInvSqrt J hJ_pd * G⁻¹ * symInvSqrt J hJ_pd)) := by
            rw [hmul, Matrix.mul_one]
        _ = (F⁻¹ * F) * (symInvSqrt J hJ_pd * G⁻¹ * symInvSqrt J hJ_pd) := by
            simp only [Matrix.mul_assoc]
        _ = symInvSqrt J hJ_pd * G⁻¹ * symInvSqrt J hJ_pd := by rw [hFinv_F, Matrix.one_mul]
    calc (H * F⁻¹).trace
        = (H * (symInvSqrt J hJ_pd * G⁻¹ * symInvSqrt J hJ_pd)).trace := by rw [hFinv_eq]
      _ = ((H * symInvSqrt J hJ_pd * G⁻¹) * symInvSqrt J hJ_pd).trace := by
            simp only [Matrix.mul_assoc]
      _ = (symInvSqrt J hJ_pd * (H * symInvSqrt J hJ_pd * G⁻¹)).trace := Matrix.trace_mul_comm _ _
      _ = (S * G⁻¹).trace := by simp only [S, Matrix.mul_assoc]
  have hmain :
      ∀ (s : ℕ) (M : Fin s → Matrix (Fin 2) (Fin 2) ℂ),
        IsValidPOVM ρ M → (classicalFisherFromSLD ρ L M).PosDef →
        R.trace ^ 2 ≤ (H * (classicalFisherFromSLD ρ L M)⁻¹).trace ∧
        ((H * (classicalFisherFromSLD ρ L M)⁻¹).trace = R.trace ^ 2 ↔
          classicalFisherFromSLD ρ L M = (R.trace)⁻¹ • (symSqrt J hJ_pd * R * symSqrt J hJ_pd)) := by
    intro s M hM hF_pd
    obtain ⟨G, hG_psd, hG_tr, hFG⟩ :=
      (fisher_image_lemma12 hρ hρ_tr L hL_herm hL_tr J hJ_eq hJ_pd
        (classicalFisherFromSLD ρ L M)).mp ⟨s, M, hM, rfl⟩
    have hG_eq : G = symInvSqrt J hJ_pd * classicalFisherFromSLD ρ L M * symInvSqrt J hJ_pd := by
      calc G = (symInvSqrt J hJ_pd * symSqrt J hJ_pd) * G *
                (symSqrt J hJ_pd * symInvSqrt J hJ_pd) := by
              rw [hIS_S, hS_IS, Matrix.one_mul, Matrix.mul_one]
        _ = symInvSqrt J hJ_pd * (symSqrt J hJ_pd * G * symSqrt J hJ_pd) * symInvSqrt J hJ_pd := by
              simp only [Matrix.mul_assoc]
        _ = symInvSqrt J hJ_pd * classicalFisherFromSLD ρ L M * symInvSqrt J hJ_pd := by
              rw [← hFG]
    have hG_pd : G.PosDef := by
      rw [hG_eq]; exact posDef_conj_same hF_pd hJIS_pd
    obtain ⟨hle, hiff⟩ := hlem13 G hG_pd hG_tr
    rw [htr_eq (classicalFisherFromSLD ρ L M) G hF_pd hG_pd hFG]
    refine ⟨hle, hiff.trans ?_⟩
    constructor
    · intro hGopt
      rw [hFG, hGopt, Matrix.mul_smul, Matrix.smul_mul]
    · intro hFopt
      rw [hG_eq, hFopt, Matrix.mul_smul, Matrix.smul_mul]
      have hmid :
          symInvSqrt J hJ_pd * (symSqrt J hJ_pd * R * symSqrt J hJ_pd) * symInvSqrt J hJ_pd = R := by
        calc symInvSqrt J hJ_pd * (symSqrt J hJ_pd * R * symSqrt J hJ_pd) * symInvSqrt J hJ_pd
            = (symInvSqrt J hJ_pd * symSqrt J hJ_pd) * R *
                (symSqrt J hJ_pd * symInvSqrt J hJ_pd) := by simp only [Matrix.mul_assoc]
          _ = R := by rw [hIS_S, hS_IS, Matrix.one_mul, Matrix.mul_one]
      rw [hmid]
  refine ⟨hR_tr_pos, hmain, ?_⟩
  let Gopt : Matrix (Fin d) (Fin d) ℝ := (R.trace)⁻¹ • R
  have hGopt_pd : Gopt.PosDef := hR_pd.smul (inv_pos.mpr hR_tr_pos)
  have hGopt_tr : Gopt.trace = 1 := by
    simp only [Gopt, Matrix.trace_smul, smul_eq_mul]
    exact inv_mul_cancel₀ (ne_of_gt hR_tr_pos)
  let Fopt : Matrix (Fin d) (Fin d) ℝ := symSqrt J hJ_pd * Gopt * symSqrt J hJ_pd
  have hFopt_eq : Fopt = (R.trace)⁻¹ • (symSqrt J hJ_pd * R * symSqrt J hJ_pd) := by
    simp only [Fopt, Gopt, Matrix.mul_smul, Matrix.smul_mul]
  have hFopt_pd : Fopt.PosDef := posDef_conj_same hGopt_pd hJS_pd
  obtain ⟨s, M, hM, hMeq⟩ :=
    (fisher_image_lemma12 hρ hρ_tr L hL_herm hL_tr J hJ_eq hJ_pd Fopt).mpr
      ⟨Gopt, hGopt_pd.posSemidef, le_of_eq hGopt_tr, rfl⟩
  have hM_pd : (classicalFisherFromSLD ρ L M).PosDef := by rwa [hMeq]
  have hM_opt : classicalFisherFromSLD ρ L M =
      (R.trace)⁻¹ • (symSqrt J hJ_pd * R * symSqrt J hJ_pd) := by
    rw [hMeq, hFopt_eq]
  exact ⟨s, M, hM, hM_pd, hM_opt, ((hmain s M hM hM_pd).2).mpr hM_opt⟩

/-- **Proposition 2 (Section 1, Eqs. 10–11 & Appendix A, pp. 3, 13 of arXiv:1010.3813v2)**:
Diagonalizing `R_θ = U diag(S_1, …, S_d) Uᵀ` (`U ∈ O(d)`), setting `L̂_i = ∑_k (Uᵀ J_θ^{-1/2})_{ik} L_k`,
and letting `M^{(i)}` be the spectral PVM of `L̂_i` with randomization probabilities
`p_i = S_i / (S_1 + … + S_d) > 0`, the explicit random projective measurement
`M = ⨁_{i=1}^d p_i M^{(i)}` is a valid finite qubit POVM satisfying Eq. (9) and attaining the
Nagaoka–Hayashi–Gill–Massar lower bound `(Tr R_θ)²` of Proposition 1. -/
theorem optimal_random_measurement_proposition2 {d : ℕ} (hd : 0 < d)
    {ρ : Matrix (Fin 2) (Fin 2) ℂ} (hρ : ρ.PosDef) (hρ_tr : ρ.trace = 1)
    (L : Fin d → Matrix (Fin 2) (Fin 2) ℂ)
    (hL_herm : ∀ i : Fin d, (L i).IsHermitian)
    (hL_tr : ∀ i : Fin d, sldInner ρ (L i) 1 = 0)
    (J : Matrix (Fin d) (Fin d) ℝ) (hJ_eq : ∀ i j, J i j = sldInner ρ (L i) (L j))
    (hJ_pd : J.PosDef)
    (H : Matrix (Fin d) (Fin d) ℝ) (hH_pd : H.PosDef) :
    let S : Matrix (Fin d) (Fin d) ℝ := symInvSqrt J hJ_pd * H * symInvSqrt J hJ_pd
    let hS_pd : S.PosDef := posDef_conj_same hH_pd (symSqrt_and_symInvSqrt_props hJ_pd).2.1
    let R : Matrix (Fin d) (Fin d) ℝ := symSqrt S hS_pd
    let hR_pd : R.PosDef := (symSqrt_and_symInvSqrt_props hS_pd).1
    let U : Matrix (Fin d) (Fin d) ℝ := (hR_pd.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
    let eigS : Fin d → ℝ := hR_pd.isHermitian.eigenvalues
    let K : Matrix (Fin d) (Fin d) ℝ := Uᵀ * symInvSqrt J hJ_pd
    let Lhat : Fin d → Matrix (Fin 2) (Fin 2) ℂ := fun i => ∑ k : Fin d, (K i k : ℂ) • L k
    let p : Fin d → ℝ := fun i => eigS i / ∑ j : Fin d, eigS j
    ∃ (Mi : Fin d → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
      (S_tot : ℕ) (M : Fin S_tot → Matrix (Fin 2) (Fin 2) ℂ),
      (∀ i : Fin d, 0 < p i) ∧
      (∑ i : Fin d, p i = 1) ∧
      (∀ i : Fin d, IsValidPOVM ρ (Mi i) ∧
        (∀ a : Fin 2, Mi i a * Mi i a = Mi i a) ∧
        (∃ lam : Fin 2 → ℝ, Lhat i = ∑ a : Fin 2, (lam a : ℂ) • Mi i a)) ∧
      IsValidPOVM ρ M ∧
      classicalFisherFromSLD ρ L M = ∑ i : Fin d, p i • classicalFisherFromSLD ρ L (Mi i) ∧
      classicalFisherFromSLD ρ L M = (R.trace)⁻¹ • (symSqrt J hJ_pd * R * symSqrt J hJ_pd) ∧
      (H * (classicalFisherFromSLD ρ L M)⁻¹).trace = R.trace ^ 2 := by
  intro S hS_pd R hR_pd U eigS K Lhat p
  obtain ⟨hJS_pd, hJIS_pd, _, hS_IS, hIS_S, _, _, _, _⟩ := symSqrt_and_symInvSqrt_props hJ_pd
  have hJISt : (symInvSqrt J hJ_pd)ᵀ = symInvSqrt J hJ_pd := real_transpose_eq_self hJIS_pd.isHermitian
  obtain ⟨hUU, hU'U⟩ := real_eigenvectorUnitary_mul_transpose hR_pd.isHermitian
  have hR_spec : R = U * Matrix.diagonal eigS * Uᵀ := real_spectral_eq hR_pd.isHermitian
  have heigS_pos : ∀ i, 0 < eigS i := hR_pd.eigenvalues_pos
  have hsum_eigS : ∑ i : Fin d, eigS i = R.trace := by
    conv_rhs => rw [hR_spec]
    rw [Matrix.trace_mul_cycle, hU'U, Matrix.one_mul, Matrix.trace_diagonal]
  have hR_tr_pos : 0 < R.trace := by
    rw [← hsum_eigS]
    exact Finset.sum_pos (fun i _ => heigS_pos i) ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  have hp_pos : ∀ i : Fin d, 0 < p i := fun i =>
    div_pos (heigS_pos i) (by rwa [hsum_eigS])
  have hp_sum : ∑ i : Fin d, p i = 1 := by
    simp only [p, ← Finset.sum_div, hsum_eigS, div_self (ne_of_gt hR_tr_pos)]
  have hLhat_herm : ∀ i : Fin d, (Lhat i).IsHermitian := fun i => by
    dsimp only [Lhat]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (hL_herm k).eq]
  obtain ⟨horth, hzero, _⟩ :=
    orthonormal_sld_basis_lemma7 hρ.isHermitian hρ_tr L hL_tr J hJ_eq hJ_pd U hU'U
  have hpvm : ∀ i : Fin d,
      ∃ Mv : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ,
        IsValidPOVM ρ Mv ∧
        (∀ a : Fin 2, Mv a * Mv a = Mv a) ∧
        (∃ lam : Fin 2 → ℝ, Lhat i = ∑ a : Fin 2, (lam a : ℂ) • Mv a) ∧
        classicalFisherFromSLD ρ Lhat Mv =
          Matrix.of (fun r c => (if r = i then (1 : ℝ) else 0) * (if c = i then 1 else 0)) := by
    intro i
    let ei : Fin d → ℝ := fun r => if r = i then 1 else 0
    have hei_unit : ∑ r : Fin d, ei r ^ 2 = 1 := by
      have ht : ∀ r : Fin d, ei r ^ 2 = if r = i then (1 : ℝ) else 0 := fun r => by
        by_cases h : r = i <;> simp [ei, h]
      rw [Finset.sum_congr rfl (fun r _ => ht r), Finset.sum_ite_eq' Finset.univ i]
      simp
    have hLhat_eq : ∑ r : Fin d, (ei r : ℂ) • Lhat r = Lhat i := by
      have ht : ∀ r : Fin d, (ei r : ℂ) • Lhat r = if r = i then Lhat i else 0 := fun r => by
        by_cases h : r = i
        · subst h; simp [ei]
        · simp [ei, h]
      rw [Finset.sum_congr rfl (fun r _ => ht r), Finset.sum_ite_eq' Finset.univ i]
      simp
    obtain ⟨Mv, hMv_v, hMv_id, hMv_spec, hMv_f⟩ :=
      rank_one_pvm_fisher_lemma10 hρ hρ_tr Lhat hLhat_herm horth hzero ei hei_unit
    rw [hLhat_eq] at hMv_spec
    exact ⟨Mv, hMv_v, hMv_id, hMv_spec, hMv_f⟩
  choose Mi hMi_valid hMi_idem hMi_spec hMi_fhat using hpvm
  let m : ℕ := d - 1
  have hdm : d = m + 1 := (Nat.sub_add_cancel hd).symm
  let eqFin : Fin (m + 1) ≃ Fin d := finCongr hdm.symm
  obtain ⟨S_tot, M, hM_valid, hM_conv⟩ :=
    classicalFisherFromSLD_convex_fin L m
      (fun j => p (eqFin j))
      (fun j => hp_pos (eqFin j))
      (by rw [Equiv.sum_comp eqFin p, hp_sum])
      (fun _ => 2)
      (fun j => Mi (eqFin j))
      (fun j => hMi_valid (eqFin j))
  have hM_conv_d : classicalFisherFromSLD ρ L M = ∑ i : Fin d, p i • classicalFisherFromSLD ρ L (Mi i) := by
    rw [hM_conv]
    exact Equiv.sum_comp eqFin (fun i => p i • classicalFisherFromSLD ρ L (Mi i))
  have hKinv : symSqrt J hJ_pd * U * K = 1 ∧ Kᵀ * (Uᵀ * symSqrt J hJ_pd) = 1 := by
    constructor
    · calc symSqrt J hJ_pd * U * (Uᵀ * symInvSqrt J hJ_pd)
          = symSqrt J hJ_pd * (U * Uᵀ) * symInvSqrt J hJ_pd := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hUU, Matrix.mul_one, hS_IS]
    · calc (Uᵀ * symInvSqrt J hJ_pd)ᵀ * (Uᵀ * symSqrt J hJ_pd)
          = symInvSqrt J hJ_pd * (U * Uᵀ) * symSqrt J hJ_pd := by
              simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hJISt, Matrix.mul_assoc]
        _ = 1 := by rw [hUU, Matrix.mul_one, hIS_S]
  have hMi_f : ∀ i : Fin d,
      classicalFisherFromSLD ρ L (Mi i) =
        symSqrt J hJ_pd * U * classicalFisherFromSLD ρ Lhat (Mi i) * (Uᵀ * symSqrt J hJ_pd) := by
    intro i
    have hcong := classicalFisherFromSLD_congruence (ρ := ρ) L K (Mi i)
    calc classicalFisherFromSLD ρ L (Mi i)
        = (symSqrt J hJ_pd * U * K) * classicalFisherFromSLD ρ L (Mi i) *
            (Kᵀ * (Uᵀ * symSqrt J hJ_pd)) := by
              rw [hKinv.1, hKinv.2, Matrix.one_mul, Matrix.mul_one]
      _ = symSqrt J hJ_pd * U * (K * classicalFisherFromSLD ρ L (Mi i) * Kᵀ) *
            (Uᵀ * symSqrt J hJ_pd) := by simp only [Matrix.mul_assoc]
      _ = symSqrt J hJ_pd * U * classicalFisherFromSLD ρ Lhat (Mi i) *
            (Uᵀ * symSqrt J hJ_pd) := by rw [← hcong]
  have hdiag_p : ∑ i : Fin d, p i • classicalFisherFromSLD ρ Lhat (Mi i) =
      (R.trace)⁻¹ • Matrix.diagonal eigS := by
    ext r c
    simp only [Matrix.sum_apply, Matrix.smul_apply, hMi_fhat, Matrix.of_apply, smul_eq_mul,
      Matrix.diagonal_apply]
    by_cases hrc : r = c
    · subst hrc
      have ht : ∀ i : Fin d,
          p i * ((if r = i then (1 : ℝ) else 0) * (if r = i then 1 else 0)) =
            if i = r then p r else 0 := fun i => by
        by_cases h : i = r
        · subst h; simp
        · simp [h, Ne.symm h]
      rw [Finset.sum_congr rfl (fun i _ => ht i), Finset.sum_ite_eq' Finset.univ r]
      simp only [Finset.mem_univ, ↓reduceIte, p, hsum_eigS, div_eq_inv_mul]
    · simp only [hrc, ↓reduceIte, mul_zero]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hri : r = i
      · subst hri; simp [Ne.symm hrc]
      · simp [hri]
  have hM_opt : classicalFisherFromSLD ρ L M =
      (R.trace)⁻¹ • (symSqrt J hJ_pd * R * symSqrt J hJ_pd) := by
    calc classicalFisherFromSLD ρ L M
        = ∑ i : Fin d, p i • (symSqrt J hJ_pd * U * classicalFisherFromSLD ρ Lhat (Mi i) *
            (Uᵀ * symSqrt J hJ_pd)) := by
              rw [hM_conv_d]
              exact Finset.sum_congr rfl fun i _ => by rw [hMi_f i]
      _ = symSqrt J hJ_pd * U * (∑ i : Fin d, p i • classicalFisherFromSLD ρ Lhat (Mi i)) *
            (Uᵀ * symSqrt J hJ_pd) := by
              rw [Matrix.mul_sum, Matrix.sum_mul]
              refine Finset.sum_congr rfl fun i _ => ?_
              simp only [Matrix.mul_smul, Matrix.smul_mul]
      _ = symSqrt J hJ_pd * U * ((R.trace)⁻¹ • Matrix.diagonal eigS) * (Uᵀ * symSqrt J hJ_pd) := by
            rw [hdiag_p]
      _ = (R.trace)⁻¹ • (symSqrt J hJ_pd * (U * Matrix.diagonal eigS * Uᵀ) * symSqrt J hJ_pd) := by
            simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = (R.trace)⁻¹ • (symSqrt J hJ_pd * R * symSqrt J hJ_pd) := by rw [← hR_spec]
  have hM_pd : (classicalFisherFromSLD ρ L M).PosDef := by
    rw [hM_opt]
    exact (posDef_conj_same hR_pd hJS_pd).smul (inv_pos.mpr hR_tr_pos)
  obtain ⟨_, hprop1, _⟩ :=
    optimal_weighted_risk_proposition1 hd hρ hρ_tr L hL_herm hL_tr J hJ_eq hJ_pd H hH_pd
  have hrisk := ((hprop1 S_tot M hM_valid hM_pd).2).mpr hM_opt
  exact ⟨Mi, S_tot, M, hp_pos, hp_sum,
    fun i => ⟨hMi_valid i, hMi_idem i, hMi_spec i⟩,
    hM_valid, hM_conv_d, hM_opt, hrisk⟩

/-- **Lemma 6 (Section 2, Eqs. 13–15, p. 5 of arXiv:1010.3813v2)**:
Given an interior qubit state `ρ`, Hermitian SLDs `L_1, …, L_d` (`d > 0`) with `J.PosDef`, and an
achievable positive definite Fisher matrix `F = g_θ(M₀)`:
1. There exists a positive definite weight `H` for which `F` minimizes `Tr(H g_θ(M)⁻¹)` over all
   valid finite qubit POVMs `M` (with `g_θ(M).PosDef`) if and only if `Tr(J⁻¹ F) = 1` (Eq. 14).
2. When `Tr(J⁻¹ F) = 1`, a positive definite weight `H` is minimized by `F` if and only if
   `H = k • (F * J⁻¹ * F)` for some `k > 0` (Eq. 15). -/
theorem optimal_weight_characterization_lemma6 {d : ℕ} (hd : 0 < d)
    {ρ : Matrix (Fin 2) (Fin 2) ℂ} (hρ : ρ.PosDef) (hρ_tr : ρ.trace = 1)
    (L : Fin d → Matrix (Fin 2) (Fin 2) ℂ)
    (hL_herm : ∀ i : Fin d, (L i).IsHermitian)
    (hL_tr : ∀ i : Fin d, sldInner ρ (L i) 1 = 0)
    (J : Matrix (Fin d) (Fin d) ℝ) (hJ_eq : ∀ i j, J i j = sldInner ρ (L i) (L j))
    (hJ_pd : J.PosDef)
    {s₀ : ℕ} (M₀ : Fin s₀ → Matrix (Fin 2) (Fin 2) ℂ)
    (hM₀ : IsValidPOVM ρ M₀) (hF_pd : (classicalFisherFromSLD ρ L M₀).PosDef) :
    let F := classicalFisherFromSLD ρ L M₀
    ((∃ H : Matrix (Fin d) (Fin d) ℝ, H.PosDef ∧
        ∀ (s : ℕ) (M : Fin s → Matrix (Fin 2) (Fin 2) ℂ),
          IsValidPOVM ρ M → (classicalFisherFromSLD ρ L M).PosDef →
          (H * F⁻¹).trace ≤ (H * (classicalFisherFromSLD ρ L M)⁻¹).trace) ↔
      (J⁻¹ * F).trace = 1) ∧
    ((J⁻¹ * F).trace = 1 →
      ∀ H : Matrix (Fin d) (Fin d) ℝ, H.PosDef →
        ((∀ (s : ℕ) (M : Fin s → Matrix (Fin 2) (Fin 2) ℂ),
            IsValidPOVM ρ M → (classicalFisherFromSLD ρ L M).PosDef →
            (H * F⁻¹).trace ≤ (H * (classicalFisherFromSLD ρ L M)⁻¹).trace) ↔
          ∃ k : ℝ, 0 < k ∧ H = k • (F * J⁻¹ * F))) := by
  intro F
  obtain ⟨hJS_pd, hJIS_pd, hJJ, hS_IS, hIS_S, hJIS_sq, _, _, hJinv_pd⟩ :=
    symSqrt_and_symInvSqrt_props hJ_pd
  have hopt_iff : ∀ (H : Matrix (Fin d) (Fin d) ℝ) (hH : H.PosDef),
      let S := symInvSqrt J hJ_pd * H * symInvSqrt J hJ_pd
      let hS : S.PosDef := posDef_conj_same hH hJIS_pd
      let R := symSqrt S hS
      (∀ (s : ℕ) (M : Fin s → Matrix (Fin 2) (Fin 2) ℂ),
        IsValidPOVM ρ M → (classicalFisherFromSLD ρ L M).PosDef →
        (H * F⁻¹).trace ≤ (H * (classicalFisherFromSLD ρ L M)⁻¹).trace) ↔
      F = (R.trace)⁻¹ • (symSqrt J hJ_pd * R * symSqrt J hJ_pd) := by
    intro H hH S hS R
    obtain ⟨_, hmain, ⟨s_opt, M_opt, hM_opt, hM_opt_pd, _, hM_opt_val⟩⟩ :=
      optimal_weighted_risk_proposition1 hd hρ hρ_tr L hL_herm hL_tr J hJ_eq hJ_pd H hH
    obtain ⟨hF_ge, hF_eq_iff⟩ := hmain s₀ M₀ hM₀ hF_pd
    constructor
    · intro hmin
      have hle : (H * F⁻¹).trace ≤ R.trace ^ 2 := by
        rw [← hM_opt_val]
        exact hmin s_opt M_opt hM_opt hM_opt_pd
      exact hF_eq_iff.mp (le_antisymm hle hF_ge)
    · intro hFeq s M hM hM_pd
      rw [hF_eq_iff.mpr hFeq]
      exact (hmain s M hM hM_pd).1
  have hpart2 : (J⁻¹ * F).trace = 1 →
      ∀ H : Matrix (Fin d) (Fin d) ℝ, H.PosDef →
        ((∀ (s : ℕ) (M : Fin s → Matrix (Fin 2) (Fin 2) ℂ),
            IsValidPOVM ρ M → (classicalFisherFromSLD ρ L M).PosDef →
            (H * F⁻¹).trace ≤ (H * (classicalFisherFromSLD ρ L M)⁻¹).trace) ↔
          ∃ k : ℝ, 0 < k ∧ H = k • (F * J⁻¹ * F)) := by
    intro htr1 H hH
    have hopt := hopt_iff H hH
    dsimp only at hopt
    rw [hopt]
    let S : Matrix (Fin d) (Fin d) ℝ := symInvSqrt J hJ_pd * H * symInvSqrt J hJ_pd
    have hS : S.PosDef := posDef_conj_same hH hJIS_pd
    let R : Matrix (Fin d) (Fin d) ℝ := symSqrt S hS
    obtain ⟨hR_pd, _, hRR, _, _, _, _, _, _⟩ := symSqrt_and_symInvSqrt_props hS
    obtain ⟨hR_tr_pos, _⟩ := trace_inv_minimization_lemma13 hd hS
    constructor
    · intro hFeq
      refine ⟨R.trace ^ 2, sq_pos_of_pos hR_tr_pos, ?_⟩
      have hFJinvF : F * J⁻¹ * F = (R.trace ^ 2)⁻¹ • H := by
        calc F * J⁻¹ * F
            = ((R.trace)⁻¹ • (symSqrt J hJ_pd * R * symSqrt J hJ_pd)) *
                (symInvSqrt J hJ_pd * symInvSqrt J hJ_pd) *
                ((R.trace)⁻¹ • (symSqrt J hJ_pd * R * symSqrt J hJ_pd)) := by
                  rw [← hFeq, ← hJIS_sq]
          _ = ((R.trace)⁻¹ * (R.trace)⁻¹) •
                (symSqrt J hJ_pd * R * (symSqrt J hJ_pd * symInvSqrt J hJ_pd) *
                  (symInvSqrt J hJ_pd * symSqrt J hJ_pd) * R * symSqrt J hJ_pd) := by
                  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
          _ = (R.trace ^ 2)⁻¹ • (symSqrt J hJ_pd * (R * R) * symSqrt J hJ_pd) := by
                  rw [hS_IS, hIS_S, Matrix.mul_one, Matrix.mul_one, ← mul_inv, ← sq]
                  simp only [Matrix.mul_assoc]
          _ = (R.trace ^ 2)⁻¹ • ((symSqrt J hJ_pd * symInvSqrt J hJ_pd) * H *
                (symInvSqrt J hJ_pd * symSqrt J hJ_pd)) := by
                  rw [hRR]; simp only [S, Matrix.mul_assoc]
          _ = (R.trace ^ 2)⁻¹ • H := by rw [hS_IS, hIS_S, Matrix.one_mul, Matrix.mul_one]
      rw [hFJinvF, smul_smul, mul_inv_cancel₀ (ne_of_gt (sq_pos_of_pos hR_tr_pos)), one_smul]
    · rintro ⟨k, hk, hHeq⟩
      let X : Matrix (Fin d) (Fin d) ℝ := Real.sqrt k • (symInvSqrt J hJ_pd * F * symInvSqrt J hJ_pd)
      have hX_pd : X.PosDef := (posDef_conj_same hF_pd hJIS_pd).smul (Real.sqrt_pos.mpr hk)
      have hXsq : X * X = S := by
        calc X * X
            = (Real.sqrt k * Real.sqrt k) •
                (symInvSqrt J hJ_pd * F * (symInvSqrt J hJ_pd * symInvSqrt J hJ_pd) *
                  F * symInvSqrt J hJ_pd) := by
                  simp only [X, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
          _ = k • (symInvSqrt J hJ_pd * (F * J⁻¹ * F) * symInvSqrt J hJ_pd) := by
                  rw [Real.mul_self_sqrt (le_of_lt hk), hJIS_sq]; simp only [Matrix.mul_assoc]
          _ = S := by
                  simp only [S, hHeq, Matrix.mul_smul, Matrix.smul_mul]
      have hRX : R = X := symSqrt_unique hR_pd.posSemidef hX_pd.posSemidef (hRR.trans hXsq.symm)
      have hX_tr : X.trace = Real.sqrt k := by
        calc X.trace
            = Real.sqrt k * (symInvSqrt J hJ_pd * F * symInvSqrt J hJ_pd).trace := by
                simp only [X, Matrix.trace_smul, smul_eq_mul]
          _ = Real.sqrt k * (symInvSqrt J hJ_pd * (symInvSqrt J hJ_pd * F)).trace := by
                rw [Matrix.trace_mul_comm]
          _ = Real.sqrt k * (J⁻¹ * F).trace := by
                rw [← Matrix.mul_assoc, hJIS_sq]
          _ = Real.sqrt k := by rw [htr1, mul_one]
      change F = (R.trace)⁻¹ • (symSqrt J hJ_pd * R * symSqrt J hJ_pd)
      rw [hRX, hX_tr]
      calc F = (symSqrt J hJ_pd * symInvSqrt J hJ_pd) * F *
                (symInvSqrt J hJ_pd * symSqrt J hJ_pd) := by
              rw [hS_IS, hIS_S, Matrix.one_mul, Matrix.mul_one]
        _ = (Real.sqrt k)⁻¹ • (Real.sqrt k •
              (symSqrt J hJ_pd * (symInvSqrt J hJ_pd * F * symInvSqrt J hJ_pd) *
                symSqrt J hJ_pd)) := by
              rw [smul_smul, inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr hk)), one_smul]
              simp only [Matrix.mul_assoc]
        _ = (Real.sqrt k)⁻¹ • (symSqrt J hJ_pd * X * symSqrt J hJ_pd) := by
              simp only [X, Matrix.mul_smul, Matrix.smul_mul]
  refine ⟨?_, hpart2⟩
  constructor
  · rintro ⟨H, hH, hmin⟩
    have hFeq := (hopt_iff H hH).mp hmin
    let S : Matrix (Fin d) (Fin d) ℝ := symInvSqrt J hJ_pd * H * symInvSqrt J hJ_pd
    have hS : S.PosDef := posDef_conj_same hH hJIS_pd
    let R : Matrix (Fin d) (Fin d) ℝ := symSqrt S hS
    obtain ⟨hR_tr_pos, _⟩ := trace_inv_minimization_lemma13 hd hS
    calc (J⁻¹ * F).trace
        = ((symInvSqrt J hJ_pd * symInvSqrt J hJ_pd) *
            ((R.trace)⁻¹ • (symSqrt J hJ_pd * R * symSqrt J hJ_pd))).trace := by
              rw [← hJIS_sq, ← hFeq]
      _ = (R.trace)⁻¹ *
            ((symInvSqrt J hJ_pd * (symInvSqrt J hJ_pd * symSqrt J hJ_pd) * R) *
              symSqrt J hJ_pd).trace := by
              simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_assoc]
      _ = (R.trace)⁻¹ *
            (symSqrt J hJ_pd * (symInvSqrt J hJ_pd * R)).trace := by
              rw [hIS_S, Matrix.mul_one, Matrix.trace_mul_comm]
      _ = (R.trace)⁻¹ * R.trace := by
              rw [← Matrix.mul_assoc, hS_IS, Matrix.one_mul]
      _ = 1 := inv_mul_cancel₀ (ne_of_gt hR_tr_pos)
  · intro htr1
    let H₀ : Matrix (Fin d) (Fin d) ℝ := F * J⁻¹ * F
    have hH₀_pd : H₀.PosDef := posDef_conj_same hJinv_pd hF_pd
    refine ⟨H₀, hH₀_pd, (hpart2 htr1 H₀ hH₀_pd).mpr ⟨1, by norm_num, by simp [H₀]⟩⟩

/-! ## Section 4: Pauli Tomography POVM, Theorem 3, & Confirmed Erratum `e001` -/

/-- The 6-outcome uniform Pauli tomography POVM `M^{(T)} = (1/3)(M^{(1)} ⊕ M^{(2)} ⊕ M^{(3)})`
(Section 1, Eqs. 3–4, pp. 1–2 of arXiv:1010.3813v2). -/
noncomputable def pauliTomographyPOVM : Fin 6 → Matrix (Fin 2) (Fin 2) ℂ
  | ⟨0, _⟩ => (1 / 6 : ℂ) • (1 + pauliMat 0)
  | ⟨1, _⟩ => (1 / 6 : ℂ) • (1 - pauliMat 0)
  | ⟨2, _⟩ => (1 / 6 : ℂ) • (1 + pauliMat 1)
  | ⟨3, _⟩ => (1 / 6 : ℂ) • (1 - pauliMat 1)
  | ⟨4, _⟩ => (1 / 6 : ℂ) • (1 + pauliMat 2)
  | ⟨5, _⟩ => (1 / 6 : ℂ) • (1 - pauliMat 2)

/-- The unique optimal weight `H_x^{(T)}` for Pauli tomography (Theorem 3, Eq. 12, p. 3 of
arXiv:1010.3813v2):
`(H_x^{(T)})_{μμ} = 1 / (1 - x_μ²)`, `(H_x^{(T)})_{μν} = -x_μ x_ν / ((1 - x_μ²)(1 - x_ν²))`
for `μ ≠ ν`. -/
noncomputable def tomographyOptimalWeight (x : QubitBloch) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun μ ν =>
    if μ = ν then 1 / (1 - x μ ^ 2)
    else -(x μ * x ν) / ((1 - x μ ^ 2) * (1 - x ν ^ 2))

/-- **Section 1, Eq. (2) (p. 2 of arXiv:1010.3813v2)**:
The log-likelihood stationarity equation `∂/∂x_μ [m_μ^+ log((1+x_μ)/6) + m_μ^- log((1-x_μ)/6)] = 0`
for `|x_μ| < 1` and `m_μ^+ + m_μ^- > 0` holds if and only if `x_μ = (m_μ^+ - m_μ^-) / (m_μ^+ + m_μ^-)`. -/
theorem pauliTomography_mle_stationary_eq2 {mPlus mMinus x : ℝ}
    (hm : 0 < mPlus + mMinus) (hx1 : -1 < x) (hx2 : x < 1) :
    mPlus / (1 + x) - mMinus / (1 - x) = 0 ↔ x = (mPlus - mMinus) / (mPlus + mMinus) := by
  have h1 : 1 + x ≠ 0 := by linarith
  have h2 : 1 - x ≠ 0 := by linarith
  have h3 : mPlus + mMinus ≠ 0 := ne_of_gt hm
  constructor
  · intro h
    have hmul : mPlus * (1 - x) - mMinus * (1 + x) = 0 := by
      have h0 := congrArg (fun t => t * ((1 + x) * (1 - x))) h
      field_simp [h1, h2] at h0
      linarith
    field_simp [h3]
    linarith
  · intro hx
    have h1' : 1 + x = 2 * mPlus / (mPlus + mMinus) := by rw [hx]; field_simp [h3]; ring
    have h2' : 1 - x = 2 * mMinus / (mPlus + mMinus) := by rw [hx]; field_simp [h3]; ring
    have hmP : mPlus ≠ 0 := by
      intro h0; rw [h0] at h1'; simp at h1'; exact h1 h1'
    have hmM : mMinus ≠ 0 := by
      intro h0; rw [h0] at h2'; simp at h2'; exact h2 h2'
    rw [h1', h2']
    field_simp [h3, hmP, hmM]
    ring

/-- **Section 1, Eqs. (3)–(4) (p. 2 of arXiv:1010.3813v2)**:
For every interior Bloch vector `x` (`r² < 1`), `pauliTomographyPOVM` is a valid 6-outcome POVM
whose Born outcome probabilities are `(1/6)(1 ± x_μ)`. -/
theorem pauliTomographyPOVM_valid (x : QubitBloch) (hx : blochNormSq x < 1) :
    IsValidPOVM (tauState x) pauliTomographyPOVM ∧
    (sldInner (tauState x) 1 (pauliTomographyPOVM 0) = (1 + x 0) / 6 ∧
     sldInner (tauState x) 1 (pauliTomographyPOVM 1) = (1 - x 0) / 6 ∧
     sldInner (tauState x) 1 (pauliTomographyPOVM 2) = (1 + x 1) / 6 ∧
     sldInner (tauState x) 1 (pauliTomographyPOVM 3) = (1 - x 1) / 6 ∧
     sldInner (tauState x) 1 (pauliTomographyPOVM 4) = (1 + x 2) / 6 ∧
     sldInner (tauState x) 1 (pauliTomographyPOVM 5) = (1 - x 2) / 6) := by
  have hx_lt : ∀ μ : Fin 3, |x μ| < 1 := by
    intro μ
    have hsq : x μ ^ 2 ≤ blochNormSq x := by
      unfold blochNormSq
      exact Finset.single_le_sum (fun i _ => sq_nonneg (x i)) (Finset.mem_univ μ)
    have hsq1 : x μ ^ 2 < 1 := lt_of_le_of_lt hsq hx
    rw [abs_lt]
    constructor <;> nlinarith
  have hpm_psd : ∀ (μ : Fin 3) (s : ℝ), s = 1 ∨ s = -1 →
      (1 + (s : ℂ) • pauliMat μ).PosSemidef := by
    intro μ s hs
    have h1 : (1 + (s : ℂ) • pauliMat μ) = (2 : ℂ) • tauState (WithLp.toLp 2 (fun k => if k = μ then s else 0)) := by
      ext r c
      fin_cases μ <;> fin_cases r <;> fin_cases c <;>
        simp [tauState, pauliMat] <;> ring
    have hτ_herm : (tauState (WithLp.toLp 2 (fun k => if k = μ then s else 0))).IsHermitian := by
      ext r c
      fin_cases μ <;> fin_cases r <;> fin_cases c <;>
        simp [tauState, pauliMat, Matrix.conjTranspose_apply] <;> ring
    have hτ_psd : (tauState (WithLp.toLp 2 (fun k => if k = μ then s else 0))).PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨hτ_herm, ?_⟩
      intro v
      have hquad : star v ⬝ᵥ (tauState (WithLp.toLp 2 (fun k => if k = μ then s else 0)) *ᵥ v) =
          (((1 / 2 : ℝ) * (Complex.normSq (v 0) + Complex.normSq (v 1) +
            s * (if μ = 0 then 2 * (star (v 0) * v 1).re
                 else if μ = 1 then 2 * (star (v 0) * v 1).im
                 else Complex.normSq (v 0) - Complex.normSq (v 1))) : ℝ) : ℂ) := by
        fin_cases μ <;>
          (apply Complex.ext <;>
            simp [dotProduct, Matrix.mulVec, tauState, pauliMat, Fin.sum_univ_two,
              Complex.normSq_apply] <;> ring)
      rw [hquad]
      have hre : 0 ≤ (1 / 2 : ℝ) * (Complex.normSq (v 0) + Complex.normSq (v 1) +
            s * (if μ = 0 then 2 * (star (v 0) * v 1).re
                 else if μ = 1 then 2 * (star (v 0) * v 1).im
                 else Complex.normSq (v 0) - Complex.normSq (v 1))) := by
        fin_cases μ
        · simp [Complex.normSq_apply]
          rcases hs with rfl | rfl <;>
            nlinarith [sq_nonneg ((v 0).re - (v 1).re), sq_nonneg ((v 0).im - (v 1).im),
              sq_nonneg ((v 0).re + (v 1).re), sq_nonneg ((v 0).im + (v 1).im)]
        · simp [Complex.normSq_apply]
          rcases hs with rfl | rfl <;>
            nlinarith [sq_nonneg ((v 0).re - (v 1).im), sq_nonneg ((v 0).im + (v 1).re),
              sq_nonneg ((v 0).re + (v 1).im), sq_nonneg ((v 0).im - (v 1).re)]
        · simp [Complex.normSq_apply]
          rcases hs with rfl | rfl <;>
            nlinarith [sq_nonneg (v 0).re, sq_nonneg (v 0).im, sq_nonneg (v 1).re, sq_nonneg (v 1).im]
      exact_mod_cast hre
    rw [h1]
    exact hτ_psd.smul (Complex.le_def.mpr ⟨by norm_num, by simp⟩)
  have hprobs :
      sldInner (tauState x) 1 (pauliTomographyPOVM 0) = (1 + x 0) / 6 ∧
      sldInner (tauState x) 1 (pauliTomographyPOVM 1) = (1 - x 0) / 6 ∧
      sldInner (tauState x) 1 (pauliTomographyPOVM 2) = (1 + x 1) / 6 ∧
      sldInner (tauState x) 1 (pauliTomographyPOVM 3) = (1 - x 1) / 6 ∧
      sldInner (tauState x) 1 (pauliTomographyPOVM 4) = (1 + x 2) / 6 ∧
      sldInner (tauState x) 1 (pauliTomographyPOVM 5) = (1 - x 2) / 6 := by
    have hcalc : ∀ (μ : Fin 3) (s : ℝ),
        sldInner (tauState x) 1 ((1 / 6 : ℂ) • (1 + (s : ℂ) • pauliMat μ)) = (1 + s * x μ) / 6 := by
      intro μ s
      rw [sldInner_one_eq_trace_re]
      fin_cases μ <;>
        (simp [tauState, pauliMat, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two,
          Fin.sum_univ_three]; ring)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [pauliTomographyPOVM] using hcalc 0 1
    · simpa [pauliTomographyPOVM, sub_eq_add_neg] using hcalc 0 (-1)
    · simpa [pauliTomographyPOVM] using hcalc 1 1
    · simpa [pauliTomographyPOVM, sub_eq_add_neg] using hcalc 1 (-1)
    · simpa [pauliTomographyPOVM] using hcalc 2 1
    · simpa [pauliTomographyPOVM, sub_eq_add_neg] using hcalc 2 (-1)
  have hsixth : (0 : ℂ) ≤ (1 / 6 : ℂ) := Complex.le_def.mpr ⟨by norm_num, by simp⟩
  have hvalid : IsValidPOVM (tauState x) pauliTomographyPOVM := by
    refine ⟨?_, ?_, ?_⟩
    · intro a
      fin_cases a
      · simpa [pauliTomographyPOVM] using (hpm_psd 0 1 (Or.inl rfl)).smul hsixth
      · simpa [pauliTomographyPOVM, sub_eq_add_neg] using (hpm_psd 0 (-1) (Or.inr rfl)).smul hsixth
      · simpa [pauliTomographyPOVM] using (hpm_psd 1 1 (Or.inl rfl)).smul hsixth
      · simpa [pauliTomographyPOVM, sub_eq_add_neg] using (hpm_psd 1 (-1) (Or.inr rfl)).smul hsixth
      · simpa [pauliTomographyPOVM] using (hpm_psd 2 1 (Or.inl rfl)).smul hsixth
      · simpa [pauliTomographyPOVM, sub_eq_add_neg] using (hpm_psd 2 (-1) (Or.inr rfl)).smul hsixth
    · ext r c
      fin_cases r <;> fin_cases c <;>
        simp [Fin.sum_univ_six, pauliTomographyPOVM, pauliMat] <;> norm_num
    · intro a
      fin_cases a <;> dsimp only
      · change 0 < sldInner (tauState x) 1 (pauliTomographyPOVM 0); rw [hprobs.1]; linarith [(abs_lt.mp (hx_lt 0)).1]
      · change 0 < sldInner (tauState x) 1 (pauliTomographyPOVM 1); rw [hprobs.2.1]; linarith [(abs_lt.mp (hx_lt 0)).2]
      · change 0 < sldInner (tauState x) 1 (pauliTomographyPOVM 2); rw [hprobs.2.2.1]; linarith [(abs_lt.mp (hx_lt 1)).1]
      · change 0 < sldInner (tauState x) 1 (pauliTomographyPOVM 3); rw [hprobs.2.2.2.1]; linarith [(abs_lt.mp (hx_lt 1)).2]
      · change 0 < sldInner (tauState x) 1 (pauliTomographyPOVM 4); rw [hprobs.2.2.2.2.1]; linarith [(abs_lt.mp (hx_lt 2)).1]
      · change 0 < sldInner (tauState x) 1 (pauliTomographyPOVM 5); rw [hprobs.2.2.2.2.2]; linarith [(abs_lt.mp (hx_lt 2)).2]
  exact ⟨hvalid, hprobs⟩

/-- **Section 2, Eq. (16) (p. 5 of arXiv:1010.3813v2)**:
The classical Fisher information matrix `g_x(M^{(T)})` of the 6-outcome Pauli tomography POVM
equals both `pauliFisher x` (from `Yamagata11.PauliFisher`) and `diag(1/(3(1 - x_μ²)))`, is
positive definite, and saturates the Gill–Massar trace bound `Tr(J_x⁻¹ g_x(M^{(T)})) = 1`. -/
theorem pauliTomography_fisher_eq16 (x : QubitBloch) (hx : blochNormSq x < 1) :
    classicalFisherFromSLD (tauState x) (sldOp x) pauliTomographyPOVM = pauliFisher x ∧
    classicalFisherFromSLD (tauState x) (sldOp x) pauliTomographyPOVM =
      Matrix.diagonal (fun μ : Fin 3 => 1 / (3 * (1 - x μ ^ 2))) ∧
    (classicalFisherFromSLD (tauState x) (sldOp x) pauliTomographyPOVM).PosDef ∧
    ((sldFisher x)⁻¹ * classicalFisherFromSLD (tauState x) (sldOp x) pauliTomographyPOVM).trace = 1 := by
  have hx_lt : ∀ μ : Fin 3, |x μ| < 1 := by
    intro μ
    have hsq : x μ ^ 2 ≤ blochNormSq x := by
      unfold blochNormSq
      exact Finset.single_le_sum (fun i _ => sq_nonneg (x i)) (Finset.mem_univ μ)
    have hsq1 : x μ ^ 2 < 1 := lt_of_le_of_lt hsq hx
    rw [abs_lt]; constructor <;> nlinarith
  have h1x : ∀ μ : Fin 3, 1 - x μ ^ 2 > 0 := fun μ => by
    have := hx_lt μ; rw [abs_lt] at this; nlinarith
  have hsld_inner : ∀ (μ ν : Fin 3) (s : ℝ),
      sldInner (tauState x) (sldOp x μ) ((1 / 6 : ℂ) • (1 + (s : ℂ) • pauliMat ν)) =
        if μ = ν then s / 6 else 0 := by
    intro μ ν s
    have h1 : sldInner (tauState x) (sldOp x μ) ((1 / 6 : ℂ) • (1 + (s : ℂ) • pauliMat ν)) =
        (((1 / 2 : ℂ) * (pauliMat μ * ((1 / 6 : ℂ) • (1 + (s : ℂ) • pauliMat ν))).trace).re) := by
      have hlem4 := (sld_formula_lemma4 x hx).2.2.2.2 μ
      have hL_herm : (sldOp x μ).IsHermitian := hlem4.1
      have hL := hlem4.2.2
      have hcomm :
          (tauState x * ((sldOp x μ)ᴴ * ((1 / 6 : ℂ) • (1 + (s : ℂ) • pauliMat ν)) +
            ((1 / 6 : ℂ) • (1 + (s : ℂ) • pauliMat ν)) * (sldOp x μ)ᴴ)).trace =
          ((tauState x * sldOp x μ + sldOp x μ * tauState x) *
            ((1 / 6 : ℂ) • (1 + (s : ℂ) • pauliMat ν))).trace := by
        rw [hL_herm.eq, Matrix.mul_add, Matrix.trace_add, Matrix.add_mul, Matrix.trace_add]
        congr 1
        · simp only [Matrix.mul_assoc]
        · calc (tauState x * (((1 / 6 : ℂ) • (1 + (s : ℂ) • pauliMat ν)) * sldOp x μ)).trace
              = (sldOp x μ * (tauState x * ((1 / 6 : ℂ) • (1 + (s : ℂ) • pauliMat ν)))).trace := by
                  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
            _ = (sldOp x μ * tauState x * ((1 / 6 : ℂ) • (1 + (s : ℂ) • pauliMat ν))).trace := by
                  simp only [Matrix.mul_assoc]
      have hanti : tauState x * sldOp x μ + sldOp x μ * tauState x = pauliMat μ := by
        have := congrArg (fun M => (2 : ℂ) • M) hL
        rw [smul_smul, smul_smul] at this
        norm_num at this
        simpa [add_comm] using this
      simp only [sldInner, hcomm, hanti]
    rw [h1, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul,
      Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul]
    have htr0 : (pauliMat μ).trace = 0 := by
      fin_cases μ <;> simp [pauliMat, Matrix.trace, Fin.sum_univ_two]
    have htr2 : (pauliMat μ * pauliMat ν).trace = if μ = ν then 2 else 0 := by
      fin_cases μ <;> fin_cases ν <;> simp [pauliMat, Matrix.trace, Fin.sum_univ_two] <;> norm_num
    rw [htr0, zero_add, htr2, smul_eq_mul, smul_eq_mul]
    by_cases hμν : μ = ν
    · subst hμν
      simp only [↓reduceIte]
      have hc : (1 / 2 : ℂ) * ((1 / 6 : ℂ) * ((s : ℂ) * 2)) = (((s / 6 : ℝ)) : ℂ) := by
        push_cast; ring
      rw [hc, Complex.ofReal_re]
    · simp [hμν]
  obtain ⟨_, hprobs⟩ := pauliTomographyPOVM_valid x hx
  have hdiag : classicalFisherFromSLD (tauState x) (sldOp x) pauliTomographyPOVM =
      Matrix.diagonal (fun μ : Fin 3 => 1 / (3 * (1 - x μ ^ 2))) := by
    have hs0 : ∀ μ : Fin 3, sldInner (tauState x) (sldOp x μ) (pauliTomographyPOVM 0) = if μ = 0 then 1 / 6 else 0 :=
      fun μ => by simpa [pauliTomographyPOVM] using hsld_inner μ 0 1
    have hs1 : ∀ μ : Fin 3, sldInner (tauState x) (sldOp x μ) (pauliTomographyPOVM 1) = if μ = 0 then -1 / 6 else 0 :=
      fun μ => by simpa [pauliTomographyPOVM, sub_eq_add_neg] using hsld_inner μ 0 (-1)
    have hs2 : ∀ μ : Fin 3, sldInner (tauState x) (sldOp x μ) (pauliTomographyPOVM 2) = if μ = 1 then 1 / 6 else 0 :=
      fun μ => by simpa [pauliTomographyPOVM] using hsld_inner μ 1 1
    have hs3 : ∀ μ : Fin 3, sldInner (tauState x) (sldOp x μ) (pauliTomographyPOVM 3) = if μ = 1 then -1 / 6 else 0 :=
      fun μ => by simpa [pauliTomographyPOVM, sub_eq_add_neg] using hsld_inner μ 1 (-1)
    have hs4 : ∀ μ : Fin 3, sldInner (tauState x) (sldOp x μ) (pauliTomographyPOVM 4) = if μ = 2 then 1 / 6 else 0 :=
      fun μ => by simpa [pauliTomographyPOVM] using hsld_inner μ 2 1
    have hs5 : ∀ μ : Fin 3, sldInner (tauState x) (sldOp x μ) (pauliTomographyPOVM 5) = if μ = 2 then -1 / 6 else 0 :=
      fun μ => by simpa [pauliTomographyPOVM, sub_eq_add_neg] using hsld_inner μ 2 (-1)
    have hp0_ne : 1 + x 0 ≠ 0 := by linarith [(abs_lt.mp (hx_lt 0)).1]
    have hm0_ne : 1 - x 0 ≠ 0 := by linarith [(abs_lt.mp (hx_lt 0)).2]
    have hp1_ne : 1 + x 1 ≠ 0 := by linarith [(abs_lt.mp (hx_lt 1)).1]
    have hm1_ne : 1 - x 1 ≠ 0 := by linarith [(abs_lt.mp (hx_lt 1)).2]
    have hp2_ne : 1 + x 2 ≠ 0 := by linarith [(abs_lt.mp (hx_lt 2)).1]
    have hm2_ne : 1 - x 2 ≠ 0 := by linarith [(abs_lt.mp (hx_lt 2)).2]
    ext μ ν
    fin_cases μ <;> fin_cases ν <;>
      simp [classicalFisherFromSLD, Fin.sum_univ_six, hs0, hs1, hs2, hs3, hs4, hs5,
        hprobs.1, hprobs.2.1, hprobs.2.2.1, hprobs.2.2.2.1, hprobs.2.2.2.2.1, hprobs.2.2.2.2.2]
    · field_simp [hp0_ne, hm0_ne, ne_of_gt (h1x 0)]; ring
    · field_simp [hp1_ne, hm1_ne, ne_of_gt (h1x 1)]; ring
    · field_simp [hp2_ne, hm2_ne, ne_of_gt (h1x 2)]; ring
  have hpf : pauliFisher x = Matrix.diagonal (fun μ : Fin 3 => 1 / (3 * (1 - x μ ^ 2))) :=
    pauliFisher_diagonal x hx_lt
  have hpd : (Matrix.diagonal (fun μ : Fin 3 => 1 / (3 * (1 - x μ ^ 2)))).PosDef :=
    Matrix.PosDef.diagonal fun μ => by positivity [h1x μ]
  have htr : ((sldFisher x)⁻¹ * Matrix.diagonal (fun μ : Fin 3 => 1 / (3 * (1 - x μ ^ 2)))).trace = 1 := by
    rw [(sld_fisher_matrix_lemma5 x hx).2.2.2.2]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, sldFisherInv, Matrix.of_apply,
      Fin.sum_univ_three, ↓reduceIte]
    have h0 := ne_of_gt (h1x 0)
    have h1 := ne_of_gt (h1x 1)
    have h2 := ne_of_gt (h1x 2)
    field_simp [h0, h1, h2]
    ring
  refine ⟨hdiag.trans hpf.symm, hdiag, ?_, ?_⟩
  · rwa [hdiag]
  · rwa [hdiag]

/-- **Confirmed Erratum `e001` (Proof of Theorem 3, p. 6 of arXiv:1010.3813v2)**:
In the printed proof of Theorem 3 (p. 6, lines 390 and 401), substituting
`g_x(M^{(T)}) = (1/3) diag(1/(1 - x_μ²))` into `k g_x(M^{(T)}) J_x⁻¹ g_x(M^{(T)})`
produces `(k / 9) • H_x^{(T)}`, **not** `9 k H_x^{(T)}` as printed.
(Because `k > 0` is an arbitrary positive proportionality constant, Theorem 3 itself remains
completely true up to rescaling `k' = k / 9`.) -/
theorem pauliTomography_weight_factor_erratum (x : QubitBloch) (hx : blochNormSq x < 1) (k : ℝ) :
    k • (pauliFisher x * (sldFisher x)⁻¹ * pauliFisher x) =
      (k / 9) • tomographyOptimalWeight x ∧
    (k ≠ 0 →
      k • (pauliFisher x * (sldFisher x)⁻¹ * pauliFisher x) ≠
        (9 * k) • tomographyOptimalWeight x) := by
  obtain ⟨hpf, hdiag, _, _⟩ := pauliTomography_fisher_eq16 x hx
  have h1x : ∀ μ : Fin 3, 1 - x μ ^ 2 ≠ 0 := by
    intro μ
    have hsq : x μ ^ 2 ≤ blochNormSq x := by
      unfold blochNormSq
      exact Finset.single_le_sum (fun i _ => sq_nonneg (x i)) (Finset.mem_univ μ)
    linarith
  have hmain : k • (pauliFisher x * (sldFisher x)⁻¹ * pauliFisher x) =
      (k / 9) • tomographyOptimalWeight x := by
    rw [← hpf, hdiag, (sld_fisher_matrix_lemma5 x hx).2.2.2.2]
    ext μ ν
    fin_cases μ <;> fin_cases ν <;>
      (simp [tomographyOptimalWeight, sldFisherInv, Matrix.diagonal_mul, Matrix.mul_diagonal,
        Matrix.smul_apply, Matrix.of_apply, smul_eq_mul];
       field_simp [h1x 0, h1x 1, h1x 2]; ring)
  refine ⟨hmain, ?_⟩
  intro hk heq
  rw [hmain] at heq
  have h00 := congrFun (congrFun heq 0) 0
  simp only [Matrix.smul_apply, tomographyOptimalWeight, Matrix.of_apply, ↓reduceIte,
    smul_eq_mul] at h00
  have hinv_ne : (1 / (1 - x 0 ^ 2) : ℝ) ≠ 0 := one_div_ne_zero (h1x 0)
  have hscale : k / 9 = 9 * k := mul_right_cancel₀ hinv_ne h00
  exact hk (by linarith)

/-- **Theorem 3 (Section 1, Eq. 12 & Section 2, pp. 3–6 of arXiv:1010.3813v2)**:
For every interior qubit state `τ_x` (`‖x‖² < 1`) and every positive definite weight matrix `H`,
Pauli tomography `M^{(T)}` minimizes the weighted asymptotic risk `Tr(H g_x(M)⁻¹)` over all
valid finite qubit POVMs `M` (with `g_x(M).PosDef`) if and only if `H = c • H_x^{(T)}` for some
`c > 0`. -/
theorem tomography_optimal_weight_theorem3 (x : QubitBloch) (hx : blochNormSq x < 1)
    (H : Matrix (Fin 3) (Fin 3) ℝ) (hH : H.PosDef) :
    (∀ (s : ℕ) (M : Fin s → Matrix (Fin 2) (Fin 2) ℂ),
        IsValidPOVM (tauState x) M →
        (classicalFisherFromSLD (tauState x) (sldOp x) M).PosDef →
        (H * (classicalFisherFromSLD (tauState x) (sldOp x) pauliTomographyPOVM)⁻¹).trace ≤
          (H * (classicalFisherFromSLD (tauState x) (sldOp x) M)⁻¹).trace) ↔
      ∃ c : ℝ, 0 < c ∧ H = c • tomographyOptimalWeight x := by
  obtain ⟨_, hτ_tr, _, hτ_pd, hsld4⟩ := sld_formula_lemma4 x hx
  have hL_herm : ∀ μ : Fin 3, (sldOp x μ).IsHermitian := fun μ => (hsld4 μ).1
  have hL_tr : ∀ μ : Fin 3, sldInner (tauState x) (sldOp x μ) 1 = 0 := by
    intro μ
    have hL := (hsld4 μ).2.2
    have htr_anti : (tauState x * sldOp x μ + sldOp x μ * tauState x).trace = 0 := by
      have h1 : tauState x * sldOp x μ + sldOp x μ * tauState x = pauliMat μ := by
        have := congrArg (fun M => (2 : ℂ) • M) hL
        rw [smul_smul, smul_smul] at this; norm_num at this
        simpa [add_comm] using this
      rw [h1]; fin_cases μ <;> simp [pauliMat, Matrix.trace, Fin.sum_univ_two]
    simp only [sldInner, Matrix.mul_one, Matrix.one_mul, (hL_herm μ).eq]
    have h2 : (tauState x * (sldOp x μ + sldOp x μ)).trace =
        (tauState x * sldOp x μ + sldOp x μ * tauState x).trace := by
      rw [Matrix.mul_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_mul_comm (tauState x)]
    rw [h2, htr_anti, mul_zero, Complex.zero_re]
  obtain ⟨hentry, hJ_pd, _, _, _⟩ := sld_fisher_matrix_lemma5 x hx
  have hJ_eq : ∀ μ ν : Fin 3, sldFisher x μ ν = sldInner (tauState x) (sldOp x μ) (sldOp x ν) := by
    intro μ ν
    rw [← hentry μ ν]
    have hL := (hsld4 μ).2.2
    have hanti : tauState x * sldOp x μ + sldOp x μ * tauState x = pauliMat μ := by
      have := congrArg (fun M => (2 : ℂ) • M) hL
      rw [smul_smul, smul_smul] at this; norm_num at this
      simpa [add_comm] using this
    have hcomm :
        (tauState x * ((sldOp x μ)ᴴ * sldOp x ν + sldOp x ν * (sldOp x μ)ᴴ)).trace =
        (pauliMat μ * sldOp x ν).trace := by
      rw [(hL_herm μ).eq, ← hanti, Matrix.mul_add, Matrix.trace_add, Matrix.add_mul, Matrix.trace_add]
      congr 1
      · simp only [Matrix.mul_assoc]
      · calc (tauState x * (sldOp x ν * sldOp x μ)).trace
            = (sldOp x μ * (tauState x * sldOp x ν)).trace := by
                rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
          _ = (sldOp x μ * tauState x * sldOp x ν).trace := by simp only [Matrix.mul_assoc]
    simp only [sldInner, hcomm]
  obtain ⟨hM₀_valid, _⟩ := pauliTomographyPOVM_valid x hx
  obtain ⟨hpf, _, hF_pd, htr1⟩ := pauliTomography_fisher_eq16 x hx
  have hlem6 := (optimal_weight_characterization_lemma6 (by norm_num : 0 < 3)
    hτ_pd hτ_tr (sldOp x) hL_herm hL_tr (sldFisher x) hJ_eq hJ_pd
    pauliTomographyPOVM hM₀_valid hF_pd).2 htr1 H hH
  rw [hlem6, hpf]
  constructor
  · rintro ⟨k, hk, hHeq⟩
    refine ⟨k / 9, by positivity, ?_⟩
    rw [hHeq, (pauliTomography_weight_factor_erratum x hx k).1]
  · rintro ⟨c, hc, hHeq⟩
    refine ⟨9 * c, by positivity, ?_⟩
    rw [(pauliTomography_weight_factor_erratum x hx (9 * c)).1]
    have h9 : 9 * c / 9 = c := by ring
    rw [h9, hHeq]

/-- **Non-rotational invariance of `H_x^{(T)}` (Section 1, p. 4 & Section 3, p. 6 of arXiv:1010.3813v2)**:
There exist an interior Bloch vector `x` and a rotation `U ∈ SO(3)` such that
`Uᵀ H_{Ux}^{(T)} U ≠ H_x^{(T)}`. -/
theorem tomographyOptimalWeight_not_rot_invariant :
    ∃ (x : QubitBloch) (U : Matrix (Fin 3) (Fin 3) ℝ),
      blochNormSq x < 1 ∧
      Uᵀ * U = 1 ∧ U.det = 1 ∧
      Uᵀ * tomographyOptimalWeight (WithLp.toLp 2 (U *ᵥ x.ofLp)) * U ≠
        tomographyOptimalWeight x := by
  let x : QubitBloch := WithLp.toLp 2 ![1 / 2, 0, 0]
  let c : ℝ := 3 / 5
  let s : ℝ := 4 / 5
  let U : Matrix (Fin 3) (Fin 3) ℝ := !![c, -s, 0; s, c, 0; 0, 0, 1]
  refine ⟨x, U, ?_, ?_, ?_, ?_⟩
  · unfold blochNormSq
    simp [x, Fin.sum_univ_three]
    norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, c, s, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] <;> norm_num
  · simp [U, c, s, Matrix.det_fin_three]; norm_num
  · intro heq
    have h00 := congrFun (congrFun heq 0) 0
    simp only [U, x, c, s, tomographyOptimalWeight, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h00
    norm_num at h00

/-! ## Section 5: Section 3 & Appendix B — Rotationally Symmetric Weights (Eqs. 17–21, 29–32) -/

/-- Rotationally symmetric weight matrix `H_x^{(f,g)} = f I + ((g - f) / r²) |x⟩⟨x|`
(Section 3, Eq. 17 & Appendix B, Eq. 29 of arXiv:1010.3813v2). -/
noncomputable def rotSymWeight (f g : ℝ) (x : QubitBloch) : Matrix (Fin 3) (Fin 3) ℝ :=
  f • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
    ((g - f) / blochNormSq x) • Matrix.of (fun i j => x i * x j)

/-- Directional anisotropy parameter `t(x) = 1 - (x_1^4 + x_2^4 + x_3^4) / r^4`
(Section 3, p. 7 of arXiv:1010.3813v2). -/
noncomputable def rotSymAnisotropy (x : QubitBloch) : ℝ :=
  1 - (x 0 ^ 4 + x 1 ^ 4 + x 2 ^ 4) / (blochNormSq x) ^ 2

/-- **Section 3 (p. 7 of arXiv:1010.3813v2)**:
For every nonzero Bloch vector `x`, `0 ≤ t(x) ≤ 2/3`, with `t(x) = 0` iff `x` lies on a
coordinate axis and `t(x) = 2/3` iff `|x_1| = |x_2| = |x_3|` (i.e. parallel to `(±1, ±1, ±1)`). -/
theorem rotSymAnisotropy_bounds (x : QubitBloch) (hx0 : 0 < blochNormSq x) :
    0 ≤ rotSymAnisotropy x ∧
    rotSymAnisotropy x ≤ 2 / 3 ∧
    (rotSymAnisotropy x = 0 ↔
      (x 0 = 0 ∧ x 1 = 0) ∨ (x 0 = 0 ∧ x 2 = 0) ∨ (x 1 = 0 ∧ x 2 = 0)) ∧
    (rotSymAnisotropy x = 2 / 3 ↔ x 0 ^ 2 = x 1 ^ 2 ∧ x 1 ^ 2 = x 2 ^ 2) := by
  have hr_eq : blochNormSq x = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    unfold blochNormSq; rw [Fin.sum_univ_three]
  have hr2_pos : 0 < (blochNormSq x) ^ 2 := sq_pos_of_pos hx0
  have hr2_ne : (blochNormSq x) ^ 2 ≠ 0 := ne_of_gt hr2_pos
  have hnum0 : rotSymAnisotropy x =
      2 * (x 0 ^ 2 * x 1 ^ 2 + x 0 ^ 2 * x 2 ^ 2 + x 1 ^ 2 * x 2 ^ 2) / (blochNormSq x) ^ 2 := by
    unfold rotSymAnisotropy
    field_simp [hr2_ne]
    rw [hr_eq]; ring
  have hnum23 : 2 / 3 - rotSymAnisotropy x =
      ((x 0 ^ 2 - x 1 ^ 2) ^ 2 + (x 1 ^ 2 - x 2 ^ 2) ^ 2 + (x 2 ^ 2 - x 0 ^ 2) ^ 2) /
        (3 * (blochNormSq x) ^ 2) := by
    unfold rotSymAnisotropy
    field_simp [hr2_ne]
    rw [hr_eq]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hnum0]
    exact div_nonneg (by positivity) (le_of_lt hr2_pos)
  · have hnonneg : 0 ≤ 2 / 3 - rotSymAnisotropy x := by
      rw [hnum23]
      exact div_nonneg (by positivity) (by positivity)
    linarith
  · rw [hnum0, div_eq_zero_iff]
    simp only [hr2_ne, or_false]
    constructor
    · intro h
      have hsum : x 0 ^ 2 * x 1 ^ 2 + x 0 ^ 2 * x 2 ^ 2 + x 1 ^ 2 * x 2 ^ 2 = 0 := by linarith
      have h01 : x 0 ^ 2 * x 1 ^ 2 = 0 := by nlinarith [sq_nonneg (x 0 * x 2), sq_nonneg (x 1 * x 2)]
      have h02 : x 0 ^ 2 * x 2 ^ 2 = 0 := by nlinarith [sq_nonneg (x 0 * x 1), sq_nonneg (x 1 * x 2)]
      have h12 : x 1 ^ 2 * x 2 ^ 2 = 0 := by nlinarith [sq_nonneg (x 0 * x 1), sq_nonneg (x 0 * x 2)]
      rcases mul_eq_zero.mp h01 with h0 | h1
      · have hx0' : x 0 = 0 := sq_eq_zero_iff.mp h0
        rcases mul_eq_zero.mp h12 with h1' | h2'
        · exact Or.inl ⟨hx0', sq_eq_zero_iff.mp h1'⟩
        · exact Or.inr (Or.inl ⟨hx0', sq_eq_zero_iff.mp h2'⟩)
      · have hx1' : x 1 = 0 := sq_eq_zero_iff.mp h1
        rcases mul_eq_zero.mp h02 with h0' | h2'
        · exact Or.inl ⟨sq_eq_zero_iff.mp h0', hx1'⟩
        · exact Or.inr (Or.inr ⟨hx1', sq_eq_zero_iff.mp h2'⟩)
    · rintro (⟨h0, h1⟩ | ⟨h0, h2⟩ | ⟨h1, h2⟩)
      · simp [h0, h1]
      · simp [h0, h2]
      · simp [h1, h2]
  · constructor
    · intro h
      have h0 : 2 / 3 - rotSymAnisotropy x = 0 := by linarith
      rw [hnum23, div_eq_zero_iff] at h0
      have hden : 3 * (blochNormSq x) ^ 2 ≠ 0 := by positivity
      simp only [hden, or_false] at h0
      have h1 : (x 0 ^ 2 - x 1 ^ 2) ^ 2 = 0 := by
        nlinarith [sq_nonneg (x 1 ^ 2 - x 2 ^ 2), sq_nonneg (x 2 ^ 2 - x 0 ^ 2)]
      have h2 : (x 1 ^ 2 - x 2 ^ 2) ^ 2 = 0 := by
        nlinarith [sq_nonneg (x 0 ^ 2 - x 1 ^ 2), sq_nonneg (x 2 ^ 2 - x 0 ^ 2)]
      exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp h1), sub_eq_zero.mp (sq_eq_zero_iff.mp h2)⟩
    · rintro ⟨h1, h2⟩
      have h0 : 2 / 3 - rotSymAnisotropy x = 0 := by
        rw [hnum23, h1, h2]; ring
      linarith

/-- **Appendix B (Eqs. 29–32, p. 13 of arXiv:1010.3813v2)**:
1. Every `H_x^{(f,g)} = f(r) I + ((g(r) - f(r)) / r²) |x⟩⟨x|` with `f(r), g(r) > 0` is positive
   definite and `SO(3)`-covariant: `Uᵀ H_{Ux}^{(f,g)} U = H_x^{(f,g)}` for all `U ∈ SO(3)`.
2. Conversely, any symmetric weight field `H : QubitBloch → M_3(ℝ)` satisfying
   `Uᵀ H_{Ux} U = H_x` for all `U ∈ SO(3)` and `x ≠ 0` has the exact representation Eq. (29)
   with scalar radial functions `f(r) = (H_{(0,0,r)})_{11}` and `g(r) = (H_{(0,0,r)})_{33}`,
   and `H_x.PosDef` implies `f(r) > 0` and `g(r) > 0`. -/
theorem rotSymWeight_characterization_appendixB :
    (∀ (f g : ℝ → ℝ) (x : QubitBloch),
        0 < blochNormSq x →
        0 < f (Real.sqrt (blochNormSq x)) →
        0 < g (Real.sqrt (blochNormSq x)) →
        (rotSymWeight (f (Real.sqrt (blochNormSq x))) (g (Real.sqrt (blochNormSq x))) x).PosDef ∧
        ∀ U : Matrix (Fin 3) (Fin 3) ℝ, Uᵀ * U = 1 →
          let Ux : QubitBloch := WithLp.toLp 2 (U *ᵥ x.ofLp)
          blochNormSq Ux = blochNormSq x ∧
          Uᵀ * rotSymWeight (f (Real.sqrt (blochNormSq Ux))) (g (Real.sqrt (blochNormSq Ux))) Ux * U =
            rotSymWeight (f (Real.sqrt (blochNormSq x))) (g (Real.sqrt (blochNormSq x))) x) ∧
    (∀ (H : QubitBloch → Matrix (Fin 3) (Fin 3) ℝ),
        (∀ x, (H x).IsHermitian) →
        (∀ U : Matrix (Fin 3) (Fin 3) ℝ, Uᵀ * U = 1 → U.det = 1 →
          ∀ x : QubitBloch, 0 < blochNormSq x →
            Uᵀ * H (WithLp.toLp 2 (U *ᵥ x.ofLp)) * U = H x) →
        let f : ℝ → ℝ := fun r => H (WithLp.toLp 2 ![0, 0, r]) 0 0
        let g : ℝ → ℝ := fun r => H (WithLp.toLp 2 ![0, 0, r]) 2 2
        ∀ x : QubitBloch, 0 < blochNormSq x →
          H x = rotSymWeight (f (Real.sqrt (blochNormSq x))) (g (Real.sqrt (blochNormSq x))) x ∧
          ((H x).PosDef →
            0 < f (Real.sqrt (blochNormSq x)) ∧ 0 < g (Real.sqrt (blochNormSq x)))) := by
  constructor
  · intro f g x hx0 hf hg
    have hr2_ne : blochNormSq x ≠ 0 := ne_of_gt hx0
    have hpd : (rotSymWeight (f (Real.sqrt (blochNormSq x))) (g (Real.sqrt (blochNormSq x))) x).PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨by ext i j; simp [rotSymWeight, Matrix.conjTranspose_apply, Matrix.one_apply, mul_comm, eq_comm], ?_⟩
      intro v hv
      have hv_pos : 0 < ∑ i : Fin 3, v i ^ 2 := by
        have hex : ∃ i : Fin 3, v i ≠ 0 := by
          by_contra hall; push Not at hall; exact hv (funext hall)
        obtain ⟨i₀, hi₀⟩ := hex
        calc (0 : ℝ) < v i₀ ^ 2 := sq_pos_of_ne_zero hi₀
          _ ≤ ∑ i : Fin 3, v i ^ 2 :=
            Finset.single_le_sum (fun i _ => sq_nonneg (v i)) (Finset.mem_univ i₀)
      have hquad :
          star v ⬝ᵥ (rotSymWeight (f (Real.sqrt (blochNormSq x))) (g (Real.sqrt (blochNormSq x))) x *ᵥ v) =
            f (Real.sqrt (blochNormSq x)) *
              ((∑ i : Fin 3, v i ^ 2) - (∑ i : Fin 3, x i * v i) ^ 2 / blochNormSq x) +
            g (Real.sqrt (blochNormSq x)) * ((∑ i : Fin 3, x i * v i) ^ 2 / blochNormSq x) := by
        simp only [dotProduct, Matrix.mulVec, rotSymWeight, Matrix.add_apply, Matrix.smul_apply,
          Matrix.one_apply, Matrix.of_apply, Pi.star_apply, star_trivial, smul_eq_mul,
          Fin.sum_univ_three, ↓reduceIte, Fin.reduceEq]
        field_simp [hr2_ne]
        ring
      have hcs : (∑ i : Fin 3, x i * v i) ^ 2 ≤ blochNormSq x * ∑ i : Fin 3, v i ^ 2 := by
        unfold blochNormSq
        simp only [Fin.sum_univ_three]
        nlinarith [sq_nonneg (x 0 * v 1 - x 1 * v 0), sq_nonneg (x 0 * v 2 - x 2 * v 0),
          sq_nonneg (x 1 * v 2 - x 2 * v 1)]
      have hperp_nn : 0 ≤ (∑ i : Fin 3, v i ^ 2) - (∑ i : Fin 3, x i * v i) ^ 2 / blochNormSq x := by
        rw [sub_nonneg, div_le_iff₀ hx0]; linarith
      have hpar_nn : 0 ≤ (∑ i : Fin 3, x i * v i) ^ 2 / blochNormSq x :=
        div_nonneg (sq_nonneg _) (le_of_lt hx0)
      have hmin : 0 < min (f (Real.sqrt (blochNormSq x))) (g (Real.sqrt (blochNormSq x))) :=
        lt_min hf hg
      rw [hquad]
      nlinarith [min_le_left (f (Real.sqrt (blochNormSq x))) (g (Real.sqrt (blochNormSq x))),
        min_le_right (f (Real.sqrt (blochNormSq x))) (g (Real.sqrt (blochNormSq x)))]
    refine ⟨hpd, ?_⟩
    intro U hU'U Ux
    have hnorm : blochNormSq Ux = blochNormSq x := by
      have hdot : (U *ᵥ x.ofLp) ⬝ᵥ (U *ᵥ x.ofLp) = x.ofLp ⬝ᵥ x.ofLp := by
        calc (U *ᵥ x.ofLp) ⬝ᵥ (U *ᵥ x.ofLp)
            = (x.ofLp ᵥ* Uᵀ) ⬝ᵥ (U *ᵥ x.ofLp) := by rw [Matrix.vecMul_transpose]
          _ = x.ofLp ⬝ᵥ (Uᵀ *ᵥ (U *ᵥ x.ofLp)) := (Matrix.dotProduct_mulVec _ _ _).symm
          _ = x.ofLp ⬝ᵥ ((Uᵀ * U) *ᵥ x.ofLp) := by rw [Matrix.mulVec_mulVec]
          _ = x.ofLp ⬝ᵥ x.ofLp := by rw [hU'U, Matrix.one_mulVec]
      simpa [blochNormSq, Ux, dotProduct, sq] using hdot
    refine ⟨hnorm, ?_⟩
    have hproj : Uᵀ * Matrix.of (fun i j => Ux i * Ux j) * U = Matrix.of (fun i j => x i * x j) := by
      ext i j
      have hl : ∀ a : Fin 3, ∑ b : Fin 3, U b a * Ux b = x a := by
        intro a
        have h := congrFun (by rw [Matrix.mulVec_mulVec, hU'U, Matrix.one_mulVec] :
          Uᵀ *ᵥ (U *ᵥ x.ofLp) = x.ofLp) a
        simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Ux] using h
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
      calc ∑ k : Fin 3, (∑ l : Fin 3, U l i * (Ux l * Ux k)) * U k j
          = (∑ l : Fin 3, U l i * Ux l) * (∑ k : Fin 3, U k j * Ux k) := by
              simp_rw [Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring
        _ = x i * x j := by rw [hl i, hl j]
    simp only [rotSymWeight, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hU'U, hproj, hnorm]
  · intro H hH_herm hH_cov f g x hx0
    let r : ℝ := Real.sqrt (blochNormSq x)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hx0
    have hr_sq : r ^ 2 = blochNormSq x := Real.sq_sqrt (le_of_lt hx0)
    have hr_ne : r ≠ 0 := ne_of_gt hr_pos
    let z : QubitBloch := WithLp.toLp 2 ![0, 0, r]
    have hz_norm : blochNormSq z = blochNormSq x := by
      have hz0 : blochNormSq z = r ^ 2 := by
        unfold blochNormSq; simp [z, Fin.sum_univ_three]
      rw [hz0, hr_sq]
    have hz_pos : 0 < blochNormSq z := by rwa [hz_norm]
    have hHz_diag : H z = Matrix.diagonal ![f r, f r, g r] := by
      let V1 : Matrix (Fin 3) (Fin 3) ℝ := !![0, -1, 0; 1, 0, 0; 0, 0, 1]
      let V2 : Matrix (Fin 3) (Fin 3) ℝ := !![-1, 0, 0; 0, -1, 0; 0, 0, 1]
      have hV1_orth : V1ᵀ * V1 = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [V1, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
      have hV1_det : V1.det = 1 := by simp [V1, Matrix.det_fin_three]
      have hV1_fix : WithLp.toLp 2 (V1 *ᵥ z.ofLp) = z := by
        ext i; fin_cases i <;> simp [V1, z, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      have hV2_orth : V2ᵀ * V2 = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [V2, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
      have hV2_det : V2.det = 1 := by simp [V2, Matrix.det_fin_three]
      have hV2_fix : WithLp.toLp 2 (V2 *ᵥ z.ofLp) = z := by
        ext i; fin_cases i <;> simp [V2, z, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      have hinv1 : V1ᵀ * H z * V1 = H z := by
        have h := hH_cov V1 hV1_orth hV1_det z hz_pos
        rwa [hV1_fix] at h
      have hinv2 : V2ᵀ * H z * V2 = H z := by
        have h := hH_cov V2 hV2_orth hV2_det z hz_pos
        rwa [hV2_fix] at h
      have hsym : ∀ i j : Fin 3, H z i j = H z j i := fun i j => by
        have := congrFun (congrFun (hH_herm z).eq j) i
        simpa [Matrix.conjTranspose_apply] using this
      have h02 : H z 0 2 = 0 := by
        have h := congrFun (congrFun hinv2 0) 2
        simp [V2, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] at h; linarith
      have h12 : H z 1 2 = 0 := by
        have h := congrFun (congrFun hinv2 1) 2
        simp [V2, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] at h; linarith
      have h01 : H z 0 1 = 0 := by
        have h := congrFun (congrFun hinv1 0) 1
        simp [V1, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] at h
        have hs := hsym 0 1; linarith
      have h11 : H z 1 1 = H z 0 0 := by
        have h := congrFun (congrFun hinv1 0) 0
        simp [V1, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] at h; linarith
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [f, g, z, h01, h02, h12, h11, hsym 1 0, hsym 2 0, hsym 2 1]
    have hU_exists : ∃ U : Matrix (Fin 3) (Fin 3) ℝ,
        Uᵀ * U = 1 ∧ U.det = 1 ∧ WithLp.toLp 2 (U *ᵥ z.ofLp) = x := by
      by_cases hxy : x 0 ^ 2 + x 1 ^ 2 = 0
      · have hx0' : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
        have hx1' : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
        have hx2_sq : x 2 ^ 2 = r ^ 2 := by
          have : blochNormSq x = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
            unfold blochNormSq; rw [Fin.sum_univ_three]
          linarith
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx2_sq with hx2 | hx2
        · refine ⟨1, by simp, Matrix.det_one, ?_⟩
          ext i; fin_cases i <;> simp [z, hx0', hx1', hx2]
        · let U : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, -1, 0; 0, 0, -1]
          refine ⟨U, ?_, ?_, ?_⟩
          · ext i j; fin_cases i <;> fin_cases j <;>
              simp [U, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
          · simp [U, Matrix.det_fin_three]
          · ext i; fin_cases i <;>
              simp [U, z, hx0', hx1', hx2, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      · have hxy_pos : 0 < x 0 ^ 2 + x 1 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hxy)
        let ρ : ℝ := Real.sqrt (x 0 ^ 2 + x 1 ^ 2)
        have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hxy_pos
        have hρ_sq : ρ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := Real.sq_sqrt (le_of_lt hxy_pos)
        have hρ_ne : ρ ≠ 0 := ne_of_gt hρ_pos
        have hr_exp : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = r ^ 2 := by
          have : blochNormSq x = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
            unfold blochNormSq; rw [Fin.sum_univ_three]
          linarith
        let U : Matrix (Fin 3) (Fin 3) ℝ :=
          !![-x 1 / ρ, -x 0 * x 2 / (r * ρ), x 0 / r;
             x 0 / ρ, -x 1 * x 2 / (r * ρ), x 1 / r;
             0, ρ / r, x 2 / r]
        refine ⟨U, ?_, ?_, ?_⟩
        · ext i j
          have hρ4 : ρ ^ 4 = (x 0 ^ 2 + x 1 ^ 2) ^ 2 := by
            calc ρ ^ 4 = (ρ ^ 2) ^ 2 := by ring
              _ = (x 0 ^ 2 + x 1 ^ 2) ^ 2 := by rw [hρ_sq]
          fin_cases i <;> fin_cases j <;>
            simp [U, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] <;>
            field_simp [hρ_ne, hr_ne]
          · rw [hρ_sq]; ring
          · ring
          · ring
          · ring
          · rw [hρ4, hρ_sq, ← hr_exp]; ring
          · rw [hρ_sq]; ring
          · ring
          · rw [hρ_sq]; ring
          · rw [← hr_exp]
        · simp [U, Matrix.det_fin_three]
          field_simp [hρ_ne, hr_ne]
          simp only [← hr_exp, hρ_sq]; ring
        · ext i
          fin_cases i <;>
            (simp [U, z, Matrix.mulVec, dotProduct, Fin.sum_univ_three];
             field_simp [hr_ne])
    obtain ⟨U, hU'U, hUdet, hUz⟩ := hU_exists
    have hUU' : U * Uᵀ = 1 := by
      have hunit : IsUnit U.det := by rw [hUdet]; exact isUnit_one
      have hinv : Uᵀ = U⁻¹ := by
        calc Uᵀ = Uᵀ * (U * U⁻¹) := by rw [Matrix.mul_nonsing_inv U hunit, Matrix.mul_one]
          _ = (Uᵀ * U) * U⁻¹ := by simp only [Matrix.mul_assoc]
          _ = U⁻¹ := by rw [hU'U, Matrix.one_mul]
      rw [hinv, Matrix.mul_nonsing_inv U hunit]
    have hcov_z : Uᵀ * H x * U = H z := by
      have h := hH_cov U hU'U hUdet z hz_pos
      rwa [hUz] at h
    have hHx_eq : H x = U * Matrix.diagonal ![f r, f r, g r] * Uᵀ := by
      calc H x = (U * Uᵀ) * H x * (U * Uᵀ) := by rw [hUU', Matrix.one_mul, Matrix.mul_one]
        _ = U * (Uᵀ * H x * U) * Uᵀ := by simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal ![f r, f r, g r] * Uᵀ := by rw [hcov_z, hHz_diag]
    have hUcol2 : ∀ i : Fin 3, U i 2 = x i / r := by
      intro i
      have h := congrFun (congrArg WithLp.ofLp hUz) i
      simp [z, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h
      field_simp [hr_ne]
      linarith
    have hrot_eq : H x = rotSymWeight (f r) (g r) x := by
      have hdiag_split :
          Matrix.diagonal ![f r, f r, g r] =
            f r • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
              (g r - f r) • Matrix.diagonal ![(0 : ℝ), 0, 1] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [hHx_eq, hdiag_split, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU']
      congr 1
      ext i j
      simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, hUcol2, ← hr_sq]
      field_simp [hr_ne]
    refine ⟨hrot_eq, ?_⟩
    intro hHx_pd
    have hHz_pd : (H z).PosDef := by
      rw [← hcov_z]
      have hinj : Function.Injective U.mulVec := by
        intro u v huv
        have h := congrArg Uᵀ.mulVec huv
        simp only [Matrix.mulVec_mulVec, hU'U, Matrix.one_mulVec] at h
        exact h
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hHx_pd.conjTranspose_mul_mul_same hinj
    have he0 : ![1, 0, 0] ≠ (0 : Fin 3 → ℝ) := by
      intro h; have := congrFun h 0; norm_num at this
    have he2 : ![0, 0, 1] ≠ (0 : Fin 3 → ℝ) := by
      intro h; have := congrFun h 2; norm_num at this
    have hf_pos : 0 < f r := by
      have h := hHz_pd.dotProduct_mulVec_pos he0
      simpa [hHz_diag, dotProduct, Matrix.mulVec, Fin.sum_univ_three] using h
    have hg_pos : 0 < g r := by
      have h := hHz_pd.dotProduct_mulVec_pos he2
      simpa [hHz_diag, dotProduct, Matrix.mulVec, Fin.sum_univ_three] using h
    exact ⟨hf_pos, hg_pos⟩

/-- **Section 3, Eqs. (18)–(21) (p. 7 of arXiv:1010.3813v2)**:
For every interior nonzero Bloch vector `x` (`0 < r² < 1`) and any positive radial weight
parameters `f > 0, g > 0`, let `H = H_x^{(f,g)}` and `R_x = √(J_x^{-1/2} H J_x^{-1/2})`:
1. `c_x = (Tr R_x)² = (2 √f + √((1 - r²) g))²` (Eq. 18);
2. `c_x^{(T)} = Tr(H g_x(M^{(T)})⁻¹) = 3(2 f + (1 - r²) g) + 3 t r² (g - f)` (Eq. 19);
3. `c_x^{(T)} - c_x = 2(√((1 - r²) g) - √f)² + 3 r² (g - f) t` (Eq. 20);
4. `c_x^{(T)} - c_x = 2(√((1 - r²) f) - √g)² + 3 r² (f - g)(2/3 - t)` (Eq. 21);
5. `c_x ≤ c_x^{(T)}` unconditionally for every rotationally symmetric weight. -/
theorem rotSym_risk_comparison_eq18_to_eq21 (x : QubitBloch)
    (hx0 : 0 < blochNormSq x) (hx1 : blochNormSq x < 1)
    {f g : ℝ} (hf : 0 < f) (hg : 0 < g) :
    let hJ_pd := (sld_fisher_matrix_lemma5 x hx1).2.1
    let H := rotSymWeight f g x
    let S := symInvSqrt (sldFisher x) hJ_pd * H * symInvSqrt (sldFisher x) hJ_pd
    let hH_pd : H.PosDef := by
      have h := (rotSymWeight_characterization_appendixB.1 (fun _ => f) (fun _ => g) x hx0 hf hg).1
      exact h
    let hS_pd : S.PosDef := posDef_conj_same hH_pd (symSqrt_and_symInvSqrt_props hJ_pd).2.1
    let cx := (symSqrt S hS_pd).trace ^ 2
    let cxT := (H * (pauliFisher x)⁻¹).trace
    let r2 := blochNormSq x
    let t := rotSymAnisotropy x
    cx = (2 * Real.sqrt f + Real.sqrt ((1 - r2) * g)) ^ 2 ∧
    cxT = 3 * (2 * f + (1 - r2) * g) + 3 * t * r2 * (g - f) ∧
    cxT - cx = 2 * (Real.sqrt ((1 - r2) * g) - Real.sqrt f) ^ 2 + 3 * r2 * (g - f) * t ∧
    cxT - cx = 2 * (Real.sqrt ((1 - r2) * f) - Real.sqrt g) ^ 2 + 3 * r2 * (f - g) * (2 / 3 - t) ∧
    cx ≤ cxT := by
  intro hJ_pd H S hH_pd hS_pd cx cxT r2 t
  have hr2_ne : r2 ≠ 0 := ne_of_gt hx0
  have h1r2_pos : 0 < 1 - r2 := by linarith
  let P : Matrix (Fin 3) (Fin 3) ℝ := (1 / r2) • Matrix.of (fun i j => x i * x j)
  have hP_sq : P * P = P := by
    ext i j
    simp only [P, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      Fin.sum_univ_three]
    have hsum : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = r2 := by
      dsimp only [r2]; unfold blochNormSq; rw [Fin.sum_univ_three]
    field_simp [hr2_ne]
    rw [← hsum]; ring
  have hP_tr : P.trace = 1 := by
    dsimp only [P]
    rw [Matrix.trace_smul]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply, Fin.sum_univ_three, smul_eq_mul]
    have hsum : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = r2 := by
      dsimp only [r2]; unfold blochNormSq; rw [Fin.sum_univ_three]
    field_simp [hr2_ne]
    rw [← hsum]
  have hP_rot : ∀ a b : ℝ,
      rotSymWeight a b x = a • (1 - P) + b • P := by
    intro a b
    ext i j
    simp only [rotSymWeight, P, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.of_apply, smul_eq_mul]
    field_simp [hr2_ne]
    ring
  have hrot_mul : ∀ a₁ b₁ a₂ b₂ : ℝ,
      rotSymWeight a₁ b₁ x * rotSymWeight a₂ b₂ x = rotSymWeight (a₁ * a₂) (b₁ * b₂) x := by
    intro a₁ b₁ a₂ b₂
    rw [hP_rot a₁ b₁, hP_rot a₂ b₂, hP_rot (a₁ * a₂) (b₁ * b₂)]
    have h1P_sq : (1 - P) * (1 - P) = 1 - P := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hP_sq]
      abel
    have h1P_P : (1 - P) * P = 0 := by
      simp only [Matrix.sub_mul, Matrix.one_mul, hP_sq, sub_self]
    have hP_1P : P * (1 - P) = 0 := by
      simp only [Matrix.mul_sub, Matrix.mul_one, hP_sq, sub_self]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      h1P_sq, h1P_P, hP_1P, hP_sq, smul_zero, add_zero, zero_add, mul_comm]
  have hJinv_rot : (sldFisher x)⁻¹ = rotSymWeight 1 (1 - r2) x := by
    rw [(sld_fisher_matrix_lemma5 x hx1).2.2.2.2]
    ext i j
    simp only [sldFisherInv, rotSymWeight, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.of_apply, smul_eq_mul]
    field_simp [hr2_ne]
    ring
  have hJIS_eq : symInvSqrt (sldFisher x) hJ_pd = rotSymWeight 1 (Real.sqrt (1 - r2)) x := by
    obtain ⟨_, hJIS_pd, _, _, _, hJIS_sq, _, _, _⟩ := symSqrt_and_symInvSqrt_props hJ_pd
    have hcand_pd : (rotSymWeight 1 (Real.sqrt (1 - r2)) x).PosDef :=
      (rotSymWeight_characterization_appendixB.1 (fun _ => 1) (fun _ => Real.sqrt (1 - r2)) x
        hx0 (by norm_num) (Real.sqrt_pos.mpr h1r2_pos)).1
    have hsq : rotSymWeight 1 (Real.sqrt (1 - r2)) x * rotSymWeight 1 (Real.sqrt (1 - r2)) x =
        (sldFisher x)⁻¹ := by
      rw [hrot_mul, one_mul, Real.mul_self_sqrt (le_of_lt h1r2_pos), hJinv_rot]
    exact symSqrt_unique hJIS_pd.posSemidef hcand_pd.posSemidef (hJIS_sq.trans hsq.symm)
  have hS_rot : S = rotSymWeight f ((1 - r2) * g) x := by
    dsimp only [S, H]
    rw [hJIS_eq, hrot_mul, hrot_mul, one_mul, mul_one]
    have hsq : Real.sqrt (1 - r2) * g * Real.sqrt (1 - r2) = (1 - r2) * g := by
      calc Real.sqrt (1 - r2) * g * Real.sqrt (1 - r2)
          = (Real.sqrt (1 - r2) * Real.sqrt (1 - r2)) * g := by ring
        _ = (1 - r2) * g := by rw [Real.mul_self_sqrt (le_of_lt h1r2_pos)]
    rw [hsq]
  have hR_eq : symSqrt S hS_pd = rotSymWeight (Real.sqrt f) (Real.sqrt ((1 - r2) * g)) x := by
    obtain ⟨hR_pd, _, hRR, _, _, _, _, _, _⟩ := symSqrt_and_symInvSqrt_props hS_pd
    have hcand_pd : (rotSymWeight (Real.sqrt f) (Real.sqrt ((1 - r2) * g)) x).PosDef :=
      (rotSymWeight_characterization_appendixB.1 (fun _ => Real.sqrt f)
        (fun _ => Real.sqrt ((1 - r2) * g)) x hx0
        (Real.sqrt_pos.mpr hf) (Real.sqrt_pos.mpr (mul_pos h1r2_pos hg))).1
    have hsq : rotSymWeight (Real.sqrt f) (Real.sqrt ((1 - r2) * g)) x *
        rotSymWeight (Real.sqrt f) (Real.sqrt ((1 - r2) * g)) x = S := by
      rw [hrot_mul, Real.mul_self_sqrt (le_of_lt hf),
        Real.mul_self_sqrt (le_of_lt (mul_pos h1r2_pos hg)), hS_rot]
    exact symSqrt_unique hR_pd.posSemidef hcand_pd.posSemidef (hRR.trans hsq.symm)
  have hcx_eq : cx = (2 * Real.sqrt f + Real.sqrt ((1 - r2) * g)) ^ 2 := by
    dsimp only [cx]
    rw [hR_eq, hP_rot, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_sub,
      Matrix.trace_one, hP_tr]
    simp only [Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul]
    ring
  have hpf_inv : (pauliFisher x)⁻¹ = Matrix.diagonal (fun μ : Fin 3 => 3 * (1 - x μ ^ 2)) := by
    obtain ⟨hpf_eq, hdiag_eq, hF_pd, _⟩ := pauliTomography_fisher_eq16 x hx1
    have hpf_diag : pauliFisher x = Matrix.diagonal (fun μ : Fin 3 => 1 / (3 * (1 - x μ ^ 2))) :=
      hpf_eq.symm.trans hdiag_eq
    have hpf_pd : (pauliFisher x).PosDef := by rwa [← hpf_eq]
    obtain ⟨_, _, _, _, _, _, _, hinv_mul, _⟩ := symSqrt_and_symInvSqrt_props hpf_pd
    have h1x : ∀ μ : Fin 3, 1 - x μ ^ 2 ≠ 0 := by
      intro μ
      have hsq : x μ ^ 2 ≤ blochNormSq x := by
        unfold blochNormSq
        exact Finset.single_le_sum (fun i _ => sq_nonneg (x i)) (Finset.mem_univ μ)
      linarith
    have hmul : pauliFisher x * Matrix.diagonal (fun μ : Fin 3 => 3 * (1 - x μ ^ 2)) = 1 := by
      rw [hpf_diag, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; funext μ
      field_simp [h1x μ]
    calc (pauliFisher x)⁻¹
        = (pauliFisher x)⁻¹ * (pauliFisher x * Matrix.diagonal (fun μ : Fin 3 => 3 * (1 - x μ ^ 2))) := by
            rw [hmul, Matrix.mul_one]
      _ = ((pauliFisher x)⁻¹ * pauliFisher x) * Matrix.diagonal (fun μ : Fin 3 => 3 * (1 - x μ ^ 2)) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun μ : Fin 3 => 3 * (1 - x μ ^ 2)) := by rw [hinv_mul, Matrix.one_mul]
  have hcxT_eq : cxT = 3 * (2 * f + (1 - r2) * g) + 3 * t * r2 * (g - f) := by
    dsimp only [cxT, H, t, r2]
    rw [hpf_inv]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, rotSymWeight,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, ↓reduceIte,
      smul_eq_mul, Fin.sum_univ_three, rotSymAnisotropy]
    have hsum : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = blochNormSq x := by
      unfold blochNormSq; rw [Fin.sum_univ_three]
    have hne : blochNormSq x ≠ 0 := hr2_ne
    field_simp [hne]
    rw [← hsum]; ring
  have hsq_fg : Real.sqrt ((1 - r2) * g) * Real.sqrt f = Real.sqrt ((1 - r2) * f) * Real.sqrt g := by
    rw [Real.sqrt_mul (le_of_lt h1r2_pos), Real.sqrt_mul (le_of_lt h1r2_pos)]; ring
  have hgap20 : cxT - cx = 2 * (Real.sqrt ((1 - r2) * g) - Real.sqrt f) ^ 2 + 3 * r2 * (g - f) * t := by
    rw [hcxT_eq, hcx_eq]
    have h1 : Real.sqrt f ^ 2 = f := Real.sq_sqrt (le_of_lt hf)
    have h2 : Real.sqrt ((1 - r2) * g) ^ 2 = (1 - r2) * g :=
      Real.sq_sqrt (le_of_lt (mul_pos h1r2_pos hg))
    nlinarith [h1, h2]
  have hgap21 : cxT - cx = 2 * (Real.sqrt ((1 - r2) * f) - Real.sqrt g) ^ 2 +
      3 * r2 * (f - g) * (2 / 3 - t) := by
    rw [hgap20]
    have h1 : Real.sqrt f ^ 2 = f := Real.sq_sqrt (le_of_lt hf)
    have h2 : Real.sqrt g ^ 2 = g := Real.sq_sqrt (le_of_lt hg)
    have h3 : Real.sqrt ((1 - r2) * f) ^ 2 = (1 - r2) * f :=
      Real.sq_sqrt (le_of_lt (mul_pos h1r2_pos hf))
    have h4 : Real.sqrt ((1 - r2) * g) ^ 2 = (1 - r2) * g :=
      Real.sq_sqrt (le_of_lt (mul_pos h1r2_pos hg))
    nlinarith [h1, h2, h3, h4, hsq_fg]
  have hle : cx ≤ cxT := by
    obtain ⟨ht0, ht23, _, _⟩ := rotSymAnisotropy_bounds x hx0
    by_cases hfg : f ≤ g
    · have hdiff : 0 ≤ cxT - cx := by
        rw [hgap20]
        have h1 : 0 ≤ 2 * (Real.sqrt ((1 - r2) * g) - Real.sqrt f) ^ 2 := by positivity
        have h2 : 0 ≤ 3 * r2 * (g - f) * t := by
          have : 0 ≤ g - f := by linarith
          positivity
        linarith
      linarith
    · have hdiff : 0 ≤ cxT - cx := by
        rw [hgap21]
        have h1 : 0 ≤ 2 * (Real.sqrt ((1 - r2) * f) - Real.sqrt g) ^ 2 := by positivity
        have h2 : 0 ≤ 3 * r2 * (f - g) * (2 / 3 - t) := by
          have : 0 ≤ f - g := by linarith
          have : 0 ≤ 2 / 3 - t := by linarith
          positivity
        linarith
      linarith
  exact ⟨hcx_eq, hcxT_eq, hgap20, hgap21, hle⟩

/-- **Section 3 (p. 7, Fig. 2 of arXiv:1010.3813v2)**:
Along the diagonal direction `v = (1/√3)(1, 1, 1)` (`t = 2/3`) as `r → 1⁻`:
- For `H_x = J_x` (`f = 1, g = 1/(1 - r²)`): the optimal risk is identically `c_{rv} = 9`, whereas
  the tomography risk `c_{rv}^{(T)} = 9 + 2 r^4 / (1 - r²)` diverges to `+∞`.
- For `H_x = I` (`f = 1, g = 1`): `c_{rv} = (2 + √(1 - r²))² → 4` and `c_{rv}^{(T)} = 9 - 3 r² → 6`. -/
theorem rotSym_boundary_limits_sec3 :
    (∀ r : ℝ, 0 < r → r < 1 →
      let x : QubitBloch := WithLp.toLp 2 (fun _ : Fin 3 => r / Real.sqrt 3)
      blochNormSq x = r ^ 2 ∧
      rotSymAnisotropy x = 2 / 3 ∧
      (2 * Real.sqrt 1 + Real.sqrt ((1 - r ^ 2) * (1 / (1 - r ^ 2)))) ^ 2 = 9 ∧
      3 * (2 * 1 + (1 - r ^ 2) * (1 / (1 - r ^ 2))) +
          3 * (2 / 3) * r ^ 2 * (1 / (1 - r ^ 2) - 1) = 9 + 2 * r ^ 4 / (1 - r ^ 2) ∧
      3 * (2 * 1 + (1 - r ^ 2) * 1) + 3 * (2 / 3) * r ^ 2 * (1 - 1) = 9 - 3 * r ^ 2) ∧
    Tendsto (fun r : ℝ => 9 + 2 * r ^ 4 / (1 - r ^ 2)) (nhdsWithin 1 (Set.Iio 1)) atTop ∧
    Tendsto (fun r : ℝ => (2 + Real.sqrt (1 - r ^ 2)) ^ 2) (nhdsWithin 1 (Set.Iio 1)) (nhds 4) ∧
    Tendsto (fun r : ℝ => 9 - 3 * r ^ 2) (nhdsWithin 1 (Set.Iio 1)) (nhds 6) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr0 hr1 x
    have h1r2 : 1 - r ^ 2 ≠ 0 := by nlinarith
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hnorm : blochNormSq x = r ^ 2 := by
      unfold blochNormSq
      simp only [x, Fin.sum_univ_three, div_pow, hsq3]
      ring
    have ht : rotSymAnisotropy x = 2 / 3 := by
      have hx0 : 0 < blochNormSq x := by rw [hnorm]; positivity
      exact (rotSymAnisotropy_bounds x hx0).2.2.2.mpr ⟨rfl, rfl⟩
    refine ⟨hnorm, ht, ?_, ?_, by ring⟩
    · have hmul : (1 - r ^ 2) * (1 / (1 - r ^ 2)) = 1 := mul_one_div_cancel h1r2
      rw [hmul, Real.sqrt_one]; norm_num
    · field_simp [h1r2]; ring
  · rw [Filter.tendsto_atTop]
    intro B
    let M : ℝ := max (B - 9) 1
    have hM_pos : 0 < M := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    let δ : ℝ := min (1 / 2) (1 / (16 * M))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
    filter_upwards [Ioo_mem_nhdsLT (show 1 - δ < 1 by linarith)] with r hr
    have hr_gt : 1 / 2 < r := by
      have : δ ≤ 1 / 2 := min_le_left _ _
      linarith [hr.1]
    have hr_lt : r < 1 := hr.2
    have h1r2_pos : 0 < 1 - r ^ 2 := by nlinarith
    have h1r2_le : 1 - r ^ 2 < 2 * δ := by
      have h1r : 1 - r < δ := by linarith [hr.1]
      have h1pr : 1 + r < 2 := by linarith
      nlinarith
    have hr4_ge : 1 / 16 < r ^ 4 := by
      have h1 : 1 / 4 < r ^ 2 := by nlinarith
      nlinarith
    have hB_le : (B - 9) * (1 - r ^ 2) ≤ 2 * r ^ 4 := by
      have hδ_le : δ ≤ 1 / (16 * M) := min_le_right _ _
      have h2δ : 2 * δ ≤ 1 / (8 * M) := by
        calc 2 * δ ≤ 2 * (1 / (16 * M)) := by linarith
          _ = 1 / (8 * M) := by field_simp [ne_of_gt hM_pos]; ring
      have hprod : M * (1 - r ^ 2) ≤ 1 / 8 := by
        calc M * (1 - r ^ 2)
            ≤ M * (2 * δ) := by nlinarith [le_of_lt h1r2_le]
          _ ≤ M * (1 / (8 * M)) := by nlinarith
          _ = 1 / 8 := by field_simp [ne_of_gt hM_pos]
      have hB1 : (B - 9) * (1 - r ^ 2) ≤ M * (1 - r ^ 2) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (le_of_lt h1r2_pos)
      linarith
    have hdiv : B - 9 ≤ 2 * r ^ 4 / (1 - r ^ 2) := (le_div_iff₀ h1r2_pos).mpr hB_le
    linarith
  · have hcont : Continuous (fun r : ℝ => (2 + Real.sqrt (1 - r ^ 2)) ^ 2) := by
      fun_prop
    have hval : (2 + Real.sqrt (1 - (1 : ℝ) ^ 2)) ^ 2 = 4 := by norm_num
    rw [← hval]
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  · have hcont : Continuous (fun r : ℝ => 9 - 3 * r ^ 2) := by fun_prop
    have hval : (9 - 3 * (1 : ℝ) ^ 2) = 6 := by norm_num
    rw [← hval]
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

/-! ## Section 6: Appendix C — Qubit Bures Distance & Quadratic QFI Expansion (Eq. 33) -/

/-- Closed-form qubit Uhlmann fidelity `F(τ_x, τ_y) = √((1 + ⟨x, y⟩ + √((1 - ‖x‖²)(1 - ‖y‖²))) / 2)`. -/
noncomputable def qubitUhlmannFidelity (x y : QubitBloch) : ℝ :=
  Real.sqrt ((1 + (∑ i : Fin 3, x i * y i) +
    Real.sqrt ((1 - blochNormSq x) * (1 - blochNormSq y))) / 2)

/-- Qubit Bures distance `B(τ_x, τ_y) = 4 (1 - Tr √(√τ_x τ_y √τ_x))`
(Appendix C, p. 14 of arXiv:1010.3813v2). -/
noncomputable def qubitBuresDistance (x y : QubitBloch) : ℝ :=
  4 * (1 - qubitUhlmannFidelity x y)

/-- **Appendix C (p. 14 of arXiv:1010.3813v2)**:
For any two qubit density operators `τ_x, τ_y` (`‖x‖², ‖y‖² ≤ 1`), any `2×2` positive
semidefinite matrix `A` satisfying `A² = S_x τ_y S_x` (where `S_x² = τ_x`, `S_x.PosSemidef`)
has real trace `Tr(A).re = qubitUhlmannFidelity x y`, justifying `B(τ_x, τ_y) = 4(1 - Tr A)`. -/
theorem qubitUhlmannFidelity_eq_trace_sqrt (x y : QubitBloch)
    (hx : blochNormSq x ≤ 1) (hy : blochNormSq y ≤ 1)
    (Sx A : Matrix (Fin 2) (Fin 2) ℂ)
    (hSx_sq : Sx * Sx = tauState x)
    (hA_psd : A.PosSemidef)
    (hA_sq : A * A = Sx * tauState y * Sx) :
    A.trace.re = qubitUhlmannFidelity x y := by
  have htr_xy : (tauState x * tauState y).trace = (((1 + ∑ i : Fin 3, x i * y i) / 2 : ℝ) : ℂ) := by
    apply Complex.ext
    · simp [tauState, pauliMat, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two,
        Fin.sum_univ_three]; ring
    · simp [tauState, pauliMat, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two,
        Fin.sum_univ_three]; ring
  have hdet_tau : ∀ z : QubitBloch, (tauState z).det = (((1 - blochNormSq z) / 4 : ℝ) : ℂ) := by
    intro z
    simp only [Matrix.det_fin_two, tauState, pauliMat, blochNormSq, Fin.sum_univ_three,
      Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast; ring_nf; simp only [Complex.I_sq]; ring
  have htr_A2 : (A * A).trace = (((1 + ∑ i : Fin 3, x i * y i) / 2 : ℝ) : ℂ) := by
    calc (A * A).trace = (Sx * tauState y * Sx).trace := by rw [hA_sq]
      _ = (Sx * (Sx * tauState y)).trace := Matrix.trace_mul_comm _ _
      _ = ((Sx * Sx) * tauState y).trace := by simp only [Matrix.mul_assoc]
      _ = (tauState x * tauState y).trace := by rw [hSx_sq]
      _ = (((1 + ∑ i : Fin 3, x i * y i) / 2 : ℝ) : ℂ) := htr_xy
  have hdet_A2 : (A * A).det = ((((1 - blochNormSq x) * (1 - blochNormSq y)) / 16 : ℝ) : ℂ) := by
    calc (A * A).det = (Sx * tauState y * Sx).det := by rw [hA_sq]
      _ = (Sx * Sx).det * (tauState y).det := by simp only [Matrix.det_mul]; ring
      _ = (tauState x).det * (tauState y).det := by rw [hSx_sq]
      _ = (((1 - blochNormSq x) / 4 : ℝ) : ℂ) * (((1 - blochNormSq y) / 4 : ℝ) : ℂ) := by
            rw [hdet_tau x, hdet_tau y]
      _ = ((((1 - blochNormSq x) * (1 - blochNormSq y)) / 16 : ℝ) : ℂ) := by push_cast; ring
  let V : Matrix (Fin 2) (Fin 2) ℂ := (hA_psd.isHermitian.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)
  let ev : Fin 2 → ℝ := hA_psd.isHermitian.eigenvalues
  have hev : ∀ i, 0 ≤ ev i := hA_psd.eigenvalues_nonneg
  have hV'V : Vᴴ * V = 1 := by
    simpa [V, Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp hA_psd.isHermitian.eigenvectorUnitary.2
  have hAspec : A = V * Matrix.diagonal (fun i => (ev i : ℂ)) * Vᴴ := by
    simpa [V, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hA_psd.isHermitian.spectral_theorem
  have hA2spec : A * A = V * Matrix.diagonal (fun i => ((ev i ^ 2 : ℝ) : ℂ)) * Vᴴ := by
    calc A * A = V * Matrix.diagonal (fun i => (ev i : ℂ)) * (Vᴴ * V) *
          Matrix.diagonal (fun i => (ev i : ℂ)) * Vᴴ := by rw [hAspec]; simp only [Matrix.mul_assoc]
      _ = V * (Matrix.diagonal (fun i => (ev i : ℂ)) *
          Matrix.diagonal (fun i => (ev i : ℂ))) * Vᴴ := by rw [hV'V, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = V * Matrix.diagonal (fun i => ((ev i ^ 2 : ℝ) : ℂ)) * Vᴴ := by
          rw [Matrix.diagonal_mul_diagonal]
          have hd : (fun i => (ev i : ℂ) * (ev i : ℂ)) = (fun i => ((ev i ^ 2 : ℝ) : ℂ)) :=
            funext fun i => by push_cast; ring
          rw [hd]
  have htrA : A.trace.re = ev 0 + ev 1 := by
    have h1 : A.trace = (ev 0 : ℂ) + (ev 1 : ℂ) := by
      rw [hAspec, Matrix.trace_mul_cycle, hV'V, Matrix.one_mul, Matrix.trace_diagonal,
        Fin.sum_univ_two]
    rw [h1, Complex.add_re, Complex.ofReal_re, Complex.ofReal_re]
  have hsum_sq : ev 0 ^ 2 + ev 1 ^ 2 = (1 + ∑ i : Fin 3, x i * y i) / 2 := by
    have h1 : (A * A).trace = ((ev 0 ^ 2 + ev 1 ^ 2 : ℝ) : ℂ) := by
      rw [hA2spec, Matrix.trace_mul_cycle, hV'V, Matrix.one_mul, Matrix.trace_diagonal,
        Fin.sum_univ_two]
      push_cast; rfl
    have h2 := h1.symm.trans htr_A2
    exact Complex.ofReal_injective h2
  have hprod_sq : (ev 0 * ev 1) ^ 2 = ((1 - blochNormSq x) * (1 - blochNormSq y)) / 16 := by
    have hVV' : V * Vᴴ = 1 := by
      simpa [V, Matrix.star_eq_conjTranspose] using
        Matrix.mem_unitaryGroup_iff.mp hA_psd.isHermitian.eigenvectorUnitary.2
    have h1 : (A * A).det = (((ev 0 * ev 1) ^ 2 : ℝ) : ℂ) := by
      rw [hA2spec, Matrix.det_mul, Matrix.det_mul, mul_comm V.det, mul_assoc, ← Matrix.det_mul,
        hVV', Matrix.det_one, mul_one, Matrix.det_diagonal, Fin.prod_univ_two]
      push_cast; ring
    have h2 := h1.symm.trans hdet_A2
    exact Complex.ofReal_injective h2
  have hprod : ev 0 * ev 1 = Real.sqrt ((1 - blochNormSq x) * (1 - blochNormSq y)) / 4 := by
    have hnn1 : 0 ≤ ev 0 * ev 1 := mul_nonneg (hev 0) (hev 1)
    have hnn2 : 0 ≤ Real.sqrt ((1 - blochNormSq x) * (1 - blochNormSq y)) / 4 := by positivity
    have hsq_eq : (ev 0 * ev 1) ^ 2 =
        (Real.sqrt ((1 - blochNormSq x) * (1 - blochNormSq y)) / 4) ^ 2 := by
      rw [hprod_sq, div_pow, Real.sq_sqrt (mul_nonneg (by linarith) (by linarith))]; ring
    nlinarith [hsq_eq]
  have hsq_tr : (ev 0 + ev 1) ^ 2 =
      (1 + (∑ i : Fin 3, x i * y i) + Real.sqrt ((1 - blochNormSq x) * (1 - blochNormSq y))) / 2 := by
    linarith [hsum_sq, hprod, show (ev 0 + ev 1) ^ 2 = ev 0 ^ 2 + ev 1 ^ 2 + 2 * (ev 0 * ev 1) by ring]
  rw [htrA, qubitUhlmannFidelity, ← hsq_tr, Real.sqrt_sq (add_nonneg (hev 0) (hev 1))]

private lemma bures_sqrt_taylor_bound {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.sqrt (1 - u) - (1 - u / 2 - u ^ 2 / 8)| ≤ |u| ^ 3 := by
  have h1u : 1 / 2 ≤ 1 - u := by linarith [(abs_le.mp hu).2]
  have hs_pos : 0 < Real.sqrt (1 - u) := Real.sqrt_pos.mpr (by linarith)
  have hp_ge : 1 / 2 ≤ 1 - u / 2 - u ^ 2 / 8 := by
    have hu2 : u ^ 2 ≤ 1 / 4 := by nlinarith [(abs_le.mp hu).1, (abs_le.mp hu).2]
    linarith [(abs_le.mp hu).2]
  have hden_ge : 1 / 2 ≤ Real.sqrt (1 - u) + (1 - u / 2 - u ^ 2 / 8) := by linarith
  have hdiff_mul :
      (Real.sqrt (1 - u) - (1 - u / 2 - u ^ 2 / 8)) *
        (Real.sqrt (1 - u) + (1 - u / 2 - u ^ 2 / 8)) =
      -(u ^ 3 / 8 + u ^ 4 / 64) := by
    have hsq : Real.sqrt (1 - u) ^ 2 = 1 - u := Real.sq_sqrt (by linarith)
    nlinarith [hsq]
  have habs_prod :
      |Real.sqrt (1 - u) - (1 - u / 2 - u ^ 2 / 8)| *
        (Real.sqrt (1 - u) + (1 - u / 2 - u ^ 2 / 8)) = |u ^ 3 / 8 + u ^ 4 / 64| := by
    have h1 := congrArg abs hdiff_mul
    rw [abs_mul, abs_neg, abs_of_pos (show 0 < Real.sqrt (1 - u) + (1 - u / 2 - u ^ 2 / 8) by linarith)] at h1
    exact h1
  have hnum_le : |u ^ 3 / 8 + u ^ 4 / 64| ≤ (1 / 2) * |u| ^ 3 := by
    have htri : |u ^ 3 / 8 + u ^ 4 / 64| ≤ |u ^ 3 / 8| + |u ^ 4 / 64| := abs_add_le _ _
    have h3 : |u ^ 3 / 8| = |u| ^ 3 / 8 := by
      rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    have h4 : |u ^ 4 / 64| = |u| ^ 4 / 64 := by
      rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 64)]
    have h4le : |u| ^ 4 ≤ |u| ^ 3 := by
      have hnn : 0 ≤ |u| ^ 3 := pow_nonneg (abs_nonneg u) 3
      have hle1 : |u| ≤ 1 := by linarith
      calc |u| ^ 4 = |u| ^ 3 * |u| := by ring
        _ ≤ |u| ^ 3 * 1 := mul_le_mul_of_nonneg_left hle1 hnn
        _ = |u| ^ 3 := mul_one _
    have hu3_nn : 0 ≤ |u| ^ 3 := pow_nonneg (abs_nonneg u) 3
    linarith [htri, h3, h4, h4le, hu3_nn]
  nlinarith [abs_nonneg (Real.sqrt (1 - u) - (1 - u / 2 - u ^ 2 / 8))]

private lemma bures_four_one_minus_sqrt_bound {w R2 Q t K2 : ℝ}
    (hw_eq : w = (1 / 4) * Q * t ^ 2 - R2)
    (hw_half : |w| ≤ 1 / 2)
    (hw_abs : |w| ≤ (Q / 4 + K2) * |t| ^ 2)
    (hR2 : |R2| ≤ K2 * |t| ^ 3)
    (ht1 : |t| ≤ 1) :
    |4 * (1 - Real.sqrt (1 - w)) - (1 / 2) * Q * t ^ 2| ≤
      (2 * K2 + 2 * (Q / 4 + K2) ^ 2) * |t| ^ 3 := by
  have h1w_nn : 0 ≤ 1 - w := by linarith [(abs_le.mp hw_half).2]
  have hs_pos : 0 ≤ Real.sqrt (1 - w) := Real.sqrt_nonneg _
  have hden : 1 + Real.sqrt (1 - w) ≠ 0 := by linarith [hs_pos]
  have hden2 : (1 + Real.sqrt (1 - w)) ^ 2 ≠ 0 := pow_ne_zero 2 hden
  have hsq : Real.sqrt (1 - w) ^ 2 = 1 - w := Real.sq_sqrt h1w_nn
  have h1_minus_s : 1 - Real.sqrt (1 - w) = w / (1 + Real.sqrt (1 - w)) := by
    rw [eq_div_iff hden]
    calc (1 - Real.sqrt (1 - w)) * (1 + Real.sqrt (1 - w))
        = 1 - Real.sqrt (1 - w) ^ 2 := by ring
      _ = w := by rw [hsq]; ring
  have hstep : 4 * (w / (1 + Real.sqrt (1 - w))) - 2 * w =
      2 * w ^ 2 / (1 + Real.sqrt (1 - w)) ^ 2 := by
    rw [eq_div_iff hden2]
    have hl : (4 * (w / (1 + Real.sqrt (1 - w))) - 2 * w) * (1 + Real.sqrt (1 - w)) ^ 2 =
        4 * w * (1 + Real.sqrt (1 - w)) - 2 * w * (1 + Real.sqrt (1 - w)) ^ 2 := by
      field_simp [hden]
    rw [hl]
    calc 4 * w * (1 + Real.sqrt (1 - w)) - 2 * w * (1 + Real.sqrt (1 - w)) ^ 2
        = 2 * w * (1 - Real.sqrt (1 - w) ^ 2) := by ring
      _ = 2 * w ^ 2 := by rw [hsq]; ring
  have h4_eq : 4 * (1 - Real.sqrt (1 - w)) - (1 / 2) * Q * t ^ 2 =
      -2 * R2 + 2 * w ^ 2 / (1 + Real.sqrt (1 - w)) ^ 2 := by
    rw [h1_minus_s]; linarith [hstep, hw_eq]
  rw [h4_eq]
  have htri : |-2 * R2 + 2 * w ^ 2 / (1 + Real.sqrt (1 - w)) ^ 2| ≤
      |-2 * R2| + |2 * w ^ 2 / (1 + Real.sqrt (1 - w)) ^ 2| := abs_add_le _ _
  have hA : |-2 * R2| ≤ 2 * K2 * |t| ^ 3 := by
    rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith [hR2]
  have hB : |2 * w ^ 2 / (1 + Real.sqrt (1 - w)) ^ 2| ≤ 2 * (Q / 4 + K2) ^ 2 * |t| ^ 3 := by
    have hden_ge : 1 ≤ (1 + Real.sqrt (1 - w)) ^ 2 := by
      have h1 : 1 ≤ 1 + Real.sqrt (1 - w) := by linarith [hs_pos]
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ (1 + Real.sqrt (1 - w)) * (1 + Real.sqrt (1 - w)) :=
              mul_le_mul h1 h1 (by norm_num) (by linarith [hs_pos])
        _ = (1 + Real.sqrt (1 - w)) ^ 2 := (sq _).symm
    have hdiv_le : 2 * w ^ 2 / (1 + Real.sqrt (1 - w)) ^ 2 ≤ 2 * w ^ 2 :=
      div_le_self (by positivity) hden_ge
    rw [abs_of_nonneg (div_nonneg (by positivity) (by positivity))]
    have hw2 : w ^ 2 ≤ ((Q / 4 + K2) * |t| ^ 2) ^ 2 := by
      rw [← sq_abs w]
      exact pow_le_pow_left₀ (abs_nonneg w) hw_abs 2
    have ht4_le : |t| ^ 4 ≤ |t| ^ 3 := by
      calc |t| ^ 4 = |t| ^ 3 * |t| := by ring
        _ ≤ |t| ^ 3 * 1 := mul_le_mul_of_nonneg_left ht1 (pow_nonneg (abs_nonneg t) 3)
        _ = |t| ^ 3 := mul_one _
    have hsq_exp : ((Q / 4 + K2) * |t| ^ 2) ^ 2 = (Q / 4 + K2) ^ 2 * |t| ^ 4 := by ring
    calc 2 * w ^ 2 / (1 + Real.sqrt (1 - w)) ^ 2
        ≤ 2 * w ^ 2 := hdiv_le
      _ ≤ 2 * ((Q / 4 + K2) ^ 2 * |t| ^ 4) := by linarith [hw2, hsq_exp]
      _ ≤ 2 * ((Q / 4 + K2) ^ 2 * |t| ^ 3) := by
            have hmul := mul_le_mul_of_nonneg_left ht4_le (sq_nonneg (Q / 4 + K2))
            linarith
      _ = 2 * (Q / 4 + K2) ^ 2 * |t| ^ 3 := by ring
  calc |-2 * R2 + 2 * w ^ 2 / (1 + Real.sqrt (1 - w)) ^ 2|
      ≤ |-2 * R2| + |2 * w ^ 2 / (1 + Real.sqrt (1 - w)) ^ 2| := htri
    _ ≤ 2 * K2 * |t| ^ 3 + 2 * (Q / 4 + K2) ^ 2 * |t| ^ 3 := add_le_add hA hB
    _ = (2 * K2 + 2 * (Q / 4 + K2) ^ 2) * |t| ^ 3 := by ring

/-- **Appendix C, Eq. (33) (p. 14 of arXiv:1010.3813v2)**:
For every interior Bloch vector `x` (`‖x‖² < 1`) and any displacement direction `v ∈ ℝ³`,
`B(τ_x, τ_{x + t v}) = (1/2) (vᵀ J_x v) t² + O(|t|³)` as `t → 0` (with explicit `O(|t|³)` bound
and exact second-order limit `B(τ_x, τ_{x + t v}) / t² → (1/2) vᵀ J_x v`). -/
theorem bures_distance_quadratic_expansion_eq33 (x v : QubitBloch) (hx : blochNormSq x < 1) :
    let Q : ℝ := v.ofLp ⬝ᵥ (sldFisher x *ᵥ v.ofLp)
    (∃ C δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ →
      |qubitBuresDistance x (WithLp.toLp 2 (fun i => x i + t * v i)) - (1 / 2) * Q * t ^ 2| ≤
        C * |t| ^ 3) ∧
    Tendsto (fun t : ℝ => qubitBuresDistance x (WithLp.toLp 2 (fun i => x i + t * v i)) / t ^ 2)
      (nhdsWithin 0 ({0} : Set ℝ)ᶜ) (nhds ((1 / 2) * Q)) := by
  intro Q
  have ha_pos : 0 < 1 - blochNormSq x := by linarith
  have ha_ne : 1 - blochNormSq x ≠ 0 := ne_of_gt ha_pos
  let a : ℝ := 1 - blochNormSq x
  let b : ℝ := ∑ i : Fin 3, x i * v i
  let c : ℝ := blochNormSq v
  have hQ_eq : Q = c + b ^ 2 / a := by
    simp only [Q, dotProduct, Matrix.mulVec, sldFisher, Matrix.of_apply, c, b, a, blochNormSq,
      Fin.sum_univ_three, ↓reduceIte, Fin.reduceEq]
    field_simp [ha_ne]; ring
  have hQ_nn : 0 ≤ Q := by
    rw [hQ_eq]; exact add_nonneg (by unfold c blochNormSq; positivity) (div_nonneg (sq_nonneg _) (le_of_lt ha_pos))
  let M : ℝ := 2 * |b| / a + c / a + 1
  have hM_pos : 0 < M := by
    have h1 : 0 ≤ 2 * |b| / a := div_nonneg (by positivity) (le_of_lt ha_pos)
    have h2 : 0 ≤ c / a := div_nonneg (by unfold c blochNormSq; positivity) (le_of_lt ha_pos)
    dsimp only [M]; linarith
  let K2 : ℝ := (|b| * c) / (2 * a) + c ^ 2 / (16 * a) + (a / 2) * M ^ 3 + 1
  have hK2_pos : 0 < K2 := by
    have h1 : 0 ≤ (|b| * c) / (2 * a) := div_nonneg (mul_nonneg (abs_nonneg _) (by unfold c blochNormSq; positivity)) (by linarith)
    have h2 : 0 ≤ c ^ 2 / (16 * a) := div_nonneg (sq_nonneg _) (by linarith)
    have h3 : 0 ≤ (a / 2) * M ^ 3 := by positivity
    dsimp only [K2]; linarith
  let δ : ℝ := min (min 1 (1 / (2 * M))) (1 / (2 * (Q / 4 + K2)))
  have hδ_pos : 0 < δ := lt_min (lt_min (by norm_num) (by positivity)) (by positivity)
  have hδ_le1 : δ ≤ 1 := le_trans (min_le_left _ _) (min_le_left _ _)
  let C : ℝ := 2 * K2 + 2 * (Q / 4 + K2) ^ 2
  have hbound : ∀ t : ℝ, |t| < δ →
      |qubitBuresDistance x (WithLp.toLp 2 (fun i => x i + t * v i)) - (1 / 2) * Q * t ^ 2| ≤
        C * |t| ^ 3 := by
    intro t ht
    have ht1 : |t| ≤ 1 := le_of_lt (lt_of_lt_of_le ht hδ_le1)
    have ht2_le : |t| ^ 2 ≤ |t| := by nlinarith [abs_nonneg t]
    let y : QubitBloch := WithLp.toLp 2 (fun i => x i + t * v i)
    let u : ℝ := (2 * b / a) * t + (c / a) * t ^ 2
    have hu_abs : |u| ≤ M * |t| := by
      have htri : |u| ≤ |(2 * b / a) * t| + |(c / a) * t ^ 2| := abs_add_le _ _
      have h1 : |(2 * b / a) * t| = (2 * |b| / a) * |t| := by
        rw [abs_mul, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos ha_pos]
      have h2 : |(c / a) * t ^ 2| = (c / a) * |t| ^ 2 := by
        have hc_nn : 0 ≤ c := by unfold c blochNormSq; positivity
        rw [abs_mul, abs_div, abs_of_nonneg hc_nn, abs_of_pos ha_pos, abs_pow]
      have hc_nn : 0 ≤ c / a := div_nonneg (by unfold c blochNormSq; positivity) (le_of_lt ha_pos)
      nlinarith [mul_le_mul_of_nonneg_left ht2_le hc_nn]
    have hu_half : |u| ≤ 1 / 2 := by
      have hδM : δ ≤ 1 / (2 * M) := le_trans (min_le_left _ _) (min_le_right _ _)
      have h1 : M * |t| ≤ M * (1 / (2 * M)) := by nlinarith
      have h2 : M * (1 / (2 * M)) = 1 / 2 := by field_simp [ne_of_gt hM_pos]
      linarith
    have hy_norm : 1 - blochNormSq y = a * (1 - u) := by
      have hy_exp : blochNormSq y = blochNormSq x + 2 * b * t + c * t ^ 2 := by
        simp only [blochNormSq, y, b, c, Fin.sum_univ_three]
        ring
      rw [hy_exp]
      dsimp only [a, u]
      field_simp [ha_ne]; ring
    have hxy_dot : ∑ i : Fin 3, x i * y i = blochNormSq x + b * t := by
      simp only [y, blochNormSq, b, Fin.sum_univ_three]
      ring
    have hsqrt_prod : Real.sqrt ((1 - blochNormSq x) * (1 - blochNormSq y)) = a * Real.sqrt (1 - u) := by
      rw [hy_norm]
      calc Real.sqrt (a * (a * (1 - u)))
          = Real.sqrt (a ^ 2 * (1 - u)) := by ring_nf
        _ = Real.sqrt (a ^ 2) * Real.sqrt (1 - u) := Real.sqrt_mul (sq_nonneg a) _
        _ = a * Real.sqrt (1 - u) := by rw [Real.sqrt_sq (le_of_lt ha_pos)]
    let R1 : ℝ := Real.sqrt (1 - u) - (1 - u / 2 - u ^ 2 / 8)
    have hR1 : |R1| ≤ M ^ 3 * |t| ^ 3 := by
      calc |R1| ≤ |u| ^ 3 := bures_sqrt_taylor_bound hu_half
        _ ≤ (M * |t|) ^ 3 := pow_le_pow_left₀ (abs_nonneg u) hu_abs 3
        _ = M ^ 3 * |t| ^ 3 := mul_pow M |t| 3
    let R2 : ℝ := -(b * c / (4 * a)) * t ^ 3 - (c ^ 2 / (16 * a)) * t ^ 4 + (a / 2) * R1
    have hF2_eq :
        (1 + (∑ i : Fin 3, x i * y i) + Real.sqrt ((1 - blochNormSq x) * (1 - blochNormSq y))) / 2 =
          1 - (1 / 4) * Q * t ^ 2 + R2 := by
      rw [hxy_dot, hsqrt_prod]
      have hsqrt_sub : Real.sqrt (1 - u) = 1 - u / 2 - u ^ 2 / 8 + R1 := by dsimp only [R1]; ring
      rw [hsqrt_sub, hQ_eq]
      dsimp only [R2, u, a]
      field_simp [ha_ne]; ring
    have hR2 : |R2| ≤ K2 * |t| ^ 3 := by
      have ht4_le : |t| ^ 4 ≤ |t| ^ 3 := by
        calc |t| ^ 4 = |t| ^ 3 * |t| := by ring
          _ ≤ |t| ^ 3 * 1 := mul_le_mul_of_nonneg_left ht1 (pow_nonneg (abs_nonneg t) 3)
          _ = |t| ^ 3 := mul_one _
      have h1 : |-(b * c / (4 * a)) * t ^ 3| = (|b| * c / (4 * a)) * |t| ^ 3 := by
        have hc_nn : 0 ≤ c := by unfold c blochNormSq; positivity
        rw [abs_mul, abs_neg, abs_div, abs_mul, abs_of_nonneg hc_nn, abs_of_pos (by linarith : 0 < 4 * a), abs_pow]
      have h2 : |-(c ^ 2 / (16 * a)) * t ^ 4| = (c ^ 2 / (16 * a)) * |t| ^ 4 := by
        rw [abs_mul, abs_neg, abs_div, abs_of_nonneg (sq_nonneg c), abs_of_pos (by linarith : 0 < 16 * a), abs_pow]
      have h3 : |(a / 2) * R1| = (a / 2) * |R1| := by
        rw [abs_mul, abs_of_pos (by linarith : 0 < a / 2)]
      have htri : |R2| ≤ |-(b * c / (4 * a)) * t ^ 3| + |-(c ^ 2 / (16 * a)) * t ^ 4| + |(a / 2) * R1| := by
        have hA : |-(b * c / (4 * a)) * t ^ 3 + (-(c ^ 2 / (16 * a)) * t ^ 4) + (a / 2) * R1| ≤
            |-(b * c / (4 * a)) * t ^ 3 + (-(c ^ 2 / (16 * a)) * t ^ 4)| + |(a / 2) * R1| := abs_add_le _ _
        have hB : |-(b * c / (4 * a)) * t ^ 3 + (-(c ^ 2 / (16 * a)) * t ^ 4)| ≤
            |-(b * c / (4 * a)) * t ^ 3| + |-(c ^ 2 / (16 * a)) * t ^ 4| := abs_add_le _ _
        have hEq : R2 = -(b * c / (4 * a)) * t ^ 3 + (-(c ^ 2 / (16 * a)) * t ^ 4) + (a / 2) * R1 := by
          dsimp only [R2]; ring
        rw [hEq]; linarith
      have hc2_nn : 0 ≤ c ^ 2 / (16 * a) := div_nonneg (sq_nonneg c) (by linarith)
      have hbc_nn : 0 ≤ |b| * c / (4 * a) := div_nonneg (mul_nonneg (abs_nonneg _) (by unfold c blochNormSq; positivity)) (by linarith)
      have ht3_nn : 0 ≤ |t| ^ 3 := pow_nonneg (abs_nonneg t) 3
      have hterm1 : |-(b * c / (4 * a)) * t ^ 3| ≤ (|b| * c / (2 * a)) * |t| ^ 3 := by
        rw [h1]
        have hle : |b| * c / (4 * a) ≤ |b| * c / (2 * a) := by
          have : |b| * c / (2 * a) = 2 * (|b| * c / (4 * a)) := by field_simp [ha_ne]; ring
          linarith
        exact mul_le_mul_of_nonneg_right hle ht3_nn
      have hterm2 : |-(c ^ 2 / (16 * a)) * t ^ 4| ≤ (c ^ 2 / (16 * a)) * |t| ^ 3 := by
        rw [h2]; exact mul_le_mul_of_nonneg_left ht4_le hc2_nn
      have hterm3 : |(a / 2) * R1| ≤ ((a / 2) * M ^ 3) * |t| ^ 3 := by
        rw [h3, mul_assoc]; exact mul_le_mul_of_nonneg_left hR1 (by linarith : 0 ≤ a / 2)
      calc |R2| ≤ |-(b * c / (4 * a)) * t ^ 3| + |-(c ^ 2 / (16 * a)) * t ^ 4| + |(a / 2) * R1| := htri
        _ ≤ (|b| * c / (2 * a)) * |t| ^ 3 + (c ^ 2 / (16 * a)) * |t| ^ 3 + ((a / 2) * M ^ 3) * |t| ^ 3 := by
            linarith [hterm1, hterm2, hterm3]
        _ ≤ K2 * |t| ^ 3 := by
            have hK2_eq : K2 = |b| * c / (2 * a) + c ^ 2 / (16 * a) + (a / 2) * M ^ 3 + 1 := rfl
            rw [hK2_eq]; linarith
    let w : ℝ := (1 / 4) * Q * t ^ 2 - R2
    have hw_abs : |w| ≤ (Q / 4 + K2) * |t| ^ 2 := by
      have htri : |w| ≤ |(1 / 4) * Q * t ^ 2| + |R2| := abs_sub _ _
      have h1 : |(1 / 4) * Q * t ^ 2| = (Q / 4) * |t| ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), abs_of_nonneg hQ_nn,
          abs_pow]; ring
      have ht3_le : |t| ^ 3 ≤ |t| ^ 2 := by
        calc |t| ^ 3 = |t| ^ 2 * |t| := by ring
          _ ≤ |t| ^ 2 * 1 := mul_le_mul_of_nonneg_left ht1 (sq_nonneg _)
          _ = |t| ^ 2 := mul_one _
      have hR2_sq : |R2| ≤ K2 * |t| ^ 2 :=
        le_trans hR2 (mul_le_mul_of_nonneg_left ht3_le (le_of_lt hK2_pos))
      calc |w| ≤ |(1 / 4) * Q * t ^ 2| + |R2| := htri
        _ ≤ (Q / 4) * |t| ^ 2 + K2 * |t| ^ 2 := by rw [h1]; exact add_le_add le_rfl hR2_sq
        _ = (Q / 4 + K2) * |t| ^ 2 := by ring
    have hw_half : |w| ≤ 1 / 2 := by
      have hδW : δ ≤ 1 / (2 * (Q / 4 + K2)) := min_le_right _ _
      have hQK_pos : 0 < Q / 4 + K2 := by linarith
      have h1 : (Q / 4 + K2) * |t| ^ 2 ≤ (Q / 4 + K2) * |t| :=
        mul_le_mul_of_nonneg_left ht2_le (le_of_lt hQK_pos)
      have h2 : (Q / 4 + K2) * |t| ≤ (Q / 4 + K2) * (1 / (2 * (Q / 4 + K2))) :=
        mul_le_mul_of_nonneg_left (le_trans (le_of_lt ht) hδW) (le_of_lt hQK_pos)
      have h3 : (Q / 4 + K2) * (1 / (2 * (Q / 4 + K2))) = 1 / 2 := by field_simp [ne_of_gt hQK_pos]
      linarith [hw_abs, h1, h2, h3]
    have hF_eq : qubitUhlmannFidelity x y = Real.sqrt (1 - w) := by
      dsimp only [qubitUhlmannFidelity]
      rw [hF2_eq]
      congr 1; dsimp only [w]; ring
    change |4 * (1 - qubitUhlmannFidelity x y) - (1 / 2) * Q * t ^ 2| ≤ C * |t| ^ 3
    rw [hF_eq]
    exact bures_four_one_minus_sqrt_bound rfl hw_half hw_abs hR2 ht1
  refine ⟨⟨C, δ, hδ_pos, hbound⟩, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
  let η : ℝ := min δ (ε / (C + 1))
  have hη_pos : 0 < η := lt_min hδ_pos (by positivity)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨η, hη_pos, fun t ht_ball ht_ne => ?_⟩
  have ht_ne0 : t ≠ 0 := by simpa using ht_ne
  have ht_abs : |t| < η := by simpa [Real.dist_eq] using ht_ball
  have ht_δ : |t| < δ := lt_of_lt_of_le ht_abs (min_le_left _ _)
  have ht_ε : |t| < ε / (C + 1) := lt_of_lt_of_le ht_abs (min_le_right _ _)
  have htsq_pos : 0 < t ^ 2 := sq_pos_of_ne_zero ht_ne0
  have h1 := hbound t ht_δ
  rw [Real.dist_eq]
  have hdiv_eq :
      qubitBuresDistance x (WithLp.toLp 2 (fun i => x i + t * v i)) / t ^ 2 - 1 / 2 * Q =
        (qubitBuresDistance x (WithLp.toLp 2 (fun i => x i + t * v i)) - 1 / 2 * Q * t ^ 2) / t ^ 2 := by
    field_simp [ne_of_gt htsq_pos]
  rw [hdiv_eq, abs_div, abs_of_pos htsq_pos, div_lt_iff₀ htsq_pos]
  have ht3_eq : |t| ^ 3 = |t| * t ^ 2 := by rw [pow_succ, sq_abs]; ring
  have hC_lt : C * |t| < ε := by
    have hlt1 : |t| * (C + 1) < ε := (lt_div_iff₀ (by linarith : 0 < C + 1)).mp ht_ε
    calc C * |t| ≤ (C + 1) * |t| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg t)
      _ = |t| * (C + 1) := mul_comm _ _
      _ < ε := hlt1
  calc |qubitBuresDistance x (WithLp.toLp 2 (fun i => x i + t * v i)) - 1 / 2 * Q * t ^ 2|
      ≤ C * |t| ^ 3 := h1
    _ = (C * |t|) * t ^ 2 := by rw [ht3_eq]; ring
    _ < ε * t ^ 2 := mul_lt_mul_of_pos_right hC_lt htsq_pos

/-- **Appendix C (p. 14 of arXiv:1010.3813v2)**:
For any discrete estimator `(p_a, x̂_a)` with empirical covariance matrix
`V_{ij} = ∑_a p_a (x̂_{a,i} - x_{0,i})(x̂_{a,j} - x_{0,j})`, the weighted covariance trace
`Tr(H V)` equals the expected quadratic form `∑_a p_a (x̂_a - x_0)ᵀ H (x̂_a - x_0)`. -/
theorem weighted_covariance_trace_eq_expectation {s d : ℕ}
    (H : Matrix (Fin d) (Fin d) ℝ) (p : Fin s → ℝ)
    (xhat : Fin s → Fin d → ℝ) (x₀ : Fin d → ℝ) :
    let V : Matrix (Fin d) (Fin d) ℝ :=
      Matrix.of fun i j => ∑ a : Fin s, p a * (xhat a i - x₀ i) * (xhat a j - x₀ j)
    (H * V).trace =
      ∑ a : Fin s, p a * ((fun i => xhat a i - x₀ i) ⬝ᵥ (H *ᵥ (fun i => xhat a i - x₀ i))) := by
  intro V
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, V, Matrix.of_apply,
    dotProduct, Matrix.mulVec, Finset.mul_sum]
  have hstep1 :
      ∑ i : Fin d, ∑ j : Fin d, ∑ a : Fin s,
          H i j * (p a * (xhat a j - x₀ j) * (xhat a i - x₀ i)) =
      ∑ a : Fin s, ∑ i : Fin d, ∑ j : Fin d,
          p a * ((xhat a i - x₀ i) * (H i j * (xhat a j - x₀ j))) := by
    have h1 : ∀ i : Fin d,
        ∑ j : Fin d, ∑ a : Fin s, H i j * (p a * (xhat a j - x₀ j) * (xhat a i - x₀ i)) =
        ∑ a : Fin s, ∑ j : Fin d, H i j * (p a * (xhat a j - x₀ j) * (xhat a i - x₀ i)) :=
      fun _ => Finset.sum_comm
    rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => by ring
  exact hstep1

end QatlibQuantumMeasurement.Papers.Yamagata11
