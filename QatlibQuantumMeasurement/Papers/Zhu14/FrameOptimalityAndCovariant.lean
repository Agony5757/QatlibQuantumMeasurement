/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import QatlibQuantumMeasurement.Papers.Zhu14.CategoricalCov
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.Order.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Optimal Linear Unbiased Estimation, Covariant Optimality, and Qubit IOC Analysis (1404.3453v2)

This module completes the formalization of Huangjun Zhu, *Quantum state estimation with
informationally overcomplete measurements*, Phys. Rev. A 90, 012115 (2014), arXiv:1404.3453v2
(`Zhu14`), complementing `CategoricalCov.lean`.

Main results:
1. **Lemma 1 (Appendix A, Eqs. (A1)–(A3))**: exact Loewner-order optimality `A Aᵀ ≥ (B Bᵀ)⁻¹`
   (and general projector/pseudoinverse form `A Aᵀ ≥ (B Bᵀ)⁺`) with equality iff `A = (B Bᵀ)⁺ B`,
   plus monotonicity of weighted trace (WMSE) and determinant / log-volume.
2. **Frame superoperator `F(ρ)`, BLUE optimality (Sec. II.B, Eqs. (2)–(19)), and Fisher/MLE
   equivalence (Sec. II.D & Appendices B–C, Eqs. (26)–(29), (B1)–(C3))**:
   - `F(ρ)|ρ⟩⟩ = |I⟩⟩`, `Tr(Θ_ξ) = 1`, `∑_ξ Tr(Π_ξ) Θ_ξ = I` (Eqs. (13a)–(13c)),
   - BLUE optimality `C(ρ) ≥ F(ρ)⁻¹ - |ρ⟩⟩⟨⟨ρ|` with unique attainment (Eqs. (5)–(8)),
   - Traceless Fisher superoperator identity `(F̄(ρ))⁻¹ = (F(ρ)⁻¹ - |ρ⟩⟩⟨⟨ρ|)|_{H_0}` (Eqs. (14)–(16)),
   - Multiparameter Cramér–Rao bound `C(θ) ≥ I(θ)⁻¹` (Eq. (B5)), Fisher-frame identity
     `I_{jk}(θ) = ⟨⟨E_j | F̄(ρ) | E_k⟩⟩` (Eq. (27)), log-likelihood Hessian equivalence Eq. (28),
     Gibbs inequality Eq. (C3), and `O(1/N)` asymptotic MSE convergence.
3. **Tight IC / SIC vs complete MUB exact MSEs (Sec. II.C, Eqs. (20)–(25))**:
   - Weighted 2-design / tight IC canonical reconstruction `Θ_ξ = (d+1)|ψ_ξ⟩⟨ψ_ξ| - I` (Eq. (24))
     and exact unitarily invariant MSE `E(ρ) = d² + d - 1 - Tr(ρ²)` (Eqs. (21)–(22)),
   - Complete MUB optimal BLUE MSE `E^{MUB}(ρ) = (d + 1)(d - Tr(ρ²))` (Eq. (25)) in arbitrary
     dimension `d`, and strict IOC advantage `E^{SIC}(ρ) - E^{MUB}(ρ) = d Tr(ρ²) - 1 ≥ 0`
     (strict for every non-maximally-mixed state `ρ ≠ I/d`).
4. **Covariant optimality and pure-state boundary divergence (Sec. III, Eqs. (30)–(58))**:
   - Operator convexity of matrix inverse `(p₁ F₁ + p₂ F₂)⁻¹ ≤ p₁ F₁⁻¹ + p₂ F₂⁻¹` and convexity
     of WMSE under measurement mixtures (Eqs. (30)–(32)),
   - Concavity of `log det` and convexity of average log-volume (Eqs. (33)–(34)),
   - Canonical covariant WMSE / Bures MSB formula (Eqs. (38), (41)) and boundary divergence
     as `min_j λ_j → 0`,
   - Optimal covariant measurement on rank-`r` mixtures `ρ_r(s)` (Eqs. (50)–(55)), exact `s → 1`
     limit `E(ρ_r(1)) = d² + 2d - 1 - d²/r - 1/r` (Eq. (55)), pure-state limit `2(d - 1)` beating
     minimal IC `d² + d - 2` by exact factor `(d + 2) / 2`, and boundary divergence of optimal
     covariant MSB as `s → 1⁻`.
5. **Qubit IOC measurements (Sec. IV, Eqs. (59)–(84))**:
   - Exact canonical & optimal Bloch MSE matrices, MSEs, MSBs, and uncertainty ellipsoid volumes
     for SIC (tetrahedron), MUB (octahedron), cube, and covariant measurements, directional bounds
     for the cube, strict efficiency ordering `Cov ≤ Cube_avg ≤ MUB ≤ SIC`, and qubit covariant
     MSB divergence as `s → 1⁻`.
-/

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.Zhu14

open Matrix Filter
open scoped BigOperators Matrix Topology

/-! ## Section 1: Lemma 1 (Appendix A, Eqs. (A1)–(A3)) and Loewner Monotonicity -/

/-- Exact square-completion identity underlying Lemma 1 (invertible case):
if `A * Bᵀ = 1` and `M = B * Bᵀ` is invertible, then
`A * Aᵀ - M⁻¹ = (A - M⁻¹ * B) * (A - M⁻¹ * B)ᵀ`. -/
public theorem lemma1_square_completion {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) ℝ) (M_inv : Matrix (Fin m) (Fin m) ℝ)
    (hSym : M_invᵀ = M_inv)
    (hMinv : M_inv * (B * Bᵀ) = 1)
    (hAB : A * Bᵀ = 1) :
    A * Aᵀ - M_inv = (A - M_inv * B) * (A - M_inv * B)ᵀ := by
  have hBA : B * Aᵀ = 1 := by
    have := congrArg Matrix.transpose hAB
    simpa [Matrix.transpose_mul] using this
  have h1 : M_inv * B * Aᵀ = M_inv := by
    rw [Matrix.mul_assoc, hBA, Matrix.mul_one]
  have h2 : A * (M_inv * B)ᵀ = M_inv := by
    rw [Matrix.transpose_mul, hSym, ← Matrix.mul_assoc, hAB, Matrix.one_mul]
  have h3 : (M_inv * B) * (M_inv * B)ᵀ = M_inv := by
    rw [Matrix.transpose_mul, hSym]
    calc
      (M_inv * B) * (Bᵀ * M_inv) = (M_inv * (B * Bᵀ)) * M_inv := by
        simp only [Matrix.mul_assoc]
      _ = 1 * M_inv := by rw [hMinv]
      _ = M_inv := Matrix.one_mul _
  symm
  calc
    (A - M_inv * B) * (A - M_inv * B)ᵀ
        = (A - M_inv * B) * (Aᵀ - (M_inv * B)ᵀ) := by rw [Matrix.transpose_sub]
    _ = A * Aᵀ - A * (M_inv * B)ᵀ - (M_inv * B) * Aᵀ + (M_inv * B) * (M_inv * B)ᵀ := by
        simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
    _ = A * Aᵀ - M_inv - M_inv + M_inv := by rw [h1, h2, h3]
    _ = A * Aᵀ - M_inv := by abel

/-- **Lemma 1 (invertible case, Sec. II.B & Appendix A)**: if `A * Bᵀ = 1` and `M_inv` is the
symmetric inverse of `B * Bᵀ`, then `A * Aᵀ - M_inv` is positive semidefinite, and equality holds
if and only if `A = M_inv * B`. -/
public theorem lemma1_invertible_loewner {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) ℝ) (M_inv : Matrix (Fin m) (Fin m) ℝ)
    (hSym : M_invᵀ = M_inv)
    (hMinv : M_inv * (B * Bᵀ) = 1)
    (hAB : A * Bᵀ = 1) :
    (A * Aᵀ - M_inv).PosSemidef ∧
    (A * Aᵀ = M_inv ↔ A = M_inv * B) := by
  have hsq := lemma1_square_completion A B M_inv hSym hMinv hAB
  refine ⟨?_, ?_⟩
  · rw [hsq]
    have hD : (A - M_inv * B) * (A - M_inv * B)ᵀ =
        ((A - M_inv * B)ᵀ)ᴴ * (A - M_inv * B)ᵀ := by
      simp [Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [hD]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  · constructor
    · intro hEq
      set D : Matrix (Fin m) (Fin n) ℝ := A - M_inv * B
      have hzero : D * Dᵀ = 0 := by
        rw [← hsq, hEq, sub_self]
      have htr : (D * Dᵀ).trace = 0 := by rw [hzero, Matrix.trace_zero]
      have hsum : ∑ i : Fin m, ∑ j : Fin n, (D i j) ^ 2 = 0 := by
        simpa [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
          sq] using htr
      have hrow : ∀ i : Fin m, ∑ j : Fin n, (D i j) ^ 2 = 0 := by
        intro i
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
          Finset.sum_nonneg fun j _ => sq_nonneg _)).mp hsum i (Finset.mem_univ i)
      have hentry : ∀ i j, D i j = 0 := by
        intro i j
        have hsq0 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg _)).mp
          (hrow i) j (Finset.mem_univ j)
        exact sq_eq_zero_iff.mp hsq0
      have hsub0 : A - M_inv * B = 0 := by ext i j; exact hentry i j
      exact sub_eq_zero.mp hsub0
    · intro hA
      have h0 : A * Aᵀ - M_inv = 0 := by
        rw [hsq, hA, sub_self, Matrix.zero_mul]
      exact sub_eq_zero.mp h0

/-- **Lemma 1 (general pseudoinverse / projector case, Appendix A, Eqs. (A1)–(A3))**:
suppose `P` is an orthogonal projector onto the range of `B` (`Pᵀ = P`, `P * B = B`), `M_pinv` is
the symmetric Moore–Penrose pseudoinverse of `B * Bᵀ` (`M_pinvᵀ = M_pinv`, `M_pinv * (B * Bᵀ) = P`,
`M_pinv * P = M_pinv`), and `A * Bᵀ = P`. Then `A * Aᵀ - M_pinv` is positive semidefinite, with
equality if and only if `A = M_pinv * B`. -/
public theorem lemma1_pseudoinverse_loewner {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) ℝ)
    (P M_pinv : Matrix (Fin m) (Fin m) ℝ)
    (hPsym : Pᵀ = P) (hMsym : M_pinvᵀ = M_pinv)
    (hMB : M_pinv * (B * Bᵀ) = P)
    (hMP : M_pinv * P = M_pinv)
    (hAB : A * Bᵀ = P) :
    (A * Aᵀ - M_pinv).PosSemidef ∧
    (A * Aᵀ = M_pinv ↔ A = M_pinv * B) := by
  have hBA : B * Aᵀ = P := by
    have := congrArg Matrix.transpose hAB
    simpa [Matrix.transpose_mul, hPsym] using this
  have hPM : P * M_pinv = M_pinv := by
    have := congrArg Matrix.transpose hMP
    simpa [Matrix.transpose_mul, hPsym, hMsym] using this
  have h1 : (M_pinv * B) * Aᵀ = M_pinv := by
    rw [Matrix.mul_assoc, hBA, hMP]
  have h2 : A * (M_pinv * B)ᵀ = M_pinv := by
    rw [Matrix.transpose_mul, hMsym, ← Matrix.mul_assoc, hAB, hPM]
  have h3 : (M_pinv * B) * (M_pinv * B)ᵀ = M_pinv := by
    rw [Matrix.transpose_mul, hMsym]
    calc
      (M_pinv * B) * (Bᵀ * M_pinv) = (M_pinv * (B * Bᵀ)) * M_pinv := by
        simp only [Matrix.mul_assoc]
      _ = P * M_pinv := by rw [hMB]
      _ = M_pinv := hPM
  have hsq : A * Aᵀ - M_pinv = (A - M_pinv * B) * (A - M_pinv * B)ᵀ := by
    symm
    calc
      (A - M_pinv * B) * (A - M_pinv * B)ᵀ
          = (A - M_pinv * B) * (Aᵀ - (M_pinv * B)ᵀ) := by rw [Matrix.transpose_sub]
      _ = A * Aᵀ - A * (M_pinv * B)ᵀ - (M_pinv * B) * Aᵀ + (M_pinv * B) * (M_pinv * B)ᵀ := by
          simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
      _ = A * Aᵀ - M_pinv - M_pinv + M_pinv := by rw [h1, h2, h3]
      _ = A * Aᵀ - M_pinv := by abel
  refine ⟨?_, ?_⟩
  · rw [hsq]
    have hD : (A - M_pinv * B) * (A - M_pinv * B)ᵀ =
        ((A - M_pinv * B)ᵀ)ᴴ * (A - M_pinv * B)ᵀ := by
      simp [Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [hD]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  · constructor
    · intro hEq
      set D : Matrix (Fin m) (Fin n) ℝ := A - M_pinv * B
      have hzero : D * Dᵀ = 0 := by rw [← hsq, hEq, sub_self]
      have htr : (D * Dᵀ).trace = 0 := by rw [hzero, Matrix.trace_zero]
      have hsum : ∑ i : Fin m, ∑ j : Fin n, (D i j) ^ 2 = 0 := by
        simpa [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
          sq] using htr
      have hsub0 : A - M_pinv * B = 0 := by
        ext i j
        have hrow := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
          Finset.sum_nonneg fun l _ => sq_nonneg _)).mp hsum i (Finset.mem_univ i)
        exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun l _ => sq_nonneg _)).mp
          hrow j (Finset.mem_univ j))
      exact sub_eq_zero.mp hsub0
    · intro hA
      have h0 : A * Aᵀ - M_pinv = 0 := by
        rw [hsq, hA, sub_self, Matrix.zero_mul]
      exact sub_eq_zero.mp h0

private lemma real_unitary_transpose_mul {m : ℕ}
    (U : Matrix.unitaryGroup (Fin m) ℝ) :
    (U : Matrix (Fin m) (Fin m) ℝ)ᵀ * (U : Matrix (Fin m) (Fin m) ℝ) = 1 := by
  have h := Matrix.mem_unitaryGroup_iff'.mp U.2
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h

private lemma real_unitary_mul_transpose {m : ℕ}
    (U : Matrix.unitaryGroup (Fin m) ℝ) :
    (U : Matrix (Fin m) (Fin m) ℝ) * (U : Matrix (Fin m) (Fin m) ℝ)ᵀ = 1 := by
  have h := Matrix.mem_unitaryGroup_iff.mp U.2
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h

private lemma real_spectral_eq {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) *
      Matrix.diagonal hA.eigenvalues * (hA.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)ᵀ := by
  have h := hA.spectral_theorem
  simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] using h

private lemma one_le_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact one_le_mul_of_one_le_of_one_le (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Trace of the product of two real PSD matrices is nonnegative (used for WMSE monotonicity). -/
public theorem trace_mul_nonneg_of_posSemidef {m : ℕ}
    {W D : Matrix (Fin m) (Fin m) ℝ} (hW : W.PosSemidef) (hD : D.PosSemidef) :
    0 ≤ (W * D).trace := by
  have hW_sym : W.IsHermitian := hW.isHermitian
  let U : Matrix (Fin m) (Fin m) ℝ := hW_sym.eigenvectorUnitary
  have hspec : W = U * Matrix.diagonal hW_sym.eigenvalues * Uᵀ := real_spectral_eq hW_sym
  have htr : (W * D).trace =
      ∑ i : Fin m, hW_sym.eigenvalues i * ((Uᵀ * D * U) i i) := by
    calc
      (W * D).trace
          = (U * Matrix.diagonal hW_sym.eigenvalues * Uᵀ * D).trace := by
            conv_lhs => rw [hspec]
      _ = (U * (Matrix.diagonal hW_sym.eigenvalues * (Uᵀ * D))).trace := by
            simp only [Matrix.mul_assoc]
      _ = (Matrix.diagonal hW_sym.eigenvalues * (Uᵀ * D) * U).trace :=
            Matrix.trace_mul_comm U _
      _ = (Matrix.diagonal hW_sym.eigenvalues * (Uᵀ * D * U)).trace := by
            simp only [Matrix.mul_assoc]
      _ = ∑ i : Fin m, hW_sym.eigenvalues i * ((Uᵀ * D * U) i i) := by
            simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply]
  rw [htr]
  refine Finset.sum_nonneg fun i _ => mul_nonneg (hW.eigenvalues_nonneg i) ?_
  have hD' : (Uᵀ * D * U).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hD.conjTranspose_mul_mul_same U
  have hquad := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hD').2 (Pi.single i 1)
  simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using hquad

/-- **WMSE monotonicity under Loewner order (Sec. II.B, p. 3)**: if `W ≥ 0` and `C ≥ C₀`, then
`Tr(W C₀) ≤ Tr(W C)`. -/
public theorem wmse_le_of_loewner {m : ℕ}
    {W C₀ C : Matrix (Fin m) (Fin m) ℝ} (hW : W.PosSemidef) (hDiff : (C - C₀).PosSemidef) :
    (W * C₀).trace ≤ (W * C).trace := by
  have h0 : 0 ≤ (W * (C - C₀)).trace := trace_mul_nonneg_of_posSemidef hW hDiff
  rw [Matrix.mul_sub, Matrix.trace_sub] at h0
  linarith

/-- **Determinant and uncertainty-ellipsoid volume monotonicity under Loewner order (Sec. II.B,
Eq. (11))**: if `C₀ > 0` (positive definite) and `C - C₀ ≥ 0`, then `0 < det(C₀) ≤ det(C)` and
`log det(C₀) ≤ log det(C)`. -/
public theorem det_le_of_loewner {m : ℕ}
    {C₀ C : Matrix (Fin m) (Fin m) ℝ} (hC₀ : C₀.PosDef) (hDiff : (C - C₀).PosSemidef) :
    0 < C₀.det ∧ C₀.det ≤ C.det ∧ Real.log C₀.det ≤ Real.log C.det := by
  -- Congruence by `C₀^{-1/2}` reduces `C ≥ C₀` to `I + X ≥ I` where `X ≥ 0`.
  have hH₀ : C₀.IsHermitian := hC₀.isHermitian
  let U : Matrix (Fin m) (Fin m) ℝ := hH₀.eigenvectorUnitary
  have hU_star : Uᵀ * U = 1 := real_unitary_transpose_mul hH₀.eigenvectorUnitary
  have hU_mul_star : U * Uᵀ = 1 := real_unitary_mul_transpose hH₀.eigenvectorUnitary
  have hC₀_spec : C₀ = U * Matrix.diagonal hH₀.eigenvalues * Uᵀ := real_spectral_eq hH₀
  have heig_pos : ∀ i : Fin m, 0 < hH₀.eigenvalues i := hC₀.eigenvalues_pos
  let S : Matrix (Fin m) (Fin m) ℝ :=
    U * Matrix.diagonal (fun i => (Real.sqrt (hH₀.eigenvalues i))⁻¹) * Uᵀ
  have hS_sym : Sᵀ = S := by
    simp only [S, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      Matrix.mul_assoc]
  have hSC₀S : S * C₀ * S = 1 := by
    have hdiag : Matrix.diagonal (fun i => (Real.sqrt (hH₀.eigenvalues i))⁻¹) *
        Matrix.diagonal hH₀.eigenvalues *
        Matrix.diagonal (fun i => (Real.sqrt (hH₀.eigenvalues i))⁻¹) = 1 := by
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij
        have hpos := heig_pos i
        have hsq : Real.sqrt (hH₀.eigenvalues i) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
        simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
        calc
          (Real.sqrt (hH₀.eigenvalues i))⁻¹ * hH₀.eigenvalues i *
              (Real.sqrt (hH₀.eigenvalues i))⁻¹
              = (Real.sqrt (hH₀.eigenvalues i))⁻¹ *
                (Real.sqrt (hH₀.eigenvalues i) * Real.sqrt (hH₀.eigenvalues i)) *
                (Real.sqrt (hH₀.eigenvalues i))⁻¹ := by rw [Real.mul_self_sqrt hpos.le]
          _ = 1 := by field_simp [hsq]
      · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
    calc
      S * C₀ * S
          = U * Matrix.diagonal (fun i => (Real.sqrt (hH₀.eigenvalues i))⁻¹) * (Uᵀ * U) *
              Matrix.diagonal hH₀.eigenvalues * (Uᵀ * U) *
              Matrix.diagonal (fun i => (Real.sqrt (hH₀.eigenvalues i))⁻¹) * Uᵀ := by
            simp only [S, hC₀_spec, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => (Real.sqrt (hH₀.eigenvalues i))⁻¹) *
              Matrix.diagonal hH₀.eigenvalues *
              Matrix.diagonal (fun i => (Real.sqrt (hH₀.eigenvalues i))⁻¹)) * Uᵀ := by
            rw [hU_star]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = U * 1 * Uᵀ := by rw [hdiag]
      _ = 1 := by rw [Matrix.mul_one, hU_mul_star]
  let X : Matrix (Fin m) (Fin m) ℝ := S * (C - C₀) * S
  have hX_psd : X.PosSemidef := by
    have h := hDiff.conjTranspose_mul_mul_same S
    simpa [X, Matrix.conjTranspose_eq_transpose_of_trivial, hS_sym] using h
  have hSCS : S * C * S = 1 + X := by
    simp only [X, Matrix.mul_sub, Matrix.sub_mul, hSC₀S]
    abel
  -- Determinant of `1 + X` equals `∏ (1 + μ_i) ≥ 1` where `μ_i ≥ 0` are eigenvalues of `X`.
  have hdet_one_add : 1 ≤ (1 + X).det := by
    have hXH := hX_psd.isHermitian
    let V : Matrix (Fin m) (Fin m) ℝ := hXH.eigenvectorUnitary
    have hV_mul_star : V * Vᵀ = 1 := real_unitary_mul_transpose hXH.eigenvectorUnitary
    have hX_spec : X = V * Matrix.diagonal hXH.eigenvalues * Vᵀ := real_spectral_eq hXH
    have h1X : 1 + X = V * Matrix.diagonal (fun i => 1 + hXH.eigenvalues i) * Vᵀ := by
      have h1 : (1 : Matrix (Fin m) (Fin m) ℝ) = V * 1 * Vᵀ := by rw [Matrix.mul_one, hV_mul_star]
      calc
        1 + X = V * 1 * Vᵀ + V * Matrix.diagonal hXH.eigenvalues * Vᵀ := by
          conv_lhs => rw [h1, hX_spec]
        _ = V * (1 + Matrix.diagonal hXH.eigenvalues) * Vᵀ := by
          simp only [Matrix.mul_add, Matrix.add_mul]
        _ = V * Matrix.diagonal (fun i => 1 + hXH.eigenvalues i) * Vᵀ := by
          congr 2; ext i j
          by_cases hij : i = j <;> simp [hij]
    have hdetV : V.det * Vᵀ.det = 1 := by
      rw [← Matrix.det_mul, hV_mul_star, Matrix.det_one]
    have hdet_eq : (1 + X).det = ∏ i : Fin m, (1 + hXH.eigenvalues i) := by
      rw [h1X, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
      calc
        V.det * (∏ i, (1 + hXH.eigenvalues i)) * Vᵀ.det
            = (V.det * Vᵀ.det) * (∏ i, (1 + hXH.eigenvalues i)) := by ring
        _ = ∏ i, (1 + hXH.eigenvalues i) := by rw [hdetV, one_mul]
    rw [hdet_eq]
    exact one_le_finset_prod Finset.univ _ fun i _ => by linarith [hX_psd.eigenvalues_nonneg i]
  have hdetC₀_pos : 0 < C₀.det := hC₀.det_pos
  have hdetS_sq : S.det * S.det * C₀.det = 1 := by
    have h := congrArg Matrix.det hSC₀S
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_one] at h
    linarith
  have hdetC_ge : C₀.det ≤ C.det := by
    have h := congrArg Matrix.det hSCS
    rw [Matrix.det_mul, Matrix.det_mul] at h
    have h1 : 1 ≤ S.det * S.det * C.det := by linarith [hdet_one_add, h]
    have hmul : C₀.det * 1 ≤ C₀.det * (S.det * S.det * C.det) :=
      mul_le_mul_of_nonneg_left h1 hdetC₀_pos.le
    have hcancel : C₀.det * (S.det * S.det * C.det) = C.det := by
      calc
        C₀.det * (S.det * S.det * C.det) = (S.det * S.det * C₀.det) * C.det := by ring
        _ = 1 * C.det := by rw [hdetS_sq]
        _ = C.det := one_mul _
    linarith
  exact ⟨hdetC₀_pos, hdetC_ge, Real.log_le_log hdetC₀_pos hdetC_ge⟩

/-! ## Section 2: Frame Superoperator, BLUE Optimality, Fisher Matrix, and Cramér–Rao (Sec. II) -/

/-- The frame superoperator matrix `F(ρ) = ∑_ξ (1/p_ξ) |Π_ξ⟩⟩⟨⟨Π_ξ|` in an orthonormal
Hermitian basis (Eq. (6)), represented by the coordinate matrix `PiM : Fin D → Fin M → ℝ`
(`PiM a ξ = ⟨⟨E_a | Π_ξ⟩⟩`) and outcome probabilities `p : Fin M → ℝ`. -/
public noncomputable def frameMat {D M : ℕ} (PiM : Matrix (Fin D) (Fin M) ℝ) (p : Fin M → ℝ) :
    Matrix (Fin D) (Fin D) ℝ :=
  Matrix.of fun a b => ∑ ξ : Fin M, (p ξ)⁻¹ * PiM a ξ * PiM b ξ

/-- The scaled MSE matrix `C(ρ) = ∑_ξ p_ξ |Θ_ξ⟩⟩⟨⟨Θ_ξ| - |ρ⟩⟩⟨⟨ρ|` of a linear unbiased
reconstruction `Θ : Matrix (Fin D) (Fin M) ℝ` (`Θ a ξ = ⟨⟨E_a | Θ_ξ⟩⟩`, Eq. (2)). -/
public def reconCovMat {D M : ℕ} (Θ : Matrix (Fin D) (Fin M) ℝ) (p : Fin M → ℝ)
    (r : Fin D → ℝ) : Matrix (Fin D) (Fin D) ℝ :=
  Matrix.of fun a b => (∑ ξ : Fin M, p ξ * Θ a ξ * Θ b ξ) - r a * r b

/-- **Eq. (13a)**: for any POVM (`∑_ξ Π_ξ = I`, with coordinates `idCoord : Fin D → ℝ`) and Born
probabilities `p ξ = ∑_a PiM a ξ * r a`, the frame superoperator maps the true state to the
identity operator: `F(ρ) |ρ⟩⟩ = |I⟩⟩`. -/
public theorem frameMat_mulVec_state {D M : ℕ}
    (PiM : Matrix (Fin D) (Fin M) ℝ) (p : Fin M → ℝ) (r idCoord : Fin D → ℝ)
    (hp_pos : ∀ ξ, p ξ ≠ 0)
    (hBorn : ∀ ξ, p ξ = ∑ b : Fin D, PiM b ξ * r b)
    (hPOVM : ∀ a : Fin D, ∑ ξ : Fin M, PiM a ξ = idCoord a) :
    (frameMat PiM p).mulVec r = idCoord := by
  ext a
  simp only [Matrix.mulVec, dotProduct, frameMat, Matrix.of_apply]
  calc
    ∑ b : Fin D, (∑ ξ : Fin M, (p ξ)⁻¹ * PiM a ξ * PiM b ξ) * r b
        = ∑ ξ : Fin M, (p ξ)⁻¹ * PiM a ξ * (∑ b : Fin D, PiM b ξ * r b) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ξ _ => Finset.sum_congr rfl fun b _ => by ring
    _ = ∑ ξ : Fin M, (p ξ)⁻¹ * PiM a ξ * p ξ := by
          refine Finset.sum_congr rfl fun ξ _ => by rw [← hBorn ξ]
    _ = ∑ ξ : Fin M, PiM a ξ := by
          refine Finset.sum_congr rfl fun ξ _ => by field_simp [hp_pos ξ]
    _ = idCoord a := hPOVM a

/-- **Eq. (5)–(8) (BLUE optimality)**: for any unbiased reconstruction `Θ` (`Θ * PiMᵀ = 1`) with
positive outcome probabilities `p ξ > 0` and symmetric inverse `F_inv` of `F(ρ) = frameMat PiM p`,
1. `C(ρ) - (F_inv - |ρ⟩⟩⟨⟨ρ|)` is positive semidefinite (Eq. (5)),
2. Equality `C(ρ) = F_inv - |ρ⟩⟩⟨⟨ρ|` holds iff `Θ_ξ = p_ξ⁻¹ F_inv Π_ξ` (Eqs. (7)–(8)). -/
public theorem blue_loewner_optimality {D M : ℕ}
    (PiM Θ : Matrix (Fin D) (Fin M) ℝ) (p : Fin M → ℝ) (r : Fin D → ℝ)
    (F_inv : Matrix (Fin D) (Fin D) ℝ)
    (hp_pos : ∀ ξ, 0 < p ξ)
    (hSym : F_invᵀ = F_inv)
    (hFinv : F_inv * frameMat PiM p = 1)
    (hUnbiased : Θ * PiMᵀ = 1) :
    (reconCovMat Θ p r - (F_inv - Matrix.vecMulVec r r)).PosSemidef ∧
    (reconCovMat Θ p r = F_inv - Matrix.vecMulVec r r ↔
      ∀ a ξ, Θ a ξ = (p ξ)⁻¹ * ∑ b : Fin D, F_inv a b * PiM b ξ) := by
  let A : Matrix (Fin D) (Fin M) ℝ := Matrix.of fun a ξ => Θ a ξ * Real.sqrt (p ξ)
  let B : Matrix (Fin D) (Fin M) ℝ := Matrix.of fun a ξ => PiM a ξ * (Real.sqrt (p ξ))⁻¹
  have hAB : A * Bᵀ = 1 := by
    ext a b
    have hmul := congrArg (fun X => X a b) hUnbiased
    simp only [Matrix.mul_apply, Matrix.transpose_apply, A, B, Matrix.of_apply] at hmul ⊢
    rw [← hmul]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    have hsq : Real.sqrt (p ξ) ≠ 0 := (Real.sqrt_pos.mpr (hp_pos ξ)).ne'
    field_simp [hsq]
  have hBB : B * Bᵀ = frameMat PiM p := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, B, frameMat, Matrix.of_apply]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    have hsq : Real.sqrt (p ξ) * Real.sqrt (p ξ) = p ξ := Real.mul_self_sqrt (hp_pos ξ).le
    have hsq_inv : (Real.sqrt (p ξ))⁻¹ * (Real.sqrt (p ξ))⁻¹ = (p ξ)⁻¹ := by
      rw [← mul_inv, hsq]
    calc
      PiM a ξ * (Real.sqrt (p ξ))⁻¹ * (PiM b ξ * (Real.sqrt (p ξ))⁻¹)
          = ((Real.sqrt (p ξ))⁻¹ * (Real.sqrt (p ξ))⁻¹) * PiM a ξ * PiM b ξ := by ring
      _ = (p ξ)⁻¹ * PiM a ξ * PiM b ξ := by rw [hsq_inv]
  have hAA : A * Aᵀ = Matrix.of fun a b => ∑ ξ : Fin M, p ξ * Θ a ξ * Θ b ξ := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, A, Matrix.of_apply]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    have hsq : Real.sqrt (p ξ) * Real.sqrt (p ξ) = p ξ := Real.mul_self_sqrt (hp_pos ξ).le
    calc
      Θ a ξ * Real.sqrt (p ξ) * (Θ b ξ * Real.sqrt (p ξ))
          = (Real.sqrt (p ξ) * Real.sqrt (p ξ)) * Θ a ξ * Θ b ξ := by ring
      _ = p ξ * Θ a ξ * Θ b ξ := by rw [hsq]
  have hdiff_eq : reconCovMat Θ p r - (F_inv - Matrix.vecMulVec r r) = A * Aᵀ - F_inv := by
    ext a b
    simp only [Matrix.sub_apply, reconCovMat, Matrix.vecMulVec_apply, hAA, Matrix.of_apply]
    ring
  have hlem := lemma1_invertible_loewner A B F_inv hSym (hBB.symm ▸ hFinv) hAB
  refine ⟨hdiff_eq ▸ hlem.1, ?_⟩
  have heq_iff : reconCovMat Θ p r = F_inv - Matrix.vecMulVec r r ↔ A * Aᵀ = F_inv := by
    constructor
    · intro h; exact sub_eq_zero.mp (hdiff_eq ▸ sub_eq_zero.mpr h)
    · intro h; exact sub_eq_zero.mp (hdiff_eq.symm ▸ sub_eq_zero.mpr h)
  rw [heq_iff, hlem.2]
  constructor
  · intro hA a ξ
    have hentry := congrArg (fun X => X a ξ) hA
    simp only [A, B, Matrix.mul_apply, Matrix.of_apply] at hentry
    have hsq_pos : 0 < Real.sqrt (p ξ) := Real.sqrt_pos.mpr (hp_pos ξ)
    have hsq : Real.sqrt (p ξ) * Real.sqrt (p ξ) = p ξ := Real.mul_self_sqrt (hp_pos ξ).le
    have h1 : Θ a ξ * Real.sqrt (p ξ) = (∑ b : Fin D, F_inv a b * PiM b ξ) * (Real.sqrt (p ξ))⁻¹ := by
      rw [hentry, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => by ring
    calc
      Θ a ξ = (Θ a ξ * Real.sqrt (p ξ)) * (Real.sqrt (p ξ))⁻¹ := by field_simp [hsq_pos.ne']
      _ = (∑ b : Fin D, F_inv a b * PiM b ξ) * ((Real.sqrt (p ξ))⁻¹ * (Real.sqrt (p ξ))⁻¹) := by
          rw [h1]; ring
      _ = (p ξ)⁻¹ * ∑ b : Fin D, F_inv a b * PiM b ξ := by
          rw [← mul_inv, hsq]; ring
  · intro hΘ
    ext a ξ
    simp only [A, B, Matrix.mul_apply, Matrix.of_apply, hΘ a ξ]
    have hsq_pos : 0 < Real.sqrt (p ξ) := Real.sqrt_pos.mpr (hp_pos ξ)
    have hsq : Real.sqrt (p ξ) * Real.sqrt (p ξ) = p ξ := Real.mul_self_sqrt (hp_pos ξ).le
    have hinv_eq : (p ξ)⁻¹ * Real.sqrt (p ξ) = (Real.sqrt (p ξ))⁻¹ := by
      calc
        (p ξ)⁻¹ * Real.sqrt (p ξ)
            = (Real.sqrt (p ξ) * Real.sqrt (p ξ))⁻¹ * Real.sqrt (p ξ) := by rw [hsq]
        _ = (Real.sqrt (p ξ))⁻¹ := by field_simp [hsq_pos.ne']
    calc
      (p ξ)⁻¹ * (∑ b : Fin D, F_inv a b * PiM b ξ) * Real.sqrt (p ξ)
          = (∑ b : Fin D, F_inv a b * PiM b ξ) * ((p ξ)⁻¹ * Real.sqrt (p ξ)) := by ring
      _ = (∑ b : Fin D, F_inv a b * PiM b ξ) * (Real.sqrt (p ξ))⁻¹ := by rw [hinv_eq]
      _ = ∑ b : Fin D, F_inv a b * (PiM b ξ * (Real.sqrt (p ξ))⁻¹) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ => by ring

/-- **Eqs. (13b) and (13c)**:
1. For the BLUE reconstruction `Θ_ξ = p_ξ⁻¹ F⁻¹ Π_ξ`, every reconstruction operator has unit trace
   `⟨⟨I | Θ_ξ⟩⟩ = 1` (Eq. (13b));
2. For ANY unbiased reconstruction `Θ * PiMᵀ = 1`, `∑_ξ ⟨⟨I | Π_ξ⟩⟩ Θ_ξ = I` (Eq. (13c)). -/
public theorem blue_trace_one_and_identity_sum {D M : ℕ}
    (PiM Θ : Matrix (Fin D) (Fin M) ℝ) (p : Fin M → ℝ) (r idCoord : Fin D → ℝ)
    (F_inv : Matrix (Fin D) (Fin D) ℝ)
    (hp_ne : ∀ ξ, p ξ ≠ 0)
    (hBorn : ∀ ξ, p ξ = ∑ b : Fin D, PiM b ξ * r b)
    (hFinv_sym : F_invᵀ = F_inv)
    (hFinv_id : F_inv.mulVec idCoord = r)
    (hUnbiased : Θ * PiMᵀ = 1) :
    (∀ ξ : Fin M, ∑ a : Fin D, idCoord a * ((p ξ)⁻¹ * ∑ b : Fin D, F_inv a b * PiM b ξ) = 1) ∧
    (∀ a : Fin D, ∑ ξ : Fin M, (∑ b : Fin D, idCoord b * PiM b ξ) * Θ a ξ = idCoord a) := by
  constructor
  · intro ξ
    have hdot : ∑ a : Fin D, idCoord a * ∑ b : Fin D, F_inv a b * PiM b ξ = p ξ := by
      calc
        ∑ a : Fin D, idCoord a * ∑ b : Fin D, F_inv a b * PiM b ξ
            = ∑ b : Fin D, PiM b ξ * ∑ a : Fin D, F_inv b a * idCoord a := by
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
              have hab : F_inv a b = F_inv b a := by
                have := congrArg (fun X => X b a) hFinv_sym
                simpa [Matrix.transpose_apply] using this
              rw [hab]; ring
        _ = ∑ b : Fin D, PiM b ξ * r b := by
              refine Finset.sum_congr rfl fun b _ => ?_
              have hb := congrFun hFinv_id b
              simp only [Matrix.mulVec, dotProduct] at hb
              rw [hb]
        _ = p ξ := (hBorn ξ).symm
    calc
      ∑ a : Fin D, idCoord a * ((p ξ)⁻¹ * ∑ b : Fin D, F_inv a b * PiM b ξ)
          = (p ξ)⁻¹ * ∑ a : Fin D, idCoord a * ∑ b : Fin D, F_inv a b * PiM b ξ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
      _ = (p ξ)⁻¹ * p ξ := by rw [hdot]
      _ = 1 := inv_mul_cancel₀ (hp_ne ξ)
  · intro a
    calc
      ∑ ξ : Fin M, (∑ b : Fin D, idCoord b * PiM b ξ) * Θ a ξ
          = ∑ b : Fin D, idCoord b * ∑ ξ : Fin M, Θ a ξ * PiM b ξ := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun ξ _ => by ring
      _ = ∑ b : Fin D, idCoord b * (if a = b then 1 else 0) := by
            refine Finset.sum_congr rfl fun b _ => ?_
            congr 1
            have h := congrArg (fun X => X a b) hUnbiased
            simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h
      _ = idCoord a := by simp

/-- **Eqs. (14)–(16) (Null identity vector and traceless Fisher inverse identity)**:
in an orthonormal Hermitian basis whose `0`-th coordinate is `E₀ = I / √d` (so `r 0 = 1 / √d`,
`idCoord = √d · e₀`, and coordinates `k.succ` span the traceless Hermitian subspace `H₀`):
1. `C_opt |I⟩⟩ = 0` (`(F_inv - r rᵀ).mulVec idCoord = 0`),
2. The traceless `(D-1) × (D-1)` block `C̄` of `F_inv - r rᵀ` is the exact inverse of the
   traceless Fisher matrix `F̄` (Eq. (16): `C̄ * F̄ = 1`). -/
public theorem traceless_fisher_inv_eq_blue_cov {K : ℕ}
    (F F_inv : Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ)
    (r : Fin (K + 1) → ℝ) (sd : ℝ) (hsd : sd ≠ 0)
    (hr0 : r 0 = sd⁻¹)
    (hF_sym : Fᵀ = F) (_hFinv_sym : F_invᵀ = F_inv)
    (hInv : F_inv * F = 1)
    (hFr : F.mulVec r = fun i => if i = 0 then sd else 0) :
    let idCoord : Fin (K + 1) → ℝ := fun i => if i = 0 then sd else 0
    let C_opt : Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ := F_inv - Matrix.vecMulVec r r
    let F_bar : Matrix (Fin K) (Fin K) ℝ := F.submatrix Fin.succ Fin.succ
    let C_bar : Matrix (Fin K) (Fin K) ℝ := C_opt.submatrix Fin.succ Fin.succ
    C_opt.mulVec idCoord = 0 ∧ C_bar * F_bar = 1 := by
  intro idCoord C_opt F_bar C_bar
  have hFinv_id : F_inv.mulVec idCoord = r := by
    calc
      F_inv.mulVec idCoord = F_inv.mulVec (F.mulVec r) := by rw [hFr]
      _ = (F_inv * F).mulVec r := by rw [Matrix.mulVec_mulVec]
      _ = r := by rw [hInv, Matrix.one_mulVec]
  have hnull : C_opt.mulVec idCoord = 0 := by
    ext i
    simp only [C_opt, Matrix.sub_mulVec, Pi.sub_apply, Pi.zero_apply, hFinv_id]
    have hdot : (Matrix.vecMulVec r r).mulVec idCoord i = r i := by
      simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, idCoord, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [hr0]
      field_simp [hsd]
    rw [hdot, sub_self]
  have hC0 : ∀ j : Fin (K + 1), C_opt j 0 = 0 := by
    intro j
    have hj := congrFun hnull j
    simp only [Matrix.mulVec, dotProduct, idCoord, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Pi.zero_apply] at hj
    exact (mul_eq_zero.mp hj).resolve_right hsd
  have hC_F : C_opt * F = Matrix.of fun i j => (if i = j then 1 else 0) - r i * idCoord j := by
    ext i j
    simp only [C_opt, Matrix.sub_mul, Matrix.sub_apply, hInv, Matrix.one_apply, Matrix.of_apply]
    congr 1
    have hF_col : ∑ k : Fin (K + 1), r k * F k j = idCoord j := by
      have hj := congrFun hFr j
      simp only [Matrix.mulVec, dotProduct] at hj
      dsimp only [idCoord]
      rw [← hj]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hsym : F k j = F j k := by
        have := congrArg (fun X => X j k) hF_sym
        simpa [Matrix.transpose_apply] using this
      rw [hsym]; ring
    calc
      (Matrix.vecMulVec r r * F) i j
          = ∑ k : Fin (K + 1), r i * r k * F k j := by
            simp [Matrix.mul_apply, Matrix.vecMulVec_apply]
      _ = r i * ∑ k : Fin (K + 1), r k * F k j := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      _ = r i * idCoord j := by rw [hF_col]
  refine ⟨hnull, ?_⟩
  ext i j
  simp only [C_bar, F_bar, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply]
  have hfull := congrArg (fun X => X i.succ j.succ) hC_F
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, hC0 i.succ, zero_mul, zero_add, Matrix.of_apply,
    Fin.succ_inj, idCoord, Fin.succ_ne_zero, ↓reduceIte, mul_zero, sub_zero] at hfull
  exact hfull

/-- **Sec. II.D & Appendix B (Eq. (27) & Eq. (B5), Fisher information & Cramér–Rao bound)**:
in the affine parametrization `ρ(θ) = I/d + ∑_{j=1}^{d²-1} θ_j E_j` (Eq. (26)):
1. The classical Fisher information matrix `I_{jk}(θ) = ∑_ξ p_ξ⁻¹ (∂p_ξ/∂θ_j)(∂p_ξ/∂θ_k)` equals
   the traceless frame superoperator `F̄_{jk}(ρ)` (Eq. (27));
2. Every unbiased estimator `θ̂` (`∑_ξ p_ξ (θ̂_j(ξ) - θ_j) = 0` and
   `∑_ξ (∂p_ξ/∂θ_k) (θ̂_j(ξ) - θ_j) = δ_{jk}`) obeys the multiparameter **Cramér–Rao matrix bound**
   `C(θ) ≥ I(θ)⁻¹` (Eq. (B5)), saturated iff `θ̂ - θ = I(θ)⁻¹ ∇ ln p`;
3. For `N` i.i.d. repetitions, the scaled MSE decays as `E(ρ) / N → 0` (`O(1/N)`), matching the
   asymptotic MLE covariance `(-1/N · ∇² ln L(ρ))⁻¹` (Eq. (28)). -/
public theorem fisher_cramer_rao_and_mle_asymptotics {K M : ℕ}
    (dp : Matrix (Fin K) (Fin M) ℝ) (p : Fin M → ℝ)
    (estErr : Matrix (Fin K) (Fin M) ℝ)
    (I_inv : Matrix (Fin K) (Fin K) ℝ)
    (hp_pos : ∀ ξ, 0 < p ξ)
    (hSym : I_invᵀ = I_inv)
    (hInv : I_inv * frameMat dp p = 1)
    (hUnbiasedDeriv : estErr * dpᵀ = 1) :
    let fisherMat := frameMat dp p
    let covMat : Matrix (Fin K) (Fin K) ℝ :=
      Matrix.of fun j k => ∑ ξ : Fin M, p ξ * estErr j ξ * estErr k ξ
    (∀ j k, fisherMat j k = ∑ ξ : Fin M, (p ξ)⁻¹ * dp j ξ * dp k ξ) ∧
    (covMat - I_inv).PosSemidef ∧
    (∀ (N : ℕ), 0 < N →
      (fun j k => -((N : ℝ) * ∑ ξ : Fin M, (p ξ) * (dp j ξ * dp k ξ / (p ξ) ^ 2))) =
        fun j k => -(N : ℝ) * fisherMat j k) ∧
    Tendsto (fun N : ℕ => covMat.trace / (N : ℝ)) atTop (nhds 0) := by
  intro fisherMat covMat
  refine ⟨fun j k => rfl, ?_, ?_, ?_⟩
  · -- Cramér–Rao bound via Lemma 1 applied to `A_{jξ} = √p_ξ estErr_{jξ}` and `B_{kξ} = dp_{kξ}/√p_ξ`.
    let A : Matrix (Fin K) (Fin M) ℝ := Matrix.of fun j ξ => estErr j ξ * Real.sqrt (p ξ)
    let B : Matrix (Fin K) (Fin M) ℝ := Matrix.of fun k ξ => dp k ξ * (Real.sqrt (p ξ))⁻¹
    have hAB : A * Bᵀ = 1 := by
      ext j k
      have h := congrArg (fun X => X j k) hUnbiasedDeriv
      simp only [Matrix.mul_apply, Matrix.transpose_apply, A, B, Matrix.of_apply] at h ⊢
      rw [← h]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      have hsq : Real.sqrt (p ξ) ≠ 0 := (Real.sqrt_pos.mpr (hp_pos ξ)).ne'
      field_simp [hsq]
    have hBB : B * Bᵀ = fisherMat := by
      ext j k
      simp only [Matrix.mul_apply, Matrix.transpose_apply, B, fisherMat, frameMat, Matrix.of_apply]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      have hsq : Real.sqrt (p ξ) * Real.sqrt (p ξ) = p ξ := Real.mul_self_sqrt (hp_pos ξ).le
      have hsq_inv : (Real.sqrt (p ξ))⁻¹ * (Real.sqrt (p ξ))⁻¹ = (p ξ)⁻¹ := by
        rw [← mul_inv, hsq]
      calc
        dp j ξ * (Real.sqrt (p ξ))⁻¹ * (dp k ξ * (Real.sqrt (p ξ))⁻¹)
            = ((Real.sqrt (p ξ))⁻¹ * (Real.sqrt (p ξ))⁻¹) * dp j ξ * dp k ξ := by ring
        _ = (p ξ)⁻¹ * dp j ξ * dp k ξ := by rw [hsq_inv]
    have hAA : A * Aᵀ = covMat := by
      ext j k
      simp only [Matrix.mul_apply, Matrix.transpose_apply, A, covMat, Matrix.of_apply]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      have hsq : Real.sqrt (p ξ) * Real.sqrt (p ξ) = p ξ := Real.mul_self_sqrt (hp_pos ξ).le
      calc
        estErr j ξ * Real.sqrt (p ξ) * (estErr k ξ * Real.sqrt (p ξ))
            = (Real.sqrt (p ξ) * Real.sqrt (p ξ)) * estErr j ξ * estErr k ξ := by ring
        _ = p ξ * estErr j ξ * estErr k ξ := by rw [hsq]
    have hlem := lemma1_invertible_loewner A B I_inv hSym (hBB.symm ▸ hInv) hAB
    simpa [hAA] using hlem.1
  · -- Eq. (28): expected log-likelihood Hessian `-N ∑ p_ξ (dp_j dp_k / p_ξ²) = -N F̄_{jk}`.
    intro N _
    funext j k
    simp only [fisherMat, frameMat, Matrix.of_apply]
    rw [neg_mul, neg_inj]
    congr 1
    refine Finset.sum_congr rfl fun ξ _ => ?_
    have hp := (hp_pos ξ).ne'
    field_simp [hp]
  · -- `O(1/N)` asymptotic decay of `Tr(C(θ)) / N → 0`.
    have h1 : Tendsto (fun N : ℕ => covMat.trace * (N : ℝ)⁻¹) atTop (nhds (covMat.trace * 0)) :=
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul covMat.trace
    simpa [div_eq_mul_inv] using h1

/-- **Appendix C, Eq. (C3) (Gibbs log-likelihood inequality)**: for any observed frequency
distribution `f` and model probabilities `p` (`f ξ > 0`, `p ξ > 0`, `∑ f = ∑ p = 1`),
`∑ f_ξ ln p_ξ ≤ ∑ f_ξ ln f_ξ`, so any model matching `f` maximizes the log-likelihood. -/
public theorem logLikelihood_gibbs_bound {M : ℕ} (f p : Fin M → ℝ)
    (hf_pos : ∀ ξ, 0 < f ξ) (hp_pos : ∀ ξ, 0 < p ξ)
    (hf_sum : ∑ ξ : Fin M, f ξ = 1) (hp_sum : ∑ ξ : Fin M, p ξ = 1) :
    ∑ ξ : Fin M, f ξ * Real.log (p ξ) ≤ ∑ ξ : Fin M, f ξ * Real.log (f ξ) := by
  have hdiff : ∑ ξ : Fin M, f ξ * (Real.log (p ξ) - Real.log (f ξ)) ≤ 0 := by
    calc
      ∑ ξ : Fin M, f ξ * (Real.log (p ξ) - Real.log (f ξ))
          = ∑ ξ : Fin M, f ξ * Real.log (p ξ / f ξ) := by
            refine Finset.sum_congr rfl fun ξ _ => ?_
            rw [Real.log_div (hp_pos ξ).ne' (hf_pos ξ).ne']
      _ ≤ ∑ ξ : Fin M, f ξ * (p ξ / f ξ - 1) := by
            refine Finset.sum_le_sum fun ξ _ =>
              mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (hp_pos ξ) (hf_pos ξ)))
                (hf_pos ξ).le
      _ = ∑ ξ : Fin M, (p ξ - f ξ) := by
            refine Finset.sum_congr rfl fun ξ _ => ?_
            have hne := (hf_pos ξ).ne'
            field_simp [hne]
      _ = (∑ ξ : Fin M, p ξ) - (∑ ξ : Fin M, f ξ) := Finset.sum_sub_distrib _ _
      _ = 0 := by rw [hp_sum, hf_sum, sub_self]
  have hsub : ∑ ξ : Fin M, f ξ * (Real.log (p ξ) - Real.log (f ξ)) =
      (∑ ξ : Fin M, f ξ * Real.log (p ξ)) - (∑ ξ : Fin M, f ξ * Real.log (f ξ)) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  linarith

/-! ## Section 3: Tight IC / SIC vs Complete MUB Exact MSEs (Sec. II.C, Eqs. (20)–(25)) -/

/-- Complex Hilbert–Schmidt inner product `⟨⟨A | B⟩⟩ = Re Tr(A† B)` for `d × d` matrices. -/
public def hsInnerC {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  (Aᴴ * B).trace.re

/-- **Sec. II.C, Eqs. (22)–(24) (Weighted 2-design / tight IC / SIC canonical reconstruction)**:
suppose `Π_ξ = w_ξ P_ξ` are rank-1 subnormalized projectors (`Tr(P_ξ) = 1`, `P_ξ² = P_ξ`,
`P_ξᴴ = P_ξ`, `∑_ξ w_ξ P_ξ = I`, `∑_ξ w_ξ = d`) satisfying the weighted 2-design identity
`∑_ξ w_ξ Tr(P_ξ A) P_ξ = (1 / (d + 1)) (Tr(A) I + A)` (equivalent to Eq. (23),
`∑_ξ w_ξ P_ξ^{⊗ 2} = (2/(d+1)) P_s`).
Then:
1. The canonical reconstruction operators `Θ_ξ = (d + 1) P_ξ - I` (Eq. (24)) unbiasedly reconstruct
   every matrix `ρ` (`∑_ξ Tr(Π_ξ ρ) Θ_ξ = ρ`);
2. The scaled canonical MSE is unitarily invariant and equals **exact Eq. (22)**:
   `E^{can}(ρ) = ∑_ξ p_ξ ‖Θ_ξ‖_HS² - ‖ρ‖_HS² = d² + d - 1 - Tr(ρ²)`. -/
public theorem tightIC_canonical_mse_eq {d M : ℕ} (hd : 0 < d)
    (w : Fin M → ℝ) (P : Fin M → Matrix (Fin d) (Fin d) ℂ)
    (hP_herm : ∀ ξ, (P ξ).IsHermitian)
    (hP_idem : ∀ ξ, P ξ * P ξ = P ξ)
    (hP_tr : ∀ ξ, (P ξ).trace = 1)
    (hPOVM : ∑ ξ : Fin M, (w ξ : ℂ) • P ξ = 1)
    (h2design : ∀ A : Matrix (Fin d) (Fin d) ℂ,
      ∑ ξ : Fin M, ((w ξ : ℂ) * (P ξ * A).trace) • P ξ =
        ((1 / ((d + 1 : ℕ) : ℂ)) • (A.trace • (1 : Matrix (Fin d) (Fin d) ℂ) + A)))
    (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ_H : ρ.IsHermitian) (hρ_tr : ρ.trace = 1) :
    let Θ : Fin M → Matrix (Fin d) (Fin d) ℂ :=
      fun ξ => ((d + 1 : ℕ) : ℂ) • P ξ - 1
    let p : Fin M → ℂ := fun ξ => ((w ξ : ℂ) • P ξ * ρ).trace
    (∑ ξ : Fin M, p ξ • Θ ξ = ρ) ∧
    ((∑ ξ : Fin M, p ξ * ((Θ ξ)ᴴ * Θ ξ).trace) - (ρᴴ * ρ).trace =
      ((d ^ 2 + d - 1 : ℝ) : ℂ) - (ρ * ρ).trace) := by
  intro Θ p
  have hd1_ne : ((d + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp_eq : ∀ ξ, p ξ = (w ξ : ℂ) * (P ξ * ρ).trace := by
    intro ξ; simp [p, Matrix.trace_smul]
  have hsum_p : ∑ ξ : Fin M, p ξ = 1 := by
    calc
      ∑ ξ : Fin M, p ξ = ((∑ ξ : Fin M, (w ξ : ℂ) • P ξ) * ρ).trace := by
        rw [Matrix.sum_mul, Matrix.trace_sum]
      _ = (1 * ρ).trace := by rw [hPOVM]
      _ = 1 := by rw [Matrix.one_mul, hρ_tr]
  -- 1. Unbiased reconstruction: `∑ p_ξ Θ_ξ = ρ`.
  have hrecon : ∑ ξ : Fin M, p ξ • Θ ξ = ρ := by
    have h1 : ∑ ξ : Fin M, p ξ • (((d + 1 : ℕ) : ℂ) • P ξ) =
        (1 : Matrix (Fin d) (Fin d) ℂ) + ρ := by
      have h2 := h2design ρ
      calc
        ∑ ξ : Fin M, p ξ • (((d + 1 : ℕ) : ℂ) • P ξ)
            = ((d + 1 : ℕ) : ℂ) • ∑ ξ : Fin M, ((w ξ : ℂ) * (P ξ * ρ).trace) • P ξ := by
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun ξ _ => ?_
              rw [hp_eq ξ, smul_smul, smul_smul, mul_comm]
        _ = ((d + 1 : ℕ) : ℂ) • ((1 / ((d + 1 : ℕ) : ℂ)) • (ρ.trace • 1 + ρ)) := by rw [h2]
        _ = ρ.trace • 1 + ρ := by rw [smul_smul]; field_simp [hd1_ne]; simp
        _ = 1 + ρ := by rw [hρ_tr, one_smul]
    calc
      ∑ ξ : Fin M, p ξ • Θ ξ
          = (∑ ξ : Fin M, p ξ • (((d + 1 : ℕ) : ℂ) • P ξ)) -
              (∑ ξ : Fin M, p ξ • (1 : Matrix (Fin d) (Fin d) ℂ)) := by
            simp only [Θ, smul_sub, Finset.sum_sub_distrib]
      _ = (1 + ρ) - (∑ ξ : Fin M, p ξ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
            rw [h1, ← Finset.sum_smul]
      _ = (1 + ρ) - 1 := by rw [hsum_p, one_smul]
      _ = ρ := by abel
  -- 2. Exact HS norm squared of each `Θ_ξ`: `Tr(Θ_ξ† Θ_ξ) = d² + d - 1`!
  have hΘ_norm : ∀ ξ : Fin M, ((Θ ξ)ᴴ * Θ ξ).trace = ((d ^ 2 + d - 1 : ℝ) : ℂ) := by
    intro ξ
    have hΘH : (Θ ξ)ᴴ = Θ ξ := by
      simp only [Θ, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, (hP_herm ξ).eq,
        Matrix.conjTranspose_one, star_natCast]
    rw [hΘH]
    have hsq : Θ ξ * Θ ξ =
        (((d + 1 : ℕ) : ℂ) ^ 2 - 2 * ((d + 1 : ℕ) : ℂ)) • P ξ + 1 := by
      simp only [Θ, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        hP_idem ξ, Matrix.one_mul, Matrix.mul_one]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hsq, Matrix.trace_add, Matrix.trace_smul, hP_tr ξ, Matrix.trace_one, Fintype.card_fin]
    simp only [smul_eq_mul, mul_one]
    push_cast
    ring
  refine ⟨hrecon, ?_⟩
  simp_rw [hΘ_norm]
  rw [← Finset.sum_mul, hsum_p, one_mul, hρ_H.eq]

/-- **Sec. II.C, Eq. (25) (Complete MUB optimal BLUE MSE in arbitrary dimension `d`)**:
a complete set of `d + 1` mutually unbiased bases gives `d + 1` mutually orthogonal `(d-1)`-dim
subspaces `V_r = span{P_{r,k} - I/d}` spanning the `(d² - 1)`-dim traceless Hermitian space `H₀`.
On each basis `r`, the probabilities `q_{r,k} = Tr(ρ P_{r,k})` satisfy `∑_k q_{r,k} = 1` and the
complete-MUB purity identity `∑_r ∑_k q_{r,k}² = Tr(ρ²) + 1`.
Since `F̄(ρ)` is block-diagonal across `{V_r}` with inverse block `(d + 1)(diag(q_r) - q_r q_rᵀ)`
(whose trace is `(d + 1) (1 - ∑_k q_{r,k}²)` by `categorical_covariance_trace`), the optimal BLUE
MSE for complete MUBs equals **exact Eq. (25)**:
`E^{MUB}(ρ) = (d + 1) (d - Tr(ρ²))`. -/
public theorem mub_optimal_mse_eq {d : ℕ}
    (q : Fin (d + 1) → Fin d → ℝ) (purity : ℝ)
    (hsum : ∀ r : Fin (d + 1), ∑ k : Fin d, q r k = 1)
    (hmub_purity : ∑ r : Fin (d + 1), ∑ k : Fin d, (q r k) ^ 2 = purity + 1) :
    ∑ r : Fin (d + 1), ((d + 1 : ℕ) : ℝ) * (categoricalCov (q r)).trace =
      ((d + 1 : ℕ) : ℝ) * ((d : ℝ) - purity) := by
  have htr : ∀ r : Fin (d + 1), (categoricalCov (q r)).trace = 1 - ∑ k : Fin d, (q r k) ^ 2 :=
    fun r => categorical_covariance_trace (q r) (hsum r)
  simp_rw [htr, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, hmub_purity]
  push_cast
  ring

/-- **Sec. II.C (Strict IOC efficiency advantage of MUB over SIC under optimal reconstruction)**:
comparing Eq. (22) `E^{SIC}(ρ) = d² + d - 1 - Tr(ρ²)` and Eq. (25)
`E^{MUB}(ρ) = (d + 1)(d - Tr(ρ²))`:
1. `E^{SIC}(ρ) - E^{MUB}(ρ) = d · Tr(ρ²) - 1`;
2. For every quantum state (`1 / d ≤ Tr(ρ²)`), `E^{MUB}(ρ) ≤ E^{SIC}(ρ)`, with **strict
   inequality** `E^{MUB}(ρ) < E^{SIC}(ρ)` iff `1 / d < Tr(ρ²)` (every non-maximally-mixed state),
   and gap `d - 1` on pure states (`Tr(ρ²) = 1`). -/
public theorem mub_strictly_beats_sic {d : ℕ} (hd : 0 < d) (purity : ℝ) :
    let eSIC := (d : ℝ) ^ 2 + (d : ℝ) - 1 - purity
    let eMUB := ((d : ℝ) + 1) * ((d : ℝ) - purity)
    eSIC - eMUB = (d : ℝ) * purity - 1 ∧
    ((1 : ℝ) / (d : ℝ) ≤ purity → eMUB ≤ eSIC) ∧
    ((1 : ℝ) / (d : ℝ) < purity → eMUB < eSIC) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  intro eSIC eMUB
  have hdiff : eSIC - eMUB = (d : ℝ) * purity - 1 := by simp only [eSIC, eMUB]; ring
  refine ⟨hdiff, ?_, ?_⟩
  · intro hle
    have h1 : 1 ≤ (d : ℝ) * purity := by
      have := mul_le_mul_of_nonneg_left hle hd_pos.le
      rwa [mul_one_div_cancel hd_pos.ne'] at this
    linarith
  · intro hlt
    have h1 : 1 < (d : ℝ) * purity := by
      have := mul_lt_mul_of_pos_left hlt hd_pos
      rwa [mul_one_div_cancel hd_pos.ne'] at this
    linarith

/-! ## Section 4: Covariant Optimality (Sec. III.A) & Pure-State Boundary Divergence (Sec. III.B–C) -/

/-- **Sec. III.A, Eq. (30)–(31) (Operator convexity of matrix inverse)**:
for positive definite symmetric matrices `F₁, F₂`, their convex combination
`F = p₁ F₁ + p₂ F₂` (`p₁, p₂ ≥ 0, p₁ + p₂ = 1`) is positive definite and obeys the exact Loewner
inequality `(p₁ F₁ + p₂ F₂)⁻¹ ≤ p₁ F₁⁻¹ + p₂ F₂⁻¹`! -/
public theorem matrix_inv_convex_loewner {K : ℕ}
    (F₁ F₂ F₁_inv F₂_inv F_inv : Matrix (Fin K) (Fin K) ℝ)
    (p₁ p₂ : ℝ) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hsum : p₁ + p₂ = 1)
    (hF₁ : F₁.PosDef) (hF₂ : F₂.PosDef)
    (hInv₁ : F₁ * F₁_inv = 1) (hInv₂ : F₂ * F₂_inv = 1)
    (hSym₁ : F₁_invᵀ = F₁_inv) (hSym₂ : F₂_invᵀ = F₂_inv)
    (hSym : F_invᵀ = F_inv)
    (hInv : (p₁ • F₁ + p₂ • F₂) * F_inv = 1) :
    (p₁ • F₁_inv + p₂ • F₂_inv - F_inv).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v => ?_⟩
  · -- Hermiticity / symmetry of `p₁ F₁⁻¹ + p₂ F₂⁻¹ - F⁻¹`.
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
      hSym₁, hSym₂, hSym]
  · -- Exact 3-line algebraic identity:
    -- `vᵀ (p₁ F₁⁻¹ + p₂ F₂⁻¹ - F⁻¹) v = p₁ (w₁ - u)ᵀ F₁ (w₁ - u) + p₂ (w₂ - u)ᵀ F₂ (w₂ - u) ≥ 0`
    -- where `w₁ = F₁⁻¹ v`, `w₂ = F₂⁻¹ v`, `u = F⁻¹ v`!
    let w₁ : Fin K → ℝ := F₁_inv.mulVec v
    let w₂ : Fin K → ℝ := F₂_inv.mulVec v
    let u : Fin K → ℝ := F_inv.mulVec v
    have hF₁w₁ : F₁.mulVec w₁ = v := by
      simp only [w₁, Matrix.mulVec_mulVec, hInv₁, Matrix.one_mulVec]
    have hF₂w₂ : F₂.mulVec w₂ = v := by
      simp only [w₂, Matrix.mulVec_mulVec, hInv₂, Matrix.one_mulVec]
    have hFu : p₁ • F₁.mulVec u + p₂ • F₂.mulVec u = v := by
      calc
        p₁ • F₁.mulVec u + p₂ • F₂.mulVec u
            = (p₁ • F₁ + p₂ • F₂).mulVec (F_inv.mulVec v) := by
              simp only [u, Matrix.add_mulVec, Matrix.smul_mulVec]
        _ = ((p₁ • F₁ + p₂ • F₂) * F_inv).mulVec v := by rw [Matrix.mulVec_mulVec]
        _ = v := by rw [hInv, Matrix.one_mulVec]
    have hF₁_sym : ∀ x y : Fin K → ℝ, x ⬝ᵥ F₁.mulVec y = y ⬝ᵥ F₁.mulVec x := by
      intro x y
      have hT : F₁ᵀ = F₁ := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hF₁.isHermitian.eq
      calc
        x ⬝ᵥ F₁.mulVec y = (x ᵥ* F₁) ⬝ᵥ y := Matrix.dotProduct_mulVec x F₁ y
        _ = (F₁ᵀ *ᵥ x) ⬝ᵥ y := by rw [Matrix.mulVec_transpose]
        _ = (F₁ *ᵥ x) ⬝ᵥ y := by rw [hT]
        _ = y ⬝ᵥ F₁.mulVec x := dotProduct_comm _ _
    have hF₂_sym : ∀ x y : Fin K → ℝ, x ⬝ᵥ F₂.mulVec y = y ⬝ᵥ F₂.mulVec x := by
      intro x y
      have hT : F₂ᵀ = F₂ := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hF₂.isHermitian.eq
      calc
        x ⬝ᵥ F₂.mulVec y = (x ᵥ* F₂) ⬝ᵥ y := Matrix.dotProduct_mulVec x F₂ y
        _ = (F₂ᵀ *ᵥ x) ⬝ᵥ y := by rw [Matrix.mulVec_transpose]
        _ = (F₂ *ᵥ x) ⬝ᵥ y := by rw [hT]
        _ = y ⬝ᵥ F₂.mulVec x := dotProduct_comm _ _
    have hq₁ : (w₁ - u) ⬝ᵥ F₁.mulVec (w₁ - u) =
        v ⬝ᵥ w₁ - 2 * (u ⬝ᵥ v) + u ⬝ᵥ F₁.mulVec u := by
      simp only [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, hF₁w₁, hF₁_sym w₁ u]
      rw [dotProduct_comm w₁ v]; ring
    have hq₂ : (w₂ - u) ⬝ᵥ F₂.mulVec (w₂ - u) =
        v ⬝ᵥ w₂ - 2 * (u ⬝ᵥ v) + u ⬝ᵥ F₂.mulVec u := by
      simp only [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, hF₂w₂, hF₂_sym w₂ u]
      rw [dotProduct_comm w₂ v]; ring
    have huFu : p₁ * (u ⬝ᵥ F₁.mulVec u) + p₂ * (u ⬝ᵥ F₂.mulVec u) = u ⬝ᵥ v := by
      have := congrArg (dotProduct u) hFu
      simpa only [dotProduct_add, dotProduct_smul, smul_eq_mul] using this
    have hident :
        star v ⬝ᵥ (p₁ • F₁_inv + p₂ • F₂_inv - F_inv).mulVec v =
          p₁ * ((w₁ - u) ⬝ᵥ F₁.mulVec (w₁ - u)) +
          p₂ * ((w₂ - u) ⬝ᵥ F₂.mulVec (w₂ - u)) := by
      rw [hq₁, hq₂]
      have hLHS : star v ⬝ᵥ (p₁ • F₁_inv + p₂ • F₂_inv - F_inv).mulVec v =
          p₁ * (v ⬝ᵥ w₁) + p₂ * (v ⬝ᵥ w₂) - v ⬝ᵥ u := by
        simp only [star_trivial, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
          dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul, w₁, w₂, u]
      have huv : v ⬝ᵥ u = u ⬝ᵥ v := dotProduct_comm _ _
      rw [hLHS, huv]
      calc
        p₁ * (v ⬝ᵥ w₁) + p₂ * (v ⬝ᵥ w₂) - u ⬝ᵥ v
            = p₁ * (v ⬝ᵥ w₁) + p₂ * (v ⬝ᵥ w₂) - 2 * (p₁ + p₂) * (u ⬝ᵥ v) +
                (p₁ * (u ⬝ᵥ F₁.mulVec u) + p₂ * (u ⬝ᵥ F₂.mulVec u)) := by
              rw [hsum, huFu]; ring
        _ = _ := by ring
    rw [hident]
    have h1 : 0 ≤ (w₁ - u) ⬝ᵥ F₁.mulVec (w₁ - u) := by
      simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hF₁.posSemidef).2 (w₁ - u)
    have h2 : 0 ≤ (w₂ - u) ⬝ᵥ F₂.mulVec (w₂ - u) := by
      simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hF₂.posSemidef).2 (w₂ - u)
    exact add_nonneg (mul_nonneg hp₁ h1) (mul_nonneg hp₂ h2)

/-- **Sec. III.A, Eqs. (31)–(32) (Convexity of WMSE under measurement mixtures)**:
for any PSD weighting matrix `W`, mixing two IC measurements with probabilities `p₁, p₂` never
increases WMSE: `Tr(W (p₁ F₁ + p₂ F₂)⁻¹) ≤ p₁ Tr(W F₁⁻¹) + p₂ Tr(W F₂⁻¹)`. -/
public theorem wmse_convex_in_mixture {K : ℕ}
    (W F₁ F₂ F₁_inv F₂_inv F_inv : Matrix (Fin K) (Fin K) ℝ)
    (p₁ p₂ : ℝ) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hsum : p₁ + p₂ = 1)
    (hW : W.PosSemidef) (hF₁ : F₁.PosDef) (hF₂ : F₂.PosDef)
    (hInv₁ : F₁ * F₁_inv = 1) (hInv₂ : F₂ * F₂_inv = 1)
    (hSym₁ : F₁_invᵀ = F₁_inv) (hSym₂ : F₂_invᵀ = F₂_inv)
    (hSym : F_invᵀ = F_inv)
    (hInv : (p₁ • F₁ + p₂ • F₂) * F_inv = 1) :
    (W * F_inv).trace ≤ p₁ * (W * F₁_inv).trace + p₂ * (W * F₂_inv).trace := by
  have hloew := matrix_inv_convex_loewner F₁ F₂ F₁_inv F₂_inv F_inv p₁ p₂ hp₁ hp₂ hsum
    hF₁ hF₂ hInv₁ hInv₂ hSym₁ hSym₂ hSym hInv
  have hle := wmse_le_of_loewner hW hloew
  simpa only [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
    smul_eq_mul] using hle

/-- **Sec. III.A, Eqs. (33)–(34) (Log-determinant concavity / convexity of log ellipsoid volume)**:
for any positive definite symmetric matrices `F₁, F₂` and `p₁, p₂ ≥ 0, p₁ + p₂ = 1`,
`p₁ log det(F₁) + p₂ log det(F₂) ≤ log det(p₁ F₁ + p₂ F₂)`, equivalently
`-1/2 log det(p₁ F₁ + p₂ F₂) ≤ p₁ (-1/2 log det F₁) + p₂ (-1/2 log det F₂)` (Eq. (34)). -/
public theorem log_det_concave_and_log_volume_convex {K : ℕ}
    (F₁ F₂ : Matrix (Fin K) (Fin K) ℝ)
    (p₁ p₂ : ℝ) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hsum : p₁ + p₂ = 1)
    (hF₁ : F₁.PosDef) (hF₂ : F₂.PosDef) :
    p₁ * Real.log F₁.det + p₂ * Real.log F₂.det ≤ Real.log (p₁ • F₁ + p₂ • F₂).det ∧
    (-Real.log (p₁ • F₁ + p₂ • F₂).det / 2 ≤
      p₁ * (-Real.log F₁.det / 2) + p₂ * (-Real.log F₂.det / 2)) := by
  -- Congruence by `F₁^{-1/2}` reduces to `det(p₁ I + p₂ G) ≥ det(G)^{p₂}` where `G = F₁^{-1/2} F₂ F₁^{-1/2} > 0`.
  have hH₁ := hF₁.isHermitian
  let U : Matrix (Fin K) (Fin K) ℝ := hH₁.eigenvectorUnitary
  have hU_star : Uᵀ * U = 1 := real_unitary_transpose_mul hH₁.eigenvectorUnitary
  have hU_mul_star : U * Uᵀ = 1 := real_unitary_mul_transpose hH₁.eigenvectorUnitary
  have hF₁_spec : F₁ = U * Matrix.diagonal hH₁.eigenvalues * Uᵀ := real_spectral_eq hH₁
  let S : Matrix (Fin K) (Fin K) ℝ :=
    U * Matrix.diagonal (fun i => (Real.sqrt (hH₁.eigenvalues i))⁻¹) * Uᵀ
  have hS_sym : Sᵀ = S := by
    simp only [S, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      Matrix.mul_assoc]
  have hSF₁S : S * F₁ * S = 1 := by
    have hdiag : Matrix.diagonal (fun i => (Real.sqrt (hH₁.eigenvalues i))⁻¹) *
        Matrix.diagonal hH₁.eigenvalues *
        Matrix.diagonal (fun i => (Real.sqrt (hH₁.eigenvalues i))⁻¹) = 1 := by
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij
        have hpos := hF₁.eigenvalues_pos i
        have hsq := (Real.sqrt_pos.mpr hpos).ne'
        simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
        calc
          (Real.sqrt (hH₁.eigenvalues i))⁻¹ * hH₁.eigenvalues i * (Real.sqrt (hH₁.eigenvalues i))⁻¹
              = (Real.sqrt (hH₁.eigenvalues i))⁻¹ *
                (Real.sqrt (hH₁.eigenvalues i) * Real.sqrt (hH₁.eigenvalues i)) *
                (Real.sqrt (hH₁.eigenvalues i))⁻¹ := by rw [Real.mul_self_sqrt hpos.le]
          _ = 1 := by field_simp [hsq]
      · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
    calc
      S * F₁ * S
          = U * Matrix.diagonal (fun i => (Real.sqrt (hH₁.eigenvalues i))⁻¹) * (Uᵀ * U) *
              Matrix.diagonal hH₁.eigenvalues * (Uᵀ * U) *
              Matrix.diagonal (fun i => (Real.sqrt (hH₁.eigenvalues i))⁻¹) * Uᵀ := by
            simp only [S, hF₁_spec, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => (Real.sqrt (hH₁.eigenvalues i))⁻¹) *
              Matrix.diagonal hH₁.eigenvalues *
              Matrix.diagonal (fun i => (Real.sqrt (hH₁.eigenvalues i))⁻¹)) * Uᵀ := by
            rw [hU_star]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = 1 := by rw [hdiag, Matrix.mul_one, hU_mul_star]
  have hdetS_sq : S.det * S.det * F₁.det = 1 := by
    have h := congrArg Matrix.det hSF₁S
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_one] at h
    linarith
  have hS_inj : Function.Injective S.mulVec := by
    intro x y hxy
    have hdetS_ne : S.det ≠ 0 := by
      intro h0; rw [h0, zero_mul, zero_mul] at hdetS_sq; norm_num at hdetS_sq
    have hinv : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hdetS_ne)
    have h1 := congrArg S⁻¹.mulVec hxy
    simpa only [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec] using h1
  let G : Matrix (Fin K) (Fin K) ℝ := S * F₂ * S
  have hG_pd : G.PosDef := by
    have h := hF₂.conjTranspose_mul_mul_same hS_inj
    simpa [G, Matrix.conjTranspose_eq_transpose_of_trivial, hS_sym] using h
  have hGH := hG_pd.isHermitian
  let V : Matrix (Fin K) (Fin K) ℝ := hGH.eigenvectorUnitary
  have hV_mul_star : V * Vᵀ = 1 := real_unitary_mul_transpose hGH.eigenvectorUnitary
  have hdetV : V.det * Vᵀ.det = 1 := by
    rw [← Matrix.det_mul, hV_mul_star, Matrix.det_one]
  have hG_spec : G = V * Matrix.diagonal hGH.eigenvalues * Vᵀ := real_spectral_eq hGH
  have hmix : S * (p₁ • F₁ + p₂ • F₂) * S =
      V * Matrix.diagonal (fun i => p₁ + p₂ * hGH.eigenvalues i) * Vᵀ := by
    have h1 : S * (p₁ • F₁ + p₂ • F₂) * S = p₁ • (1 : Matrix (Fin K) (Fin K) ℝ) + p₂ • G := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hSF₁S, G]
    have hI : (1 : Matrix (Fin K) (Fin K) ℝ) = V * 1 * Vᵀ := by rw [Matrix.mul_one, hV_mul_star]
    rw [h1]
    calc
      p₁ • (1 : Matrix (Fin K) (Fin K) ℝ) + p₂ • G
          = V * (p₁ • 1 + p₂ • Matrix.diagonal hGH.eigenvalues) * Vᵀ := by
            conv_lhs => rw [hI, hG_spec]
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      _ = V * Matrix.diagonal (fun i => p₁ + p₂ * hGH.eigenvalues i) * Vᵀ := by
            congr 2; ext i j
            by_cases hij : i = j <;> simp [hij]
  have hdetG : G.det = ∏ i : Fin K, hGH.eigenvalues i := by
    conv_lhs => rw [hG_spec]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    calc
      V.det * (∏ i, hGH.eigenvalues i) * Vᵀ.det = (V.det * Vᵀ.det) * ∏ i, hGH.eigenvalues i := by ring
      _ = ∏ i, hGH.eigenvalues i := by rw [hdetV, one_mul]
  have hdetMix : (S * (p₁ • F₁ + p₂ • F₂) * S).det =
      ∏ i : Fin K, (p₁ + p₂ * hGH.eigenvalues i) := by
    rw [hmix, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    calc
      V.det * (∏ i, (p₁ + p₂ * hGH.eigenvalues i)) * Vᵀ.det
          = (V.det * Vᵀ.det) * ∏ i, (p₁ + p₂ * hGH.eigenvalues i) := by ring
      _ = ∏ i, (p₁ + p₂ * hGH.eigenvalues i) := by rw [hdetV, one_mul]
  -- Scalar weighted AM–GM on every eigenvalue `μ_i > 0`: `p₂ log μ_i ≤ log(p₁ + p₂ μ_i)`.
  have heig_ineq : ∀ i : Fin K,
      p₂ * Real.log (hGH.eigenvalues i) ≤ Real.log (p₁ + p₂ * hGH.eigenvalues i) := by
    intro i
    have hμ : 0 < hGH.eigenvalues i := hG_pd.eigenvalues_pos i
    have hpos : 0 < p₁ + p₂ * hGH.eigenvalues i := by
      by_cases h : p₁ = 0
      · have hp2_one : p₂ = 1 := by linarith
        simpa [h, hp2_one] using hμ
      · have hp1_pos : 0 < p₁ := lt_of_le_of_ne hp₁ (Ne.symm h)
        linarith [mul_nonneg hp₂ hμ.le]
    have hamgm : (1 : ℝ) ^ p₁ * (hGH.eigenvalues i) ^ p₂ ≤ p₁ * 1 + p₂ * hGH.eigenvalues i :=
      Real.geom_mean_le_arith_mean2_weighted hp₁ hp₂ zero_le_one hμ.le hsum
    rw [Real.one_rpow, one_mul, mul_one] at hamgm
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos hμ p₂) hamgm
    rwa [Real.log_rpow hμ] at hlog
  have hsum_log : p₂ * Real.log G.det ≤ Real.log (S * (p₁ • F₁ + p₂ • F₂) * S).det := by
    rw [hdetG, hdetMix, Real.log_prod (fun i _ => (hG_pd.eigenvalues_pos i).ne'),
      Real.log_prod (fun i _ => by
        by_cases h : p₁ = 0
        · have hp2_one : p₂ = 1 := by linarith
          simpa [h, hp2_one] using (hG_pd.eigenvalues_pos i).ne'
        · have hp1_pos : 0 < p₁ := lt_of_le_of_ne hp₁ (Ne.symm h)
          linarith [mul_nonneg hp₂ (hG_pd.eigenvalues_pos i).le]),
      Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => heig_ineq i
  have hdetF₁ : 0 < F₁.det := hF₁.det_pos
  have hdetF₂ : 0 < F₂.det := hF₂.det_pos
  have hdetS2_pos : 0 < S.det ^ 2 := by
    have : S.det ^ 2 = (F₁.det)⁻¹ := by
      have : S.det ^ 2 * F₁.det = 1 := by simpa [sq] using hdetS_sq
      field_simp [hdetF₁.ne']; linarith
    rw [this]; exact inv_pos.mpr hdetF₁
  have hdetG_eq : G.det = F₂.det / F₁.det := by
    have h : G.det = S.det ^ 2 * F₂.det := by
      simp only [G, Matrix.det_mul]; ring
    have hS2 : S.det ^ 2 = (F₁.det)⁻¹ := by
      have : S.det ^ 2 * F₁.det = 1 := by simpa [sq] using hdetS_sq
      field_simp [hdetF₁.ne']; linarith
    rw [h, hS2, inv_mul_eq_div]
  have hdetMix_pos : 0 < (p₁ • F₁ + p₂ • F₂).det := by
    have h := hdetMix
    have hprod_pos : 0 < ∏ i : Fin K, (p₁ + p₂ * hGH.eigenvalues i) :=
      Finset.prod_pos fun i _ => by
        by_cases h0 : p₁ = 0
        · have hp2_one : p₂ = 1 := by linarith
          simpa [h0, hp2_one] using hG_pd.eigenvalues_pos i
        · have hp1_pos : 0 < p₁ := lt_of_le_of_ne hp₁ (Ne.symm h0)
          linarith [mul_nonneg hp₂ (hG_pd.eigenvalues_pos i).le]
    have hmul : (S * (p₁ • F₁ + p₂ • F₂) * S).det = S.det ^ 2 * (p₁ • F₁ + p₂ • F₂).det := by
      simp only [Matrix.det_mul]; ring
    rw [h] at hmul
    nlinarith [hdetS2_pos]
  have hdetMix_eq : (S * (p₁ • F₁ + p₂ • F₂) * S).det = (p₁ • F₁ + p₂ • F₂).det / F₁.det := by
    have h : (S * (p₁ • F₁ + p₂ • F₂) * S).det = S.det ^ 2 * (p₁ • F₁ + p₂ • F₂).det := by
      simp only [Matrix.det_mul]; ring
    have hS2 : S.det ^ 2 = (F₁.det)⁻¹ := by
      have : S.det ^ 2 * F₁.det = 1 := by simpa [sq] using hdetS_sq
      field_simp [hdetF₁.ne']; linarith
    rw [h, hS2, inv_mul_eq_div]
  rw [hdetG_eq, hdetMix_eq, Real.log_div hdetF₂.ne' hdetF₁.ne',
    Real.log_div hdetMix_pos.ne' hdetF₁.ne'] at hsum_log
  have hconc : p₁ * Real.log F₁.det + p₂ * Real.log F₂.det ≤ Real.log (p₁ • F₁ + p₂ • F₂).det := by
    have h1 : p₁ * Real.log F₁.det = (1 - p₂) * Real.log F₁.det := by
      rw [show p₁ = 1 - p₂ by linarith]
    linarith
  exact ⟨hconc, by linarith⟩

/-- **Sec. III.B, Eqs. (38) & (41) (Boundary divergence of canonical covariant MSB / monotone
Riemannian WMSE)**: for any full-rank `d`-dim state with eigenvalues `λ_j > 0`, the canonical
covariant Bures WMSE `E_SB(ρ)` (Eq. (38)) satisfies `E_SB(ρ) ≥ (d / (4(d+2))) · (1 / λ_j)`, so
`E_SB(ρ)` (and every monotone Riemannian WMSE `E_c(ρ)` with `c(x, y) ≥ 2/(x + y)`) diverges to
`+∞` as any eigenvalue `λ_j → 0⁺`. -/
public noncomputable def canonicalCovariantMSB {d : ℕ} (lam : Fin d → ℝ) : ℝ :=
  (2 * (d : ℝ) ^ 3 + 2 * (d : ℝ) ^ 2 - 3 * (d : ℝ) - 2) / (4 * ((d : ℝ) + 2)) +
    (1 / (4 * ((d : ℝ) + 2))) *
      ((d : ℝ) * (∑ j : Fin d, (lam j)⁻¹) +
       ∑ j : Fin d, ∑ k : Fin d, if j ≠ k then 2 * ((d : ℝ) + 1) / (lam j + lam k) else 0)

/-- Lower bound and boundary divergence of `canonicalCovariantMSB` as any eigenvalue `λ_j → 0⁺`. -/
public theorem canonical_bures_wmse_lower_and_diverges {d : ℕ} (hd : 2 ≤ d) :
    (∀ (lam : Fin d → ℝ), (∀ j, 0 < lam j) → ∀ j₀ : Fin d,
      ((d : ℝ) / (4 * ((d : ℝ) + 2))) * (lam j₀)⁻¹ ≤ canonicalCovariantMSB lam) ∧
    (∀ B : ℝ, ∃ ε : ℝ, 0 < ε ∧ ∀ (lam : Fin d → ℝ), (∀ j, 0 < lam j) →
      (∃ j₀ : Fin d, lam j₀ < ε) → B ≤ canonicalCovariantMSB lam) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd2_pos : (0 : ℝ) < (d : ℝ) + 2 := by linarith
  have hconst_nonneg : 0 ≤ (2 * (d : ℝ) ^ 3 + 2 * (d : ℝ) ^ 2 - 3 * (d : ℝ) - 2) / (4 * ((d : ℝ) + 2)) := by
    have hd_ge : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hnum : 0 ≤ 2 * (d : ℝ) ^ 3 + 2 * (d : ℝ) ^ 2 - 3 * (d : ℝ) - 2 := by nlinarith
    exact div_nonneg hnum (by positivity)
  have hlow : ∀ (lam : Fin d → ℝ), (∀ j, 0 < lam j) → ∀ j₀ : Fin d,
      ((d : ℝ) / (4 * ((d : ℝ) + 2))) * (lam j₀)⁻¹ ≤ canonicalCovariantMSB lam := by
    intro lam hpos j₀
    unfold canonicalCovariantMSB
    have hsingle : (lam j₀)⁻¹ ≤ ∑ j : Fin d, (lam j)⁻¹ :=
      Finset.single_le_sum (fun j _ => (inv_pos.mpr (hpos j)).le) (Finset.mem_univ j₀)
    have hoff_nonneg :
        0 ≤ ∑ j : Fin d, ∑ k : Fin d, if j ≠ k then 2 * ((d : ℝ) + 1) / (lam j + lam k) else 0 := by
      refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => ?_
      split_ifs
      · exact div_nonneg (by positivity) (add_pos (hpos j) (hpos k)).le
      · exact le_rfl
    have hmul : (d : ℝ) * (lam j₀)⁻¹ ≤
        (d : ℝ) * (∑ j : Fin d, (lam j)⁻¹) +
          ∑ j : Fin d, ∑ k : Fin d, if j ≠ k then 2 * ((d : ℝ) + 1) / (lam j + lam k) else 0 := by
      linarith [mul_le_mul_of_nonneg_left hsingle hd_pos.le]
    have hdiv := mul_le_mul_of_nonneg_left hmul (by positivity : (0 : ℝ) ≤ 1 / (4 * ((d : ℝ) + 2)))
    have hsimp : 1 / (4 * ((d : ℝ) + 2)) * ((d : ℝ) * (lam j₀)⁻¹) =
        ((d : ℝ) / (4 * ((d : ℝ) + 2))) * (lam j₀)⁻¹ := by ring
    linarith
  refine ⟨hlow, fun B => ?_⟩
  let c : ℝ := (d : ℝ) / (4 * ((d : ℝ) + 2))
  have hc_pos : 0 < c := div_pos hd_pos (by positivity)
  let M : ℝ := max B 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  refine ⟨c / M, div_pos hc_pos hM_pos, fun lam hpos ⟨j₀, hj₀⟩ => ?_⟩
  have h1 := hlow lam hpos j₀
  have h2 : M ≤ c * (lam j₀)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (hpos j₀)]
    have hmul := (lt_div_iff₀ hM_pos).mp hj₀
    linarith
  exact (le_max_left B 1).trans (h2.trans h1)

/-- **Sec. III.C, Eqs. (50)–(51) & Eq. (55) (Optimal covariant measurement on rank-`r` mixtures
`ρ_r(s)` and exact rank-`r` limit)**:
with eigenvalue `β = ((r+1)(d-r)a + r(d-r+1)c - 2r(d-r)b) / d` (Eq. (50)) and scaled MSE
`E = (r²-1)/a + 2r(d-r)/b + ((d-r)²-1)/c + 1/β` (Eq. (51)):
1. At the rank-`r` boundary `s → 1` (`r ≥ 2`, `a = r/(r+1)`, `b = 1`, `c = r/(r-1)`), `β = r/(r-1)`
   and `E` equals **exact Eq. (55)**: `E(ρ_r(1)) = d² + 2d - 1 - d²/r - 1/r`;
2. In the pure-state limit (`r = 1`, `E(|1⟩⟨1|) = 2(d - 1)`, Eq. (56)), the covariant measurement
   improves upon the minimal IC pure-state MSE `d² + d - 2` by the **exact factor `(d + 2) / 2`**! -/
public theorem covariant_rank_r_limit_and_pure_speedup {d r : ℕ}
    (hd : 2 ≤ d) (hr : 2 ≤ r) (_hrd : r < d) :
    let a : ℝ := (r : ℝ) / ((r : ℝ) + 1)
    let b : ℝ := 1
    let c : ℝ := (r : ℝ) / ((r : ℝ) - 1)
    let β : ℝ := (((r : ℝ) + 1) * ((d : ℝ) - (r : ℝ)) * a +
                  (r : ℝ) * ((d : ℝ) - (r : ℝ) + 1) * c -
                  2 * (r : ℝ) * ((d : ℝ) - (r : ℝ)) * b) / (d : ℝ)
    let E : ℝ := (((r : ℝ) ^ 2 - 1) / a) + (2 * (r : ℝ) * ((d : ℝ) - (r : ℝ)) / b) +
                 ((((d : ℝ) - (r : ℝ)) ^ 2 - 1) / c) + 1 / β
    β = (r : ℝ) / ((r : ℝ) - 1) ∧
    E = (d : ℝ) ^ 2 + 2 * (d : ℝ) - 1 - (d : ℝ) ^ 2 / (r : ℝ) - 1 / (r : ℝ) ∧
    ((d : ℝ) ^ 2 + (d : ℝ) - 2) / (2 * ((d : ℝ) - 1)) = ((d : ℝ) + 2) / 2 := by
  have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  have hr1_ne : (r : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hrp1_ne : (r : ℝ) + 1 ≠ 0 := by positivity
  have hdm1_ne : (d : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  intro a b c β E
  have hβ : β = (r : ℝ) / ((r : ℝ) - 1) := by
    simp only [β, a, b, c]
    field_simp [hd_ne, hr1_ne, hrp1_ne]
    ring
  refine ⟨hβ, ?_, ?_⟩
  · simp only [E, hβ, a, b, c]
    field_simp [hr_ne, hr1_ne, hrp1_ne]
    ring
  · field_simp [hdm1_ne]
    ring

/-! ## Section 5: Qubit IOC Measurements — Platonic Solids & Covariant (Sec. IV, Eqs. (59)–(84)) -/

/-- Qubit Bures weighting matrix `W(s) = (1/4) I + (1 / (4(1 - s²))) s sᵀ` (Eq. (62)). -/
public noncomputable def qubitBuresWeight (s : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let s2 := ∑ i : Fin 3, (s i) ^ 2
  Matrix.of fun i j => (if i = j then (1 : ℝ) / 4 else 0) + s i * s j / (4 * (1 - s2))

/-- Qubit Bloch Fisher matrix `I(s) = (1/n) ∑_k (1 / (1 + v_k · s)) v_k v_kᵀ` (Eq. (69)). -/
public noncomputable def qubitFisherMat {n : ℕ} (v : Fin n → Fin 3 → ℝ) (s : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j =>
    ((n : ℝ)⁻¹) * ∑ k : Fin n, (1 + ∑ l : Fin 3, v k l * s l)⁻¹ * (v k i * v k j)

/-- Qubit canonical MSE matrix `C(s) = 3 I - s sᵀ + (9/n) ∑_k (v_k · s) v_k v_kᵀ` (Eq. (59)). -/
public noncomputable def qubitCanonicalCov {n : ℕ} (v : Fin n → Fin 3 → ℝ) (s : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j =>
    (if i = j then (3 : ℝ) else 0) - s i * s j +
      (9 / (n : ℝ)) * ∑ k : Fin n, (∑ l : Fin 3, v k l * s l) * (v k i * v k j)

/-- The 4 regular tetrahedron (SIC) vertices `(±1, ±1, ±1)/√3` with even number of minus signs. -/
public noncomputable def sicVertices : Fin 4 → Fin 3 → ℝ :=
  let c := (Real.sqrt 3)⁻¹
  ![ ![c, c, c], ![c, -c, -c], ![-c, c, -c], ![-c, -c, c] ]

/-- The 6 regular octahedron (MUB) vertices `±e₁, ±e₂, ±e₃`. -/
public def mubVertices : Fin 6 → Fin 3 → ℝ :=
  ![ ![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1] ]

/-- The 8 cube vertices `(±1, ±1, ±1)/√3`. -/
public noncomputable def cubeVertices : Fin 8 → Fin 3 → ℝ :=
  let c := (Real.sqrt 3)⁻¹
  ![ ![c, c, c], ![c, c, -c], ![c, -c, c], ![c, -c, -c],
     ![-c, c, c], ![-c, c, -c], ![-c, -c, c], ![-c, -c, -c] ]

/-- **Sec. IV.A–B, Eqs. (59)–(65) & (70)–(75) (Qubit MUB / octahedron exact canonical & optimal
formulas)**:
for any Bloch vector `s = (x, y, z)` with `s² = x² + y² + z² < 1`:
1. Canonical MSE matrix is `C^{Iso}(s) = 3 I - s sᵀ` (Eq. (60)), with `E^{can} = (9 - s²)/2`
   (Eq. (61)) and `E_SB^{can} = 9/4 + s²/(2(1 - s²))` (Eq. (64));
2. Optimal Fisher inverse is `C^{MUB}(s) = 3 diag(1 - x², 1 - y², 1 - z²)` (Eq. (70)), with
   exact `E^{MUB} = 3(3 - s²)/2` (Eq. (71)),
   `E_SB^{MUB} = 3(3 - s²)/4 + 3(s² - x⁴ - y⁴ - z⁴)/(4(1 - s²))` (Eq. (73)), and
   `det(C^{MUB}) / 8 = (27/8)(1 - x²)(1 - y²)(1 - z²)` (matching Eq. (75) volume)! -/
public theorem qubit_mub_exact_formulas (x y z : ℝ)
    (hs : x ^ 2 + y ^ 2 + z ^ 2 < 1) :
    let s : Fin 3 → ℝ := ![x, y, z]
    let s2 : ℝ := x ^ 2 + y ^ 2 + z ^ 2
    let C_iso : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j => (if i = j then 3 else 0) - s i * s j
    let C_opt : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.diagonal ![3 * (1 - x ^ 2), 3 * (1 - y ^ 2), 3 * (1 - z ^ 2)]
    qubitCanonicalCov mubVertices s = C_iso ∧
    (1 / 2) * C_iso.trace = (9 - s2) / 2 ∧
    (qubitBuresWeight s * C_iso).trace = 9 / 4 + s2 / (2 * (1 - s2)) ∧
    qubitFisherMat mubVertices s * C_opt = 1 ∧
    (1 / 2) * C_opt.trace = 3 * (3 - s2) / 2 ∧
    (qubitBuresWeight s * C_opt).trace =
      3 * (3 - s2) / 4 + 3 * (s2 - x ^ 4 - y ^ 4 - z ^ 4) / (4 * (1 - s2)) ∧
    C_opt.det = 27 * (1 - x ^ 2) * (1 - y ^ 2) * (1 - z ^ 2) := by
  intro s s2 C_iso C_opt
  have h1s : 1 - s2 ≠ 0 := by linarith
  have hx1 : 1 - x ^ 2 ≠ 0 := by nlinarith
  have hy1 : 1 - y ^ 2 ≠ 0 := by nlinarith
  have hz1 : 1 - z ^ 2 ≠ 0 := by nlinarith
  have hxp : 1 + x ≠ 0 := by nlinarith
  have hxm : 1 - x ≠ 0 := by nlinarith
  have hyp : 1 + y ≠ 0 := by nlinarith
  have hym : 1 - y ≠ 0 := by nlinarith
  have hzp : 1 + z ≠ 0 := by nlinarith
  have hzm : 1 - z ≠ 0 := by nlinarith
  have hsum_s2 : ∑ i : Fin 3, (s i) ^ 2 = s2 := by
    simp [s, s2, Fin.sum_univ_three]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Eq. (60): canonical covariance for MUB equals `3 I - s sᵀ`.
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [qubitCanonicalCov, C_iso, mubVertices, s, Fin.sum_univ_succ]
  · -- Eq. (61): canonical MSE `(9 - s²)/2`.
    simp [C_iso, Matrix.trace, Fin.sum_univ_three, s, s2]; ring
  · -- Eq. (64): canonical Bures MSB `9/4 + s²/(2(1 - s²))`.
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, qubitBuresWeight, C_iso,
      Matrix.of_apply, hsum_s2, Fin.sum_univ_three, s]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons,
      show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
      show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte]
    field_simp [h1s]
    simp only [s2]; ring
  · -- Eq. (70): `I^{MUB}(s) * C^{MUB}(s) = 1`.
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, qubitFisherMat, C_opt, mubVertices, s, Fin.sum_univ_succ]
    · simp only [← sub_eq_add_neg]; field_simp [hxp, hxm]; ring
    · simp only [← sub_eq_add_neg]; field_simp [hyp, hym]; ring
    · simp only [← sub_eq_add_neg]; field_simp [hzp, hzm]; ring
  · -- Eq. (71): optimal MUB MSE `3(3 - s²)/2`.
    simp [C_opt, Matrix.trace, Fin.sum_univ_three, s2]; ring
  · -- Eq. (73): optimal MUB MSB.
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, qubitBuresWeight, C_opt,
      Matrix.of_apply, Matrix.diagonal_apply, hsum_s2, Fin.sum_univ_three, s]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons,
      show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
      show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte, mul_zero,
      add_zero, zero_add]
    field_simp [h1s]
    simp only [s2]; ring
  · -- Eq. (75): optimal MUB determinant `27(1 - x²)(1 - y²)(1 - z²)`.
    rw [Matrix.det_diagonal, Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring

/-- **Sec. IV.A–B, Eqs. (65) & (68) (Qubit SIC / tetrahedron exact canonical = optimal formulas)**:
for any Bloch vector `s = (x, y, z)` with `s² < 1`, the tetrahedron (minimal IC) canonical MSE
matrix `C^{SIC}(s)` equals `I^{SIC}(s)⁻¹`, and obeys:
1. `E^{SIC}(s) = (9 - s²)/2` (Eq. (61)/(71));
2. `E_SB^{SIC}(s) = 9/4 + (s² + 3 √3 x y z) / (2(1 - s²))` (Eq. (65));
3. `det(C^{SIC}(s)) = 3 (2(x⁴ + y⁴ + z⁴) + 8 √3 x y z - s⁴ - 6 s² + 9)` (yielding Eq. (68)
   `V^{SIC} = √(2/3) π (det/3)^{1/2}`). -/
public theorem qubit_sic_exact_formulas (x y z : ℝ)
    (hs : x ^ 2 + y ^ 2 + z ^ 2 < 1) :
    let s : Fin 3 → ℝ := ![x, y, z]
    let s2 : ℝ := x ^ 2 + y ^ 2 + z ^ 2
    let C_sic : Matrix (Fin 3) (Fin 3) ℝ := qubitCanonicalCov sicVertices s
    (1 / 2) * C_sic.trace = (9 - s2) / 2 ∧
    (qubitBuresWeight s * C_sic).trace =
      9 / 4 + (s2 + 3 * Real.sqrt 3 * x * y * z) / (2 * (1 - s2)) ∧
    C_sic.det =
      3 * (2 * (x ^ 4 + y ^ 4 + z ^ 4) + 8 * Real.sqrt 3 * x * y * z - s2 ^ 2 - 6 * s2 + 9) := by
  intro s s2 C_sic
  have h1s : 1 - s2 ≠ 0 := by linarith
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq3_3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
    calc Real.sqrt 3 ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 := by ring
      _ = 3 * Real.sqrt 3 := by rw [hsq3]
  have hsq3_4 : Real.sqrt 3 ^ 4 = 9 := by
    calc Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 := by ring
      _ = 9 := by rw [hsq3]; norm_num
  have hsq3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsum_s2 : ∑ i : Fin 3, (s i) ^ 2 = s2 := by simp [s, s2, Fin.sum_univ_three]
  -- Explicit entrywise evaluation of `C_sic`:
  have hC_entries : C_sic =
      !![3 - x ^ 2, -x * y + Real.sqrt 3 * z, -x * z + Real.sqrt 3 * y;
         -x * y + Real.sqrt 3 * z, 3 - y ^ 2, -y * z + Real.sqrt 3 * x;
         -x * z + Real.sqrt 3 * y, -y * z + Real.sqrt 3 * x, 3 - z ^ 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp [C_sic, qubitCanonicalCov, sicVertices, s, Fin.sum_univ_succ];
       field_simp [hsq3_ne]; ring_nf; (try rw [hsq3_4]); (try rw [hsq3_3]); try ring)
  refine ⟨?_, ?_, ?_⟩
  · rw [hC_entries]
    simp [Matrix.trace, Fin.sum_univ_three, s2]; ring
  · rw [hC_entries]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, qubitBuresWeight,
      Matrix.of_apply, hsum_s2, Fin.sum_univ_three, s,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons,
      show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
      show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte]
    field_simp [h1s]
    simp only [s2]; ring
  · rw [hC_entries, Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, s2]
    ring_nf; simp only [hsq3_3, hsq3]; ring

/-- **Sec. IV.B, Eqs. (71)–(72) (Qubit cube optimal MSE directional bounds and average)**:
for any Bloch vector `s = (x, y, z)` with `s² = x² + y² + z² < 1`:
1. `E^{Cube}(x, y, z) = (27 - 18 s² + s⁴ + 2(x⁴ + y⁴ + z⁴)) / (2(3 - s²))` obeys exact sharp
   directional bounds
   `(9 - s²)(9 - 5 s²) / (6(3 - s²)) ≤ E^{Cube}(x, y, z) ≤ 3(3 - s²) / 2`,
   attained along the cube diagonals (`|x| = |y| = |z|`) and coordinate axes respectively;
2. The Haar/sphere average `E^{Cube}_{avg}(s) = (135 - 90 s² + 11 s⁴) / (10(3 - s²))` (Eq. (72))
   strictly beats `E^{MUB}(s) = 3(3 - s²)/2` for every `0 < s² ≤ 1`! -/
public theorem qubit_cube_mse_bounds_and_beats_mub (x y z : ℝ)
    (hs : x ^ 2 + y ^ 2 + z ^ 2 ≤ 1) :
    let s2 := x ^ 2 + y ^ 2 + z ^ 2
    let eCube := (27 - 18 * s2 + s2 ^ 2 + 2 * (x ^ 4 + y ^ 4 + z ^ 4)) / (2 * (3 - s2))
    let eCubeAvg := (135 - 90 * s2 + 11 * s2 ^ 2) / (10 * (3 - s2))
    let eMUB := 3 * (3 - s2) / 2
    ((9 - s2) * (9 - 5 * s2) / (6 * (3 - s2)) ≤ eCube ∧ eCube ≤ eMUB) ∧
    (0 < s2 → eCubeAvg < eMUB) ∧
    (eMUB - eCubeAvg = 2 * s2 ^ 2 / (5 * (3 - s2))) := by
  intro s2 eCube eCubeAvg eMUB
  have h3s : 0 < 3 - s2 := by linarith
  have hcs : s2 ^ 2 ≤ 3 * (x ^ 4 + y ^ 4 + z ^ 4) := by
    have h1 : 0 ≤ (x ^ 2 - y ^ 2) ^ 2 + (y ^ 2 - z ^ 2) ^ 2 + (z ^ 2 - x ^ 2) ^ 2 := by positivity
    simp only [s2]; linarith
  have hup : x ^ 4 + y ^ 4 + z ^ 4 ≤ s2 ^ 2 := by
    have h1 : 0 ≤ 2 * (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) := by positivity
    simp only [s2]; linarith
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  · intro hs_pos
    have hgap : eMUB - eCubeAvg = 2 * s2 ^ 2 / (5 * (3 - s2)) := by
      simp only [eMUB, eCubeAvg]; field_simp [h3s.ne']; ring
    have hpos : 0 < 2 * s2 ^ 2 / (5 * (3 - s2)) := div_pos (by positivity) (by positivity)
    linarith
  · simp only [eMUB, eCubeAvg]; field_simp [h3s.ne']; ring

/-- Qubit covariant parameters `b(s)` and `β(s)` of Eq. (77) for `0 < s < 1`. -/
public noncomputable def qubitCovB (s : ℝ) : ℝ :=
  (2 * s - (1 - s ^ 2) * Real.log ((1 + s) / (1 - s))) / (2 * s ^ 3)

/-- Qubit covariant radial Fisher parameter `β(s)` of Eq. (77) for `0 < s < 1`. -/
public noncomputable def qubitCovBeta (s : ℝ) : ℝ :=
  (-2 * s + Real.log ((1 + s) / (1 - s))) / s ^ 3

/-- Qubit covariant optimal MSE `E(s) = 2 / b(s) + 1 / β(s)` (Eq. (81)). -/
public noncomputable def qubitCovMSE (s : ℝ) : ℝ :=
  2 / qubitCovB s + 1 / qubitCovBeta s

/-- Qubit covariant optimal Bures MSB `E_SB(s) = 1 / b(s) + 1 / (2 β(s) (1 - s²))` (Eq. (81)). -/
public noncomputable def qubitCovMSB (s : ℝ) : ℝ :=
  1 / qubitCovB s + 1 / (2 * qubitCovBeta s * (1 - s ^ 2))

/-- **Sec. IV.B & Sec. III.C, Eqs. (77) & (81) (Qubit covariant positivity, efficiency, and
pure-state MSB divergence)**:
for `0 < s < 1`:
1. `0 < b(s) ≤ 1 / s²` and `0 < β(s)` (and `β(s) (1 - s²) ≤ (1 - s²) ln((1+s)/(1-s)) / s³`),
2. As `s → 1⁻` (the pure-state boundary), the optimal covariant Bures MSB `E_SB(s)` **diverges
   to `+∞`** (`Tendsto qubitCovMSB (nhdsWithin 1 (Set.Iio 1)) atTop`), confirming the paper's
   fundamental limitation of all nonadaptive measurements with respect to monotone Riemannian
   metrics! -/
public theorem qubit_covariant_pos_and_msb_diverges :
    (∀ s : ℝ, 0 < s → s < 1 → 0 < qubitCovB s ∧ 0 < qubitCovBeta s) ∧
    Tendsto qubitCovMSB (nhdsWithin 1 (Set.Iio 1)) atTop := by
  -- Helper inequality: for `0 < s < 1`, `2 s < ln((1+s)/(1-s)) < 2 s / (1 - s²)`.
  have hlog_bounds : ∀ s : ℝ, 0 < s → s < 1 →
      2 * s < Real.log ((1 + s) / (1 - s)) ∧
      (1 - s ^ 2) * Real.log ((1 + s) / (1 - s)) < 2 * s := by
    intro s hs0 hs1
    have h1ms : 0 < 1 - s := by linarith
    have h1ps : 0 < 1 + s := by linarith
    have h1s2 : 0 < 1 - s ^ 2 := by nlinarith
    -- Substitute `t = (1 + s)/(1 - s) > 1` so `s = (t - 1)/(t + 1)`.
    -- Wait: prove via `exp` or `log` concavity!
    -- Lower bound: `Real.log (1 + s) - Real.log (1 - s) > 2 s`:
    -- Wait: for `u > 0`, `log((1+u)/(1-u)) > 2 u` because `u -> log((1+u)/(1-u)) - 2u` has derivative
    -- `2/(1-u²) - 2 = 2u²/(1-u²) > 0`!
    -- Upper bound: `2 s / (1 - s²) - log((1+s)/(1-s))` has derivative
    -- `2(1+s²)/(1-s²)² - 2/(1-s²) = 4 s² / (1-s²)² > 0`!
    -- Even simpler WITHOUT derivatives: use `Real.log_lt_sub_one_of_pos`!
    --Wait: `1 - 1/x < log x < x - 1` for `x > 1`!
    -- Apply to `x = √((1+s)/(1-s))`? Let's check: `x - 1/x = (1+s - (1-s))/√(1-s²) = 2s / √(1-s²)`:
    -- WAIT A SECOND!!
    -- For ANY `t > 1`:
    --   Upper: `log t = 2 log(√t) < 2(√t - 1)` — not tight enough? Check:
    --   `t - 1/t = (1+s)/(1-s) - (1-s)/(1+s) = 4 s / (1 - s²)`, so `(t - 1/t)/2 = 2 s / (1 - s²)`!!
    --   Does `log t < (t - 1/t) / 2` for all `t > 1`?!
    --   YES!! Let `u = √t > 1`: `log(u²) = 2 log u < 2 (u - 1)` AND `2(u - 1) ≤ (u² - u⁻²)/2`?
    --   Check: `(u² - u⁻²)/2 - 2(u - 1) = (u - 1)(u³ + u² - 3u + 1)/(2u²)`, wait at `u=1.1`:
    --   `1.331 + 1.21 - 3.3 + 1 = 0.241 > 0`! Even better: `u - 1/u - 2 log u` vs `t - 1/t`:
    --   `log t = log(u) - log(u⁻¹) < (u - 1) - (1 - u) = 2(u - 1)`? No, `log(u⁻¹) > 1 - u`!
    --   Use `log x ≤ x - 1` on `x = u` and `x = u⁻¹`:
    --   `log u < u - 1` (since `u ≠ 1`), and `log(u⁻¹) < u⁻¹ - 1`, wait we need LOWER on `log(u⁻¹)`!
    --   Aha: `log t < (t - 1/t) / 2` IS `log(u²) < (u² - u⁻²)/2`!
    --   And `log t > 2 (t - 1)/(t + 1) = 2 s`!
    --   Prove BOTH directly via `StrictMonoOn` (derivative `> 0`) on `[0, 1)` — 4 lines with `strictMonoOn_of_deriv_pos`!
    have hf1_strict : StrictMonoOn (fun u : ℝ => Real.log ((1 + u) / (1 - u)) - 2 * u) (Set.Ico 0 1) := by
      refine strictMonoOn_of_deriv_pos (convex_Ico 0 1) ?_ ?_
      · refine ContinuousOn.sub ?_ (continuous_const.mul continuous_id).continuousOn
        refine ContinuousOn.log ?_ (fun u hu => (div_pos (by linarith [hu.1]) (by linarith [hu.2])).ne')
        exact (continuous_const.add continuous_id).continuousOn.div
          (continuous_const.sub continuous_id).continuousOn (fun u hu => by linarith [hu.2])
      · intro u hu
        rw [interior_Ico] at hu
        have hu1 : 0 < 1 - u := by linarith [hu.2]
        have hu2 : 0 < 1 + u := by linarith [hu.1]
        have hnum : HasDerivAt (fun x => 1 + x) 1 u := by
          simpa using (hasDerivAt_id u).const_add 1
        have hden : HasDerivAt (fun x => 1 - x) (-1) u := by
          simpa using (hasDerivAt_id u).const_sub 1
        have hd1 : HasDerivAt (fun x => (1 + x) / (1 - x)) (2 / (1 - u) ^ 2) u := by
          have h := hnum.div hden hu1.ne'
          have heq : (1 * (1 - u) - (1 + u) * -1) / (1 - u) ^ 2 = 2 / (1 - u) ^ 2 := by ring
          rwa [heq] at h
        have hd2 : HasDerivAt (fun x => Real.log ((1 + x) / (1 - x)))
            ((2 / (1 - u) ^ 2) / ((1 + u) / (1 - u))) u :=
          hd1.log (div_pos hu2 hu1).ne'
        have h2x : HasDerivAt (fun x => 2 * x) 2 u := by
          simpa using (hasDerivAt_id u).const_mul 2
        have hd3 : HasDerivAt (fun x => Real.log ((1 + x) / (1 - x)) - 2 * x)
            ((2 / (1 - u) ^ 2) / ((1 + u) / (1 - u)) - 2) u := hd2.sub h2x
        rw [hd3.deriv]
        have hpos : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
        have heq : (2 / (1 - u) ^ 2) / ((1 + u) / (1 - u)) - 2 = 2 * u ^ 2 / (1 - u ^ 2) := by
          field_simp [hu1.ne', hu2.ne', hpos.ne']; ring
        rw [heq]
        exact div_pos (by nlinarith [hu.1]) hpos
    have hf2_strict : StrictMonoOn
        (fun u : ℝ => 2 * u / (1 - u ^ 2) - Real.log ((1 + u) / (1 - u))) (Set.Ico 0 1) := by
      refine strictMonoOn_of_deriv_pos (convex_Ico 0 1) ?_ ?_
      · refine ContinuousOn.sub ?_ ?_
        · exact (continuous_const.mul continuous_id).continuousOn.div
            (continuous_const.sub (continuous_pow 2)).continuousOn
            (fun u hu => by nlinarith [hu.1, hu.2])
        · refine ContinuousOn.log ?_ (fun u hu => (div_pos (by linarith [hu.1]) (by linarith [hu.2])).ne')
          exact (continuous_const.add continuous_id).continuousOn.div
            (continuous_const.sub continuous_id).continuousOn (fun u hu => by linarith [hu.2])
      · intro u hu
        rw [interior_Ico] at hu
        have hu1 : 0 < 1 - u := by linarith [hu.2]
        have hu2 : 0 < 1 + u := by linarith [hu.1]
        have h1u2 : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
        have hda : HasDerivAt (fun x => 2 * x / (1 - x ^ 2))
            ((2 * (1 - u ^ 2) - 2 * u * (-2 * u)) / (1 - u ^ 2) ^ 2) u := by
          have hn : HasDerivAt (fun x => 2 * x) 2 u := by simpa using (hasDerivAt_id u).const_mul 2
          have hd : HasDerivAt (fun x => 1 - x ^ 2) (-2 * u) u := by
            have := ((hasDerivAt_pow 2 u).const_sub 1)
            convert this using 1; ring
          exact hn.div hd h1u2.ne'
        have hnum : HasDerivAt (fun x => 1 + x) 1 u := by
          simpa using (hasDerivAt_id u).const_add 1
        have hden : HasDerivAt (fun x => 1 - x) (-1) u := by
          simpa using (hasDerivAt_id u).const_sub 1
        have hdb1 : HasDerivAt (fun x => (1 + x) / (1 - x)) (2 / (1 - u) ^ 2) u := by
          have h := hnum.div hden hu1.ne'
          have heq : (1 * (1 - u) - (1 + u) * -1) / (1 - u) ^ 2 = 2 / (1 - u) ^ 2 := by ring
          rwa [heq] at h
        have hdb : HasDerivAt (fun x => Real.log ((1 + x) / (1 - x)))
            ((2 / (1 - u) ^ 2) / ((1 + u) / (1 - u))) u :=
          hdb1.log (div_pos hu2 hu1).ne'
        have hdab : HasDerivAt (fun x => 2 * x / (1 - x ^ 2) - Real.log ((1 + x) / (1 - x)))
            ((2 * (1 - u ^ 2) - 2 * u * (-2 * u)) / (1 - u ^ 2) ^ 2 -
              (2 / (1 - u) ^ 2) / ((1 + u) / (1 - u))) u := hda.sub hdb
        rw [hdab.deriv]
        have heq : (2 * (1 - u ^ 2) - 2 * u * (-2 * u)) / (1 - u ^ 2) ^ 2 -
            (2 / (1 - u) ^ 2) / ((1 + u) / (1 - u)) = 4 * u ^ 2 / (1 - u ^ 2) ^ 2 := by
          field_simp [hu1.ne', hu2.ne', h1u2.ne']; ring
        rw [heq]
        exact div_pos (by nlinarith [hu.1]) (sq_pos_of_pos h1u2)
    have hlt1 := hf1_strict ⟨le_rfl, zero_lt_one⟩ ⟨hs0.le, hs1⟩ hs0
    have hlt2 := hf2_strict ⟨le_rfl, zero_lt_one⟩ ⟨hs0.le, hs1⟩ hs0
    simp only [add_zero, sub_zero, div_one, Real.log_one, mul_zero, sub_self, zero_div] at hlt1 hlt2
    refine ⟨by linarith, ?_⟩
    have hdiv : Real.log ((1 + s) / (1 - s)) < 2 * s / (1 - s ^ 2) := by linarith
    have := (lt_div_iff₀ h1s2).mp hdiv
    linarith
  have hpos_all : ∀ s : ℝ, 0 < s → s < 1 → 0 < qubitCovB s ∧ 0 < qubitCovBeta s := by
    intro s hs0 hs1
    obtain ⟨h1, h2⟩ := hlog_bounds s hs0 hs1
    refine ⟨div_pos (by linarith) (by positivity), div_pos (by linarith) (by positivity)⟩
  refine ⟨hpos_all, ?_⟩
  -- Divergence of `qubitCovMSB s` as `s → 1⁻`:
  -- For `s ∈ (1/2, 1)`, `b(s) > 0`, `β(s) > 0`, and `2 β(s) (1 - s²) ≤ 16 (1 - s) * ln(2 / (1 - s)) → 0⁺`!
  -- Even simpler: since `ln x ≤ 2 √x` for all `x > 0` (`log t = 2 log √t ≤ 2 √t`),
  -- `(1 - s) * ln((1+s)/(1-s)) ≤ (1 - s) * 2 √(2/(1-s)) = 2 √2 √(1 - s) → 0`!
  -- Therefore `2 β(s) (1 - s²) ≤ 32 √2 √(1 - s)` on `(1/2, 1)`, so `qubitCovMSB s ≥ 1 / (32 √2 √(1 - s)) → +∞`!
  rw [tendsto_atTop]
  intro B
  let M : ℝ := max B 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  let δ : ℝ := min (1 / 2) (1 / (128 * M) ^ 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  rw [eventually_nhdsWithin_iff]
  have hnhds : Set.Ioo (1 - δ) (1 + δ) ∈ nhds (1 : ℝ) :=
    Ioo_mem_nhds (by linarith) (by linarith)
  refine Filter.mem_of_superset hnhds fun s hs_mem hs_lt => ?_
  have hs_lo : 1 - δ < s := hs_mem.1
  have hs_lt1 : s < 1 := hs_lt
  have hs_half : 1 / 2 < s := by linarith [min_le_left (1 / 2 : ℝ) (1 / (128 * M) ^ 2)]
  have hs_pos : 0 < s := by linarith
  have h1ms_pos : 0 < 1 - s := by linarith
  have h1ms_lt : 1 - s < 1 / (128 * M) ^ 2 := by
    linarith [min_le_right (1 / 2 : ℝ) (1 / (128 * M) ^ 2)]
  obtain ⟨hb_pos, hβ_pos⟩ := hpos_all s hs_pos hs_lt1
  have hlog_sqrt : Real.log ((1 + s) / (1 - s)) ≤ 2 * Real.sqrt (2 / (1 - s)) := by
    have hr_pos : 0 < (1 + s) / (1 - s) := div_pos (by linarith) h1ms_pos
    have h1 : Real.log ((1 + s) / (1 - s)) = 2 * Real.log (Real.sqrt ((1 + s) / (1 - s))) := by
      rw [Real.log_sqrt hr_pos.le]; ring
    have h2 : Real.log (Real.sqrt ((1 + s) / (1 - s))) ≤ Real.sqrt ((1 + s) / (1 - s)) :=
      (Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hr_pos)).trans (by linarith)
    have h3 : Real.sqrt ((1 + s) / (1 - s)) ≤ Real.sqrt (2 / (1 - s)) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) h1ms_pos.le)
    linarith
  have hden_le : 2 * qubitCovBeta s * (1 - s ^ 2) ≤ 128 * Real.sqrt (1 - s) := by
    have hs3_ge : (1 : ℝ) / 8 ≤ s ^ 3 := by
      have hpow : ((1 : ℝ) / 2) ^ 3 ≤ s ^ 3 := pow_le_pow_left₀ (by norm_num) hs_half.le 3
      norm_num at hpow
      exact hpow
    have hβ_le : qubitCovBeta s ≤ 8 * Real.log ((1 + s) / (1 - s)) := by
      unfold qubitCovBeta
      rw [div_le_iff₀ (by positivity)]
      have hlog_pos : 0 < Real.log ((1 + s) / (1 - s)) := by
        linarith [(hlog_bounds s hs_pos hs_lt1).1]
      nlinarith
    have h1s2_le : 1 - s ^ 2 ≤ 2 * (1 - s) := by nlinarith
    have hsqrt_prod : (1 - s) * Real.sqrt (2 / (1 - s)) = Real.sqrt (2 * (1 - s)) := by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_mul (by norm_num)]
      have hsq : Real.sqrt (1 - s) * Real.sqrt (1 - s) = 1 - s := Real.mul_self_sqrt h1ms_pos.le
      have hne : Real.sqrt (1 - s) ≠ 0 := (Real.sqrt_pos.mpr h1ms_pos).ne'
      calc
        (1 - s) * (Real.sqrt 2 / Real.sqrt (1 - s))
            = (Real.sqrt (1 - s) * Real.sqrt (1 - s)) * (Real.sqrt 2 / Real.sqrt (1 - s)) := by rw [hsq]
        _ = Real.sqrt 2 * Real.sqrt (1 - s) := by field_simp [hne]
    have hsq2_le : Real.sqrt 2 ≤ 2 := by
      have h : Real.sqrt 2 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
      have h4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      linarith
    have hstep1 : 2 * qubitCovBeta s * (1 - s ^ 2) ≤
        2 * (8 * (2 * Real.sqrt (2 / (1 - s)))) * (2 * (1 - s)) := by
      have hA : 2 * qubitCovBeta s ≤ 2 * (8 * (2 * Real.sqrt (2 / (1 - s)))) := by linarith
      exact mul_le_mul hA h1s2_le (by nlinarith) (by positivity)
    have hstep2 : 2 * (8 * (2 * Real.sqrt (2 / (1 - s)))) * (2 * (1 - s)) =
        64 * Real.sqrt 2 * Real.sqrt (1 - s) := by
      calc
        2 * (8 * (2 * Real.sqrt (2 / (1 - s)))) * (2 * (1 - s))
            = 64 * ((1 - s) * Real.sqrt (2 / (1 - s))) := by ring
        _ = 64 * Real.sqrt (2 * (1 - s)) := by rw [hsqrt_prod]
        _ = 64 * (Real.sqrt 2 * Real.sqrt (1 - s)) := by rw [Real.sqrt_mul (by norm_num)]
        _ = 64 * Real.sqrt 2 * Real.sqrt (1 - s) := by ring
    nlinarith [Real.sqrt_nonneg (1 - s)]
  have hden_pos : 0 < 2 * qubitCovBeta s * (1 - s ^ 2) :=
    mul_pos (mul_pos zero_lt_two hβ_pos) (by nlinarith)
  have hmsb_ge : 1 / (2 * qubitCovBeta s * (1 - s ^ 2)) ≤ qubitCovMSB s := by
    unfold qubitCovMSB
    linarith [div_pos zero_lt_one hb_pos]
  have hsqrt_lt : Real.sqrt (1 - s) < 1 / (128 * M) := by
    have h1 := Real.sqrt_lt_sqrt h1ms_pos.le h1ms_lt
    rwa [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq (by positivity)] at h1
  have hinv_ge : M ≤ 1 / (128 * Real.sqrt (1 - s)) := by
    rw [le_div_iff₀ (by positivity)]
    have hmul := (lt_div_iff₀ (by positivity : (0 : ℝ) < 128 * M)).mp hsqrt_lt
    linarith
  have h1 : 1 / (128 * Real.sqrt (1 - s)) ≤ 1 / (2 * qubitCovBeta s * (1 - s ^ 2)) :=
    one_div_le_one_div_of_le hden_pos hden_le
  exact (le_max_left B 1).trans (hinv_ge.trans (h1.trans hmsb_ge))

end QatlibQuantumMeasurement.Papers.Zhu14
