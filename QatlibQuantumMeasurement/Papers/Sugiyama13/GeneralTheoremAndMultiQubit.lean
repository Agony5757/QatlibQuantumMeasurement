/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import QatlibQuantumMeasurement.Papers.Sugiyama13.CountModel
public import QatlibQuantumMeasurement.Papers.Sugiyama13.LossyENM
public import QuantumInfo.ForMathlib.MatrixNorm.TraceNorm
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# General-dimension Theorem 1, `k`-qubit lossy Pauli tomography, and CLS Theorem 2 (1306.4191v3)

This module completes the formalization of T. Sugiyama, P. S. Turner, and M. Murao,
*Precision-guaranteed quantum tomography*, Phys. Rev. Lett. 111, 160406 (2013),
arXiv:1306.4191v3 (`Sugiyama13`), extending the existing 1-qubit modules to arbitrary finite
dimension `d ≥ 2` and arbitrary `k`-qubit systems:

1. General-dimension Hilbert–Schmidt distance `Δ^HS` (Eq. (5)), trace distance `Δ^T` (Eq. (6)),
   squared-fidelity infidelity `Δ^IF` (Eq. (7)), Powers–Størmer and Fuchs–van de Graaf bounds,
   and exact dimensional inequalities Eqs. (A19)–(A20).
2. Arbitrary `d`-dimensional Bloch representation, convexity of the physical Bloch set, full
   Theorem 1 (Eqs. (11)–(14)) for all three loss functions (`Δ^HS`, `Δ^T`, `Δ^IF`), state
   preparation precision bounds (Eqs. (15)–(18)), explicit sample-complexity sufficiency, and
   exponential decay of the failure bound as `N → ∞`.
3. Arbitrary `k`-qubit lossy Pauli state tomography (Eq. (19) and Appendix B Eqs. (B5)–(B25)):
   product design and left-inverse `B_{β,(i,m)}` (Eq. (B16)), exact range constants
   `c_β = 3^{k-l} / (2^{k-3} η^{2(k-l)})` (Eq. (B20)), combinatorial identity-count multiplicity
   `3^{k-l} C(k, l)`, general `CL(k)` (Eq. (19)/(B23)), explicit `k = 1` (Eq. (B24)) and `k = 2`
   (Eq. (B25)) formulas, and the Fig. 2 numerical check (`k = 1, δ = 0.07, η = 0.9, N = 7500`).
4. Systematic and numerical error propagation (Appendices C–D, Eqs. (C5)–(C7), (D1)–(D2)) and
   Constrained Least Squares (CLS) Theorem 2 (Appendix E, Eqs. (E1)–(E12)) with comparison to ENM.
-/

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.Sugiyama13

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped BigOperators ComplexOrder MatrixOrder NNReal

/-! ## Section 1: General-dimension distances, Powers–Størmer, and Eqs. (A19)–(A20) -/

/-- Normalized Hilbert–Schmidt distance of Eq. (5):
`Δ^HS(ρ', ρ) = (1 / √2) √(Tr((ρ' - ρ)† (ρ' - ρ)))`. -/
public noncomputable def hsDist {ι : Type*} [Fintype ι] (ρ' ρ : Matrix ι ι ℂ) : ℝ :=
  Real.sqrt (((ρ' - ρ)ᴴ * (ρ' - ρ)).trace.re) / Real.sqrt 2

/-- Trace distance of Eq. (6): `Δ^T(ρ', ρ) = (1 / 2) Tr |ρ' - ρ|`. -/
public noncomputable def traceDist {ι : Type*} [Fintype ι] (ρ' ρ : Matrix ι ι ℂ) : ℝ :=
  (ρ' - ρ).traceNorm / 2

/-- Uhlmann root-fidelity `F_root(ρ', ρ) = ‖√ρ' √ρ‖_1 = Tr √(√ρ' ρ √ρ')`. -/
public noncomputable def uhlmannFidelity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ' ρ : Matrix ι ι ℂ) : ℝ :=
  (CFC.sqrt ρ' * CFC.sqrt ρ).traceNorm

/-- Squared-fidelity infidelity of Eq. (7):
`Δ^IF(ρ', ρ) = 1 - (Tr √(√ρ' ρ √ρ'))²`. -/
public noncomputable def infidelity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ' ρ : Matrix ι ι ℂ) : ℝ :=
  1 - (uhlmannFidelity ρ' ρ) ^ 2

/-- For positive semidefinite matrices, `uhlmannFidelity ρ' ρ` equals
`Re Tr √(√ρ' ρ √ρ')` as written inside Eq. (7). -/
public theorem uhlmannFidelity_eq_trace_sqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ' ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) :
    uhlmannFidelity ρ' ρ = (CFC.sqrt (CFC.sqrt ρ' * ρ * CFC.sqrt ρ')).trace.re := by
  have hsqrt_ρ' : (CFC.sqrt ρ').PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ')
  have hsqrt_ρ : (CFC.sqrt ρ).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)
  have hprod : (CFC.sqrt ρ * CFC.sqrt ρ')ᴴ * (CFC.sqrt ρ * CFC.sqrt ρ') =
      CFC.sqrt ρ' * ρ * CFC.sqrt ρ' := by
    rw [Matrix.conjTranspose_mul, hsqrt_ρ'.isHermitian.eq, hsqrt_ρ.isHermitian.eq,
      Matrix.mul_assoc, ← Matrix.mul_assoc (CFC.sqrt ρ),
      CFC.sqrt_mul_sqrt_self ρ (Matrix.nonneg_iff_posSemidef.mpr hρ), ← Matrix.mul_assoc]
  have hconj : (CFC.sqrt ρ' * CFC.sqrt ρ).traceNorm = (CFC.sqrt ρ * CFC.sqrt ρ').traceNorm := by
    rw [← Matrix.traceNorm_conjTranspose, Matrix.conjTranspose_mul,
      hsqrt_ρ'.isHermitian.eq, hsqrt_ρ.isHermitian.eq]
  rw [uhlmannFidelity, hconj, Matrix.traceNorm, hprod]
  rfl

/-- Uhlmann root-fidelity is nonnegative. -/
public theorem uhlmannFidelity_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ' ρ : Matrix ι ι ℂ) : 0 ≤ uhlmannFidelity ρ' ρ :=
  Matrix.traceNorm_nonneg _

/-- Uhlmann root-fidelity is symmetric for positive semidefinite states. -/
public theorem uhlmannFidelity_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ' ρ : Matrix ι ι ℂ} :
    uhlmannFidelity ρ' ρ = uhlmannFidelity ρ ρ' := by
  have h1 : (CFC.sqrt ρ').IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ')).isHermitian
  have h2 : (CFC.sqrt ρ).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian
  rw [uhlmannFidelity, uhlmannFidelity, ← Matrix.traceNorm_conjTranspose,
    Matrix.conjTranspose_mul, h1.eq, h2.eq]

/-- For unit-trace positive semidefinite states, `uhlmannFidelity ρ' ρ ≤ 1`. -/
public theorem uhlmannFidelity_le_one {ι : Type*} [Fintype ι] [hDec : DecidableEq ι]
    {ρ' ρ : Matrix ι ι ℂ} (hρ' : ρ'.PosSemidef) (hρ : ρ.PosSemidef)
    (htr' : ρ'.trace = 1) (htr : ρ.trace = 1) :
    uhlmannFidelity ρ' ρ ≤ 1 := by
  obtain rfl : hDec = Classical.decEq ι := Subsingleton.elim _ _
  let : DecidableEq ι := Classical.decEq ι
  set A : Matrix ι ι ℂ := CFC.sqrt ρ'
  set B : Matrix ι ι ℂ := CFC.sqrt ρ
  have hA : A.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ')).isHermitian
  have hB : B.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian
  have hAA : A * A = ρ' := CFC.sqrt_mul_sqrt_self ρ' (Matrix.nonneg_iff_posSemidef.mpr hρ')
  have hBB : B * B = ρ := CFC.sqrt_mul_sqrt_self ρ (Matrix.nonneg_iff_posSemidef.mpr hρ)
  obtain ⟨U, hU⟩ := (Matrix.traceNorm_eq_max_re_tr_U (A * B)).left
  have hUu : U.valᴴ * U.val = 1 := Unitary.coe_star_mul_self U
  set X : Matrix ι ι ℂ := U.val * A - B
  have hX_psd : (Xᴴ * X).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self X
  have htr_nonneg : 0 ≤ (Xᴴ * X).trace.re :=
    (Complex.nonneg_iff.mp hX_psd.trace_nonneg).1
  have hgram : Xᴴ * X = ρ' + ρ - (B * (U.val * A))ᴴ - B * (U.val * A) := by
    have hUA : (U.val * A)ᴴ * (U.val * A) = ρ' := by
      rw [Matrix.conjTranspose_mul, hA.eq, Matrix.mul_assoc, ← Matrix.mul_assoc U.valᴴ,
        hUu, Matrix.one_mul, hAA]
    have hBUA : (B * (U.val * A))ᴴ = (U.val * A)ᴴ * B := by
      rw [Matrix.conjTranspose_mul, hB.eq]
    dsimp only [X]
    rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      hUA, hB.eq, hBB, hBUA]
    abel
  have htr_conj : ((B * (U.val * A))ᴴ).trace.re = (B * (U.val * A)).trace.re := by
    rw [Matrix.trace_conjTranspose]
    simp
  have htr_cyc : (B * (U.val * A)).trace = (U.val * (A * B)).trace := by
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
  have htr_X : (Xᴴ * X).trace.re = 2 - 2 * uhlmannFidelity ρ' ρ := by
    rw [hgram, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_add, htr', htr,
      Complex.sub_re, Complex.sub_re, Complex.add_re, htr_conj, htr_cyc, hU]
    simp only [Complex.one_re, uhlmannFidelity]
    ring
  linarith

/-- Powers–Størmer inequality in arbitrary finite dimension:
`Tr((√ρ' - √ρ)²) ≤ ‖ρ' - ρ‖₁` for all positive semidefinite complex matrices `ρ', ρ`. -/
public theorem powers_stormer_ineq {ι : Type*} [Fintype ι] [hDec : DecidableEq ι]
    {ρ' ρ : Matrix ι ι ℂ} (hρ' : ρ'.PosSemidef) (hρ : ρ.PosSemidef) :
    (((CFC.sqrt ρ' - CFC.sqrt ρ)ᴴ * (CFC.sqrt ρ' - CFC.sqrt ρ)).trace).re ≤
      (ρ' - ρ).traceNorm := by
  obtain rfl : hDec = Classical.decEq ι := Subsingleton.elim _ _
  let : DecidableEq ι := Classical.decEq ι
  set A : Matrix ι ι ℂ := CFC.sqrt ρ'
  set B : Matrix ι ι ℂ := CFC.sqrt ρ
  have hA_psd : A.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ')
  have hB_psd : B.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)
  have hAA : A * A = ρ' := CFC.sqrt_mul_sqrt_self ρ' (Matrix.nonneg_iff_posSemidef.mpr hρ')
  have hBB : B * B = ρ := CFC.sqrt_mul_sqrt_self ρ (Matrix.nonneg_iff_posSemidef.mpr hρ)
  set X : Matrix ι ι ℂ := A - B
  set Y : Matrix ι ι ℂ := A + B
  have hX : X.IsHermitian := hA_psd.isHermitian.sub hB_psd.isHermitian
  set U : Matrix.unitaryGroup ι ℂ := hX.eigenvectorUnitary
  have hUu1 : U.valᴴ * U.val = 1 := Unitary.coe_star_mul_self U
  have hUu2 : U.val * U.valᴴ = 1 := Unitary.coe_mul_star_self U
  let sgn : ι → ℂ := fun i => if 0 ≤ hX.eigenvalues i then 1 else -1
  have hsgn_sq : ∀ i, sgn i * sgn i = 1 := by
    intro i; dsimp [sgn]; split_ifs <;> norm_num
  have hsgn_star : ∀ i, star (sgn i) = sgn i := by
    intro i; dsimp [sgn]; split_ifs <;> simp
  let Smat : Matrix ι ι ℂ := U.val * Matrix.diagonal sgn * U.valᴴ
  have hS_mem : Smat ∈ Matrix.unitaryGroup ι ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    have hSH : star Smat = Smat := by
      change Smatᴴ = Smat
      dsimp only [Smat]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
      congr 2
      ext i j
      by_cases hij : i = j
      · subst hij; simp [Matrix.diagonal, hsgn_star]
      · simp [Matrix.diagonal, hij]
    rw [hSH]
    dsimp only [Smat]
    calc
      U.val * Matrix.diagonal sgn * U.valᴴ * (U.val * Matrix.diagonal sgn * U.valᴴ)
          = U.val * Matrix.diagonal sgn * (U.valᴴ * U.val) * Matrix.diagonal sgn * U.valᴴ := by
            simp [Matrix.mul_assoc]
      _ = U.val * (Matrix.diagonal sgn * Matrix.diagonal sgn) * U.valᴴ := by
            rw [hUu1, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = U.val * (1 : Matrix ι ι ℂ) * U.valᴴ := by
            rw [Matrix.diagonal_mul_diagonal]
            congr 2
            ext i j
            by_cases hij : i = j
            · subst hij; simp [Matrix.diagonal, hsgn_sq]
            · simp [Matrix.diagonal, hij]
      _ = 1 := by rw [Matrix.mul_one, hUu2]
  let S : Matrix.unitaryGroup ι ℂ := ⟨Smat, hS_mem⟩
  let absDiag : Matrix ι ι ℂ := Matrix.diagonal (fun i => ((|hX.eigenvalues i| : ℝ) : ℂ))
  have hX_spec : X = U.val * Matrix.diagonal (fun i => (hX.eigenvalues i : ℂ)) * U.valᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using
      hX.spectral_theorem
  have hSX_eq : Smat * X = U.val * absDiag * U.valᴴ := by
    dsimp only [Smat, absDiag]
    conv_lhs => rw [hX_spec]
    calc
      U.val * Matrix.diagonal sgn * U.valᴴ *
          (U.val * Matrix.diagonal (fun i => (hX.eigenvalues i : ℂ)) * U.valᴴ)
          = U.val * Matrix.diagonal sgn * (U.valᴴ * U.val) *
              Matrix.diagonal (fun i => (hX.eigenvalues i : ℂ)) * U.valᴴ := by
            simp [Matrix.mul_assoc]
      _ = U.val * (Matrix.diagonal sgn *
              Matrix.diagonal (fun i => (hX.eigenvalues i : ℂ))) * U.valᴴ := by
            rw [hUu1, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = U.val * Matrix.diagonal (fun i => ((|hX.eigenvalues i| : ℝ) : ℂ)) * U.valᴴ := by
            rw [Matrix.diagonal_mul_diagonal]
            congr 2
            ext i j
            by_cases hij : i = j
            · subst hij
              simp only [Matrix.diagonal_apply_eq, sgn]
              split_ifs with h0
              · simp [abs_of_nonneg h0]
              · simp [abs_of_neg (lt_of_not_ge h0)]
            · simp [Matrix.diagonal, hij]
  have hXS_eq : X * Smat = U.val * absDiag * U.valᴴ := by
    dsimp only [Smat, absDiag]
    conv_lhs => rw [hX_spec]
    calc
      U.val * Matrix.diagonal (fun i => (hX.eigenvalues i : ℂ)) * U.valᴴ *
          (U.val * Matrix.diagonal sgn * U.valᴴ)
          = U.val * Matrix.diagonal (fun i => (hX.eigenvalues i : ℂ)) * (U.valᴴ * U.val) *
              Matrix.diagonal sgn * U.valᴴ := by
            simp [Matrix.mul_assoc]
      _ = U.val * (Matrix.diagonal (fun i => (hX.eigenvalues i : ℂ)) *
              Matrix.diagonal sgn) * U.valᴴ := by
            rw [hUu1, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = U.val * Matrix.diagonal (fun i => ((|hX.eigenvalues i| : ℝ) : ℂ)) * U.valᴴ := by
            rw [Matrix.diagonal_mul_diagonal]
            congr 2
            ext i j
            by_cases hij : i = j
            · subst hij
              simp only [Matrix.diagonal_apply_eq, sgn]
              split_ifs with h0
              · simp [abs_of_nonneg h0]
              · simp [abs_of_neg (lt_of_not_ge h0)]
            · simp [Matrix.diagonal, hij]
  have hdiff2 : (2 : ℂ) • (ρ' - ρ) = X * Y + Y * X := by
    dsimp only [X, Y]
    rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub,
      Matrix.mul_sub, hAA, hBB, two_smul]
    abel
  have hcyc : (U.val * absDiag * U.valᴴ * Y).trace = (absDiag * (U.valᴴ * Y * U.val)).trace := by
    have h1 : U.val * absDiag * U.valᴴ * Y = U.val * (absDiag * (U.valᴴ * Y)) := by
      simp [Matrix.mul_assoc]
    rw [h1, Matrix.trace_mul_comm]
    simp [Matrix.mul_assoc]
  have htr_S : (S.val * (ρ' - ρ)).trace =
      (absDiag * (U.valᴴ * Y * U.val)).trace := by
    have h2 : (2 : ℂ) * (S.val * (ρ' - ρ)).trace =
        (2 : ℂ) * (absDiag * (U.valᴴ * Y * U.val)).trace := by
      have hLHS : (2 : ℂ) * (S.val * (ρ' - ρ)).trace = (Smat * ((2 : ℂ) • (ρ' - ρ))).trace := by
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      rw [hLHS, hdiff2, Matrix.mul_add, Matrix.trace_add]
      have ht1 : (Smat * (X * Y)).trace = (absDiag * (U.valᴴ * Y * U.val)).trace := by
        rw [← Matrix.mul_assoc, hSX_eq, hcyc]
      have ht2 : (Smat * (Y * X)).trace = (absDiag * (U.valᴴ * Y * U.val)).trace := by
        rw [Matrix.trace_mul_comm, Matrix.mul_assoc, hXS_eq, Matrix.trace_mul_comm, hcyc]
      rw [ht1, ht2]
      ring
    exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h2
  set A' : Matrix ι ι ℂ := U.valᴴ * A * U.val
  set B' : Matrix ι ι ℂ := U.valᴴ * B * U.val
  have hA'_psd : A'.PosSemidef := hA_psd.conjTranspose_mul_mul_same U.val
  have hB'_psd : B'.PosSemidef := hB_psd.conjTranspose_mul_mul_same U.val
  have hY'_eq : U.valᴴ * Y * U.val = A' + B' := by
    dsimp only [Y, A', B']
    rw [Matrix.mul_add, Matrix.add_mul]
  have hX'_eq : A' - B' = Matrix.diagonal (fun i => (hX.eigenvalues i : ℂ)) := by
    have h1 : A' - B' = U.valᴴ * X * U.val := by
      dsimp only [X, A', B']
      rw [Matrix.mul_sub, Matrix.sub_mul]
    rw [h1]
    conv_lhs => rw [hX_spec]
    calc
      U.valᴴ * (U.val * Matrix.diagonal (fun i => (hX.eigenvalues i : ℂ)) * U.valᴴ) * U.val
          = (U.valᴴ * U.val) * Matrix.diagonal (fun i => (hX.eigenvalues i : ℂ)) *
              (U.valᴴ * U.val) := by simp [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i => (hX.eigenvalues i : ℂ)) := by rw [hUu1, Matrix.one_mul, Matrix.mul_one]
  have hdiag_ge : ∀ i : ι, |hX.eigenvalues i| ≤ ((U.valᴴ * Y * U.val) i i).re := by
    intro i
    have ha : 0 ≤ A' i i := by
      simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using
        (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA'_psd).2 (Pi.single i 1)
    have hb : 0 ≤ B' i i := by
      simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using
        (Matrix.posSemidef_iff_dotProduct_mulVec.mp hB'_psd).2 (Pi.single i 1)
    have ha_re : 0 ≤ (A' i i).re := (Complex.nonneg_iff.mp ha).1
    have hb_re : 0 ≤ (B' i i).re := (Complex.nonneg_iff.mp hb).1
    have hdiff_i : (A' i i).re - (B' i i).re = hX.eigenvalues i := by
      have h := congrArg (fun M : Matrix ι ι ℂ => (M i i).re) hX'_eq
      simpa [Matrix.diagonal] using h
    rw [hY'_eq, Matrix.add_apply, Complex.add_re, ← hdiff_i]
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hX2_tr : ((Xᴴ * X).trace).re = ∑ i : ι, (hX.eigenvalues i) ^ 2 := by
    rw [hX.eq]
    have hmul :
        X * X = U.val * Matrix.diagonal (fun i => ((hX.eigenvalues i) ^ 2 : ℂ)) * U.valᴴ := by
      conv_lhs => rw [hX_spec]
      calc
        U.val * Matrix.diagonal (fun i => (hX.eigenvalues i : ℂ)) * U.valᴴ *
            (U.val * Matrix.diagonal (fun i => (hX.eigenvalues i : ℂ)) * U.valᴴ)
            = U.val * Matrix.diagonal (fun i => (hX.eigenvalues i : ℂ)) * (U.valᴴ * U.val) *
                Matrix.diagonal (fun i => (hX.eigenvalues i : ℂ)) * U.valᴴ := by
              simp [Matrix.mul_assoc]
        _ = U.val * (Matrix.diagonal (fun i => (hX.eigenvalues i : ℂ)) *
              Matrix.diagonal (fun i => (hX.eigenvalues i : ℂ))) * U.valᴴ := by
              rw [hUu1, Matrix.mul_one]; simp [Matrix.mul_assoc]
        _ = _ := by
              rw [Matrix.diagonal_mul_diagonal]
              congr 2; ext i j
              by_cases hij : i = j
              · subst hij; simp [Matrix.diagonal, sq]
              · simp [Matrix.diagonal, hij]
    rw [hmul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUu1, Matrix.one_mul,
      Matrix.trace_diagonal]
    simp [Complex.re_sum, ← Complex.ofReal_pow]
  have hS_re : ((S.val * (ρ' - ρ)).trace).re =
      ∑ i : ι, |hX.eigenvalues i| * ((U.valᴴ * Y * U.val) i i).re := by
    rw [htr_S, Matrix.trace]
    simp [absDiag, Matrix.mul_apply, Matrix.diagonal, Complex.re_sum]
  have hS_le : ((S.val * (ρ' - ρ)).trace).re ≤ (ρ' - ρ).traceNorm :=
    (Matrix.traceNorm_eq_max_re_tr_U (ρ' - ρ)).right ⟨S, rfl⟩
  calc
    (((CFC.sqrt ρ' - CFC.sqrt ρ)ᴴ * (CFC.sqrt ρ' - CFC.sqrt ρ)).trace).re
        = ∑ i : ι, (hX.eigenvalues i) ^ 2 := hX2_tr
    _ = ∑ i : ι, |hX.eigenvalues i| * |hX.eigenvalues i| := by
        refine Finset.sum_congr rfl fun i _ => by rw [← sq, sq_abs]
    _ ≤ ∑ i : ι, |hX.eigenvalues i| * ((U.valᴴ * Y * U.val) i i).re :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (hdiag_ge i) (abs_nonneg _)
    _ = ((S.val * (ρ' - ρ)).trace).re := hS_re.symm
    _ ≤ (ρ' - ρ).traceNorm := hS_le

/-- Fuchs–van de Graaf upper bound in arbitrary finite dimension:
`1 - F_root(ρ', ρ) ≤ Δ^T(ρ', ρ)` for all density matrices `ρ', ρ`. -/
public theorem one_sub_uhlmannFidelity_le_traceDist {ι : Type*} [Fintype ι] [hDec : DecidableEq ι]
    {ρ' ρ : Matrix ι ι ℂ} (hρ' : ρ'.PosSemidef) (hρ : ρ.PosSemidef)
    (htr' : ρ'.trace = 1) (htr : ρ.trace = 1) :
    1 - uhlmannFidelity ρ' ρ ≤ traceDist ρ' ρ := by
  obtain rfl : hDec = Classical.decEq ι := Subsingleton.elim _ _
  let : DecidableEq ι := Classical.decEq ι
  set A : Matrix ι ι ℂ := CFC.sqrt ρ'
  set B : Matrix ι ι ℂ := CFC.sqrt ρ
  have hA : A.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ')).isHermitian
  have hB : B.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian
  have hAA : A * A = ρ' := CFC.sqrt_mul_sqrt_self ρ' (Matrix.nonneg_iff_posSemidef.mpr hρ')
  have hBB : B * B = ρ := CFC.sqrt_mul_sqrt_self ρ (Matrix.nonneg_iff_posSemidef.mpr hρ)
  have hPS := powers_stormer_ineq hρ' hρ
  have htr_BA : (B * A).trace.re = (A * B).trace.re := by
    rw [Matrix.trace_mul_comm]
  have htr_diff : (((A - B)ᴴ * (A - B)).trace).re = 2 - 2 * (A * B).trace.re := by
    have h1 : (A - B)ᴴ * (A - B) = ρ' + ρ - A * B - B * A := by
      rw [Matrix.conjTranspose_sub, hA.eq, hB.eq, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
        hAA, hBB]
      abel
    rw [h1, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_add, htr', htr,
      Complex.sub_re, Complex.sub_re, Complex.add_re, htr_BA]
    simp only [Complex.one_re]
    ring
  have hre_le_F : (A * B).trace.re ≤ uhlmannFidelity ρ' ρ := by
    have hmem : (A * B).trace.re ∈
        {x : ℝ | ∃ U : Matrix.unitaryGroup ι ℂ, Complex.re ((U.val * (A * B)).trace) = x} :=
      ⟨1, by simp⟩
    exact (Matrix.traceNorm_eq_max_re_tr_U (A * B)).right hmem
  rw [traceDist]
  linarith

/-- Infidelity–trace-distance inequality used in Eq. (17) and Eq. (A20):
`Δ^IF(ρ', ρ) ≤ 2 Δ^T(ρ', ρ)` for all density matrices `ρ', ρ`. -/
public theorem infidelity_le_two_mul_traceDist {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ' ρ : Matrix ι ι ℂ} (hρ' : ρ'.PosSemidef) (hρ : ρ.PosSemidef)
    (htr' : ρ'.trace = 1) (htr : ρ.trace = 1) :
    infidelity ρ' ρ ≤ 2 * traceDist ρ' ρ := by
  have hF0 : 0 ≤ uhlmannFidelity ρ' ρ := uhlmannFidelity_nonneg ρ' ρ
  have hF1 : uhlmannFidelity ρ' ρ ≤ 1 := uhlmannFidelity_le_one hρ' hρ htr' htr
  have hFvdG := one_sub_uhlmannFidelity_le_traceDist hρ' hρ htr' htr
  unfold infidelity
  nlinarith

/-- Eq. (A19) in arbitrary finite dimension `d = Fintype.card ι`:
`Δ^T(ρ', ρ) ≤ √(d / 2) Δ^HS(ρ', ρ)` for all Hermitian matrices `ρ', ρ`. -/
public theorem traceDist_le_sqrt_dim_mul_hsDist {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ' ρ : Matrix ι ι ℂ} (hρ' : ρ'.IsHermitian) (hρ : ρ.IsHermitian) :
    traceDist ρ' ρ ≤ Real.sqrt ((Fintype.card ι : ℝ) / 2) * hsDist ρ' ρ := by
  set D : Matrix ι ι ℂ := ρ' - ρ
  have hD : D.IsHermitian := hρ'.sub hρ
  have htrN : D.traceNorm = ∑ i : ι, |hD.eigenvalues i| :=
    Matrix.traceNorm_Hermitian_eq_sum_abs_eigenvalues hD
  have hD2 : ((Dᴴ * D).trace).re = ∑ i : ι, (hD.eigenvalues i) ^ 2 := by
    rw [hD.eq]
    set U : Matrix.unitaryGroup ι ℂ := hD.eigenvectorUnitary
    have hspec : D = U.val * Matrix.diagonal (fun i => (hD.eigenvalues i : ℂ)) * U.valᴴ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using
        hD.spectral_theorem
    have hUu : U.valᴴ * U.val = 1 := Unitary.coe_star_mul_self U
    have hmul :
        D * D = U.val * Matrix.diagonal (fun i => ((hD.eigenvalues i) ^ 2 : ℂ)) * U.valᴴ := by
      conv_lhs => rw [hspec]
      calc
        U.val * Matrix.diagonal (fun i => (hD.eigenvalues i : ℂ)) * U.valᴴ *
            (U.val * Matrix.diagonal (fun i => (hD.eigenvalues i : ℂ)) * U.valᴴ)
            = U.val * Matrix.diagonal (fun i => (hD.eigenvalues i : ℂ)) * (U.valᴴ * U.val) *
                Matrix.diagonal (fun i => (hD.eigenvalues i : ℂ)) * U.valᴴ := by
              simp [Matrix.mul_assoc]
        _ = U.val * (Matrix.diagonal (fun i => (hD.eigenvalues i : ℂ)) *
              Matrix.diagonal (fun i => (hD.eigenvalues i : ℂ))) * U.valᴴ := by
              rw [hUu, Matrix.mul_one]; simp [Matrix.mul_assoc]
        _ = _ := by
              rw [Matrix.diagonal_mul_diagonal]
              congr 2; ext i j
              by_cases hij : i = j
              · subst hij; simp [Matrix.diagonal, sq]
              · simp [Matrix.diagonal, hij]
    rw [hmul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUu, Matrix.one_mul,
      Matrix.trace_diagonal]
    simp [Complex.re_sum, ← Complex.ofReal_pow]
  have hCS : (∑ i : ι, |hD.eigenvalues i|) ^ 2 ≤
      (Fintype.card ι : ℝ) * ∑ i : ι, (hD.eigenvalues i) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι => (1 : ℝ))
      (fun i => |hD.eigenvalues i|)
    simpa [sq_abs] using h
  have hRHS_nonneg : 0 ≤ Real.sqrt ((Fintype.card ι : ℝ) / 2) * hsDist ρ' ρ := by
    unfold hsDist; positivity
  have hLHS_nonneg : 0 ≤ traceDist ρ' ρ := by
    unfold traceDist; exact div_nonneg (Matrix.traceNorm_nonneg _) (by norm_num)
  rw [← sq_le_sq₀ hLHS_nonneg hRHS_nonneg]
  unfold traceDist hsDist
  rw [htrN, hD2, mul_pow, div_pow, div_pow,
    Real.sq_sqrt (by positivity),
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (hD.eigenvalues i)),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  linarith

/-- Eq. (A20) in arbitrary finite dimension `d = Fintype.card ι`:
`Δ^IF(ρ', ρ) ≤ √(2 d) Δ^HS(ρ', ρ)` for all density matrices `ρ', ρ`. -/
public theorem infidelity_le_sqrt_two_dim_mul_hsDist {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ' ρ : Matrix ι ι ℂ} (hρ' : ρ'.PosSemidef) (hρ : ρ.PosSemidef)
    (htr' : ρ'.trace = 1) (htr : ρ.trace = 1) :
    infidelity ρ' ρ ≤ Real.sqrt (2 * (Fintype.card ι : ℝ)) * hsDist ρ' ρ := by
  have h1 := infidelity_le_two_mul_traceDist hρ' hρ htr' htr
  have h2 := traceDist_le_sqrt_dim_mul_hsDist hρ'.isHermitian hρ.isHermitian
  have hsqrt : 2 * Real.sqrt ((Fintype.card ι : ℝ) / 2) =
      Real.sqrt (2 * (Fintype.card ι : ℝ)) := by
    calc
      2 * Real.sqrt ((Fintype.card ι : ℝ) / 2)
          = Real.sqrt (2 ^ 2) * Real.sqrt ((Fintype.card ι : ℝ) / 2) := by
            rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      _ = Real.sqrt (2 ^ 2 * ((Fintype.card ι : ℝ) / 2)) :=
            (Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2) _).symm
      _ = Real.sqrt (2 * (Fintype.card ι : ℝ)) := by congr 1; ring
  calc
    infidelity ρ' ρ ≤ 2 * traceDist ρ' ρ := h1
    _ ≤ 2 * (Real.sqrt ((Fintype.card ι : ℝ) / 2) * hsDist ρ' ρ) := by linarith
    _ = Real.sqrt (2 * (Fintype.card ι : ℝ)) * hsDist ρ' ρ := by rw [← mul_assoc, hsqrt]

/-! ## Section 2: General `d`-dimensional Bloch representation and Theorem 1 (Eqs. (11)–(18)) -/

/-- An orthonormal traceless Hermitian Bloch basis `λ₁, ..., λ_{d²-1}` of `d × d` complex
matrices satisfying `Tr(λ_α) = 0` and `Tr(λ_α λ_β) = 2 δ_{αβ}` (Sec. II). -/
public def IsGeneralBlochBasis {d : ℕ}
    (Λ : Fin (d ^ 2 - 1) → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  (∀ α, (Λ α).IsHermitian) ∧
  (∀ α, (Λ α).trace = 0) ∧
  (∀ α β, (Λ α * Λ β).trace = if α = β then 2 else 0)

/-- The general `d`-dimensional Bloch density matrix `ρ(s) = (1/d) I + (1/2) ∑_α s_α λ_α`
(Sec. II / Eq. (B9)). -/
public noncomputable def blochState {d : ℕ}
    (Λ : Fin (d ^ 2 - 1) → Matrix (Fin d) (Fin d) ℂ)
    (s : EuclideanSpace ℝ (Fin (d ^ 2 - 1))) : Matrix (Fin d) (Fin d) ℂ :=
  ((d : ℂ)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℂ) +
    ((1 / 2 : ℝ) : ℂ) • ∑ α : Fin (d ^ 2 - 1), (s α : ℂ) • Λ α

/-- Every `blochState Λ s` is Hermitian. -/
public theorem blochState_isHermitian {d : ℕ}
    {Λ : Fin (d ^ 2 - 1) → Matrix (Fin d) (Fin d) ℂ} (hΛ : IsGeneralBlochBasis Λ)
    (s : EuclideanSpace ℝ (Fin (d ^ 2 - 1))) :
    (blochState Λ s).IsHermitian := by
  unfold blochState
  rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  have h1 : star ((d : ℂ)⁻¹) = (d : ℂ)⁻¹ := by simp
  have h2 : star (((1 / 2 : ℝ) : ℂ)) = ((1 / 2 : ℝ) : ℂ) := by simp
  rw [h1, h2]
  congr 2
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Matrix.conjTranspose_smul, (hΛ.1 α).eq]
  simp

/-- Every `blochState Λ s` has trace `1` whenever `d ≥ 1`. -/
public theorem blochState_trace {d : ℕ} (hd : 0 < d)
    {Λ : Fin (d ^ 2 - 1) → Matrix (Fin d) (Fin d) ℂ} (hΛ : IsGeneralBlochBasis Λ)
    (s : EuclideanSpace ℝ (Fin (d ^ 2 - 1))) :
    (blochState Λ s).trace = 1 := by
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  unfold blochState
  rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Matrix.trace_smul,
    Matrix.trace_sum]
  simp [hΛ.2.1, Fintype.card_fin, smul_eq_mul, inv_mul_cancel₀ hdC]

/-- Exact Eq. (5) / Appendix A relation in arbitrary finite dimension `d`:
`Δ^HS(ρ(s'), ρ(s)) = ‖s' - s‖₂ / 2`. -/
public theorem hsDist_blochState_eq {d : ℕ}
    {Λ : Fin (d ^ 2 - 1) → Matrix (Fin d) (Fin d) ℂ} (hΛ : IsGeneralBlochBasis Λ)
    (s' s : EuclideanSpace ℝ (Fin (d ^ 2 - 1))) :
    hsDist (blochState Λ s') (blochState Λ s) = ‖s' - s‖ / 2 := by
  have hdiff : blochState Λ s' - blochState Λ s =
      ((1 / 2 : ℝ) : ℂ) • ∑ α : Fin (d ^ 2 - 1), ((s' α - s α : ℝ) : ℂ) • Λ α := by
    unfold blochState
    rw [add_sub_add_left_eq_sub, ← smul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← sub_smul, Complex.ofReal_sub]
  have hH : (blochState Λ s' - blochState Λ s).IsHermitian :=
    (blochState_isHermitian hΛ s').sub (blochState_isHermitian hΛ s)
  have htr : ((blochState Λ s' - blochState Λ s)ᴴ *
      (blochState Λ s' - blochState Λ s)).trace.re = ‖s' - s‖ ^ 2 / 2 := by
    rw [hH.eq, hdiff, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.trace_smul, smul_eq_mul, Matrix.sum_mul, Matrix.trace_sum]
    have hinner :
        ∑ α : Fin (d ^ 2 - 1),
          ((((s' α - s α : ℝ) : ℂ) • Λ α) *
            ∑ β : Fin (d ^ 2 - 1), ((s' β - s β : ℝ) : ℂ) • Λ β).trace =
          ∑ α : Fin (d ^ 2 - 1), (2 : ℂ) * ((s' α - s α : ℝ) : ℂ) ^ 2 := by
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Matrix.mul_sum, Matrix.trace_sum]
      rw [Finset.sum_eq_single α]
      · rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
          hΛ.2.2 α α]
        simp [sq]; ring
      · intro β _ hβα
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
          hΛ.2.2 α β, ite_eq_right (Ne.symm hβα)]
        simp
      · intro h; exact (h (Finset.mem_univ α)).elim
    rw [hinner]
    have hnorm : ‖s' - s‖ ^ 2 = ∑ α : Fin (d ^ 2 - 1), (s' α - s α) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      rfl
    rw [hnorm]
    have hcast :
        (((1 / 2 : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ) *
          ∑ α : Fin (d ^ 2 - 1), (2 : ℂ) * ((s' α - s α : ℝ) : ℂ) ^ 2) =
        (((∑ α : Fin (d ^ 2 - 1), (s' α - s α) ^ 2) / 2 : ℝ) : ℂ) := by
      push_cast
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun α _ => ?_
      ring
    rw [hcast, Complex.ofReal_re]
  unfold hsDist
  rw [htr, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _),
    div_div, ← sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- The physical Bloch set `S(H)` in arbitrary finite dimension `d`: all Bloch vectors `s` whose
corresponding operator `blochState Λ s` is positive semidefinite. -/
public def physicalBlochSet {d : ℕ}
    (Λ : Fin (d ^ 2 - 1) → Matrix (Fin d) (Fin d) ℂ) :
    Set (EuclideanSpace ℝ (Fin (d ^ 2 - 1))) :=
  {s | (blochState Λ s).PosSemidef}

/-- Convexity of the physical state set `S(H)` in arbitrary finite dimension `d`. -/
public theorem convex_physicalBlochSet {d : ℕ}
    (Λ : Fin (d ^ 2 - 1) → Matrix (Fin d) (Fin d) ℂ) :
    Convex ℝ (physicalBlochSet Λ) := by
  intro s1 hs1 s2 hs2 a b ha hb hab
  have hlin : blochState Λ (a • s1 + b • s2) =
      (a : ℂ) • blochState Λ s1 + (b : ℂ) • blochState Λ s2 := by
    unfold blochState
    have habC : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
    have hI : ((d : ℂ)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℂ) =
        (a : ℂ) • (((d : ℂ)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℂ)) +
        (b : ℂ) • (((d : ℂ)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℂ)) := by
      rw [← add_smul, habC, one_smul]
    have hsum :
        ∑ α : Fin (d ^ 2 - 1), (((a • s1 + b • s2) α : ℝ) : ℂ) • Λ α =
          (a : ℂ) • (∑ α : Fin (d ^ 2 - 1), (s1 α : ℂ) • Λ α) +
          (b : ℂ) • (∑ α : Fin (d ^ 2 - 1), (s2 α : ℂ) • Λ α) := by
      rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α _ => ?_
      change ((a * s1 α + b * s2 α : ℝ) : ℂ) • Λ α = _
      push_cast
      rw [add_smul, smul_smul, smul_smul]
    rw [hsum, smul_add, smul_add, smul_add, smul_comm ((1 / 2 : ℝ) : ℂ) (a : ℂ),
      smul_comm ((1 / 2 : ℝ) : ℂ) (b : ℂ)]
    conv_lhs => rw [hI]
    abel
  change (blochState Λ (a • s1 + b • s2)).PosSemidef
  rw [hlin]
  have haC : (0 : ℂ) ≤ (a : ℂ) := by exact_mod_cast ha
  have hbC : (0 : ℂ) ≤ (b : ℂ) := by exact_mod_cast hb
  exact (hs1.smul haC).add (hs2.smul hbC)

/-- The measurement-dependent range constant `c_α` of Eq. (14) (with `r^{(j)} = N / n^{(j)}` and
`N = ∑ j, n j`), evaluated using upper and lower bounds `hi, lo` on row `α` of `A_L⁻¹`. -/
public noncomputable def rangeConst {J : Type*} [Fintype J] {D : ℕ}
    (n : J → ℕ) (lo hi : Fin D → J → ℝ) (α : Fin D) : ℝ :=
  ∑ j : J, ((∑ j' : J, (n j' : ℝ)) / (n j : ℝ)) * (hi α j - lo α j) ^ 2

/-- The confidence level formula `CL` of Eq. (12):
`CL = 1 - 2 ∑_α exp(-(b / c_α) δ² N)`. -/
public noncomputable def confidenceLevel {D : ℕ} (b : ℝ) (c : Fin D → ℝ) (δ N : ℝ) : ℝ :=
  1 - ∑ α : Fin D, 2 * Real.exp (-(b / c α) * δ ^ 2 * N)

/-- Helper: algebraic simplification of the exponent `(b / c_α) * δ² * N`. -/
private theorem exponent_eq_rangeConst {J : Type*} [Fintype J] {D : ℕ}
    (n : J → ℕ) (hN : ∑ j : J, (n j : ℝ) ≠ 0)
    (lo hi : Fin D → J → ℝ) (b δ : ℝ) (α : Fin D) :
    -(b / rangeConst n lo hi α) * δ ^ 2 * (∑ j : J, (n j : ℝ)) =
      -(b * δ ^ 2) / (∑ j : J, (hi α j - lo α j) ^ 2 / (n j : ℝ)) := by
  have hc : rangeConst n lo hi α =
      (∑ j' : J, (n j' : ℝ)) * ∑ j : J, (hi α j - lo α j) ^ 2 / (n j : ℝ) := by
    unfold rangeConst
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hc]
  by_cases hs : ∑ j : J, (hi α j - lo α j) ^ 2 / (n j : ℝ) = 0
  · simp [hs]
  · field_simp [hN, hs]

section Theorem1General

variable {J : Type*} {M : J → Type*} [Fintype J] [∀ j, Fintype (M j)]
  [∀ j, DecidableEq (M j)] [∀ j, MeasurableSpace (M j)] [∀ j, MeasurableSingletonClass (M j)]

/-- **Theorem 1 (Hilbert–Schmidt case, Eqs. (11)–(14))**: for an arbitrary `d`-dimensional quantum
system (`d ≥ 2`), any informationally complete measurement family with left inverse `B`, and any
true physical state `ρ(s)`, the ENM failure probability with respect to `Δ^HS` satisfies
`P(Δ^HS(ρ^ENM_N, ρ) > δ) ≤ 2 ∑_α exp(-(b_HS / c_α) δ² N)` with `b_HS = 8 / (d² - 1)`. -/
public theorem theorem1_hs_bound {d : ℕ} (hd : 2 ≤ d)
    (Λ : Fin (d ^ 2 - 1) → Matrix (Fin d) (Fin d) ℂ) (hΛ : IsGeneralBlochBasis Λ)
    (n : J → ℕ) (hn : ∀ j, n j ≠ 0) [Nonempty J]
    (ν : (j : J) → Measure (M j)) [∀ j, IsProbabilityMeasure (ν j)]
    (A : (j : J) → M j → Fin (d ^ 2 - 1) → ℝ)
    (B : Fin (d ^ 2 - 1) → (j : J) → M j → ℝ)
    (offset : (j : J) → M j → ℝ)
    (truth : EuclideanSpace ℝ (Fin (d ^ 2 - 1)))
    (htruth : truth ∈ physicalBlochSet Λ)
    (hprob : ∀ j a, (ν j).real {a} = offset j a + ∑ k, A j a k * truth k)
    (hleft : ∀ i k, (∑ j, ∑ a, B i j a * A j a k) = if i = k then 1 else 0)
    (enm : ((t : Trial n) → M t.1) → EuclideanSpace ℝ (Fin (d ^ 2 - 1)))
    (hmem : ∀ y, enm y ∈ physicalBlochSet Λ)
    (hmin : ∀ y x, x ∈ physicalBlochSet Λ →
      ‖frequencyFit n y B offset - enm y‖ ^ 2 ≤ ‖frequencyFit n y B offset - x‖ ^ 2)
    (lo hi : Fin (d ^ 2 - 1) → J → ℝ) (hb : ∀ i j a, B i j a ∈ Set.Icc (lo i j) (hi i j))
    {δ : ℝ} (hδ : 0 ≤ δ) :
    let N : ℝ := ∑ j : J, (n j : ℝ)
    let bHS : ℝ := 8 / ((d ^ 2 - 1 : ℕ) : ℝ)
    (Measure.pi (fun t : Trial n => ν t.1)).real
      {y | δ < hsDist (blochState Λ (enm y)) (blochState Λ truth)} ≤
      1 - confidenceLevel bHS (rangeConst n lo hi) δ N := by
  intro N bHS
  have hDpos : 0 < d ^ 2 - 1 := Nat.sub_pos_of_lt (by nlinarith : 1 < d ^ 2)
  have hDne : ((d ^ 2 - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hDpos.ne'
  have hNpos : 0 < N := by
    obtain ⟨j0⟩ := ‹Nonempty J›
    have hj : (0 : ℝ) < (n j0 : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (hn j0))
    exact lt_of_lt_of_le hj
      (Finset.single_le_sum (fun j _ => Nat.cast_nonneg (n j)) (Finset.mem_univ j0))
  simp_rw [hsDist_blochState_eq hΛ]
  have htail := enm_product_hs_error_le hDpos n hn ν A B offset truth hprob hleft
    (convex_physicalBlochSet Λ) htruth enm hmem hmin lo hi hb hδ
  refine htail.trans_eq ?_
  unfold confidenceLevel
  rw [sub_sub_cancel]
  refine Finset.sum_congr rfl fun α _ => ?_
  congr 2
  rw [exponent_eq_rangeConst n hNpos.ne' lo hi bHS δ α]
  dsimp only [bHS]
  by_cases hs : ∑ j : J, (hi α j - lo α j) ^ 2 / (n j : ℝ) = 0
  · simp [hs]
  · field_simp [hDne, hs]

/-- **Theorem 1 (Trace-distance case, Eqs. (11)–(14))**: for an arbitrary `d`-dimensional quantum
system (`d ≥ 2`), the ENM failure probability with respect to `Δ^T` satisfies
`P(Δ^T(ρ^ENM_N, ρ) > δ) ≤ 2 ∑_α exp(-(b_T / c_α) δ² N)` with `b_T = 16 / (d (d² - 1))`. -/
public theorem theorem1_trace_bound {d : ℕ} (hd : 2 ≤ d)
    (Λ : Fin (d ^ 2 - 1) → Matrix (Fin d) (Fin d) ℂ) (hΛ : IsGeneralBlochBasis Λ)
    (n : J → ℕ) (hn : ∀ j, n j ≠ 0) [Nonempty J]
    (ν : (j : J) → Measure (M j)) [∀ j, IsProbabilityMeasure (ν j)]
    (A : (j : J) → M j → Fin (d ^ 2 - 1) → ℝ)
    (B : Fin (d ^ 2 - 1) → (j : J) → M j → ℝ)
    (offset : (j : J) → M j → ℝ)
    (truth : EuclideanSpace ℝ (Fin (d ^ 2 - 1)))
    (htruth : truth ∈ physicalBlochSet Λ)
    (hprob : ∀ j a, (ν j).real {a} = offset j a + ∑ k, A j a k * truth k)
    (hleft : ∀ i k, (∑ j, ∑ a, B i j a * A j a k) = if i = k then 1 else 0)
    (enm : ((t : Trial n) → M t.1) → EuclideanSpace ℝ (Fin (d ^ 2 - 1)))
    (hmem : ∀ y, enm y ∈ physicalBlochSet Λ)
    (hmin : ∀ y x, x ∈ physicalBlochSet Λ →
      ‖frequencyFit n y B offset - enm y‖ ^ 2 ≤ ‖frequencyFit n y B offset - x‖ ^ 2)
    (lo hi : Fin (d ^ 2 - 1) → J → ℝ) (hb : ∀ i j a, B i j a ∈ Set.Icc (lo i j) (hi i j))
    {δ : ℝ} (hδ : 0 ≤ δ) :
    let N : ℝ := ∑ j : J, (n j : ℝ)
    let bT : ℝ := 16 / ((d : ℝ) * ((d ^ 2 - 1 : ℕ) : ℝ))
    (Measure.pi (fun t : Trial n => ν t.1)).real
      {y | δ < traceDist (blochState Λ (enm y)) (blochState Λ truth)} ≤
      1 - confidenceLevel bT (rangeConst n lo hi) δ N := by
  intro N bT
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  set c : ℝ := Real.sqrt ((d : ℝ) / 2)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hsub : {y | δ < traceDist (blochState Λ (enm y)) (blochState Λ truth)} ⊆
      {y | δ / c < hsDist (blochState Λ (enm y)) (blochState Λ truth)} := by
    intro y hy
    change δ < traceDist (blochState Λ (enm y)) (blochState Λ truth) at hy
    have hA19 := traceDist_le_sqrt_dim_mul_hsDist
      (blochState_isHermitian hΛ (enm y)) (blochState_isHermitian hΛ truth)
    simp only [Fintype.card_fin] at hA19
    change δ / c < hsDist (blochState Λ (enm y)) (blochState Λ truth)
    rw [div_lt_iff₀ hc_pos]
    dsimp only [c]
    linarith
  have hmono :
      (Measure.pi (fun t : Trial n => ν t.1)).real
        {y | δ < traceDist (blochState Λ (enm y)) (blochState Λ truth)} ≤
      (Measure.pi (fun t : Trial n => ν t.1)).real
        {y | δ / c < hsDist (blochState Λ (enm y)) (blochState Λ truth)} :=
    measureReal_mono hsub
  have hHS := theorem1_hs_bound hd Λ hΛ n hn ν A B offset truth htruth hprob hleft
    enm hmem hmin lo hi hb (div_nonneg hδ hc_pos.le)
  refine hmono.trans (hHS.trans_eq ?_)
  unfold confidenceLevel
  rw [sub_sub_cancel, sub_sub_cancel]
  refine Finset.sum_congr rfl fun α _ => ?_
  congr 2
  have hc_sq : c ^ 2 = (d : ℝ) / 2 := Real.sq_sqrt (by positivity)
  have hDne : ((d ^ 2 - 1 : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt (by nlinarith : 1 < d ^ 2)).ne'
  rw [div_pow, hc_sq]
  dsimp only [bT]
  by_cases hrc : rangeConst n lo hi α = 0
  · simp [hrc]
  · field_simp [hd_pos.ne', hDne, hrc]
    ring

/-- **Theorem 1 (Infidelity case, Eqs. (11)–(14))**: for an arbitrary `d`-dimensional quantum
system (`d ≥ 2`), the ENM failure probability with respect to `Δ^IF` satisfies
`P(Δ^IF(ρ^ENM_N, ρ) > δ) ≤ 2 ∑_α exp(-(b_IF / c_α) δ² N)` with `b_IF = 4 / (d (d² - 1))`. -/
public theorem theorem1_infidelity_bound {d : ℕ} (hd : 2 ≤ d)
    (Λ : Fin (d ^ 2 - 1) → Matrix (Fin d) (Fin d) ℂ) (hΛ : IsGeneralBlochBasis Λ)
    (n : J → ℕ) (hn : ∀ j, n j ≠ 0) [Nonempty J]
    (ν : (j : J) → Measure (M j)) [∀ j, IsProbabilityMeasure (ν j)]
    (A : (j : J) → M j → Fin (d ^ 2 - 1) → ℝ)
    (B : Fin (d ^ 2 - 1) → (j : J) → M j → ℝ)
    (offset : (j : J) → M j → ℝ)
    (truth : EuclideanSpace ℝ (Fin (d ^ 2 - 1)))
    (htruth : truth ∈ physicalBlochSet Λ)
    (hprob : ∀ j a, (ν j).real {a} = offset j a + ∑ k, A j a k * truth k)
    (hleft : ∀ i k, (∑ j, ∑ a, B i j a * A j a k) = if i = k then 1 else 0)
    (enm : ((t : Trial n) → M t.1) → EuclideanSpace ℝ (Fin (d ^ 2 - 1)))
    (hmem : ∀ y, enm y ∈ physicalBlochSet Λ)
    (hmin : ∀ y x, x ∈ physicalBlochSet Λ →
      ‖frequencyFit n y B offset - enm y‖ ^ 2 ≤ ‖frequencyFit n y B offset - x‖ ^ 2)
    (lo hi : Fin (d ^ 2 - 1) → J → ℝ) (hb : ∀ i j a, B i j a ∈ Set.Icc (lo i j) (hi i j))
    {δ : ℝ} (hδ : 0 ≤ δ) :
    let N : ℝ := ∑ j : J, (n j : ℝ)
    let bIF : ℝ := 4 / ((d : ℝ) * ((d ^ 2 - 1 : ℕ) : ℝ))
    (Measure.pi (fun t : Trial n => ν t.1)).real
      {y | δ < infidelity (blochState Λ (enm y)) (blochState Λ truth)} ≤
      1 - confidenceLevel bIF (rangeConst n lo hi) δ N := by
  intro N bIF
  have hd_pos : 0 < d := by omega
  have hdR_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  set c : ℝ := Real.sqrt (2 * (d : ℝ))
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hsub : {y | δ < infidelity (blochState Λ (enm y)) (blochState Λ truth)} ⊆
      {y | δ / c < hsDist (blochState Λ (enm y)) (blochState Λ truth)} := by
    intro y hy
    change δ < infidelity (blochState Λ (enm y)) (blochState Λ truth) at hy
    have hA20 := infidelity_le_sqrt_two_dim_mul_hsDist
      (hmem y) htruth (blochState_trace hd_pos hΛ (enm y)) (blochState_trace hd_pos hΛ truth)
    simp only [Fintype.card_fin] at hA20
    change δ / c < hsDist (blochState Λ (enm y)) (blochState Λ truth)
    rw [div_lt_iff₀ hc_pos]
    dsimp only [c]
    linarith
  have hmono :
      (Measure.pi (fun t : Trial n => ν t.1)).real
        {y | δ < infidelity (blochState Λ (enm y)) (blochState Λ truth)} ≤
      (Measure.pi (fun t : Trial n => ν t.1)).real
        {y | δ / c < hsDist (blochState Λ (enm y)) (blochState Λ truth)} :=
    measureReal_mono hsub
  have hHS := theorem1_hs_bound hd Λ hΛ n hn ν A B offset truth htruth hprob hleft
    enm hmem hmin lo hi hb (div_nonneg hδ hc_pos.le)
  refine hmono.trans (hHS.trans_eq ?_)
  unfold confidenceLevel
  rw [sub_sub_cancel, sub_sub_cancel]
  refine Finset.sum_congr rfl fun α _ => ?_
  congr 2
  have hc_sq : c ^ 2 = 2 * (d : ℝ) := Real.sq_sqrt (by positivity)
  have hDne : ((d ^ 2 - 1 : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt (by nlinarith : 1 < d ^ 2)).ne'
  rw [div_pow, hc_sq]
  dsimp only [bIF]
  by_cases hrc : rangeConst n lo hi α = 0
  · simp [hrc]
  · field_simp [hdR_pos.ne', hDne, hrc]
    ring

/-- State-preparation evaluation bounds (Eqs. (15)–(18)): on the high-confidence event
`Δ^T(ρ^ENM_N, ρ) ≤ δ`, for any known target state `ρ*`,
1. `Δ^T(ρ*, ρ) ≤ Δ^T(ρ*, ρ^ENM_N) + δ` (Eqs. (15)–(16)),
2. `Δ^IF(ρ*, ρ) ≤ 2 (Δ^T(ρ*, ρ^ENM_N) + δ)` (Eq. (17)), and
3. `F(ρ*, ρ) := 1 - Δ^IF(ρ*, ρ) ≥ 1 - 2 (Δ^T(ρ*, ρ^ENM_N) + δ)` (Eq. (18)). -/
public theorem state_preparation_precision_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρstar ρest ρ : Matrix ι ι ℂ} {δ : ℝ}
    (hstar : ρstar.PosSemidef) (hρ : ρ.PosSemidef)
    (htr_star : ρstar.trace = 1) (htr_ρ : ρ.trace = 1)
    (hest : traceDist ρest ρ ≤ δ) :
    traceDist ρstar ρ ≤ traceDist ρstar ρest + δ ∧
    infidelity ρstar ρ ≤ 2 * (traceDist ρstar ρest + δ) ∧
    1 - 2 * (traceDist ρstar ρest + δ) ≤ 1 - infidelity ρstar ρ := by
  have htri : traceDist ρstar ρ ≤ traceDist ρstar ρest + traceDist ρest ρ := by
    unfold traceDist
    have hadd : ρstar - ρ = (ρstar - ρest) + (ρest - ρ) := by abel
    rw [hadd]
    have hle := Matrix.traceNorm_add_le (ρstar - ρest) (ρest - ρ)
    linarith
  have hT : traceDist ρstar ρ ≤ traceDist ρstar ρest + δ := by linarith
  have hIF : infidelity ρstar ρ ≤ 2 * (traceDist ρstar ρest + δ) :=
    (infidelity_le_two_mul_traceDist hstar hρ htr_star htr_ρ).trans (by linarith)
  exact ⟨hT, hIF, by linarith⟩

/-- Explicit sample-complexity sufficiency for Theorem 1 (Eq. (12)):
if `0 < c_α ≤ c_max` for all `α : Fin D`, `0 < b`, `0 < δ`, `0 < ε`, and
`N ≥ (c_max / (b * δ²)) * log(2 D / ε)`, then `confidenceLevel b c δ N ≥ 1 - ε`. -/
public theorem theorem1_sample_complexity {D : ℕ} (hD : 0 < D)
    {b c_max δ ε N : ℝ} (hb : 0 < b) (hcmax : 0 < c_max) (hδ : 0 < δ) (hε : 0 < ε)
    (hN0 : 0 ≤ N)
    {c : Fin D → ℝ} (hc_pos : ∀ α, 0 < c α) (hc_le : ∀ α, c α ≤ c_max)
    (hN : (c_max / (b * δ ^ 2)) * Real.log (2 * (D : ℝ) / ε) ≤ N) :
    1 - ε ≤ confidenceLevel b c δ N := by
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hterm : ∀ α : Fin D, 2 * Real.exp (-(b / c α) * δ ^ 2 * N) ≤ ε / (D : ℝ) := by
    intro α
    have hlog_le : Real.log (2 * (D : ℝ) / ε) ≤ (b / c α) * δ ^ 2 * N := by
      have h1 : (b / c_max) * δ ^ 2 * ((c_max / (b * δ ^ 2)) * Real.log (2 * (D : ℝ) / ε)) =
          Real.log (2 * (D : ℝ) / ε) := by
        field_simp [hb.ne', hcmax.ne', hδ.ne']
      have h2 : (b / c_max) * δ ^ 2 ≤ (b / c α) * δ ^ 2 := by
        have : b / c_max ≤ b / c α := div_le_div_of_nonneg_left hb.le (hc_pos α) (hc_le α)
        exact mul_le_mul_of_nonneg_right this (sq_nonneg δ)
      have hstep : Real.log (2 * (D : ℝ) / ε) ≤ (b / c_max) * δ ^ 2 * N := by
        rw [← h1]
        exact mul_le_mul_of_nonneg_left hN (by positivity)
      exact hstep.trans (mul_le_mul_of_nonneg_right h2 hN0)
    have hexp_le : Real.exp (-(b / c α) * δ ^ 2 * N) ≤ ε / (2 * (D : ℝ)) := by
      have hneg : -(b / c α) * δ ^ 2 * N ≤ -Real.log (2 * (D : ℝ) / ε) := by linarith
      calc
        Real.exp (-(b / c α) * δ ^ 2 * N)
            ≤ Real.exp (-Real.log (2 * (D : ℝ) / ε)) := Real.exp_le_exp.mpr hneg
        _ = (Real.exp (Real.log (2 * (D : ℝ) / ε)))⁻¹ := Real.exp_neg _
        _ = (2 * (D : ℝ) / ε)⁻¹ := by rw [Real.exp_log (by positivity)]
        _ = ε / (2 * (D : ℝ)) := by field_simp [hDpos.ne', hε.ne']
    have hmul : 2 * Real.exp (-(b / c α) * δ ^ 2 * N) ≤ 2 * (ε / (2 * (D : ℝ))) :=
      mul_le_mul_of_nonneg_left hexp_le (by norm_num)
    calc
      2 * Real.exp (-(b / c α) * δ ^ 2 * N) ≤ 2 * (ε / (2 * (D : ℝ))) := hmul
      _ = ε / (D : ℝ) := by field_simp [hDpos.ne']
  unfold confidenceLevel
  have hsum : ∑ α : Fin D, 2 * Real.exp (-(b / c α) * δ ^ 2 * N) ≤ ε := by
    calc
      ∑ α : Fin D, 2 * Real.exp (-(b / c α) * δ ^ 2 * N)
          ≤ ∑ _α : Fin D, (ε / (D : ℝ)) := Finset.sum_le_sum fun α _ => hterm α
      _ = (D : ℝ) * (ε / (D : ℝ)) := by simp
      _ = ε := mul_div_cancel₀ ε hDpos.ne'
  linarith

/-- Exponential decay of the Theorem 1 failure-probability upper bound as `N → ∞`:
`1 - confidenceLevel b c δ N → 0` as `N → ∞` whenever `b > 0`, `δ > 0`, and `c_α > 0`. -/
public theorem theorem1_failure_bound_tendsto_zero {D : ℕ}
    {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ)
    {c : Fin D → ℝ} (hc : ∀ α, 0 < c α) :
    Tendsto (fun N : ℝ => 1 - confidenceLevel b c δ N) atTop (𝓝 0) := by
  have hfun : (fun N : ℝ => 1 - confidenceLevel b c δ N) =
      fun N => ∑ α : Fin D, 2 * Real.exp (-(b / c α) * δ ^ 2 * N) := by
    funext N; unfold confidenceLevel; ring
  rw [hfun]
  have hzero : (0 : ℝ) = ∑ _α : Fin D, (0 : ℝ) := by simp
  rw [hzero]
  refine tendsto_finsetSum Finset.univ fun α _ => ?_
  have hrate : 0 < (b / c α) * δ ^ 2 := by have := hc α; positivity
  have hneg : Tendsto (fun N : ℝ => -((b / c α) * δ ^ 2) * N) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hrate) tendsto_id
  have hexp : Tendsto (fun N : ℝ => Real.exp (-(b / c α) * δ ^ 2 * N)) atTop (𝓝 0) := by
    have hrew : (fun N : ℝ => Real.exp (-(b / c α) * δ ^ 2 * N)) =
        fun N => Real.exp (-((b / c α) * δ ^ 2) * N) := by funext N; congr 1; ring
    rw [hrew]
    exact Real.tendsto_exp_atBot.comp hneg
  simpa using hexp.const_mul 2

end Theorem1General

/-! ## Section 3: Arbitrary `k`-qubit lossy Pauli tomography `CL(k)` (Eq. (19) & Appendix B) -/

/-- Single-qubit Pauli-with-identity index: `0 = I`, `1 = X`, `2 = Y`, `3 = Z`. -/
public abbrev PauliIdx (k : ℕ) := Fin k → Fin 4

/-- Non-identity `k`-qubit Pauli indices (`β ≠ 0`, cardinality `4^k - 1 = 2^(2k) - 1`). -/
public abbrev NonzeroPauliIdx (k : ℕ) := {β : PauliIdx k // β ≠ 0}

/-- Number of identity factors `l` appearing in `λ_β = 2^(-(k-1)/2) ⨂_{q} σ_{β_q}` (Appendix B). -/
public def pauliIdCount {k : ℕ} (β : PauliIdx k) : ℕ :=
  (Finset.univ.filter fun q : Fin k => β q = 0).card

/-- Single-qubit lossy Pauli design entry `a^{(j)}_{m, a}` (Eqs. (B5)–(B6)):
- for `a = 0` (identity): `(η/2, η/2, 1-η)` for `m = (+, -, loss)`,
- for `a = 1, 2, 3` (Pauli `X, Y, Z`, axis `a - 1`): `(η/2, -η/2, 0)` when `j = a - 1`, else `0`. -/
public noncomputable def singleLossyDesign (η : ℝ) (j m : Fin 3) (a : Fin 4) : ℝ :=
  if a = 0 then
    if m = 2 then 1 - η else η / 2
  else
    if j.val + 1 = a.val then
      if m = 0 then η / 2 else if m = 1 then -(η / 2) else 0
    else 0

/-- Single-qubit lossy Pauli inverse factor `b_{a, (j, m)}` (Appendix B, Eq. (B15)–(B16)):
- for `a = 0` (identity): `1 / 3` for all `(j, m)`,
- for `a = 1, 2, 3`: `1/η` for `(a-1, +)`, `-1/η` for `(a-1, -)`, `0` otherwise. -/
public noncomputable def singleLossyInverse (η : ℝ) (a : Fin 4) (j m : Fin 3) : ℝ :=
  if a = 0 then 1 / 3
  else if j.val + 1 = a.val then
    if m = 0 then 1 / η else if m = 1 then -(1 / η) else 0
  else 0

/-- Exact single-qubit biorthogonality:
`∑_{j, m} b_{a, (j, m)} * a^{(j)}_{m, a'} = δ_{a, a'}` for all `a, a' : Fin 4` and `η ≠ 0`. -/
public theorem singleLossy_biorthogonal {η : ℝ} (hη : η ≠ 0) (a a' : Fin 4) :
    (∑ j : Fin 3, ∑ m : Fin 3, singleLossyInverse η a j m * singleLossyDesign η j m a') =
      if a = a' then 1 else 0 := by
  fin_cases a <;> fin_cases a' <;>
    simp [singleLossyInverse, singleLossyDesign, Fin.sum_univ_three] <;>
    field_simp [hη] <;> ring

/-- Multi-qubit `k`-qubit lossy Pauli design matrix `A_{(i, m), β}` (Eqs. (B7)–(B11)):
for `β ≠ 0`, `A_{(i, m), β} = 2^((k-1)/2) * ∏_q singleLossyDesign η (i q) (m q) (β q)`.
(The normalization `2^((k-1)/2)` cancels the `2^(-(k-1)/2)` normalization of `λ_β` in Eq. (B8)
so that `p(m | Π^{η,(i)}, ρ) = a_0 + ∑_{β ≠ 0} A_{(i, m), β} s_β`.) -/
public noncomputable def kQubitLossyDesign (k : ℕ) (η : ℝ)
    (i m : Fin k → Fin 3) (β : PauliIdx k) : ℝ :=
  Real.sqrt ((2 : ℝ) ^ (k - 1)) * ∏ q : Fin k, singleLossyDesign η (i q) (m q) (β q)

/-- Multi-qubit `k`-qubit lossy Pauli left-inverse `B_{β, (i, m)}` of Eq. (B16):
`B_{β, (i, m)} = (1 / √(2^(k-1))) * ∏_q singleLossyInverse η (β q) (i q) (m q)`. -/
public noncomputable def kQubitLossyInverse (k : ℕ) (η : ℝ)
    (β : PauliIdx k) (i m : Fin k → Fin 3) : ℝ :=
  (Real.sqrt ((2 : ℝ) ^ (k - 1)))⁻¹ * ∏ q : Fin k, singleLossyInverse η (β q) (i q) (m q)

/-- Exact `k`-qubit left-inverse identity (Eq. (B12) & (B15)–(B16)):
`∑_{i, m} B_{β, (i, m)} * A_{(i, m), β'} = δ_{β, β'}` for all `β, β' : PauliIdx k` and `η ≠ 0`. -/
public theorem kQubitLossy_left_inverse (k : ℕ) {η : ℝ} (hη : η ≠ 0)
    (β β' : PauliIdx k) :
    (∑ i : Fin k → Fin 3, ∑ m : Fin k → Fin 3,
        kQubitLossyInverse k η β i m * kQubitLossyDesign k η i m β') =
      if β = β' then 1 else 0 := by
  have hsq : (Real.sqrt ((2 : ℝ) ^ (k - 1)))⁻¹ * Real.sqrt ((2 : ℝ) ^ (k - 1)) = 1 :=
    inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by positivity))
  have hfact :
      (∑ i : Fin k → Fin 3, ∑ m : Fin k → Fin 3,
          kQubitLossyInverse k η β i m * kQubitLossyDesign k η i m β') =
        ∑ p : Fin k → Fin 3 × Fin 3,
          ∏ q : Fin k, singleLossyInverse η (β q) (p q).1 (p q).2 *
            singleLossyDesign η (p q).1 (p q).2 (β' q) := by
    let e : (Fin k → Fin 3) × (Fin k → Fin 3) ≃ (Fin k → Fin 3 × Fin 3) :=
      { toFun := fun p q => (p.1 q, p.2 q)
        invFun := fun f => (fun q => (f q).1, fun q => (f q).2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv e _ _ fun ⟨i, m⟩ => ?_
    unfold kQubitLossyInverse kQubitLossyDesign
    calc
      (Real.sqrt (2 ^ (k - 1)))⁻¹ * (∏ q, singleLossyInverse η (β q) (i q) (m q)) *
          (Real.sqrt (2 ^ (k - 1)) * ∏ q, singleLossyDesign η (i q) (m q) (β' q))
          = ((Real.sqrt (2 ^ (k - 1)))⁻¹ * Real.sqrt (2 ^ (k - 1))) *
              ((∏ q, singleLossyInverse η (β q) (i q) (m q)) *
               (∏ q, singleLossyDesign η (i q) (m q) (β' q))) := by ring
      _ = ∏ q, singleLossyInverse η (β q) (i q) (m q) *
              singleLossyDesign η (i q) (m q) (β' q) := by
            rw [hsq, one_mul, Finset.prod_mul_distrib]
      _ = _ := rfl
  rw [hfact]
  rw [← Fintype.prod_sum (fun (q : Fin k) (x : Fin 3 × Fin 3) =>
    singleLossyInverse η (β q) x.1 x.2 * singleLossyDesign η x.1 x.2 (β' q))]
  have hinner : ∀ q : Fin k,
      (∑ x : Fin 3 × Fin 3, singleLossyInverse η (β q) x.1 x.2 *
          singleLossyDesign η x.1 x.2 (β' q)) = if β q = β' q then 1 else 0 := by
    intro q
    rw [Fintype.sum_prod_type]
    exact singleLossy_biorthogonal hη (β q) (β' q)
  simp_rw [hinner]
  by_cases hEq : β = β'
  · subst hEq; simp
  · rw [ite_eq_right hEq]
    have hex : ∃ q : Fin k, β q ≠ β' q := Function.ne_iff.mp hEq
    obtain ⟨q0, hq0⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ q0) (ite_eq_right hq0)

/-- The setting-dependent symmetric envelope `kQubitLossyRadius k η β i` (Eq. (B17)):
equals `1 / (√(2^(k-1)) * η^(k-l) * 3^l)` when setting `i` matches `β` on every non-identity
qubit, and `0` otherwise. -/
public noncomputable def kQubitLossyRadius (k : ℕ) (η : ℝ) (β : PauliIdx k)
    (i : Fin k → Fin 3) : ℝ :=
  if ∀ q : Fin k, β q ≠ 0 → (i q).val + 1 = (β q).val then
    1 / (Real.sqrt ((2 : ℝ) ^ (k - 1)) * η ^ (k - pauliIdCount β) * (3 : ℝ) ^ pauliIdCount β)
  else 0

/-- Exact envelope bound (Eqs. (B16)–(B17)): for every `k`, `η > 0`, `β`, setting `i`, and
outcome `m`, `B_{β, (i, m)} ∈ [-R(β, i), +R(β, i)]`. -/
public theorem kQubitLossyInverse_mem_Icc (k : ℕ) {η : ℝ} (hη : 0 < η)
    (β : PauliIdx k) (i m : Fin k → Fin 3) :
    kQubitLossyInverse k η β i m ∈
      Set.Icc (-kQubitLossyRadius k η β i) (kQubitLossyRadius k η β i) := by
  rw [Set.mem_Icc, ← abs_le]
  by_cases hmatch : ∀ q : Fin k, β q ≠ 0 → (i q).val + 1 = (β q).val
  · simp only [kQubitLossyRadius, ite_eq_left hmatch, kQubitLossyInverse, abs_mul, abs_inv,
      abs_of_nonneg (Real.sqrt_nonneg _), Finset.abs_prod]
    have hq_le : ∀ q : Fin k,
        |singleLossyInverse η (β q) (i q) (m q)| ≤
          if β q = 0 then (1 / 3 : ℝ) else 1 / η := by
      intro q
      by_cases h0 : β q = 0
      · simp [singleLossyInverse, h0]
      · have hm := hmatch q h0
        simp only [singleLossyInverse, ite_eq_right h0, ite_eq_left hm]
        split_ifs
        · rw [abs_of_pos (by positivity)]
        · rw [abs_neg, abs_of_pos (by positivity)]
        · rw [abs_zero]; positivity
    have hprod_le :
        (∏ q : Fin k, |singleLossyInverse η (β q) (i q) (m q)|) ≤
          ∏ q : Fin k, (if β q = 0 then (1 / 3 : ℝ) else 1 / η) := by
      classical
      have aux : ∀ s : Finset (Fin k),
          (∏ q ∈ s, |singleLossyInverse η (β q) (i q) (m q)|) ≤
            ∏ q ∈ s, (if β q = 0 then (1 / 3 : ℝ) else 1 / η) := by
        intro s
        refine Finset.induction_on s (by simp) fun a s ha ih => ?_
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        have h1 : 0 ≤ |singleLossyInverse η (β a) (i a) (m a)| := abs_nonneg _
        have h2 : 0 ≤ ∏ q ∈ s, (if β q = 0 then (1 / 3 : ℝ) else 1 / η) :=
          Finset.prod_nonneg fun q _ => by split_ifs <;> positivity
        exact mul_le_mul (hq_le a) ih (Finset.prod_nonneg fun q _ => abs_nonneg _)
          (h1.trans (hq_le a))
      exact aux Finset.univ
    have hprod_eval :
        (∏ q : Fin k, (if β q = 0 then (1 / 3 : ℝ) else 1 / η)) =
          ((3 : ℝ) ^ pauliIdCount β)⁻¹ * (η ^ (k - pauliIdCount β))⁻¹ := by
      rw [Finset.prod_ite]
      have hcard_compl :
          (Finset.univ.filter fun q : Fin k => ¬ β q = 0).card = k - pauliIdCount β := by
        have htot := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin k))) (p := fun q : Fin k => β q = 0)
        simp only [Finset.card_univ, Fintype.card_fin] at htot
        unfold pauliIdCount; omega
      simp only [Finset.prod_const, pauliIdCount, hcard_compl, one_div, inv_pow]
    calc
      (Real.sqrt ((2 : ℝ) ^ (k - 1)))⁻¹ * ∏ q : Fin k, |singleLossyInverse η (β q) (i q) (m q)|
          ≤ (Real.sqrt ((2 : ℝ) ^ (k - 1)))⁻¹ *
              (((3 : ℝ) ^ pauliIdCount β)⁻¹ * (η ^ (k - pauliIdCount β))⁻¹) := by
            rw [← hprod_eval]
            exact mul_le_mul_of_nonneg_left hprod_le (by positivity)
      _ = 1 / (Real.sqrt ((2 : ℝ) ^ (k - 1)) * η ^ (k - pauliIdCount β) *
              (3 : ℝ) ^ pauliIdCount β) := by
            field_simp [hη.ne', (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < (2 : ℝ) ^ (k - 1))).ne']
  · simp only [kQubitLossyRadius, ite_eq_right hmatch, abs_le]
    push Not at hmatch
    obtain ⟨q0, hq0_ne, hq0_mis⟩ := hmatch
    have hzero : kQubitLossyInverse k η β i m = 0 := by
      unfold kQubitLossyInverse
      have h0 : singleLossyInverse η (β q0) (i q0) (m q0) = 0 := by
        simp [singleLossyInverse, hq0_ne, hq0_mis]
      rw [Finset.prod_eq_zero (Finset.mem_univ q0) h0, mul_zero]
    simp [hzero]

/-- The number of `k`-qubit Pauli measurement settings matching `β` on every non-identity qubit
is `3 ^ (pauliIdCount β)` (Appendix B, Eq. (B19)). -/
public theorem card_matching_settings (k : ℕ) (β : PauliIdx k) :
    (Finset.univ.filter fun i : Fin k → Fin 3 =>
      ∀ q : Fin k, β q ≠ 0 → (i q).val + 1 = (β q).val).card =
      3 ^ pauliIdCount β := by
  let S : Finset (Fin k) := Finset.univ.filter fun q : Fin k => β q = 0
  let e : {i : Fin k → Fin 3 // ∀ q : Fin k, β q ≠ 0 → (i q).val + 1 = (β q).val} ≃
      (S → Fin 3) :=
    { toFun := fun i q => i.1 q.1
      invFun := fun f =>
        ⟨fun q => if hq : β q = 0 then f ⟨q, by simp [S, hq]⟩
                  else ⟨(β q).val - 1, by
                    have hlt := (β q).isLt
                    have hpos : 0 < (β q).val := Nat.pos_of_ne_zero (fun h => hq (Fin.ext h))
                    omega⟩,
         fun q hq => by
           simp only [dite_eq_right hq]
           have hpos : 0 < (β q).val := Nat.pos_of_ne_zero (fun h => hq (Fin.ext h))
           omega⟩
      left_inv := fun ⟨i, hi⟩ => by
        apply Subtype.ext
        funext q
        by_cases hq : β q = 0
        · simp [hq]
        · simp only [dite_eq_right hq]
          apply Fin.ext
          change (β q).val - 1 = (i q).val
          have := hi q hq
          omega
      right_inv := fun f => by
        funext ⟨q, hq⟩
        have h0 : β q = 0 := (Finset.mem_filter.mp hq).2
        simp [h0] }
  have h1 :
      (Finset.univ.filter fun i : Fin k → Fin 3 =>
        ∀ q : Fin k, β q ≠ 0 → (i q).val + 1 = (β q).val).card =
      Fintype.card {i : Fin k → Fin 3 // ∀ q : Fin k, β q ≠ 0 → (i q).val + 1 = (β q).val} := by
    rw [Fintype.card_subtype]
  rw [h1, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  rfl

/-- Exact Eq. (B20) formula for the balanced `k`-qubit lossy Pauli range constant `c_β`:
`∑_i 3^k * (2 R(β, i))² = 8 * 3^{k - l} / (2^k * η^{2(k - l)})` (which equals
`3^{k - l} / (2^{k - 3} * η^{2(k - l)})` as displayed in Eq. (B20)), where `l = pauliIdCount β`. -/
public theorem kQubitLossy_cBeta_eq {k : ℕ} (hk : 1 ≤ k) {η : ℝ} (hη : 0 < η)
    (β : PauliIdx k) :
    (∑ i : Fin k → Fin 3,
        (3 : ℝ) ^ k * (kQubitLossyRadius k η β i - (-kQubitLossyRadius k η β i)) ^ 2) =
      8 * (3 : ℝ) ^ (k - pauliIdCount β) /
        ((2 : ℝ) ^ k * η ^ (2 * (k - pauliIdCount β))) := by
  set l : ℕ := pauliIdCount β
  have hl_le : l ≤ k := by
    simpa [l, pauliIdCount] using
      (Finset.card_filter_le (Finset.univ : Finset (Fin k)) fun q => β q = 0)
  have hterm : ∀ i : Fin k → Fin 3,
      (3 : ℝ) ^ k * (kQubitLossyRadius k η β i - (-kQubitLossyRadius k η β i)) ^ 2 =
        if ∀ q : Fin k, β q ≠ 0 → (i q).val + 1 = (β q).val then
          (3 : ℝ) ^ k * (4 / ((2 : ℝ) ^ (k - 1) * η ^ (2 * (k - l)) * (3 : ℝ) ^ (2 * l)))
        else 0 := by
    intro i
    by_cases hm : ∀ q : Fin k, β q ≠ 0 → (i q).val + 1 = (β q).val
    · simp only [kQubitLossyRadius, ite_eq_left hm, sub_neg_eq_add, ← two_mul]
      congr 1
      rw [mul_div_assoc', mul_one, div_pow, mul_pow, mul_pow,
        Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (k - 1)),
        ← pow_mul, ← pow_mul, mul_comm (k - l) 2, mul_comm l 2]
      norm_num
    · simp [kQubitLossyRadius, hm]
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  rw [card_matching_settings k β]
  have h2pow : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
    cases k with
    | zero => omega
    | succ m => simp [pow_succ, mul_comm]
  have h3pow : (3 : ℝ) ^ l * (3 : ℝ) ^ k = (3 : ℝ) ^ (k - l) * (3 : ℝ) ^ (2 * l) := by
    rw [← pow_add, ← pow_add]
    congr 1; omega
  have h2ne : (2 : ℝ) ^ (k - 1) ≠ 0 := by positivity
  have h3ne : (3 : ℝ) ^ (2 * l) ≠ 0 := by positivity
  have hηne : η ^ (2 * (k - l)) ≠ 0 := by positivity
  push_cast
  rw [h2pow]
  calc
    (3 : ℝ) ^ l * ((3 : ℝ) ^ k * (4 / ((2 : ℝ) ^ (k - 1) * η ^ (2 * (k - l)) * (3 : ℝ) ^ (2 * l))))
        = ((3 : ℝ) ^ l * (3 : ℝ) ^ k) * 4 /
            ((2 : ℝ) ^ (k - 1) * η ^ (2 * (k - l)) * (3 : ℝ) ^ (2 * l)) := by ring
    _ = ((3 : ℝ) ^ (k - l) * (3 : ℝ) ^ (2 * l)) * 4 /
            ((2 : ℝ) ^ (k - 1) * η ^ (2 * (k - l)) * (3 : ℝ) ^ (2 * l)) := by rw [h3pow]
    _ = 8 * (3 : ℝ) ^ (k - l) / (2 * (2 : ℝ) ^ (k - 1) * η ^ (2 * (k - l))) := by
          field_simp [h2ne, h3ne, hηne]
          ring

/-- Exact combinatorial multiplicity of `k`-qubit Pauli strings containing `l` identity factors
(Appendix B, p. 9): for `l < k`,
`#{β ∈ NonzeroPauliIdx k | pauliIdCount β = l} = 3^(k - l) * Nat.choose k l`. -/
public theorem card_nonzeroPauli_idCount (k l : ℕ) (hl : l < k) :
    ((Finset.univ : Finset (NonzeroPauliIdx k)).filter fun β => pauliIdCount β.1 = l).card =
      3 ^ (k - l) * Nat.choose k l := by
  have hsub :
      ((Finset.univ : Finset (NonzeroPauliIdx k)).filter fun β => pauliIdCount β.1 = l).card =
      ((Finset.univ : Finset (PauliIdx k)).filter fun β => pauliIdCount β = l).card := by
    refine Finset.card_bij (fun β _ => β.1) ?_ ?_ ?_
    · intro β hβ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hβ ⊢
      exact hβ
    · intro β1 _ β2 _ h; exact Subtype.ext h
    · intro β hβ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hβ
      have hne : β ≠ 0 := by
        intro h0
        subst h0
        have hk : pauliIdCount (0 : PauliIdx k) = k := by
          simp [pauliIdCount]
        omega
      exact ⟨⟨β, hne⟩, by simp [hβ], rfl⟩
  rw [hsub]
  let zeroSet : PauliIdx k → Finset (Fin k) :=
    fun β => Finset.univ.filter fun q : Fin k => β q = 0
  have hfiber :
      ((Finset.univ : Finset (PauliIdx k)).filter fun β => pauliIdCount β = l).card =
        ∑ S ∈ (Finset.univ : Finset (Fin k)).powersetCard l,
          ((Finset.univ : Finset (PauliIdx k)).filter fun β => zeroSet β = S).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext β
      simp [pauliIdCount, zeroSet]
      exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
    · intro S1 _ S2 _ hne
      show Disjoint (Finset.univ.filter fun β => zeroSet β = S1)
        (Finset.univ.filter fun β => zeroSet β = S2)
      rw [Finset.disjoint_left]
      intro β h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.symm.trans h2)
  rw [hfiber]
  have hcount : ∀ S ∈ (Finset.univ : Finset (Fin k)).powersetCard l,
      ((Finset.univ : Finset (PauliIdx k)).filter fun β => zeroSet β = S).card = 3 ^ (k - l) := by
    intro S hS
    have hScard : S.card = l := (Finset.mem_powersetCard.mp hS).2
    let Sc : Finset (Fin k) := Sᶜ
    have hSccard : Sc.card = k - l := by
      simp [Sc, Finset.card_compl, hScard]
    let e : {β : PauliIdx k // zeroSet β = S} ≃ (Sc → Fin 3) :=
      { toFun := fun β q =>
          ⟨(β.1 q.1).val - 1, by
            have hnotmem : q.1 ∉ S := Finset.mem_compl.mp q.2
            have hne0 : β.1 q.1 ≠ 0 := by
              intro h0
              apply hnotmem
              rw [← β.2]
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
            have hpos : 0 < (β.1 q.1).val := Nat.pos_of_ne_zero (fun h => hne0 (Fin.ext h))
            have hlt := (β.1 q.1).isLt
            omega⟩
        invFun := fun f =>
          ⟨fun q => if hq : q ∈ S then 0
                    else ⟨(f ⟨q, Finset.mem_compl.mpr hq⟩).val + 1, by
                      have := (f ⟨q, Finset.mem_compl.mpr hq⟩).isLt; omega⟩,
           by
             ext q
             simp only [zeroSet, Finset.mem_filter, Finset.mem_univ, true_and]
             by_cases hq : q ∈ S
             · simp [hq]
             · simp only [dite_eq_right hq]
               constructor
               · intro h0
                 have hval := congrArg Fin.val h0
                 simp at hval
               · intro hmem; exact (hq hmem).elim⟩
        left_inv := fun ⟨β, hβ⟩ => by
          apply Subtype.ext
          funext q
          by_cases hq : q ∈ S
          · simp only [dite_eq_left hq]
            rw [← hβ] at hq
            exact (Finset.mem_filter.mp hq).2.symm
          · simp only [dite_eq_right hq]
            apply Fin.ext
            have hne0 : β q ≠ 0 := by
              intro h0
              apply hq
              rw [← hβ]
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
            have hpos : 0 < (β q).val := Nat.pos_of_ne_zero (fun h => hne0 (Fin.ext h))
            change (β q).val - 1 + 1 = (β q).val
            omega
        right_inv := fun f => by
          funext ⟨q, hq⟩
          have hnotmem : q ∉ S := Finset.mem_compl.mp hq
          apply Fin.ext
          simp [hnotmem] }
    have hcard_sub :
        ((Finset.univ : Finset (PauliIdx k)).filter fun β => zeroSet β = S).card =
        Fintype.card {β : PauliIdx k // zeroSet β = S} := by
      rw [Fintype.card_subtype]
    rw [hcard_sub, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
      hSccard]
  rw [Finset.sum_congr rfl hcount, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

/-- Explicit closed-form trace-distance confidence level `CL(k)` for `k`-qubit lossy Pauli
tomography (Eq. (19) and Eq. (B23)):
`CL(k) = 1 - 2 ∑_{l=0}^{k-1} 3^{k-l} C(k, l) exp(-(2 / (2^{2k} - 1)) * (η^{2(k-l)} / 3^{k-l}) δ² N)`. -/
public noncomputable def kQubitPauliCL (k : ℕ) (η δ N : ℝ) : ℝ :=
  1 - 2 * ∑ l ∈ Finset.range k,
    (3 : ℝ) ^ (k - l) * (Nat.choose k l : ℝ) *
      Real.exp (-(2 / ((2 : ℝ) ^ (2 * k) - 1)) * (η ^ (2 * (k - l)) / (3 : ℝ) ^ (k - l)) * δ ^ 2 * N)

/-- Exact equivalence of the general Theorem 1 sum over all `4^k - 1` nonzero `k`-qubit Pauli
indices (with `b_T = 16 / (2^k (2^{2k} - 1))` and `c_β` from Eq. (B20)) and the closed-form
formula `kQubitPauliCL k η δ N` of Eq. (19) / Eq. (B23). -/
public theorem kQubitPauliCL_eq_sum {k : ℕ} (hk : 1 ≤ k) {η : ℝ} (hη : 0 < η)
    (δ N : ℝ) :
    let bT : ℝ := 16 / ((2 : ℝ) ^ k * ((2 : ℝ) ^ (2 * k) - 1))
    let cBeta : NonzeroPauliIdx k → ℝ := fun β =>
      8 * (3 : ℝ) ^ (k - pauliIdCount β.1) /
        ((2 : ℝ) ^ k * η ^ (2 * (k - pauliIdCount β.1)))
    1 - ∑ β : NonzeroPauliIdx k, 2 * Real.exp (-(bT / cBeta β) * δ ^ 2 * N) =
      kQubitPauliCL k η δ N := by
  intro bT cBeta
  have h2k_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
  have h22k_ne : (2 : ℝ) ^ (2 * k) - 1 ≠ 0 := by
    have hgt : (1 : ℝ) < (2 : ℝ) ^ (2 * k) := by
      have : 1 < 2 ^ (2 * k) := Nat.one_lt_pow (by omega) (by norm_num)
      exact_mod_cast this
    linarith
  have hexp_simp : ∀ β : NonzeroPauliIdx k,
      -(bT / cBeta β) * δ ^ 2 * N =
        -(2 / ((2 : ℝ) ^ (2 * k) - 1)) *
          (η ^ (2 * (k - pauliIdCount β.1)) / (3 : ℝ) ^ (k - pauliIdCount β.1)) * δ ^ 2 * N := by
    intro β
    have h3ne : (3 : ℝ) ^ (k - pauliIdCount β.1) ≠ 0 := by positivity
    have hηne : η ^ (2 * (k - pauliIdCount β.1)) ≠ 0 := by positivity
    dsimp only [bT, cBeta]
    field_simp [h2k_ne, h22k_ne, h3ne, hηne]
    ring
  have hlt_k : ∀ β : NonzeroPauliIdx k, pauliIdCount β.1 ∈ Finset.range k := by
    intro β
    rw [Finset.mem_range]
    have hle : pauliIdCount β.1 ≤ k := by
      simpa [pauliIdCount] using
        (Finset.card_filter_le (Finset.univ : Finset (Fin k)) fun q => β.1 q = 0)
    have hne_k : pauliIdCount β.1 ≠ k := by
      intro heq
      apply β.2
      funext q
      have hcard_eq : (Finset.univ.filter fun q : Fin k => β.1 q = 0).card =
          (Finset.univ : Finset (Fin k)).card := by
        simpa [pauliIdCount] using heq
      have hfull : (Finset.univ.filter fun q : Fin k => β.1 q = 0) = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hcard_eq.ge
      have hmem : q ∈ Finset.univ.filter (fun q : Fin k => β.1 q = 0) := by
        rw [hfull]; exact Finset.mem_univ q
      exact (Finset.mem_filter.mp hmem).2
    omega
  unfold kQubitPauliCL
  congr 1
  rw [← Finset.mul_sum]
  congr 1
  calc
    ∑ β : NonzeroPauliIdx k, Real.exp (-(bT / cBeta β) * δ ^ 2 * N)
        = ∑ l ∈ Finset.range k,
            ∑ β ∈ (Finset.univ : Finset (NonzeroPauliIdx k)).filter (fun β => pauliIdCount β.1 = l),
              Real.exp (-(bT / cBeta β) * δ ^ 2 * N) := by
          rw [Finset.sum_fiberwise_of_maps_to (fun β _ => hlt_k β)]
    _ = ∑ l ∈ Finset.range k,
          (3 : ℝ) ^ (k - l) * (Nat.choose k l : ℝ) *
            Real.exp (-(2 / ((2 : ℝ) ^ (2 * k) - 1)) *
              (η ^ (2 * (k - l)) / (3 : ℝ) ^ (k - l)) * δ ^ 2 * N) := by
          refine Finset.sum_congr rfl fun l hl => ?_
          have hconst : ∀ β ∈ (Finset.univ : Finset (NonzeroPauliIdx k)).filter
              (fun β => pauliIdCount β.1 = l),
              Real.exp (-(bT / cBeta β) * δ ^ 2 * N) =
                Real.exp (-(2 / ((2 : ℝ) ^ (2 * k) - 1)) *
                  (η ^ (2 * (k - l)) / (3 : ℝ) ^ (k - l)) * δ ^ 2 * N) := by
            intro β hβ
            have hl_eq : pauliIdCount β.1 = l := (Finset.mem_filter.mp hβ).2
            rw [hexp_simp β, hl_eq]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
            card_nonzeroPauli_idCount k l (Finset.mem_range.mp hl)]
          push_cast; rfl

/-- Explicit one-qubit confidence level (Eq. (B24)):
`CL(1) = 1 - 6 exp(-(2 / 9) η² δ² N)`. -/
public theorem kQubitPauliCL_one (η δ N : ℝ) :
    kQubitPauliCL 1 η δ N = 1 - 6 * Real.exp (-(2 / 9) * η ^ 2 * δ ^ 2 * N) := by
  unfold kQubitPauliCL
  simp
  ring_nf

/-- Explicit two-qubit confidence level (Eq. (B25)):
`CL(2) = 1 - 18 exp(-(2 / 135) η⁴ δ² N) - 12 exp(-(2 / 45) η² δ² N)`. -/
public theorem kQubitPauliCL_two (η δ N : ℝ) :
    kQubitPauliCL 2 η δ N =
      1 - 18 * Real.exp (-(2 / 135) * η ^ 4 * δ ^ 2 * N) -
        12 * Real.exp (-(2 / 45) * η ^ 2 * δ ^ 2 * N) := by
  unfold kQubitPauliCL
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  norm_num
  ring_nf

/-- Numerical verification of the paper's Fig. 2(a) benchmark (Sec. IV, p. 4):
for one-qubit tomography (`k = 1`) with error threshold `δ = 0.07` and detection efficiency
`η = 0.9`, `N = 7500` copies guarantee at least `99%` confidence (`CL(1) ≥ 0.99`). -/
public theorem kQubitPauliCL_one_fig2_benchmark :
    (99 / 100 : ℝ) ≤ kQubitPauliCL 1 (9 / 10) (7 / 100) 7500 := by
  rw [kQubitPauliCL_one]
  have hexp_arg : -(2 / 9 : ℝ) * (9 / 10) ^ 2 * (7 / 100) ^ 2 * 7500 = -(1323 / 200) := by
    norm_num
  rw [hexp_arg]
  have he : (27 / 10 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hpow6 : (27 / 10 : ℝ) ^ 6 < Real.exp 6 := by
    have h6 : Real.exp (6 : ℝ) = (Real.exp 1) ^ 6 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h6]
    exact pow_lt_pow_left₀ he (by norm_num) (by norm_num)
  have hrem : (323 / 200 : ℝ) ≤ Real.exp (123 / 200) := by
    have hlin := Real.add_one_le_exp (123 / 200 : ℝ)
    linarith
  have hprod : (600 : ℝ) ≤ Real.exp (1323 / 200) := by
    have hsplit : Real.exp (1323 / 200 : ℝ) = Real.exp 6 * Real.exp (123 / 200) := by
      rw [← Real.exp_add]; congr 1; norm_num
    rw [hsplit]
    have hnum : (600 : ℝ) ≤ (27 / 10 : ℝ) ^ 6 * (323 / 200 : ℝ) := by norm_num
    have hmul : (27 / 10 : ℝ) ^ 6 * (323 / 200 : ℝ) ≤ Real.exp 6 * Real.exp (123 / 200) :=
      mul_le_mul hpow6.le hrem (by norm_num) (Real.exp_pos 6).le
    exact hnum.trans hmul
  have hinv : Real.exp (-(1323 / 200 : ℝ)) ≤ 1 / 600 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) hprod
  linarith

/-! ## Section 4: Appendices C–D (systematic & numerical errors) and Appendix E (CLS Theorem 2) -/

/-- Appendices C and D combined state-preparation error propagation (Eqs. (C6), (D1), (D2)):
if a metric loss `Δ` satisfies the triangle inequality, the systematic mismatch between the exact
ENM estimate `ρ^ENM` and the mistaken-POVM ENM estimate `ρ^ENM'` is bounded by `ξ` (Eq. (C5)),
the numerical approximation `σ^ENM` of `ρ^ENM'` has error at most `ζ` (Eq. (D1)), and the exact
ENM statistical error satisfies `Δ(ρ^ENM, ρ) ≤ δ`, then
`Δ(ρ*, ρ) ≤ Δ(ρ*, σ^ENM) + ζ + ξ + δ` (Eq. (D2)). -/
public theorem systematic_and_numerical_error_propagation
    {α : Type*} (Δ : α → α → ℝ)
    (htri : ∀ x y z, Δ x z ≤ Δ x y + Δ y z)
    {ρstar σnum ρenm' ρenm ρ : α} {ζ ξ δ : ℝ}
    (hnum : Δ σnum ρenm' ≤ ζ)
    (hsys : Δ ρenm' ρenm ≤ ξ)
    (hstat : Δ ρenm ρ ≤ δ) :
    Δ ρstar ρ ≤ Δ ρstar σnum + ζ + ξ + δ := by
  have h1 := htri ρstar σnum ρ
  have h2 := htri σnum ρenm' ρ
  have h3 := htri ρenm' ρenm ρ
  linarith

/-- Worst-case systematic-error confidence level of Eq. (C7):
for any family `M` of candidate measurement models with `c_α(m)` bounded above by `c_max(α)`,
`confidenceLevel b c_max δ N ≤ confidenceLevel b (c m) δ N` for every `m ∈ M`. -/
public theorem systematic_worst_case_confidenceLevel {D : ℕ}
    {b δ N : ℝ} (hb : 0 ≤ b) (hN : 0 ≤ N)
    {c c_max : Fin D → ℝ} (hc_pos : ∀ α, 0 < c α) (hc_le : ∀ α, c α ≤ c_max α) :
    confidenceLevel b c_max δ N ≤ confidenceLevel b c δ N := by
  unfold confidenceLevel
  have hsum :
      ∑ α : Fin D, 2 * Real.exp (-(b / c α) * δ ^ 2 * N) ≤
        ∑ α : Fin D, 2 * Real.exp (-(b / c_max α) * δ ^ 2 * N) := by
    refine Finset.sum_le_sum fun α _ => ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have hdiv : b / c_max α ≤ b / c α :=
      div_le_div_of_nonneg_left hb (hc_pos α) (hc_le α)
    have hmul : (b / c_max α) * δ ^ 2 * N ≤ (b / c α) * δ ^ 2 * N :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdiv (sq_nonneg δ)) hN
    linarith
  linarith

/-- Appendix E, Eq. (E1): Pythagorean decomposition of the least-squares objective around the
unconstrained LLS solution `s_LLS` satisfying the normal equation
`⟨A (s' - s_LLS), A s_LLS + a₀ - f⟩ = 0`. -/
public theorem cls_pythagorean_identity {D K : ℕ}
    (A : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] EuclideanSpace ℝ (Fin K))
    (a0 f : EuclideanSpace ℝ (Fin K)) (s' sLLS : EuclideanSpace ℝ (Fin D))
    (hnormal : inner ℝ (A (s' - sLLS)) (A sLLS + a0 - f) = 0) :
    ‖A s' + a0 - f‖ ^ 2 =
      ‖A (s' - sLLS)‖ ^ 2 + ‖A sLLS + a0 - f‖ ^ 2 := by
  have hsplit : A s' + a0 - f = A (s' - sLLS) + (A sLLS + a0 - f) := by
    rw [map_sub]; abel
  rw [hsplit, norm_add_sq_real, hnormal]
  ring

/-- Appendix E, Eqs. (E2)–(E4): non-expansiveness of the Constrained Least-Squares (CLS)
projection in the design-induced `A`-seminorm: if `s_CLS ∈ V` minimizes `‖A (s' - s_LLS)‖²` over
the convex set `V`, then `‖A (s_CLS - s)‖ ≤ ‖A (s_LLS - s)‖` for every `s ∈ V`. -/
public theorem cls_projection_nonexpansive {D K : ℕ}
    (A : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] EuclideanSpace ℝ (Fin K))
    {V : Set (EuclideanSpace ℝ (Fin D))} (hV : Convex ℝ V)
    {sCLS sLLS s : EuclideanSpace ℝ (Fin D)}
    (hCLS : sCLS ∈ V) (hs : s ∈ V)
    (hmin : ∀ x ∈ V, ‖A (sLLS - sCLS)‖ ^ 2 ≤ ‖A (sLLS - x)‖ ^ 2) :
    ‖A (sCLS - s)‖ ≤ ‖A (sLLS - s)‖ := by
  have hAV : Convex ℝ (A '' V) := hV.linear_image A
  have hCLS_img : A sCLS ∈ A '' V := ⟨sCLS, hCLS, rfl⟩
  have hs_img : A s ∈ A '' V := ⟨s, hs, rfl⟩
  have hmin_img : ∀ y ∈ A '' V, ‖A sLLS - A sCLS‖ ^ 2 ≤ ‖A sLLS - y‖ ^ 2 := by
    rintro _ ⟨x, hx, rfl⟩
    simpa only [← map_sub] using hmin x hx
  have hsq : ‖A sCLS - A s‖ ^ 2 ≤ ‖A sLLS - A s‖ ^ 2 :=
    projection_nonexpansive_sq hAV hCLS_img hs_img hmin_img
  rw [← map_sub, ← map_sub] at hsq
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Appendix E, Eqs. (E7)–(E9): condition-number sandwich for the CLS estimator:
if `0 < σ_min`, `∀ v, σ_min * ‖v‖ ≤ ‖A v‖`, and `∀ v, ‖A v‖ ≤ σ_max * ‖v‖`, then
`σ_min * ‖s_CLS - s‖ ≤ σ_max * ‖s_LLS - s‖`. -/
public theorem cls_error_le_condition_ratio {D K : ℕ}
    (A : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] EuclideanSpace ℝ (Fin K))
    {V : Set (EuclideanSpace ℝ (Fin D))} (hV : Convex ℝ V)
    {sCLS sLLS s : EuclideanSpace ℝ (Fin D)}
    (hCLS : sCLS ∈ V) (hs : s ∈ V)
    (hmin : ∀ x ∈ V, ‖A (sLLS - sCLS)‖ ^ 2 ≤ ‖A (sLLS - x)‖ ^ 2)
    {σ_min σ_max : ℝ}
    (hlow : ∀ v, σ_min * ‖v‖ ≤ ‖A v‖) (hup : ∀ v, ‖A v‖ ≤ σ_max * ‖v‖) :
    σ_min * ‖sCLS - s‖ ≤ σ_max * ‖sLLS - s‖ := by
  calc
    σ_min * ‖sCLS - s‖ ≤ ‖A (sCLS - s)‖ := hlow (sCLS - s)
    _ ≤ ‖A (sLLS - s)‖ := cls_projection_nonexpansive A hV hCLS hs hmin
    _ ≤ σ_max * ‖sLLS - s‖ := hup (sLLS - s)

/-- **Appendix E, Theorem 2 (Eqs. (E10)–(E12))**: confidence level of the Constrained Least
Squares (CLS) estimator `ρ^CLS_N` for an arbitrary `d`-dimensional quantum system (`d ≥ 2`).
The failure probability with respect to `Δ^HS` is bounded by `1 - CL^CLS` where
`CL^CLS = 1 - 2 ∑_α exp(-(σ_min / σ_max)² (b_HS / c_α) δ² N)`. -/
public theorem theorem2_cls_hs_bound {J : Type*} {M : J → Type*} [Fintype J]
    [∀ j, Fintype (M j)] [∀ j, DecidableEq (M j)]
    [∀ j, MeasurableSpace (M j)] [∀ j, MeasurableSingletonClass (M j)]
    {d K : ℕ} (hd : 2 ≤ d)
    (Λ : Fin (d ^ 2 - 1) → Matrix (Fin d) (Fin d) ℂ) (hΛ : IsGeneralBlochBasis Λ)
    (n : J → ℕ) (hn : ∀ j, n j ≠ 0) [Nonempty J]
    (ν : (j : J) → Measure (M j)) [∀ j, IsProbabilityMeasure (ν j)]
    (A : (j : J) → M j → Fin (d ^ 2 - 1) → ℝ)
    (B : Fin (d ^ 2 - 1) → (j : J) → M j → ℝ)
    (offset : (j : J) → M j → ℝ)
    (Aop : EuclideanSpace ℝ (Fin (d ^ 2 - 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin K))
    {σ_min σ_max : ℝ} (hσmin : 0 < σ_min) (hσmax : 0 < σ_max)
    (hlow : ∀ v, σ_min * ‖v‖ ≤ ‖Aop v‖) (hup : ∀ v, ‖Aop v‖ ≤ σ_max * ‖v‖)
    (truth : EuclideanSpace ℝ (Fin (d ^ 2 - 1)))
    (htruth : truth ∈ physicalBlochSet Λ)
    (hprob : ∀ j a, (ν j).real {a} = offset j a + ∑ k, A j a k * truth k)
    (hleft : ∀ i k, (∑ j, ∑ a, B i j a * A j a k) = if i = k then 1 else 0)
    (cls : ((t : Trial n) → M t.1) → EuclideanSpace ℝ (Fin (d ^ 2 - 1)))
    (hmem : ∀ y, cls y ∈ physicalBlochSet Λ)
    (hmin : ∀ y x, x ∈ physicalBlochSet Λ →
      ‖Aop (frequencyFit n y B offset - cls y)‖ ^ 2 ≤
        ‖Aop (frequencyFit n y B offset - x)‖ ^ 2)
    (lo hi : Fin (d ^ 2 - 1) → J → ℝ) (hb : ∀ i j a, B i j a ∈ Set.Icc (lo i j) (hi i j))
    {δ : ℝ} (hδ : 0 ≤ δ) :
    let N : ℝ := ∑ j : J, (n j : ℝ)
    let bCLS : ℝ := (σ_min / σ_max) ^ 2 * (8 / ((d ^ 2 - 1 : ℕ) : ℝ))
    (Measure.pi (fun t : Trial n => ν t.1)).real
      {y | δ < hsDist (blochState Λ (cls y)) (blochState Λ truth)} ≤
      1 - confidenceLevel bCLS (rangeConst n lo hi) δ N := by
  intro N bCLS
  have hsub :
      {y | δ < hsDist (blochState Λ (cls y)) (blochState Λ truth)} ⊆
      {y | (σ_min / σ_max) * δ < ‖frequencyFit n y B offset - truth‖ / 2} := by
    intro y hy
    change δ < hsDist (blochState Λ (cls y)) (blochState Λ truth) at hy
    rw [hsDist_blochState_eq hΛ] at hy
    have hcond := cls_error_le_condition_ratio Aop (convex_physicalBlochSet Λ)
      (hmem y) htruth (hmin y) hlow hup
    change (σ_min / σ_max) * δ < ‖frequencyFit n y B offset - truth‖ / 2
    have h1 : σ_min * δ < σ_min * (‖cls y - truth‖ / 2) :=
      mul_lt_mul_of_pos_left hy hσmin
    have h2 : σ_min * (‖cls y - truth‖ / 2) ≤ σ_max * (‖frequencyFit n y B offset - truth‖ / 2) := by
      linarith
    have h3 : σ_min * δ < σ_max * (‖frequencyFit n y B offset - truth‖ / 2) := lt_of_lt_of_le h1 h2
    rw [div_mul_eq_mul_div, div_lt_iff₀ hσmax]
    linarith
  have hDpos : 0 < d ^ 2 - 1 := Nat.sub_pos_of_lt (by nlinarith : 1 < d ^ 2)
  have hDne : ((d ^ 2 - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hDpos.ne'
  have hNpos : 0 < N := by
    obtain ⟨j0⟩ := ‹Nonempty J›
    have hj : (0 : ℝ) < (n j0 : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (hn j0))
    exact lt_of_lt_of_le hj
      (Finset.single_le_sum (fun j _ => Nat.cast_nonneg (n j)) (Finset.mem_univ j0))
  have hmono :
      (Measure.pi (fun t : Trial n => ν t.1)).real
        {y | δ < hsDist (blochState Λ (cls y)) (blochState Λ truth)} ≤
      (Measure.pi (fun t : Trial n => ν t.1)).real
        {y | (σ_min / σ_max) * δ < ‖frequencyFit n y B offset - truth‖ / 2} :=
    measureReal_mono hsub
  have htail := enm_product_hs_error_le hDpos n hn ν A B offset truth hprob hleft
    convex_univ (Set.mem_univ truth) (fun y => frequencyFit n y B offset)
    (fun _ => Set.mem_univ _) (fun _ _ _ => by simp) lo hi hb
    (mul_nonneg (div_nonneg hσmin.le hσmax.le) hδ)
  refine hmono.trans (htail.trans_eq ?_)
  unfold confidenceLevel
  rw [sub_sub_cancel]
  refine Finset.sum_congr rfl fun α _ => ?_
  congr 2
  rw [exponent_eq_rangeConst n hNpos.ne' lo hi bCLS δ α]
  dsimp only [bCLS]
  by_cases hs : ∑ j : J, (hi α j - lo α j) ^ 2 / (n j : ℝ) = 0
  · simp [hs]
  · field_simp [hDne, hs, hσmax.ne']

/-- Comparison of Theorem 2 (`CL^CLS`, Eq. (E12)) and Theorem 1 (`CL^ENM`, Eq. (12)):
whenever `0 < σ_min ≤ σ_max`, `CL^CLS ≤ CL^ENM`, with equality when `σ_min = σ_max`. -/
public theorem cls_confidenceLevel_le_enm {D : ℕ}
    {b δ N σ_min σ_max : ℝ} (hb : 0 ≤ b) (hN : 0 ≤ N)
    (hσmin : 0 < σ_min) (hσle : σ_min ≤ σ_max)
    {c : Fin D → ℝ} (hc_pos : ∀ α, 0 < c α) :
    confidenceLevel ((σ_min / σ_max) ^ 2 * b) c δ N ≤ confidenceLevel b c δ N := by
  have hσmax : 0 < σ_max := lt_of_lt_of_le hσmin hσle
  have hratio_le : (σ_min / σ_max) ^ 2 ≤ 1 := by
    have h1 : σ_min / σ_max ≤ 1 := (div_le_one hσmax).mpr hσle
    have h0 : 0 ≤ σ_min / σ_max := div_nonneg hσmin.le hσmax.le
    nlinarith
  unfold confidenceLevel
  have hsum :
      ∑ α : Fin D, 2 * Real.exp (-(b / c α) * δ ^ 2 * N) ≤
        ∑ α : Fin D, 2 * Real.exp (-((σ_min / σ_max) ^ 2 * b / c α) * δ ^ 2 * N) := by
    refine Finset.sum_le_sum fun α _ => ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have hpos_coeff : 0 ≤ (b / c α) * δ ^ 2 * N := by
      have := hc_pos α; positivity
    have hmul : (σ_min / σ_max) ^ 2 * ((b / c α) * δ ^ 2 * N) ≤ 1 * ((b / c α) * δ ^ 2 * N) :=
      mul_le_mul_of_nonneg_right hratio_le hpos_coeff
    have hrew : ((σ_min / σ_max) ^ 2 * b / c α) * δ ^ 2 * N =
        (σ_min / σ_max) ^ 2 * ((b / c α) * δ ^ 2 * N) := by ring
    linarith
  linarith

end QatlibQuantumMeasurement.Papers.Sugiyama13
