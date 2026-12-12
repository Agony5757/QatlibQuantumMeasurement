module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Order.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import QuantumInfo.ForMathlib.HermitianMat.Schatten
public import QuantumInfo.ForMathlib.MatrixNorm.TraceNorm
public import QatlibQuantumMeasurement.Papers.SchattenConv07.SchattenRates

@[expose] public section

/-!
# Non-commuting matrix Schatten bounds and countable `ℓ¹/ℓᵖ(ℕ)` convergence rates

Extension of `QatlibQuantumMeasurement.Papers.SchattenConv07.SchattenRates` covering the full
mathematical content of P. Albini, A. Toigo, and V. Umanità, *Relations between convergence
rates in Schatten p-norms*, fixed edition `0711.0721v1`:

1. **General finite-dimensional non-commuting matrices** (`Matrix d d ℂ`, using Physlib's
   `Matrix.traceNorm` and `schattenNorm` together with Schatten–Hölder `schattenNorm_mul_le`):
   - Lemma 1 (p. 7): `‖P A P + Q A Q‖₁ = ‖P A P‖₁ + ‖Q A Q‖₁` for orthogonal projections `P`, `Q = 1 - P`.
   - Lemma 3 (p. 8): `‖P A P‖₁ + ‖Q A Q‖₁ ≤ ‖A‖₁`, with equality when `P * A = A * P`.
   - Lemma 2 (p. 8): `‖∑_{i ∈ s} P_i A P_i‖₁ ≤ ‖A‖₁` for mutually orthogonal projections `{P_i}`.
   - Theorem 1, Eq. (1) (pp. 4, 8–9): for general non-commuting unit-trace-norm matrices `A₀, A`
     (with `A₀` normal or commuting with an orthogonal projection `P`),
     `‖A₀ - A‖₁ ≤ 3 (Re Tr P)^{(p-1)/p} ‖A₀ - A‖_p + 2 ‖Q A₀ Q‖₁`.
   - Corollary 1 (p. 5): finite-dimensional non-commuting `‖A₀ - A_m‖_p → 0 ⇒ ‖A₀ - A_m‖₁ → 0`.

2. **Countable infinite-dimensional `ℓ¹/ℓᵖ(ℕ)` sequences**:
   - Theorem 1, Eq. (1) (pp. 4–5) and Corollary 1 (pp. 5–6) via the paper's `ε`–`N_ε` argument.
   - Example 1 (p. 5): polynomial tail bound `C / ((α - 1) N^{α - 1})` with the restored constant `C`,
     plus an explicit counterexample (`example1_printed_bound_fails`) confirming the erratum that the
     printed display in Example 1 omits `C`.
   - Example 2, Eqs. (2)–(3) (p. 5): exponential/Gibbs tail bound `C e^{-βN} / (1 - e^{-β})`.
   - Corollary 2, Eq. (4) (p. 6): `N_{A₀}(ε)` cutoff bound and finite-rank characterization.
   - Example 3 (pp. 6–7): divergence of the Corollary 2 bound to `+∞` for `1 < α < 2 - 1/p`.
   - Example 4 (p. 7): convergence of the Corollary 2 bound to `0` under exponential tail decay.
-/

namespace QatlibQuantumMeasurement.Papers.SchattenConv07

open Finset Filter Topology Matrix

/-! ### Part 1: Non-commuting finite-dimensional Schatten inequalities (Lemmas 1–3, Theorem 1, Corollary 1) -/

section NonCommutingMatrix

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- The Schatten 1-norm coincides with the trace norm on square complex matrices. -/
public theorem schattenNorm_one_eq_traceNorm (A : Matrix d d ℂ) :
    schattenNorm A 1 = A.traceNorm := by
  rw [schattenNorm_eq_sum_singularValues_rpow A zero_lt_one, Matrix.traceNorm_eq_sum_singularValues]
  simp

section
open scoped Matrix.Norms.L2Operator

/-- Operator-norm contraction property of an orthogonal projection: `‖P‖ ≤ 1`. -/
public theorem orthogonalProj_opNorm_le_one {P : Matrix d d ℂ}
    (hPh : P.IsHermitian) (hPi : P * P = P) :
    ‖P‖ ≤ 1 := by
  have hsq : ‖P‖ * ‖P‖ = ‖P‖ := by
    calc ‖P‖ * ‖P‖ = ‖Pᴴ * P‖ := (Matrix.l2_opNorm_conjTranspose_mul_self P).symm
      _ = ‖P * P‖ := by rw [hPh.eq]
      _ = ‖P‖ := by rw [hPi]
  have h0 : 0 ≤ ‖P‖ := norm_nonneg P
  nlinarith

end

private lemma traceNorm_conj_of_unitary (A U : Matrix d d ℂ) (hU : Uᴴ * U = 1) :
    (U * A * Uᴴ).traceNorm = A.traceNorm := by
  have hU' : @Matrix.Isometry d d ℂ _ (fun a b => Classical.propDecidable (a = b)) _ _ U := by
    change Uᴴ * U = _
    convert hU
  rw [Matrix.traceNorm_isometry_right hU', Matrix.traceNorm_isometry_left hU']

omit [Fintype d] in
private lemma compl_isHermitian {P : Matrix d d ℂ} (hPh : P.IsHermitian) :
    (1 - P).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPh.eq]

private lemma compl_idem {P : Matrix d d ℂ} (hPi : P * P = P) :
    (1 - P) * (1 - P) = 1 - P := by
  simp [Matrix.mul_sub, Matrix.sub_mul, hPi]

private lemma proj_mul_compl {P : Matrix d d ℂ} (hPi : P * P = P) :
    P * (1 - P) = 0 := by
  simp [Matrix.mul_sub, hPi]

private lemma compl_mul_proj {P : Matrix d d ℂ} (hPi : P * P = P) :
    (1 - P) * P = 0 := by
  simp [Matrix.sub_mul, hPi]

/-- Every eigenvalue of an orthogonal projection is either `0` or `1`. -/
public theorem orthogonalProj_eigenvalue_zero_or_one {P : Matrix d d ℂ}
    (hPh : P.IsHermitian) (hPi : P * P = P) (i : d) :
    hPh.eigenvalues i = 0 ∨ hPh.eigenvalues i = 1 := by
  have hvec : P.mulVec (hPh.eigenvectorBasis i).ofLp =
      (hPh.eigenvalues i : ℂ) • (hPh.eigenvectorBasis i).ofLp := by
    simpa [RCLike.real_smul_eq_coe_smul] using hPh.mulVec_eigenvectorBasis i
  have hsq : ((hPh.eigenvalues i : ℂ) * (hPh.eigenvalues i : ℂ)) •
      (hPh.eigenvectorBasis i).ofLp =
      (hPh.eigenvalues i : ℂ) • (hPh.eigenvectorBasis i).ofLp := by
    calc ((hPh.eigenvalues i : ℂ) * (hPh.eigenvalues i : ℂ)) • (hPh.eigenvectorBasis i).ofLp
        = (hPh.eigenvalues i : ℂ) • ((hPh.eigenvalues i : ℂ) • (hPh.eigenvectorBasis i).ofLp) := by
            rw [mul_smul]
      _ = P.mulVec ((hPh.eigenvalues i : ℂ) • (hPh.eigenvectorBasis i).ofLp) := by
            rw [Matrix.mulVec_smul, hvec]
      _ = P.mulVec (P.mulVec (hPh.eigenvectorBasis i).ofLp) := by rw [hvec]
      _ = (P * P).mulVec (hPh.eigenvectorBasis i).ofLp := by rw [Matrix.mulVec_mulVec]
      _ = P.mulVec (hPh.eigenvectorBasis i).ofLp := by rw [hPi]
      _ = (hPh.eigenvalues i : ℂ) • (hPh.eigenvectorBasis i).ofLp := hvec
  have hne : (hPh.eigenvectorBasis i).ofLp ≠ 0 := by
    intro h0
    have hnorm := hPh.eigenvectorBasis.orthonormal.1 i
    have hlp : hPh.eigenvectorBasis i = 0 := by
      apply (WithLp.ofLp_injective 2)
      exact h0
    rw [hlp, norm_zero] at hnorm
    norm_num at hnorm
  have hsub : (((hPh.eigenvalues i : ℂ) * (hPh.eigenvalues i : ℂ) -
      (hPh.eigenvalues i : ℂ))) • (hPh.eigenvectorBasis i).ofLp = 0 := by
    rw [sub_smul, hsq, sub_self]
  have hscalar : (hPh.eigenvalues i : ℂ) * (hPh.eigenvalues i : ℂ) - (hPh.eigenvalues i : ℂ) = 0 := by
    rcases smul_eq_zero.mp hsub with hc | hv
    · exact hc
    · exact absurd hv hne
  have hreal : hPh.eigenvalues i * hPh.eigenvalues i - hPh.eigenvalues i = 0 := by
    have := congrArg Complex.re hscalar
    simpa using this
  have hfac : hPh.eigenvalues i * (hPh.eigenvalues i - 1) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

/-- For an orthogonal projection `P` and `q > 0`, `‖P‖_q = (Re Tr P)^{1/q}` (Sec. IV, p. 9). -/
public theorem schattenNorm_orthogonalProj {P : Matrix d d ℂ}
    (hPh : P.IsHermitian) (hPi : P * P = P) {q : ℝ} (hq : 0 < q) :
    schattenNorm P q = (Complex.re P.trace) ^ (1 / q) := by
  have hPP : Pᴴ * P = P := by rw [hPh.eq, hPi]
  have hcfc : (Matrix.isHermitian_mul_conjTranspose_self P.conjTranspose).cfc (· ^ (q / 2)) =
      hPh.cfc (· ^ (q / 2)) := by
    rw [← Matrix.IsHermitian.cfc_eq, ← Matrix.IsHermitian.cfc_eq]
    simp [Matrix.conjTranspose_conjTranspose, hPP]
  have htr_cfc : RCLike.re (hPh.cfc (· ^ (q / 2))).trace = ∑ i : d, (hPh.eigenvalues i) ^ (q / 2) := by
    rw [Matrix.IsHermitian.cfc]
    simp [Matrix.trace_mul_comm, Matrix.mul_assoc]
  have hterm : ∀ i : d, (hPh.eigenvalues i) ^ (q / 2) = hPh.eigenvalues i := by
    intro i
    rcases orthogonalProj_eigenvalue_zero_or_one hPh hPi i with h0 | h1
    · rw [h0, Real.zero_rpow (by positivity)]
    · rw [h1, Real.one_rpow]
  have hsum_eq : ∑ i : d, (hPh.eigenvalues i) ^ (q / 2) = Complex.re P.trace := by
    have hsum_eig : (∑ i : d, hPh.eigenvalues i : ℂ) = P.trace := by
      simpa using hPh.sum_eigenvalues_eq_trace
    calc ∑ i : d, (hPh.eigenvalues i) ^ (q / 2)
        = ∑ i : d, hPh.eigenvalues i := Finset.sum_congr rfl fun i _ => hterm i
      _ = Complex.re (∑ i : d, (hPh.eigenvalues i : ℂ)) := by simp
      _ = Complex.re P.trace := by rw [hsum_eig]
  unfold schattenNorm
  rw [hcfc, htr_cfc, hsum_eq]

/-- **Lemma 1 of `0711.0721v1`** (p. 7): for any matrix `A` and orthogonal projection `P` with
`Q = 1 - P`, `‖P A P + Q A Q‖₁ = ‖P A P‖₁ + ‖Q A Q‖₁`. -/
public theorem traceNorm_block_diag_add (A P : Matrix d d ℂ)
    (hPh : P.IsHermitian) (hPi : P * P = P) :
    (P * A * P + (1 - P) * A * (1 - P)).traceNorm =
      (P * A * P).traceNorm + ((1 - P) * A * (1 - P)).traceNorm := by
  open scoped ComplexOrder MatrixOrder in
  set Q : Matrix d d ℂ := 1 - P
  have hQh : Q.IsHermitian := compl_isHermitian hPh
  have hQi : Q * Q = Q := compl_idem hPi
  have hPQ : P * Q = 0 := proj_mul_compl hPi
  have hQP : Q * P = 0 := compl_mul_proj hPi
  set X : Matrix d d ℂ := P * A * P
  set Y : Matrix d d ℂ := Q * A * Q
  have hXQ : X * Q = 0 := by simp [X, Matrix.mul_assoc, hPQ]
  have hYP : Y * P = 0 := by simp [Y, Matrix.mul_assoc, hQP]
  have hXY : Xᴴ * Y = 0 := by
    calc Xᴴ * Y = (Pᴴ * Aᴴ * Pᴴ) * (Q * A * Q) := by
          simp [X, Y, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = P * Aᴴ * (P * Q) * A * Q := by simp [hPh.eq, Matrix.mul_assoc]
      _ = 0 := by simp [hPQ]
  have hYX : Yᴴ * X = 0 := by
    calc Yᴴ * X = (Qᴴ * Aᴴ * Qᴴ) * (P * A * P) := by
          simp [X, Y, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Q * Aᴴ * (Q * P) * A * P := by simp [hQh.eq, Matrix.mul_assoc]
      _ = 0 := by simp [hQP]
  have hsum_sq : (X + Y)ᴴ * (X + Y) = Xᴴ * X + Yᴴ * Y := by
    rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hXY, hYX]
    simp
  set SX : Matrix d d ℂ := CFC.sqrt (Xᴴ * X)
  set SY : Matrix d d ℂ := CFC.sqrt (Yᴴ * Y)
  have hX_nn : (0 : Matrix d d ℂ) ≤ Xᴴ * X :=
    (Matrix.posSemidef_conjTranspose_mul_self X).nonneg
  have hY_nn : (0 : Matrix d d ℂ) ≤ Yᴴ * Y :=
    (Matrix.posSemidef_conjTranspose_mul_self Y).nonneg
  have hSX_nn : (0 : Matrix d d ℂ) ≤ SX := CFC.sqrt_nonneg (Xᴴ * X)
  have hSY_nn : (0 : Matrix d d ℂ) ≤ SY := CFC.sqrt_nonneg (Yᴴ * Y)
  have hSX_h : SX.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp hSX_nn).1
  have hSY_h : SY.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp hSY_nn).1
  have hSX_sq : SX * SX = Xᴴ * X := CFC.sqrt_mul_sqrt_self (Xᴴ * X) hX_nn
  have hSY_sq : SY * SY = Yᴴ * Y := CFC.sqrt_mul_sqrt_self (Yᴴ * Y) hY_nn
  have hSXQ : SX * Q = 0 := by
    rw [← Matrix.conjTranspose_mul_self_eq_zero]
    calc (SX * Q)ᴴ * (SX * Q) = Qᴴ * (SXᴴ * SX) * Q := by
          simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Q * (Xᴴ * X) * Q := by rw [hQh.eq, hSX_h.eq, hSX_sq]
      _ = Q * Xᴴ * (X * Q) := by simp [Matrix.mul_assoc]
      _ = 0 := by rw [hXQ, Matrix.mul_zero]
  have hSYP : SY * P = 0 := by
    rw [← Matrix.conjTranspose_mul_self_eq_zero]
    calc (SY * P)ᴴ * (SY * P) = Pᴴ * (SYᴴ * SY) * P := by
          simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = P * (Yᴴ * Y) * P := by rw [hPh.eq, hSY_h.eq, hSY_sq]
      _ = P * Yᴴ * (Y * P) := by simp [Matrix.mul_assoc]
      _ = 0 := by rw [hYP, Matrix.mul_zero]
  have hPSY : P * SY = 0 := by
    have := congrArg Matrix.conjTranspose hSYP
    simpa [Matrix.conjTranspose_mul, hSY_h.eq, hPh.eq] using this
  have hSXP : SX * P = SX := by
    calc SX * P = SX * P + SX * Q := by rw [hSXQ, add_zero]
      _ = SX * (P + Q) := by rw [← Matrix.mul_add]
      _ = SX * 1 := by simp [Q]
      _ = SX := Matrix.mul_one SX
  have hSXSY : SX * SY = 0 := by
    calc SX * SY = (SX * P) * SY := by rw [hSXP]
      _ = SX * (P * SY) := by rw [Matrix.mul_assoc]
      _ = 0 := by rw [hPSY, Matrix.mul_zero]
  have hSYSX : SY * SX = 0 := by
    have := congrArg Matrix.conjTranspose hSXSY
    simpa [Matrix.conjTranspose_mul, hSX_h.eq, hSY_h.eq] using this
  have hsqrt_sum : CFC.sqrt ((X + Y)ᴴ * (X + Y)) = SX + SY := by
    rw [hsum_sq]
    apply CFC.sqrt_unique
    · rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, hSX_sq, hSY_sq, hSXSY, hSYSX]
      simp
    · exact add_nonneg hSX_nn hSY_nn
  change RCLike.re (CFC.sqrt ((X + Y)ᴴ * (X + Y))).trace =
    RCLike.re SX.trace + RCLike.re SY.trace
  rw [hsqrt_sum, Matrix.trace_add, map_add]

/-- **Lemma 3 of `0711.0721v1`** (p. 8): for any matrix `A` and orthogonal projection `P` with
`Q = 1 - P`, `‖P A P‖₁ + ‖Q A Q‖₁ ≤ ‖A‖₁`. -/
public theorem traceNorm_block_diag_le (A P : Matrix d d ℂ)
    (hPh : P.IsHermitian) (hPi : P * P = P) :
    (P * A * P).traceNorm + ((1 - P) * A * (1 - P)).traceNorm ≤ A.traceNorm := by
  set Q : Matrix d d ℂ := 1 - P
  set Umat : Matrix d d ℂ := P - Q
  have hQh : Q.IsHermitian := compl_isHermitian hPh
  have hQi : Q * Q = Q := compl_idem hPi
  have hPQ : P * Q = 0 := proj_mul_compl hPi
  have hQP : Q * P = 0 := compl_mul_proj hPi
  have hUh : Umatᴴ = Umat := by
    simp [Umat, Matrix.conjTranspose_sub, hPh.eq, hQh.eq]
  have hU_mem : Umat ∈ Matrix.unitaryGroup d ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    change Umatᴴ * Umat = 1
    rw [hUh]
    calc Umat * Umat = P * P - P * Q - Q * P + Q * Q := by
          simp [Umat, Matrix.mul_sub, Matrix.sub_mul]
          abel
      _ = P + Q := by rw [hPi, hQi, hPQ, hQP]; simp
      _ = 1 := by simp [Q]
  let U : Matrix.unitaryGroup d ℂ := ⟨Umat, hU_mem⟩
  have havg : P * A * P + Q * A * Q =
      ((1 / 2 : ℝ) : ℂ) • A + ((1 - (1 / 2 : ℝ)) : ℂ) • (U.val * A * U.valᴴ) := by
    have hUAU : U.val * A * U.valᴴ = P * A * P - P * A * Q - Q * A * P + Q * A * Q := by
      change Umat * A * Umatᴴ = _
      rw [hUh]
      simp only [Umat, Matrix.sub_mul, Matrix.mul_sub]
      abel
    have hA_decomp : A = P * A * P + P * A * Q + Q * A * P + Q * A * Q := by
      have hPQ1 : P + Q = 1 := by simp [Q]
      calc A = (P + Q) * A * (P + Q) := by rw [hPQ1, Matrix.one_mul, Matrix.mul_one]
        _ = P * A * P + P * A * Q + Q * A * P + Q * A * Q := by
            simp only [Matrix.add_mul, Matrix.mul_add]
            abel
    have hhalf : ((1 - (1 / 2 : ℝ)) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [hhalf, ← smul_add, hUAU]
    have hsum : A + (P * A * P - P * A * Q - Q * A * P + Q * A * Q) =
        (2 : ℂ) • (P * A * P + Q * A * Q) := by
      nth_rw 1 [hA_decomp]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hsum, smul_smul]
    norm_num
  calc (P * A * P).traceNorm + (Q * A * Q).traceNorm
      = (P * A * P + Q * A * Q).traceNorm := (traceNorm_block_diag_add A P hPh hPi).symm
    _ = (((1 / 2 : ℝ) : ℂ) • A + ((1 - (1 / 2 : ℝ)) : ℂ) • (U.val * A * U.valᴴ)).traceNorm := by
          rw [havg]
    _ ≤ (1 / 2 : ℝ) * A.traceNorm + (1 - 1 / 2 : ℝ) * (U.val * A * U.valᴴ).traceNorm :=
          Matrix.traceNorm_convex A (U.val * A * U.valᴴ) (1 / 2) (by constructor <;> norm_num)
    _ = (1 / 2 : ℝ) * A.traceNorm + (1 - 1 / 2 : ℝ) * A.traceNorm := by
          have hU_l : U.valᴴ * U.val = 1 :=
            (Matrix.mem_unitaryGroup_iff_isometry U.val).mp U.prop |>.1
          rw [traceNorm_conj_of_unitary A U.val hU_l]
    _ = A.traceNorm := by ring

/-- **Lemma 3 (commuting equality case) of `0711.0721v1`** (p. 8): if `P` commutes with `A`,
then `‖P A P‖₁ + ‖(1 - P) A (1 - P)‖₁ = ‖A‖₁`. -/
public theorem traceNorm_block_diag_eq_of_comm (A P : Matrix d d ℂ)
    (hPh : P.IsHermitian) (hPi : P * P = P) (hcomm : P * A = A * P) :
    (P * A * P).traceNorm + ((1 - P) * A * (1 - P)).traceNorm = A.traceNorm := by
  rw [← traceNorm_block_diag_add A P hPh hPi]
  congr 1
  have h1 : P * A * P = P * A := by rw [hcomm, Matrix.mul_assoc, hPi, ← hcomm]
  have h2 : (1 - P) * A * (1 - P) = (1 - P) * A := by
    have hcommQ : (1 - P) * A = A * (1 - P) := by
      simp [Matrix.sub_mul, Matrix.mul_sub, hcomm]
    rw [hcommQ, Matrix.mul_assoc, compl_idem hPi, ← hcommQ]
  rw [h1, h2, ← Matrix.add_mul]
  simp

/-- **Lemma 2 of `0711.0721v1`** (p. 8): for any finite family `{P_i}_{i ∈ s}` of mutually
orthogonal projections, `‖∑_{i ∈ s} P_i A P_i‖₁ ≤ ‖A‖₁`. -/
public theorem traceNorm_sum_orthogonalProj_le {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (P : ι → Matrix d d ℂ) (A : Matrix d d ℂ)
    (hPh : ∀ i ∈ s, (P i).IsHermitian)
    (hPi : ∀ i ∈ s, P i * P i = P i)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → P i * P j = 0) :
    (∑ i ∈ s, P i * A * P i).traceNorm ≤ A.traceNorm := by
  induction s using Finset.induction_on generalizing A with
  | empty =>
    simp [Matrix.traceNorm_nonneg]
  | @insert a s ha ih =>
    have hPa_h : (P a).IsHermitian := hPh a (Finset.mem_insert_self a s)
    have hPa_i : P a * P a = P a := hPi a (Finset.mem_insert_self a s)
    set Q : Matrix d d ℂ := 1 - P a
    have hQPi : ∀ i ∈ s, Q * P i = P i := by
      intro i hi
      have hne : a ≠ i := fun h => ha (h ▸ hi)
      simp [Q, Matrix.sub_mul, horth a (Finset.mem_insert_self a s) i
        (Finset.mem_insert_of_mem hi) hne]
    have hPiQ : ∀ i ∈ s, P i * Q = P i := by
      intro i hi
      have hne : i ≠ a := fun h => ha (h ▸ hi)
      simp [Q, Matrix.mul_sub, horth i (Finset.mem_insert_of_mem hi) a
        (Finset.mem_insert_self a s) hne]
    set B : Matrix d d ℂ := ∑ i ∈ s, P i * (Q * A * Q) * P i
    have hB_eq : ∑ i ∈ s, P i * A * P i = B := by
      refine Finset.sum_congr rfl fun i hi => ?_
      calc P i * A * P i = (P i * Q) * A * (Q * P i) := by rw [hPiQ i hi, hQPi i hi]
        _ = P i * (Q * A * Q) * P i := by simp [Matrix.mul_assoc]
    have hPB : P a * B = 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hne : a ≠ i := fun h => ha (h ▸ hi)
      calc P a * (P i * (Q * A * Q) * P i)
          = (P a * P i) * (Q * A * Q) * P i := by simp [Matrix.mul_assoc]
        _ = 0 := by
            rw [horth a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi) hne]
            simp
    have hQBQ : Q * B * Q = B := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      calc Q * (P i * (Q * A * Q) * P i) * Q
          = (Q * P i) * (Q * A * Q) * (P i * Q) := by simp [Matrix.mul_assoc]
        _ = P i * (Q * A * Q) * P i := by rw [hQPi i hi, hPiQ i hi]
    set M : Matrix d d ℂ := P a * A * P a + B
    have hPMP : P a * M * P a = P a * A * P a := by
      calc P a * (P a * A * P a + B) * P a
          = (P a * P a) * A * (P a * P a) + (P a * B) * P a := by
              simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        _ = P a * A * P a := by rw [hPa_i, hPB, Matrix.zero_mul, add_zero]
    have hQMQ : Q * M * Q = B := by
      have hQPa : Q * P a = 0 := compl_mul_proj hPa_i
      calc Q * (P a * A * P a + B) * Q
          = (Q * P a) * A * P a * Q + Q * B * Q := by
              simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        _ = B := by rw [hQPa, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul, zero_add, hQBQ]
    rw [Finset.sum_insert ha, hB_eq]
    calc (P a * A * P a + B).traceNorm
        = (P a * M * P a + Q * M * Q).traceNorm := by rw [hPMP, hQMQ]
      _ = (P a * M * P a).traceNorm + (Q * M * Q).traceNorm :=
            traceNorm_block_diag_add M (P a) hPa_h hPa_i
      _ = (P a * A * P a).traceNorm + B.traceNorm := by rw [hPMP, hQMQ]
      _ ≤ (P a * A * P a).traceNorm + (Q * A * Q).traceNorm := by
            have hih := ih (Q * A * Q)
              (fun i hi => hPh i (Finset.mem_insert_of_mem hi))
              (fun i hi => hPi i (Finset.mem_insert_of_mem hi))
              (fun i hi j hj hne => horth i (Finset.mem_insert_of_mem hi)
                j (Finset.mem_insert_of_mem hj) hne)
            linarith
      _ ≤ A.traceNorm := traceNorm_block_diag_le A (P a) hPa_h hPa_i

/-- **Theorem 1 of `0711.0721v1`, Eq. (1), general non-commuting matrix form** (pp. 4, 8–9):
for `1 < p`, any unit-trace-norm matrices `A₀, A` (without assuming `A` commutes with `A₀`,
is normal, or is positive), and any orthogonal projection `P` commuting with `A₀` (`Q = 1 - P`),
`‖A₀ - A‖₁ ≤ 3 (Re Tr P)^{(p-1)/p} ‖A₀ - A‖_p + 2 ‖Q A₀ Q‖₁`. -/
public theorem matrix_theorem1_proj {p : ℝ} (hp : 1 < p)
    (A₀ A P : Matrix d d ℂ)
    (hA₀ : A₀.traceNorm = 1) (hA : A.traceNorm = 1)
    (hPh : P.IsHermitian) (hPi : P * P = P) (hcomm : P * A₀ = A₀ * P) :
    (A₀ - A).traceNorm ≤
      3 * (Complex.re P.trace) ^ ((p - 1) / p) * schattenNorm (A₀ - A) p +
        2 * ((1 - P) * A₀ * (1 - P)).traceNorm := by
  open scoped Matrix.Norms.L2Operator in
  set Q : Matrix d d ℂ := 1 - P
  have hQh : Q.IsHermitian := compl_isHermitian hPh
  have hQi : Q * Q = Q := compl_idem hPi
  set D : Matrix d d ℂ := A₀ - A
  have hdecomp : D = P * D + Q * D * P + Q * A₀ * Q + (-(Q * A * Q)) := by
    have hPQ : P + Q = 1 := by simp [Q]
    have hQDQ : Q * D * Q = Q * A₀ * Q + (-(Q * A * Q)) := by
      calc Q * D * Q = Q * (A₀ - A) * Q := rfl
        _ = (Q * A₀ - Q * A) * Q := by rw [Matrix.mul_sub Q A₀ A]
        _ = Q * A₀ * Q - Q * A * Q := by rw [Matrix.sub_mul (Q * A₀) (Q * A) Q]
        _ = Q * A₀ * Q + (-(Q * A * Q)) := sub_eq_add_neg _ _
    calc D = (P + Q) * D := by rw [hPQ, Matrix.one_mul]
      _ = P * D + Q * D := Matrix.add_mul P Q D
      _ = P * D + Q * D * (P + Q) := by rw [hPQ, Matrix.mul_one]
      _ = P * D + (Q * D * P + Q * D * Q) := by rw [Matrix.mul_add]
      _ = P * D + Q * D * P + Q * D * Q := by abel
      _ = P * D + Q * D * P + (Q * A₀ * Q + (-(Q * A * Q))) := by rw [hQDQ]
      _ = P * D + Q * D * P + Q * A₀ * Q + (-(Q * A * Q)) := by abel
  have htri : D.traceNorm ≤
      (P * D).traceNorm + (Q * D * P).traceNorm + (Q * A₀ * Q).traceNorm + (Q * A * Q).traceNorm := by
    calc D.traceNorm
        = (P * D + Q * D * P + Q * A₀ * Q + (-(Q * A * Q))).traceNorm := by
            conv_lhs => rw [hdecomp]
      _ ≤ (P * D + Q * D * P + Q * A₀ * Q).traceNorm + (-(Q * A * Q)).traceNorm :=
            Matrix.traceNorm_add_le _ _
      _ ≤ (P * D + Q * D * P).traceNorm + (Q * A₀ * Q).traceNorm + (Q * A * Q).traceNorm := by
            rw [Matrix.traceNorm_neg]
            linarith [Matrix.traceNorm_add_le (P * D + Q * D * P) (Q * A₀ * Q)]
      _ ≤ (P * D).traceNorm + (Q * D * P).traceNorm + (Q * A₀ * Q).traceNorm +
            (Q * A * Q).traceNorm := by
            linarith [Matrix.traceNorm_add_le (P * D) (Q * D * P)]
  have hQAQ : (Q * A * Q).traceNorm ≤ 1 - (P * A * P).traceNorm := by
    have := traceNorm_block_diag_le A P hPh hPi
    linarith
  have hPA₀P : (P * A₀ * P).traceNorm = 1 - (Q * A₀ * Q).traceNorm := by
    have := traceNorm_block_diag_eq_of_comm A₀ P hPh hPi hcomm
    linarith
  have hPA₀_tri : (P * A₀ * P).traceNorm ≤ (P * D * P).traceNorm + (P * A * P).traceNorm := by
    have heq : P * A₀ * P = P * D * P + P * A * P := by
      simp [D, Matrix.mul_sub, Matrix.sub_mul]
    rw [heq]
    exact Matrix.traceNorm_add_le _ _
  have hstep1 : D.traceNorm ≤
      (P * D).traceNorm + (Q * D * P).traceNorm + (P * D * P).traceNorm +
        2 * (Q * A₀ * Q).traceNorm := by
    linarith
  have hp0 : (0 : ℝ) < p := by linarith
  have hp1 : (0 : ℝ) < p - 1 := by linarith
  set q : ℝ := p / (p - 1) with hq_def
  have hq0 : (0 : ℝ) < q := div_pos hp0 hp1
  have h1q : 1 / q = (p - 1) / p := by rw [hq_def]; field_simp
  have hpq : 1 / (1 : ℝ) = 1 / p + 1 / q := by
    rw [h1q]
    field_simp
    ring
  have hP_q : schattenNorm P q = (Complex.re P.trace) ^ ((p - 1) / p) := by
    rw [schattenNorm_orthogonalProj hPh hPi hq0, h1q]
  have hPD : (P * D).traceNorm ≤ (Complex.re P.trace) ^ ((p - 1) / p) * schattenNorm D p := by
    rw [← schattenNorm_one_eq_traceNorm, ← hP_q]
    have hpq' : 1 / (1 : ℝ) = 1 / q + 1 / p := by linarith
    exact schattenNorm_mul_le P D zero_lt_one hq0 hp0 hpq'
  have hDP : (D * P).traceNorm ≤ (Complex.re P.trace) ^ ((p - 1) / p) * schattenNorm D p := by
    rw [← schattenNorm_one_eq_traceNorm, ← hP_q, mul_comm]
    exact schattenNorm_mul_le D P zero_lt_one hp0 hq0 hpq
  have hQDP : (Q * D * P).traceNorm ≤ (Complex.re P.trace) ^ ((p - 1) / p) * schattenNorm D p := by
    calc (Q * D * P).traceNorm
        = (Q * (D * P)).traceNorm := by rw [Matrix.mul_assoc]
      _ ≤ ‖Q‖ * (D * P).traceNorm := Matrix.traceNorm_mul_le_opNorm_traceNorm Q (D * P)
      _ ≤ 1 * (D * P).traceNorm :=
            mul_le_mul_of_nonneg_right (orthogonalProj_opNorm_le_one hQh hQi)
              (Matrix.traceNorm_nonneg _)
      _ = (D * P).traceNorm := one_mul _
      _ ≤ (Complex.re P.trace) ^ ((p - 1) / p) * schattenNorm D p := hDP
  have hPDP : (P * D * P).traceNorm ≤ (Complex.re P.trace) ^ ((p - 1) / p) * schattenNorm D p := by
    calc (P * D * P).traceNorm
        ≤ (P * D).traceNorm * ‖P‖ := Matrix.traceNorm_mul_le_traceNorm_opNorm (P * D) P
      _ ≤ (P * D).traceNorm * 1 :=
            mul_le_mul_of_nonneg_left (orthogonalProj_opNorm_le_one hPh hPi)
              (Matrix.traceNorm_nonneg _)
      _ = (P * D).traceNorm := mul_one _
      _ ≤ (Complex.re P.trace) ^ ((p - 1) / p) * schattenNorm D p := hPD
  linarith

/-- **Theorem 1 of `0711.0721v1`, Eq. (1), normal-matrix spectral form** (p. 4):
for any unit-trace-norm normal matrix `A₀ = U diag(μ) Uᴴ`, any (possibly non-commuting,
non-normal, non-positive) unit-trace-norm matrix `A`, any `p > 1`, and any subset `S` of `N = |S|`
eigenvalues, `‖A₀ - A‖₁ ≤ 3 N^{(p-1)/p} ‖A₀ - A‖_p + 2 ∑_{i ∉ S} ‖μ i‖`. -/
public theorem matrix_theorem1_normal {p : ℝ} (hp : 1 < p)
    (U : Matrix.unitaryGroup d ℂ) (μ : d → ℂ) (A : Matrix d d ℂ) (S : Finset d)
    (hA₀ : (U.val * Matrix.diagonal μ * U.valᴴ).traceNorm = 1)
    (hA : A.traceNorm = 1) :
    (U.val * Matrix.diagonal μ * U.valᴴ - A).traceNorm ≤
      3 * (S.card : ℝ) ^ ((p - 1) / p) *
        schattenNorm (U.val * Matrix.diagonal μ * U.valᴴ - A) p +
        2 * ∑ i ∈ Sᶜ, ‖μ i‖ := by
  have hU_l : U.valᴴ * U.val = 1 := (Matrix.mem_unitaryGroup_iff_isometry U.val).mp U.prop |>.1
  have hU_r : U.val * U.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.prop
  let eS : d → ℂ := fun i => if i ∈ S then 1 else 0
  let eSc : d → ℂ := fun i => if i ∈ S then 0 else 1
  set P : Matrix d d ℂ := U.val * Matrix.diagonal eS * U.valᴴ
  set A₀ : Matrix d d ℂ := U.val * Matrix.diagonal μ * U.valᴴ
  have hPh : P.IsHermitian := by
    rw [Matrix.IsHermitian]
    simp only [P, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    congr 2
    ext i j
    simp only [Matrix.diagonal_apply, eS, Pi.star_apply, RCLike.star_def]
    split_ifs <;> simp
  have hPi : P * P = P := by
    simp only [P, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U.valᴴ U.val, hU_l, Matrix.one_mul,
      ← Matrix.mul_assoc (Matrix.diagonal eS), Matrix.diagonal_mul_diagonal]
    congr 2
    ext i j
    simp only [Matrix.diagonal_apply, eS]
    split_ifs <;> simp
  have hcomm : P * A₀ = A₀ * P := by
    have hlhs : P * A₀ = U.val * Matrix.diagonal (fun i => eS i * μ i) * U.valᴴ := by
      simp only [P, A₀, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U.valᴴ U.val, hU_l, Matrix.one_mul,
        ← Matrix.mul_assoc (Matrix.diagonal eS), Matrix.diagonal_mul_diagonal]
    have hrhs : A₀ * P = U.val * Matrix.diagonal (fun i => μ i * eS i) * U.valᴴ := by
      simp only [P, A₀, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U.valᴴ U.val, hU_l, Matrix.one_mul,
        ← Matrix.mul_assoc (Matrix.diagonal μ), Matrix.diagonal_mul_diagonal]
    rw [hlhs, hrhs]
    congr 2
    ext i j
    simp only [Matrix.diagonal_apply, mul_comm]
  have hPtr : Complex.re P.trace = (S.card : ℝ) := by
    have ht : P.trace = ∑ i : d, eS i := by
      simp only [P]
      rw [Matrix.trace_mul_cycle, hU_l, Matrix.one_mul, Matrix.trace_diagonal]
    rw [ht]
    simp only [eS, Complex.re_sum]
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => by simp [hi])]
    have hc : ∑ i ∈ S, (if i ∈ S then (1 : ℂ) else 0).re = ∑ _i ∈ S, (1 : ℝ) :=
      Finset.sum_congr rfl fun i hi => by simp [hi]
    rw [hc, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hQ_eq : 1 - P = U.val * Matrix.diagonal eSc * U.valᴴ := by
    have h1 : (1 : Matrix d d ℂ) = U.val * 1 * U.valᴴ := by simp [hU_r]
    have hdiag : (1 : Matrix d d ℂ) - Matrix.diagonal eS = Matrix.diagonal eSc := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply, eS, eSc]
      split_ifs <;> simp
    calc (1 : Matrix d d ℂ) - P = U.val * 1 * U.valᴴ - U.val * Matrix.diagonal eS * U.valᴴ := by
          rw [← h1]
      _ = U.val * ((1 : Matrix d d ℂ) - Matrix.diagonal eS) * U.valᴴ := by
          simp [Matrix.mul_sub, Matrix.sub_mul]
      _ = U.val * Matrix.diagonal eSc * U.valᴴ := by rw [hdiag]
  have hQA₀Q : (1 - P) * A₀ * (1 - P) =
      U.val * Matrix.diagonal (fun i => if i ∈ S then 0 else μ i) * U.valᴴ := by
    rw [hQ_eq]
    simp only [A₀, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U.valᴴ U.val, hU_l, Matrix.one_mul,
      ← Matrix.mul_assoc (Matrix.diagonal eSc), Matrix.diagonal_mul_diagonal,
      ← Matrix.mul_assoc U.valᴴ U.val, hU_l, Matrix.one_mul,
      ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
    congr 2
    ext i j
    simp only [Matrix.diagonal_apply, eSc]
    split_ifs <;> simp
  have hdiag_norm : ∀ f : d → ℂ, (Matrix.diagonal f).traceNorm = ∑ i : d, ‖f i‖ := by
    open scoped ComplexOrder MatrixOrder in
    intro f
    rw [Matrix.traceNorm]
    have hsq : (Matrix.diagonal f)ᴴ * Matrix.diagonal f =
        Matrix.diagonal (fun i => ((‖f i‖ ^ 2 : ℝ) : ℂ)) := by
      rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
      ext i j
      simp only [Matrix.diagonal_apply, Pi.star_apply, RCLike.star_def]
      split_ifs with h
      · subst h
        have hc := Complex.mul_conj (f i)
        rw [mul_comm, Complex.normSq_eq_norm_sq] at hc
        simpa [sq] using hc
      · rfl
    have hsqrt : CFC.sqrt ((Matrix.diagonal f)ᴴ * Matrix.diagonal f) =
        Matrix.diagonal (fun i => (‖f i‖ : ℂ)) := by
      rw [hsq]
      apply CFC.sqrt_unique
      · rw [Matrix.diagonal_mul_diagonal]
        ext i j
        simp only [Matrix.diagonal_apply]
        split_ifs <;> simp [sq]
      · rw [Matrix.nonneg_iff_posSemidef, Matrix.posSemidef_diagonal_iff]
        intro i
        exact RCLike.nonneg_iff.mpr ⟨norm_nonneg (f i), rfl⟩
    rw [hsqrt, Matrix.trace_diagonal]
    simp
  have htail : ((1 - P) * A₀ * (1 - P)).traceNorm = ∑ i ∈ Sᶜ, ‖μ i‖ := by
    rw [hQA₀Q, traceNorm_conj_of_unitary _ U.val hU_l, hdiag_norm]
    rw [← Finset.sum_subset (Finset.subset_univ Sᶜ) (fun i _ hi => by
      simp only [Finset.mem_compl, not_not] at hi
      simp [hi])]
    exact Finset.sum_congr rfl fun i hi => by
      simp only [Finset.mem_compl] at hi
      simp [hi]
  have hmain := matrix_theorem1_proj hp A₀ A P hA₀ hA hPh hPi hcomm
  rwa [hPtr, htail] at hmain

/-- **Theorem 1 of `0711.0721v1`, Hermitian specialization** (p. 4):
for any unit-trace-norm Hermitian matrix `A₀`, any unit-trace-norm matrix `A` (not necessarily
commuting or Hermitian), any `p > 1`, and any eigenvalue subset `S`,
`‖A₀ - A‖₁ ≤ 3 |S|^{(p-1)/p} ‖A₀ - A‖_p + 2 ∑_{i ∉ S} |λ_i(A₀)|`. -/
public theorem matrix_theorem1_hermitian {p : ℝ} (hp : 1 < p)
    (A₀ A : Matrix d d ℂ) (hA₀_h : A₀.IsHermitian) (S : Finset d)
    (hA₀ : A₀.traceNorm = 1) (hA : A.traceNorm = 1) :
    (A₀ - A).traceNorm ≤
      3 * (S.card : ℝ) ^ ((p - 1) / p) * schattenNorm (A₀ - A) p +
        2 * ∑ i ∈ Sᶜ, |hA₀_h.eigenvalues i| := by
  have hspec : A₀ = hA₀_h.eigenvectorUnitary.val *
      Matrix.diagonal (fun i => (hA₀_h.eigenvalues i : ℂ)) *
      hA₀_h.eigenvectorUnitary.valᴴ := by
    simpa [Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using
      hA₀_h.spectral_theorem
  have hmain := matrix_theorem1_normal hp hA₀_h.eigenvectorUnitary
    (fun i => (hA₀_h.eigenvalues i : ℂ)) A S (hspec ▸ hA₀) hA
  rw [← hspec] at hmain
  simpa [Complex.norm_real, Real.norm_eq_abs] using hmain

/-- **Corollary 1 of `0711.0721v1`, non-commuting matrix form** (p. 5):
for `1 < p` and unit-trace-norm matrices `A₀, A_m`, `‖A₀ - A_m‖_p → 0` implies `‖A₀ - A_m‖₁ → 0`. -/
public theorem matrix_corollary1 {p : ℝ} (hp : 1 < p)
    (A₀ : Matrix d d ℂ) (A : ℕ → Matrix d d ℂ)
    (hA₀ : A₀.traceNorm = 1) (hA : ∀ m, (A m).traceNorm = 1)
    (hconv : Tendsto (fun m => schattenNorm (A₀ - A m) p) atTop (𝓝 0)) :
    Tendsto (fun m => (A₀ - A m).traceNorm) atTop (𝓝 0) := by
  have hbound : ∀ m, (A₀ - A m).traceNorm ≤
      3 * (Fintype.card d : ℝ) ^ ((p - 1) / p) * schattenNorm (A₀ - A m) p := by
    intro m
    have h1 := matrix_theorem1_proj hp A₀ (A m) (1 : Matrix d d ℂ) hA₀ (hA m)
      Matrix.isHermitian_one (Matrix.one_mul 1) (by simp)
    have htr : Complex.re (1 : Matrix d d ℂ).trace = (Fintype.card d : ℝ) := by
      simp [Matrix.trace]
    simpa [htr] using h1
  have hconst : Tendsto
      (fun m => 3 * (Fintype.card d : ℝ) ^ ((p - 1) / p) * schattenNorm (A₀ - A m) p)
      atTop (𝓝 0) := by
    simpa using hconv.const_mul (3 * (Fintype.card d : ℝ) ^ ((p - 1) / p))
  exact squeeze_zero (fun m => Matrix.traceNorm_nonneg _) hbound hconst

end NonCommutingMatrix

/-! ### Part 2: Countable infinite-dimensional `ℓ¹/ℓᵖ(ℕ)` convergence rates, Corollary 2, Examples 1–4 -/

section CountableInfiniteDim

/-- The `ℓ¹`-norm (Schatten 1-norm of a countable diagonal operator) on `ℕ → ℂ`. -/
public noncomputable def seqL1Norm (v : ℕ → ℂ) : ℝ :=
  ∑' n, ‖v n‖

/-- The `ℓᵖ`-norm (Schatten `p`-norm of a countable diagonal operator) on `ℕ → ℂ`. -/
public noncomputable def seqLpNorm (p : ℝ) (v : ℕ → ℂ) : ℝ :=
  (∑' n, ‖v n‖ ^ p) ^ (1 / p)

/-- The cutoff index `N_{A₀}(ε) := min { N ∈ ℕ | ∑_{n ≥ N} |μ_n(A₀)| < ε }` (Corollary 2, p. 6). -/
public noncomputable def tailCutoff (a₀ : ℕ → ℂ) (ε : ℝ) : ℕ :=
  sInf {N : ℕ | ∑' n, ‖a₀ (n + N)‖ < ε}

public theorem seqL1Norm_nonneg (v : ℕ → ℂ) : 0 ≤ seqL1Norm v :=
  tsum_nonneg fun _ => norm_nonneg _

public theorem seqLpNorm_nonneg (p : ℝ) (v : ℕ → ℂ) : 0 ≤ seqLpNorm p v :=
  Real.rpow_nonneg (tsum_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) p) (1 / p)

/-- Every `ℓ¹(ℕ)` sequence belongs to `ℓᵖ(ℕ)` for `p > 1`. -/
public theorem summable_norm_rpow_of_summable_norm {p : ℝ} (hp : 1 < p) {v : ℕ → ℂ}
    (hv : Summable (fun n => ‖v n‖)) :
    Summable (fun n => ‖v n‖ ^ p) := by
  have ht0 : Tendsto (fun n => ‖v n‖) atTop (𝓝 0) := hv.tendsto_atTop_zero
  have hev : ∀ᶠ n in atTop, ‖v n‖ ≤ 1 := ht0.eventually (Iic_mem_nhds zero_lt_one)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨K, hK⟩ := hev
  rw [← summable_nat_add_iff K]
  refine Summable.of_nonneg_of_le (fun n => Real.rpow_nonneg (norm_nonneg _) p) ?_
    ((summable_nat_add_iff K).2 hv)
  intro n
  have hle1 : ‖v (n + K)‖ ≤ 1 := hK (n + K) (Nat.le_add_left K n)
  calc ‖v (n + K)‖ ^ p ≤ ‖v (n + K)‖ ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) hle1 zero_le_one hp.le
    _ = ‖v (n + K)‖ := Real.rpow_one _

/-- Hölder's inequality on the initial block `{0, …, N - 1}` for countable `ℓ¹/ℓᵖ(ℕ)` sequences. -/
public theorem seq_sum_range_le_rpow_mul_seqLpNorm {p : ℝ} (hp : 1 < p)
    (N : ℕ) (w : ℕ → ℂ) (hw : Summable (fun n => ‖w n‖ ^ p)) :
    ∑ i ∈ Finset.range N, ‖w i‖ ≤ (N : ℝ) ^ ((p - 1) / p) * seqLpNorm p w := by
  have hp0 : (0 : ℝ) < p := by linarith
  have hp1 : (0 : ℝ) < p - 1 := by linarith
  set q : ℝ := p / (p - 1) with hq_def
  have hq0 : (0 : ℝ) < q := div_pos hp0 hp1
  have h1q : 1 / q = (p - 1) / p := by rw [hq_def]; field_simp
  have hqinv : q⁻¹ = (p - 1) / p := by simpa [one_div] using h1q
  have hconj : Real.HolderConjugate p q :=
    Real.holderConjugate_iff.mpr ⟨hp, by rw [← one_div, ← one_div, h1q]; field_simp; ring⟩
  have hH_raw := Real.inner_le_Lp_mul_Lq (Finset.range N) (fun i => ‖w i‖) (fun _ => (1 : ℝ)) hconj
  have hH : ∑ i ∈ Finset.range N, ‖w i‖ ≤
      (∑ i ∈ Finset.range N, ‖w i‖ ^ p) ^ (1 / p) * (N : ℝ) ^ ((p - 1) / p) := by
    have hcard : (∑ _i ∈ Finset.range N, |(1 : ℝ)| ^ q) ^ (1 / q) = (N : ℝ) ^ ((p - 1) / p) := by
      simp [h1q]
    have hleft : ∑ i ∈ Finset.range N, ‖w i‖ * (1 : ℝ) = ∑ i ∈ Finset.range N, ‖w i‖ := by simp
    have habs : ∀ i, |‖w i‖| = ‖w i‖ := fun i => abs_of_nonneg (norm_nonneg _)
    simpa [hleft, habs, hcard, hqinv] using hH_raw
  have hle_tsum : (∑ i ∈ Finset.range N, ‖w i‖ ^ p) ^ (1 / p) ≤ seqLpNorm p w := by
    unfold seqLpNorm
    refine Real.rpow_le_rpow
      (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg _) p)
      (hw.sum_le_tsum (Finset.range N) fun i _ => Real.rpow_nonneg (norm_nonneg _) p)
      (by positivity)
  calc ∑ i ∈ Finset.range N, ‖w i‖
      ≤ (∑ i ∈ Finset.range N, ‖w i‖ ^ p) ^ (1 / p) * (N : ℝ) ^ ((p - 1) / p) := hH
    _ ≤ seqLpNorm p w * (N : ℝ) ^ ((p - 1) / p) :=
          mul_le_mul_of_nonneg_right hle_tsum (Real.rpow_nonneg (Nat.cast_nonneg N) _)
    _ = (N : ℝ) ^ ((p - 1) / p) * seqLpNorm p w := mul_comm _ _

/-- **Theorem 1 of `0711.0721v1`, infinite-dimensional `ℓ¹/ℓᵖ(ℕ)` sharpened form** (pp. 4–5):
for unit `ℓ¹(ℕ)` sequences `a₀, a`, `p > 1`, and any `N : ℕ`,
`‖a₀ - a‖₁ ≤ 2 N^{(p-1)/p} ‖a₀ - a‖_p + 2 ∑_{n ≥ N} ‖a₀ n‖`. -/
public theorem seq_theorem1_two {p : ℝ} (hp : 1 < p)
    (a₀ a : ℕ → ℂ) (N : ℕ)
    (hs₀ : Summable (fun n => ‖a₀ n‖)) (hsa : Summable (fun n => ‖a n‖))
    (h₀ : seqL1Norm a₀ = 1) (ha : seqL1Norm a = 1) :
    seqL1Norm (fun n => a₀ n - a n) ≤
      2 * (N : ℝ) ^ ((p - 1) / p) * seqLpNorm p (fun n => a₀ n - a n) +
        2 * ∑' n, ‖a₀ (n + N)‖ := by
  have hs_diff : Summable (fun n => ‖a₀ n - a n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => norm_sub_le (a₀ n) (a n))
      (hs₀.add hsa)
  have hs_diff_p : Summable (fun n => ‖a₀ n - a n‖ ^ p) :=
    summable_norm_rpow_of_summable_norm hp hs_diff
  have hsplit_diff : seqL1Norm (fun n => a₀ n - a n) =
      (∑ i ∈ Finset.range N, ‖a₀ i - a i‖) + ∑' n, ‖a₀ (n + N) - a (n + N)‖ :=
    (hs_diff.sum_add_tsum_nat_add N).symm
  have hsplit_a₀ : (∑ i ∈ Finset.range N, ‖a₀ i‖) + ∑' n, ‖a₀ (n + N)‖ = 1 := by
    rw [hs₀.sum_add_tsum_nat_add N]; exact h₀
  have hsplit_a : (∑ i ∈ Finset.range N, ‖a i‖) + ∑' n, ‖a (n + N)‖ = 1 := by
    rw [hsa.sum_add_tsum_nat_add N]; exact ha
  have htail_diff : ∑' n, ‖a₀ (n + N) - a (n + N)‖ ≤
      (∑' n, ‖a₀ (n + N)‖) + ∑' n, ‖a (n + N)‖ := by
    rw [← ((summable_nat_add_iff N).2 hs₀).tsum_add ((summable_nat_add_iff N).2 hsa)]
    exact ((summable_nat_add_iff N).2 hs_diff).tsum_le_tsum
      (fun n => norm_sub_le _ _)
      (((summable_nat_add_iff N).2 hs₀).add ((summable_nat_add_iff N).2 hsa))
  have hhead_diff : ∑ i ∈ Finset.range N, ‖a₀ i‖ - ∑ i ∈ Finset.range N, ‖a i‖ ≤
      ∑ i ∈ Finset.range N, ‖a₀ i - a i‖ := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have htri := norm_add_le (a₀ i - a i) (a i)
    have hsub : (a₀ i - a i) + a i = a₀ i := sub_add_cancel _ _
    rw [hsub] at htri
    linarith
  have htail_a : ∑' n, ‖a (n + N)‖ ≤
      (∑' n, ‖a₀ (n + N)‖) + ∑ i ∈ Finset.range N, ‖a₀ i - a i‖ := by
    linarith
  have hholder := seq_sum_range_le_rpow_mul_seqLpNorm hp N (fun n => a₀ n - a n) hs_diff_p
  nlinarith

/-- **Theorem 1 of `0711.0721v1`, Eq. (1), infinite-dimensional `ℓ¹/ℓᵖ(ℕ)` form** (pp. 4–5):
`‖a₀ - a‖₁ ≤ 3 N^{(p-1)/p} ‖a₀ - a‖_p + 2 ∑_{n ≥ N} ‖a₀ n‖`. -/
public theorem seq_theorem1 {p : ℝ} (hp : 1 < p)
    (a₀ a : ℕ → ℂ) (N : ℕ)
    (hs₀ : Summable (fun n => ‖a₀ n‖)) (hsa : Summable (fun n => ‖a n‖))
    (h₀ : seqL1Norm a₀ = 1) (ha : seqL1Norm a = 1) :
    seqL1Norm (fun n => a₀ n - a n) ≤
      3 * (N : ℝ) ^ ((p - 1) / p) * seqLpNorm p (fun n => a₀ n - a n) +
        2 * ∑' n, ‖a₀ (n + N)‖ := by
  have h2 := seq_theorem1_two hp a₀ a N hs₀ hsa h₀ ha
  have hnn : 0 ≤ (N : ℝ) ^ ((p - 1) / p) * seqLpNorm p (fun n => a₀ n - a n) :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _) (seqLpNorm_nonneg p _)
  nlinarith

/-- **Corollary 1 of `0711.0721v1`, infinite-dimensional `ℓ¹/ℓᵖ(ℕ)` form** (pp. 5–6):
if `a₀, a_m` have unit `ℓ¹(ℕ)` norm, `p > 1`, and `‖a₀ - a_m‖_p → 0`, then `‖a₀ - a_m‖₁ → 0`. -/
public theorem seq_corollary1 {p : ℝ} (hp : 1 < p)
    (a₀ : ℕ → ℂ) (a : ℕ → ℕ → ℂ)
    (hs₀ : Summable (fun n => ‖a₀ n‖)) (hsa : ∀ m, Summable (fun n => ‖a m n‖))
    (h₀ : seqL1Norm a₀ = 1) (ha : ∀ m, seqL1Norm (a m) = 1)
    (hconv : Tendsto (fun m => seqLpNorm p (fun n => a₀ n - a m n)) atTop (𝓝 0)) :
    Tendsto (fun m => seqL1Norm (fun n => a₀ n - a m n)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htail_lim : Tendsto (fun N => ∑' n, ‖a₀ (n + N)‖) atTop (𝓝 0) :=
    tendsto_sum_nat_add (fun n => ‖a₀ n‖)
  have hev_N : ∀ᶠ N in atTop, ∑' n, ‖a₀ (n + N)‖ < ε / 4 :=
    htail_lim.eventually (Iio_mem_nhds (by linarith))
  obtain ⟨N, hN⟩ := (hev_N.and (Filter.eventually_ge_atTop 1)).exists
  have hNpos : (0 : ℝ) < (N : ℝ) ^ ((p - 1) / p) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _
  set δ : ℝ := ε / (6 * (N : ℝ) ^ ((p - 1) / p))
  have hδ : 0 < δ := by positivity
  rw [Metric.tendsto_atTop] at hconv
  obtain ⟨M, hM⟩ := hconv δ hδ
  refine ⟨M, fun m hm => ?_⟩
  have hdist : seqLpNorm p (fun n => a₀ n - a m n) < δ := by
    have h1 := hM m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (seqLpNorm_nonneg p _)] at h1
    exact h1
  have hthm := seq_theorem1 hp a₀ (a m) N hs₀ (hsa m) h₀ (ha m)
  have hprod : 3 * (N : ℝ) ^ ((p - 1) / p) * seqLpNorm p (fun n => a₀ n - a m n) < ε / 2 := by
    have hmul : 3 * (N : ℝ) ^ ((p - 1) / p) * seqLpNorm p (fun n => a₀ n - a m n) <
        3 * (N : ℝ) ^ ((p - 1) / p) * δ :=
      mul_lt_mul_of_pos_left hdist (by positivity)
    have hval : 3 * (N : ℝ) ^ ((p - 1) / p) * δ = ε / 2 := by
      dsimp only [δ]
      field_simp [hNpos.ne']
      ring
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (seqL1Norm_nonneg _)]
  linarith [hN.1]

/-! ### Elementary MVT tail bounds for `p`-series (used in Examples 1 and 3) -/

private lemma rpow_neg_le_diff_div {α : ℝ} (hα : 1 < α) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    (b - a) * b ^ (-α) ≤ (a ^ (1 - α) - b ^ (1 - α)) / (α - 1) ∧
    (a ^ (1 - α) - b ^ (1 - α)) / (α - 1) ≤ (b - a) * a ^ (-α) := by
  have hf_cont : ContinuousOn (fun x : ℝ => x ^ (1 - α)) (Set.Icc a b) := by
    intro x hx
    exact (Real.continuousAt_rpow_const x (1 - α) (Or.inl (lt_of_lt_of_le ha hx.1).ne')).continuousWithinAt
  have hf_deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt (fun t : ℝ => t ^ (1 - α))
      ((1 - α) * x ^ (-α)) x := by
    intro x hx
    have h := Real.hasDerivAt_rpow_const (p := 1 - α) (x := x) (Or.inl (lt_trans ha hx.1).ne')
    simpa [show (1 - α) - 1 = -α by ring] using h
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (fun t : ℝ => t ^ (1 - α)) hab hf_cont
    (fun x hx => (hf_deriv x hx).differentiableAt.differentiableWithinAt)
  have hderiv_c : deriv (fun t : ℝ => t ^ (1 - α)) c = (1 - α) * c ^ (-α) :=
    (hf_deriv c hc).deriv
  rw [hderiv_c] at hslope
  have hba : 0 < b - a := sub_pos.mpr hab
  have hα1 : 0 < α - 1 := by linarith
  have heq : (a ^ (1 - α) - b ^ (1 - α)) / (α - 1) = (b - a) * c ^ (-α) := by
    have h1 : b ^ (1 - α) - a ^ (1 - α) = (1 - α) * c ^ (-α) * (b - a) := by
      have := (div_eq_iff hba.ne').mp hslope.symm
      linarith
    have h2 : a ^ (1 - α) - b ^ (1 - α) = (α - 1) * ((b - a) * c ^ (-α)) := by linarith
    rw [h2]
    field_simp [hα1.ne']
  rw [heq]
  have hc_pos : 0 < c := lt_trans ha hc.1
  have hle1 : b ^ (-α) ≤ c ^ (-α) := by
    have hpos_pow : c ^ α ≤ b ^ α := Real.rpow_le_rpow hc_pos.le hc.2.le (by linarith)
    rw [Real.rpow_neg (lt_trans ha hab).le, Real.rpow_neg hc_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hc_pos α) hpos_pow
  have hle2 : c ^ (-α) ≤ a ^ (-α) := by
    have hpos_pow : a ^ α ≤ c ^ α := Real.rpow_le_rpow ha.le hc.1.le (by linarith)
    rw [Real.rpow_neg hc_pos.le, Real.rpow_neg ha.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos ha α) hpos_pow
  exact ⟨mul_le_mul_of_nonneg_left hle1 hba.le, mul_le_mul_of_nonneg_left hle2 hba.le⟩

/-- Summability of `n ↦ (n + 1 : ℝ) ^ (-α)` for `α > 1`. -/
public theorem summable_nat_add_one_rpow_neg {α : ℝ} (hα : 1 < α) :
    Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-α)) := by
  have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-α)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  simpa using (summable_nat_add_iff 1).2 h1

/-- Upper tail estimate for `p`-series (Example 1, p. 5):
for `α > 1` and `N ≥ 1`, `∑_{n ≥ N} (n + 1)^{-α} ≤ 1 / ((α - 1) N^{α - 1})`. -/
public theorem pseries_tail_le {α : ℝ} (hα : 1 < α) {N : ℕ} (hN : 1 ≤ N) :
    ∑' n : ℕ, ((n + N + 1 : ℕ) : ℝ) ^ (-α) ≤ 1 / ((α - 1) * (N : ℝ) ^ (α - 1)) := by
  have hsum : Summable (fun n : ℕ => ((n + N + 1 : ℕ) : ℝ) ^ (-α)) := by
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      (summable_nat_add_iff N).2 (summable_nat_add_one_rpow_neg hα)
  have hpart : ∀ M : ℕ, ∑ m ∈ Finset.range M, ((m + N + 1 : ℕ) : ℝ) ^ (-α) ≤
      1 / ((α - 1) * (N : ℝ) ^ (α - 1)) := by
    intro M
    have hstep : ∀ m : ℕ, ((m + N + 1 : ℕ) : ℝ) ^ (-α) ≤
        (((m + N : ℕ) : ℝ) ^ (1 - α) - ((m + N + 1 : ℕ) : ℝ) ^ (1 - α)) / (α - 1) := by
      intro m
      have ha : (0 : ℝ) < ((m + N : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hab : ((m + N : ℕ) : ℝ) < ((m + N + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hsub : ((m + N + 1 : ℕ) : ℝ) - ((m + N : ℕ) : ℝ) = 1 := by push_cast; ring
      have h := (rpow_neg_le_diff_div hα ha hab).1
      rwa [hsub, one_mul] at h
    have htele : ∑ m ∈ Finset.range M,
        (((m + N : ℕ) : ℝ) ^ (1 - α) - ((m + N + 1 : ℕ) : ℝ) ^ (1 - α)) =
        (N : ℝ) ^ (1 - α) - ((M + N : ℕ) : ℝ) ^ (1 - α) := by
      induction M with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        have : (k + 1 + N : ℕ) = k + N + 1 := by omega
        rw [this]
        ring
    calc ∑ m ∈ Finset.range M, ((m + N + 1 : ℕ) : ℝ) ^ (-α)
        ≤ ∑ m ∈ Finset.range M,
            (((m + N : ℕ) : ℝ) ^ (1 - α) - ((m + N + 1 : ℕ) : ℝ) ^ (1 - α)) / (α - 1) :=
          Finset.sum_le_sum fun m _ => hstep m
      _ = (∑ m ∈ Finset.range M,
            (((m + N : ℕ) : ℝ) ^ (1 - α) - ((m + N + 1 : ℕ) : ℝ) ^ (1 - α))) / (α - 1) := by
          rw [Finset.sum_div]
      _ = ((N : ℝ) ^ (1 - α) - ((M + N : ℕ) : ℝ) ^ (1 - α)) / (α - 1) := by rw [htele]
      _ ≤ (N : ℝ) ^ (1 - α) / (α - 1) := by
          have hnn : 0 ≤ ((M + N : ℕ) : ℝ) ^ (1 - α) := Real.rpow_nonneg (Nat.cast_nonneg _) _
          have hα1 : 0 < α - 1 := by linarith
          exact div_le_div_of_nonneg_right (by linarith) hα1.le
      _ = 1 / ((α - 1) * (N : ℝ) ^ (α - 1)) := by
          have hneg : (N : ℝ) ^ (1 - α) = ((N : ℝ) ^ (α - 1))⁻¹ := by
            rw [← Real.rpow_neg (Nat.cast_nonneg N)]
            congr 1; ring
          rw [hneg]
          field_simp
  exact le_of_tendsto hsum.hasSum.tendsto_sum_nat (Filter.Eventually.of_forall hpart)

/-- Lower tail estimate for `p`-series (Example 3, p. 6):
for `α > 1` and any `N : ℕ`, `(N + 1)^{1 - α} / (α - 1) ≤ ∑_{n ≥ N} (n + 1)^{-α}`. -/
public theorem pseries_tail_ge {α : ℝ} (hα : 1 < α) (N : ℕ) :
    ((N + 1 : ℕ) : ℝ) ^ (1 - α) / (α - 1) ≤
      ∑' n : ℕ, ((n + N + 1 : ℕ) : ℝ) ^ (-α) := by
  have hsum : Summable (fun n : ℕ => ((n + N + 1 : ℕ) : ℝ) ^ (-α)) := by
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      (summable_nat_add_iff N).2 (summable_nat_add_one_rpow_neg hα)
  have hpart : ∀ M : ℕ,
      (((N + 1 : ℕ) : ℝ) ^ (1 - α) - ((M + N + 1 : ℕ) : ℝ) ^ (1 - α)) / (α - 1) ≤
        ∑ m ∈ Finset.range M, ((m + N + 1 : ℕ) : ℝ) ^ (-α) := by
    intro M
    have hstep : ∀ m : ℕ,
        (((m + N + 1 : ℕ) : ℝ) ^ (1 - α) - ((m + N + 2 : ℕ) : ℝ) ^ (1 - α)) / (α - 1) ≤
          ((m + N + 1 : ℕ) : ℝ) ^ (-α) := by
      intro m
      have ha : (0 : ℝ) < ((m + N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hab : ((m + N + 1 : ℕ) : ℝ) < ((m + N + 2 : ℕ) : ℝ) := by push_cast; linarith
      have hsub : ((m + N + 2 : ℕ) : ℝ) - ((m + N + 1 : ℕ) : ℝ) = 1 := by push_cast; ring
      have h := (rpow_neg_le_diff_div hα ha hab).2
      rwa [hsub, one_mul] at h
    have htele : ∑ m ∈ Finset.range M,
        (((m + N + 1 : ℕ) : ℝ) ^ (1 - α) - ((m + N + 2 : ℕ) : ℝ) ^ (1 - α)) =
        ((N + 1 : ℕ) : ℝ) ^ (1 - α) - ((M + N + 1 : ℕ) : ℝ) ^ (1 - α) := by
      induction M with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        have : (k + 1 + N + 1 : ℕ) = k + N + 2 := by omega
        rw [this]
        ring
    calc (((N + 1 : ℕ) : ℝ) ^ (1 - α) - ((M + N + 1 : ℕ) : ℝ) ^ (1 - α)) / (α - 1)
        = (∑ m ∈ Finset.range M,
            (((m + N + 1 : ℕ) : ℝ) ^ (1 - α) - ((m + N + 2 : ℕ) : ℝ) ^ (1 - α))) / (α - 1) := by
          rw [htele]
      _ = ∑ m ∈ Finset.range M,
            (((m + N + 1 : ℕ) : ℝ) ^ (1 - α) - ((m + N + 2 : ℕ) : ℝ) ^ (1 - α)) / (α - 1) := by
          rw [Finset.sum_div]
      _ ≤ ∑ m ∈ Finset.range M, ((m + N + 1 : ℕ) : ℝ) ^ (-α) :=
          Finset.sum_le_sum fun m _ => hstep m
  have hlim_rhs : Tendsto (fun M : ℕ => ((M + N + 1 : ℕ) : ℝ) ^ (1 - α)) atTop (𝓝 0) := by
    have hnat : Tendsto (fun M : ℕ => ((M + N + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat (N + 1))
    have hrpow : Tendsto (fun x : ℝ => x ^ (-(α - 1))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by linarith)
    simpa [Function.comp_def, show -(α - 1) = 1 - α by ring] using hrpow.comp hnat
  have hlim_lhs : Tendsto
      (fun M : ℕ => (((N + 1 : ℕ) : ℝ) ^ (1 - α) - ((M + N + 1 : ℕ) : ℝ) ^ (1 - α)) / (α - 1))
      atTop (𝓝 (((N + 1 : ℕ) : ℝ) ^ (1 - α) / (α - 1))) := by
    have h1 := ((tendsto_const_nhds (x := ((N + 1 : ℕ) : ℝ) ^ (1 - α))).sub hlim_rhs).div_const
      (α - 1)
    simpa using h1
  exact le_of_tendsto_of_tendsto hlim_lhs hsum.hasSum.tendsto_sum_nat
    (Filter.Eventually.of_forall hpart)

/-! ### Example 1 (p. 5) and erratum disproof of the printed display omitting `C` -/

/-- Tail bound in **Example 1 of `0711.0721v1`** (p. 5):
if `‖a₀ n‖ ≤ C (n + 1)^{-α}` with `C > 0, α > 1`, then for `N ≥ 1`,
`∑_{n ≥ N} ‖a₀ n‖ ≤ C / ((α - 1) N^{α - 1})`. -/
public theorem example1_tail_bound {α C : ℝ} (hα : 1 < α) (hC : 0 < C)
    (a₀ : ℕ → ℂ) (hdecay : ∀ n, ‖a₀ n‖ ≤ C * ((n + 1 : ℕ) : ℝ) ^ (-α))
    {N : ℕ} (hN : 1 ≤ N) :
    ∑' n : ℕ, ‖a₀ (n + N)‖ ≤ C / ((α - 1) * (N : ℝ) ^ (α - 1)) := by
  have hsum_p : Summable (fun n : ℕ => C * ((n + N + 1 : ℕ) : ℝ) ^ (-α)) :=
    ((summable_nat_add_iff N).2 (summable_nat_add_one_rpow_neg hα)).mul_left C
  have hsum_a : Summable (fun n : ℕ => ‖a₀ (n + N)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hdecay (n + N)) hsum_p
  calc ∑' n : ℕ, ‖a₀ (n + N)‖
      ≤ ∑' n : ℕ, C * ((n + N + 1 : ℕ) : ℝ) ^ (-α) :=
        hsum_a.tsum_le_tsum (fun n => hdecay (n + N)) hsum_p
    _ = C * ∑' n : ℕ, ((n + N + 1 : ℕ) : ℝ) ^ (-α) := tsum_mul_left
    _ ≤ C * (1 / ((α - 1) * (N : ℝ) ^ (α - 1))) :=
        mul_le_mul_of_nonneg_left (pseries_tail_le hα hN) hC.le
    _ = C / ((α - 1) * (N : ℝ) ^ (α - 1)) := by ring

/-- **Example 1 of `0711.0721v1`** (p. 5, with the missing constant `C` restored):
if `‖a₀‖₁ = ‖a‖₁ = 1`, `‖a₀ n‖ ≤ C (n + 1)^{-α}`, `p > 1`, `α > 1`, `C > 0`, and `N ≥ 1`, then
`‖a₀ - a‖₁ ≤ 3 N^{(p-1)/p} ‖a₀ - a‖_p + 2 C / ((α - 1) N^{α - 1})`. -/
public theorem example1_bound {p α C : ℝ} (hp : 1 < p) (hα : 1 < α) (hC : 0 < C)
    (a₀ a : ℕ → ℂ) (hs₀ : Summable (fun n => ‖a₀ n‖)) (hsa : Summable (fun n => ‖a n‖))
    (h₀ : seqL1Norm a₀ = 1) (ha : seqL1Norm a = 1)
    (hdecay : ∀ n, ‖a₀ n‖ ≤ C * ((n + 1 : ℕ) : ℝ) ^ (-α))
    {N : ℕ} (hN : 1 ≤ N) :
    seqL1Norm (fun n => a₀ n - a n) ≤
      3 * (N : ℝ) ^ ((p - 1) / p) * seqLpNorm p (fun n => a₀ n - a n) +
        2 * C / ((α - 1) * (N : ℝ) ^ (α - 1)) := by
  have h1 := seq_theorem1 hp a₀ a N hs₀ hsa h₀ ha
  have h2 := example1_tail_bound hα hC a₀ hdecay hN
  have hmul : 2 * (C / ((α - 1) * (N : ℝ) ^ (α - 1))) =
      2 * C / ((α - 1) * (N : ℝ) ^ (α - 1)) := by ring
  linarith

/-- **Erratum witness for Example 1 of `0711.0721v1`** (p. 5): the printed display omits the
constant factor `C` in the tail term `2 / ((α - 1) N^{α - 1})`, which fails for unit `ℓ¹(ℕ)`
sequences satisfying `‖a₀ n‖ ≤ C (n + 1)^{-α}` when `C > 1`. -/
public theorem example1_printed_bound_fails :
    ∃ (p α C : ℝ) (N : ℕ) (a₀ a : ℕ → ℂ),
      1 < p ∧ 1 < α ∧ 0 < C ∧ 1 ≤ N ∧
      Summable (fun n => ‖a₀ n‖) ∧ Summable (fun n => ‖a n‖) ∧
      seqL1Norm a₀ = 1 ∧ seqL1Norm a = 1 ∧
      (∀ n, ‖a₀ n‖ ≤ C * ((n + 1 : ℕ) : ℝ) ^ (-α)) ∧
      3 * (N : ℝ) ^ ((p - 1) / p) * seqLpNorm p (fun n => a₀ n - a n) +
        2 / ((α - 1) * (N : ℝ) ^ (α - 1)) <
        seqL1Norm (fun n => a₀ n - a n) := by
  let a₀ : ℕ → ℂ := fun n => if 1 ≤ n ∧ n ≤ 100 then ((1 / 100 : ℝ) : ℂ) else 0
  let a : ℕ → ℂ := fun n => if 101 ≤ n ∧ n ≤ 200 then ((1 / 100 : ℝ) : ℂ) else 0
  refine ⟨2, 4, (101 : ℝ) ^ 4 / 100, 1, a₀, a, by norm_num, by norm_num, by positivity, le_rfl,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine summable_of_ne_finset_zero (s := Finset.Icc 1 100) ?_
    intro n hn
    simp only [Finset.mem_Icc] at hn
    simp [a₀, hn]
  · refine summable_of_ne_finset_zero (s := Finset.Icc 101 200) ?_
    intro n hn
    simp only [Finset.mem_Icc] at hn
    simp [a, hn]
  · unfold seqL1Norm
    rw [tsum_eq_sum (s := Finset.Icc 1 100)]
    · have hcongr : ∑ n ∈ Finset.Icc 1 100, ‖a₀ n‖ = ∑ _n ∈ Finset.Icc 1 100, (1 / 100 : ℝ) := by
        refine Finset.sum_congr rfl fun n hn => ?_
        simp only [Finset.mem_Icc] at hn
        simp [a₀, hn]
      rw [hcongr, Finset.sum_const, Nat.card_Icc]
      norm_num
    · intro n hn
      simp only [Finset.mem_Icc] at hn
      simp [a₀, hn]
  · unfold seqL1Norm
    rw [tsum_eq_sum (s := Finset.Icc 101 200)]
    · have hcongr : ∑ n ∈ Finset.Icc 101 200, ‖a n‖ = ∑ _n ∈ Finset.Icc 101 200, (1 / 100 : ℝ) := by
        refine Finset.sum_congr rfl fun n hn => ?_
        simp only [Finset.mem_Icc] at hn
        simp [a, hn]
      rw [hcongr, Finset.sum_const, Nat.card_Icc]
      norm_num
    · intro n hn
      simp only [Finset.mem_Icc] at hn
      simp [a, hn]
  · intro n
    by_cases h : 1 ≤ n ∧ n ≤ 100
    · have hnorm : ‖a₀ n‖ = (1 / 100 : ℝ) := by simp [a₀, h]
      rw [hnorm]
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hn1_le : ((n + 1 : ℕ) : ℝ) ≤ 101 := by exact_mod_cast (show n + 1 ≤ 101 by omega)
      have hpow : ((n + 1 : ℕ) : ℝ) ^ (4 : ℕ) ≤ (101 : ℝ) ^ (4 : ℕ) :=
        pow_le_pow_left₀ hn1_pos.le hn1_le 4
      have hrpow : ((n + 1 : ℕ) : ℝ) ^ (-(4 : ℝ)) = (((n + 1 : ℕ) : ℝ) ^ (4 : ℕ))⁻¹ := by
        rw [Real.rpow_neg hn1_pos.le]
        norm_cast
      rw [hrpow]
      have hpos4 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ (4 : ℕ) := pow_pos hn1_pos 4
      calc (1 / 100 : ℝ) = (1 / 100 : ℝ) * (((n + 1 : ℕ) : ℝ) ^ (4 : ℕ) *
            (((n + 1 : ℕ) : ℝ) ^ (4 : ℕ))⁻¹) := by
            rw [mul_inv_cancel₀ hpos4.ne', mul_one]
        _ = (((n + 1 : ℕ) : ℝ) ^ (4 : ℕ) / 100) * (((n + 1 : ℕ) : ℝ) ^ (4 : ℕ))⁻¹ := by ring
        _ ≤ ((101 : ℝ) ^ (4 : ℕ) / 100) * (((n + 1 : ℕ) : ℝ) ^ (4 : ℕ))⁻¹ := by
            gcongr
    · have hnorm : ‖a₀ n‖ = 0 := by simp [a₀, h]
      rw [hnorm]
      positivity
  · have hdiff_norm : ∀ n, ‖a₀ n - a n‖ = if 1 ≤ n ∧ n ≤ 200 then (1 / 100 : ℝ) else 0 := by
      intro n
      by_cases h1 : 1 ≤ n ∧ n ≤ 100
      · have hnot2 : ¬ (101 ≤ n ∧ n ≤ 200) := by omega
        have h12 : 1 ≤ n ∧ n ≤ 200 := by omega
        have ha₀_val : a₀ n = ((1 / 100 : ℝ) : ℂ) := by simp [a₀, h1]
        have ha_val : a n = 0 := by simp [a, hnot2]
        rw [ha₀_val, ha_val, sub_zero]
        simp [h12]
      · by_cases h2 : 101 ≤ n ∧ n ≤ 200
        · have h12 : 1 ≤ n ∧ n ≤ 200 := by omega
          have ha₀_val : a₀ n = 0 := by simp [a₀, h1]
          have ha_val : a n = ((1 / 100 : ℝ) : ℂ) := by simp [a, h2]
          rw [ha₀_val, ha_val, zero_sub, norm_neg]
          simp [h12]
        · have h12 : ¬ (1 ≤ n ∧ n ≤ 200) := by omega
          have ha₀_val : a₀ n = 0 := by simp [a₀, h1]
          have ha_val : a n = 0 := by simp [a, h2]
          rw [ha₀_val, ha_val, sub_self, norm_zero]
          simp [h12]
    have hl1 : seqL1Norm (fun n => a₀ n - a n) = 2 := by
      unfold seqL1Norm
      simp_rw [hdiff_norm]
      rw [tsum_eq_sum (s := Finset.Icc 1 200)]
      · have hc : ∑ n ∈ Finset.Icc 1 200, (if 1 ≤ n ∧ n ≤ 200 then (1 / 100 : ℝ) else 0) =
            ∑ _n ∈ Finset.Icc 1 200, (1 / 100 : ℝ) :=
          Finset.sum_congr rfl fun n hn => by simp [Finset.mem_Icc.mp hn]
        rw [hc, Finset.sum_const, Nat.card_Icc]
        norm_num
      · intro n hn
        have hnot : ¬ (1 ≤ n ∧ n ≤ 200) := by simpa [Finset.mem_Icc] using hn
        simp [hnot]
    have hl2_sq : (∑' n : ℕ, ‖a₀ n - a n‖ ^ (2 : ℝ)) = 1 / 50 := by
      simp_rw [hdiff_norm]
      rw [tsum_eq_sum (s := Finset.Icc 1 200)]
      · have hc : ∑ n ∈ Finset.Icc 1 200,
            (if 1 ≤ n ∧ n ≤ 200 then (1 / 100 : ℝ) else 0) ^ (2 : ℝ) =
            ∑ _n ∈ Finset.Icc 1 200, (1 / 10000 : ℝ) := by
          refine Finset.sum_congr rfl fun n hn => ?_
          simp [Finset.mem_Icc.mp hn]
          norm_num
        rw [hc, Finset.sum_const, Nat.card_Icc]
        norm_num
      · intro n hn
        have hnot : ¬ (1 ≤ n ∧ n ≤ 200) := by simpa [Finset.mem_Icc] using hn
        simp [hnot]
    have hl2_lt : seqLpNorm 2 (fun n => a₀ n - a n) < 1 / 5 := by
      unfold seqLpNorm
      rw [hl2_sq]
      have h1 : ((1 / 50 : ℝ) ^ (1 / 2 : ℝ)) < ((1 / 25 : ℝ) ^ (1 / 2 : ℝ)) :=
        Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
      have h2 : ((1 / 25 : ℝ) ^ (1 / 2 : ℝ)) = 1 / 5 := by
        rw [← Real.sqrt_eq_rpow]
        have hsq : (1 / 25 : ℝ) = (1 / 5 : ℝ) ^ 2 := by norm_num
        rw [hsq, Real.sqrt_sq (by norm_num)]
      linarith
    rw [hl1]
    have hsimp : 3 * ((1 : ℕ) : ℝ) ^ ((2 - 1) / (2 : ℝ)) * seqLpNorm 2 (fun n => a₀ n - a n) +
        2 / ((4 - 1) * ((1 : ℕ) : ℝ) ^ (4 - 1 : ℝ)) =
        3 * seqLpNorm 2 (fun n => a₀ n - a n) + 2 / 3 := by
      norm_num
    rw [hsimp]
    linarith

/-! ### Example 2, Eqs. (2)–(3) (p. 5): Exponential / Gibbs tail decay -/

/-- **Example 2, Eq. (3) of `0711.0721v1`** (p. 5):
if `‖a₀ n‖ ≤ C e^{-βn}` with `β > 0`, then
`∑_{n ≥ N} ‖a₀ n‖ ≤ C e^{-βN} / (1 - e^{-β})`. -/
public theorem example2_tail_bound {β C : ℝ} (hβ : 0 < β)
    (a₀ : ℕ → ℂ) (hdecay : ∀ n, ‖a₀ n‖ ≤ C * Real.exp (-β * (n : ℝ))) (N : ℕ) :
    ∑' n : ℕ, ‖a₀ (n + N)‖ ≤ C * Real.exp (-β * (N : ℝ)) / (1 - Real.exp (-β)) := by
  have hr_nonneg : 0 ≤ Real.exp (-β) := (Real.exp_pos _).le
  have hr_lt : Real.exp (-β) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom : Summable (fun n : ℕ => (Real.exp (-β)) ^ n) :=
    summable_geometric_of_lt_one hr_nonneg hr_lt
  have hterm : ∀ n : ℕ, C * Real.exp (-β * ((n + N : ℕ) : ℝ)) =
      (C * Real.exp (-β * (N : ℝ))) * (Real.exp (-β)) ^ n := by
    intro n
    rw [← Real.exp_nat_mul]
    push_cast
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hsum_exp : Summable (fun n : ℕ => C * Real.exp (-β * ((n + N : ℕ) : ℝ))) := by
    simp_rw [hterm]
    exact hgeom.mul_left _
  have hsum_a : Summable (fun n : ℕ => ‖a₀ (n + N)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hdecay (n + N)) hsum_exp
  calc ∑' n : ℕ, ‖a₀ (n + N)‖
      ≤ ∑' n : ℕ, C * Real.exp (-β * ((n + N : ℕ) : ℝ)) :=
        hsum_a.tsum_le_tsum (fun n => hdecay (n + N)) hsum_exp
    _ = ∑' n : ℕ, (C * Real.exp (-β * (N : ℝ))) * (Real.exp (-β)) ^ n := by
        simp_rw [hterm]
    _ = (C * Real.exp (-β * (N : ℝ))) * ∑' n : ℕ, (Real.exp (-β)) ^ n := tsum_mul_left
    _ = (C * Real.exp (-β * (N : ℝ))) * (1 - Real.exp (-β))⁻¹ := by
        rw [tsum_geometric_of_lt_one hr_nonneg hr_lt]
    _ = C * Real.exp (-β * (N : ℝ)) / (1 - Real.exp (-β)) := by rw [div_eq_mul_inv]

/-- **Example 2, Eq. (2) of `0711.0721v1`** (p. 5):
under exponential eigenvalue decay `‖a₀ n‖ ≤ C e^{-βn}`,
`‖a₀ - a‖₁ ≤ 3 N^{(p-1)/p} ‖a₀ - a‖_p + 2 C e^{-βN} / (1 - e^{-β})`. -/
public theorem example2_bound {p β C : ℝ} (hp : 1 < p) (hβ : 0 < β)
    (a₀ a : ℕ → ℂ) (hs₀ : Summable (fun n => ‖a₀ n‖)) (hsa : Summable (fun n => ‖a n‖))
    (h₀ : seqL1Norm a₀ = 1) (ha : seqL1Norm a = 1)
    (hdecay : ∀ n, ‖a₀ n‖ ≤ C * Real.exp (-β * (n : ℝ))) (N : ℕ) :
    seqL1Norm (fun n => a₀ n - a n) ≤
      3 * (N : ℝ) ^ ((p - 1) / p) * seqLpNorm p (fun n => a₀ n - a n) +
        2 * C * Real.exp (-β * (N : ℝ)) / (1 - Real.exp (-β)) := by
  have h1 := seq_theorem1 hp a₀ a N hs₀ hsa h₀ ha
  have h2 := example2_tail_bound hβ a₀ hdecay N
  have hmul : 2 * (C * Real.exp (-β * (N : ℝ)) / (1 - Real.exp (-β))) =
      2 * C * Real.exp (-β * (N : ℝ)) / (1 - Real.exp (-β)) := by ring
  linarith

/-- Normalization of the Gibbs state `a₀ n = (1 - e^{-β}) e^{-βn}` (Example 2, p. 5). -/
public theorem gibbs_seq_l1Norm_eq_one {β : ℝ} (hβ : 0 < β) :
    seqL1Norm (fun n : ℕ => (((1 - Real.exp (-β)) * Real.exp (-β * (n : ℝ)) : ℝ) : ℂ)) = 1 := by
  have hr_nonneg : 0 ≤ Real.exp (-β) := (Real.exp_pos _).le
  have hr_lt : Real.exp (-β) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1sub : 0 < 1 - Real.exp (-β) := sub_pos.mpr hr_lt
  unfold seqL1Norm
  have hterm : ∀ n : ℕ, ‖(((1 - Real.exp (-β)) * Real.exp (-β * (n : ℝ)) : ℝ) : ℂ)‖ =
      (1 - Real.exp (-β)) * (Real.exp (-β)) ^ n := by
    intro n
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), ← Real.exp_nat_mul]
    congr 2
    ring
  simp_rw [hterm]
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr_nonneg hr_lt, mul_inv_cancel₀ h1sub.ne']

/-! ### Corollary 2, Eq. (4) (p. 6) and finite-rank characterization -/

private lemma tailCutoff_set_nonempty (a₀ : ℕ → ℂ) {ε : ℝ} (hε : 0 < ε) :
    {N : ℕ | ∑' n, ‖a₀ (n + N)‖ < ε}.Nonempty := by
  have ht : Tendsto (fun N => ∑' n, ‖a₀ (n + N)‖) atTop (𝓝 0) :=
    tendsto_sum_nat_add (fun n => ‖a₀ n‖)
  exact (ht.eventually (Iio_mem_nhds hε)).exists

public theorem tailCutoff_tail_lt (a₀ : ℕ → ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∑' n, ‖a₀ (n + tailCutoff a₀ ε)‖ < ε :=
  Nat.sInf_mem (tailCutoff_set_nonempty a₀ hε)

public theorem tailCutoff_le_of_lt {a₀ : ℕ → ℂ} {ε : ℝ} {N : ℕ}
    (h : ∑' n, ‖a₀ (n + N)‖ < ε) : tailCutoff a₀ ε ≤ N :=
  Nat.sInf_le h

public theorem le_tailCutoff_of_ge {a₀ : ℕ → ℂ} {ε : ℝ} (hε : 0 < ε) {M : ℕ}
    (h : ∀ N < M, ε ≤ ∑' n, ‖a₀ (n + N)‖) : M ≤ tailCutoff a₀ ε := by
  by_contra hlt
  push Not at hlt
  exact not_lt_of_ge (h (tailCutoff a₀ ε) hlt) (tailCutoff_tail_lt a₀ hε)

/-- **Corollary 2 of `0711.0721v1`, Eq. (4)** (p. 6):
for `1 < p`, `q = p / (p - 1)`, and unit `ℓ¹(ℕ)` sequences `a₀, a` with `‖a₀ - a‖_p > 0`,
`‖a₀ - a‖₁ ≤ (3 N_{A₀}(‖a₀ - a‖_p)^{1/q} + 2) ‖a₀ - a‖_p`. -/
public theorem seq_corollary2 {p : ℝ} (hp : 1 < p)
    (a₀ a : ℕ → ℂ)
    (hs₀ : Summable (fun n => ‖a₀ n‖)) (hsa : Summable (fun n => ‖a n‖))
    (h₀ : seqL1Norm a₀ = 1) (ha : seqL1Norm a = 1)
    (hne : 0 < seqLpNorm p (fun n => a₀ n - a n)) :
    let q : ℝ := p / (p - 1)
    seqL1Norm (fun n => a₀ n - a n) ≤
      (3 * (tailCutoff a₀ (seqLpNorm p (fun n => a₀ n - a n)) : ℝ) ^ (1 / q) + 2) *
        seqLpNorm p (fun n => a₀ n - a n) := by
  intro q
  set ε : ℝ := seqLpNorm p (fun n => a₀ n - a n)
  have h1q : 1 / q = (p - 1) / p := by
    dsimp only [q]
    field_simp
  have hthm := seq_theorem1 hp a₀ a (tailCutoff a₀ ε) hs₀ hsa h₀ ha
  have htail := tailCutoff_tail_lt a₀ hne
  rw [h1q]
  nlinarith

/-- Remark after Corollary 2 (p. 6): `N_{A₀}(ε)` stays bounded as `ε → 0⁺` if and only if
`a₀` has finite support (finite rank). -/
public theorem tailCutoff_bdd_iff_eventually_zero (a₀ : ℕ → ℂ) (hs₀ : Summable (fun n => ‖a₀ n‖)) :
    (∃ M : ℕ, ∀ ε : ℝ, 0 < ε → tailCutoff a₀ ε ≤ M) ↔
      (∃ M : ℕ, ∀ n ≥ M, a₀ n = 0) := by
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨M, fun n hn => ?_⟩
    by_contra hne
    have hpos : 0 < ‖a₀ n‖ := norm_pos_iff.mpr hne
    have hcut := hM ‖a₀ n‖ hpos
    have hlt := tailCutoff_tail_lt a₀ hpos
    have hk : n = (n - tailCutoff a₀ ‖a₀ n‖) + tailCutoff a₀ ‖a₀ n‖ := by omega
    have hle : ‖a₀ n‖ ≤ ∑' m, ‖a₀ (m + tailCutoff a₀ ‖a₀ n‖)‖ := by
      have hs_shift : Summable (fun m => ‖a₀ (m + tailCutoff a₀ ‖a₀ n‖)‖) :=
        (summable_nat_add_iff (tailCutoff a₀ ‖a₀ n‖)).2 hs₀
      have hmem := hs_shift.le_tsum (n - tailCutoff a₀ ‖a₀ n‖) (fun _ _ => norm_nonneg _)
      simpa [← hk] using hmem
    linarith
  · rintro ⟨M, hM⟩
    refine ⟨M, fun ε hε => tailCutoff_le_of_lt ?_⟩
    have hzero : (fun n => ‖a₀ (n + M)‖) = fun _ => (0 : ℝ) := by
      ext n
      simp [hM (n + M) (Nat.le_add_left M n)]
    simpa [hzero] using hε

/-! ### Example 3 (pp. 6–7): Divergence of Corollary 2's RHS for `1 < α < 2 - 1/p` -/

/-- Cutoff lower bound in **Example 3 of `0711.0721v1`** (pp. 6–7):
if `‖a₀ n‖ = C (n + 1)^{-α}` with `C > 0, α > 1`, then for every `0 < ε`,
`(C / (ε (α - 1)))^{1/(α - 1)} - 1 ≤ N_{A₀}(ε)`. -/
public theorem example3_tailCutoff_lower_bound {α C : ℝ} (hα : 1 < α) (hC : 0 < C)
    (a₀ : ℕ → ℂ) (heq : ∀ n, ‖a₀ n‖ = C * ((n + 1 : ℕ) : ℝ) ^ (-α))
    {ε : ℝ} (hε : 0 < ε) :
    (C / (ε * (α - 1))) ^ (1 / (α - 1)) - 1 ≤ (tailCutoff a₀ ε : ℝ) := by
  have hα1 : 0 < α - 1 := by linarith
  have htail_ge : ∀ N : ℕ, C * (((N + 1 : ℕ) : ℝ) ^ (1 - α) / (α - 1)) ≤ ∑' n, ‖a₀ (n + N)‖ := by
    intro N
    simp_rw [heq]
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (pseries_tail_ge hα N) hC.le
  set N := tailCutoff a₀ ε
  have hlt : ∑' n, ‖a₀ (n + N)‖ < ε := tailCutoff_tail_lt a₀ hε
  have hbound : C * (((N + 1 : ℕ) : ℝ) ^ (1 - α) / (α - 1)) < ε :=
    lt_of_le_of_lt (htail_ge N) hlt
  have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
  have hinv : C / (ε * (α - 1)) < ((N + 1 : ℕ) : ℝ) ^ (α - 1) := by
    have hpow_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) ^ (α - 1) := Real.rpow_pos_of_pos hN1_pos _
    have hneg : ((N + 1 : ℕ) : ℝ) ^ (1 - α) = (((N + 1 : ℕ) : ℝ) ^ (α - 1))⁻¹ := by
      rw [← Real.rpow_neg hN1_pos.le]
      congr 1; ring
    rw [hneg] at hbound
    rw [div_lt_iff₀ (by positivity)]
    have h1 : C < ε * ((α - 1) * ((N + 1 : ℕ) : ℝ) ^ (α - 1)) := by
      have hmul := mul_lt_mul_of_pos_right hbound (mul_pos hα1 hpow_pos)
      have hlhs : C * ((((N + 1 : ℕ) : ℝ) ^ (α - 1))⁻¹ / (α - 1)) *
          ((α - 1) * ((N + 1 : ℕ) : ℝ) ^ (α - 1)) = C := by
        field_simp [hα1.ne', hpow_pos.ne']
      linarith
    linarith
  have hbase_pos : 0 < C / (ε * (α - 1)) := by positivity
  have hrpow : (C / (ε * (α - 1))) ^ (1 / (α - 1)) <
      (((N + 1 : ℕ) : ℝ) ^ (α - 1)) ^ (1 / (α - 1)) :=
    Real.rpow_lt_rpow hbase_pos.le hinv (by positivity)
  have hcancel : (((N + 1 : ℕ) : ℝ) ^ (α - 1)) ^ (1 / (α - 1)) = (N : ℝ) + 1 := by
    rw [← Real.rpow_mul hN1_pos.le, mul_one_div_cancel hα1.ne', Real.rpow_one]
    push_cast; ring
  rw [hcancel] at hrpow
  linarith

/-- **Example 3 of `0711.0721v1`** (pp. 6–7):
when `1 < α < 2 - 1 / p` and `‖a₀ n‖ = C (n + 1)^{-α}`, for any positive sequence `ε_m → 0`
(in particular `ε_m = ‖a₀ - a_m‖_p`), the Corollary 2 upper bound diverges to `+∞`. -/
public theorem example3_corollary2_rhs_tendsto_atTop {p α C : ℝ}
    (hp : 1 < p) (hα : 1 < α) (hα_lt : α < 2 - 1 / p) (hC : 0 < C)
    (a₀ : ℕ → ℂ) (heq : ∀ n, ‖a₀ n‖ = C * ((n + 1 : ℕ) : ℝ) ^ (-α))
    (ε : ℕ → ℝ) (hε_pos : ∀ m, 0 < ε m) (hε_lim : Tendsto ε atTop (𝓝 0)) :
    let q : ℝ := p / (p - 1)
    Tendsto (fun m => (3 * (tailCutoff a₀ (ε m) : ℝ) ^ (1 / q) + 2) * ε m) atTop atTop := by
  intro q
  have hp0 : (0 : ℝ) < p := by linarith
  have hα1 : (0 : ℝ) < α - 1 := by linarith
  have h1q : 1 / q = (p - 1) / p := by dsimp only [q]; field_simp
  have h1q_pos : 0 < (p - 1) / p := by positivity
  set γ : ℝ := (p - 1) / (p * (α - 1)) - 1
  have hγ_pos : 0 < γ := by
    dsimp only [γ]
    have hlt : α - 1 < (p - 1) / p := by
      have : 1 - 1 / p = (p - 1) / p := by field_simp
      linarith
    rw [sub_pos, lt_div_iff₀ (mul_pos hp0 hα1)]
    have hlt' := (lt_div_iff₀ hp0).mp hlt
    nlinarith
  have hinv_atTop : Tendsto (fun m => (ε m)⁻¹) atTop atTop :=
    Filter.Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      _ hε_lim (Filter.Eventually.of_forall hε_pos))
  set K : ℝ := ((1 / 2 : ℝ) * (C / (α - 1)) ^ (1 / (α - 1))) ^ ((p - 1) / p)
  have hK_pos : 0 < K := Real.rpow_pos_of_pos (by positivity) _
  have hlower_lim : Tendsto (fun m => 3 * K * ((ε m)⁻¹) ^ γ) atTop atTop := by
    have hpow := (tendsto_rpow_atTop hγ_pos).comp hinv_atTop
    simpa [Function.comp_def] using hpow.const_mul_atTop (show 0 < 3 * K by positivity)
  refine tendsto_atTop_mono' atTop ?_ hlower_lim
  have hev2 : ∀ᶠ m in atTop, ε m < C / (2 ^ (α - 1) * (α - 1)) :=
    hε_lim.eventually (Iio_mem_nhds (by positivity))
  filter_upwards [hev2] with m hm2
  have hN_ge := example3_tailCutoff_lower_bound hα hC a₀ heq (hε_pos m)
  have hX_ge2 : (2 : ℝ) ≤ (C / (ε m * (α - 1))) ^ (1 / (α - 1)) := by
    have h1 : (2 : ℝ) ^ (α - 1) ≤ C / (ε m * (α - 1)) := by
      rw [le_div_iff₀ (mul_pos (hε_pos m) hα1)]
      have h2 := (lt_div_iff₀ (mul_pos (Real.rpow_pos_of_pos two_pos (α - 1)) hα1)).mp hm2
      linarith
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg zero_le_two _) h1 (by positivity : 0 ≤ 1 / (α - 1))
    rw [← Real.rpow_mul zero_le_two, mul_one_div_cancel hα1.ne', Real.rpow_one] at h2
    exact h2
  have hhalf : (1 / 2 : ℝ) * (C / (ε m * (α - 1))) ^ (1 / (α - 1)) ≤ (tailCutoff a₀ (ε m) : ℝ) := by
    linarith
  have hC_div_nn : 0 ≤ C / (α - 1) := div_nonneg hC.le hα1.le
  have hinv_nn : 0 ≤ (ε m)⁻¹ := inv_nonneg.mpr (hε_pos m).le
  have hsplit : (1 / 2 : ℝ) * (C / (ε m * (α - 1))) ^ (1 / (α - 1)) =
      ((1 / 2 : ℝ) * (C / (α - 1)) ^ (1 / (α - 1))) * ((ε m)⁻¹) ^ (1 / (α - 1)) := by
    have hdiv : C / (ε m * (α - 1)) = (C / (α - 1)) * (ε m)⁻¹ := by
      field_simp [(hε_pos m).ne', hα1.ne']
    rw [hdiv, Real.mul_rpow hC_div_nn hinv_nn]
    ring
  rw [hsplit] at hhalf
  have hfac1_nn : 0 ≤ (1 / 2 : ℝ) * (C / (α - 1)) ^ (1 / (α - 1)) :=
    mul_nonneg (by norm_num) (Real.rpow_nonneg hC_div_nn _)
  have hfac2_nn : 0 ≤ ((ε m)⁻¹) ^ (1 / (α - 1)) := Real.rpow_nonneg hinv_nn _
  have hpow_le : (((1 / 2 : ℝ) * (C / (α - 1)) ^ (1 / (α - 1))) *
      ((ε m)⁻¹) ^ (1 / (α - 1))) ^ ((p - 1) / p) ≤
      (tailCutoff a₀ (ε m) : ℝ) ^ (1 / q) := by
    rw [h1q]
    exact Real.rpow_le_rpow (mul_nonneg hfac1_nn hfac2_nn) hhalf h1q_pos.le
  have hpow_simp : (((1 / 2 : ℝ) * (C / (α - 1)) ^ (1 / (α - 1))) *
      ((ε m)⁻¹) ^ (1 / (α - 1))) ^ ((p - 1) / p) =
      K * ((ε m)⁻¹) ^ ((p - 1) / (p * (α - 1))) := by
    rw [Real.mul_rpow hfac1_nn hfac2_nn, ← Real.rpow_mul hinv_nn]
    congr 2
    field_simp [hp0.ne', hα1.ne']
  rw [hpow_simp] at hpow_le
  have hmul_ε : ((ε m)⁻¹) ^ ((p - 1) / (p * (α - 1))) * ε m = ((ε m)⁻¹) ^ γ := by
    have hε_eq : ε m = ((ε m)⁻¹) ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one, inv_inv]
    nth_rw 2 [hε_eq]
    rw [← Real.rpow_add (inv_pos.mpr (hε_pos m))]
    rfl
  have h3_le : 3 * K * ((ε m)⁻¹) ^ γ ≤
      3 * (tailCutoff a₀ (ε m) : ℝ) ^ (1 / q) * ε m := by
    calc 3 * K * ((ε m)⁻¹) ^ γ
        = 3 * (K * ((ε m)⁻¹) ^ ((p - 1) / (p * (α - 1)))) * ε m := by
            rw [← hmul_ε]; ring
      _ ≤ 3 * (tailCutoff a₀ (ε m) : ℝ) ^ (1 / q) * ε m := by
            have := mul_le_mul_of_nonneg_left hpow_le (show (0 : ℝ) ≤ 3 by norm_num)
            exact mul_le_mul_of_nonneg_right this (hε_pos m).le
  have h2ε : 0 ≤ 2 * ε m := by linarith [hε_pos m]
  linarith

/-! ### Example 4 (p. 7): Convergence of Corollary 2's RHS under exponential tail decay -/

/-- Cutoff upper bound in **Example 4 of `0711.0721v1`** (p. 7):
if `‖a₀ n‖ ≤ C e^{-βn}` with `β > 0, C > 0`, then for every `0 < ε` with
`ε ≤ C / (1 - e^{-β})` (in particular every `0 < ε < 1` whenever `C ≥ 1 - e^{-β}`),
`N_{A₀}(ε) ≤ (1 / β) ln (C / (ε (1 - e^{-β}))) + 1`. -/
public theorem example4_tailCutoff_upper_bound {β C : ℝ} (hβ : 0 < β) (hC : 0 < C)
    (a₀ : ℕ → ℂ) (hdecay : ∀ n, ‖a₀ n‖ ≤ C * Real.exp (-β * (n : ℝ)))
    {ε : ℝ} (hε : 0 < ε) (hε_le : ε ≤ C / (1 - Real.exp (-β))) :
    (tailCutoff a₀ ε : ℝ) ≤ (1 / β) * Real.log (C / (ε * (1 - Real.exp (-β)))) + 1 := by
  have hr_lt : Real.exp (-β) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1sub : 0 < 1 - Real.exp (-β) := sub_pos.mpr hr_lt
  set L : ℝ := (1 / β) * Real.log (C / (ε * (1 - Real.exp (-β))))
  have hratio_ge : 1 ≤ C / (ε * (1 - Real.exp (-β))) := by
    rw [one_le_div (mul_pos hε h1sub)]
    exact (le_div_iff₀ h1sub).mp hε_le
  have hL_nn : 0 ≤ L := mul_nonneg (by positivity) (Real.log_nonneg hratio_ge)
  set N : ℕ := Nat.floor L + 1
  have hL_lt_N : L < (N : ℝ) := by
    dsimp only [N]
    push_cast
    exact Nat.lt_floor_add_one L
  have hN_le : (N : ℝ) ≤ L + 1 := by
    dsimp only [N]
    push_cast
    linarith [Nat.floor_le hL_nn]
  have htail_lt : ∑' n, ‖a₀ (n + N)‖ < ε := by
    have h1 := example2_tail_bound hβ a₀ hdecay N
    have hβN : Real.log (C / (ε * (1 - Real.exp (-β)))) < β * (N : ℝ) := by
      have hmul := mul_lt_mul_of_pos_left hL_lt_N hβ
      have hlhs : β * L = Real.log (C / (ε * (1 - Real.exp (-β)))) := by
        dsimp only [L]; field_simp [hβ.ne']
      linarith
    have hexp_lt : Real.exp (-β * (N : ℝ)) < (ε * (1 - Real.exp (-β))) / C := by
      have hneg : -β * (N : ℝ) < Real.log ((ε * (1 - Real.exp (-β))) / C) := by
        have hlog_inv : Real.log ((ε * (1 - Real.exp (-β))) / C) =
            -Real.log (C / (ε * (1 - Real.exp (-β)))) := by
          rw [← Real.log_inv, inv_div]
        linarith
      calc Real.exp (-β * (N : ℝ))
          < Real.exp (Real.log ((ε * (1 - Real.exp (-β))) / C)) := Real.exp_lt_exp.mpr hneg
        _ = (ε * (1 - Real.exp (-β))) / C := Real.exp_log (by positivity)
    have h2 : C * Real.exp (-β * (N : ℝ)) / (1 - Real.exp (-β)) < ε := by
      rw [div_lt_iff₀ h1sub]
      have hmul := mul_lt_mul_of_pos_left hexp_lt hC
      have hrhs : C * ((ε * (1 - Real.exp (-β))) / C) = ε * (1 - Real.exp (-β)) := by
        field_simp [hC.ne']
      linarith
    exact lt_of_le_of_lt h1 h2
  have hcut_le : (tailCutoff a₀ ε : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast tailCutoff_le_of_lt htail_lt
  linarith

/-- **Example 4 of `0711.0721v1`** (p. 7):
under exponential eigenvalue decay `‖a₀ n‖ ≤ C e^{-βn}`, for every `p > 1` and every positive
sequence `ε_m → 0` (in particular `ε_m = ‖a₀ - a_m‖_p`), the Corollary 2 upper bound converges
to `0`. -/
public theorem example4_corollary2_rhs_tendsto_zero {p β C : ℝ}
    (hp : 1 < p) (hβ : 0 < β) (hC : 0 < C)
    (a₀ : ℕ → ℂ) (hdecay : ∀ n, ‖a₀ n‖ ≤ C * Real.exp (-β * (n : ℝ)))
    (ε : ℕ → ℝ) (hε_pos : ∀ m, 0 < ε m) (hε_lim : Tendsto ε atTop (𝓝 0)) :
    let q : ℝ := p / (p - 1)
    Tendsto (fun m => (3 * (tailCutoff a₀ (ε m) : ℝ) ^ (1 / q) + 2) * ε m) atTop (𝓝 0) := by
  intro q
  have hp0 : (0 : ℝ) < p := by linarith
  have hp1 : (0 : ℝ) < p - 1 := by linarith
  have h1q : 1 / q = (p - 1) / p := by dsimp only [q]; field_simp
  have h1q_pos : 0 < (p - 1) / p := by positivity
  have h1q_lt1 : (p - 1) / p < 1 := by
    rw [div_lt_one hp0]; linarith
  have hr_lt : Real.exp (-β) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1sub : 0 < 1 - Real.exp (-β) := sub_pos.mpr hr_lt
  set M : ℝ := C / (1 - Real.exp (-β))
  have hM_pos : 0 < M := by positivity
  have hinv_atTop : Tendsto (fun m => M / ε m) atTop atTop := by
    have h1 : Tendsto (fun m => (ε m)⁻¹) atTop atTop :=
      Filter.Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
        _ hε_lim (Filter.Eventually.of_forall hε_pos))
    simpa [div_eq_mul_inv] using h1.const_mul_atTop hM_pos
  -- Using `log x = o(x)` as `x → ∞`, for large `m`, `(1/β) log(M/ε_m) + 1 ≤ (M/ε_m)`,
  -- hence `((1/β) log(M/ε_m) + 1)^{(p-1)/p} * ε_m ≤ M^{(p-1)/p} * (ε_m)^{1/p} → 0`!
  have hlog_div : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    have ho := isLittleO_log_rpow_atTop zero_lt_one
    simpa [Real.rpow_one] using ho.tendsto_div_nhds_zero
  have hlog_le_x : ∀ᶠ x : ℝ in atTop, (1 / β) * Real.log x + 1 ≤ x := by
    have hsmall : ∀ᶠ x : ℝ in atTop, Real.log x / x < β / 2 :=
      hlog_div.eventually (Iio_mem_nhds (by positivity))
    filter_upwards [hsmall, Filter.eventually_ge_atTop (2 : ℝ)] with x hx1 hx2
    have hx_pos : 0 < x := by linarith
    have hlog_lt : Real.log x < (β / 2) * x := (div_lt_iff₀ hx_pos).mp hx1
    have hterm : (1 / β) * Real.log x < x / 2 := by
      have := mul_lt_mul_of_pos_left hlog_lt (show 0 < 1 / β by positivity)
      have hrhs : (1 / β) * ((β / 2) * x) = x / 2 := by field_simp [hβ.ne']
      linarith
    linarith
  have hev_bound : ∀ᶠ m in atTop,
      (3 * (tailCutoff a₀ (ε m) : ℝ) ^ (1 / q) + 2) * ε m ≤
        3 * M ^ ((p - 1) / p) * (ε m) ^ (1 / p) + 2 * ε m := by
    have hev_eps : ∀ᶠ m in atTop, ε m ≤ M :=
      hε_lim.eventually (Iic_mem_nhds hM_pos)
    have hev_log : ∀ᶠ m in atTop, (1 / β) * Real.log (M / ε m) + 1 ≤ M / ε m :=
      hinv_atTop.eventually hlog_le_x
    filter_upwards [hev_eps, hev_log] with m hm1 hm2
    have hcut := example4_tailCutoff_upper_bound hβ hC a₀ hdecay (hε_pos m) hm1
    have hratio : C / (ε m * (1 - Real.exp (-β))) = M / ε m := by
      dsimp only [M]; field_simp [(hε_pos m).ne', h1sub.ne']
    rw [hratio] at hcut
    have hcut_le : (tailCutoff a₀ (ε m) : ℝ) ≤ M / ε m := le_trans hcut hm2
    have hpow_le : (tailCutoff a₀ (ε m) : ℝ) ^ (1 / q) ≤ (M / ε m) ^ ((p - 1) / p) := by
      rw [h1q]
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) hcut_le h1q_pos.le
    have hpow_mul : (M / ε m) ^ ((p - 1) / p) * ε m = M ^ ((p - 1) / p) * (ε m) ^ (1 / p) := by
      rw [Real.div_rpow hM_pos.le (hε_pos m).le]
      have hε_split : ε m = (ε m) ^ ((p - 1) / p) * (ε m) ^ (1 / p) := by
        rw [← Real.rpow_add (hε_pos m)]
        have hexp : (p - 1) / p + 1 / p = 1 := by field_simp [hp0.ne']; ring
        rw [hexp, Real.rpow_one]
      have hne : (ε m) ^ ((p - 1) / p) ≠ 0 := (Real.rpow_pos_of_pos (hε_pos m) _).ne'
      calc M ^ ((p - 1) / p) / (ε m) ^ ((p - 1) / p) * ε m
          = M ^ ((p - 1) / p) / (ε m) ^ ((p - 1) / p) *
              ((ε m) ^ ((p - 1) / p) * (ε m) ^ (1 / p)) := by rw [← hε_split]
        _ = M ^ ((p - 1) / p) * (ε m) ^ (1 / p) := by field_simp [hne]
    have h3 : 3 * (tailCutoff a₀ (ε m) : ℝ) ^ (1 / q) * ε m ≤
        3 * M ^ ((p - 1) / p) * (ε m) ^ (1 / p) := by
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow_le (show (0 : ℝ) ≤ 3 by norm_num)) (hε_pos m).le
      calc 3 * (tailCutoff a₀ (ε m) : ℝ) ^ (1 / q) * ε m
          ≤ 3 * (M / ε m) ^ ((p - 1) / p) * ε m := hmul
        _ = 3 * ((M / ε m) ^ ((p - 1) / p) * ε m) := by ring
        _ = 3 * M ^ ((p - 1) / p) * (ε m) ^ (1 / p) := by rw [hpow_mul]; ring
    linarith
  have hupper_lim : Tendsto
      (fun m => 3 * M ^ ((p - 1) / p) * (ε m) ^ (1 / p) + 2 * ε m) atTop (𝓝 0) := by
    have hpow_lim : Tendsto (fun m => (ε m) ^ (1 / p)) atTop (𝓝 0) := by
      have hcont : ContinuousAt (fun x : ℝ => x ^ (1 / p)) 0 :=
        Real.continuousAt_rpow_const 0 (1 / p) (Or.inr (by positivity))
      have h0 : (0 : ℝ) ^ (1 / p) = 0 := Real.zero_rpow (by positivity)
      have hc := hcont.tendsto.comp hε_lim
      rw [h0] at hc
      exact hc
    have h1 := hpow_lim.const_mul (3 * M ^ ((p - 1) / p))
    have h2 := hε_lim.const_mul 2
    simpa using h1.add h2
  exact squeeze_zero'
    (Filter.Eventually.of_forall fun m =>
      mul_nonneg (by positivity) (hε_pos m).le)
    hev_bound hupper_lim

end CountableInfiniteDim

end QatlibQuantumMeasurement.Papers.SchattenConv07

end