module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

open scoped BigOperators ComplexOrder Matrix

namespace QatlibQuantumMeasurement.Papers.TMatForm14

@[expose] public section

/-! ## The general T-matrix and the density-matrix construction -/

/-- The general `2 × 2` T-matrix `T = !![a, c; d, b]` of Eq. (3). -/
public def Tmat (a b c d : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![a, c; d, b]

/-- The normalized density matrix `ρ = T†T / Tr(T†T)` of Eq. (2), written as
`(Tr(T†T))⁻¹ • T†T`. -/
public noncomputable def normalized {n : Type*} [Fintype n]
    (T : Matrix n n ℂ) : Matrix n n ℂ :=
  ((Tᴴ * T).trace)⁻¹ • (Tᴴ * T)

/-- For every complex matrix `T`, the Gram matrix `T†T` is Hermitian; this is the
Hermiticity assertion following Eq. (4). -/
public theorem isHermitian_conjTranspose_mul_self {n : Type*} [Fintype n]
    (T : Matrix n n ℂ) : (Tᴴ * T).IsHermitian := by
  simp [Matrix.IsHermitian, Matrix.conjTranspose_mul]

/-- For every complex matrix `T`, the Gram matrix `T†T` is positive semidefinite;
this is the positivity assertion used in Eq. (4). -/
public theorem posSemidef_conjTranspose_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    (T : Matrix n n ℂ) : (Tᴴ * T).PosSemidef :=
  Matrix.posSemidef_conjTranspose_mul_self T

/-- The trace identity `Tr(T†T) = ∑ᵢ ∑ⱼ star(Tⱼᵢ) Tⱼᵢ`, the entrywise form of
`∑ᵢⱼ |Tᵢⱼ|²` in Eq. (4). -/
public theorem trace_conjTranspose_mul_self_eq_sum {n : Type*} [Fintype n]
    (T : Matrix n n ℂ) :
    (Tᴴ * T).trace = ∑ i, ∑ j, star (T j i) * T j i := by
  simp [Matrix.trace, Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- The trace of Eq. (4) expressed as the sum of the squared moduli:
`Tr(T†T) = ∑ᵢ ∑ⱼ (|Tᵢⱼ|² : ℂ)`. -/
public theorem trace_conjTranspose_mul_self_eq_sum_normSq {n : Type*} [Fintype n]
    (T : Matrix n n ℂ) :
    (Tᴴ * T).trace = ∑ i, ∑ j, (Complex.normSq (T i j) : ℂ) := by
  rw [trace_conjTranspose_mul_self_eq_sum, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact (Complex.normSq_eq_conj_mul_self (z := T i j)).symm

/-- The trace `Tr(T†T)` of Eq. (4) is nonnegative, being the sum of the
nonnegative terms `|Tᵢⱼ|²`. -/
public theorem trace_conjTranspose_mul_self_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    (T : Matrix n n ℂ) : 0 ≤ (Tᴴ * T).trace :=
  (posSemidef_conjTranspose_mul_self T).trace_nonneg

/-- The complex number `star z * z`, equal to `|z|²`, is nonnegative in the
complex order. -/
public theorem star_mul_self_nonneg_complex (z : ℂ) : 0 ≤ star z * z :=
  star_mul_self_nonneg z

/-- `star z * z = 0` forces `z = 0`, the zero case of `|z|² = 0`. -/
public theorem star_mul_self_eq_zero_complex {z : ℂ} (h : star z * z = 0) : z = 0 := by
  have h' : (Complex.normSq z : ℂ) = 0 := by
    rw [Complex.normSq_eq_conj_mul_self]
    exact h
  have h'' : Complex.normSq z = 0 := by
    exact_mod_cast h'
  exact Complex.normSq_eq_zero.mp h''

/-- The trace `Tr(T†T)` vanishes only for `T = 0`; equivalently, the denominator
in Eq. (2) is nonzero for every nonzero T-matrix. -/
public theorem eq_zero_of_trace_conjTranspose_mul_self_eq_zero {n : Type*} [Fintype n]
    (T : Matrix n n ℂ) (h : (Tᴴ * T).trace = 0) : T = 0 := by
  have hsum : ∑ p, ∑ q, star (T q p) * T q p = 0 := by
    simpa only [trace_conjTranspose_mul_self_eq_sum] using h
  have hinner : ∀ p, ∑ q, star (T q p) * T q p = 0 := by
    intro p
    exact (Finset.sum_eq_zero_iff_of_nonneg
      (fun r _ => Finset.sum_nonneg (fun q _ => star_mul_self_nonneg_complex (T q r)))).mp
      hsum p (Finset.mem_univ p)
  ext i j
  have hterm : star (T i j) * T i j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg
      (fun q _ => star_mul_self_nonneg_complex (T q j))).mp
      (hinner j) i (Finset.mem_univ i)
  exact star_mul_self_eq_zero_complex hterm

/-- For nonzero `T`, the normalization denominator `Tr(T†T)` of Eq. (2) is
nonzero. -/
public theorem trace_conjTranspose_mul_self_ne_zero {n : Type*} [Fintype n]
    (T : Matrix n n ℂ) (hT : T ≠ 0) : (Tᴴ * T).trace ≠ 0 := by
  intro h
  exact hT (eq_zero_of_trace_conjTranspose_mul_self_eq_zero T h)

/-- The normalized matrix of Eq. (2) has trace one whenever `Tr(T†T) ≠ 0`. -/
public theorem trace_normalized_eq_one {n : Type*} [Fintype n]
    (T : Matrix n n ℂ) (h : (Tᴴ * T).trace ≠ 0) :
    (normalized T).trace = 1 := by
  rw [normalized, Matrix.trace_smul]
  exact inv_mul_cancel₀ h

/-- Unit-trace normalization of Eq. (2) for every nonzero T-matrix. -/
public theorem trace_normalized_eq_one_of_ne_zero {n : Type*} [Fintype n]
    (T : Matrix n n ℂ) (hT : T ≠ 0) : (normalized T).trace = 1 :=
  trace_normalized_eq_one T (trace_conjTranspose_mul_self_ne_zero T hT)

/-! ## The general `2 × 2` entries of Eq. (4) -/

/-- The denominator `Tr(T†T) = |a|² + |b|² + |c|² + |d|²` of Eq. (4). -/
public def TmatDenom (a b c d : ℂ) : ℂ :=
  star a * a + star b * b + star c * c + star d * d

/-- The numerator `T†T` of Eq. (4), with the four entries displayed explicitly. -/
public theorem Tmat_conjTranspose_mul_self (a b c d : ℂ) :
    (Tmat a b c d)ᴴ * Tmat a b c d =
      !![star a * a + star d * d, star a * c + star d * b;
         star c * a + star b * d, star c * c + star b * b] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Tmat, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]

/-- The denominator in Eq. (4) is `Tr(T†T) = |a|² + |b|² + |c|² + |d|²`. -/
public theorem Tmat_trace (a b c d : ℂ) :
    ((Tmat a b c d)ᴴ * Tmat a b c d).trace = TmatDenom a b c d := by
  simp [Tmat, TmatDenom, Matrix.trace, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fin.sum_univ_two]
  ring

/-- Eq. (4): the normalized Gram matrix `T†T / Tr(T†T)` for the general
`T = !![a, c; d, b]`. -/
public theorem Tmat_normalized (a b c d : ℂ) :
    normalized (Tmat a b c d) =
      !![(star a * a + star d * d) / TmatDenom a b c d,
         (star a * c + star d * b) / TmatDenom a b c d;
         (star c * a + star b * d) / TmatDenom a b c d,
         (star c * c + star b * b) / TmatDenom a b c d] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [normalized, Tmat, TmatDenom, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.trace, Fin.sum_univ_two,
      div_eq_inv_mul]; left; ring)

/-! ## Forms A, B, C and D -/

/-- The complex off-diagonal parameter `t₃ + i t₄`. -/
public def tOff (t3 t4 : ℝ) : ℂ :=
  (t3 : ℂ) + Complex.I * (t4 : ℂ)

/-- The conjugate parameter `t₃ - i t₄`. -/
public def tOffBar (t3 t4 : ℝ) : ℂ :=
  (t3 : ℂ) - Complex.I * (t4 : ℂ)

/-- Form A, Eq. (5): `T = !![t₁, 0; t₃ + i t₄, t₂]`. -/
public def formA (t1 t2 t3 t4 : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(t1 : ℂ), 0; tOff t3 t4, (t2 : ℂ)]

/-- Form B, Eq. (7): `T = !![t₂, t₃ + i t₄; 0, t₁]`. -/
public def formB (t1 t2 t3 t4 : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(t2 : ℂ), tOff t3 t4; 0, (t1 : ℂ)]

/-- Form C, Eq. (9): `T = !![0, t₂; t₃ + i t₄, t₁]`. -/
public def formC (t1 t2 t3 t4 : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, (t2 : ℂ); tOff t3 t4, (t1 : ℂ)]

/-- Form D, Eq. (11): `T = !![t₁, t₃ + i t₄; t₂, 0]`. -/
public def formD (t1 t2 t3 t4 : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(t1 : ℂ), tOff t3 t4; (t2 : ℂ), 0]

/-- The density matrix generated by Form A, Eq. (6). -/
public noncomputable def rhoA (t1 t2 t3 t4 : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  normalized (formA t1 t2 t3 t4)

/-- The density matrix generated by Form B, Eq. (8). -/
public noncomputable def rhoB (t1 t2 t3 t4 : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  normalized (formB t1 t2 t3 t4)

/-- The density matrix generated by Form C, Eq. (10). -/
public noncomputable def rhoC (t1 t2 t3 t4 : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  normalized (formC t1 t2 t3 t4)

/-- The density matrix generated by Form D, Eq. (12). -/
public noncomputable def rhoD (t1 t2 t3 t4 : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  normalized (formD t1 t2 t3 t4)

/-- The common denominator `t₁² + t₂² + t₃² + t₄²` of Eqs. (6), (8), (10) and
(12). -/
public def tDenom (t1 t2 t3 t4 : ℝ) : ℂ :=
  (t1 : ℂ)^2 + (t2 : ℂ)^2 + (t3 : ℂ)^2 + (t4 : ℂ)^2

/-- A `2 × 2` matrix is upper triangular when its lower-left entry vanishes. -/
public def UpperTriangular2 (T : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  T 1 0 = 0

/-- A `2 × 2` matrix is lower triangular when its upper-right entry vanishes. -/
public def LowerTriangular2 (T : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  T 0 1 = 0

/-- Form A of Eq. (5) is the general `T` of Eq. (3) with `a = t₁`, `b = t₂`,
`c = 0` and `d = t₃ + i t₄`. -/
public theorem formA_eq_Tmat (t1 t2 t3 t4 : ℝ) :
    formA t1 t2 t3 t4 = Tmat (t1 : ℂ) (t2 : ℂ) 0 (tOff t3 t4) := rfl

/-- Form B of Eq. (7) is the general `T` of Eq. (3) with `a = t₂`, `b = t₁`,
`c = t₃ + i t₄` and `d = 0`. -/
public theorem formB_eq_Tmat (t1 t2 t3 t4 : ℝ) :
    formB t1 t2 t3 t4 = Tmat (t2 : ℂ) (t1 : ℂ) (tOff t3 t4) 0 := rfl

/-- Form C of Eq. (9) is the general `T` of Eq. (3) with `a = 0`, `b = t₁`,
`c = t₂` and `d = t₃ + i t₄`. -/
public theorem formC_eq_Tmat (t1 t2 t3 t4 : ℝ) :
    formC t1 t2 t3 t4 = Tmat 0 (t1 : ℂ) (t2 : ℂ) (tOff t3 t4) := rfl

/-- Form D of Eq. (11) is the general `T` of Eq. (3) with `a = t₁`, `b = 0`,
`c = t₃ + i t₄` and `d = t₂`. -/
public theorem formD_eq_Tmat (t1 t2 t3 t4 : ℝ) :
    formD t1 t2 t3 t4 = Tmat (t1 : ℂ) 0 (tOff t3 t4) (t2 : ℂ) := rfl

/-- Form A, Eq. (5), is lower triangular. -/
public theorem formA_lowerTriangular (t1 t2 t3 t4 : ℝ) :
    LowerTriangular2 (formA t1 t2 t3 t4) := by
  simp [LowerTriangular2, formA]

/-- Form B, Eq. (7), is upper triangular; it is the triangular alternative to
the standard Form A. -/
public theorem formB_upperTriangular (t1 t2 t3 t4 : ℝ) :
    UpperTriangular2 (formB t1 t2 t3 t4) := by
  simp [UpperTriangular2, formB]

/-- The conjugate of `t₃ + i t₄` is `t₃ - i t₄`, as used in Eq. (6). -/
public theorem star_tOff (t3 t4 : ℝ) :
    star (tOff t3 t4) = tOffBar t3 t4 := by
  simp [tOff, tOffBar, Complex.conj_I, sub_eq_add_neg, mul_comm]

/-- `(t₃ - i t₄)(t₃ + i t₄) = t₃² + t₄²`, the modulus squared in Eq. (6). -/
public theorem tOffBar_mul_tOff (t3 t4 : ℝ) :
    tOffBar t3 t4 * tOff t3 t4 = (t3 : ℂ)^2 + (t4 : ℂ)^2 := by
  simp only [tOff, tOffBar]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Eq. (6): the density matrix generated by Form A. -/
public theorem rhoA_eq (t1 t2 t3 t4 : ℝ) :
    rhoA t1 t2 t3 t4 =
      !![((t1 : ℂ)^2 + (t3 : ℂ)^2 + (t4 : ℂ)^2) / tDenom t1 t2 t3 t4,
         ((t2 : ℂ) * tOffBar t3 t4) / tDenom t1 t2 t3 t4;
         ((t2 : ℂ) * tOff t3 t4) / tDenom t1 t2 t3 t4,
         ((t2 : ℂ)^2) / tDenom t1 t2 t3 t4] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [rhoA, normalized, formA, tOff, tOffBar, tDenom,
      Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.trace, Fin.sum_univ_two, div_eq_inv_mul];
     ring_nf; simp [Complex.I_sq])

/-- Eq. (8): the density matrix generated by Form B. -/
public theorem rhoB_eq (t1 t2 t3 t4 : ℝ) :
    rhoB t1 t2 t3 t4 =
      !![((t2 : ℂ)^2) / tDenom t1 t2 t3 t4,
         ((t2 : ℂ) * tOff t3 t4) / tDenom t1 t2 t3 t4;
         ((t2 : ℂ) * tOffBar t3 t4) / tDenom t1 t2 t3 t4,
         ((t1 : ℂ)^2 + (t3 : ℂ)^2 + (t4 : ℂ)^2) / tDenom t1 t2 t3 t4] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [rhoB, normalized, formB, tOff, tOffBar, tDenom,
      Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.trace, Fin.sum_univ_two, div_eq_inv_mul];
     ring_nf; simp [Complex.I_sq])

/-- Direct algebraic form of Eq. (10) for the displayed matrix (9): the
off-diagonal carries `t₁`; the typeset Eq. (10) has `t₂`, matching the
alternative parameter assignment stated in the text. -/
public theorem rhoC_eq (t1 t2 t3 t4 : ℝ) :
    rhoC t1 t2 t3 t4 =
      !![((t3 : ℂ)^2 + (t4 : ℂ)^2) / tDenom t1 t2 t3 t4,
         ((t1 : ℂ) * tOffBar t3 t4) / tDenom t1 t2 t3 t4;
         ((t1 : ℂ) * tOff t3 t4) / tDenom t1 t2 t3 t4,
         ((t1 : ℂ)^2 + (t2 : ℂ)^2) / tDenom t1 t2 t3 t4] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [rhoC, normalized, formC, tOff, tOffBar, tDenom,
      Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.trace, Fin.sum_univ_two, div_eq_inv_mul];
     ring_nf; simp [Complex.I_sq])

/-- Direct algebraic form of Eq. (12) for the displayed matrix (11): the
off-diagonal carries `t₁`; the typeset Eq. (12) has `t₂`, matching the
alternative parameter assignment stated in the text. -/
public theorem rhoD_eq (t1 t2 t3 t4 : ℝ) :
    rhoD t1 t2 t3 t4 =
      !![((t1 : ℂ)^2 + (t2 : ℂ)^2) / tDenom t1 t2 t3 t4,
         ((t1 : ℂ) * tOff t3 t4) / tDenom t1 t2 t3 t4;
         ((t1 : ℂ) * tOffBar t3 t4) / tDenom t1 t2 t3 t4,
         ((t3 : ℂ)^2 + (t4 : ℂ)^2) / tDenom t1 t2 t3 t4] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [rhoD, normalized, formD, tOff, tOffBar, tDenom,
      Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.trace, Fin.sum_univ_two, div_eq_inv_mul];
     ring_nf; simp [Complex.I_sq])

/-! ## Exact equivalence of the standard and alternate forms -/

/-- The basis-swap matrix `P = !![0, 1; 1, 0]`, implementing `|0⟩ ↔ |1⟩`. -/
public def swapMat : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; 1, 0]

/-- Form B of Eq. (7) is Form A of Eq. (5) conjugated by the basis swap:
`T_B = P T_A P`. -/
public theorem formB_eq_swap_conj_formA (t1 t2 t3 t4 : ℝ) :
    formB t1 t2 t3 t4 = swapMat * formA t1 t2 t3 t4 * swapMat := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [formA, formB, swapMat, Matrix.mul_apply, Fin.sum_univ_two]

/-- Form D of Eq. (11) is Form C of Eq. (9) conjugated by the basis swap:
`T_D = P T_C P`. -/
public theorem formD_eq_swap_conj_formC (t1 t2 t3 t4 : ℝ) :
    formD t1 t2 t3 t4 = swapMat * formC t1 t2 t3 t4 * swapMat := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [formC, formD, swapMat, Matrix.mul_apply, Fin.sum_univ_two]

/-- Exact algebraic equivalence of Eqs. (6) and (8): the Form B density matrix
is the Form A density matrix conjugated by the basis swap, `ρ_B = P ρ_A P`. -/
public theorem rhoB_eq_swap_conj_rhoA (t1 t2 t3 t4 : ℝ) :
    rhoB t1 t2 t3 t4 = swapMat * rhoA t1 t2 t3 t4 * swapMat := by
  rw [rhoA_eq, rhoB_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [swapMat, Matrix.mul_apply, Fin.sum_univ_two]

/-- Exact algebraic equivalence of Eqs. (10) and (12): the Form D density matrix
is the Form C density matrix conjugated by the basis swap, `ρ_D = P ρ_C P`. -/
public theorem rhoD_eq_swap_conj_rhoC (t1 t2 t3 t4 : ℝ) :
    rhoD t1 t2 t3 t4 = swapMat * rhoC t1 t2 t3 t4 * swapMat := by
  rw [rhoC_eq, rhoD_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [swapMat, Matrix.mul_apply, Fin.sum_univ_two]

/-! ## Stokes parametrization and the Form B starting values -/

/-- The Stokes-parameter density matrix of Eq. (13):
`ρ = 1/2 !![1 + s₃, s₁ - i s₂; s₁ + i s₂, 1 - s₃]`. -/
public noncomputable def stokesDensity (s1 s2 s3 : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(((1 + s3) / 2 : ℝ) : ℂ), (((s1 : ℂ) - Complex.I * (s2 : ℂ)) / 2);
     (((s1 : ℂ) + Complex.I * (s2 : ℂ)) / 2), (((1 - s3) / 2 : ℝ) : ℂ)]

/-- The Bloch-ball condition `s₁² + s₂² + s₃² ≤ 1` of Eq. (14). -/
public def StokesAdmissible (s1 s2 s3 : ℝ) : Prop :=
  s1^2 + s2^2 + s3^2 ≤ 1

/-- The Stokes-parameter matrix of Eq. (13) has unit trace. -/
public theorem stokesDensity_trace (s1 s2 s3 : ℝ) :
    (stokesDensity s1 s2 s3).trace = 1 := by
  simp [stokesDensity, Matrix.trace, Fin.sum_univ_two]
  ring

/-- The Stokes-parameter matrix of Eq. (13) is Hermitian. -/
public theorem stokesDensity_isHermitian (s1 s2 s3 : ℝ) :
    (stokesDensity s1 s2 s3).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [stokesDensity, Matrix.conjTranspose_apply]
  all_goals ring

/-- Eqs. (16)–(18): the Form B starting values reproduce the Stokes density
matrix of Eq. (13). -/
public theorem rhoB_eq_stokesDensity_of_startingValues
    (s1 s2 s3 t1 t2 t3 t4 : ℝ)
    (hden : 1 + s3 ≠ 0) (ht2 : t2 ≠ 0)
    (ht1 : t1^2 = ((1 - s3^2 - s1^2 - s2^2) / (1 + s3)^2) * t2^2)
    (ht3 : t3 = (s1 / (1 + s3)) * t2)
    (ht4 : t4 = -(s2 / (1 + s3)) * t2) :
    rhoB t1 t2 t3 t4 = stokesDensity s1 s2 s3 := by
  have hdenC : (1 + (s3 : ℂ)) ≠ 0 := by exact_mod_cast hden
  have ht2C : (t2 : ℂ) ≠ 0 := by exact_mod_cast ht2
  have ht1C : (t1 : ℂ)^2 = ((1 - (s3 : ℂ)^2 - (s1 : ℂ)^2 - (s2 : ℂ)^2) / (1 + (s3 : ℂ))^2) * (t2 : ℂ)^2 := by
    exact_mod_cast ht1
  have ht3C : (t3 : ℂ) = ((s1 : ℂ) / (1 + (s3 : ℂ))) * (t2 : ℂ) := by exact_mod_cast ht3
  have ht4C : (t4 : ℂ) = -((s2 : ℂ) / (1 + (s3 : ℂ))) * (t2 : ℂ) := by exact_mod_cast ht4
  have hdenom : tDenom t1 t2 t3 t4 = (2 / (1 + (s3 : ℂ))) * (t2 : ℂ)^2 := by
    unfold tDenom
    rw [ht1C, ht3C, ht4C]
    field_simp [hdenC]
    ring
  rw [rhoB_eq]
  ext i j
  fin_cases i <;> fin_cases j
  · simp [stokesDensity, hdenom]
    field_simp [hdenC, ht2C]
  · simp [stokesDensity, tOff, hdenom, ht3C, ht4C]
    field_simp [hdenC, ht2C]
    ring
  · simp [stokesDensity, tOffBar, hdenom, ht3C, ht4C]
    field_simp [hdenC, ht2C]
  · simp [stokesDensity, hdenom, ht1C, ht3C, ht4C]
    field_simp [hdenC, ht2C]
    ring

end

end QatlibQuantumMeasurement.Papers.TMatForm14
