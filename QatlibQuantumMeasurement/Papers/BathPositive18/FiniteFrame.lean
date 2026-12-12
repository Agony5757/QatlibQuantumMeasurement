module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import QuantumInfo.ForMathlib.Matrix

@[expose] public section

/-!
# Finite bath-positive frames and filtered dynamics

Eqs. (4), (6), (8)–(9) and the finite Kraus instance of Theorem 1 in
arXiv:1810.12540v1.
-/

namespace QatlibQuantumMeasurement.Papers.BathPositive18

open Matrix
open scoped Kronecker ComplexOrder

variable {S B : Type*} [Fintype S] [Fintype B] [DecidableEq B]

/-- A pair of bath indices selects a system-operator block. -/
public def systemBlock (ρ : Matrix (S × B) (S × B) ℂ) (b b' : B) : Matrix S S ℂ :=
  Matrix.of fun s s' => ρ (s,b) (s',b')

private theorem block_left (E : Matrix S S ℂ) (ρ : Matrix (S × B) (S × B) ℂ) (b b' : B) :
    systemBlock ((E ⊗ₖ (1 : Matrix B B ℂ)) * ρ) b b' = E * systemBlock ρ b b' := by
  ext i j
  simp [systemBlock, Matrix.kroneckerMap_apply, Matrix.mul_apply, Matrix.one_apply,
    Fintype.sum_prod_type, mul_ite]

private theorem block_right (E : Matrix S S ℂ) (ρ : Matrix (S × B) (S × B) ℂ) (b b' : B) :
    systemBlock (ρ * (E ⊗ₖ (1 : Matrix B B ℂ))) b b' = systemBlock ρ b b' * E := by
  ext i j
  simp [systemBlock, Matrix.kroneckerMap_apply, Matrix.mul_apply, Matrix.one_apply,
    Fintype.sum_prod_type, mul_ite]

/-- The unnormalized bath operator of Eq. (9), after one system effect. -/
public def bathCoefficient (E : Matrix S S ℂ) (ρ : Matrix (S × B) (S × B) ℂ) : Matrix B B ℂ :=
  ((E ⊗ₖ (1 : Matrix B B ℂ)) * ρ).traceLeft

/-- Exact bath-entry form of the system trace in Eq. (9). -/
public theorem coefficient_apply (E : Matrix S S ℂ) (ρ : Matrix (S × B) (S × B) ℂ) (b b' : B) :
    bathCoefficient E ρ b b' = (E * systemBlock ρ b b').trace := by
  unfold bathCoefficient
  rw [← block_left]
  rfl

/-- The bath coefficient of a factorized positive effect is positive.
Cyclicity identifies the Eq. (9) trace with the physical Kraus sandwich. -/
public theorem coefficient_positive [DecidableEq S] (A : Matrix S S ℂ)
    {ρ : Matrix (S × B) (S × B) ℂ} (hρ : ρ.PosSemidef) :
    (bathCoefficient (Aᴴ * A) ρ).PosSemidef := by
  let K := A ⊗ₖ (1 : Matrix B B ℂ)
  have heq : bathCoefficient (Aᴴ * A) ρ = (K * ρ * Kᴴ).traceLeft := by
    ext b b'
    rw [coefficient_apply]
    change ((Aᴴ * A) * systemBlock ρ b b').trace = (systemBlock (K * ρ * Kᴴ) b b').trace
    unfold K
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, block_right, block_left,
      Matrix.trace_mul_comm (A * systemBlock ρ b b') Aᴴ, Matrix.mul_assoc]
  rw [heq]
  exact (hρ.mul_mul_conjTranspose_same K).traceLeft

/-- The coefficient weight is computed from the system marginal, Eq. (10). -/
public theorem coefficient_weight (E : Matrix S S ℂ) (ρ : Matrix (S × B) (S × B) ℂ) :
    (bathCoefficient E ρ).trace = (E * ρ.traceRight).trace := by
  rw [bathCoefficient, Matrix.traceLeft_trace, Matrix.trace_mul_comm,
    Matrix.trace_mul_kron_one_right, Matrix.trace_mul_comm]

/-- A positive-weight bath coefficient yields an actual normalized density
matrix and rescaling by its weight reconstructs Eq. (9). -/
public theorem coefficient_normalize [DecidableEq S] (A : Matrix S S ℂ)
    {ρ : Matrix (S × B) (S × B) ℂ} (hρ : ρ.PosSemidef)
    (hp : 0 < (bathCoefficient (Aᴴ * A) ρ).trace.re) :
    let C := bathCoefficient (Aᴴ * A) ρ
    let w : ℂ := C.trace.re
    let σ := w⁻¹ • C
    σ.PosSemidef ∧ σ.trace = 1 ∧ w • σ = C := by
  dsimp
  let C := bathCoefficient (Aᴴ * A) ρ
  have hC := coefficient_positive A hρ
  have hw : (C.trace.re : ℂ) = C.trace := by
    apply Eq.symm
    apply Complex.eq_re_of_ofReal_le (r := 0)
    rw [Complex.ofReal_zero]
    exact hC.trace_nonneg
  have hne : (C.trace.re : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hp)
  refine ⟨hC.smul ?_, ?_, ?_⟩
  · rw [← Complex.ofReal_inv]
    exact_mod_cast inv_nonneg.mpr hp.le
  · change (((C.trace.re : ℂ)⁻¹) • C).trace = 1
    rw [Matrix.trace_smul, smul_eq_mul]
    calc
      _ = (C.trace.re : ℂ)⁻¹ * (C.trace.re : ℂ) :=
        congrArg ((C.trace.re : ℂ)⁻¹ * ·) hw.symm
      _ = 1 := inv_mul_cancel₀ hne
  · change (C.trace.re : ℂ) • ((C.trace.re : ℂ)⁻¹ • C) = C
    rw [smul_smul, mul_inv_cancel₀ hne, one_smul]

/-- A zero-weight outcome contributes the zero operator in Eq. (9). -/
public theorem zero_coefficient_of_zero_weight [DecidableEq S] (A : Matrix S S ℂ)
    {ρ : Matrix (S × B) (S × B) ℂ} (hρ : ρ.PosSemidef)
    (h : (bathCoefficient (Aᴴ * A) ρ).trace = 0) :
    bathCoefficient (Aᴴ * A) ρ = 0 :=
  ((coefficient_positive A hρ).trace_eq_zero_iff).mp h

/-- Applying the dual system frame to every bath block reconstructs
the actual joint operator as the sum in Eq. (8). -/
public theorem bath_decomposition {J : Type*} [Fintype J] (E Q : J → Matrix S S ℂ)
    (frame : ∀ X : Matrix S S ℂ, X = ∑ j, (E j * X).trace • Q j)
    (ρ : Matrix (S × B) (S × B) ℂ) :
    ρ = ∑ j, Q j ⊗ₖ bathCoefficient (E j) ρ := by
  ext ⟨s,b⟩ ⟨s',b'⟩
  have entry := congrFun (congrFun (frame (systemBlock ρ b b')) s) s'
  simpa only [systemBlock, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.kroneckerMap_apply, coefficient_apply, mul_comm (Q _ _ _)] using entry

/-- The system marginal retains just the coefficients' weights, Eq. (5). -/
public theorem system_marginal {J : Type*} [Fintype J] (E Q : J → Matrix S S ℂ)
    (frame : ∀ X : Matrix S S ℂ, X = ∑ j, (E j * X).trace • Q j)
    (ρ : Matrix (S × B) (S × B) ℂ) :
    ρ.traceRight = ∑ j, (bathCoefficient (E j) ρ).trace • Q j := by
  conv_lhs => rw [bath_decomposition E Q frame ρ]
  ext s s'
  simp only [Matrix.traceRight, Matrix.of_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum, mul_comm]

/-- The local preparation Kraus sandwich on the system, with the bath retained. -/
public def prepared (A : Matrix S S ℂ) (ρ : Matrix (S × B) (S × B) ℂ) :
    Matrix (S × B) (S × B) ℂ :=
  let K := A ⊗ₖ (1 : Matrix B B ℂ)
  K * ρ * Kᴴ

/-- Eq. (17) for a single local operation branch, on the same bath frame. -/
public theorem preparation_decomposition {J : Type*} [Fintype J] (E Q : J → Matrix S S ℂ)
    (frame : ∀ X : Matrix S S ℂ, X = ∑ j, (E j * X).trace • Q j)
    (A : Matrix S S ℂ) (ρ : Matrix (S × B) (S × B) ℂ) :
    prepared A ρ = ∑ j, (A * Q j * Aᴴ) ⊗ₖ bathCoefficient (E j) ρ := by
  unfold prepared
  conv_lhs => rw [bath_decomposition E Q frame ρ]
  simp [Matrix.mul_sum, Matrix.sum_mul, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]

/-- The reduced evolution of the prepared branch is the sum of the
individual fixed-bath contributions, as in Eq. (18) before normalization. -/
public theorem conditional_dynamics {J : Type*} [Fintype J] (E Q : J → Matrix S S ℂ)
    (frame : ∀ X : Matrix S S ℂ, X = ∑ j, (E j * X).trace • Q j)
    (A : Matrix S S ℂ) (U ρ : Matrix (S × B) (S × B) ℂ) :
    (U * prepared A ρ * Uᴴ).traceRight =
      ∑ j, (U * ((A * Q j * Aᴴ) ⊗ₖ bathCoefficient (E j) ρ) * Uᴴ).traceRight := by
  rw [preparation_decomposition E Q frame, Matrix.mul_sum, Matrix.sum_mul]
  ext s s'
  simp only [Matrix.traceRight, Matrix.of_apply, Matrix.sum_apply]
  exact Finset.sum_comm

end QatlibQuantumMeasurement.Papers.BathPositive18
