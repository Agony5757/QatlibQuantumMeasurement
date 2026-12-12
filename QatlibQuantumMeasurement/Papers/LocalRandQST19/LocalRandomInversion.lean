module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

open scoped Matrix

/-!
# Local random-field quantum-state tomography (arXiv:1909.09980v1)

Algebraic core: trace invariance under unitary conjugation, the Bloch-state
trace constraint, the measurement-record identity `y = M[f(t)] r` of Eq. (3),
and linear inversion `r = M⁻¹ y` when the observability matrix is invertible.
-/

namespace QatlibQuantumMeasurement.Papers.LocalRandQST19

variable {d : ℕ}

/-- Eq. (2): expectation value `⟨M⟩_t = Tr{U_t† M U_t ρ}` of an observable `M`
after unitary evolution `U` and measurement on the state `ρ`. -/
public noncomputable def expectation (U M ρ : Matrix (Fin d) (Fin d) ℂ) : ℂ :=
  Matrix.trace (Uᴴ * M * U * ρ)

/-- Eq. (2): unitary conjugation preserves the trace, `Tr(U† M U) = Tr M`.
This is the invariance that removes the identity component `1/d` of `ρ`. -/
public theorem trace_conjTranspose_mul_mul (U M : Matrix (Fin d) (Fin d) ℂ)
    (hU : U * Uᴴ = 1) :
    Matrix.trace (Uᴴ * M * U) = Matrix.trace M := by
  rw [Matrix.trace_mul_comm (Uᴴ * M) U, ← mul_assoc, hU, one_mul]

/-- Below Eq. (2) the observable is assumed traceless; unitary conjugation
preserves this, `Tr(U† M U) = 0`. -/
public theorem trace_conjTranspose_mul_mul_eq_zero (U M : Matrix (Fin d) (Fin d) ℂ)
    (hU : U * Uᴴ = 1) (hM : Matrix.trace M = 0) :
    Matrix.trace (Uᴴ * M * U) = 0 := by
  rw [trace_conjTranspose_mul_mul U M hU, hM]

/-- Trace-preserving constraint for the evolved state: `Tr(U ρ U†) = Tr ρ`,
so a unit-trace state stays unit-trace under unitary evolution. -/
public theorem trace_evolution (U ρ : Matrix (Fin d) (Fin d) ℂ)
    (hU : Uᴴ * U = 1) (hρ : Matrix.trace ρ = 1) :
    Matrix.trace (U * ρ * Uᴴ) = 1 := by
  rw [Matrix.trace_mul_comm (U * ρ) Uᴴ, ← mul_assoc, hU, one_mul, hρ]

/-- The Bloch parametrization below Eq. (2): `ρ = 1/d + ∑_m r_m B_m`, with
`B_m` the traceless orthonormal operator basis. -/
public noncomputable def blochState {ι : Type*} [Fintype ι]
    (B : ι → Matrix (Fin d) (Fin d) ℂ) (r : ι → ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  ((d : ℂ))⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ) + ∑ m, r m • B m

/-- Trace-preserving constraint of the Bloch representation: since every basis
operator is traceless, `Tr(1/d + ∑_m r_m B_m) = 1` for all Bloch vectors `r`. -/
public theorem trace_blochState {ι : Type*} [Fintype ι]
    (B : ι → Matrix (Fin d) (Fin d) ℂ) (r : ι → ℂ)
    (hB : ∀ m, Matrix.trace (B m) = 0) (hd : (d : ℂ) ≠ 0) :
    Matrix.trace (blochState B r) = 1 := by
  unfold blochState
  rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sum]
  have hsum : (∑ m, Matrix.trace (r m • B m)) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro m _
    rw [Matrix.trace_smul, hB m]
    ring
  rw [hsum, add_zero, Matrix.trace_one, Fintype.card_fin]
  exact inv_mul_cancel₀ hd

/-- The measurement record of Eq. (2) at the times indexed by `κ`. -/
public noncomputable def measurementRecord {κ ι : Type*} [Fintype ι]
    (U : κ → Matrix (Fin d) (Fin d) ℂ) (M : Matrix (Fin d) (Fin d) ℂ)
    (B : ι → Matrix (Fin d) (Fin d) ℂ) (r : ι → ℂ) : κ → ℂ :=
  fun n => expectation (U n) M (blochState B r)

/-- The entry `A_{n,m} = Tr{U_n† M U_n B_m}` of the observability matrix of
Eq. (3). -/
public noncomputable def observabilityEntry {κ ι : Type*}
    (U : κ → Matrix (Fin d) (Fin d) ℂ) (M : Matrix (Fin d) (Fin d) ℂ)
    (B : ι → Matrix (Fin d) (Fin d) ℂ) (n : κ) (m : ι) : ℂ :=
  Matrix.trace ((U n)ᴴ * M * U n * B m)

/-- The observability matrix `M[f(t)]` of Eq. (3), with entries
`A_{n,m} = Tr{U_n† M U_n B_m}`. -/
public noncomputable def observabilityMatrix {κ ι : Type*}
    (U : κ → Matrix (Fin d) (Fin d) ℂ) (M : Matrix (Fin d) (Fin d) ℂ)
    (B : ι → Matrix (Fin d) (Fin d) ℂ) : Matrix κ ι ℂ :=
  fun n m => observabilityEntry U M B n m

/-- Eq. (3) in components: for a traceless observable and unitary evolution
operators, `y_n = ∑_m A_{n,m} r_m`, with `A_{n,m}` the observability entries. -/
public theorem measurementRecord_eq_sum {κ ι : Type*} [Fintype ι]
    (U : κ → Matrix (Fin d) (Fin d) ℂ) (M : Matrix (Fin d) (Fin d) ℂ)
    (B : ι → Matrix (Fin d) (Fin d) ℂ) (r : ι → ℂ)
    (hM : Matrix.trace M = 0) (hU : ∀ n, U n * (U n)ᴴ = 1) :
    measurementRecord U M B r = (fun n => ∑ m, observabilityEntry U M B n m * r m) := by
  funext n
  simp only [measurementRecord, expectation, observabilityEntry, blochState]
  rw [mul_add, Matrix.mul_smul, Finset.mul_sum, Matrix.trace_add, Matrix.trace_smul,
    Matrix.trace_sum]
  have hzero : Matrix.trace (((U n)ᴴ * M * U n) * (1 : Matrix (Fin d) (Fin d) ℂ)) = 0 := by
    rw [mul_one, trace_conjTranspose_mul_mul (U n) M (hU n), hM]
  rw [hzero, smul_zero, zero_add]
  refine Finset.sum_congr rfl ?_
  intro m _
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_comm]

/-- Eq. (3): the measurement record is the observability matrix applied to the
Bloch vector, `y = M[f(t)] r`. -/
public theorem measurementRecord_eq_mulVec {κ ι : Type*} [Fintype ι]
    (U : κ → Matrix (Fin d) (Fin d) ℂ) (M : Matrix (Fin d) (Fin d) ℂ)
    (B : ι → Matrix (Fin d) (Fin d) ℂ) (r : ι → ℂ)
    (hM : Matrix.trace M = 0) (hU : ∀ n, U n * (U n)ᴴ = 1) :
    measurementRecord U M B r = (observabilityMatrix U M B).mulVec r := by
  rw [measurementRecord_eq_sum U M B r hM hU]
  rfl

/-- A matrix with nonzero determinant has a two-sided inverse; this is the
invertibility hypothesis on `M[f(t)]` in Eq. (3). -/
public theorem exists_inverse_of_det_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : A.det ≠ 0) :
    ∃ Ainv : Matrix ι ι ℂ, Ainv * A = 1 ∧ A * Ainv = 1 := by
  have hdet : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  have h : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr hdet
  obtain ⟨u, hu⟩ := h
  refine ⟨(↑(u⁻¹) : Matrix ι ι ℂ), ?_, ?_⟩
  · rw [← hu]
    simp
  · rw [← hu]
    simp

/-- Informationally complete record: a left inverse of the observability
matrix makes `r ↦ M[f(t)] r` injective, so distinct states give distinct
records, cf. Eq. (3). -/
public theorem mulVec_injective_of_left_inverse {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A Ainv : Matrix ι ι ℂ) (hA : Ainv * A = 1) :
    Function.Injective (fun r : ι → ℂ => A.mulVec r) := by
  intro r s hrs
  change A.mulVec r = A.mulVec s at hrs
  have h : Ainv.mulVec (A.mulVec r) = Ainv.mulVec (A.mulVec s) := by rw [hrs]
  simp only [Matrix.mulVec_mulVec, hA, Matrix.one_mulVec] at h
  exact h

/-- A right inverse of the observability matrix makes `r ↦ M[f(t)] r`
surjective, so every measurement record is realized by some Bloch vector,
cf. Eq. (3). -/
public theorem mulVec_surjective_of_right_inverse {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A Ainv : Matrix ι ι ℂ) (hA : A * Ainv = 1) :
    Function.Surjective (fun r : ι → ℂ => A.mulVec r) := by
  intro y
  refine ⟨Ainv.mulVec y, ?_⟩
  change A.mulVec (Ainv.mulVec y) = y
  rw [Matrix.mulVec_mulVec, hA, Matrix.one_mulVec]

/-- Linear inversion `r = M⁻¹ y` reproduces the measurement record: applying
the inverse matrix to `y` and then `M[f(t)]` returns `y`, cf. Eq. (3). -/
public theorem linear_inversion_reproduces {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A Ainv : Matrix ι ι ℂ) (hA : A * Ainv = 1) (y : ι → ℂ) :
    A.mulVec (Ainv.mulVec y) = y := by
  rw [Matrix.mulVec_mulVec, hA, Matrix.one_mulVec]

/-- Linear inversion is the unique solution: if `A r = y`, then
`r = A⁻¹ y`, so the Bloch vector is uniquely determined by the record
`y = M[f(t)] r` of Eq. (3). -/
public theorem linear_inversion_unique {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A Ainv : Matrix ι ι ℂ) (hA : Ainv * A = 1) (y : ι → ℂ) (r : ι → ℂ)
    (hr : A.mulVec r = y) :
    r = Ainv.mulVec y := by
  have h : Ainv.mulVec (A.mulVec r) = Ainv.mulVec y := by rw [hr]
  rw [Matrix.mulVec_mulVec, hA, Matrix.one_mulVec] at h
  exact h

/-- Full rank of the observability matrix: a left inverse forces the kernel of
`r ↦ M[f(t)] r` to be trivial, i.e. the `d² - 1` rows are linearly
independent, as required for an informationally complete record. -/
public theorem mulVec_eq_zero_iff_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A Ainv : Matrix ι ι ℂ) (hA : Ainv * A = 1) (r : ι → ℂ) :
    A.mulVec r = 0 ↔ r = 0 := by
  constructor
  · intro hr
    have h := linear_inversion_unique A Ainv hA 0 r hr
    rw [Matrix.mulVec_zero] at h
    exact h
  · intro hr
    rw [hr]
    exact Matrix.mulVec_zero A

/-- Nonzero determinant gives full rank: the kernel of `r ↦ M[f(t)] r` is
trivial, so the observability matrix of Eq. (3) has rank `d² - 1`. -/
public theorem mulVec_eq_zero_iff_eq_zero_of_det_ne_zero {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι ℂ) (hA : A.det ≠ 0) (r : ι → ℂ) :
    A.mulVec r = 0 ↔ r = 0 := by
  obtain ⟨Ainv, hleft, _⟩ := exists_inverse_of_det_ne_zero A hA
  exact mulVec_eq_zero_iff_eq_zero A Ainv hleft r

/-- Theorem of the paper (informationally complete record): if the
observability matrix of Eq. (3) is invertible, then the measurement record of
any traceless observable is informationally complete, the Bloch vector is
uniquely determined, and `r = M⁻¹ y` reconstructs it. -/
public theorem tomography_complete {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : ι → Matrix (Fin d) (Fin d) ℂ) (M : Matrix (Fin d) (Fin d) ℂ)
    (B : ι → Matrix (Fin d) (Fin d) ℂ) (hM : Matrix.trace M = 0)
    (hU : ∀ n, U n * (U n)ᴴ = 1)
    (hdet : (observabilityMatrix U M B).det ≠ 0) :
    ∃ Ainv : Matrix ι ι ℂ,
      Ainv * observabilityMatrix U M B = 1 ∧
      observabilityMatrix U M B * Ainv = 1 ∧
      (∀ r : ι → ℂ, Ainv.mulVec (measurementRecord U M B r) = r) ∧
      (∀ r r' : ι → ℂ,
        measurementRecord U M B r = measurementRecord U M B r' → r = r') := by
  obtain ⟨Ainv, hleft, hright⟩ :=
    exists_inverse_of_det_ne_zero (observabilityMatrix U M B) hdet
  refine ⟨Ainv, hleft, hright, ?_, ?_⟩
  · intro r
    rw [measurementRecord_eq_mulVec U M B r hM hU, Matrix.mulVec_mulVec, hleft,
      Matrix.one_mulVec]
  · intro r r' h
    rw [measurementRecord_eq_mulVec U M B r hM hU,
      measurementRecord_eq_mulVec U M B r' hM hU] at h
    exact mulVec_injective_of_left_inverse (observabilityMatrix U M B) Ainv hleft h

/-- State reconstruction: with an invertible observability matrix, applying
the linear inversion `r = M⁻¹ y` and the Bloch map recovers the original state
`ρ = 1/d + ∑_m r_m B_m`, cf. Eq. (2). -/
public theorem state_reconstruction {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : ι → Matrix (Fin d) (Fin d) ℂ) (M : Matrix (Fin d) (Fin d) ℂ)
    (B : ι → Matrix (Fin d) (Fin d) ℂ) (hM : Matrix.trace M = 0)
    (hU : ∀ n, U n * (U n)ᴴ = 1)
    (hdet : (observabilityMatrix U M B).det ≠ 0) :
    ∃ Ainv : Matrix ι ι ℂ,
      ∀ r : ι → ℂ,
        blochState B (Ainv.mulVec (measurementRecord U M B r)) = blochState B r := by
  obtain ⟨Ainv, _, _, hrec, _⟩ := tomography_complete U M B hM hU hdet
  exact ⟨Ainv, fun r => by rw [hrec r]⟩

end QatlibQuantumMeasurement.Papers.LocalRandQST19
