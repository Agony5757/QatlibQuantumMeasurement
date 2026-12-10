module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Positivity

@[expose] public section

open scoped ComplexOrder

namespace QatlibQuantumMeasurement.Papers.ProjTomog25

variable {n : Type*} [Fintype n]

/-- The normalized projection `(1 / r) • P` attached to a finite complex matrix
`P` and a positive real scalar `r`. -/
noncomputable def normalizedProjection (P : Matrix n n ℂ) (r : ℝ) : Matrix n n ℂ :=
  ((r : ℂ)⁻¹) • P

/-- If a complex matrix factors as `Pᴴ * P = P`, then it is positive semidefinite. -/
private theorem posSemidef_of_conjTranspose_mul_self_eq
    (P : Matrix n n ℂ) (hP : P.conjTranspose * P = P) :
    P.PosSemidef := by
  rw [← hP]
  exact Matrix.posSemidef_conjTranspose_mul_self P

/-- A Hermitian idempotent matrix, i.e. an orthogonal projection, is positive
semidefinite.  The proof uses the factorization `Pᴴ * P = P`. -/
private theorem orthogonalProjection_posSemidef
    (P : Matrix n n ℂ) (hHerm : P.conjTranspose = P) (hIdem : P * P = P) :
    P.PosSemidef := by
  apply posSemidef_of_conjTranspose_mul_self_eq
  rw [hHerm, hIdem]

/-- The normalized orthogonal projection `(1 / r) • P` is positive semidefinite
when `r` is positive. -/
private theorem normalizedProjection_posSemidef
    (P : Matrix n n ℂ) (hHerm : P.conjTranspose = P) (hIdem : P * P = P)
    {r : ℝ} (hr : 0 < r) :
    (normalizedProjection P r).PosSemidef := by
  have hP : P.PosSemidef := orthogonalProjection_posSemidef P hHerm hIdem
  have hrinv : (0 : ℝ) ≤ r⁻¹ := by positivity
  have hcoef : 0 ≤ ((r : ℂ)⁻¹) := by
    simpa [Complex.ofReal_inv] using
      (Complex.zero_le_real.mpr hrinv : 0 ≤ ((r⁻¹ : ℝ) : ℂ))
  simpa [normalizedProjection] using Matrix.PosSemidef.smul hP hcoef

/-- The normalized orthogonal projection `(1 / r) • P` has trace one whenever
`P` has trace `r` and `r` is nonzero. -/
private theorem normalizedProjection_trace
    (P : Matrix n n ℂ) {r : ℝ} (hr : r ≠ 0)
    (htrace : P.trace = (r : ℂ)) :
    (normalizedProjection P r).trace = 1 := by
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  simp only [normalizedProjection]
  rw [Matrix.trace_smul, htrace, smul_eq_mul]
  exact inv_mul_cancel₀ hrC

/-- The algebraic specialization used in Theorems 1.1--1.2: a nonzero-trace
orthogonal projection normalized by its trace is a positive semidefinite matrix
of trace one.  This records positivity and normalization only; it does not
assert the spectral lower bound. -/
theorem normalizedProjection_isState
    (P : Matrix n n ℂ) (hHerm : P.conjTranspose = P) (hIdem : P * P = P)
    {r : ℝ} (hr : 0 < r) (htrace : P.trace = (r : ℂ)) :
    (normalizedProjection P r).PosSemidef ∧
      (normalizedProjection P r).trace = 1 :=
  ⟨normalizedProjection_posSemidef P hHerm hIdem hr,
    normalizedProjection_trace P hr.ne' htrace⟩

end QatlibQuantumMeasurement.Papers.ProjTomog25
