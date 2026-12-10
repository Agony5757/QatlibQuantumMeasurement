module

public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Abel
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import QatlibQuantumMeasurement.Papers.NussCher09.ErrorComparison

@[expose] public section

open scoped Matrix

namespace QatlibQuantumMeasurement.Papers.NussCher09

variable {I : Type*} [Fintype I]

/-- A row's squared norm is the corresponding diagonal of its product with its adjoint. -/
private theorem row_normSq_eq (A : Matrix I I ℂ) (i : I) :
    ((∑ j, Complex.normSq (A i j) : ℝ) : ℂ) = (A * Aᴴ) i i := by
  simp only [Complex.ofReal_sum, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.star_def, Complex.mul_conj]

/-- A column's squared norm is the corresponding diagonal of its adjoint product. -/
private theorem col_normSq_eq (A : Matrix I I ℂ) (j : I) :
    ((∑ i, Complex.normSq (A i j) : ℝ) : ℂ) = (Aᴴ * A) j j := by
  simp only [Complex.ofReal_sum, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.star_def, ← Complex.normSq_eq_conj_mul_self]

variable [DecidableEq I]

/-- The trace of a diagonal input against a projection equals the eigenvalue-weighted
sum of squared amplitudes of the projected basis vectors. -/
theorem trace_diagonal_projection (a : I → ℝ) (P U : Matrix I I ℂ)
    (hU : U ∈ Matrix.unitaryGroup I ℂ) (hP : Pᴴ = P) (hPP : P * P = P) :
    Matrix.trace (Matrix.diagonal (fun i => (a i : ℂ)) * P) =
      ((∑ i, a i * ∑ j, Complex.normSq ((P * U) i j) : ℝ) : ℂ) := by
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hprod : (P * U) * (P * U)ᴴ = P := by
    rw [Matrix.conjTranspose_mul, hP, Matrix.mul_assoc P U, ← Matrix.mul_assoc U Uᴴ P,
      hUU, one_mul, hPP]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul]
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.ofReal_mul, row_normSq_eq, hprod]

/-- In the testing term for the second state, moving the basis-change matrices
around the trace gives the eigenvalue-weighted sum of squared projected amplitudes. -/
theorem trace_rotated_diagonal_projection (b : I → ℝ) (P U : Matrix I I ℂ)
    (hP : Pᴴ = P) (hPP : P * P = P) :
    Matrix.trace ((U * Matrix.diagonal (fun j => (b j : ℂ)) * Uᴴ) * P) =
      ((∑ j, b j * ∑ i, Complex.normSq ((P * U) i j) : ℝ) : ℂ) := by
  let D := Matrix.diagonal (fun j => (b j : ℂ))
  change Matrix.trace ((U * D * Uᴴ) * P) = _
  have hprod : (P * U)ᴴ * (P * U) = Uᴴ * P * U := by
    rw [Matrix.conjTranspose_mul, hP, ← Matrix.mul_assoc (Uᴴ * P) P U,
      Matrix.mul_assoc Uᴴ P P, hPP]
  calc
    Matrix.trace ((U * D * Uᴴ) * P) = Matrix.trace ((U * D) * (Uᴴ * P)) := by
      rw [Matrix.mul_assoc]
    _ = Matrix.trace (D * (Uᴴ * P * U)) := by
      simpa only [Matrix.mul_assoc] using
        (Matrix.trace_mul_cycle D (Uᴴ * P) U).symm
    _ = ((∑ j, b j * ∑ i, Complex.normSq ((P * U) i j) : ℝ) : ℂ) := by
      rw [← hprod]
      simp only [Matrix.trace, D, Matrix.diag_apply, Matrix.diagonal_mul]
      rw [Complex.ofReal_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [Complex.ofReal_mul, col_normSq_eq]

/-- For two matrices with nonnegative spectra given in spectral coordinates and an orthogonal
projection that tests them with equal priors, the test error is at least one quarter
of the overlap of the two associated classical laws, as in Eq. (12). The first
matrix is diagonal in the chosen coordinates and (U) changes to the second basis. -/
theorem projection_error_ge_classical_overlap
    (a b : I → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (P U : Matrix I I ℂ) (hU : U ∈ Matrix.unitaryGroup I ℂ)
    (hP : Pᴴ = P) (hPP : P * P = P) :
    (1 / 4 : ℝ) * (∑ i, ∑ j, min (a i * Complex.normSq (U i j))
      (b j * Complex.normSq (U i j))) ≤
    (1 / 2 : ℝ) * ((Matrix.trace (Matrix.diagonal (fun i => (a i : ℂ)) * P)).re +
      (Matrix.trace (U * Matrix.diagonal (fun j => (b j : ℂ)) * Uᴴ * (1 - P))).re) := by
  have hQc : (1 - P)ᴴ = 1 - P := by rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP]
  have hQQ : (1 - P) * (1 - P) = 1 - P := by
    rw [sub_mul, mul_sub P, one_mul, mul_one, hPP, sub_self, sub_zero]
  have hsum : (P * U) + (1 - P) * U = U := by
    rw [← add_mul, show P + (1 - P) = 1 by abel, one_mul]
  have hadd (i j : I) : (P * U) i j + ((1 - P) * U) i j = U i j :=
    congrArg (fun M : Matrix I I ℂ => M i j) hsum
  have hcomp := quarter_classical_overlap_le (Finset.univ : Finset (I × I))
    (fun k => a k.1) (fun k => b k.2) (fun k => (P * U) k.1 k.2)
    (fun k => ((1 - P) * U) k.1 k.2) (fun k _ => ha k.1) (fun k _ => hb k.2)
  simp only [Fintype.sum_prod_type, hadd] at hcomp
  rw [trace_diagonal_projection a P U hU hP hPP,
    trace_rotated_diagonal_projection b (1 - P) U hQc hQQ,
    Complex.ofReal_re, Complex.ofReal_re]
  have hrewrite :
      (∑ i, ∑ j, (a i * Complex.normSq ((P * U) i j) +
        b j * Complex.normSq (((1 - P) * U) i j))) =
      (∑ i, a i * ∑ j, Complex.normSq ((P * U) i j)) +
        ∑ j, b j * ∑ i, Complex.normSq (((1 - P) * U) i j) := by
    simp only [Finset.sum_add_distrib, Finset.mul_sum]
    rw [Finset.sum_comm (f := fun i j => b j * Complex.normSq (((1 - P) * U) i j))]
  rwa [hrewrite] at hcomp

end QatlibQuantumMeasurement.Papers.NussCher09
