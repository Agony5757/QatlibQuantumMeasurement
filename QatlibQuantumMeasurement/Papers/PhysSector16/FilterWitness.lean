module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Basic.Complex.BigOperators
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.PhysSector16

open Matrix
open scoped BigOperators

variable {d J K : Type*} [Fintype d] [Fintype J] [Fintype K]

/-- Born probability for each effect of the supplied POVM. -/
def born (ρ : Matrix d d ℂ) (effects : J → Matrix d d ℂ) (j : J) : ℝ :=
  (ρ * effects j).trace.re

/-- The filter operator in Eq. (A1). Its weight is real for each outcome. -/
def filterOperator (effects : J → Matrix d d ℂ) (y : J → ℝ) : Matrix d d ℂ :=
  ∑ j, (y j : ℂ) • effects j

/-- The expected value of the measured filter statistic (A2) is the
physical expectation of the filter operator (A1). -/
theorem filter_expectation (ρ : Matrix d d ℂ) (effects : J → Matrix d d ℂ) (y : J → ℝ) :
    (ρ * filterOperator effects y).trace.re = ∑ j, y j * born ρ effects j := by
  simp [filterOperator, born, Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum,
    Matrix.trace_smul, Complex.mul_re]

/-- The real measurement matrix C of Eq. (1) against the supplied physical
basis operators. -/
def measurementEntry (Γ : K → Matrix d d ℂ) (effects : J → Matrix d d ℂ) (j : J) (k : K) : ℝ :=
  (Γ k * effects j).trace.re

/-- Each basis coordinate's coefficient after applying the actual filter. -/
def filteredColumn (Γ : K → Matrix d d ℂ) (effects : J → Matrix d d ℂ) (y : J → ℝ) (k : K) : ℝ :=
  ∑ j, y j * measurementEntry Γ effects j k

/-- For the supplied basis expansion, the mean has the filtered
column coefficients specified by Eqs. (2) and (A3). -/
theorem filter_basis_expansion (ρ : Matrix d d ℂ) (effects : J → Matrix d d ℂ)
    (Γ : K → Matrix d d ℂ) (x : K → ℝ) (y : J → ℝ)
    (hρ : ρ = ∑ k, (x k : ℂ) • Γ k) :
    (ρ * filterOperator effects y).trace.re = ∑ k, x k * filteredColumn Γ effects y k := by
  rw [filter_expectation, hρ]
  simp only [born, Finset.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul,
    Complex.re_sum, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [filteredColumn, measurementEntry, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- A solution to the trial-sector equations in (A3) has zero mean
for every state supported on the selected basis coordinates. -/
theorem filter_zero_on_sector (ρ : Matrix d d ℂ) (effects : J → Matrix d d ℂ)
    (Γ : K → Matrix d d ℂ) (x : K → ℝ) (y : J → ℝ) (sector : Finset K)
    (hρ : ρ = ∑ k, (x k : ℂ) • Γ k)
    (hZero : ∀ k ∈ sector, filteredColumn Γ effects y k = 0)
    (hSupport : ∀ k ∉ sector, x k = 0) :
    (ρ * filterOperator effects y).trace.re = 0 := by
  rw [filter_basis_expansion ρ effects Γ x y hρ]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : k ∈ sector
  · rw [hZero k hk, mul_zero]
  · rw [hSupport k hk, zero_mul]

variable [DecidableEq d]

/-- The diagonal Fock-basis effects in Sec. III from the supplied real
response table used for the filtration. -/
def diagonalEffects (C : J → d → ℝ) (j : J) : Matrix d d ℂ :=
  diagonal (fun k => (C j k : ℂ))

/-- The projector on the Fock levels omitted from the candidate sector. -/
def omittedProjector (sector : Finset d) : Matrix d d ℂ :=
  diagonal (fun k => if k ∈ sector then 0 else 1)

/-- The omitted-level operator is Hermitian and idempotent. -/
theorem omittedProjector_isProjection (sector : Finset d) :
    (omittedProjector sector)ᴴ = omittedProjector sector ∧
      omittedProjector sector * omittedProjector sector = omittedProjector sector := by
  constructor
  · rw [omittedProjector, Matrix.diagonal_conjTranspose]
    congr 1
    funext k
    simp only [Pi.star_apply]
    by_cases hk : k ∈ sector <;> simp [hk]
  · rw [omittedProjector, Matrix.diagonal_mul_diagonal]
    congr 1
    funext k
    by_cases hk : k ∈ sector <;> simp [hk]

omit [Fintype d] in
/-- When the diagonal filter has unit coefficient on every omitted level,
Eq. (2) identifies the actual complement projector. -/
theorem diagonal_filter_projector (C : J → d → ℝ) (y : J → ℝ) (sector : Finset d)
    (h : ∀ k, ∑ j, y j * C j k = if k ∈ sector then 0 else 1) :
    filterOperator (diagonalEffects C) y = omittedProjector sector := by
  ext i k
  by_cases hik : i = k
  · subst k
    simp only [filterOperator, diagonalEffects, omittedProjector, Matrix.sum_apply,
      Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul]
    simp_rw [← Complex.ofReal_mul]
    rw [← Complex.ofReal_sum, h i]
    by_cases hi : i ∈ sector <;> simp [hi]
  · simp [filterOperator, diagonalEffects, omittedProjector, Matrix.sum_apply, Matrix.smul_apply, hik]

/-- The normalized-complement version of the diagonal filter returns the
total omitted population and therefore has no sign cancellation on states. -/
theorem diagonal_filter_population (ρ : Matrix d d ℂ) (C : J → d → ℝ) (y : J → ℝ)
    (sector : Finset d) (h : ∀ k, ∑ j, y j * C j k = if k ∈ sector then 0 else 1) :
    (ρ * filterOperator (diagonalEffects C) y).trace.re =
      ∑ k ∈ Finset.univ.filter (fun k => k ∉ sector), (ρ k k).re := by
  rw [diagonal_filter_projector C y sector h, omittedProjector, Matrix.trace, Complex.re_sum,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_diagonal]
  by_cases hk : k ∈ sector <;> simp [hk]

end QatlibQuantumMeasurement.Papers.PhysSector16
