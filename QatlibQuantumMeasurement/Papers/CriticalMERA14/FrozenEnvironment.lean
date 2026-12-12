module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.CriticalMERA14

open Matrix
open scoped BigOperators

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The real frozen-environment objective from the disentangler update
in Sec. II, Eq. (4). The supplied environment includes both neighbors. -/
def frozenObjective (Γ : Matrix n n ℂ) (U : Matrix.unitaryGroup n ℂ) : ℝ :=
  (U.val * Γ).trace.re

/-- The admissible gate returned for environment singular vectors N and M,
with the convention Γ = N S M† in the source. -/
def svdUpdate (N M : Matrix.unitaryGroup n ℂ) : Matrix.unitaryGroup n ℂ :=
  M * N⁻¹

private theorem objective_svd (Γ : Matrix n n ℂ) (N M U : Matrix.unitaryGroup n ℂ)
    (s : n → ℝ) (hΓ : Γ = N.val * diagonal (fun i => (s i : ℂ)) * M.valᴴ) :
    frozenObjective Γ U = ∑ i, s i * (((M⁻¹ * U * N : Matrix.unitaryGroup n ℂ).val) i i).re := by
  let D := diagonal (fun i => (s i : ℂ))
  have hTrace : (U.val * Γ).trace = ((M.valᴴ * U.val * N.val) * D).trace := by
    rw [hΓ]
    calc
      _ = ((U.val * N.val * D) * M.valᴴ).trace := by simp only [D, Matrix.mul_assoc]
      _ = (M.valᴴ * (U.val * N.val * D)).trace := Matrix.trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [frozenObjective, hTrace, Matrix.trace, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply, Matrix.mul_diagonal]
  simp [Matrix.UnitaryGroup.inv_val,
    Matrix.star_eq_conjTranspose, Complex.mul_re, mul_comm]

/-- For a frozen environment with a supplied SVD, the update achieves the
sum of the singular values in the source's linearized objective. -/
theorem frozenObjective_update (Γ : Matrix n n ℂ) (N M : Matrix.unitaryGroup n ℂ)
    (s : n → ℝ) (hΓ : Γ = N.val * diagonal (fun i => (s i : ℂ)) * M.valᴴ) :
    frozenObjective Γ (svdUpdate N M) = ∑ i, s i := by
  rw [objective_svd Γ N M _ s hΓ]
  have hW : M⁻¹ * svdUpdate N M * N = 1 := by simp [svdUpdate]
  simp [hW]

/-- The Eq. (4) frozen-environment SVD step is optimal over every unitary
gate. The environment is held fixed on both sides of this inequality. -/
theorem frozenObjective_le_update (Γ : Matrix n n ℂ) (N M : Matrix.unitaryGroup n ℂ)
    (s : n → ℝ) (hΓ : Γ = N.val * diagonal (fun i => (s i : ℂ)) * M.valᴴ)
    (hs : ∀ i, 0 ≤ s i) (U : Matrix.unitaryGroup n ℂ) :
    frozenObjective Γ U ≤ frozenObjective Γ (svdUpdate N M) := by
  rw [objective_svd Γ N M U s hΓ, frozenObjective_update Γ N M s hΓ]
  apply Finset.sum_le_sum
  intro i _
  have h := (Complex.re_le_norm ((M⁻¹ * U * N : Matrix.unitaryGroup n ℂ).val i i)).trans
    (entry_norm_bound_of_unitary (M⁻¹ * U * N : Matrix.unitaryGroup n ℂ).property i i)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left h (hs i)

end QatlibQuantumMeasurement.Papers.CriticalMERA14
