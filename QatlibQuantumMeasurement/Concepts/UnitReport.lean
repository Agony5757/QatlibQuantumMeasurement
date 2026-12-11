module

public import Mathlib.Analysis.InnerProductSpace.Basic

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Concepts.UnitReport

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Align a report with its target vector, using the supplied direction at zero. -/
noncomputable def aligned (default target : E) : E :=
  by
    classical
    exact if target = 0 then default else ‖target‖⁻¹ • target

/-- Alignment preserves unit length when the fallback direction has unit length. -/
theorem norm_aligned {default : E} (h : ‖default‖ = 1) (target : E) :
    ‖aligned default target‖ = 1 := by
  classical
  unfold aligned
  split_ifs with ht
  · exact h
  · rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg target)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr ht)

/-- The aligned direction attains the Cauchy–Schwarz bound for the real inner product. -/
theorem inner_aligned (default target : E) :
    inner ℝ (aligned default target) target = ‖target‖ := by
  classical
  unfold aligned
  split_ifs with ht
  · simp [ht]
  · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr ht), one_mul]

/-- A unit report has inner product with its target at most the target's norm. -/
theorem inner_le {report target : E} (h : ‖report‖ = 1) :
    inner ℝ report target ≤ ‖target‖ := by
  simpa only [h, one_mul] using real_inner_le_norm report target

end QatlibQuantumMeasurement.Concepts.UnitReport
