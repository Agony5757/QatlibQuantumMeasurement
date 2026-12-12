import QatlibQuantumMeasurement.Papers.ReducedTomo16.MarginalAmbiguity

open Matrix QatlibQuantumMeasurement.Papers.ReducedTomo16
open scoped Kronecker

private def left0 : Bool × Bool := (false, false)
private def left1 : Bool × Bool := (true, true)

private noncomputable def positiveBranch : Matrix ((Bool × Bool) × (Bool × Bool))
    ((Bool × Bool) × (Bool × Bool)) ℂ :=
  ghz left0 left1 left0 left1 (1 / Real.sqrt 2) (1 / Real.sqrt 2)

private noncomputable def negativeBranch : Matrix ((Bool × Bool) × (Bool × Bool))
    ((Bool × Bool) × (Bool × Bool)) ℂ :=
  ghz left0 left1 left0 left1 (1 / Real.sqrt 2) (-(1 / Real.sqrt 2))

example : positiveBranch.traceRight = negativeBranch.traceRight :=
  ghz_sign_hidden left0 left1 (by decide) _ _

example : positiveBranch ≠ negativeBranch := by
  intro h
  have entry := congrFun (congrFun h (left0, left0)) (left1, left1)
  have hsqrt : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)
  have hentry : (2 : ℂ) * (1 / (Real.sqrt 2 : ℂ)) ^ 2 = 0 := by
    simp [positiveBranch, negativeBranch, left0, left1, ghz, Matrix.kroneckerMap_apply] at entry
    linear_combination entry
  exact (mul_ne_zero (by norm_num) (pow_ne_zero _ (div_ne_zero one_ne_zero hsqrt))) hentry
