module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.NgTrine12

/-- First Cartesian trine outcome probability. -/
noncomputable def p0 (x : ℝ) : ℝ := (1 + x) / 3

/-- Second Cartesian trine outcome probability. -/
noncomputable def p1 (x z : ℝ) : ℝ :=
  (1 - x / 2 + Real.sqrt 3 * z / 2) / 3

/-- Third Cartesian trine outcome probability. -/
noncomputable def p2 (x z : ℝ) : ℝ :=
  (1 - x / 2 - Real.sqrt 3 * z / 2) / 3

/-- The sum of the squared Cartesian trine probabilities is
`1 / 3 + (x ^ 2 + z ^ 2) / 6`. -/
theorem sum_sq_p (x z : ℝ) :
    p0 x ^ 2 + p1 x z ^ 2 + p2 x z ^ 2 =
      1 / 3 + (x ^ 2 + z ^ 2) / 6 := by
  unfold p0 p1 p2
  have hsqrt : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith [hsqrt]

/-- On the unit disk `x ^ 2 + z ^ 2 ≤ 1`, the sum of the squared Cartesian
trine probabilities is at most `1 / 2`. -/
theorem sum_sq_p_le_half (x z : ℝ) (hdisk : x ^ 2 + z ^ 2 ≤ 1) :
    p0 x ^ 2 + p1 x z ^ 2 + p2 x z ^ 2 ≤ 1 / 2 := by
  rw [sum_sq_p]
  nlinarith

end QatlibQuantumMeasurement.Papers.NgTrine12
