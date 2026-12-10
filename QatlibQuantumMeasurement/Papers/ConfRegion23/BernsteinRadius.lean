module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.ConfRegion23

/-- The radius in Eq. (5) inverts the exponent in Eq. (3) in the single-setting
case (L = 2σ), with (u) proportional to the logarithmic confidence budget. -/
theorem bernstein_radius_exponent (u : ℝ) (hu : 0 ≤ u) :
    let ε := 3 * Real.sqrt u * (Real.sqrt u + Real.sqrt (u + 1))
    ε ^ 2 / (2 * (1 + 2 * ε / 3)) = 9 * u / 2 := by
  let t := Real.sqrt u
  let s := Real.sqrt (u + 1)
  let ε := 3 * t * (t + s)
  change ε ^ 2 / (2 * (1 + 2 * ε / 3)) = 9 * u / 2
  have ht : t ^ 2 = u := Real.sq_sqrt hu
  have hs : s ^ 2 = u + 1 := Real.sq_sqrt (add_nonneg hu zero_le_one)
  have hε : 0 ≤ ε :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg u))
      (add_nonneg (Real.sqrt_nonneg u) (Real.sqrt_nonneg (u + 1)))
  have hden : 0 < 1 + 2 * ε / 3 := by linarith
  have hrearrange : (t + s) ^ 2 = 1 + 2 * t * (t + s) := by
    nlinarith only [ht, hs]
  have hpoly : ε ^ 2 = 9 * u * (1 + 2 * ε / 3) := calc
    ε ^ 2 = 9 * t ^ 2 * (t + s) ^ 2 := by unfold ε; ring
    _ = 9 * u * (1 + 2 * ε / 3) := by rw [ht, hrearrange]; unfold ε; ring
  apply (div_eq_iff (ne_of_gt (mul_pos (by norm_num) hden))).mpr
  rw [hpoly]
  ring

end QatlibQuantumMeasurement.Papers.ConfRegion23
