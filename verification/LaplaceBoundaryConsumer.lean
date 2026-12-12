import QatlibQuantumMeasurement.Papers.LaplaceQST16.LinearBoundary

open Filter QatlibQuantumMeasurement.Papers.LaplaceQST16
open scoped Topology

example :
    Tendsto (fun N : ℝ => (2 * N) ^ 3 * normalMoment 2 2 N) atTop (𝓝 (2 : ℝ)) := by
  simpa using tendsto_normal_moment (m := 2) (a := 2) (by norm_num)

example :
    6 ^ (4 : ℕ) * normalMoment 3 2 3 = ∫ t in (0 : ℝ)..6, t ^ (3 : ℕ) * Real.exp (-t) := by
  have h := scaled_normal_moment 3 2 3 (by norm_num)
  norm_num at h ⊢
  exact h
