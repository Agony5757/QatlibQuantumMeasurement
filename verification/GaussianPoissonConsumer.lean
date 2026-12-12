import QatlibQuantumMeasurement.Papers.GaussJam26.PoissonTrace

open Matrix QatlibQuantumMeasurement.Papers.GaussJam26

example : (rotatedCovariance 3 0 + seedCovariance 3)⁻¹.trace = 5 / 3 := by
  rw [trace_inverse_covariance_sum (by norm_num) (by norm_num)]
  norm_num [diskRadius]

example :
    (rotatedCovariance 3 (Real.pi / 2) + seedCovariance 3)⁻¹.trace = 3 / 5 := by
  rw [trace_inverse_covariance_sum (by norm_num) (by norm_num)]
  have hθ : 2 * (Real.pi / 2) = Real.pi := by ring
  rw [hθ, Real.cos_pi]
  norm_num [diskRadius]

example :
    (((rotatedCovariance 2 1 + seedCovariance 3)⁻¹) * rotatedCovariance 2 1).trace = 1 :=
  trace_inverse_mul_source (by norm_num) (by norm_num) _

example :
    Real.pi⁻¹ *
      (∫ θ in (0 : ℝ)..Real.pi, (rotatedCovariance 2 θ + seedCovariance 3)⁻¹.trace) = 1 :=
  average_trace_inverse_covariance_sum (by norm_num) (by norm_num)
