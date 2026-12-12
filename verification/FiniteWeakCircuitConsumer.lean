import QatlibQuantumMeasurement.Papers.WeakCircuit16.FiniteResponse

open QatlibQuantumMeasurement.Papers.WeakCircuit16

example : currentMoment 1 0 2 (1 / 2) / postMass (1 / 2) 2 (1 / 2) = -(5 / 7) := by
  norm_num [currentMoment, postMass, Complex.normSq_apply, Complex.div_re,
    Complex.div_im, Complex.mul_re, Complex.mul_im]

example : (1 - weakValue 2 (1 / 2)) / (1 + weakValue 2 (1 / 2)) = (1 / 4 : ℂ) := by
  rw [branch_ratio (by norm_num : (2 : ℂ) ≠ 0) (by norm_num)]
  norm_num
