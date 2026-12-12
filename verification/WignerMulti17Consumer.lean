module

import QatlibQuantumMeasurement.Papers.WignerMulti17.BilinearSampling

open QatlibQuantumMeasurement.Papers.WignerMulti17

private noncomputable def northState : TwoSpin := Matrix.single (0, 0) (0, 0) 1

/-- The Eq. (12) quadrupole readout of the computational state `|00⟩` at the north pole. -/
example : detectedSample 2 0 0 northState =
    (sphericalScale 2 : ℂ) / (Real.sqrt 6 : ℂ) := by
  rw [← axialSample_eq_detectedSample]
  have hzero (a : Axis) : rotation a 0 = 1 := by simp [rotation]
  have hnorth : commonRotation 0 0 = 1 := by
    simp [commonRotation, hzero]
  unfold axialSample northState
  rw [hnorth]
  simp [conjugate, Matrix.trace_single_mul]
  norm_num [axial, weight, cartesianTerm, cartesian, pauli, Fin.sum_univ_succ,
    Matrix.smul_apply, Matrix.kronecker_apply]
  ring

/-- The bilinear rank-one signal can use the two transverse Table V detection settings at
an explicit nonzero spherical direction. -/
example : detectedSample 1 (Real.pi / 2) (Real.pi / 2) northState =
    axialSample 1 (Real.pi / 2) (Real.pi / 2) northState :=
  (axialSample_eq_detectedSample _ _ _ _).symm
