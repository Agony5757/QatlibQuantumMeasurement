module

import QatlibQuantumMeasurement.Papers.InlinePhoton18.FourDetectorLayout

open QatlibQuantumMeasurement.Papers.InlinePhoton18

/-- Four unresolved click detectors cannot reconstruct the advertised two-photon model. -/
example (B : Matrix (Coincidence 4 2) (Fin (parameterCount 2)) ℝ) :
    ¬ Function.Injective B.mulVecLin := by
  intro h
  have hbound := detector_bound (N := 2) (by decide) B h
  norm_num at hbound

private noncomputable def zigzagStart (q : Fin 2) : ℝ :=
  if q = 0 then 0 else revivalLength 1 (Real.sqrt 2) / 4

/-- At the printed optimal N=1 detuning and offset, the half-revival spacing repeats the rows. -/
example : ¬ Function.Injective (fourReadout 1 (Real.sqrt 2) zigzagStart) := by
  apply fourReadout_not_injective
  exact ne_of_gt (Real.sqrt_pos.2 (by nlinarith [sq_nonneg (Real.sqrt 2)]))

/-- The two physical sign states have the same count at the end of a quarter revival. -/
example : detectorCount 0 1 (Real.pi / 2) 0 (signState true) =
    detectorCount 0 1 (Real.pi / 2) 0 (signState false) :=
  resonant_signState_eq _ _ _

example : detectorCount 0 1 (Real.pi / 2) 0 (signState true) = (1 / 2 : ℂ) := by
  norm_num [detectorCount, analysisProjector, transfer, signState, Matrix.trace_fin_two,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMulVec, Complex.I_mul_I]
