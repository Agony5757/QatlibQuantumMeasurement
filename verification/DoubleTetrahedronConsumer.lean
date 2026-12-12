module

import QatlibQuantumMeasurement.Papers.Wigner2Qubit08.DoubleTetrahedron

open scoped Kronecker
open QatlibQuantumMeasurement.Papers.Wigner2Qubit08
open QatlibQuantumMeasurement.Papers.RehacekMin04

private noncomputable def maximallyMixed : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (1 / 4 : ℂ) • 1

private theorem mixed_trace : maximallyMixed.trace = 1 := by
  norm_num [maximallyMixed, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]

private theorem local_trace (k : Fin 4) : (detectorEffect k).trace = 1 / 2 := by
  norm_num [detectorEffect, tetraPOVM, Matrix.trace_smul, blochOp_trace, smul_eq_mul]

private theorem mixed_joint (k l : Fin 4) : jointBorn maximallyMixed k l = 1 / 16 := by
  rw [jointBorn, maximallyMixed, Matrix.smul_mul, one_mul, Matrix.trace_smul,
    Matrix.trace_kronecker, local_trace, local_trace]
  norm_num

/-- For the maximally mixed state, the Wigner readout has sixteen equal
coefficients, each of weight one sixteenth. -/
private theorem mixed_wigner (k l : Fin 4) : doubleWigner maximallyMixed k l = 1 / 16 := by
  have ha : aliceMarginal maximallyMixed k = 1 / 4 := by
    norm_num [aliceMarginal, mixed_joint, nsmul_eq_mul]
  have hb : bobMarginal maximallyMixed l = 1 / 4 := by
    norm_num [bobMarginal, mixed_joint, nsmul_eq_mul]
  rw [doubleWigner_eq11 maximallyMixed mixed_trace k l ha hb, mixed_joint]
  norm_num
