import QatlibQuantumMeasurement.Papers.PhaseDamp15.TimedObservations

open Matrix QatlibQuantumMeasurement.Papers.PhaseDamp15
open scoped Matrix

private noncomputable def state : Qubit :=
  !![(3 / 4 : ℂ), Complex.I / 4; -Complex.I / 4, (1 / 4 : ℂ)]

example : firstReading 1 state = 0 := by
  norm_num [firstReading_eq, state, σx, Matrix.trace_fin_two]
  ring

example : secondReading (1 / 2) state = 1 / 4 := by
  rw [secondReading_eq]
  have h := Complex.I_mul_I
  simp [state, σy, σz, Matrix.trace_fin_two]
  linear_combination (norm := ring_nf) h / 4

example : state = (1 / 2 : ℂ) • (1 + firstReading 1 state • σx +
    ((secondReading (1 / 2) state - secondReading 1 state) / (1 / 2 - 1)) • σy +
    ((secondReading 1 state * (1 / 2) - secondReading (1 / 2) state) / (1 / 2 - 1)) • σz) := by
  apply reconstruct
  · norm_num [state, Matrix.trace_fin_two]
  · norm_num
