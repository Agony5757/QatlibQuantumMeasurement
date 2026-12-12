import QatlibQuantumMeasurement.Papers.PetzSmooth25.FiniteSmoothing

open Matrix QatlibQuantumMeasurement.Papers.PetzSmooth25
open scoped Matrix

private def scalarLift (r : ℝ) : Matrix (Fin 1) (Fin 1) ℂ :=
  Matrix.scalar (Fin 1) (r : ℂ)

private theorem lift_mul (a b : ℝ) : scalarLift a * scalarLift b = scalarLift (a * b) := by
  rw [scalarLift, scalarLift, scalarLift, Complex.ofReal_mul, map_mul]

private theorem lift_adjoint (r : ℝ) : (scalarLift r)ᴴ = scalarLift r := by
  ext i j
  fin_cases i
  fin_cases j
  simp [scalarLift, Matrix.scalar_apply, Matrix.conjTranspose_apply]

private theorem lift_one : scalarLift 1 = 1 := by simp [scalarLift]

private theorem trace_lift (r : ℝ) : (scalarLift r).trace = (r : ℂ) := by
  simp [scalarLift, Matrix.trace, Matrix.scalar_apply]

private noncomputable def run : List (ConditionalStep (Fin 1) Unit) :=
  [⟨fun _ => scalarLift (1 / 2), scalarLift (1 / 2), scalarLift 2⟩,
   ⟨fun _ => scalarLift (1 / 2), scalarLift (1 / 4), scalarLift 4⟩]

private theorem run_consistent : consistent (scalarLift 1) run := by
  norm_num [run, consistent, forward, lift_mul, lift_adjoint, lift_one]

example : (backwardSmooth (scalarLift 1) run).trace = (1 / 16 : ℂ) := by
  rw [backwardSmooth_eq _ _ run_consistent, record_smoothing_trace _ _ _ rfl]
  norm_num [run, recordForward, forward, lift_mul, lift_adjoint, trace_lift]
