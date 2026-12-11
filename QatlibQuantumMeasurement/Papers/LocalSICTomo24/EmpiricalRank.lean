module

public import QatlibQuantumMeasurement.Papers.LocalSICTomo24.EmpiricalFisher
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.LocalSICTomo24

/-- With one shot, the empirical Fisher matrix on two parameter coordinates
is the outer product of one score vector and has zero determinant. -/
theorem empFisher_one_shot_det {W : Type*} (s : W → Fin 2 → ℝ) (w : W) :
    Matrix.det (fun j k => empFisher s (fun _ : Fin 1 => w) j k : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
  let F : Matrix (Fin 2) (Fin 2) ℝ := fun j k => empFisher s (fun _ : Fin 1 => w) j k
  change F.det = 0
  rw [Matrix.det_fin_two]
  simp [F, empFisher, empMean]
  ring

end QatlibQuantumMeasurement.Papers.LocalSICTomo24
