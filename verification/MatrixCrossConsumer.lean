import QatlibQuantumMeasurement.Papers.TTCrossQST22.MatrixCross
import Mathlib.Analysis.Complex.Basic

open QatlibQuantumMeasurement.Papers.TTCrossQST22

private example (A : Matrix (Fin 2) (Fin 3) ℂ)
    (hdet : IsUnit (A.submatrix (fun _ : Fin 1 => 1) (fun _ : Fin 1 => 2)).det)
    (hrank : (A.submatrix (fun _ : Fin 1 => 1) (fun _ : Fin 1 => 2)).rank = A.rank) :
    A = A.submatrix id (fun _ : Fin 1 => 2) *
      (A.submatrix (fun _ : Fin 1 => 1) (fun _ : Fin 1 => 2))⁻¹ *
      A.submatrix (fun _ : Fin 1 => 1) id :=
  cross_exact A (fun _ : Fin 1 => 1) (fun _ : Fin 1 => 2) hdet hrank
