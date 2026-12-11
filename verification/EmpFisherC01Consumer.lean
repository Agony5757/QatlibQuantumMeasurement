import QatlibQuantumMeasurement.Papers.LocalSICTomo24.EmpiricalRank
import QatlibQuantumMeasurement.Papers.LocalSICTomo24.PhysicalFisher
import QatlibQuantumMeasurement.Papers.Rehacek13.SimplexInverse
import QatlibQuantumMeasurement.Papers.YueGeZheng16.QFIMDet
import QatlibQuantumMeasurement.Papers.Yu21.SamePurity

open QatlibQuantumMeasurement.Papers
open LocalSICTomo24 MeasureTheory

#check Rehacek13.fisherMatrix_mul_covarianceMatrix
#check YueGeZheng16.det_qfim_ne_zero_iff
#check Yu21.superfidelity_equal_purity

example (C : Fin 2 → Unit → Bool → Matrix Unit Unit ℂ)
    (hz : 0 < (mpdoRaw C).trace.re) (ε : ℝ) (hε : 0 < ε) :
    (mpdoShotLaw 2 C hz).real {x | ∃ j k, ε ≤ |mpdoEmpFisher C x j k - mpdoFisher C j k|} ≤
      (∑ j, ∑ k, mpdoFisherVar C j k) / (2 * ε ^ 2) :=
  mpdoEmpFisher_all_tail 2 C (by decide) hz ε hε

example (C : Fin 2 → Unit → Bool → Matrix Unit Unit ℂ)
    (dirs : Fin 2 → (Fin 2 × KrausAxis Unit Unit)) (w : Fin 2 → Fin 4) :
    Matrix.det (fun j k =>
      mpdoEmpFisher C (fun _ : Fin 1 => w) (dirs j) (dirs k) : Matrix (Fin 2) (Fin 2) ℝ) = 0 :=
  empFisher_one_shot_det (fun a j => mpdoScore C a (dirs j)) w
