import QatlibQuantumMeasurement.Papers.TimeDomain20.TimeDomainQST
import Mathlib.Tactic.NormNum

open QatlibQuantumMeasurement.Papers.TimeDomain20

/-- One balanced sample, followed by a sample with only the second unitary. -/
private noncomputable def sampleWeights : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(1 / 2 : ℝ), (1 / 2 : ℝ); 0, 1]

private example (U : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
    (M ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    sampleWeights⁻¹.mulVec (sampledReadout sampleWeights U M ρ) =
      fun a => (virtualEffect U M a * ρ).trace.re := by
  have hdet : sampleWeights.det ≠ 0 := by
    norm_num [sampleWeights, Matrix.det_fin_two]
  exact recover_virtual sampleWeights U M ρ hdet
