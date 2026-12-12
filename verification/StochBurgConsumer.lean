module

import QatlibQuantumMeasurement.Papers.StochMLE22.BurgStep

namespace QatlibQuantumMeasurement.Verification.StochMLE22

open Matrix QatlibQuantumMeasurement.Papers.StochMLE22
open scoped ComplexOrder

private noncomputable def ρ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1 / 2, 1 / 2]

private def A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 0]

private noncomputable def lam : Fin 2 → ℝ := ![1 / 2, 2]

private abbrev U : Matrix.unitaryGroup (Fin 2) ℂ := 1

private theorem likelihood : (A * ρ).trace = 1 / 2 := by
  norm_num [A, ρ, Matrix.diagonal_mul_diagonal, Fin.sum_univ_two]

private theorem correct_diagonalization : mirrorMatrix (3 / 4) A ρ = spectralMatrix U lam := by
  have hInv : ρ⁻¹ = Matrix.diagonal ![2, 2] := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [ρ, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
  rw [mirrorMatrix, likelihoodGradient, likelihood, hInv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [spectralMatrix, Unitary.conjStarAlgAut_apply, A, lam, Matrix.diagonal_apply, smul_eq_mul]

private theorem root_domain : Admissible lam 1 := by
  intro i
  fin_cases i <;> norm_num [lam]

private theorem updated_weights : weights lam 1 = ![2 / 3, 1 / 3] := by
  funext i
  fin_cases i <;> norm_num [weights, lam]

private theorem root_value : weightSum lam 1 = 1 := by
  rw [weightSum, updated_weights]
  norm_num [Fin.sum_univ_two]

/-- One Burg step from I/2 using the |0⟩ outcome and step size 3/4
gives the trace-one diagonal state with probabilities 2/3 and 1/3.
It decreases the actual mirror objective relative to retaining I/2. -/
theorem qubitStep :
    weights lam 1 = ![2 / 3, 1 / 3] ∧ (spectralMatrix U (weights lam 1)).PosDef ∧
    (spectralMatrix U (weights lam 1)).trace = 1 ∧
    mirrorObjective (3 / 4) A ρ (spectralMatrix U (weights lam 1)) < mirrorObjective (3 / 4) A ρ ρ := by
  have hupdate := spectral_update U lam 1 root_domain root_value
  refine ⟨updated_weights, hupdate.1, hupdate.2.1, ?_⟩
  have hρ : ρ = spectralMatrix U (fun _ => (1 / 2 : ℝ)) := by
    simp [ρ, spectralMatrix]
  conv_rhs => rw [show mirrorObjective (3 / 4) A ρ ρ =
      mirrorObjective (3 / 4) A ρ (spectralMatrix U (fun _ => (1 / 2 : ℝ))) from congrArg _ hρ]
  refine mirror_spectral_minimum _ A ρ U lam _ correct_diagonalization 1 root_domain root_value
    (fun _ => by norm_num) (by norm_num [Fin.sum_univ_two]) ?_
  intro h
  have h₀ := congrFun (h.trans updated_weights) (0 : Fin 2)
  norm_num at h₀

end QatlibQuantumMeasurement.Verification.StochMLE22
