module

import QatlibQuantumMeasurement.Papers.OptOscNet16.ModeReconstruction
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace QatlibQuantumMeasurement.Verification.OptOscNet16

open Matrix QatlibQuantumMeasurement.Papers.OptOscNet16
open scoped Kronecker BigOperators

private noncomputable def scale : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)

private def annihilator : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]

private noncomputable def position : Matrix (Fin 2) (Fin 2) ℂ := normalQuadrature annihilator 0

private theorem position_matrix : position = scale • !![0, 1; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [position, normalQuadrature, annihilator, scale, Matrix.conjTranspose_apply, Matrix.smul_apply]

private noncomputable def cavityMomentum : Matrix (Fin 2) (Fin 2) ℂ :=
  scale • !![0, -Complex.I; Complex.I, 0]

private def vacuum : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]

private noncomputable def bell : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun x y => if x.1 = x.2 ∧ y.1 = y.2 then 1 / 2 else 0

private noncomputable def modes : Fin 2 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ![position ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ), (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ position]

private theorem scale_sq : scale ^ 2 = 1 / 2 := by
  calc
    _ = ((1 / 2 : ℝ) : ℂ) := by
      rw [scale, ← Complex.ofReal_pow, Complex.ofReal_inj,
        div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    _ = _ := by norm_num

private theorem vacuumTrace : vacuum.trace = 1 := by
  simp [vacuum, Matrix.trace, Fin.sum_univ_two]

private theorem bellTrace : bell.trace = 1 := by
  norm_num [bell, Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_two]

private theorem vacuumCentered : (vacuum * cavityMomentum).trace = 0 := by
  simp [vacuum, cavityMomentum, Matrix.trace, Fin.sum_univ_two]

private theorem vacuumVariance : (vacuum * cavityMomentum ^ 2).trace = 1 / 2 := by
  have hp : cavityMomentum ^ 2 = (scale ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [pow_two, cavityMomentum, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_two]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two,
      Complex.I_mul_I]
  rw [hp, scale_sq, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_one, vacuumTrace, smul_eq_mul, mul_one]

private theorem modesCommute : Commute (modes 0) (modes 1) := by
  change Commute (position ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))
    ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ position)
  show _ * _ = _ * _
  simp [← Matrix.mul_kronecker_mul]

private theorem bellCross : (bell * (modes 0 * modes 1)).trace = 1 / 2 := by
  have hModes : modes 0 * modes 1 = position ⊗ₖ position := by
    simp [modes, ← Matrix.mul_kronecker_mul]
  rw [hModes, ← scale_sq]
  simp [bell, position_matrix, Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

/-- The two-mode Bell state's positive oscillator cross moment is recovered
from the three phase-fixed cavity readouts, including the vacuum correction. -/
theorem bellCrossFromThreeReadouts :
    (readoutMoment vacuum bell cavityMomentum modes (pairSetting 0 1) 2 -
      readoutMoment vacuum bell cavityMomentum modes (singleSetting 0) 2 -
      readoutMoment vacuum bell cavityMomentum modes (singleSetting 1) 2 +
      1 / 2) / 2 = 1 / 2 := by
  have h := (reconstruct_commuting_modes vacuum bell cavityMomentum modes 0 1 vacuumTrace
    bellTrace vacuumCentered modesCommute).symm
  rw [vacuumVariance] at h
  exact h.trans bellCross

end QatlibQuantumMeasurement.Verification.OptOscNet16
