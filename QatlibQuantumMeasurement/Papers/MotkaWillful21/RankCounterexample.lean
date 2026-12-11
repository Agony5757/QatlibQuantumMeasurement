module

public import QatlibQuantumMeasurement.Concepts.MoorePenrose
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix

namespace QatlibQuantumMeasurement.Papers.MotkaWillful21

open QatlibQuantumMeasurement.Concepts.MoorePenrose

/-- Pattern matrix of the counterexample. It has rank one, so it lacks full
column rank. -/
noncomputable def rankFailPattern : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 0]

/-- Probe matrix of the counterexample: the projection onto the first probe. -/
noncomputable def rankFailProbe : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]

/-- The Moore–Penrose inverse of the counterexample's pattern matrix. -/
noncomputable def rankFailPatternInv : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 0; 1 / 2, 0]

private theorem probe_sq : rankFailProbe * rankFailProbe = rankFailProbe := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [rankFailProbe, Matrix.mul_apply, Fin.sum_univ_two]

private theorem probe_conj : rankFailProbeᴴ = rankFailProbe := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [rankFailProbe, Matrix.conjTranspose_apply]

private theorem pattern_inv_one :
    rankFailPattern * rankFailPatternInv * rankFailPattern = rankFailPattern := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [rankFailPattern, rankFailPatternInv, Matrix.mul_apply, Fin.sum_univ_two]

private theorem pattern_inv_two :
    rankFailPatternInv * rankFailPattern * rankFailPatternInv = rankFailPatternInv := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [rankFailPattern, rankFailPatternInv, Matrix.mul_apply, Fin.sum_univ_two]

private theorem pattern_inv_three :
    (rankFailPattern * rankFailPatternInv)ᴴ = rankFailPattern * rankFailPatternInv := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [rankFailPattern, rankFailPatternInv, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply]

private theorem pattern_inv_four :
    (rankFailPatternInv * rankFailPattern)ᴴ = rankFailPatternInv * rankFailPattern := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [rankFailPattern, rankFailPatternInv, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply]

private theorem pattern_probe : rankFailPattern * rankFailProbe = rankFailProbe := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [rankFailPattern, rankFailProbe, Matrix.mul_apply, Fin.sum_univ_two]

private theorem probe_pattern_inv :
    rankFailProbe * rankFailPatternInv = (1 / 2 : ℝ) • rankFailProbe := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [rankFailPatternInv, rankFailProbe, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.smul_apply]

/-- Two matrices composed as Euclidean maps are the map of their product. -/
private theorem euclid_comp (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix.toEuclideanLin A ∘ₗ Matrix.toEuclideanLin B = Matrix.toEuclideanLin (A * B) :=
  (Matrix.toLpLin_mul_same 2 A B).symm

/-- The adjoint of a Euclidean matrix map is the map of the conjugate transpose. -/
private theorem euclid_adjoint (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (Matrix.toEuclideanLin A).adjoint = Matrix.toEuclideanLin Aᴴ :=
  (Matrix.toEuclideanLin_conjTranspose_eq_adjoint A).symm

/-- Eq. (2.8) needs the full-rank condition. For the rank-one pattern matrix
`!![1, 1; 0, 0]` and the probe projection `!![1, 0; 0, 0]`, the detector-first
inverse is the probe projection while the data-pattern inverse is half of it. -/
theorem reverseOrderNeedsRank :
    pinv (Matrix.toEuclideanLin rankFailPattern ∘ₗ
        pinv (Matrix.toEuclideanLin rankFailProbe)) ≠
      Matrix.toEuclideanLin rankFailProbe ∘ₗ pinv (Matrix.toEuclideanLin rankFailPattern) := by
  have hR : pinv (Matrix.toEuclideanLin rankFailProbe) = Matrix.toEuclideanLin rankFailProbe := by
    refine pinv_self ?_ ?_
    · rw [euclid_comp, probe_sq]
    · rw [euclid_adjoint, probe_conj]
  have hF : pinv (Matrix.toEuclideanLin rankFailPattern) =
      Matrix.toEuclideanLin rankFailPatternInv := by
    refine (pinv_unique ?_ ?_ ?_ ?_).symm
    · rw [euclid_comp, euclid_comp, ← Matrix.mul_assoc, pattern_inv_one]
    · rw [euclid_comp, euclid_comp, ← Matrix.mul_assoc, pattern_inv_two]
    · rw [euclid_comp, euclid_adjoint, pattern_inv_three]
    · rw [euclid_comp, euclid_adjoint, pattern_inv_four]
  rw [hR, hF]
  have hFR : Matrix.toEuclideanLin rankFailPattern ∘ₗ Matrix.toEuclideanLin rankFailProbe =
      Matrix.toEuclideanLin rankFailProbe := by
    rw [euclid_comp, pattern_probe]
  rw [hFR, hR]
  have hRX : Matrix.toEuclideanLin rankFailProbe ∘ₗ Matrix.toEuclideanLin rankFailPatternInv =
      Matrix.toEuclideanLin ((1 / 2 : ℝ) • rankFailProbe) := by
    rw [euclid_comp, probe_pattern_inv]
  rw [hRX]
  intro h
  have h' : rankFailProbe = (1 / 2 : ℝ) • rankFailProbe := Matrix.toEuclideanLin.injective h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h'
  norm_num [rankFailProbe, Matrix.smul_apply] at h00

end QatlibQuantumMeasurement.Papers.MotkaWillful21
