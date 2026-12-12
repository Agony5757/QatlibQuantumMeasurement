module

import QatlibQuantumMeasurement.Papers.CavityWeak17.AdjacentRecovery
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

namespace QatlibQuantumMeasurement.Verification.CavityWeak17

open QatlibQuantumMeasurement.Papers.CavityWeak17
open QatlibQuantumMeasurement.Papers.WeakMeasQST12
open Matrix
open scoped Matrix

private noncomputable def α : Fin 2 → ℂ := ![1, 3 / 5]
private noncomputable def β : Fin 2 → ℂ := ![0, -(4 / 5) * Complex.I]
private noncomputable def c : Fin 2 → ℂ := ![3 / 5, (4 / 5) * Complex.I]

private theorem cNormalized : squaredNorm c = 1 := by
  norm_num [squaredNorm, c, Fin.sum_univ_two, Complex.normSq_apply, Complex.mul_re,
    Complex.mul_im, Complex.div_re, Complex.div_im]

private theorem postZero : postselectionKet α β c 0 = -(1 / 25 : ℂ) := by
  have h := postselection_interior α β c (0 : Fin 1)
  change postselectionKet α β c 0 = α 0 * c 0 - β 1 * c 1 at h
  rw [h]
  apply Complex.ext <;>
    norm_num [α, β, c, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im]

private theorem postOne : postselectionKet α β c 1 = (12 / 25 : ℂ) * Complex.I := by
  have h := postselection_last α β c
  change postselectionKet α β c 1 = α 1 * c 1 at h
  rw [h]
  apply Complex.ext <;>
    norm_num [α, c, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im]

private theorem calibratedOverlap : cavityOverlap α β c = 9 / 25 := by
  rw [cavityOverlap, dotProduct, Fin.sum_univ_two, Pi.star_apply, Pi.star_apply, postZero, postOne]
  apply Complex.ext <;>
    norm_num [c, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im]

/-- The vacuum number projector of this normalized, coherently populated
two-level cavity has the anomalous weak value −1/15. -/
theorem twoLevelWeakValue : squaredNorm c = 1 ∧ cavityWeakValue α β c 0 = -(1 / 15 : ℂ) := by
  refine ⟨cNormalized, ?_⟩
  rw [cavityWeakValue_eval _ _ _ _ (by rw [calibratedOverlap]; norm_num), postZero, calibratedOverlap]
  apply Complex.ext <;>
    norm_num [c, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]

/-- With the known overlap and measured weak value, the next-step formula
recovers the imaginary one-photon amplitude in this actual model. -/
theorem recoverOnePhoton :
    recoverSuccessor (α 0) (β 1) (c 0) (9 / 25) (-(1 / 15)) = (4 / 5 : ℂ) * Complex.I := by
  have h := recover_successor_eq α β c (0 : Fin 1)
    (by rw [calibratedOverlap]; norm_num)
    (by norm_num [c, Fin.castSucc]) (by norm_num [β, Fin.succ, Complex.I_ne_zero])
  change recoverSuccessor (α 0) (β 1) (c 0)
    (cavityOverlap α β c) (cavityWeakValue α β c 0) = c 1 at h
  rw [calibratedOverlap, twoLevelWeakValue.2] at h
  exact h

end QatlibQuantumMeasurement.Verification.CavityWeak17
