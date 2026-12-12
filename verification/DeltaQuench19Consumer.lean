module

import Mathlib.Tactic.NormNum
import QatlibQuantumMeasurement.Papers.DeltaQuench19.Postselection

open scoped ComplexConjugate
open QatlibQuantumMeasurement.Papers.DeltaQuench19

/-! With the normalized plus state as preparation and postselection, both
basis coordinates contribute one half of the unquenched amplitude. -/

private noncomputable def balanced (_ : Fin 2) : ℂ :=
  (Real.sqrt (1 / 2) : ℂ)

private theorem basisPair (a : Fin 2) : conj (balanced a) * balanced a = 1 / 2 := by
  simp only [balanced, Complex.conj_ofReal]
  rw [← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  norm_num

private theorem reference : postAmp balanced balanced = 1 := by
  norm_num [postAmp, dotProduct, Fin.sum_univ_two, basisPair]

private example (a : Fin 2) :
    postWeight balanced balanced a 0 - postWeight balanced balanced a Real.pi = 1 := by
  rw [contrast_pi, reference, component, basisPair]
  norm_num [Complex.normSq_apply]

private example (a : Fin 2) : postWeight balanced balanced a Real.pi = 0 := by
  have h : postAmp balanced balanced ≠ 0 := by rw [reference]; norm_num
  rw [weight_eq balanced balanced a Real.pi h, reference, phase, Complex.exp_pi_mul_I,
    component, basisPair]
  norm_num
