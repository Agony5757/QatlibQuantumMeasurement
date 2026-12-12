module

import QatlibQuantumMeasurement.Papers.PauliEvol16.KrausTrajectory

open QatlibQuantumMeasurement.Papers.PauliEvol16
open scoped Matrix ComplexOrder

private theorem weights_nonneg (j : Fin 3) : 0 ≤ exampleWeights j := by
  fin_cases j <;> norm_num [exampleWeights]

private theorem weights_distinct : Function.Injective exampleWeights := by
  intro i j h
  fin_cases i <;> fin_cases j <;> norm_num [exampleWeights] at h <;> rfl

example : cyclicityIndex 1 exampleWeights = 1 ∧
    (krylovMatrix 1 exampleWeights exampleObservable).det ≠ 0 := by
  refine ⟨cyclicityIndex_eq_one (by norm_num) weights_nonneg weights_distinct, ?_⟩
  apply (krylov_det_ne_zero_iff
    (rates_injective (by norm_num : (0 : ℝ) < 1) weights_nonneg weights_distinct) 1 (-1) 1 (-1)).mpr
  norm_num

example (t : ℝ) (ht : 0 ≤ t) :
    ((exampleState true).PosSemidef ∧ (exampleState true).trace = 1) ∧
    ((exampleState false).PosSemidef ∧ (exampleState false).trace = 1) ∧
    exampleState true ≠ exampleState false ∧
    (exampleObservable * originalTrajectory 1 exampleWeights (exampleState true) t).trace =
      (exampleObservable * originalTrajectory 1 exampleWeights (exampleState false) t).trace :=
  ⟨exampleState_density true, exampleState_density false, exampleState_distinct, example_same_trace t ht⟩
