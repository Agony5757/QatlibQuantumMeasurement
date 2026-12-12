module

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import QatlibQuantumMeasurement.Papers.Tasnadi08.SphereMoments

open QatlibQuantumMeasurement.Papers.Tasnadi08

/-- Concrete pure Bloch vector along the `z`-axis (`‖r‖² = 1`). -/
private noncomputable def zPureBloch : Fin 3 → ℝ := ![0, 0, 1]

private theorem zPureBloch_normSq : ∑ j : Fin 3, zPureBloch j ^ 2 ≤ 1 := by
  simp [zPureBloch, Fin.sum_univ_three]

/-- Concrete mixed Bloch vector `r = (3/5, 0, 0)` (`‖r‖² = 9/25 ≤ 1`). -/
private noncomputable def xMixedBloch : Fin 3 → ℝ := ![3 / 5, 0, 0]

private theorem xMixedBloch_normSq : ∑ j : Fin 3, xMixedBloch j ^ 2 ≤ 1 := by
  simp [xMixedBloch, Fin.sum_univ_three]
  norm_num

/-- Eq. (58): first spherical moment vanishes along every Cartesian axis. -/
example (i : Fin 3) : ∫ p, sphereVec p i ∂sphereAreaMeasure = 0 :=
  sphereAreaMeasure_first_moment i

/-- Eq. (58): second spherical moment matrix equals `(1/3) I₃`. -/
example : ∫ p, sphereVec p 2 * sphereVec p 2 ∂sphereAreaMeasure = 1 / 3 := by
  simpa using sphereAreaMeasure_second_moment 2 2

/-- Eq. (59): unconditional single-copy expectation for `zPureBloch` equals `r₂ / 3 = 1 / 3`. -/
example :
    ∫ p, sphereVec p 2 * sphereDensity zPureBloch (sphereVec p) ∂sphereAreaMeasure = 1 / 3 := by
  simpa [zPureBloch] using sphereAreaMeasure_outcome_coordinate zPureBloch 2

/-- Eq. (60): two-copy dot-product expectation for `zPureBloch` equals `1 / 9`. -/
example :
    ∫ pq : (ℝ × ℝ) × (ℝ × ℝ), (∑ i : Fin 3, sphereVec pq.1 i * sphereVec pq.2 i)
        ∂((outcomeMeasure zPureBloch).prod (outcomeMeasure zPureBloch)) = 1 / 9 := by
  simpa [zPureBloch, Fin.sum_univ_three] using eq60_pair_dot_expectation zPureBloch_normSq

/-- Eq. (61): 10-copy expected squared estimator norm for `zPureBloch` equals `9 / 5`. -/
example :
    ∫ x, (∑ i : Fin 3, estimator 10 x i ^ 2) ∂(sampleMeasure 10 zPureBloch) = 9 / 5 := by
  have h := sampleMeasure_estimator_normSq 10 (by decide) zPureBloch_normSq
  rw [h]
  simp [zPureBloch, Fin.sum_univ_three]
  norm_num

/-- Eq. (62): exact variance `V_# = (9 - ‖r‖²) / (2 N)` gives `2 / 5` for pure states at `N = 10`
and `108 / 125` for `xMixedBloch` at `N = 5`. -/
example :
    ((∫ x, (∑ i : Fin 3, estimator 10 x i ^ 2) ∂(sampleMeasure 10 zPureBloch)) -
        ∑ i : Fin 3, (∫ x, estimator 10 x i ∂(sampleMeasure 10 zPureBloch)) ^ 2) / 2 = 2 / 5 := by
  have h := sampleMeasure_estimator_variance 10 (by decide) zPureBloch_normSq
  rw [h]
  simp [zPureBloch, Fin.sum_univ_three]
  norm_num

example :
    ∫ x, (∑ i : Fin 3, (estimator 5 x i - xMixedBloch i) ^ 2) / 2
        ∂(sampleMeasure 5 xMixedBloch) = 108 / 125 := by
  have h := sampleMeasure_estimator_mse 5 (by decide) xMixedBloch_normSq
  rw [h]
  simp [xMixedBloch, Fin.sum_univ_three]
  norm_num
