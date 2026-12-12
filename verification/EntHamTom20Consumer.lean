module

import QatlibQuantumMeasurement.Papers.EntHamTom20.LocalReadout

open QatlibQuantumMeasurement.Papers.EntHamTom20
open scoped Matrix Kronecker

private def shots (s : Configuration) : ℕ := ![![1, 4], ![4, 1]] s.1 s.2

private noncomputable def frequency (s : Configuration) : ℝ := (shots s : ℝ) / 10

private noncomputable def antiferromagnetic : Couplings := ⟨0, 0, Real.log 2⟩

private noncomputable def expectedWeight (s : Configuration) : ℝ :=
  ![![(1 / 2 : ℝ), 2], ![2, 1 / 2]] s.1 s.2

private theorem recorded_weight (s : Configuration) :
    weight 0 antiferromagnetic s = expectedWeight s := by
  have h2 : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  have hhalf : Real.exp (-Real.log 2) = 1 / 2 := by rw [Real.exp_neg, h2, one_div]
  obtain ⟨u, v⟩ := s
  fin_cases u <;> fin_cases v <;>
    simp [weight, energy, spinSign, antiferromagnetic, expectedWeight, h2, hhalf]

private theorem recorded_population (s : Configuration) :
    population 0 antiferromagnetic s = frequency s := by
  have hZ : partition 0 antiferromagnetic = 5 := by
    simp_rw [partition, recorded_weight]
    norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, expectedWeight]
  rw [population, hZ, recorded_weight]
  obtain ⟨u, v⟩ := s
  fin_cases u <;> fin_cases v <;> norm_num [frequency, shots, expectedWeight]

/-- The ten-shot computational readout recovers longitudinal fields zero and coupling log 2. -/
example : recover frequency = antiferromagnetic := by
  rw [show frequency = population 0 antiferromagnetic from funext fun s => (recorded_population s).symm,
    recover_population]

/-- The exact Eq. (A1) cost vanishes for the observed counts 1, 4, 4, 1. -/
example : leastSquares 0 antiferromagnetic (fun _ : Fin 1 => 1) (fun _ => frequency) = 0 := by
  apply (leastSquares_zero_iff _ _ _ _).mpr
  intro _ s
  rw [prediction_computational, recorded_population]

private def spinFlip : SpinMatrix := !![0, 1; 1, 0]

/-- A local first-spin flip changes the predicted `00` probability from `1/10` to `2/5`. -/
example : prediction 0 antiferromagnetic (spinFlip ⊗ₖ (1 : SpinMatrix)) (0, 0) = 2 / 5 := by
  rw [prediction_local]
  simp_rw [recorded_population]
  norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, frequency, shots, spinFlip]

/-- In this saturated sector the same actual density matrix has both a half-depolarized
representation and a coherent-only Gibbs representation. -/
example : mixedGibbs 0 antiferromagnetic (1 / 2) =
    mixedGibbs 0 (recover (mixedPopulation 0 antiferromagnetic (1 / 2))) 0 := by
  rw [mixedGibbs_eq_coherent 0 antiferromagnetic (1 / 2) (by norm_num) (by norm_num)]
  simp [mixedGibbs]
