module

import QatlibQuantumMeasurement.Papers.PhysSector16.SamplingBound
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace QatlibQuantumMeasurement.Verification.PhysSector16

open Matrix MeasureTheory ProbabilityTheory QatlibQuantumMeasurement.Papers.PhysSector16
open scoped BigOperators

private noncomputable def response (j k : Fin 2) : ℝ :=
  if j = k then 3 / 4 else 1 / 4

private noncomputable def weights : Fin 2 → ℝ := ![-(1 / 2), 3 / 2]

private noncomputable def ρ : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![3 / 4, 1 / 4]

private theorem solved (k : Fin 2) :
    ∑ j, weights j * response j k = if k ∈ ({0} : Finset (Fin 2)) then 0 else 1 := by
  fin_cases k <;> norm_num [weights, response, Fin.sum_univ_two]

/-- The weighted noisy binary readout returns the true 1/4 population outside
the first Fock level, even though neither raw outcome equals that population. -/
theorem noisyReadoutOutsidePopulation :
    (ρ * filterOperator (diagonalEffects response) weights).trace.re = 1 / 4 := by
  rw [diagonal_filter_population ρ response weights {0} solved]
  have h : Finset.univ.filter (fun k : Fin 2 => k ∉ ({0} : Finset (Fin 2))) = {1} := by
    decide
  rw [h, Finset.sum_singleton]
  simp [ρ]

/-- With ten independent readouts in the same noisy apparatus,
the exact source bound has decay exponent −2δ² around the omitted population. -/
theorem noisyReadoutConcentration {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Shots 10 → Ω → Fin 2) (hMeas : ∀ t, Measurable (Y t)) (hIndep : iIndepFun Y μ)
    (hBorn : ∀ t j, μ.real {ω | Y t ω = j} = born ρ (diagonalEffects response) j)
    (δ : ℝ) (hδ : 0 ≤ δ) :
    μ.real {ω | δ ≤ |sampleFilter 10 (fun t => Y t ω) weights - 1 / 4|} ≤
      2 * Real.exp (-2 * δ ^ 2) := by
  have hWeights : 0 < ∑ j, weights j ^ 2 := by norm_num [weights, Fin.sum_univ_two]
  have h := sampleFilter_concentration μ ρ (diagonalEffects response) weights 10
    (by decide) hWeights Y hMeas hIndep hBorn δ hδ
  rw [noisyReadoutOutsidePopulation] at h
  convert h using 2
  congr 1
  norm_num [weights, Fin.sum_univ_two]
  ring

private noncomputable def mixedThree : Matrix (Fin 3) (Fin 3) ℂ := diagonal ![1 / 2, 1 / 4, 1 / 4]

private def sharpResponse (j k : Fin 3) : ℝ := if j = k then 1 else 0

private def signedWeights : Fin 3 → ℝ := ![0, 1, -1]

/-- Opposite signed coefficients can conceal omitted populations. Here
their filter has zero mean, while the omitted projector has expectation 1/2. -/
theorem signedCancellation :
    (mixedThree * filterOperator (diagonalEffects sharpResponse) signedWeights).trace.re = 0 ∧
      (mixedThree * omittedProjector {0}).trace.re = 1 / 2 := by
  constructor
  · rw [filter_expectation]
    norm_num [mixedThree, sharpResponse, signedWeights, born, diagonalEffects,
      Matrix.diagonal_mul_diagonal, Fin.sum_univ_three]
  · norm_num [mixedThree, omittedProjector, Matrix.diagonal_mul_diagonal, Fin.sum_univ_three]

end QatlibQuantumMeasurement.Verification.PhysSector16
