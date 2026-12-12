module

import QatlibQuantumMeasurement.Papers.WongPolyDFE25.BinaryVariance

namespace QatlibQuantumMeasurement.Verification.WongPolyDFE25

open Matrix QatlibQuantumMeasurement.Papers.WongPolyDFE25
open scoped ComplexOrder

private def p₀ : Operator (Fin 2) := Matrix.diagonal ![1, 0]

private def p₁ : Operator (Fin 2) := Matrix.diagonal ![0, 1]

private def zPositive : BinaryMeasurement (Fin 2) where
  positive := p₀
  hermitian := by
    unfold Matrix.IsHermitian
    ext i j
    fin_cases i <;> fin_cases j <;> simp [p₀, Matrix.conjTranspose_apply]
  idempotent := by
    rw [p₀, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    fin_cases i <;> simp

private def zNegative : BinaryMeasurement (Fin 2) where
  positive := p₁
  hermitian := by
    unfold Matrix.IsHermitian
    ext i j
    fin_cases i <;> fin_cases j <;> simp [p₁, Matrix.conjTranspose_apply]
  idempotent := by
    rw [p₁, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    fin_cases i <;> simp

private def measurements : Fin 2 → BinaryMeasurement (Fin 2) := ![zPositive, zNegative]

private noncomputable def ρ : Operator (Fin 2) := ((1 / 2 : ℝ) : ℂ) • 1

private noncomputable def coefficients : Fin 2 → ℝ := ![1 / 4, -(1 / 4)]

private theorem state_trace : ρ.trace = 1 := by
  norm_num [ρ, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]

private theorem coefficient_mass : mass coefficients = 1 / 2 := by
  norm_num [mass, coefficients, Fin.sum_univ_two]

private theorem decomposition : p₀ - ((1 / 2 : ℝ) : ℂ) • (1 : Operator (Fin 2)) =
    ∑ i, (coefficients i : ℂ) • observable (measurements i) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Fin.sum_univ_two, coefficients, measurements, observable, effect, zPositive,
      zNegative, p₀, p₁, Matrix.diagonal_apply, Matrix.one_apply, smul_eq_mul]

private theorem fidelity : expectation p₀ ρ = 1 / 2 := by
  simp [expectation, ρ, p₀, Matrix.trace_smul, Fin.sum_univ_two, smul_eq_mul]

/-- Estimating the fidelity to |0⟩ on the maximally mixed qubit using
Z and −Z with coefficients 1/4 and −1/4 attains variance 1/4. -/
theorem qubitFidelityVariance : ρ.PosSemidef ∧
    variance measurements ρ (optimalProbability coefficients) (optimalWeight coefficients) = 1 / 4 := by
  constructor
  · refine Matrix.PosSemidef.one.smul ?_
    exact Complex.zero_le_real.mpr (by norm_num)
  · have hmass : 0 < mass coefficients := by rw [coefficient_mass]; norm_num
    rw [variance_optimal measurements state_trace (1 / 2) coefficients hmass decomposition,
      coefficient_mass, fidelity]
    norm_num

end QatlibQuantumMeasurement.Verification.WongPolyDFE25
