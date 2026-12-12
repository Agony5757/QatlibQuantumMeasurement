module

import QatlibQuantumMeasurement.Papers.Pepstomo25.MeasurementDifference

open QatlibQuantumMeasurement.Papers.Pepstomo25
open scoped Matrix

example (φ : Configuration 1 1 2 → ℂ)
    (A : StateCores (fun _ : Bond 1 1 => Fin 2) 2) :
    population φ (contractOperator (densityCores A)) =
      (Complex.normSq (star φ ⬝ᵥ contractState A) : ℂ) :=
  population_densityCores φ A

example (φ : Configuration 1 1 2 → ℂ)
    (A C : OperatorCores (fun _ : Bond 1 1 => Fin 2) 2) :
    population φ (contractOperator A) - population φ (contractOperator C) =
      ∑ k : Fin 4, population φ (contractOperator (differenceCores A C k)) :=
  population_sub_eq_sum φ A C
