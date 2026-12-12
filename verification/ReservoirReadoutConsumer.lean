import QatlibQuantumMeasurement.Papers.ReservoirQST20.ReservoirReadout

open QatlibQuantumMeasurement.Papers.ReservoirQST20
open scoped BigOperators

private example (K : Fin 2 → Matrix (Fin 3) (Fin 2) ℂ)
    (N : Matrix (Fin 3) (Fin 3) ℂ) (ρ σ : Matrix (Fin 2) (Fin 2) ℂ) (a b : ℝ) :
    (reservoirOutput K ((a : ℂ) • ρ - (b : ℂ) • σ) * N).trace =
      (a : ℂ) * (reservoirOutput K ρ * N).trace -
      (b : ℂ) * (reservoirOutput K σ * N).trace := by
  let weights : Fin 2 → ℝ := ![a, -b]
  let states : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := ![ρ, σ]
  simpa [weights, states, Fin.sum_univ_two, sub_eq_add_neg] using readout_sum K N weights states
