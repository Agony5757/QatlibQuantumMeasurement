import QatlibQuantumMeasurement.Papers.PolTomo16.TwoPhotonDesign

open QatlibQuantumMeasurement.Papers.PolTomo16

private def stateHV : Parameters := ⟨0,1,0,0,0,0,0,0,0⟩

example : reading (factorialScale (Real.sqrt 2) stateHV) 0 1 = 1 := by
  norm_num [reading, quadratic_eq, factorialScale, stateHV, event, horizontal, vertical,
    Complex.normSq_apply]

example (b : Parameters)
    (h : ∀ i j, reading (factorialScale (Real.sqrt 2) stateHV) i j =
      reading (factorialScale (Real.sqrt 2) b) i j) : stateHV = b := by
  apply fock_readings_injective (fun _ _ => 1) (by norm_num)
  funext i j
  simp only [div_one, fock_reading_eq]
  exact h i j
