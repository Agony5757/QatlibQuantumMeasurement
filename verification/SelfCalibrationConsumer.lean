import QatlibQuantumMeasurement.Papers.SelfCalTomog12.Recovery

open QatlibQuantumMeasurement.Papers.SelfCalTomog12

-- The positive y eigenstate at a quarter turn distinguishes the x and y settings.
/-- A competing exact reconstruction must use the same angle and state or the Pauli Z branch. -/
example (b X Y Z : ℝ) (hb : |b| ≤ Real.pi)
    (h : readings b X Y Z = readings (Real.pi / 2) 0 1 0) :
    (b = Real.pi / 2 ∧ X = 0 ∧ Y = 1 ∧ Z = 0) ∨
      (b = -(Real.pi / 2) ∧ X = 0 ∧ Y = -1 ∧ Z = 0) := by
  have hgap : readings (Real.pi / 2) 0 1 0 2 ≠ readings (Real.pi / 2) 0 1 0 1 := by
    rw [readings_eq]
    simp [Real.sin_pi_div_two]
  have ha : |Real.pi / 2| ≤ Real.pi := by
    rw [abs_of_nonneg (by positivity)]
    linarith [Real.pi_pos]
  simpa using (recover (Real.pi / 2) b 0 1 0 X Y Z ha hb hgap).mp h

/-- The maximally mixed state provides identical data at 0 and at a quarter turn. -/
example : readings 0 0 0 0 = readings (Real.pi / 2) 0 0 0 := by
  rw [mixed_readings, mixed_readings]
