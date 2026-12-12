module

import QatlibQuantumMeasurement.Papers.PauliMom15.TraceMoments

open QatlibQuantumMeasurement.Papers.PauliMom15

/-- For two qubits the words XX and XY have a single anticommuting site. -/
example :
    (P ![1, 1] * P ![1, 2] * P ![1, 1] * P ![1, 2]).trace = -4 := by
  rw [crossing_trace]
  norm_num [crossing, sign, Fin.prod_univ_two]

/-- For one qubit the alternating terms do not cancel exactly. -/
example :
    (∑ a ∈ (Finset.univ : Finset (Word 1)).erase 0,
      ∑ b ∈ (Finset.univ : Finset (Word 1)).erase 0, weight a * weight b * crossing a b) =
      -3 := by
  rw [centered_crossing]
  norm_num

/-- At a hundred counts per setting, the six-qubit finite second moment
still includes the subtraction of the identity contribution. -/
example :
    (∑ a ∈ (Finset.univ : Finset (Word 6)).erase 0, weight a / (100 : ℂ)) / 4 ^ 6 =
      (10 ^ 6 - 1 : ℂ) / (12 ^ 6 * 100) := by
  simpa using second_moment 6 100 (by norm_num)
