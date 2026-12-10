import QatlibQuantumMeasurement.Papers.FerrieMLE18.PauliPosterior

open QatlibQuantumMeasurement.Papers.FerrieMLE18

/-- Even a Pauli eigenstate estimate is outperformed by the center of the Bloch ball. -/
example : 1 - pauliBornReward 0 0 0 < 1 - pauliBornReward 0 0 1 :=
  pauli_born_pure_loss_strict 0 0 1 (by norm_num)
