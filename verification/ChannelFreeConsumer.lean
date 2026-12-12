module

import QatlibQuantumMeasurement.Papers.ChannelFree17.PauliProtocol
import Mathlib.Tactic.NormNum

namespace QatlibQuantumMeasurement.Verification.ChannelFree17

open Matrix QatlibQuantumMeasurement.Papers.ChannelFree17
open scoped Matrix

/-- Preparing and broadcasting with the source six-state ensemble has
fidelity 2/3 on the single-qubit |+⟩ input. -/
theorem pauliPlusInput :
    fidelity sixWeights sixGuesses ![1, 0, 0] = 2 / 3 := by
  apply sixPauliUniversal
  norm_num [dotProduct, Fin.sum_univ_three]

/-- The actual averaged two-copy guess operator carries the symmetric
unit-excitation coherence between |01⟩ and |10⟩. -/
theorem pauliUnitExcitationCoherence :
    twoCopyMoment sixWeights sixGuesses (0, 1) (1, 0) = 1 / 6 := by
  rw [sixPauliTwoCopyMoment]
  norm_num [symmetricTwoMoment, swapTwo, Matrix.one_apply]

end QatlibQuantumMeasurement.Verification.ChannelFree17
