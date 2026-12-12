module

public import QatlibQuantumMeasurement.Papers.ChannelFree17.TwoCopyMoment
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.ChannelFree17

open Matrix
open scoped Matrix BigOperators

/-- The six eigenstates of the three qubit Pauli bases, in Bloch coordinates. -/
def sixGuesses : Fin 6 → Fin 3 → ℝ :=
  ![![0, 0, 1], ![0, 0, -1], ![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0]]

/-- The equal weights of the six-state source ensemble. -/
noncomputable def sixWeights (_ : Fin 6) : ℝ := 1 / 6

/-- The source's three qubit Pauli bases, mixed uniformly, define a
complete physical one-copy measurement. -/
theorem sixPauliEffectsComplete :
    (∑ j : Fin 6, (1 / 3 : ℂ) • qubit (sixGuesses j)) = 1 := by
  ext i k
  fin_cases i <;> fin_cases k <;>
    norm_num [Fin.sum_univ_six, sixGuesses, qubit, RehacekMin04.rho, RehacekMin04.blochOp,
      RehacekMin04.pauliX, RehacekMin04.pauliY, RehacekMin04.pauliZ, Matrix.one_apply]

/-- Actual measure-and-prepare fidelity on every pure input for the
uniform six-state qubit ensemble used in the source examples. -/
theorem sixPauliUniversal (x : Fin 3 → ℝ) (hx : x ⬝ᵥ x = 1) :
    fidelity sixWeights sixGuesses x = 2 / 3 := by
  rw [fidelity_polynomial]
  simp [dotProduct, Fin.sum_univ_three] at hx
  simp [sixWeights, sixGuesses, dotProduct, Fin.sum_univ_six, Fin.sum_univ_three]
  nlinarith [hx]

/-- The explicit Pauli ensemble has precisely the required two-copy
symmetric moment, using the scalar-fidelity necessity direction. -/
theorem sixPauliTwoCopyMoment : twoCopyMoment sixWeights sixGuesses = symmetricTwoMoment := by
  apply universal_qubit_css
  · norm_num [sixWeights, Fin.sum_univ_six]
  · exact sixPauliUniversal

end QatlibQuantumMeasurement.Papers.ChannelFree17
