module

public import Mathlib.Data.Sym.Card

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.Toth10

/-- The same Pauli multiplicities yield the same symmetrized word index.
Fixing the number of identity factors, the remaining indices are multisets
of the three nonidentity Pauli labels. -/
abbrev PauliMultiplicities (N : ℕ) := Sym (Fin 3) N

/-- The counting step in the proof of Observation 1 of arXiv:1005.3313v4.
For zero identity factors the number is the expression in Eq. (2). -/
theorem card_pauli_multiplicities (N : ℕ) :
    Fintype.card (PauliMultiplicities N) = (N + 2).choose 2 := by
  change Fintype.card (Sym (Fin 3) N) = _
  rw [Sym.card_sym_eq_choose, Fintype.card_fin]
  rw [show 3 + N - 1 = N + 2 by omega]
  exact Nat.choose_symm_of_eq_add (by omega)

end QatlibQuantumMeasurement.Papers.Toth10
