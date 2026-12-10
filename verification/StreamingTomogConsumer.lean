module

import QatlibQuantumMeasurement.Papers.StreamTomog24.YoungLabels
import QatlibQuantumMeasurement.Papers.StreamTomog24.ImplementationError

open QatlibQuantumMeasurement.Papers.StreamTomog24
open QatlibQuantumMeasurement.Papers.MpoTomog24 (born)
open scoped Matrix.Norms.L2Operator ComplexOrder

set_option autoImplicit false

/-- For three copies and at most two rows the streaming label set has size at most 16. -/
example : Nat.card (YoungLabel 3 2) ≤ 16 := youngLabel_card_le 3 2

/-- The implementation error bound applies to an ordinary qubit consumer. -/
example (U V ρ E : Matrix (Fin 2) (Fin 2) ℂ) {ξ : ℝ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) (hEH : E.IsHermitian) (hE : E * E = E)
    (hVε : ‖V - U‖ ≤ ξ) (hUε : born E (U * ρ * U.conjTranspose) ≤ ξ) :
    born E (V * ρ * V.conjTranspose) ≤ 3 * ξ :=
  approximate_failure_probability_le U V ρ E hU hV hρ htr hEH hE hVε hUε
