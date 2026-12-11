module

import QatlibQuantumMeasurement.Papers.LanyonMPS16.QuenchCertificate

open QatlibQuantumMeasurement.Papers.LanyonMPS16
open scoped Matrix.Norms.L2Operator ComplexOrder

set_option autoImplicit false

/-- A unit-gap qubit certificate with known trace-norm discrepancy
gives the stated lower bound on laboratory fidelity. -/
example (G ρ : Matrix (Fin 2) (Fin 2) ℂ) (hG : G.IsHermitian) (hρ : ρ.PosSemidef)
    (hTrace : ρ.trace = 1) (g : Fin 2) (hGround : hG.eigenvalues g = 0)
    (hGap : ∀ i, i ≠ g → 1 ≤ hG.eigenvalues i) :
    1 - ‖G‖ * (ρ-groundProjector hG g).traceNorm ≤
      (Matrix.trace (groundProjector hG g * ρ)).re := by
  obtain ⟨hLower, hUpper⟩ := fidelity_ge_of_quench_energy G ρ hG hρ hTrace g hGround hGap
  exact hLower.trans hUpper
