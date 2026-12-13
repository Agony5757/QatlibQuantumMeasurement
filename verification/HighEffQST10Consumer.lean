module

import Mathlib.Tactic.NormNum
import QatlibQuantumMeasurement.Papers.HighEffQST10.TwoQubitQNDProtocol

open QatlibQuantumMeasurement.Papers.HighEffQST10
open scoped Matrix

/-- Empty-cavity steady-state Eq. (9) and unitary two-qubit gate `U_FF`. -/
example {κ Δdr ε nss : ℝ} {ass : ℂ} (hκ : 0 < κ) (hε : ε ≠ 0)
    (h8a : -κ * nss - 2 * ε * ass.im = 0)
    (h8b : (Complex.I * (Δdr : ℂ) - ((κ / 2 : ℝ) : ℂ)) * ass - Complex.I * (ε : ℂ) = 0) :
    nss / ε ^ 2 = 1 / (Δdr ^ 2 + (κ / 2) ^ 2) :=
  empty_cavity_steady_state_eq9 hκ hε h8a h8b

example :
    gateUFF * gateUFFᴴ = 1 ∧ gateUFFᴴ * gateUFF = 1 :=
  ⟨gateUFF_explicit_and_unitary.2.1, gateUFF_explicit_and_unitary.2.2⟩

/-- Two-qubit Pauli inversion Eq. (27) and `N`-qubit QND setting advantage `2^N + 1 < 4^N - 1`. -/
example :
    (2 ^ 3 - 1) * (2 ^ 3 + 1) = 4 ^ 3 - 1 ∧
    2 ^ 3 + 1 < 4 ^ 3 - 1 :=
  ⟨(nQubit_qnd_resource_advantage 3 (by norm_num)).1,
    (nQubit_qnd_resource_advantage 3 (by norm_num)).2.1⟩

/-- Confirmed errata `e001` (Table I incomplete), corrected 6-setting / optimal 5-setting MUB, and `e002` (Eq. 32 vs 33). -/
example := @tableI_incomplete_erratum_e001
example := @corrected_six_setting_and_optimal_five_setting_mub
example := @eq32_vs_eq33_erratum_e002
