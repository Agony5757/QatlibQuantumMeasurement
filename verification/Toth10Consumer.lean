module

import Mathlib.Tactic.NormNum
import QatlibQuantumMeasurement.Papers.Toth10.PermutationalInvariance
import QatlibQuantumMeasurement.Papers.Toth10.FidelityAndWitnesses

open QatlibQuantumMeasurement.Papers.Toth10
open scoped ComplexOrder

/-- Permutational symmetrization idempotence, positivity, trace preservation, and Eq. (2) setting count. -/
example (N : ℕ) (ρ : Matrix (QubitBasis N) (QubitBasis N) ℂ) :
    symmetrizePI N (symmetrizePI N ρ) = symmetrizePI N ρ ∧
    (symmetrizePI N ρ).trace = ρ.trace :=
  ⟨(symmetrizePI_properties N ρ).2.1, (symmetrizePI_properties N ρ).2.2.2.1⟩

example : 2 * (4 + 2).choose 2 = 4 ^ 2 + 3 * 4 + 2 :=
  setting_count_formula_eq2 4

/-- Observation 1: `(N+2).choose 2` local measurement settings are constructively sufficient for PI tomography. -/
example (N : ℕ) :
    Fintype.card (FullBodyIndex N) = (N + 2).choose 2 ∧
    (∀ j : FullBodyIndex N,
      (gridUnitBloch j 0) ^ 2 + (gridUnitBloch j 1) ^ 2 + (gridUnitBloch j 2) ^ 2 = 1) :=
  ⟨(observation1_constructive_sufficiency N).1, (observation1_constructive_sufficiency N).2.1⟩

/-- Symmetric subspace projector identity and 4-qubit Dicke witness Eqs. (S15)–(S18). -/
example (N : ℕ) :
    symSubspaceProj N = ((Nat.factorial N : ℂ)⁻¹) • ∑ σ : Equiv.Perm (Fin N), permMatrix N σ :=
  symSubspaceProj_eq_perm_avg N

example :
    Fintype.card (CountTuple4 4) - 1 = 34 :=
  (symPauliOp_basis_and_eqS19_S20 4).2.2.1.2.2

example (ρ : Matrix (QubitBasis 2) (QubitBasis 2) ℂ) (hρ : ρ.PosSemidef) :
    ((symSubspaceProj 2 * ρ).trace.re) ^ 2 ≤
      uhlmannFidelitySq hρ ((symmetrizePI_properties 2 ρ).2.2.1 hρ) :=
  (observation2_fidelity_lower_bound 2 hρ).2.2.2.2
