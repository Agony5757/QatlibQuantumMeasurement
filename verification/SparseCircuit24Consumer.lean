module

import Mathlib.Tactic.NormNum
import QatlibQuantumMeasurement.Papers.SparseCircuit24.SparseEntryTomography

open QatlibQuantumMeasurement.Papers.SparseCircuit24

/-- Proposition 2.1: full-support pure state is uniquely determined up to global phase by `Z/H/V`. -/
example (ψ φ : (Fin 3 → Bool) → ℂ)
    (hφ : ∀ x, φ x ≠ 0)
    (hZ : ∀ x, ‖ψ x‖ ^ 2 = ‖φ x‖ ^ 2)
    (hH : ∀ k x, ‖applyH k ψ x‖ ^ 2 = ‖applyH k φ x‖ ^ 2)
    (hV : ∀ k x, ‖applyV k ψ x‖ ^ 2 = ‖applyV k φ x‖ ^ 2) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ x : Fin 3 → Bool, ψ x = u * φ x :=
  prop2_1_no_zero_entries_uniqueness ψ φ hφ hZ hH hV

/-- Proposition 2.2: two-entry CNOT reduction and local-only impossibility at Hamming distance 2. -/
example :
    ∃ (L : List (Fin 3 × Fin 3)) (u : Fin 3),
      L.length = hammingDist (fun _ : Fin 3 => false) (fun _ : Fin 3 => true) - 1 ∧
      (∀ g ∈ L, g.1 ≠ g.2) ∧
      evalCnotChain L (fun _ : Fin 3 => true) =
        flipBit u (evalCnotChain L (fun _ : Fin 3 => false)) :=
  cnot_hamming_reduction (n := 3) (i := fun _ => false) (j := fun _ => true)
    (fun h => by have := congrFun h 0; simp at this)

/-- Theorem 2.4(a): any 4-qubit support of size `> 12` has a Hamming-1 spanning tree (`0` CNOTs). -/
example (S : Finset (Fin 4 → Bool)) (hcard : 2 ^ 4 < S.card + 4) :
    ∀ x ∈ S, ∀ y ∈ S,
      Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ hammingDist a b = 1) x y :=
  (thm2_4a_high_support_hamming1_connected (n := 4) (by norm_num) S hcard).1

/-- Proposition 2.5: binary Hamming code `[7, 4, 3]` (`r = 3`) attains the sphere-packing bound. -/
example :
    (binaryHammingCode 3).card = 2 ^ (2 ^ 3 - 1 - 3) :=
  (prop2_5_hamming_code_attains_bound (r := 3) (by norm_num)).1

/-- Section 4 & 5: Choi state preparation circuit and pure-state Frobenius–fidelity identity. -/
example (ψ φ : Fin 4 → ℂ)
    (hψ : (∑ i : Fin 4, ‖ψ i‖ ^ 2) = 1) (hφ : (∑ i : Fin 4, ‖φ i‖ ^ 2) = 1) :
    (∑ r : Fin 4, ∑ c : Fin 4, ‖ψ r * star (ψ c) - φ r * star (φ c)‖ ^ 2) =
      2 * (1 - ‖∑ i : Fin 4, star (φ i) * ψ i‖ ^ 2) :=
  pure_state_frobenius_sq_eq_two_one_sub_fidelity ψ φ hψ hφ
