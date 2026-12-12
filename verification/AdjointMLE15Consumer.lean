module

import QatlibQuantumMeasurement.Papers.AdjointMLE15.BackwardFilter

open scoped ComplexOrder
open QatlibQuantumMeasurement.Papers.AdjointMLE15

/-- A two-step qubit record has a normalized positive effect. -/
example (K L : Fin 3 → Op 2) (h : supported [K, L]) :
    (effect [K, L]).PosSemidef ∧ (effect [K, L]).trace = 1 :=
  ⟨effect_psd _, effect_trace K [L] h⟩

/-- Reuse the same record-dependent likelihood factor for two different
initial states in a collection of qubit trajectories. -/
example {n : ℕ} (r : Fin n → Record 2 3) (h : ∀ i, supported (r i)) (ρ σ : Op 2) :
    (∏ i, (forward (r i) ρ).trace.re) * (∏ i, (σ * effect (r i)).trace.re) =
    (∏ i, (forward (r i) σ).trace.re) * (∏ i, (ρ * effect (r i)).trace.re) := by
  rw [joint_likelihood r h, joint_likelihood r h, mul_right_comm]
