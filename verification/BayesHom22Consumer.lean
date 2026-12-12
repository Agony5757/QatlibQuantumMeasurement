module

import QatlibQuantumMeasurement.Papers.BayesHom22.Homodyne

open QatlibQuantumMeasurement.Papers.BayesHom22
open scoped ComplexConjugate

/-- A normalized state at a finite photon cutoff stays normalized after
loss, including perfect transmission and total attenuation. -/
example (N : ℕ) (η : ℝ) (ρ : State) (h₀ : 0 ≤ η) (h₁ : η ≤ 1)
    (ht : ∑ m ∈ Finset.range (N + 1), ρ m m = 1) :
    ∑ m ∈ Finset.range (N + 1), lossy N η ρ m m = 1 :=
  (trace_preserved N η ρ h₀ h₁).trans ht

/-- With unit efficiency the calibrated quadrature form needs no preprocessing. -/
example (N : ℕ) (ρ : State) (x θ : ℝ) :
    density N 1 ρ x θ =
      ∑ m ∈ Finset.range (N + 1), ∑ n ∈ Finset.range (N + 1),
        ρ m n * (conj (wave x θ m) * wave x θ n) := by
  simp only [density, perfect_efficiency]
