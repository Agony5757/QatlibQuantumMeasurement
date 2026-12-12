module

import QatlibQuantumMeasurement.Papers.MaxEntVar13.MaxEntVariational

open QatlibQuantumMeasurement.Papers.MaxEntVar13
open scoped ComplexOrder

/-- For a two-outcome measurement with one withheld effect, the epigraph formulation
uses the withheld probability as its linear objective contribution. -/
private theorem two_outcome_epigraph
    (E : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (hE : (E 1).PosSemidef)
    (f : Fin 2 → ℝ) (b : ℝ) :
    (∃ ρ Δ, VQTFeasible ({0} : Finset (Fin 2)) E f Δ ρ ∧
      Δ 0 + |vqtExpectation (E 1) ρ| ≤ b) ↔
    (∃ ρ Δ δ, VQTFeasible ({0} : Finset (Fin 2)) E f Δ ρ ∧
      vqtExpectation (E 1) ρ ≤ δ ∧ Δ 0 + δ ≤ b) := by
  have hcompl : ({0} : Finset (Fin 2))ᶜ = {1} := by decide
  have hne : (({0} : Finset (Fin 2))ᶜ).Nonempty := by simp [hcompl]
  have hpos : ∀ i ∈ ({0} : Finset (Fin 2))ᶜ, (E i).PosSemidef := by
    intro i hi
    have heq : i = 1 := by simpa [hcompl] using hi
    simpa [heq] using hE
  simpa [hcompl] using epigraph_eq30 {0} hne E hpos f b
