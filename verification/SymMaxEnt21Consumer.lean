module

import QatlibQuantumMeasurement.Papers.SymMaxEnt21.Auxiliary

open Matrix QatlibQuantumMeasurement.Papers.SymMaxEnt21

/-- A binary involution acts by conjugation. Its whole auxiliary table
vanishing suffices to fix the state, without a rank assumption. -/
example {J : Type} [Fintype J] (ρ U : Matrix (Fin 2) (Fin 2) ℂ)
    (hρ : ρ.IsHermitian) (hU : U.IsHermitian) (hu : U * U = 1)
    (O : J → Matrix (Fin 2) (Fin 2) ℂ)
    (span : ∀ H : Matrix (Fin 2) (Fin 2) ℂ, H.IsHermitian →
      ∃ c : J → ℝ, H = ∑ j, c j • O j)
    (zero : ∀ j, (auxiliary U (O j) * ρ).trace = 0) : U * ρ * Uᴴ = ρ := by
  apply (conjugation_iff ρ U (by rw [hU.eq, hu]) (by rw [hU.eq, hu])).mpr
  exact (zero_iff_commute hρ hU O span).mp zero

/-- Two successive noncommuting generators require no extra measured mean. -/
example {J : Type} [Fintype J] {ρ : Matrix (Fin 3) (Fin 3) ℂ} (hρ : ρ.IsHermitian)
    (Q : Bool → Matrix (Fin 3) (Fin 3) ℂ) (hQ : ∀ k, (Q k).IsHermitian)
    (O : J → Matrix (Fin 3) (Fin 3) ℂ)
    (span : ∀ H : Matrix (Fin 3) (Fin 3) ℂ, H.IsHermitian →
      ∃ c : J → ℝ, H = ∑ j, c j • O j)
    (hz : ∀ k j, (auxiliary (Q k) (O j) * ρ).trace = 0) :
    ρ * (Q true * Q false) = Q true * Q false * ρ := by
  simpa using product_commutes hρ Q hQ O span hz [true, false]
