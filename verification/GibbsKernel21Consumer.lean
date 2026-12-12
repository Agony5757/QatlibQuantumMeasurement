module

import QatlibQuantumMeasurement.Papers.GibbsKernel21.ConstraintKernel

open scoped Matrix
open QatlibQuantumMeasurement.Papers.GibbsKernel21

/-- Fit three coefficients from five qubit tests and retain two measured directions. -/
example (A : Fin 5 → Op 2) (S : Fin 3 → Op 2) (v : Fin 3 → ℝ)
    (E U : Matrix (Fin 5) (Fin 3) ℝ) (V : Matrix (Fin 3) (Fin 3) ℝ)
    (σ : Fin 3 → ℝ) (ε : ℝ) (hU : Uᵀ * U = 1) (h₁ : Vᵀ * V = 1) (h₂ : V * Vᵀ = 1)
    (hsvd : (constraints A S (gibbs (ham S v)) + ε • E) * V = U * Matrix.diagonal σ) :
    (σ 2) ^ 2 * normSqVec (v - project V {0,1} v) ≤ ε ^ 2 * normSqVec (E *ᵥ v) := by
  refine noise_bound _ E U V σ v _ ε _ (gibbs_kernel A S v) hU h₁ h₂ hsvd ?_
  intro i hi
  have he : i = 2 := by
    have : ∀ j : Fin 3, j ∉ ({0,1} : Finset (Fin 3)) → j = 2 := by decide
    exact this i hi
  rw [he]
