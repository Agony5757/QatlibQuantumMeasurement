module

import QatlibQuantumMeasurement.Papers.MpoTomog24.RecoveryWithCoverBound
import Mathlib.Tactic.NormNum

open scoped NNReal
open QatlibQuantumMeasurement.Papers.MpoTomog24

private def bonds (_ : Fin 3) : ℕ := 1

/-- The two-site qubit factor cover uses radius 1/4 and has at most 9^16 points. -/
example :
    ∃ (ε : ℝ≥0)
      (C : (i : Fin 2) → Finset (Fin 2 → Fin 2 → Matrix (Fin (bonds i.castSucc)) (Fin (bonds i.succ)) ℂ)),
      (ε : ℝ) = 1/4 ∧
      (∀ i T, T ∈ C i → mpoFactorNorm i T ≤ 1) ∧
      (∀ T : MpoFactors 2 2 bonds, (∀ i, mpoFactorNorm i (T i) ≤ 1) →
        ∃ w : ∀ i, ↥(C i), ∀ i, mpoFactorNorm i ((ε : ℝ)⁻¹ • (T i - (w i).1)) ≤ 1) ∧
      (∏ i, ((C i).card : ℝ)) ≤ (9 : ℝ)^16 := by
  obtain ⟨ε, C, _, hhalf, hunit, hcov, hcard⟩ :=
    exists_mpo_half_cover (n := 2) (d := 2) (R := 1) (by decide) bonds (by intro i; simp [bonds])
  refine ⟨ε, C, ?_, hunit, hcov, ?_⟩
  · norm_num at hhalf ⊢
    linarith only [hhalf]
  · norm_num at hcard ⊢
    exact hcard
