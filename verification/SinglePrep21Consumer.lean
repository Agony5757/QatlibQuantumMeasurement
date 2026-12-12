module

import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.NormNum
import QatlibQuantumMeasurement.Papers.SinglePrep21.SinglePrepEstimation

open QatlibQuantumMeasurement.Papers.SinglePrep21
open Filter Topology

/-- Concrete 3-copy probability profile for Scenario 1 single-copy pooled estimation. -/
private noncomputable def probEx : Fin 3 → ℝ := ![1 / 4, 1 / 2, 3 / 4]

private theorem probEx_bounds (ℓ : Fin 3) : 0 ≤ probEx ℓ ∧ probEx ℓ ≤ 1 := by
  fin_cases ℓ <;> norm_num [probEx]

/-- Appendix B Scenario 1: exact expectation of the pooled estimator equals the sample average. -/
example : bernoulliExp probEx pooledEst = (∑ ℓ : Fin 3, probEx ℓ) / (3 : ℝ) :=
  bernoulliExp_pooledEst probEx

/-- Appendix B Scenario 1, Eq. (B12): exact variance formula and uniform `1/(4L)` upper bound. -/
example :
    0 ≤ bernoulliExp probEx (fun ω => (pooledEst ω - (∑ ℓ : Fin 3, probEx ℓ) / (3 : ℝ)) ^ 2) ∧
    bernoulliExp probEx (fun ω => (pooledEst ω - (∑ ℓ : Fin 3, probEx ℓ) / (3 : ℝ)) ^ 2) ≤
      1 / (4 * (3 : ℝ)) :=
  scenario1_variance_bounds (by norm_num) probEx_bounds

/-- Finite-sample Chebyshev tail bound `P(|p̂ - p̄| ≥ ε) ≤ 1/(4 L ε²)` for Scenario 1. -/
example :
    (∑ ω : Fin 3 → Bool,
      if (1 / 10 : ℝ) ≤ |pooledEst ω - (∑ ℓ : Fin 3, probEx ℓ) / (3 : ℝ)|
      then bernoulliSeqProb probEx ω else 0) ≤
      1 / (4 * (3 : ℝ) * (1 / 10 : ℝ) ^ 2) :=
  scenario1_chebyshev_sample_bound (by norm_num) probEx_bounds (by norm_num)

/-- Appendix B Scenario 2, Eq. (B13): uniform variance bound and `O(1/L) → 0` convergence. -/
example :
    0 ≤ ((1 / 3 : ℝ) - (1 / 3 : ℝ) ^ 2) / (10 : ℝ) ∧
    ((1 / 3 : ℝ) - (1 / 3 : ℝ) ^ 2) / (10 : ℝ) ≤ 1 / (4 * (10 : ℝ)) :=
  scenario2_variance_bounds (by norm_num) (by norm_num) (by norm_num)

example : Tendsto (fun L : ℕ => ((1 / 3 : ℝ) - (1 / 3 : ℝ) ^ 2) / (L : ℝ)) atTop (𝓝 0) :=
  scenario2_variance_tendsto_zero

/-- Sec. IV B 1, Eqs. (24)–(28): irrational measurement-time ratio `√2` uniquely resolves `J_xy`. -/
example (Jxy : ℝ) (Δk₁ Δk₂ : ℤ) :
    jxyGrid Jxy 1 1 0 Δk₁ = jxyGrid Jxy 1 (Real.sqrt 2) 0 Δk₂ ↔ Δk₁ = 0 ∧ Δk₂ = 0 := by
  have hirr : Irrational (Real.sqrt 2 / 1) := by simpa using irrational_sqrt_two
  exact jxy_irrational_grid_unique (by norm_num) (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
    hirr Δk₁ Δk₂

/-- Appendix D, Eqs. (D2)–(D7): minimum desynchronization spacing for `J_xy` and `J_z` at `M = 4`. -/
example (Jxy : ℝ) {Δk₁ Δk₂ : ℤ} (hbd : |Δk₁| ≤ (4 : ℤ)) (hne : Δk₁ ≠ 0 ∨ Δk₂ ≠ 0) :
    1 * Real.pi / (((2 * 4 + 1 : ℕ) : ℝ) * 1) ≤
      |jxyGrid Jxy 1 1 0 Δk₁ - jxyGrid Jxy 1 (9 / 8) 0 Δk₂| :=
  jxy_bounded_desync_gap (M := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hbd hne

example (Jz : ℝ) {Δk₁ Δk₂ : ℤ} (hbd : |Δk₁| ≤ (4 : ℤ)) (hne : Δk₁ ≠ 0 ∨ Δk₂ ≠ 0) :
    2 * 1 * Real.pi / (((2 * 4 + 1 : ℕ) : ℝ) * 1) ≤
      |jzGrid Jz 1 1 0 0 Δk₁ - jzGrid Jz 1 (9 / 8) 0 0 Δk₂| :=
  jz_bounded_desync_gap (M := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hbd hne
