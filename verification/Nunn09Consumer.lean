module

import Mathlib.Tactic.NormNum
import QatlibQuantumMeasurement.Papers.Nunn09.MinimalOEDAndAveraging

open QatlibQuantumMeasurement.Papers.Nunn09
open Filter Topology

/-- Sec. III Eq. (40): global unique Cauchy–Schwarz optimum for 3-setting minimal OED. -/
example :
    let B : Fin 3 → ℝ := ![1, 4, 9]
    let S := ∑ γ : Fin 3, Real.sqrt (B γ)
    let lamStar : Fin 3 → ℝ := fun γ => Real.sqrt (B γ) / S
    (∀ γ, 0 < lamStar γ) ∧
    (∑ γ : Fin 3, lamStar γ = 1) ∧
    (∑ γ : Fin 3, B γ / lamStar γ = S ^ 2) ∧
    (∀ lam : Fin 3 → ℝ, (∀ γ, 0 < lam γ) → (∑ γ : Fin 3, lam γ = 1) →
      S ^ 2 ≤ ∑ γ : Fin 3, B γ / lam γ ∧
      (∑ γ : Fin 3, B γ / lam γ = S ^ 2 ↔ lam = lamStar)) := by
  refine oed_global_optimum_eq40 ![1, 4, 9] ?_
  intro γ; fin_cases γ <;> norm_num

/-- Sec. III: `O(1/N_tot)` sample complexity and asymptotic convergence to 0. -/
example :
    let Bopt := (∑ γ : Fin 3, Real.sqrt ((![1, 4, 9] : Fin 3 → ℝ) γ)) ^ 2
    Tendsto (fun Ntot : ℕ => Bopt / (Ntot : ℝ)) atTop (𝓝 0) ∧
    ∀ {ε Ntot : ℝ}, 0 < ε → Bopt / ε ≤ Ntot → Bopt / Ntot ≤ ε :=
  minimal_oed_sample_complexity ![1, 4, 9]

/-- Sec. IV–V Eqs. (42) & (56): Bloch hypersphere radii and exact Gamma-simplified second moment `1/10`. -/
example :
    let Rmin := 1 / Real.sqrt ((2 : ℝ) * ((2 : ℝ) - 1))
    let Rmax := Real.sqrt (((2 : ℝ) - 1) / (2 : ℝ))
    Rmin ≤ Rmax ∧ (2 = 2 → Rmin = 1 / Real.sqrt 2 ∧ Rmax = 1 / Real.sqrt 2) :=
  bloch_hypersphere_radii_eq42 (N := 2) (by norm_num)

example :
    let s : ℝ := ((2 : ℝ) ^ 2 - 1) / 2
    (1 / Real.sqrt 2) ^ 2 * ((2 : ℝ) ^ 2 - 1) * Real.Gamma s /
        (2 * ((2 : ℝ) ^ 2 + 1) * Real.Gamma (((2 : ℝ) ^ 2 + 1) / 2)) =
      (1 / Real.sqrt 2) ^ 2 / ((2 : ℝ) ^ 2 + 1) ∧
    (1 / Real.sqrt 2) ^ 2 / ((2 : ℝ) ^ 2 + 1) = 1 / 10 :=
  hypersphere_second_moment_eq56 (N := 2) (by norm_num) (1 / Real.sqrt 2)

/-- Sec. V.A Eq. (50) corrected binary averaging and confirmed erratum `e001` in Eq. (53). -/
example :
    let f := ((2 : ℝ)⁻¹ + (6 : ℝ)⁻¹)⁻¹
    f = 2 * 6 / (2 + 6) ∧ (2 : ℝ)⁻¹ * (1 - f * (1 * (2 : ℝ)⁻¹)) = 1 / (2 + 6) :=
  binary_avg_fisher_corrected_eq50 (d_γ := 1) (by norm_num) (by norm_num)

example :
    let f₀ := ((2 : ℝ)⁻¹ + (6 : ℝ)⁻¹)⁻¹
    let b₀ := (2 : ℝ)⁻¹ * (1 - f₀ * (1 * (2 : ℝ)⁻¹))
    let b₁ := (2 : ℝ)⁻¹ * (1 - ((2 : ℝ)⁻¹ + (2 : ℝ)⁻¹)⁻¹ * (1 * (2 : ℝ)⁻¹))
    f₀ = 3 / 2 ∧ f₀ ≠ 2 ∧ b₀ = 1 / 8 ∧ b₁ = 1 / 4 ∧
    Real.sqrt b₀ / Real.sqrt b₁ ≠ Real.sqrt (1 / 2) / Real.sqrt (1 / 2) :=
  eq53_binary_avg_fisher_erratum_witness
