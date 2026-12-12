module

import Mathlib.Tactic.NormNum
import QatlibQuantumMeasurement.Papers.EquidistQST09.OddCirculantInversion

open QatlibQuantumMeasurement.Papers.EquidistQST09

/-- Odd dimension `N = 5`, `θ = 0`, `α = 1/2`: complete equidistant-state tomography with exact
circulant inversion and uniqueness. -/
example :
    let w := symWeights (Real.sqrt (1 + ((5 : ℝ) - 1) * (1 / 2))) (Real.sqrt (1 - (1 / 2 : ℝ)))
    (∑ k : ZMod 5, w k ^ 2 = (5 : ℝ)) ∧
    (∀ k r : ZMod 5, circEig (diagBlockRow w k) r ≠ 0) ∧
    (∀ ρ σ : Matrix (ZMod 5) (ZMod 5) ℂ,
      (∀ s j : ZMod 5, equidistProb w ρ s j = equidistProb w σ s j) → ρ = σ) :=
  odd_theta_zero_tomography_complete (N := 5) ⟨2, rfl⟩ (by norm_num) (by norm_num) (by norm_num)

/-- Boundary case `N = 3`, Eqs. (21)–(22): exact diagonal & off-diagonal inversion. -/
example (ρ : Matrix (ZMod 3) (ZMod 3) ℂ) :
    let w : ZMod 3 → ℝ := fun m => if m = 0 then 1 else if m = 2 then 2 else 0
    (ρ 2 0 = fourierBlock w ρ 1 0 / (((1 : ℝ) : ℂ) * ((2 : ℝ) : ℂ)) ∧
     ρ 0 1 = fourierBlock w ρ 1 1 / (((1 : ℝ) : ℂ) * ((2 : ℝ) : ℂ)) ∧
     ρ 1 2 = fourierBlock w ρ 1 2 / (((1 : ℝ) : ℂ) * ((2 : ℝ) : ℂ))) ∧
    ρ 0 0 =
      (fourierBlock w ρ 0 1 * ((2 : ℝ) : ℂ) ^ 4 -
        fourierBlock w ρ 0 2 * (((1 : ℝ) : ℂ) ^ 2 * ((2 : ℝ) : ℂ) ^ 2) +
        fourierBlock w ρ 0 0 * ((1 : ℝ) : ℂ) ^ 4) /
        (((1 : ℝ) : ℂ) ^ 6 + ((2 : ℝ) : ℂ) ^ 6) :=
  n3_boundary_inversion_eq21_22 (1 : ℝ) (2 : ℝ) (by norm_num) (by norm_num) (by norm_num) ρ

/-- `N = 3` Eq. (23) generates a qutrit SIC-POVM (`9` unit vectors, resolution of `3·I`, `|⟨ψ|ψ'⟩|² = 1/4`). -/
example :
    (∀ s j : ZMod 3, ∑ k : ZMod 3, star (n3SicVec s j k) * n3SicVec s j k = 1) ∧
    (∑ s : ZMod 3, ∑ j : ZMod 3,
      Matrix.of (fun a b => n3SicVec s j a * star (n3SicVec s j b)) =
      (3 : ℂ) • (1 : Matrix (ZMod 3) (ZMod 3) ℂ)) ∧
    (∀ s j s' j' : ZMod 3, (s, j) ≠ (s', j') →
      let ip := ∑ k : ZMod 3, star (n3SicVec s j k) * n3SicVec s' j' k
      star ip * ip = 1 / 4) :=
  n3_eq23_is_sic_povm

/-- Resource counts for `N = 5` (`m = 2`): `(N+1)/2 = 3` settings, `N^2 = 25` outcomes. -/
example : (5 + 1) / 2 = 2 + 1 ∧ 5 + 2 * 2 * 5 = 5 ^ 2 :=
  odd_equidist_resource_counts 2
