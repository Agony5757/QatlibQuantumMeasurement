module

import Mathlib.Tactic.NormNum
import QatlibQuantumMeasurement.Papers.BaganMixed03.BuresOptimalGuess

open QatlibQuantumMeasurement.Papers.BaganMixed03
open Filter Topology

/-- Eqs. (1)–(2): 4-vector Bloch lift unit-sphere property and fidelity bounds. -/
example :
    let r : Fin 3 → ℝ := ![1 / 2, 0, 0]
    eucNormSq (blochLift r) = 1 ∧
    eucNorm (blochLift r) = 1 ∧
    0 ≤ blochLift r 0 ∧
    qubitBuresFidelity r r = (1 + eucDot (blochLift r) (blochLift r)) / 2 :=
  blochLift_unit_and_fidelity_eq (r := ![1 / 2, 0, 0]) (R := ![1 / 2, 0, 0]) (by
    simp [eucNormSq, Fin.sum_univ_three]; norm_num)

/-- Eqs. (3)–(4) & confirmed erratum `e001`: Bures prior normalization (`4/π`, not `2/π`)
and random-guess fidelity `F_rand = 1/2 + 8/(9π²) > 1/2`. -/
example :
    ((4 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ 2 = 1) ∧
    ((2 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ 2 = 1 / 2 ∧
      (2 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ 2 ≠ 1) :=
  ⟨bures_priors_eq3_erratum_eq4_and_frand.1, bures_priors_eq3_erratum_eq4_and_frand.2.1⟩

/-- Eq. (13): exact binomial probability normalization for local `N`-copy orthogonal measurements. -/
example (rx ry : ℝ) :
    (∑ kx ∈ Finset.range (5 + 1), ∑ ky ∈ Finset.range (5 + 1),
      ((Nat.choose 5 kx : ℝ) * ((1 + rx) / 2) ^ kx * ((1 - rx) / 2) ^ (5 - kx)) *
      ((Nat.choose 5 ky : ℝ) * ((1 + ry) / 2) ^ ky * ((1 - ry) / 2) ^ (5 - ky))) = 1 :=
  local_binomial_dist_sum_eq_one 5 rx ry

/-- Sec. V: collective `O(1/N)` vs local optimal `O(N^{-3/4})` vs tomography `O(N^{-1/4})` hierarchy. -/
example :
    Tendsto (fun N : ℕ => ((1 : ℝ) / (N : ℝ)) / ((1 : ℝ) / (N : ℝ) ^ ((3 : ℝ) / 4))) atTop (𝓝 0) ∧
    Tendsto (fun N : ℕ => ((1 : ℝ) / (N : ℝ) ^ ((3 : ℝ) / 4)) / ((1 : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 4)))
      atTop (𝓝 0) :=
  collective_vs_local_asymptotic_hierarchy (ξC := 1) (ξL := 1) (ξT := 1)
    (by norm_num) (by norm_num)
