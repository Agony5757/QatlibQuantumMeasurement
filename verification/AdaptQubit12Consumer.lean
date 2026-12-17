module

import Mathlib.Tactic.NormNum
import QatlibQuantumMeasurement.Papers.AdaptQubit12.AdaptiveQubitDesign
import QatlibQuantumMeasurement.Papers.AdaptQubit12.AdaptiveOptimality

open QatlibQuantumMeasurement.Papers.AdaptQubit12

/-! Ordinary consumer exercising the compiled public API of `AdaptQubit12` across
`AdaptiveQubitDesign` and `AdaptiveOptimality`. -/

example := @posDef_sqrt_exists
example := @min_eigenvalue_rayleigh_S2
example := theorem1_aOptimality_analytic_solution
example := hs_infidelity_hessian_and_xyz_init_eq41_44
example := @generalized_cramer_rao_appB
example := @adaptive_fisher_expectation_eqC1
example := unconditional_divergence_counterexample_eqC2_C4
example := @ff00_hh11_mutual_info_equivalence_eq29_33

example : ∫ θ in (0 : ℝ)..(Real.pi / 2), (4 / Real.pi) * (Real.sin θ) ^ 2 = 1 :=
  bures_normalization_and_asymptotic_rate_sec2D.1

example := erratum_e001_appA_missing_sq
example := erratum_e002_appB_dummy_indices
