module

import Mathlib.Tactic.NormNum
import QatlibQuantumMeasurement.Papers.RankModel12.RankModelSelection
import QatlibQuantumMeasurement.Papers.RankModel12.ModelSelectionAndCholesky

open QatlibQuantumMeasurement.Papers.RankModel12
open scoped Matrix

/-! Ordinary consumer exercising the compiled public API of `RankModel12` across
`RankModelSelection` and `ModelSelectionAndCholesky`. -/

example (ρ₁ ρ₂ : Matrix (Fin 2) (Fin 2) ℂ)
    (h : ∀ d s, (ρ₁ * pauliProj d s).trace = (ρ₂ * pauliProj d s).trace) : ρ₁ = ρ₂ :=
  pauli_basis_and_identifiability_eq1_5.2.2.2.2.2 ρ₁ ρ₂ h

example := @mit_logLikelihood_concave
example := qmse_and_naive_scaling_eq11 4 100 (by norm_num)
example := @pure_state_hs_trace_norm_p7
example := @coarse_graining_fisher_le_eq13

example {d r : ℕ} (T₁ T₂ : Matrix (Fin d) (Fin d) ℂ)
    (h1 : isStrictRankCholesky d r T₁) (h2 : isStrictRankCholesky d r T₂)
    (hEq : T₁ᴴ * T₁ = T₂ᴴ * T₂) : T₁ = T₂ :=
  cholesky_fixed_rank_parametrization_eq14_18.2.1 T₁ T₂ h1 h2 hEq

example := @discreteKL_nonneg_and_decomp

example :
    rankParamCount 16 1 = 30 ∧ rankParamCount 16 2 = 59 ∧ rankParamCount 16 3 = 86 ∧
    rankParamCount 16 3 - rankParamCount 16 2 = 27 ∧
    rankParamCount 16 2 - rankParamCount 16 1 = 29 ∧
    (3 : ℝ) ^ 4 * ((2 : ℝ) ^ 4 - 1) - rankParamCount 16 10 = 996 :=
  bic_aic_consistency_and_pearson_eq19_23.2.2.2.1

example := erratum_e001_appA_thmA1_pearson_df
example := erratum_e002_p13_cholesky_T11_sign
example := @erratum_e003_eq10_missing_factor_n
example := erratum_e004_p7_cp_dimension 4 (by norm_num)
