module

import Mathlib.Tactic.NormNum
import QatlibQuantumMeasurement.Papers.CSBounds12.CompressedBounds
import QatlibQuantumMeasurement.Papers.CSBounds12.MatrixBernsteinAndDFE

open QatlibQuantumMeasurement.Papers.CSBounds12

/-! Ordinary consumer exercising the compiled public API of `CSBounds12` across
`CompressedBounds` and `MatrixBernsteinAndDFE`. -/

example := theorem1_2_matrix_bernstein_eq6_16

example (α : ℝ) (hα : |α| < 1 / 2) : 1 - 4 * α ^ 2 ≤ binEntropy (1 / 2 + α) :=
  binEntropy_ge_one_sub_four_sq α hα

example := lemma4_fano_and_theorem6_lower_bound
example := lemma5_pinching_repaired_lipschitz_and_levy_eq19_20
example := theorem7_low_rank_dfe_certification_eq21_33
example := @ancilla_free_process_tomography_eq37
example := erratum_e001_eq30_scalar_vs_matrix_E
example := erratum_e002_lemma5_lipschitz_intermediate_step
example := erratum_e003_lemma4_eq18_factor_two
