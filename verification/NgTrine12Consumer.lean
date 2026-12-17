module

import Mathlib.Tactic.NormNum
import QatlibQuantumMeasurement.Papers.NgTrine12.Radius
import QatlibQuantumMeasurement.Papers.NgTrine12.MinimaxMeanTrine

open QatlibQuantumMeasurement.Papers.NgTrine12

/-! Ordinary consumer exercising the compiled public API of `NgTrine12` across
`Radius` and `MinimaxMeanTrine`. -/

example := classicalDie_frame_and_minimax_sec2 (K := 3) (N := 4) (by norm_num) (by norm_num)

example (φ0 : ℝ) : ∑ k : Fin 3, trinePOVM φ0 k = 1 :=
  (trine_frame_physicality_and_hs_sec31 φ0).2.2.1

example : trineM1 0 0 0 = 1 ∧ trineL 0 0 0 = 1 :=
  trine_moments_symmetry_and_recurrences_sec32.2.1

example (n : ℕ) :
    trineL n 0 0 = (1 / 6 : ℝ) ^ n * (Nat.factorial (2 * n) : ℝ) / ((Nat.factorial n : ℝ) ^ 2) :=
  trine_closed_forms_eq40_and_eq41.1 n

example := @trine_mean_estimator_physical_sec32
example := eq43_largeN_exponential_interpolation (β := 1) (by norm_num)
example := erratum_e001_classical_moment_gamma_denom
example := erratum_e002_polar_moment_prefactor
