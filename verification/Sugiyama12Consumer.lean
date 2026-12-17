module

import Mathlib.Tactic.NormNum
import QatlibQuantumMeasurement.Papers.Sugiyama12.AffineBorn
import QatlibQuantumMeasurement.Papers.Sugiyama12.BoundaryEffects

open QatlibQuantumMeasurement.Papers.Sugiyama12

/-! Ordinary consumer exercising the compiled public API of `Sugiyama12` across
`AffineBorn` and `BoundaryEffects`. -/

example := bloch_losses_and_taylor_sec2
example := @cramer_rao_finite_sample_eq14
example := @approxMLE_unique_minimizer_eq23_24

example (a : ℝ) (ha : 0 < a) : erfc a ≤ Real.exp (-(a ^ 2)) / (Real.sqrt Real.pi * a) :=
  erfc_and_gaussian_tail_moments.2.2.1 a ha

example := @schur_moore_penrose_eq32
example := @expectedHS_gaussian_derivation_and_pure_eq30
example := @expectedIF_gaussian_derivation_eq31_33
example := xyz_fisher_nStar_tableI_and_crb_eq34_38
example := erratum_e001_eq25_third_term
example := @erratum_e002_p8_pure_infidelity_scaling
