module

import Mathlib.Tactic.NormNum
import QatlibQuantumMeasurement.Papers.BlumeKohout12.RegionCoverage
import QatlibQuantumMeasurement.Papers.BlumeKohout12.ConfidenceRegions

open QatlibQuantumMeasurement.Papers.BlumeKohout12

/-! Ordinary consumer exercising the compiled public API of `BlumeKohout12` across
`RegionCoverage` and `ConfidenceRegions`. -/

example {S D : Type*} [Fintype S] [Fintype D] (P v : S → ℝ) (hv : ∀ ρ, 0 ≤ v ρ)
    (L : S → D → ℝ) (w : S → D → ℝ) :
    avgExpectedVol P v L w = ∑ d : D, uncondProb P L d * ∑ ρ : S, v ρ * w ρ d :=
  ((pr_region_optimality_eq3_eq8_def3 P v hv L).1 w).1

example {d m : ℕ} (E : Fin m → Matrix (Fin d) (Fin d) ℂ) (cnt : Fin m → ℕ) (logLmax lam : ℝ) :
    Convex ℝ {ρ ∈ posLikStateSet E cnt | prodLRStat E cnt logLmax ρ < lam} :=
  (lrRegion_convex_and_nested_def1 E cnt logLmax).2.2.2.1 lam

example := @finite_povm_lr_tail_and_schur_bound_lemma1

example := erratum_e001_lemma1_proof_exp_sign
example := erratum_e002_lemma1_N1_counterexample (d := 2) (by norm_num)
example := erratum_e003_log_likelihood_concave_not_convex
