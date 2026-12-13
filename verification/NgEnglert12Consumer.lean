module

import Mathlib.Tactic.NormNum
import QatlibQuantumMeasurement.Papers.NgEnglert12.MeanRisk
import QatlibQuantumMeasurement.Papers.NgEnglert12.MinimaxEstimators

open QatlibQuantumMeasurement.Papers.NgEnglert12
open scoped BigOperators Matrix

/-! Ordinary consumer exercising the compiled public API of `NgEnglert12` across
`MeanRisk` and `MinimaxEstimators`. -/

/-- Fact 1 & Fact 2, Confirmed Errata `e001`, `e003`, `e004`. -/
example := erratum_e001_appA_sign_false
example := erratum_e004_eq31_effect_vs_dual

example (sHat s : Fin 3 → ℝ) :
    sqErr (qubitBloch sHat) (qubitBloch s) =
      2 * ((1 / 2 : ℝ) * Real.sqrt (blochNormSq fun i => sHat i - s i)) ^ 2 :=
  (erratum_e003_qubit_traceDist_sq_factor_two sHat s).2.1

/-- Explicit 2×2 tetrahedral SIC-POM and Eq. (30) physicality boundary. -/
example : IsSICPOMS (1 / 2 : ℝ) (1 / 3 : ℝ) tetraEffect :=
  tetraEffect_isSIC

example {p : Fin 4 → ℝ} (hp : ∑ k : Fin 4, p k = 1) :
    IsDensityMatrix (sicState (1 / 2 : ℝ) tetraEffect p) ↔
      ∑ k : Fin 4, (p k) ^ 2 ≤ 1 / 3 :=
  (tetra_physical_iff_eq30 hp).1

/-- Classical `K`-sided die unique minimax theorem Eqs. (22)–(25) & asymptotics. -/
example {N m : ℕ} (hN : 0 < N) :
    let K := m + 1
    ∀ p : Fin K → ℝ, IsProbabilityWeights p →
      vecRisk multinomLik (minimaxDieEst N K) p = (1 - 1 / (K : ℝ)) / (Real.sqrt N + 1) ^ 2 :=
  fun p hp => (classicalDie_unique_minimax (m := m) hN).1 p hp

/-- Quantum qubit Eq. (38) full-rank admissibility and Eq. (39) restricted minimax existence. -/
example {N : ℕ} (hN : 0 < N) :
    let B := {s : Fin 3 → ℝ | blochNormSq s ≤ 1}
    let Rq := fun ε s => 6 * vecRisk multinomLik (qubitAdmixProbs N ε) (tetraBornProb s)
    ∃ ε_opt ∈ Set.Icc (0 : ℝ) (1 / 4 : ℝ),
      ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 4 : ℝ),
        sSup (Rq ε_opt '' B) ≤ sSup (Rq ε '' B) :=
  (qubitAdmix_restricted_minimax_exists_eq39 hN).2
