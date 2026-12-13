module

import Mathlib.Tactic.NormNum
import QatlibQuantumMeasurement.Papers.JointSIC11.JointProductSIC
import QatlibQuantumMeasurement.Papers.JointSIC11.AnisotropyAndMultipartite

open QatlibQuantumMeasurement.Papers.JointSIC11
open scoped BigOperators Matrix

/-! Ordinary consumer exercising the compiled public API of `JointSIC11` across
`JointProductSIC` and `AnisotropyAndMultipartite`. -/

/-- Sec. III.A Eqs. (19)–(21) exact Wigner semicircle normalization and mean trace distance. -/
example {d : ℕ} (hd : 1 ≤ d) {E_M : ℝ} (hEM : 0 ≤ E_M) :
    let R : ℝ := Real.sqrt (2 * (d : ℝ))
    Real.sqrt (2 * E_M / (d : ℝ) ^ 2) *
        ((1 / 2 : ℝ) * ∫ x in (-R)..R, |x| * ((1 / Real.pi) * Real.sqrt (2 * (d : ℝ) - x ^ 2))) =
      (4 / (3 * Real.pi)) * Real.sqrt ((d : ℝ) * E_M) :=
  (wigner_semicircle_trace_distance_eq19_eq21 hd hEM).2.2

/-- Sec. III.B–C frame potential bounds, SIC-POM `Φ₃`, and white-noise SIC-POM Eqs. (30)–(32). -/
example {d : ℕ} (hd : 2 ≤ d) :
    let Φ3_sic : ℝ := (1 / (d : ℝ) ^ 2) *
        ((d : ℝ) ^ 2 * 1 + (d : ℝ) ^ 2 * ((d : ℝ) ^ 2 - 1) * (1 / ((d : ℝ) + 1)) ^ 3)
    Φ3_sic = ((d : ℝ) ^ 2 + 3 * (d : ℝ)) / ((d : ℝ) + 1) ^ 2 :=
  (frame_potential_bounds_and_sic_phi3 hd).2.2.1

/-- Sec. III.D qubit tetrahedron Bloch covariance Eq. (38) and leg eigenvalues Eq. (39). -/
example (N z : ℝ) :
    qubitBlochCov N (z • tetraVec 0) *ᵥ tetraVec 0 = ((3 - z) * (1 + z) / N) • tetraVec 0 :=
  ((qubit_sic_bloch_covariance_and_leg_eigenvalues_eq33_eq39 N).2.2.2.2 z).2.1

example {N s : ℝ} (hN : 0 < N) (hs : s ^ 2 < 9) :
    ((4 / (3 * Real.pi)) * Real.sqrt (2 * jointSICMSE 2 N ((1 + s ^ 2) / 2))) /
      ((1 / 2 : ℝ) * (2 * Real.sqrt (2 / Real.pi) * Real.sqrt ((3 - s ^ 2 / 3) / N))) =
      Real.sqrt (8 / (3 * Real.pi)) :=
  (qubit_isotropic_trace_distance_eq37 hN hs).2

/-- Sec. IV.A Fig. 3 global maximum `34 / 25` at `(3, 3)`, strict monotonicity, and Sec. IV.B exponential ratio. -/
example (d₁ d₂ : ℕ) (h1 : 2 ≤ d₁) (h2 : 2 ≤ d₂) :
    bipartiteMixedMSERatio d₁ d₂ ≤ 34 / 25 :=
  (bipartite_mse_ratio_global_max_and_monotonicity.2.1 d₁ d₂ h1 h2).1

example (d₁ d₂ : ℕ) (h1 : 3 ≤ d₁) (h2 : 2 ≤ d₂) :
    bipartiteMixedMSERatio (d₁ + 1) d₂ < bipartiteMixedMSERatio d₁ d₂ :=
  bipartite_mse_ratio_global_max_and_monotonicity.2.2.1 d₁ d₂ h1 h2

example {k : ℕ} (d : Fin k → ℕ) (hd : ∀ j, 2 ≤ d j) (trFinv : Fin k → ℝ)
    (hopt : ∀ j, 1 + ((d j : ℝ) + 1) * ((d j : ℝ) ^ 2 - 1) ≤ trFinv j)
    {N : ℝ} (hN : 0 < N) :
    multipartiteProductSICMSE d N (1 / (∏ j : Fin k, (d j : ℝ))) ≤
      (1 / ((∏ j : Fin k, (d j : ℝ)) * N)) * ((∏ j : Fin k, trFinv j) - 1) :=
  (multipartite_product_optimality_and_exponential_ratio_eq40_eq46 d hd trFinv hopt hN).1
