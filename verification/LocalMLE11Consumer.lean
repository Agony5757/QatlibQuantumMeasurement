module

import Mathlib.Tactic.NormNum
import QatlibQuantumMeasurement.Papers.LocalMLE11.LocalMaxLikelihood
import QatlibQuantumMeasurement.Papers.LocalMLE11.CholeskyLandscape

open QatlibQuantumMeasurement.Papers.LocalMLE11
open scoped Matrix

/-! Ordinary consumer exercising the compiled public API of `LocalMLE11` across
`LocalMaxLikelihood` and `CholeskyLandscape`. -/

/-- Theorem IV.1 (local minima are global under Assumption A1). -/
example {D E : Type*} [TopologicalSpace D]
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E]
    {Ω : Set E} {f : E → ℝ} {x : D → E}
    (hΩ : Convex ℝ Ω) (hf : ConvexOn ℝ Ω f)
    (hA1 : SatisfiesAssumptionA1 x Ω)
    {tHat : D} (hloc : IsLocalMin (fun t => f (x t)) tHat) :
    (∀ y ∈ Ω, f (x tHat) ≤ f y) ∧ (∀ t : D, f (x tHat) ≤ f (x t)) :=
  local_min_is_global_theoremIV1 hΩ hf hA1 hloc

/-- Arbitrary-dimension `d × d` Cholesky existence, uniqueness, and Corollary A. -/
example {d : ℕ} (hd : 0 < d) {F : Matrix (Fin d) (Fin d) ℂ → ℝ}
    (hF : ConvexOn ℝ (densitySet d) F)
    {T : RStarStar d} (hloc : IsLocalMin (fun X : RStarStar d => F (rhoParam X.1)) T) :
    (∀ ρ ∈ densityInterior d, F (rhoParam T.1) ≤ F ρ) ∧
    (∀ X : RStarStar d, F (rhoParam T.1) ≤ F (rhoParam X.1)) :=
  local_min_is_global_corollaryA hd hF hloc

/-- Eq. (15) Gaussian & Multinomial convexity, 1-qubit Eqs. (16)–(17), and confirmed errata `e001`–`e003`. -/
example (f : ℝ) : ConvexOn ℝ (Set.Ioi 0) (fun p : ℝ => (p - f) ^ 2 / (2 * p)) :=
  gaussian_term_convexOn f

example (t₁ t₂ t₃ t₄ : ℝ) :
    ((oneQubitT t₁ t₂ t₃ t₄)ᴴ * oneQubitT t₁ t₂ t₃ t₄).trace =
      ((t₁ ^ 2 + t₂ ^ 2 + t₃ ^ 2 + t₄ ^ 2 : ℝ) : ℂ) :=
  (oneQubit_rhoParam_eq16 t₁ t₂ t₃ t₄).2

example := erratum_eq5_transposed_index
example := erratum_eq10_index_collision 4 (by norm_num)
example := erratum_secV_ic_not_unique
