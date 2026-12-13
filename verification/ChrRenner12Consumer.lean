module

import Mathlib.Tactic.NormNum
import QatlibQuantumMeasurement.Papers.ChrRenner12.PredictionAverage
import QatlibQuantumMeasurement.Papers.ChrRenner12.ConfidenceRegions

open QatlibQuantumMeasurement.Papers.ChrRenner12
open scoped BigOperators ComplexOrder Matrix
open Filter MeasureTheory

/-! Ordinary consumer exercising the compiled public API of `ChrRenner12` across
`PredictionAverage` and `ConfidenceRegions`. -/

/-- Lemma 1: symmetric-subspace dimension bound & operator de Finetti domination. -/
example (n d : ℕ) (hd : 1 ≤ d) : symDim n d ≤ (n + 1) ^ (d - 1) :=
  symDim_le_pow n hd

example {I : Type*} [Fintype I] [DecidableEq I] {P_sym τ ρ : Matrix I I ℂ} {c : ℝ}
    (hPsym : IsStarProjection P_sym) (hschur : (c : ℂ) • τ = P_sym)
    (hρ : ρ.PosSemidef) (hρtr : ρ.trace = 1) (hsupp : P_sym * ρ * P_sym = ρ) :
    ((c : ℂ) • τ - ρ).PosSemidef :=
  (operator_deFinetti_domination_lemma1 hPsym hschur hρ hρtr hsupp).2

/-- Theorem 1 (matrix operator version) and Confirmed Erratum `e001` (Corollary 1 exponent `2/n` vs `4/n`). -/
example {I Outcome : Type*} [Fintype I] [DecidableEq I] [Fintype Outcome]
    (M : Outcome → Matrix I I ℂ) (ρ τ : Matrix I I ℂ)
    (q : Outcome → ℝ) {D ε : ℝ} (hD : 0 < D)
    (hM : ∀ b, (M b).PosSemidef) (hdom : ((D : ℂ) • τ - ρ).PosSemidef)
    (hqn : ∑ b : Outcome, q b = 1)
    (href : ∀ b, (M b * τ).trace.re ≤ q b * (ε / D)) :
    ∑ b : Outcome, (M b * ρ).trace.re ≤ ε :=
  reliable_predictions_theorem1_matrix M ρ τ q hD hM hdom hqn href

example : Real.exp (-(1 / 2 : ℝ)) < 3 / 4 ∧ (3 / 4 : ℝ) < Real.sqrt (3 / 4) :=
  erratum_e001_corollary1_exponent_and_radius.2

/-- Sec. 2 discrete Pinsker inequality, asymptotic radius `O(√(d² ln n / n)) → 0`,
Bloch covering Footnote [45], Cor. 5 Fourier convergence, and App. A polarization uniqueness. -/
example {r : ℕ} (p q : Fin r → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i)
    (hsp : ∑ i : Fin r, p i = 1) (hsq : ∑ i : Fin r, q i = 1) :
    (1 / 2 : ℝ) * (∑ i : Fin r, |p i - q i|) ^ 2 ≤ klDiv p q :=
  pinsker_inequality_discrete p q hp hq hsp hsq

example {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    Tendsto (fun n : ℕ =>
      Real.sqrt ((4 / (n : ℝ)) * (Real.log (2 / ε) + 2 * Real.log (symDim (2 * n) (d ^ 2)))))
      atTop (nhds 0) :=
  (confidence_radius_asymptotic_vanishes hd hε0 hε1).2

example {n ℓ : ℕ} (hℓ : ℓ ≤ n) :
    1 - ((ℓ * (ℓ + 1) : ℕ) : ℝ) / (n + 2 : ℝ) ≤
      ((n.factorial * (n + 1).factorial : ℕ) : ℝ) /
        (((n - ℓ).factorial * (n + ℓ + 1).factorial : ℕ) : ℝ) :=
  (qubit_holevo_fourier_coeff_bounds_cor5 hℓ).1

example {I : Type*} [Fintype I] [DecidableEq I] (B : Matrix I I ℂ)
    (hQ : ∀ x : I → ℂ, star x ⬝ᵥ (B *ᵥ x) = 0) : B = 0 :=
  complex_polarization_uniqueness B hQ
