module

import Mathlib.Tactic.NormNum
import QatlibQuantumMeasurement.Papers.BlumeKohout10.HedgedLikelihoodBounds

open QatlibQuantumMeasurement.Papers.BlumeKohout10
open scoped ComplexOrder

/-- Classical add-`β` estimator validity, optimality (Eq. 8) and likelihood-ratio lower bound `e^{-Kβ}`. -/
example :
    let n : Fin 3 → ℝ := ![2, 0, 1]
    (∀ k, 0 < addBetaEst n (1 / 2) k) ∧
    (∑ k : Fin 3, addBetaEst n (1 / 2) k = 1) ∧
    (∀ k, (1 / 2 : ℝ) / ((∑ j : Fin 3, n j) + (3 : ℝ) * (1 / 2)) ≤ addBetaEst n (1 / 2) k) := by
  refine addBetaEst_valid (by norm_num) ?_ (by norm_num)
  intro k; fin_cases k <;> norm_num

example {p : Fin 2 → ℝ} (hp : ∀ k, 0 < p k) (hsp : ∑ k : Fin 2, p k = 1) :
    Real.exp (-((2 : ℝ) * (1 / 2))) * (∏ k : Fin 2, (p k) ^ ((![3, 0] : Fin 2 → ℝ) k)) ≤
      ∏ k : Fin 2, (addBetaEst ![3, 0] (1 / 2) k) ^ ((![3, 0] : Fin 2 → ℝ) k) := by
  refine classical_addBeta_likelihood_ratio_ge_exp (by norm_num) ?_ (by norm_num) hp hsp
  intro k; fin_cases k <;> norm_num

/-- Quantum Hadamard inequality `det ρ ≤ ∏ ρ_{kk}` and single-basis quantum add-`β` optimality. -/
example {ρ : Matrix (Fin 2) (Fin 2) ℂ} (hρ : ρ.PosDef) :
    (∀ k : Fin 2, 0 < (ρ k k).re) ∧ ρ.det.re ≤ ∏ k : Fin 2, (ρ k k).re :=
  posDef_det_le_prod_diag hρ

/-- General POVM HMLE likelihood-ratio lower bound `L(ρH) ≥ e^{-dβ} L(σ)` (Eq. 10). -/
example {E : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ} {ρH σ : Matrix (Fin 2) (Fin 2) ℂ}
    (hρH : ρH.PosDef) (hσ : σ.PosSemidef)
    (hρE : ∀ i, 0 ≤ (ρH * E i).trace.re) (hσE : ∀ i, 0 ≤ (σ * E i).trace.re)
    (hLpos : 0 < povmLikelihood E ![2, 1] ρH)
    (hmax : ∀ t : ℝ, 0 < t → t < 1 →
      hedgedLikelihood (1 / 2) (povmLikelihood E ![2, 1])
          (((1 - t : ℝ) : ℂ) • ρH + ((t : ℝ) : ℂ) • σ) ≤
        hedgedLikelihood (1 / 2) (povmLikelihood E ![2, 1]) ρH) :
    Real.exp (-((2 : ℝ) * (1 / 2))) * povmLikelihood E ![2, 1] σ ≤
      povmLikelihood E ![2, 1] ρH := by
  refine quantum_hmle_likelihood_ratio_ge_exp E ?_ (by norm_num) hρH hσ hρE hσE hLpos hmax
  intro i; fin_cases i <;> norm_num

/-- Confirmed errata `e001` (Eq. 6 `∏ n_k^β` vanishes on zero counts) & `e002` (Fig. 1 Bloch radius `r²`). -/
example :
    let n : Fin 2 → ℝ := ![1, 0]
    let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let β : ℝ := 1
    (∏ k : Fin 2, (n k) ^ β) * (∏ k : Fin 2, (p k) ^ (n k)) = 0 ∧
    (∏ k : Fin 2, (p k) ^ (n k + β)) = 1 / 8 ∧
    (∏ k : Fin 2, (n k) ^ β) * (∏ k : Fin 2, (p k) ^ (n k)) ≠
      ∏ k : Fin 2, (p k) ^ (n k + β) :=
  eq6_printed_nk_pow_beta_fails

example :
    let trSq : ℝ := (1 + (0 : ℝ) ^ 2) / 2
    2 * trSq - 1 = (0 : ℝ) ^ 2 ∧ ((0 : ℝ) = 0 → (1 + trSq) / 2 = 3 / 4 ∧ (1 + trSq) / 2 ≠ (0 : ℝ) ^ 2) :=
  qubit_bloch_radius_sq_formula 0
