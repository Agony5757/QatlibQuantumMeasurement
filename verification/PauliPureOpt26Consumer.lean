module

import Mathlib.Tactic.NormNum
import QatlibQuantumMeasurement.Papers.PauliPureOpt26.PauliPureTreeTomography

open QatlibQuantumMeasurement.Papers.PauliPureOpt26

/-- Lemma 3: exact Bernstein exponent `t² / (2 (B μ + B t / 3)) ≥ γ / 2` for `γ ≥ 1`. -/
example :
    let t : ℝ := 2 * (Real.sqrt (1 * (1 / 4)) + 1)
    (2 : ℝ) / 2 ≤ t ^ 2 / (2 * (1 * (1 / 4) + 1 * t / 3)) :=
  (bernstein_variance_and_exponent_lemma3.{0}.2 1 (1 / 4) 2 (by norm_num) (by norm_num) (by norm_num)).1

/-- Pure-state Frobenius identity `2 (1 - |⟨φ|ψ⟩|²)` and confirmed erratum `e001` on Lemma 4 p. 7. -/
example :
    let φ : Fin 2 → ℂ := ![1, 0]
    let ψ : Fin 2 → ℂ := ![0, 1]
    frobNormSq (pureDensity φ - pureDensity ψ) = 2 ∧
    frobNormSq (pureDensity φ - pureDensity ψ) ≠ 1 := by
  have hφ : ketNormSq (![1, 0] : Fin 2 → ℂ) = 1 := by simp [ketNormSq, Fin.sum_univ_two]
  have hψ : ketNormSq (![0, 1] : Fin 2 → ℂ) = 1 := by simp [ketNormSq, Fin.sum_univ_two]
  have horth : ketInner (![1, 0] : Fin 2 → ℂ) (![0, 1] : Fin 2 → ℂ) = 0 := by
    simp [ketInner, Fin.sum_univ_two]
  exact (pure_frob_dist_sq_identity_and_erratum_e001 ![1, 0] ![0, 1] hφ hψ).2.2 horth

/-- Theorem 6 / Algorithm 1: total measurement count across `n` levels and `K` dyadic grid scales. -/
example (grid : Fin 3 → ℝ) (hgrid : ∀ g, 0 < grid g) :
    ∑ ℓ : Fin 4, ∑ g : Fin 3,
      (1 * (grid g / (1 / 10)) * (2 : ℝ) ^ ℓ.val * (4 : ℝ) ^ 2) *
      (1 * (2 : ℝ) ^ (4 - ℓ.val) / grid g) =
    1 * 1 * (4 : ℝ) ^ 3 * (3 : ℝ) * (2 : ℝ) ^ 4 / (1 / 10) :=
  (tree_induction_root_fidelity_and_copy_complexity_thm6.{0} 4 3 (ε := 1 / 10) (C := 1) (C0 := 1)
    (by norm_num)).2.2 grid hgrid

/-- Theorem 10: exact 2-qubit Pauli Parseval / Frobenius isometry. -/
example (Δ : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) (hH : Δ.conjTranspose = Δ) :
    frobNormSq Δ =
      4 * (2 : ℝ) ^ 2 * ((1 / (4 : ℝ) ^ 2) *
        ∑ a : Fin 2 → Fin 4, ((Matrix.trace (Δ * pauliN a)).re / 2) ^ 2) :=
  (pauli_frobenius_isometry_and_rademacher_reduction_thm10 Δ hH).1

/-- Algorithm 3 total query count `(J + 1) m0 / α²` and Algorithm 4 confirmed erratum `e002`. -/
example :
    min ((1 : ℝ) * (-1 : ℝ)) (16 * (4 : ℝ) ^ (-(0 : ℤ))) < 0 :=
  truncation_lemma14_lemma15_and_erratum_e002.{0}.2.1.1

/-- Lemma 17 & Theorem 11: square-root error transfer from quadratic to linear error. -/
example (qh r : ℝ) (hqh : 0 ≤ qh) (hr : 0 ≤ r)
    (herr : |qh ^ 2 - r| ≤ 2 * (1 / 10) * Real.sqrt r + 9 * (1 / 10) ^ 2) :
    |qh - Real.sqrt r| ≤ (2 + Real.sqrt 9) * (1 / 10) :=
  multiscale_aggregation_and_sqrt_transfer_lemma17_thm11.2.2.2 qh r (1 / 10) 2 9
    hqh hr (by norm_num) (by norm_num) (by norm_num) herr
