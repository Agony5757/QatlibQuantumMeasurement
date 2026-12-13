module

import Mathlib.Tactic.NormNum
import QatlibQuantumMeasurement.Papers.Zapatrin04.ContinuousEnsemble

open QatlibQuantumMeasurement.Papers.Zapatrin04
open scoped BigOperators Matrix

/-! Ordinary consumer exercising the compiled public API of `Zapatrin04.ContinuousEnsemble`. -/

/-- Eqs. (4)–(6): Lüders state & a posteriori relative entropy properties. -/
example {n : ℕ} {p : Fin n → ℝ} (hp_nn : ∀ k, 0 ≤ p k) (hp_sum : ∑ k, p k = 1)
    {φ : Fin n → ℂ} (hφ_unit : ∑ k, Complex.normSq (φ k) = 1)
    (hφ_pos : ∀ k, 0 < Complex.normSq (φ k)) :
    0 ≤ aPosterioriRelEnt p φ ∧
    (aPosterioriRelEnt p φ = 0 ↔ ∀ k, p k = Complex.normSq (φ k)) :=
  (luders_and_aPosterioriRelEnt_eq4_eq6 hp_nn hp_sum hφ_unit hφ_pos).2.2.2.2

/-- Eqs. (10)–(11): circle phase cancellation, uniform `n`-torus ensemble, and 2D real example. -/
example :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (-Complex.I * (θ : ℂ)) = 0) :=
  circle_phase_integral_zero.1

example {n : ℕ} {p : Fin n → ℝ} (hp_pos : ∀ k, 0 < p k) (hp_sum : ∑ k, p k = 1) :
    ∀ θ : Fin n → ℝ, aPosterioriRelEnt p (torusVec p θ) = 0 :=
  fun θ => ((limit_torus_ensemble_eq10_eq11 hp_pos hp_sum).1 θ).2.2

/-- Appendix Lemma 1 (Eqs. 13–15) & Legendre's Beta integral Eq. (14). -/
example {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    ∫ u in (0 : ℝ)..1, u ^ α * (1 - u) ^ β =
      Real.Gamma (α + 1) * Real.Gamma (β + 1) / Real.Gamma (α + β + 2) :=
  real_beta_integral hα hβ

example {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    ∫ x in (0 : ℝ)..(Real.pi / 2),
      (Real.sin x) ^ (2 * α + 1) * (Real.cos x) ^ (2 * β + 1) =
      (1 / 2 : ℝ) * (Real.Gamma (α + 1) * Real.Gamma (β + 1) / Real.Gamma (α + β + 2)) :=
  legendre_beta_integral_eq14 hα hβ

example (n : ℕ) :
    sphereMomentIntegral n (fun _ => 0) = 2 * Real.pi ^ (n + 1) / (Nat.factorial n : ℝ) :=
  sphere_moment_lemma1_eq13_eq15.2.2 n

/-- Appendix Lemma 2 (Eqs. 16–17) & Repaired Theorem 3 (Eqs. 7–9, 18). -/
example {n : ℕ} (a : Fin (n + 1) → ℝ) (ha : ∀ k, 0 ≤ a k) :
    opIntegral a =
      (((2 * Real.pi ^ (n + 1) * (∏ i : Fin (n + 1), Real.Gamma (a i + 1))) /
        Real.Gamma (1 + (n + 1 : ℝ) + ∑ i : Fin (n + 1), a i) : ℝ) : ℂ) •
        (Matrix.diagonal (fun k => (a k : ℂ)) + 1) :=
  (opIntegral_lemma2_eq17 a ha).2.2

example {n : ℕ} {p : Fin (n + 1) → ℝ} (hp_pos : ∀ k, 0 < p k) (hp_sum : ∑ k, p k = 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let N : ℝ := (n + 1 : ℝ)
    let a : Fin (n + 1) → ℝ := fun k => N * (1 - ε) * p k / ε
    repairedGibbsNorm p ε * Real.exp ((N * (1 - ε) / ε) * vnEntropy p) *
      sphereMomentIntegral n a = 1 :=
  ((gibbs_ensemble_theorem3_repaired hp_pos hp_sum).1 hε0 hε1).2.1

/-- Confirmed errata `e001`–`e003`. -/
example := erratum_e001_theorem3_eq18_missing_eps_div_n.2
example := erratum_e002_lemma2_ratio_extra_gamma
example : Real.exp (-2 * (1 : ℝ)) < 1 :=
  (erratum_e003_torus_missing_i (n := 1) (p := fun _ => 1) (by simp) (fun _ => by norm_num) (by norm_num)).2
