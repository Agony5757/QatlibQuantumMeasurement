module

import Mathlib.Tactic.NormNum
import QatlibQuantumMeasurement.Papers.CSQST10.GolfingAndNoiseRobustness

open QatlibQuantumMeasurement.Papers.CSQST10
open scoped Matrix

/-- 2-qubit Pauli operator Hermiticity, involution, unbiased completeness and Parseval identity. -/
example (a : Fin 2 → Fin 4) : (pauliWMat a)ᴴ = pauliWMat a ∧ pauliWMat a * pauliWMat a = 1 :=
  ⟨pauliW_hermitian a, pauliW_sq_eq_one a⟩

example (M : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) :
    (((2 : ℂ) ^ Fintype.card (Fin 2))⁻¹) •
        (∑ a : Fin 2 → Fin 4, hsInner M (pauliWMat a) • pauliWMat a) = M :=
  pauliW_completeness_unbiased M

example (M : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) :
    (∑ a : Fin 2 → Fin 4, ‖hsInner M (pauliWMat a)‖ ^ 2) =
      (2 : ℝ) ^ Fintype.card (Fin 2) * ∑ x, ∑ y, ‖M x y‖ ^ 2 :=
  pauliW_parseval_real M

/-- Appendix p. 5 exponential bracket and Theorem 1 total failure / `O(rd log² d)` bounds. -/
example : 1 + (1 / 2 : ℝ) ≤ Real.exp (1 / 2) ∧ Real.exp (1 / 2) ≤ 1 + (1 / 2) + (1 / 2) ^ 2 :=
  exp_bounds_unit_interval (by norm_num)

example :
    let κ₀ : ℝ := 64 * 2 * (1 + Real.log (8 * 16 * 12))
    let κ : ℝ := 12 * κ₀
    4 * 16 * 2 * Real.exp (-κ / 32) +
      12 * (4 * 16 * 2 * Real.exp (-κ₀ / 32)) +
      12 * (2 * 16 * Real.exp (-κ₀ / 64)) ≤ (3 / 8 : ℝ) * Real.exp (-2) ∧
    (3 / 8 : ℝ) * Real.exp (-2) ≤ Real.exp (-2) :=
  theorem1_total_failure_prob_le_exp_neg_mu (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

example {l : ℝ} (hl1 : 1 ≤ l) (hl_ub : l ≤ 6 * Real.log 16) :
    let κ₀ : ℝ := 64 * 1 * (1 + Real.log (8 * 16 * l))
    l * κ₀ * 2 * 16 ≤ 3072 * 1 * 2 * 16 * (Real.log 16) ^ 2 :=
  theorem1_sample_complexity_explicit_O_rd_log_sq (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hl1 hl_ub

/-- Observation 1 exact Eq. (19) constants `(6, 13, 5)` and crude `‖Y‖₂` threshold. -/
example :
    (7 / 16 : ℝ) ≤ 1 / 2 - 1 / 32 ∧
    1 / 32 + (1 / (2 * 16 ^ 2) + Real.sqrt 1 + (1 / 2 : ℝ) * Real.sqrt 16) < Real.sqrt 16 :=
  obs1_crude_Y_norm_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Observation 2 unconditional purity bound Eq. (20) and Eq. (21) factor-of-2 correction. -/
example :
    let p : Fin 2 → ℝ := ![3 / 4, 1 / 4]
    Real.sqrt ((1 - p 0) ^ 2 + ∑ i ∈ Finset.univ.erase (0 : Fin 2), p i ^ 2) ≤
      Real.sqrt 2 * (1 - ∑ i : Fin 2, p i ^ 2) := by
  refine obs2_purity_certifies_pure_approx_eq20 ![3 / 4, 1 / 4] 0 ?_ ?_ ?_
  · intro i; fin_cases i <;> norm_num
  · simp [Fin.sum_univ_two]; norm_num
  · intro i; fin_cases i <;> norm_num

example :
    let m_paper : ℝ := 4 * 2 * 16 / (1 / 10 : ℝ) ^ 2
    (2 * Real.exp (-((1 / 10 : ℝ) ^ 2) * m_paper / (4 * 16)) = 2 * Real.exp (-2) ∧
      Real.exp (-2) < 2 * Real.exp (-((1 / 10 : ℝ) ^ 2) * m_paper / (4 * 16))) ∧
    (∀ m : ℝ, 4 * (2 + Real.log 2) * 16 / (1 / 10 : ℝ) ^ 2 < m →
      2 * Real.exp (-((1 / 10 : ℝ) ^ 2) * m / (4 * 16)) < Real.exp (-2)) :=
  obs2_eq21_chernoff_factor_correction (by norm_num) (by norm_num)

/-- Observation 3 `k`-design moment bound and union bound for `d = 16, r = 2, k = 3`. -/
example :
    let dimS : ℝ := (((16 + 3 - 1).choose 3 : ℕ) : ℝ)
    let ε : ℝ := 1 / (16 : ℝ) ^ 3
    (2 : ℝ) ^ 3 / dimS + ε * Real.sqrt ((2 : ℝ) ^ 3) ≤ ((2 : ℝ) * (3 : ℝ) / (16 : ℝ)) ^ 3 :=
  obs3_kth_moment_bound (by norm_num) (by norm_num) (by norm_num)
