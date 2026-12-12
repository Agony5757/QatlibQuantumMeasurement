module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Nat.Init
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact rescaling of homodyne pattern recurrences

Equations (6)–(7), (10)–(11), (A14) and (A18) of arXiv:2106.12353v1.
The recurrence used for rescaling follows the appendix at every index. The
literal printed Eq. (7) and the discrepancy at the second index are explicit.
-/

namespace QatlibQuantumMeasurement.Papers.HomRecursion21

/-- Eq. (A14) with a seed parameter, or corrected Eq. (7). -/
public noncomputable def regular (x seed : ℝ) : ℕ → ℝ
  | 0 => seed
  | 1 => 2 * x * seed
  | n + 2 =>
    (2 * x * regular x seed (n + 1) - Real.sqrt ((n : ℝ) + 1) * regular x seed n) /
      Real.sqrt ((n : ℝ) + 2)

/-- The regular recurrence literally printed in Eq. (7) of v1. -/
public noncomputable def printed (x seed : ℝ) : ℕ → ℝ
  | 0 => seed
  | 1 => 2 * x * seed
  | n + 2 =>
    (2 * x * printed x seed (n + 1) - Real.sqrt (n : ℝ) * printed x seed n) /
      Real.sqrt ((n : ℝ) + 2)

/-- The exterior irregular recurrence in Eq. (10) or (A18). -/
public noncomputable def exterior (x seed : ℝ) : ℕ → ℝ
  | 0 => seed / x
  | n + 1 => Real.sqrt ((n : ℝ) + 1) / (2 * x) * exterior x seed n

/-- The factorized pattern function in Eq. (6) or (A13). -/
public noncomputable def pattern (x : ℝ) (u v : ℕ → ℝ) (n m : ℕ) : ℝ :=
  2 * x * u n * v m - Real.sqrt ((n : ℝ) + 1) * u (n + 1) * v m -
    Real.sqrt ((m : ℝ) + 1) * u n * v (m + 1)

/-- The exact discrepancy caused by the printed coefficient at index 2. -/
public theorem second_index_gap (x seed : ℝ) :
    printed x seed 2 - regular x seed 2 = seed / Real.sqrt 2 := by
  simp [printed, regular]
  ring

/-- A nonzero seed makes the two printed rules disagree at index 2. -/
public theorem printed_second_ne_appendix (x : ℝ) {seed : ℝ} (hs : seed ≠ 0) :
    printed x seed 2 ≠ regular x seed 2 := by
  intro h
  have hgap := second_index_gap x seed
  rw [h, sub_self] at hgap
  exact (div_ne_zero hs (ne_of_gt (Real.sqrt_pos.2 (by norm_num)))) hgap.symm

/-- The appendix regular recurrence scales at every index. -/
public theorem regular_scaling (x seed scale : ℝ) (n : ℕ) :
    regular x (scale * seed) n = scale * regular x seed n := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one =>
    simp only [regular]
    ring
  | more n h0 h1 =>
    simp only [regular, h0, h1]
    ring

/-- The exterior irregular recurrence scales at every index. -/
public theorem exterior_scaling (x seed scale : ℝ) (m : ℕ) :
    exterior x (scale * seed) m = scale * exterior x seed m := by
  induction m with
  | zero =>
    simp only [exterior]
    ring
  | succ m ih =>
    simp only [exterior, ih]
    ring

/-- Reciprocal rescaling cancels in the pattern function with both actual recurrence tables. -/
public theorem pattern_reciprocal_scaling (x seedU seedV : ℝ) {scale : ℝ}
    (hc : scale ≠ 0) (n m : ℕ) :
    pattern x (regular x (scale * seedU)) (exterior x (scale⁻¹ * seedV)) n m =
      pattern x (regular x seedU) (exterior x seedV) n m := by
  simp only [pattern, regular_scaling, exterior_scaling]
  field_simp

/-- The corrected forward tables with numerical seeds β and β⁻¹ give the
same exterior pattern as the Gaussian-weighted appendix seeds. -/
public theorem exterior_pattern_unchanged (x : ℝ) {β : ℝ} (hb : β ≠ 0) (n m : ℕ) :
    pattern x (regular x β) (exterior x β⁻¹) n m =
      pattern x (regular x (Real.exp (-(x ^ 2)))) (exterior x (Real.exp (x ^ 2))) n m := by
  let c := β * Real.exp (x ^ 2)
  have he : Real.exp (x ^ 2) ≠ 0 := Real.exp_ne_zero _
  have hc : c ≠ 0 := mul_ne_zero hb he
  have hu : c * Real.exp (-(x ^ 2)) = β := by
    rw [Real.exp_neg]
    dsimp [c]
    field_simp
  have hv : c⁻¹ * Real.exp (x ^ 2) = β⁻¹ := by
    dsimp [c]
    field_simp
  have h := pattern_reciprocal_scaling x (Real.exp (-(x ^ 2))) (Real.exp (x ^ 2)) (scale := c) hc n m
  rw [hu, hv] at h
  exact h

/-- Eq. (11) exactly rewrites the factorized formula using the source's
two scaled tables. -/
public theorem pattern_precomputed (x : ℝ) (u v : ℕ → ℝ) (n m : ℕ) :
    pattern x u v n m =
      (2 * x * u n - Real.sqrt ((n : ℝ) + 1) * u (n + 1)) * v m -
        u n * (Real.sqrt ((m : ℝ) + 1) * v (m + 1)) := by
  unfold pattern
  ring

end QatlibQuantumMeasurement.Papers.HomRecursion21
