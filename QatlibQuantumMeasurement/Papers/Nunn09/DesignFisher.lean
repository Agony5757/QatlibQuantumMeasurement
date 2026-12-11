module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.Nunn09

variable {Α Γ : Type*} {d : ℕ}

/-- The `i`-th component of the score of outcome `α` in setting `γ`,
`∂_i log p_{αγ} = a_{αγ,i} / p_{αγ}`. -/
noncomputable def score (p : Α → Γ → ℝ) (a : Α → Γ → Fin d → ℝ) (α : Α) (γ : Γ)
    (i : Fin d) : ℝ :=
  a α γ i / p α γ

/-- The `(i,j)` entry of the score Gram matrix of one outcome `α` in one setting
`γ`, weighted by the outcome probability: `p_{αγ} s_i s_j` with `s = a/p`. -/
noncomputable def scoreGramEntry (p : Α → Γ → ℝ) (a : Α → Γ → Fin d → ℝ)
    (α : Α) (γ : Γ) (i j : Fin d) : ℝ :=
  p α γ * (score p a α γ i * score p a α γ j)

/-- Reusable scalar identity: weighting a product of two score components by
the outcome probability removes one factor of `p` from the denominator. -/
private theorem prob_mul_div_div {p x y : ℝ} (hp : p ≠ 0) :
    p * ((x / p) * (y / p)) = x * y / p := by
  field_simp

variable [Fintype Α] [Fintype Γ]

/-- Eq. (21), entrywise: the design-weighted score Gram formula is the
weighted sum of derivative products divided by the outcome probability. -/
theorem weightedScoreGram_eq_fisherEntry (alloc : Γ → ℝ) (p : Α → Γ → ℝ)
    (a : Α → Γ → Fin d → ℝ) (hp : ∀ α γ, 0 < p α γ) (i j : Fin d) :
    (∑ α, ∑ γ, alloc γ * scoreGramEntry p a α γ i j) =
      ∑ α, ∑ γ, alloc γ * a α γ i * a α γ j / p α γ := by
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun γ _ => ?_
  rw [scoreGramEntry, score, score, prob_mul_div_div (hp α γ).ne']
  ring

end QatlibQuantumMeasurement.Papers.Nunn09
