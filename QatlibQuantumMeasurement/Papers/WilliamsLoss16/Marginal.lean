module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.FieldSimp
public import QatlibQuantumMeasurement.Papers.WilliamsLoss16.Detection

@[expose] public section

set_option autoImplicit false

/-!
# Unknown emitted-pair count

The fixed-count likelihood on arXiv:1610.03714v1 PDF page 13 and its
marginal on page 14. This sum weights every nonnegative missing count
equally and retains the observed count factors.
-/

namespace QatlibQuantumMeasurement.Papers.WilliamsLoss16

open scoped BigOperators

/-- A reported pair has at least one recorded detection. -/
abbrev Visible := {o : Readout // o ≠ (none, none)}

/-- The number of emitted pairs that contribute a record. The raw singles
totals count each coincidence twice. These eight category counts count
each visible pair once. -/
def seenCount (c : Visible → ℕ) : ℕ :=
  ∑ o, c o

/-- The number of visible pairs equals the raw single detections minus
the coincidences. This is the source's relation k = s - n. -/
theorem seenCountEq (c : Visible → ℕ) :
    let joint := ∑ i : Bool, ∑ j : Bool, c ⟨(some i, some j), by simp⟩
    let singles := (∑ i : Bool, c ⟨(some i, none), by simp⟩) +
      (∑ j : Bool, c ⟨(none, some j), by simp⟩) + 2 * joint
    seenCount c = singles - joint := by
  dsimp only
  let f (x : Readout) := if h : x ≠ (none, none) then c ⟨x, h⟩ else 0
  have h : (∑ x, f x) = seenCount c := by
    rw [Fintype.sum_eq_add_sum_subtype_ne f (none, none)]
    simp only [f, dite_eq_right (not_not_intro rfl), zero_add, seenCount]
    exact Finset.sum_congr rfl fun o _ => dite_eq_left o.property
  rw [← h]
  simp [Fintype.sum_prod_type, Fintype.sum_option, f]
  omega

/-- The fixed factorial denominator over the recorded categories. -/
def seenFacts (c : Visible → ℕ) : ℕ :=
  ∏ o, (c o).factorial

/-- The product of the recorded-category probabilities raised to the
corresponding counts. -/
noncomputable def seenProd (p : Bool × Bool → ℝ) (a b : Bool → ℝ)
    (c : Visible → ℕ) : ℝ :=
  ∏ o, obsMass p a b o.val ^ c o

/-- The known-emission likelihood evaluated at the number of undetected
pairs, with the entire factorial ratio retained. -/
noncomputable def knownLike (p : Bool × Bool → ℝ) (a b : Bool → ℝ)
    (c : Visible → ℕ) (m : ℕ) : ℝ :=
  ((m + seenCount c).factorial : ℝ) / (m.factorial * (seenFacts c : ℝ)) *
    seenProd p a b c * obsMass p a b (none, none) ^ m

/-- The factorial ratio splits into the negative-binomial coefficient
and a factor that depends only on the visible counts. -/
theorem knownFactor (p : Bool × Bool → ℝ) (a b : Bool → ℝ)
    (c : Visible → ℕ) (m : ℕ) :
    knownLike p a b c m =
      ((seenCount c).factorial / (seenFacts c : ℝ) * seenProd p a b c) *
        ((m + seenCount c).choose (seenCount c) : ℝ) *
        obsMass p a b (none, none) ^ m := by
  have hnat := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left (seenCount c) m)
  rw [Nat.add_sub_cancel] at hnat
  have hf :
      ((m + seenCount c).choose (seenCount c) : ℝ) *
        (seenCount c).factorial * m.factorial = ((m + seenCount c).factorial : ℝ) := by
    exact_mod_cast hnat
  have hm : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
  have hc : (seenFacts c : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.prod_pos fun o _ => Nat.factorial_pos (c o)).ne'
  rw [knownLike, ← hf]
  field_simp

/-- If at least one visible record has positive mass, the all-loss
probability of the actual detector law is strictly below one. -/
theorem lossLtOne {p : Bool × Bool → ℝ} {a b : Bool → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hpt : ∑ i, p i = 1)
    (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1) (hb : ∀ i, b i ∈ Set.Icc (0 : ℝ) 1)
    (o : Visible) (ho : 0 < obsMass p a b o.val) :
    obsMass p a b (none, none) < 1 := by
  classical
  rw [← obsTotal p a b hpt]
  calc
    obsMass p a b (none, none) =
        ∑ x, if x = (none, none) then obsMass p a b x else 0 := by simp
    _ < ∑ x, obsMass p a b x := by
      apply Finset.sum_lt_sum
      · intro x _
        split
        · exact le_rfl
        · exact obsMassNN hp ha hb x
      · exact ⟨o.val, Finset.mem_univ o.val, by simpa [o.property] using ho⟩

/-- At zero differentiation order Eq. (28) sums the fixed-emission likelihoods
over the missing count and gives the power of the detection complement in
Eq. (30). The visible factorial constant is included. -/
theorem lossMarginal {p : Bool × Bool → ℝ} {a b : Bool → ℝ} (c : Visible → ℕ)
    (hp : ∀ i, 0 ≤ p i)
    (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1) (hb : ∀ i, b i ∈ Set.Icc (0 : ℝ) 1)
    (hmiss : obsMass p a b (none, none) < 1) :
    HasSum (knownLike p a b c)
      ((seenCount c).factorial / (seenFacts c : ℝ) * seenProd p a b c /
        (1 - obsMass p a b (none, none)) ^ (seenCount c + 1)) := by
  have hx : ‖obsMass p a b (none, none)‖ < 1 := by
    rwa [Real.norm_eq_abs, abs_of_nonneg (obsMassNN hp ha hb _)]
  have h := (hasSum_choose_mul_geometric_of_norm_lt_one (seenCount c) hx).mul_left
    ((seenCount c).factorial / (seenFacts c : ℝ) * seenProd p a b c)
  simp only [mul_one_div] at h
  convert h using 1
  funext m
  rw [knownFactor, mul_assoc]

end QatlibQuantumMeasurement.Papers.WilliamsLoss16
