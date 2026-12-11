module

public import QatlibQuantumMeasurement.Concepts.OverlapLaws
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

/-!
# Two-detector observation law

The recorded categories in arXiv:1610.03714v1, Fig. 4 and the likelihood
preceding Eq. (28). The two detection decisions are conditionally independent
given the source outcome. The two source outcomes may be correlated.
-/

namespace QatlibQuantumMeasurement.Papers.WilliamsLoss16

open scoped BigOperators
open QatlibQuantumMeasurement.Concepts.OverlapLaws

/-- The two detector records for one emitted pair, including no detections. -/
abbrev Readout := Option Bool × Option Bool

/-- A detection records the true bit with its path-specific efficiency. -/
def detProb (η : Bool → ℝ) (i : Bool) : Option Bool → ℝ
  | none => 1 - η i
  | some j => if j = i then η i else 0

/-- All outcomes of one detector account for its whole conditional mass. -/
theorem detTotal (η : Bool → ℝ) (i : Bool) : ∑ o, detProb η i o = 1 := by
  cases i <;> simp [Fintype.sum_option, detProb]

private theorem detNN {η : Bool → ℝ} (hη : ∀ i, η i ∈ Set.Icc (0 : ℝ) 1)
    (i : Bool) (o : Option Bool) : 0 ≤ detProb η i o := by
  cases o with
  | none => exact sub_nonneg.mpr (hη i).2
  | some j =>
    change 0 ≤ if j = i then η i else 0
    split
    · exact (hη i).1
    · exact le_rfl

/-- The two detector decisions given a true outcome pair. -/
def pairKernel (a b : Bool → ℝ) (i : Bool × Bool) (o : Readout) : ℝ :=
  detProb a i.1 o.1 * detProb b i.2 o.2

/-- The marginal probability of a detector record after summing over the
possibly correlated source outcomes. -/
noncomputable def obsMass (p : Bool × Bool → ℝ) (a b : Bool → ℝ) (o : Readout) : ℝ :=
  ∑ i, leftMass p (pairKernel a b) i o

/-- Every recorded category has nonnegative mass for physical efficiencies
and nonnegative input probabilities. -/
theorem obsMassNN {p : Bool × Bool → ℝ} {a b : Bool → ℝ} (hp : ∀ i, 0 ≤ p i)
    (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1) (hb : ∀ j, b j ∈ Set.Icc (0 : ℝ) 1)
    (o : Readout) : 0 ≤ obsMass p a b o :=
  Finset.sum_nonneg fun i _ =>
    mul_nonneg (hp i) (mul_nonneg (detNN ha i.1 o.1) (detNN hb i.2 o.2))

/-- The eight visible categories and the both-missing category exhaust
the incoming probability mass. -/
theorem obsTotal (p : Bool × Bool → ℝ) (a b : Bool → ℝ) (hp : ∑ i, p i = 1) :
    ∑ o, obsMass p a b o = 1 := by
  unfold obsMass
  rw [Finset.sum_comm]
  exact (sum_leftMass p (pairKernel a b) (by
    intro i
    rw [Fintype.sum_prod_type]
    unfold pairKernel
    rw [← Finset.sum_mul_sum, detTotal, detTotal, mul_one])).trans hp

/-- Both detectors register a specific pair only when both paths succeed. -/
theorem bothMass (p : Bool × Bool → ℝ) (a b : Bool → ℝ) (i j : Bool) :
    obsMass p a b (some i, some j) = p (i, j) * (a i * b j) := by
  cases i <;> cases j <;>
    simp [obsMass, leftMass, pairKernel, detProb, Fintype.sum_prod_type]

/-- Alice's single count sums over Bob's two possible missed paths. -/
theorem aliceMass (p : Bool × Bool → ℝ) (a b : Bool → ℝ) (i : Bool) :
    obsMass p a b (some i, none) = a i * ∑ j, p (i, j) * (1 - b j) := by
  cases i <;>
    simp [obsMass, leftMass, pairKernel, detProb, Fintype.sum_prod_type] <;> ring

/-- Bob's single count sums over Alice's two possible missed paths. -/
theorem bobMass (p : Bool × Bool → ℝ) (a b : Bool → ℝ) (j : Bool) :
    obsMass p a b (none, some j) = b j * ∑ i, p (i, j) * (1 - a i) := by
  cases j <;>
    simp [obsMass, leftMass, pairKernel, detProb, Fintype.sum_prod_type] <;> ring

/-- The both-missing probability is Eq. (33)'s efficiency-weighted sum. -/
theorem lostMass (p : Bool × Bool → ℝ) (a b : Bool → ℝ) :
    obsMass p a b (none, none) = ∑ i, p i * ((1 - a i.1) * (1 - b i.2)) :=
  rfl

end QatlibQuantumMeasurement.Papers.WilliamsLoss16
