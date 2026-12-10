module

public import QatlibQuantumMeasurement.Concepts.OverlapLaws
public import QatlibQuantumMeasurement.Concepts.UnitaryOverlap

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.NussCher09

open QatlibQuantumMeasurement.Concepts.OverlapLaws

/-- The two classical laws in Eq. (11) are probability laws. The squared entries
of the unitary change of eigenbasis give their overlap kernel. -/
theorem overlap_laws_are_probabilities {I : Type*} [Fintype I] [DecidableEq I]
    (U : Matrix I I ℂ) (hU : U ∈ Matrix.unitaryGroup I ℂ) (a b : I → ℝ)
    (ha : ∑ i, a i = 1) (hb : ∑ j, b j = 1)
    (ha_nonneg : ∀ i, 0 ≤ a i) (hb_nonneg : ∀ j, 0 ≤ b j) :
    (∑ i, ∑ j, a i * Complex.normSq (U i j)) = 1 ∧
    (∑ i, ∑ j, b j * Complex.normSq (U i j)) = 1 ∧
    (∀ i j, 0 ≤ a i * Complex.normSq (U i j)) ∧
    (∀ i j, 0 ≤ b j * Complex.normSq (U i j)) := by
  let k : I → I → ℝ := fun i j => Complex.normSq (U i j)
  exact ⟨(sum_leftMass a k (sum_normSq_row U hU)).trans ha,
    (sum_rightMass b k (sum_normSq_col U hU)).trans hb,
    leftMass_nonneg a k ha_nonneg (fun i j => Complex.normSq_nonneg (U i j)),
    rightMass_nonneg b k hb_nonneg (fun i j => Complex.normSq_nonneg (U i j))⟩

end QatlibQuantumMeasurement.Papers.NussCher09
