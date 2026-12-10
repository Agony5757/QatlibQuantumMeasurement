module

public import QatlibQuantumMeasurement.Concepts.OverlapLaws
public import QatlibQuantumMeasurement.Concepts.UnitaryOverlap

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.NussCher09

open QatlibQuantumMeasurement.Concepts.OverlapLaws

/-- The two classical laws in Eq. (11) have total mass one because a change of
orthonormal eigenbasis is unitary and both eigenvalue lists have unit sum. -/
theorem overlap_laws_normalized {I : Type*} [Fintype I] [DecidableEq I]
    (U : Matrix I I ℂ) (hU : U ∈ Matrix.unitaryGroup I ℂ) (a b : I → ℝ)
    (ha : ∑ i, a i = 1) (hb : ∑ j, b j = 1) :
    (∑ i, ∑ j, a i * Complex.normSq (U i j)) = 1 ∧
    (∑ i, ∑ j, b j * Complex.normSq (U i j)) = 1 := by
  let k : I → I → ℝ := fun i j => Complex.normSq (U i j)
  exact ⟨(sum_leftMass a k (sum_normSq_row U hU)).trans ha,
    (sum_rightMass b k (sum_normSq_col U hU)).trans hb⟩

end QatlibQuantumMeasurement.Papers.NussCher09
