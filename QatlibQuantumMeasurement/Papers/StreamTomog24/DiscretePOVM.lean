module

public import QuantumInfo.Measurements.POVM
public import Mathlib.Data.Fintype.Option
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Completing the approximate Schur-block effects by a failure effect. -/

public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.StreamTomog24

open scoped RealInnerProductSpace ComplexOrder

variable {H O : Type*} [Fintype H] [DecidableEq H] [Fintype O]

/-- Scaling an upper-bounded family by (1+η)⁻¹ and adding its complement
gives the discrete POVM in Lemma 10. -/
noncomputable def discreteSchurPOVM (E : O → HermitianMat H ℂ) (η : ℝ) (hη : 0 ≤ η)
    (hPos : ∀ o, 0 ≤ E o) (hUpper : (∑ o, E o) ≤ (1+η) • (1 : HermitianMat H ℂ)) :
    POVM (Option O) H where
  mats
    | none => 1 - (1+η)⁻¹ • ∑ o, E o
    | some o => (1+η)⁻¹ • E o
  nonneg x := by
    have hη' : 0 < 1+η := by linarith
    cases x with
    | none =>
      refine sub_nonneg.mpr ((smul_le_smul_of_nonneg_left hUpper (inv_nonneg.mpr hη'.le)).trans_eq ?_)
      rw [smul_smul, inv_mul_cancel₀ hη'.ne', one_smul]
    | some o => exact smul_nonneg (inv_nonneg.mpr hη'.le) (hPos o)
  normalized := by
    rw [Fintype.sum_option]
    change 1 - (1+η)⁻¹ • ∑ o, E o + (∑ o, (1+η)⁻¹ • E o) = 1
    rw [← Finset.smul_sum, sub_add_cancel]

/-- The lower bound on the unnormalized effect sum bounds the failure
effect by 2η/(1+η) times the identity, as in Eq. (73). -/
theorem discreteSchurPOVM_failure_effect_le (E : O → HermitianMat H ℂ) (η : ℝ) (hη : 0 ≤ η)
    (hPos : ∀ o, 0 ≤ E o) (hUpper : (∑ o, E o) ≤ (1+η) • (1 : HermitianMat H ℂ))
    (hLower : (1-η) • (1 : HermitianMat H ℂ) ≤ ∑ o, E o) :
    (discreteSchurPOVM E η hη hPos hUpper).mats none ≤
      (2*η/(1+η)) • (1 : HermitianMat H ℂ) := by
  change 1 - (1+η)⁻¹ • ∑ o, E o ≤ _
  have hη' : 0 < 1+η := by linarith
  calc
    _ ≤ 1 - (1+η)⁻¹ • ((1-η) • (1 : HermitianMat H ℂ)) :=
      sub_le_sub_left (smul_le_smul_of_nonneg_left hLower (inv_nonneg.mpr hη'.le)) _
    _ = (1 - (1+η)⁻¹ * (1-η)) • (1 : HermitianMat H ℂ) := by
      rw [smul_smul, sub_smul, one_smul]
    _ = _ := by
      congr 1
      field_simp
      ring

/-- The probability of the failure outcome of the discrete Schur POVM
is at most 2η/(1+η) for every input density state. -/
theorem discreteSchurPOVM_failure_probability_le [DecidableEq O]
    (E : O → HermitianMat H ℂ) (η : ℝ) (hη : 0 ≤ η)
    (hPos : ∀ o, 0 ≤ E o) (hUpper : (∑ o, E o) ≤ (1+η) • (1 : HermitianMat H ℂ))
    (hLower : (1-η) • (1 : HermitianMat H ℂ) ≤ ∑ o, E o) (ρ : MState H) :
    ((discreteSchurPOVM E η hη hPos hUpper).measure ρ) none ≤ 2*η/(1+η) := by
  let Λ := discreteSchurPOVM E η hη hPos hUpper
  change inner ℝ (Λ.mats none) ρ.M ≤ _
  have h := HermitianMat.inner_mono' ρ.nonneg
    (discreteSchurPOVM_failure_effect_le E η hη hPos hUpper hLower)
  simpa only [real_inner_smul_left, HermitianMat.one_inner, ρ.tr, mul_one] using h

end QatlibQuantumMeasurement.Papers.StreamTomog24
