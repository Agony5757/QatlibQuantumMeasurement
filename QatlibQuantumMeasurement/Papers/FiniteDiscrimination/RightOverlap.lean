module

public import QatlibQuantumMeasurement.Concepts.ProductOverlapLaws

@[expose] public section

set_option autoImplicit false
open scoped BigOperators

/-!
# Finite two-copy right-overlap masses

This module proves the right-weighted analogues of the finite two-copy left-overlap
laws for abstract weights and kernels. It does not construct operator spectral
decompositions or prove the finite-size error bounds in Section 4.
-/

namespace QatlibQuantumMeasurement.Papers.FiniteDiscrimination.RightOverlap

open QatlibQuantumMeasurement.Concepts.OverlapLaws
open QatlibQuantumMeasurement.Concepts.ProductOverlapLaws

/-- The two-copy right-overlap mass factors pointwise into the two one-copy masses. -/
theorem prodRightMass_pointwise {I J : Type*} (b : J → ℝ) (k : I → J → ℝ)
    (i₁ i₂ : I) (j₁ j₂ : J) :
    rightMass (prodWeight b) (prodKernel k) (i₁, i₂) (j₁, j₂) =
      rightMass b k i₁ j₁ * rightMass b k i₂ j₂ := by
  simp only [rightMass, prodWeight, prodKernel]
  ac_rfl

/-- The finite two-copy right-overlap mass has total mass one when the one-copy
weight is normalized and every one-copy kernel column is normalized. -/
theorem prodRightMass_total {I J : Type*} [Fintype I] [Fintype J]
    (b : J → ℝ) (k : I → J → ℝ)
    (hb : ∑ j, b j = 1)
    (hcol : ∀ j, ∑ i, k i j = 1) :
    ∑ i : I × I, ∑ j : J × J,
      rightMass (prodWeight b) (prodKernel k) i j = 1 := by
  have hcolProd : ∀ j : J × J, ∑ i : I × I, prodKernel k i j = 1 := by
    intro j
    calc
      ∑ i : I × I, prodKernel k i j
          = ∑ i₁ : I, ∑ i₂ : I, k i₁ j.1 * k i₂ j.2 := by
              simp only [Fintype.sum_prod_type, prodKernel]
      _ = (∑ i₁ : I, k i₁ j.1) * (∑ i₂ : I, k i₂ j.2) := by
              rw [Finset.sum_mul]
              simp only [Finset.mul_sum]
      _ = 1 := by
              rw [hcol j.1, hcol j.2, mul_one]
  calc
    ∑ i : I × I, ∑ j : J × J,
        rightMass (prodWeight b) (prodKernel k) i j
        = ∑ j : J × J, prodWeight b j :=
            QatlibQuantumMeasurement.Concepts.OverlapLaws.sum_rightMass (prodWeight b) (prodKernel k) hcolProd
    _ = (∑ j₁ : J, b j₁) * (∑ j₂ : J, b j₂) := by
            simp only [Fintype.sum_prod_type, prodWeight]
            rw [Finset.sum_mul]
            simp only [Finset.mul_sum]
    _ = 1 := by
            rw [hb, mul_one]

end QatlibQuantumMeasurement.Papers.FiniteDiscrimination.RightOverlap
