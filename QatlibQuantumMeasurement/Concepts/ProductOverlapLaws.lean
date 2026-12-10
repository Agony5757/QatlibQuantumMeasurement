module

public import QatlibQuantumMeasurement.Concepts.OverlapLaws
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

set_option autoImplicit false
open scoped BigOperators

/-!
# Finite two-copy overlap masses

This module formalizes the finite probability ingredient behind the two-copy case of
the product construction discussed after Eq. (6) in Audenaert–Mosonyi–Verstraete.
It concerns abstract finite weights and kernels only. The operator spectral
decompositions, their tensor products, and the finite-size bounds in Section 4 are
separate from this module.
-/

namespace QatlibQuantumMeasurement.Concepts.ProductOverlapLaws

open QatlibQuantumMeasurement.Concepts.OverlapLaws

/-- The two-copy product of a one-copy left weight. -/
def prodWeight {I : Type*} (a : I → ℝ) (i : I × I) : ℝ :=
  a i.1 * a i.2

/-- The two-copy product kernel formed from two copies of a one-copy kernel. -/
def prodKernel {I J : Type*} (k : I → J → ℝ) (i : I × I) (j : J × J) : ℝ :=
  k i.1 j.1 * k i.2 j.2

/-- The two-copy left-overlap mass factors pointwise into the two one-copy masses. -/
theorem prodLeftMass_pointwise {I J : Type*} (a : I → ℝ) (k : I → J → ℝ)
    (i₁ i₂ : I) (j₁ j₂ : J) :
    leftMass (prodWeight a) (prodKernel k) (i₁, i₂) (j₁, j₂) =
      leftMass a k i₁ j₁ * leftMass a k i₂ j₂ := by
  simp only [leftMass, prodWeight, prodKernel]
  ac_rfl

/-- The finite two-copy left-overlap mass has total mass one when the one-copy
weight is normalized and every one-copy kernel row is normalized. -/
theorem prodLeftMass_total {I J : Type*} [Fintype I] [Fintype J]
    (a : I → ℝ) (k : I → J → ℝ)
    (ha : ∑ i, a i = 1)
    (hrow : ∀ i, ∑ j, k i j = 1) :
    ∑ i : I × I, ∑ j : J × J,
      leftMass (prodWeight a) (prodKernel k) i j = 1 := by
  have hrowProd : ∀ i : I × I, ∑ j : J × J, prodKernel k i j = 1 := by
    intro i
    calc
      ∑ j : J × J, prodKernel k i j
          = ∑ j₁ : J, ∑ j₂ : J, k i.1 j₁ * k i.2 j₂ := by
              simp only [Fintype.sum_prod_type, prodKernel]
      _ = (∑ j₁ : J, k i.1 j₁) * (∑ j₂ : J, k i.2 j₂) := by
              rw [Finset.sum_mul]
              simp only [Finset.mul_sum]
      _ = 1 := by
              rw [hrow i.1, hrow i.2, mul_one]
  calc
    ∑ i : I × I, ∑ j : J × J,
        leftMass (prodWeight a) (prodKernel k) i j
        = ∑ i : I × I, prodWeight a i :=
            QatlibQuantumMeasurement.Concepts.OverlapLaws.sum_leftMass (prodWeight a) (prodKernel k) hrowProd
    _ = (∑ i₁ : I, a i₁) * (∑ i₂ : I, a i₂) := by
            simp only [Fintype.sum_prod_type, prodWeight]
            rw [Finset.sum_mul]
            simp only [Finset.mul_sum]
    _ = 1 := by
            rw [ha, mul_one]

end QatlibQuantumMeasurement.Concepts.ProductOverlapLaws
