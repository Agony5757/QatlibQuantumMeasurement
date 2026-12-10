module

public import QatlibQuantumMeasurement.Papers.MpoTomog24.BlockFactors
public import QatlibQuantumMeasurement.Papers.MpoTomog24.BoundaryFactors

/-! Addition of contracted MPOs with unit endpoints and an additive cap on
every interior bond. -/

public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.MpoTomog24

/-- Adding the site blocks adds the unrestricted contracted matrices. -/
theorem mpoMatrix_blockFactors {n d : ℕ} {r s : Fin (n+1) → ℕ}
    (T : MpoFactors n d r) (U : MpoFactors n d s) :
    mpoMatrix (mpoBlockFactors T U) = mpoMatrix T + mpoMatrix U := by
  ext a b
  let z (i : Fin n) := (a i,b i)
  obtain ⟨hll, hlr, hrl, hrr⟩ := mpoOpen_blockFactors T U z
  rw [Matrix.add_apply, mpoMatrix_eq_sum_open, mpoMatrix_eq_sum_open, mpoMatrix_eq_sum_open]
  change (∑ x : Fin (r 0+s 0), ∑ y : Fin (r (Fin.last n) + s (Fin.last n)),
      mpoOpenMatrix n d (fun i => r i + s i) (mpoBlockFactors T U) (z,x) y) =
      (∑ x : Fin (r 0), ∑ y : Fin (r (Fin.last n)), mpoOpenMatrix n d r T (z,x) y) +
      ∑ x : Fin (s 0), ∑ y : Fin (s (Fin.last n)), mpoOpenMatrix n d s U (z,x) y
  rw [Fin.sum_univ_add]
  simp_rw [Fin.sum_univ_add]
  simp only [hll, hlr, hrl, hrr, Finset.sum_const_zero, add_zero, zero_add]

/-- The sum profile adds the interior dimensions with both endpoints kept at one. -/
@[expose] def sumUnitProfile {n : ℕ} (r s : Fin (n+2) → ℕ) : Fin (n+2) → ℕ :=
  rightUnitProfile (n+1) (leftUnitProfile (fun i => r i + s i))

/-- The sum profile has a unit left boundary. -/
theorem sumUnitProfile_zero {n : ℕ} (r s : Fin (n+2) → ℕ) : sumUnitProfile r s 0 = 1 := rfl

/-- The sum profile has a unit right boundary. -/
theorem sumUnitProfile_last {n : ℕ} (r s : Fin (n+2) → ℕ) :
    sumUnitProfile r s (Fin.last (n+1)) = 1 :=
  rightUnitProfile_last _ _

/-- Away from the boundaries the dimensions add exactly. -/
theorem sumUnitProfile_internal {n : ℕ} (r s : Fin (n+2) → ℕ) (i : Fin (n+2))
    (hzero : i ≠ 0) (hlast : i ≠ Fin.last (n+1)) : sumUnitProfile r s i = r i + s i := by
  rw [sumUnitProfile, rightUnitProfile_of_ne_last _ _ hlast]
  revert hzero
  refine Fin.cases ?_ (fun j => ?_) i
  · intro h
    exact (h rfl).elim
  · intro _
    rfl

/-- Pointwise profile caps give an additive cap for the sum. -/
theorem sumUnitProfile_le {n R S : ℕ} (r s : Fin (n+2) → ℕ) (h : 0 < R + S)
    (hr : ∀ i, r i ≤ R) (hs : ∀ i, s i ≤ S) (i : Fin (n+2)) :
    sumUnitProfile r s i ≤ R + S := by
  by_cases h₀ : i = 0
  · rw [h₀, sumUnitProfile_zero]
    exact h
  by_cases h₁ : i = Fin.last (n+1)
  · rw [h₁, sumUnitProfile_last]
    exact h
  rw [sumUnitProfile_internal r s i h₀ h₁]
  exact Nat.add_le_add (hr i) (hs i)

/-- There are actual MPO factors for the matrix sum on the explicit sum profile. -/
theorem exists_mpo_sum {n d : ℕ} {r s : Fin (n+2) → ℕ}
    (T : MpoFactors (n+1) d r) (U : MpoFactors (n+1) d s) :
    ∃ S : MpoFactors (n+1) d (sumUnitProfile r s), mpoMatrix S = mpoMatrix T + mpoMatrix U := by
  obtain ⟨L, hL⟩ := exists_mpo_left_unit (mpoBlockFactors T U)
  obtain ⟨S, hS⟩ := exists_mpo_right_unit L
  exact ⟨S, hS.trans (hL.trans (mpoMatrix_blockFactors T U))⟩

end QatlibQuantumMeasurement.Papers.MpoTomog24
