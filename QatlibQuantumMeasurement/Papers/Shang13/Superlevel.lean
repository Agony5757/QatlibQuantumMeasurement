module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.Shang13

/-- In a finite sample space, a likelihood superlevel set has at least the joint mass of any
region with the same prior mass.  Here `p` is a nonnegative prior weight, `L` is the
likelihood, and the threshold `t` defines the superlevel set `{x | t ≤ L x}`.  Ties at the
threshold are included in the superlevel set.  The statement is the finite fixed-mass
selection form of the maximum-likelihood-region property; it does not assert existence of a
region of arbitrary prescribed mass or any geometric regularity. -/
theorem superlevel_maximizes_joint_mass
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (p L : Ω → ℝ) (t : ℝ) (R : Finset Ω)
    (hp : ∀ x, 0 ≤ p x)
    (hmass : ∑ x ∈ R, p x =
      ∑ x ∈ Finset.univ.filter (fun x => t ≤ L x), p x) :
    ∑ x ∈ R, p x * L x ≤
      ∑ x ∈ Finset.univ.filter (fun x => t ≤ L x), p x * L x := by
  let S : Finset Ω := Finset.univ.filter (fun x => t ≤ L x)
  have hmassS : ∑ x ∈ R, p x = ∑ x ∈ S, p x := by
    simpa [S] using hmass
  have hpoint : ∀ x ∈ (Finset.univ : Finset Ω),
      (if x ∈ R then p x * (L x - t) else 0) ≤
        (if x ∈ S then p x * (L x - t) else 0) := by
    intro x _
    by_cases hxS : x ∈ S
    · have hL : t ≤ L x := by simpa [S] using hxS
      by_cases hxR : x ∈ R
      · simp [hxR, hxS]
      · simpa [hxR, hxS] using mul_nonneg (hp x) (sub_nonneg.mpr hL)
    · have hL : ¬ t ≤ L x := fun h => hxS (by simpa [S] using h)
      by_cases hxR : x ∈ R
      · simpa [hxR, hxS] using mul_nonpos_of_nonneg_of_nonpos (hp x) (sub_nonpos.mpr (le_of_not_ge hL))
      · simp [hxR, hxS]
  have hsum := Finset.sum_le_sum hpoint
  have hfilterR : (Finset.univ.filter (fun x => x ∈ R)) = R := by
    ext x
    simp
  have hfilterS : (Finset.univ.filter (fun x => x ∈ S)) = S := by
    ext x
    simp
  have hsumR :
      (∑ x ∈ R, p x * (L x - t)) =
        ∑ x ∈ (Finset.univ : Finset Ω),
          (if x ∈ R then p x * (L x - t) else 0) := by
    rw [← Finset.sum_filter, hfilterR]
  have hsumS :
      (∑ x ∈ S, p x * (L x - t)) =
        ∑ x ∈ (Finset.univ : Finset Ω),
          (if x ∈ S then p x * (L x - t) else 0) := by
    rw [← Finset.sum_filter, hfilterS]
  have hcentered : ∑ x ∈ R, p x * (L x - t) ≤
      ∑ x ∈ S, p x * (L x - t) := by
    rw [← hsumR, ← hsumS] at hsum
    exact hsum
  have hcenterR :
      (∑ x ∈ R, p x * (L x - t)) =
        (∑ x ∈ R, p x * L x) - t * ∑ x ∈ R, p x := by
    calc
      ∑ x ∈ R, p x * (L x - t)
          = ∑ x ∈ R, (p x * L x - t * p x) := by
            apply Finset.sum_congr rfl
            intro x _
            ring
      _ = (∑ x ∈ R, p x * L x) - ∑ x ∈ R, t * p x := by
            rw [Finset.sum_sub_distrib]
      _ = (∑ x ∈ R, p x * L x) - t * ∑ x ∈ R, p x := by
            rw [Finset.mul_sum]
  have hcenterS :
      (∑ x ∈ S, p x * (L x - t)) =
        (∑ x ∈ S, p x * L x) - t * ∑ x ∈ S, p x := by
    calc
      ∑ x ∈ S, p x * (L x - t)
          = ∑ x ∈ S, (p x * L x - t * p x) := by
            apply Finset.sum_congr rfl
            intro x _
            ring
      _ = (∑ x ∈ S, p x * L x) - ∑ x ∈ S, t * p x := by
            rw [Finset.sum_sub_distrib]
      _ = (∑ x ∈ S, p x * L x) - t * ∑ x ∈ S, p x := by
            rw [Finset.mul_sum]
  have hfinal : ∑ x ∈ R, p x * L x ≤ ∑ x ∈ S, p x * L x := by
    rw [hcenterR, hcenterS] at hcentered
    rw [hmassS] at hcentered
    linarith
  simpa [S] using hfinal

end QatlibQuantumMeasurement.Papers.Shang13
