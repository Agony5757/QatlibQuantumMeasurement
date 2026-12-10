module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic

@[expose] public section

open scoped BigOperators

namespace QatlibQuantumMeasurement.Papers.CramerMPS10

/-- Finite spectral-energy lower bound, the finite-coordinate form of Eq. (3) in
Cramér et al., arXiv:1101.4366v1: if the ground state `g` has energy zero and every
other energy is at least `Δ`, then any nonnegative occupation distribution of total
mass one has mean energy at least `Δ` times its mass away from the ground state.
This is only the finite-sum step, not the local-estimation guarantee. -/
theorem spectral_energy_lower_bound {I : Type*} [Fintype I] [DecidableEq I]
    {g : I} {Δ : ℝ} {E w : I → ℝ}
    (hEg : E g = 0) (hE : ∀ i, i ≠ g → Δ ≤ E i)
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) :
    Δ * (1 - w g) ≤ ∑ i, E i * w i := by
  have hw_rest : 1 - w g = Finset.sum (Finset.univ.erase g) w := by
    have h := Finset.add_sum_erase (s := Finset.univ) (f := w) (a := g)
      (Finset.mem_univ g)
    rw [hsum] at h
    have h' : Finset.sum (Finset.univ.erase g) w + w g = 1 := by
      rw [add_comm]
      exact h
    exact (eq_sub_iff_add_eq.mpr h').symm
  have hE_rest : ∑ i, E i * w i =
      Finset.sum (Finset.univ.erase g) (fun i => E i * w i) := by
    rw [← Finset.add_sum_erase (s := Finset.univ) (f := fun i => E i * w i)
      (a := g) (Finset.mem_univ g), hEg, zero_mul, zero_add]
  rw [hE_rest, hw_rest, Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_right (hE i (Finset.mem_erase.mp hi).1) (hw i)

end QatlibQuantumMeasurement.Papers.CramerMPS10
