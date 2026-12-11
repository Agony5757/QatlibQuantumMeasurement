module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.Norkin24

variable {J : Type*} [Fintype J]

/-- The frequency residual quadratic form in Eq. (9) of arXiv:2307.12823v2. -/
def quadraticError (T : J → J → ℝ) (f : J → ℝ) : ℝ :=
  ∑ i, ∑ j, T i j * f i * f j

/-- Expansion of Eq. (9) for a symmetric Gram weight. For frequencies
`f_j = n_j / N`, the linear coefficient of `n_j` is
`-2 * (∑ i, T i j * p i) / N`. -/
theorem centered_quadratic_expansion (T : J → J → ℝ) (hT : ∀ i j, T i j = T j i)
    (f p : J → ℝ) :
    quadraticError T (fun i => f i - p i) =
      quadraticError T f - 2 * (∑ j, (∑ i, T i j * p i) * f j) + quadraticError T p := by
  have hcross : (∑ i, ∑ j, T i j * f i * p j) = (∑ i, ∑ j, T i j * p i * f j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hT j i]
    ring
  have hlinear : (∑ i, ∑ j, T i j * p i * f j) = ∑ j, (∑ i, T i j * p i) * f j := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_mul]
  calc
    quadraticError T (fun i => f i - p i) = quadraticError T f
        - (∑ i, ∑ j, T i j * f i * p j) - (∑ i, ∑ j, T i j * p i * f j)
        + quadraticError T p := by
      unfold quadraticError
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    _ = _ := by rw [hcross, hlinear]; ring

/-- Contraction against the multinomial frequency covariance yields the
exact mean correction to the displayed first moment in Eq. (10). This
identity takes the covariance kernel as given. -/
theorem frequency_covariance_contraction [DecidableEq J] (T : J → J → ℝ)
    (p : J → ℝ) (N : ℝ) :
    (∑ i, ∑ j, T i j * (p i * ((if i = j then 1 else 0) - p j) / N)) =
      ((∑ i, T i i * p i) - quadraticError T p) / N := by
  simp only [quadraticError, div_eq_mul_inv, sub_mul, Finset.sum_mul]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hdiag : (∑ j, T i j * p i * (if i = j then 1 else 0) * N⁻¹) =
      T i i * p i * N⁻¹ := by
    simp [mul_ite, ite_mul]
  rw [← hdiag, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

end QatlibQuantumMeasurement.Papers.Norkin24
