module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.LocalSICTomo24

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {A : E →ₗ[ℝ] F} {u : F} {x x' : E}

/-- Normal-equation form of the contrast residual: if `A† (A x) = A† u` then
`A† (A x - u) = 0`. -/
private theorem adjoint_residual_eq_zero (h : A.adjoint (A x) = A.adjoint u) :
    A.adjoint (A x - u) = 0 := by
  rw [map_sub, h, sub_self]

/-- The residual is orthogonal to `A x` in the left slot; this is the form used
for the energy identity (it avoids any symmetry lemma for `⟪_, _⟫_ℝ`). -/
private theorem inner_residual_left (h : A.adjoint (A x) = A.adjoint u) :
    inner ℝ (A x - u) (A x) = 0 := by
  calc inner ℝ (A x - u) (A x) = inner ℝ (A.adjoint (A x - u)) x :=
        (LinearMap.adjoint_inner_left A x (A x - u)).symm
    _ = 0 := by rw [adjoint_residual_eq_zero h]; simp

/-- Orthogonality of the residual turns the fitted energy into the pairing
`⟪u, A x⟫`. -/
private theorem norm_sq_eq_inner_data (h : A.adjoint (A x) = A.adjoint u) :
    ‖A x‖ ^ 2 = inner ℝ u (A x) := by
  have h0 := inner_residual_left h
  rw [inner_sub_left, real_inner_self_eq_norm_sq] at h0
  linarith

/-- **Contrast information bound.**  For a normal-equation solution the fitted
contrast energy is bounded by the data energy, `‖A x‖² ≤ ‖u‖²`. -/
theorem gram_energy_le (h : A.adjoint (A x) = A.adjoint u) :
    ‖A x‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  have hv : inner ℝ u (A x) = ‖A x‖ ^ 2 := (norm_sq_eq_inner_data h).symm
  have hn : 0 ≤ ‖u - A x‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real, hv] at hn
  linarith

/-- The energy `⟪A† u, x⟫` carried by a normal-equation solution agrees with the
fitted contrast energy `‖A x‖²`. -/
theorem gram_energy_eq (h : A.adjoint (A x) = A.adjoint u) :
    inner ℝ (A.adjoint u) x = ‖A x‖ ^ 2 := by
  calc inner ℝ (A.adjoint u) x = inner ℝ u (A x) := LinearMap.adjoint_inner_left A x u
    _ = ‖A x‖ ^ 2 := (norm_sq_eq_inner_data h).symm

/-- The energy is solution-independent: any two solutions of the normal equation
have the same energy `⟪A† u, x⟫`.  The proof shows `A x = A x'` from
`A† (A x - A x') = 0` by nondegeneracy of the inner product. -/
theorem gram_energy_independent (h : A.adjoint (A x) = A.adjoint u)
    (h' : A.adjoint (A x') = A.adjoint u) :
    inner ℝ (A.adjoint u) x = inner ℝ (A.adjoint u) x' := by
  have hker : A.adjoint (A x - A x') = 0 := by
    rw [map_sub, h, h', sub_self]
  have hzero : inner ℝ (A x - A x') (A x - A x') = 0 := by
    calc inner ℝ (A x - A x') (A x - A x')
        = inner ℝ (x - x') (A.adjoint (A x - A x')) :=
          by simpa only [map_sub] using (LinearMap.adjoint_inner_right A (x - x') (A x - A x')).symm
      _ = 0 := by rw [hker, inner_zero_right]
  have hAx : A x = A x' := by
    have hnorm : ‖A x - A x'‖ = 0 := by
      have h2 : ‖A x - A x'‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq]
        exact hzero
      nlinarith [norm_nonneg (A x - A x')]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
  rw [gram_energy_eq h, gram_energy_eq h', hAx]

end QatlibQuantumMeasurement.Papers.LocalSICTomo24
