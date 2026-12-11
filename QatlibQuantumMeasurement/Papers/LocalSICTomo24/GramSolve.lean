module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.LocalSICTomo24

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The Gram operator `G = Aᵀ A` of a real linear map `A`. -/
noncomputable def gram (A : E →ₗ[ℝ] F) : E →ₗ[ℝ] E :=
  A.adjoint.comp A

/-- Applying the Gram map first applies the data map and then its adjoint. -/
@[simp]
theorem gram_apply (A : E →ₗ[ℝ] F) (x : E) :
    gram A x = A.adjoint (A x) :=
  rfl

/-- The range of the Gram operator is the orthogonal complement of its kernel.
This is the finite-dimensional range--kernel relation used by the normal
equations. -/
theorem gram_range_eq_orthogonal_ker (A : E →ₗ[ℝ] F) :
    LinearMap.range (gram A) = (LinearMap.ker (gram A))ᗮ := by
  rw [gram, LinearMap.range_adjoint_comp_self,
    ← LinearMap.orthogonal_ker, LinearMap.ker_adjoint_comp_self]

/-- Each right-hand side in the Gram range has exactly one solution
orthogonal to the kernel. -/
theorem gram_eq_unique (A : E →ₗ[ℝ] F) (g : E) (hmem : g ∈ LinearMap.range (gram A)) :
    ∃! x : E, x ∈ (LinearMap.ker (gram A))ᗮ ∧ gram A x = g := by
  have hrange : LinearMap.range (gram A) = (LinearMap.ker (gram A))ᗮ :=
    gram_range_eq_orthogonal_ker A
  have hcompl : IsCompl (LinearMap.range (gram A)) (LinearMap.ker (gram A)) := by
    rw [hrange]
    exact (Submodule.isCompl_orthogonal (K := LinearMap.ker (gram A))).symm
  obtain ⟨x, hx⟩ := hmem
  have hxsup : x ∈ LinearMap.range (gram A) ⊔ LinearMap.ker (gram A) := by
    rw [hcompl.sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hxsup
  have hz0 : gram A z = 0 := by
    simpa [LinearMap.mem_ker] using hz
  have hyeq : gram A y = g := by
    simpa [map_add, hz0] using hx
  have hyorth : y ∈ (LinearMap.ker (gram A))ᗮ := by
    rw [← hrange]
    exact hy
  refine ⟨y, ⟨hyorth, hyeq⟩, ?_⟩
  intro x' hx'
  have hsub : x' - y ∈ LinearMap.ker (gram A) := by
    rw [LinearMap.mem_ker]
    simp [map_sub, hx'.2, hyeq]
  have hsuborth : x' - y ∈ (LinearMap.ker (gram A))ᗮ :=
    Submodule.sub_mem _ hx'.1 hyorth
  have hbot : x' - y ∈ (⊥ : Submodule ℝ E) := by
    have hmem' : x' - y ∈ LinearMap.range (gram A) ⊓ LinearMap.ker (gram A) :=
      ⟨by rwa [hrange], hsub⟩
    simpa [hcompl.inf_eq_bot] using hmem'
  exact sub_eq_zero.mp (by simpa using hbot)

/-- Normal equations with an adjoint right-hand side are solvable, even
when the Gram operator is singular. -/
theorem gram_adjoint_mem_range (A : E →ₗ[ℝ] F) (u : F) :
    A.adjoint u ∈ LinearMap.range (gram A) := by
  rw [gram, LinearMap.range_adjoint_comp_self]
  exact ⟨u, rfl⟩

/-- The Gram pseudoinverse on a vector is the unique kernel-orthogonal
solution after projecting the right-hand side onto the range. -/
noncomputable def gramPseudoInv (A : E →ₗ[ℝ] F) (g : E) : E :=
  let r := (LinearMap.range (gram A)).starProjection g
  (gram_eq_unique A r (Submodule.starProjection_apply_mem _ g)).exists.choose

/-- The pseudoinverse selects a vector orthogonal to the Gram kernel. -/
theorem gramPseudoInv_mem_orthogonal (A : E →ₗ[ℝ] F) (g : E) :
    gramPseudoInv A g ∈ (LinearMap.ker (gram A))ᗮ := by
  unfold gramPseudoInv
  dsimp
  exact ((gram_eq_unique A _ (Submodule.starProjection_apply_mem _ g)).exists.choose_spec).1

/-- On the Gram range the canonical solution solves the original equation. -/
theorem gramPseudoInv_apply_of_mem_range (A : E →ₗ[ℝ] F) (g : E)
    (hg : g ∈ LinearMap.range (gram A)) : gram A (gramPseudoInv A g) = g := by
  unfold gramPseudoInv
  dsimp
  exact ((gram_eq_unique A _ (Submodule.starProjection_apply_mem _ g)).exists.choose_spec).2.trans
    (Submodule.starProjection_eq_self_iff.mpr hg)

end QatlibQuantumMeasurement.Papers.LocalSICTomo24
