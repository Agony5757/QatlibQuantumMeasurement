module

public import QatlibQuantumMeasurement.Papers.LocalSICTomo24.GramSolve

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.LocalSICTomo24

variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

/-- If `gram B = c • gram A` with `c > 0`, then the Gram pseudoinverse of `B`
is `c⁻¹` times the Gram pseudoinverse of `A`, for every right-hand side. -/
theorem gramPseudoInv_smul_gram {A : E →ₗ[ℝ] F} {B : E →ₗ[ℝ] G} {c : ℝ} (hc : 0 < c)
    (h : gram B = c • gram A) (g : E) :
    gramPseudoInv B g = c⁻¹ • gramPseudoInv A g := by
  have hc0 : c ≠ 0 := ne_of_gt hc
  have hker : LinearMap.ker (gram B) = LinearMap.ker (gram A) := by
    rw [h, LinearMap.ker_smul _ _ hc0]
  have hrange : LinearMap.range (gram B) = LinearMap.range (gram A) := by
    rw [h, LinearMap.range_smul _ _ hc0]
  have hproj : (LinearMap.range (gram B)).starProjection g
      = (LinearMap.range (gram A)).starProjection g := by
    apply Submodule.eq_starProjection_of_mem_orthogonal
    · exact le_of_eq hrange.symm (Submodule.starProjection_apply_mem _ _)
    · exact Submodule.orthogonal_le (le_of_eq hrange)
        (Submodule.sub_starProjection_mem_orthogonal _)
  have hA : gram A (gramPseudoInv A g)
      = (LinearMap.range (gram A)).starProjection g := by
    unfold gramPseudoInv
    dsimp
    exact ((gram_eq_unique A _ (Submodule.starProjection_apply_mem _ g)).exists.choose_spec).2
  have hBorth : c⁻¹ • gramPseudoInv A g ∈ (LinearMap.ker (gram B))ᗮ := by
    rw [hker]
    exact Submodule.smul_mem _ _ (gramPseudoInv_mem_orthogonal A g)
  have hBeq : gram B (c⁻¹ • gramPseudoInv A g) = (LinearMap.range (gram B)).starProjection g := by
    calc
      gram B (c⁻¹ • gramPseudoInv A g) = gram A (gramPseudoInv A g) := by
        conv_lhs => rw [h]
        rw [LinearMap.smul_apply, map_smul, smul_smul, mul_inv_cancel₀ hc0, one_smul]
      _ = _ := hA.trans hproj.symm
  have hu := (gram_eq_unique B _ (Submodule.starProjection_apply_mem _ g)).unique
    ((gram_eq_unique B _ (Submodule.starProjection_apply_mem _ g)).exists.choose_spec)
    ⟨hBorth, hBeq⟩
  exact hu

end QatlibQuantumMeasurement.Papers.LocalSICTomo24
