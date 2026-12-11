module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Concepts.MoorePenrose

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ F] in
/-- Projecting onto the orthogonal complement of the kernel does not change
the image under `A`. -/
theorem comp_kerOrthProj (A : E →ₗ[ℝ] F) (x : E) :
    A ((LinearMap.ker A)ᗮ.starProjection x) = A x := by
  rw [Submodule.starProjection_orthogonal_val, map_sub]
  have h0 : A ((LinearMap.ker A).starProjection x) = 0 :=
    LinearMap.mem_ker.mp (Submodule.starProjection_apply_mem _ x)
  rw [h0, sub_zero]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- `A` restricted to the orthogonal complement of its kernel, landing in its
range. -/
def restrictKerOrth (A : E →ₗ[ℝ] F) :
    (LinearMap.ker A)ᗮ →ₗ[ℝ] LinearMap.range A where
  toFun x := ⟨A x, LinearMap.mem_range_self _ _⟩
  map_add' x y := Subtype.ext (map_add A (x : E) (y : E))
  map_smul' c x := Subtype.ext (map_smul A c (x : E))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private theorem restrictKerOrth_apply (A : E →ₗ[ℝ] F) (x : (LinearMap.ker A)ᗮ) :
    (restrictKerOrth A x : F) = A x := rfl

omit [FiniteDimensional ℝ F] in
/-- The restriction of `A` to the orthogonal complement of its kernel is
injective. -/
theorem restrictKerOrth_injective (A : E →ₗ[ℝ] F) :
    Function.Injective (restrictKerOrth A) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have h : ((restrictKerOrth A x : F)) = ((0 : LinearMap.range A) : F) := by rw [hx]
  have hAx : A (x : E) = 0 := by simpa [restrictKerOrth_apply] using h
  have hmem : (x : E) ∈ LinearMap.ker A ⊓ (LinearMap.ker A)ᗮ := ⟨hAx, x.prop⟩
  have hbot : LinearMap.ker A ⊓ (LinearMap.ker A)ᗮ = (⊥ : Submodule ℝ E) :=
    (Submodule.isCompl_orthogonal (K := LinearMap.ker A)).inf_eq_bot
  rw [hbot] at hmem
  exact Subtype.ext ((Submodule.mem_bot ℝ).mp hmem)

omit [FiniteDimensional ℝ F] in
/-- The restriction of `A` to the orthogonal complement of its kernel covers
the whole range. -/
theorem restrictKerOrth_surjective (A : E →ₗ[ℝ] F) :
    Function.Surjective (restrictKerOrth A) := by
  intro y
  obtain ⟨z, hz⟩ := LinearMap.mem_range.mp y.2
  refine ⟨⟨(LinearMap.ker A)ᗮ.starProjection z,
    Submodule.starProjection_apply_mem _ _⟩, ?_⟩
  apply Subtype.ext
  rw [restrictKerOrth_apply, comp_kerOrthProj, hz]

/-- `A` read as a linear equivalence from the orthogonal complement of its
kernel onto its range. -/
noncomputable def kerOrthEquiv (A : E →ₗ[ℝ] F) :
    (LinearMap.ker A)ᗮ ≃ₗ[ℝ] LinearMap.range A :=
  LinearEquiv.ofBijective (restrictKerOrth A)
    ⟨restrictKerOrth_injective A, restrictKerOrth_surjective A⟩

set_option linter.unusedSectionVars false in
private theorem kerOrthEquiv_apply (A : E →ₗ[ℝ] F) (x : (LinearMap.ker A)ᗮ) :
    ((kerOrthEquiv A x : LinearMap.range A) : F) = A x := rfl

/-- The Moore–Penrose pseudoinverse of a linear map between finite-dimensional
real inner product spaces: project onto the range of `A`, then invert `A` on
the orthogonal complement of its kernel. -/
noncomputable def pinv (A : E →ₗ[ℝ] F) : F →ₗ[ℝ] E :=
  (Submodule.subtype _).comp
    ((kerOrthEquiv A).symm.toLinearMap.comp
      (LinearMap.range A).orthogonalProjectionOnto.toLinearMap)

set_option linter.unusedSectionVars false in
private theorem pinv_def (A : E →ₗ[ℝ] F) (y : F) :
    pinv A y = ((kerOrthEquiv A).symm ((LinearMap.range A).orthogonalProjectionOnto y) : E) := by
  unfold pinv
  rfl

/-- The pseudoinverse lands in the orthogonal complement of the kernel. -/
theorem pinv_mem_kerOrth (A : E →ₗ[ℝ] F) (y : F) :
    pinv A y ∈ (LinearMap.ker A)ᗮ := by
  rw [pinv_def]
  exact ((kerOrthEquiv A).symm ((LinearMap.range A).orthogonalProjectionOnto y)).2

/-- Applying `A` after its pseudoinverse projects onto the range. -/
theorem comp_pinv_apply (A : E →ₗ[ℝ] F) (y : F) :
    A (pinv A y) = (LinearMap.range A).starProjection y := by
  rw [pinv_def, ← kerOrthEquiv_apply, LinearEquiv.apply_symm_apply]
  exact (Submodule.starProjection_apply _ _).symm

/-- Applying the pseudoinverse after `A` projects onto the orthogonal
complement of the kernel. -/
theorem pinv_comp_apply (A : E →ₗ[ℝ] F) (x : E) :
    pinv A (A x) = (LinearMap.ker A)ᗮ.starProjection x := by
  have hproj : (LinearMap.range A).orthogonalProjectionOnto (A x) =
      ⟨A x, LinearMap.mem_range_self _ x⟩ :=
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨A x, LinearMap.mem_range_self _ x⟩
  have hx : (LinearMap.ker A)ᗮ.starProjection x ∈ (LinearMap.ker A)ᗮ :=
    Submodule.starProjection_apply_mem _ x
  have heq : kerOrthEquiv A ⟨(LinearMap.ker A)ᗮ.starProjection x, hx⟩ =
      ⟨A x, LinearMap.mem_range_self _ x⟩ := by
    apply Subtype.ext
    rw [kerOrthEquiv_apply]
    exact comp_kerOrthProj A x
  rw [pinv_def, hproj, ← heq, LinearEquiv.symm_apply_apply]

/-- First Penrose equation: `A A⁺ A = A`. -/
theorem comp_pinv_comp (A : E →ₗ[ℝ] F) : A ∘ₗ pinv A ∘ₗ A = A := by
  ext x
  show A (pinv A (A x)) = A x
  rw [comp_pinv_apply, Submodule.starProjection_apply,
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨A x, LinearMap.mem_range_self _ x⟩]

/-- Second Penrose equation: `A⁺ A A⁺ = A⁺`. -/
theorem pinv_comp_pinv (A : E →ₗ[ℝ] F) : pinv A ∘ₗ A ∘ₗ pinv A = pinv A := by
  ext y
  show pinv A (A (pinv A y)) = pinv A y
  rw [pinv_comp_apply, Submodule.starProjection_eq_self_iff.mpr (pinv_mem_kerOrth A y)]

/-- `A A⁺` is the orthogonal projection onto the range. -/
theorem comp_pinv_eq_starProj (A : E →ₗ[ℝ] F) :
    A ∘ₗ pinv A = (LinearMap.range A).starProjection.toLinearMap := by
  ext y
  exact comp_pinv_apply A y

/-- `A⁺ A` is the orthogonal projection onto the orthogonal complement of the
kernel. -/
theorem pinv_comp_eq_starProj (A : E →ₗ[ℝ] F) :
    pinv A ∘ₗ A = (LinearMap.ker A)ᗮ.starProjection.toLinearMap := by
  ext x
  exact pinv_comp_apply A x

/-- Third Penrose equation: `A A⁺` is self-adjoint. -/
theorem comp_pinv_adjoint (A : E →ₗ[ℝ] F) : (A ∘ₗ pinv A).adjoint = A ∘ₗ pinv A := by
  rw [comp_pinv_eq_starProj]
  exact LinearMap.IsSymmetric.adjoint_eq
    (Submodule.starProjection_isSymmetric (𝕜 := ℝ) (K := LinearMap.range A))

/-- Fourth Penrose equation: `A⁺ A` is self-adjoint. -/
theorem pinv_comp_adjoint (A : E →ₗ[ℝ] F) : (pinv A ∘ₗ A).adjoint = pinv A ∘ₗ A := by
  rw [pinv_comp_eq_starProj]
  exact LinearMap.IsSymmetric.adjoint_eq
    (Submodule.starProjection_isSymmetric (𝕜 := ℝ) (K := (LinearMap.ker A)ᗮ))

private theorem inner_symm_of_adjoint {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] [FiniteDimensional ℝ G] {B : G →ₗ[ℝ] G}
    (hB : B.adjoint = B) (x y : G) : inner ℝ (B x) y = inner ℝ x (B y) := by
  rw [← LinearMap.adjoint_inner_right B x y, hB]

/-- The Moore–Penrose inverse is unique: any linear map satisfying the four
Penrose equations for `A` equals the pseudoinverse of `A`. -/
theorem pinv_unique {A : E →ₗ[ℝ] F} {X : F →ₗ[ℝ] E}
    (h1 : A ∘ₗ X ∘ₗ A = A) (h2 : X ∘ₗ A ∘ₗ X = X)
    (h3 : (A ∘ₗ X).adjoint = A ∘ₗ X) (h4 : (X ∘ₗ A).adjoint = X ∘ₗ A) :
    X = pinv A := by
  have hfix : ∀ u, A (X (A u)) = A u := by
    intro u
    have h := LinearMap.congr_fun h1 u
    simpa [LinearMap.comp_apply] using h
  have hAX : A ∘ₗ X = (LinearMap.range A).starProjection.toLinearMap := by
    ext y
    show A (X y) = (LinearMap.range A).starProjection y
    have hvm : A (X y) ∈ LinearMap.range A := LinearMap.mem_range_self _ _
    refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero hvm ?_).symm
    show ∀ w, w ∈ LinearMap.range A → inner ℝ (y - A (X y)) w = 0
    intro w hw
    obtain ⟨z, hz⟩ := LinearMap.mem_range.mp hw
    rw [← hz]
    have hkey : inner ℝ (A (X y)) (A z) = inner ℝ y (A z) := by
      have h := inner_symm_of_adjoint h3 y (A z)
      simpa [LinearMap.comp_apply, hfix z] using h
    rw [inner_sub_left, hkey, sub_self]
  have hXorth : ∀ y, X y ∈ (LinearMap.ker A)ᗮ := by
    intro y
    rw [Submodule.mem_orthogonal']
    intro w hw
    rw [LinearMap.mem_ker] at hw
    have h2y : X (A (X y)) = X y := by
      have h := LinearMap.congr_fun h2 y
      simpa [LinearMap.comp_apply] using h
    have hkey : inner ℝ (X (A (X y))) w = inner ℝ (X y) (X (A w)) := by
      have h := inner_symm_of_adjoint h4 (X y) w
      simpa [LinearMap.comp_apply] using h
    rw [← h2y, hkey, hw, map_zero]
    simp
  ext y
  have hsub : X y - pinv A y ∈ LinearMap.ker A ⊓ (LinearMap.ker A)ᗮ := by
    refine ⟨LinearMap.mem_ker.mpr ?_, Submodule.sub_mem _ (hXorth y) (pinv_mem_kerOrth A y)⟩
    show A (X y - pinv A y) = 0
    rw [map_sub]
    have h1' : A (X y) = A (pinv A y) := by
      have h := LinearMap.congr_fun hAX y
      simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, ← comp_pinv_apply] at h
      exact h
    rw [h1', sub_self]
  have hbot : LinearMap.ker A ⊓ (LinearMap.ker A)ᗮ = (⊥ : Submodule ℝ E) :=
    (Submodule.isCompl_orthogonal (K := LinearMap.ker A)).inf_eq_bot
  rw [hbot] at hsub
  exact sub_eq_zero.mp ((Submodule.mem_bot ℝ).mp hsub)

/-- For an injective map the pseudoinverse undoes `A`. -/
theorem pinv_comp_apply_of_injective {A : E →ₗ[ℝ] F} (hA : Function.Injective A) (x : E) :
    pinv A (A x) = x := by
  apply hA
  rw [comp_pinv_apply, Submodule.starProjection_apply,
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨A x, LinearMap.mem_range_self _ x⟩]

/-- For an injective map the pseudoinverse is a left inverse. -/
theorem pinv_comp_of_injective {A : E →ₗ[ℝ] F} (hA : Function.Injective A) :
    pinv A ∘ₗ A = LinearMap.id := by
  ext x
  exact pinv_comp_apply_of_injective hA x

/-- A map with a two-sided inverse has that inverse as its pseudoinverse. -/
theorem pinv_eq_of_bijective {A : E →ₗ[ℝ] F} {L : F →ₗ[ℝ] E}
    (hAL : A ∘ₗ L = LinearMap.id) (hLA : L ∘ₗ A = LinearMap.id) : pinv A = L := by
  ext y
  have hinj : Function.Injective A := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h : (L ∘ₗ A) x = (LinearMap.id : E →ₗ[ℝ] E) x := LinearMap.congr_fun hLA x
    simpa [hx] using h.symm
  have hy : A (L y) = y := by
    have h : (A ∘ₗ L) y = (LinearMap.id : F →ₗ[ℝ] F) y := LinearMap.congr_fun hAL y
    simpa using h
  calc pinv A y = pinv A (A (L y)) := by rw [hy]
    _ = L y := pinv_comp_apply_of_injective hinj (L y)

/-- The pseudoinverse of a self-adjoint idempotent map is the map itself. -/
theorem pinv_self {A : E →ₗ[ℝ] E} (hAA : A ∘ₗ A = A) (hA : A.adjoint = A) : pinv A = A := by
  refine (pinv_unique ?_ ?_ ?_ ?_).symm
  · rw [hAA]
    exact hAA
  · rw [hAA]
    exact hAA
  · rw [hAA, hA]
  · rw [hAA, hA]

variable {G : Type*}
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

/-- Reverse-order law. If `A` and `B` have full column rank, meaning both are
injective, then `(A B⁺)⁺ = B A⁺`. -/
theorem pinv_comp_pinv_of_injective {A : E →ₗ[ℝ] F} {B : E →ₗ[ℝ] G}
    (hA : Function.Injective A) (hB : Function.Injective B) :
    pinv (A ∘ₗ pinv B) = B ∘ₗ pinv A := by
  have hLA : ∀ x, pinv A (A x) = x := pinv_comp_apply_of_injective hA
  have hLB : ∀ x, pinv B (B x) = x := pinv_comp_apply_of_injective hB
  refine (pinv_unique ?_ ?_ ?_ ?_).symm
  · ext y
    show A (pinv B (B (pinv A (A (pinv B y))))) = A (pinv B y)
    rw [hLA, hLB]
  · ext y
    show B (pinv A (A (pinv B (B (pinv A y))))) = B (pinv A y)
    rw [hLB, hLA]
  · have h : (A ∘ₗ pinv B) ∘ₗ (B ∘ₗ pinv A) = A ∘ₗ pinv A := by
      ext y
      show A (pinv B (B (pinv A y))) = A (pinv A y)
      rw [hLB]
    rw [h]
    exact comp_pinv_adjoint A
  · have h : (B ∘ₗ pinv A) ∘ₗ (A ∘ₗ pinv B) = B ∘ₗ pinv B := by
      ext y
      show B (pinv A (A (pinv B y))) = B (pinv B y)
      rw [hLA]
    rw [h]
    exact comp_pinv_adjoint B

end QatlibQuantumMeasurement.Concepts.MoorePenrose
