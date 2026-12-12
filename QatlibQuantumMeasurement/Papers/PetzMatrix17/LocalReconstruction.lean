module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Bilinear
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/-!
# Local linear reconstruction in matrix-unit coordinates

The matrix model of arXiv:1709.04538v1 uses a rearrangement of the
bipartite operator and left and right multiplication by the local map
matrices. We prove the rank criterion for exact local linear reconstruction
and the reconstruction formula for a supplied inner inverse.
-/

open scoped Matrix Kronecker

namespace QatlibQuantumMeasurement.Papers.PetzMatrix17

section MatrixCriterion

variable {a b a' b' : Type*} [Fintype a] [Fintype b] [Fintype a'] [Fintype b']

omit [Fintype a] in
private theorem mul_rank_eq_factor_right (M : Matrix a b ℂ) (B : Matrix b b' ℂ)
    (hr : (M * B).rank = M.rank) : ∃ C : Matrix b' b ℂ, (M * B) * C = M := by
  classical
  have hle : LinearMap.range (M * B).mulVecLin ≤ LinearMap.range M.mulVecLin := by
    rw [Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  have hrange := Submodule.eq_of_le_of_finrank_le hle hr.ge
  have hcol (j : b) : M.col j ∈ LinearMap.range (M * B).mulVecLin := by
    rw [hrange, Matrix.range_mulVecLin]
    exact Submodule.subset_span ⟨j, rfl⟩
  choose c hc using hcol
  refine ⟨Matrix.of (fun i j => c j i), ?_⟩
  ext i j
  exact congrFun (hc j) i

private theorem mul_rank_eq_factor_left (M : Matrix a b ℂ) (A : Matrix a' a ℂ)
    (hr : (A * M).rank = M.rank) : ∃ D : Matrix a a' ℂ, D * (A * M) = M := by
  have htr : (Mᵀ * Aᵀ).rank = Mᵀ.rank := by
    rw [← Matrix.transpose_mul, Matrix.rank_transpose, Matrix.rank_transpose, hr]
  obtain ⟨D, hD⟩ := mul_rank_eq_factor_right Mᵀ Aᵀ htr
  refine ⟨Dᵀ, ?_⟩
  simpa only [Matrix.transpose_mul, Matrix.transpose_transpose] using congrArg Matrix.transpose hD

private theorem oneSidedFactors (M : Matrix a b ℂ) (A : Matrix a' a ℂ) (B : Matrix b b' ℂ)
    (hr : (A * M * B).rank = M.rank) :
    ∃ (L : Matrix a a' ℂ) (R : Matrix b' b ℂ), L * (A * M) = M ∧ (M * B) * R = M := by
  have hA : (A * M).rank = M.rank :=
    le_antisymm (Matrix.rank_mul_le_right A M) (hr ▸ Matrix.rank_mul_le_left (A * M) B)
  have hB : (M * B).rank = M.rank :=
    le_antisymm (Matrix.rank_mul_le_left M B) (hr ▸ by
      rw [Matrix.mul_assoc]
      exact Matrix.rank_mul_le_right A (M * B))
  obtain ⟨L, hL⟩ := mul_rank_eq_factor_left M A hA
  obtain ⟨R, hR⟩ := mul_rank_eq_factor_right M B hB
  exact ⟨L, R, hL, hR⟩

omit [Fintype a] in
private theorem rank_factorization (M : Matrix a b ℂ) :
    ∃ (L : Matrix a (Fin M.rank) ℂ) (R : Matrix (Fin M.rank) b ℂ), M = L * R := by
  classical
  let U := LinearMap.range M.mulVecLin
  let basis : Module.Basis (Fin M.rank) ℂ U := Module.finBasis ℂ U
  let column (j : b) : U := ⟨M.col j, by
    change M.col j ∈ LinearMap.range M.mulVecLin
    rw [Matrix.range_mulVecLin]
    exact Submodule.subset_span ⟨j, rfl⟩⟩
  refine ⟨Matrix.of (fun i k => (basis k).val i),
    Matrix.of (fun k j => basis.repr (column j) k), ?_⟩
  ext i j
  change M i j = ∑ k, (basis k).val i * basis.repr (column j) k
  calc
    M i j = (column j).val i := rfl
    _ = (∑ k, basis.repr (column j) k • basis k).val i :=
      congrArg (fun z : U => z.val i) (basis.sum_repr (column j)).symm
    _ = _ := by
      rw [Submodule.coe_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun k _ => mul_comm (basis.repr (column j) k) ((basis k).val i)

/-- The ordinary rank criterion for left and right reconstruction of a matrix. -/
theorem rank_eq_iff_reconstruction (M : Matrix a b ℂ) (A : Matrix a' a ℂ)
    (B : Matrix b b' ℂ) :
    (A * M * B).rank = M.rank ↔
      ∃ (L : Matrix a a' ℂ) (R : Matrix b' b ℂ), L * (A * M * B) * R = M := by
  constructor
  · intro hr
    obtain ⟨L, R, hL, hR⟩ := oneSidedFactors M A B hr
    refine ⟨L, R, ?_⟩
    rw [← Matrix.mul_assoc L (A * M) B, hL, hR]
  · rintro ⟨L, R, h⟩
    apply le_antisymm
    · exact (Matrix.rank_mul_le_left (A * M) B).trans (Matrix.rank_mul_le_right A M)
    · calc
        M.rank = (L * (A * M * B) * R).rank := congrArg Matrix.rank h.symm
        _ ≤ (L * (A * M * B)).rank := Matrix.rank_mul_le_left _ _
        _ ≤ (A * M * B).rank := Matrix.rank_mul_le_right _ _

/-- Proposition 3.1 in the inner-inverse form. For `T = A M B`,
`T G T = T` suffices for exact reconstruction when the ranks agree. -/
theorem matrix_reconstruct_of_innerInverse (M : Matrix a b ℂ) (A : Matrix a' a ℂ)
    (B : Matrix b b' ℂ) (G : Matrix b' a' ℂ)
    (hr : (A * M * B).rank = M.rank)
    (hG : (A * M * B) * G * (A * M * B) = A * M * B) :
    M * B * G * A * M = M := by
  obtain ⟨L, R, hL, hR⟩ := oneSidedFactors M A B hr
  calc
    M * B * G * A * M = (L * (A * M)) * B * G * A * ((M * B) * R) := by rw [hL, hR]
    _ = L * ((A * M * B) * G * (A * M * B)) * R := by simp only [Matrix.mul_assoc]
    _ = L * (A * M * B) * R := by rw [hG]
    _ = M := by rw [← Matrix.mul_assoc L (A * M) B, hL, hR]

end MatrixCriterion

section ProductCoordinates

variable {α β γ δ : Type*}

/-- Rearrange the rows and columns of a bipartite matrix into coefficients
in the product of the matrix-unit bases. -/
def coefficientMatrix :
    Matrix (α × β) (α × β) ℂ ≃ₗ[ℂ] Matrix (α × α) (β × β) ℂ where
  toFun ρ := Matrix.of fun i j => ρ (i.1, j.1) (i.2, j.2)
  invFun C := Matrix.of fun i j => C (i.1, j.1) (i.2, j.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The linear coordinates of a local operator in the matrix-unit basis. -/
def flattenLocal : Matrix α α ℂ ≃ₗ[ℂ] ((α × α) → ℂ) where
  toFun M := fun i => M i.1 i.2
  invFun x := Matrix.of fun i j => x (i, j)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem coefficientMatrix_productSum {r : ℕ}
    (X : Fin r → Matrix α α ℂ) (Y : Fin r → Matrix β β ℂ) :
    coefficientMatrix (∑ k, X k ⊗ₖ Y k) =
      (Matrix.of fun i k => X k i.1 i.2) * (Matrix.of fun k j => Y k j.1 j.2) := by
  ext i j
  simp only [map_sum, Matrix.mul_apply, Matrix.sum_apply, Matrix.of_apply]
  exact Finset.sum_congr rfl fun _ _ => rfl

variable [Fintype α] [Fintype β]

omit [Fintype α] in
/-- The operator Schmidt rank is the rank of the coefficient matrix:
this rank is the least number of product operators in a decomposition. -/
theorem coefficientRank_isLeast_productSum (ρ : Matrix (α × β) (α × β) ℂ) :
    IsLeast {r : ℕ | ∃ (X : Fin r → Matrix α α ℂ) (Y : Fin r → Matrix β β ℂ),
      ρ = ∑ k, X k ⊗ₖ Y k} (coefficientMatrix ρ).rank := by
  constructor
  · obtain ⟨L, R, h⟩ := rank_factorization (coefficientMatrix ρ)
    refine ⟨fun k => Matrix.of (fun i j => L (i, j) k),
      fun k => Matrix.of (fun i j => R k (i, j)), coefficientMatrix.injective ?_⟩
    rw [coefficientMatrix_productSum]
    exact h
  · rintro r ⟨X, Y, rfl⟩
    rw [coefficientMatrix_productSum]
    let L : Matrix (α × α) (Fin r) ℂ := Matrix.of fun i k => X k i.1 i.2
    exact (Matrix.rank_mul_le_left L _).trans (by
      simpa only [Fintype.card_fin] using Matrix.rank_le_card_width L)

/-- Matrix of a local linear map in input and output matrix-unit coordinates. -/
noncomputable def localMatrix (f : Matrix α α ℂ →ₗ[ℂ] Matrix γ γ ℂ) :
    Matrix (γ × γ) (α × α) ℂ := by
  classical
  exact LinearMap.toMatrix' (flattenLocal.toLinearMap.comp (f.comp flattenLocal.symm.toLinearMap))

/-- Convert a matrix of local map coefficients back to an operator linear map. -/
def localFromMatrix (A : Matrix (γ × γ) (α × α) ℂ) : Matrix α α ℂ →ₗ[ℂ] Matrix γ γ ℂ :=
  flattenLocal.symm.toLinearMap.comp (A.mulVecLin.comp flattenLocal.toLinearMap)

private theorem localMatrix_localFromMatrix (A : Matrix (γ × γ) (α × α) ℂ) :
    localMatrix (localFromMatrix A) = A := by
  classical
  unfold localMatrix
  have h : flattenLocal.toLinearMap.comp ((localFromMatrix A).comp
      flattenLocal.symm.toLinearMap) = A.mulVecLin := by
    apply LinearMap.ext
    intro x
    rfl
  rw [h]
  exact LinearMap.toMatrix'_toLin' A

/-- Bipartite action of a pair of local operator maps. In product matrix-unit
coordinates the right map acts by the transpose of its coefficient matrix. -/
noncomputable def localAction (f : Matrix α α ℂ →ₗ[ℂ] Matrix γ γ ℂ)
    (g : Matrix β β ℂ →ₗ[ℂ] Matrix δ δ ℂ) :
    Matrix (α × β) (α × β) ℂ →ₗ[ℂ] Matrix (γ × δ) (γ × δ) ℂ :=
  coefficientMatrix.symm.toLinearMap.comp
    ((mulRightLinearMap (γ × γ) ℂ (localMatrix g)ᵀ).comp
      ((mulLeftLinearMap (β × β) ℂ (localMatrix f)).comp coefficientMatrix.toLinearMap))

/-- Lemma 3.8 in product matrix-unit coordinates. -/
theorem coefficientMatrix_localAction (f : Matrix α α ℂ →ₗ[ℂ] Matrix γ γ ℂ)
    (g : Matrix β β ℂ →ₗ[ℂ] Matrix δ δ ℂ) (ρ : Matrix (α × β) (α × β) ℂ) :
    coefficientMatrix (localAction f g ρ) = localMatrix f * coefficientMatrix ρ * (localMatrix g)ᵀ :=
  coefficientMatrix.apply_symm_apply _

private theorem localMatrix_mulVec (f : Matrix α α ℂ →ₗ[ℂ] Matrix γ γ ℂ)
    (M : Matrix α α ℂ) : (localMatrix f).mulVec (flattenLocal M) = flattenLocal (f M) := by
  classical
  rw [localMatrix, LinearMap.toMatrix'_mulVec]
  rfl

/-- The resulting action is the product action on elementary tensors of operators. -/
theorem localAction_kronecker (f : Matrix α α ℂ →ₗ[ℂ] Matrix γ γ ℂ)
    (g : Matrix β β ℂ →ₗ[ℂ] Matrix δ δ ℂ) (X : Matrix α α ℂ) (Y : Matrix β β ℂ) :
    localAction f g (X ⊗ₖ Y) = f X ⊗ₖ g Y := by
  apply coefficientMatrix.injective
  rw [coefficientMatrix_localAction]
  ext i j
  have hX := congrFun (localMatrix_mulVec f X) i
  have hY := congrFun (localMatrix_mulVec g Y) j
  change ∑ v : β × β, (∑ u : α × α,
    localMatrix f i u * (flattenLocal X u * flattenLocal Y v)) * localMatrix g j v =
    flattenLocal (f X) i * flattenLocal (g Y) j
  have hfactor (v : β × β) :
      (∑ u : α × α, localMatrix f i u * (flattenLocal X u * flattenLocal Y v)) =
        (localMatrix f).mulVec (flattenLocal X) i * flattenLocal Y v := by
    rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun u _ => (mul_assoc _ _ _).symm)
  simp_rw [hfactor, hX]
  rw [← hY, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

variable [Fintype γ] [Fintype δ]

/-- Theorem 3.6, Eqs. (3.12)–(3.13), in matrix-unit coordinates.
Exact recovery by local complex-linear operator maps is equivalent to
preservation of the rank of the bipartite coefficient matrix. -/
theorem coefficientRank_eq_iff_localRecovery (f : Matrix α α ℂ →ₗ[ℂ] Matrix γ γ ℂ)
    (g : Matrix β β ℂ →ₗ[ℂ] Matrix δ δ ℂ) (ρ : Matrix (α × β) (α × β) ℂ) :
    (coefficientMatrix (localAction f g ρ)).rank = (coefficientMatrix ρ).rank ↔
      ∃ (R : Matrix γ γ ℂ →ₗ[ℂ] Matrix α α ℂ) (S : Matrix δ δ ℂ →ₗ[ℂ] Matrix β β ℂ),
        localAction R S (localAction f g ρ) = ρ := by
  rw [coefficientMatrix_localAction, rank_eq_iff_reconstruction]
  constructor
  · rintro ⟨L, R, h⟩
    refine ⟨localFromMatrix L, localFromMatrix Rᵀ, coefficientMatrix.injective ?_⟩
    simpa only [coefficientMatrix_localAction, localMatrix_localFromMatrix, Matrix.transpose_transpose]
      using h
  · rintro ⟨R, S, h⟩
    refine ⟨localMatrix R, (localMatrix S)ᵀ, ?_⟩
    simpa only [coefficientMatrix_localAction] using congrArg coefficientMatrix h

/-- Equation (3.14), for any supplied inner inverse `G` of the processed
coefficient matrix. The constructed local recovery maps act on the actual
bipartite operator; a Moore–Penrose inverse satisfies the inner-inverse equation. -/
theorem localRecovery_of_innerInverse (f : Matrix α α ℂ →ₗ[ℂ] Matrix γ γ ℂ)
    (g : Matrix β β ℂ →ₗ[ℂ] Matrix δ δ ℂ) (ρ : Matrix (α × β) (α × β) ℂ)
    (G : Matrix (δ × δ) (γ × γ) ℂ)
    (hr : (coefficientMatrix (localAction f g ρ)).rank = (coefficientMatrix ρ).rank)
    (hG : coefficientMatrix (localAction f g ρ) * G * coefficientMatrix (localAction f g ρ) =
      coefficientMatrix (localAction f g ρ)) :
    localAction (localFromMatrix (coefficientMatrix ρ * (localMatrix g)ᵀ * G))
      (localFromMatrix (G * localMatrix f * coefficientMatrix ρ)ᵀ) (localAction f g ρ) = ρ := by
  apply coefficientMatrix.injective
  simp only [coefficientMatrix_localAction] at hr hG
  simp only [coefficientMatrix_localAction, localMatrix_localFromMatrix, Matrix.transpose_transpose]
  have h := matrix_reconstruct_of_innerInverse (coefficientMatrix ρ) (localMatrix f)
    (localMatrix g)ᵀ G hr hG
  calc
    _ = (coefficientMatrix ρ * (localMatrix g)ᵀ * G * localMatrix f * coefficientMatrix ρ) *
        (localMatrix g)ᵀ * G * localMatrix f * coefficientMatrix ρ := by
      simp only [Matrix.mul_assoc]
    _ = coefficientMatrix ρ := by rw [h, h]

end ProductCoordinates

end QatlibQuantumMeasurement.Papers.PetzMatrix17
