module

public import QatlibQuantumMeasurement.Papers.MpoTomog24.SiteContraction
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-! Isometric range compression at one site. A square transfer preserves the
existing bond index, including cases with deficient rank. -/

public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.MpoTomog24

private theorem exists_isometric_range_factor {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    (L : E →ₗ[ℂ] F) :
    ∃ k ≤ Module.finrank ℂ E,
      ∃ (Q : EuclideanSpace ℂ (Fin k) →ₗᵢ[ℂ] F) (C : E →ₗ[ℂ] EuclideanSpace ℂ (Fin k)),
        ∀ x, Q (C x) = L x := by
  let S := LinearMap.range L
  let k := Module.finrank ℂ S
  let b := stdOrthonormalBasis ℂ S
  let incl : S →ₗᵢ[ℂ] F := ⟨S.subtype, fun _ => rfl⟩
  let Q : EuclideanSpace ℂ (Fin k) →ₗᵢ[ℂ] F := incl.comp b.repr.symm.toLinearIsometry
  let C : E →ₗ[ℂ] EuclideanSpace ℂ (Fin k) :=
    b.repr.toLinearEquiv.toLinearMap.comp L.rangeRestrict
  refine ⟨k, L.finrank_range_le, Q, C, ?_⟩
  intro x
  change (b.repr.symm (b.repr (L.rangeRestrict x)) : F) = L x
  rw [LinearIsometryEquiv.symm_apply_apply]
  rfl

private theorem toEuclideanLin_mul {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix l m ℂ) (B : Matrix m n ℂ) :
    Matrix.toEuclideanLin (A * B) =
      (Matrix.toEuclideanLin A).comp (Matrix.toEuclideanLin B) := by
  simp only [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  exact Matrix.toLin_mul (EuclideanSpace.basisFun n ℂ).toBasis
    (EuclideanSpace.basisFun m ℂ).toBasis (EuclideanSpace.basisFun l ℂ).toBasis A B

/-- An arbitrary rectangular unfolding admits a contractive left factor
and a square transfer on the same right-bond space. The transfer preserves
the Frobenius norm of the original action on every suffix matrix. -/
theorem exists_canonical_site_factor {l m : Type*} [Fintype l] [Fintype m] [DecidableEq m]
    (A : Matrix l m ℂ) :
    ∃ (Q : Matrix l m ℂ) (C : Matrix m m ℂ), Q * C = A ∧ spectralUnfold Q ≤ 1 ∧
      ∀ {n : Type*} [Fintype n] (B : Matrix m n ℂ),
        frobeniusUnfold (C * B) = frobeniusUnfold (A * B) := by
  classical
  obtain ⟨k, hk, L, R, hLR⟩ := exists_isometric_range_factor (Matrix.toEuclideanLin A)
  have hk' : k ≤ Fintype.card m := hk.trans_eq
    (Module.finrank_eq_card_basis (EuclideanSpace.basisFun m ℂ).toBasis)
  let emb : Fin k ↪ m := (Fin.castLEEmb hk').trans (Fintype.equivFin m).symm.toEmbedding
  let I : EuclideanSpace ℂ (Fin k) →ₗᵢ[ℂ] EuclideanSpace ℂ m :=
    LinearIsometry.piLpExtendByZero 2 ℂ ℂ emb
  let D := I.toContinuousLinearMap.adjoint
  let Q := Matrix.toEuclideanLin.symm (L.toLinearMap.comp D.toLinearMap)
  let C := Matrix.toEuclideanLin.symm (I.toLinearMap.comp R)
  have hQ : Matrix.toEuclideanLin Q = L.toLinearMap.comp D.toLinearMap :=
    LinearEquiv.apply_symm_apply _ _
  have hC : Matrix.toEuclideanLin C = I.toLinearMap.comp R :=
    LinearEquiv.apply_symm_apply _ _
  have hD (x : EuclideanSpace ℂ (Fin k)) : D (I x) = x := by
    have he := congrArg (fun f : EuclideanSpace ℂ (Fin k) →L[ℂ] EuclideanSpace ℂ (Fin k) =>
      f x) I.adjoint_comp_self
    exact he
  have hInorm : ‖I.toContinuousLinearMap‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖I x‖ ≤ 1 * ‖x‖
    rw [I.norm_map, one_mul]
  have hDnorm (x : EuclideanSpace ℂ m) : ‖D x‖ ≤ ‖x‖ := by
    exact (D.le_opNorm x).trans (by
      change ‖I.toContinuousLinearMap.adjoint‖ * ‖x‖ ≤ ‖x‖
      rw [ContinuousLinearMap.adjoint.norm_map]
      simpa using mul_le_mul_of_nonneg_right hInorm (norm_nonneg x))
  refine ⟨Q, C, ?_, ?_, ?_⟩
  · apply Matrix.toEuclideanLin.injective
    rw [toEuclideanLin_mul, hQ, hC]
    apply LinearMap.ext
    intro x
    change L (D (I (R x))) = Matrix.toEuclideanLin A x
    rw [hD, hLR]
  · open scoped Matrix.Norms.L2Operator in
    rw [spectralUnfold, Matrix.l2_opNorm_def, LinearEquiv.trans_apply, hQ]
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖L (D x)‖ ≤ 1 * ‖x‖
    rw [L.norm_map, one_mul]
    exact hDnorm x
  · intro n _ B
    have hvec (x : EuclideanSpace ℂ m) :
        ‖Matrix.toEuclideanLin C x‖ = ‖Matrix.toEuclideanLin A x‖ := by
      rw [hC, ← hLR x]
      change ‖I (R x)‖ = ‖L (R x)‖
      rw [I.norm_map, L.norm_map]
    have hs : frobeniusUnfold (C * B)^2 = frobeniusUnfold (A * B)^2 := by
      rw [frobeniusUnfold_sq_columns, frobeniusUnfold_sq_columns]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact congrArg (fun x : ℝ => x^2) (hvec (WithLp.toLp 2 (fun i => B i j)))
    open scoped Matrix.Norms.Frobenius in
    exact le_antisymm ((sq_le_sq₀ (norm_nonneg (C*B)) (norm_nonneg (A*B))).mp hs.le)
      ((sq_le_sq₀ (norm_nonneg (A*B)) (norm_nonneg (C*B))).mp hs.ge)

end QatlibQuantumMeasurement.Papers.MpoTomog24
