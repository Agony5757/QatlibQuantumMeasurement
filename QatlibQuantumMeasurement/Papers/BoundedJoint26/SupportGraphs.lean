module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/-!
# Graph coordinates for a fixed-spectrum support family

Section 4.1 of arXiv:2609.10514v2 varies the support of a density matrix
while keeping its nonzero spectrum uniform. We use the inverse-square-root
frame of Eq. (25) and recover its graph coordinates from the exact blocks
of the projector in Eq. (26).
-/

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace QatlibQuantumMeasurement.Papers.BoundedJoint26

variable {r m : ℕ}

/-- The graph column `[I; X]`, from the reference support into the full space. -/
def graphColumn (X : Matrix (Fin m) (Fin r) ℂ) : Matrix (Fin r ⊕ Fin m) (Fin r) ℂ :=
  Matrix.fromRows 1 X

/-- The Gram matrix `I + Xᴴ X` of the graph column. -/
def graphGram (X : Matrix (Fin m) (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  1 + Xᴴ * X

theorem graphGram_posDef (X : Matrix (Fin m) (Fin r) ℂ) : (graphGram X).PosDef :=
  Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_conjTranspose_mul_self X)

private theorem graphGram_isUnit_det (X : Matrix (Fin m) (Fin r) ℂ) :
    IsUnit (graphGram X).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (graphGram_posDef X).isUnit

private theorem graphColumn_gram (X : Matrix (Fin m) (Fin r) ℂ) :
    (graphColumn X)ᴴ * graphColumn X = graphGram X := by
  rw [graphColumn, Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
    Matrix.conjTranspose_one, Matrix.fromCols_mul_fromRows, one_mul, graphGram]

/-- Equation (25), the orthonormal frame of the graph of `X`. -/
noncomputable def graphFrame (X : Matrix (Fin m) (Fin r) ℂ) :
    Matrix (Fin r ⊕ Fin m) (Fin r) ℂ :=
  graphColumn X * (CFC.sqrt (graphGram X))⁻¹

private theorem sqrtGram_inv_isHermitian (X : Matrix (Fin m) (Fin r) ℂ) :
    ((CFC.sqrt (graphGram X))⁻¹).IsHermitian :=
  (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (graphGram X))).isHermitian.inv

/-- The normalization in Eq. (25) makes the graph frame an isometry. -/
theorem graphFrame_isometry (X : Matrix (Fin m) (Fin r) ℂ) :
    (graphFrame X)ᴴ * graphFrame X = 1 := by
  let S := CFC.sqrt (graphGram X)
  have hGram := (graphGram_posDef X).posSemidef.nonneg
  have hSS : S * S = graphGram X := CFC.sqrt_mul_sqrt_self _ hGram
  have hdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp
    ((CFC.isUnit_sqrt_iff _ hGram).mpr (graphGram_posDef X).isUnit)
  rw [graphFrame, Matrix.conjTranspose_mul, (sqrtGram_inv_isHermitian X).eq]
  change (S⁻¹ * (graphColumn X)ᴴ) * (graphColumn X * S⁻¹) = 1
  calc
    _ = S⁻¹ * ((graphColumn X)ᴴ * graphColumn X) * S⁻¹ := by
      simp only [Matrix.mul_assoc]
    _ = 1 := by
      rw [graphColumn_gram, ← hSS, ← Matrix.mul_assoc S⁻¹ S S,
        Matrix.nonsing_inv_mul _ hdet, one_mul, Matrix.mul_nonsing_inv _ hdet]

/-- The support projector in Eq. (26). -/
noncomputable def graphProjector (X : Matrix (Fin m) (Fin r) ℂ) :
    Matrix (Fin r ⊕ Fin m) (Fin r ⊕ Fin m) ℂ :=
  graphFrame X * (graphFrame X)ᴴ

/-- The graph projector is positive semidefinite. -/
theorem graphProjector_psd (X : Matrix (Fin m) (Fin r) ℂ) : (graphProjector X).PosSemidef :=
  Matrix.posSemidef_self_mul_conjTranspose _

/-- The graph projector acts as the identity on its frame. -/
theorem graphProjector_mul_frame (X : Matrix (Fin m) (Fin r) ℂ) :
    graphProjector X * graphFrame X = graphFrame X := by
  rw [graphProjector, Matrix.mul_assoc, graphFrame_isometry, Matrix.mul_one]

/-- The graph projector is an orthogonal projector. -/
theorem graphProjector_idempotent (X : Matrix (Fin m) (Fin r) ℂ) :
    graphProjector X * graphProjector X = graphProjector X := by
  change graphProjector X * (graphFrame X * (graphFrame X)ᴴ) =
    graphFrame X * (graphFrame X)ᴴ
  rw [← Matrix.mul_assoc, graphProjector_mul_frame]

/-- The projector expression after eliminating the two inverse square roots. -/
theorem graphProjector_eq_gram_inv (X : Matrix (Fin m) (Fin r) ℂ) :
    graphProjector X = graphColumn X * (graphGram X)⁻¹ * (graphColumn X)ᴴ := by
  let S := CFC.sqrt (graphGram X)
  have hSS : S * S = graphGram X :=
    CFC.sqrt_mul_sqrt_self _ (graphGram_posDef X).posSemidef.nonneg
  have hInv : S⁻¹ * S⁻¹ = (graphGram X)⁻¹ := by
    rw [← hSS, Matrix.mul_inv_rev]
  rw [graphProjector, graphFrame, Matrix.conjTranspose_mul, (sqrtGram_inv_isHermitian X).eq]
  change (graphColumn X * S⁻¹) * (S⁻¹ * (graphColumn X)ᴴ) = _
  rw [← Matrix.mul_assoc, Matrix.mul_assoc (graphColumn X), hInv]

/-- Section 4.1's four projector blocks, with `R = (I + Xᴴ X)⁻¹`. -/
theorem graphProjector_blocks (X : Matrix (Fin m) (Fin r) ℂ) :
    graphProjector X =
      Matrix.fromBlocks ((graphGram X)⁻¹) ((graphGram X)⁻¹ * Xᴴ)
        (X * (graphGram X)⁻¹) (X * (graphGram X)⁻¹ * Xᴴ) := by
  rw [graphProjector_eq_gram_inv, graphColumn, Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
    Matrix.conjTranspose_one, Matrix.fromRows_mul, Matrix.fromRows_mul_fromCols,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]

/-- The graph projector fixes every vector `(u, Xu)` in the stated support. -/
theorem graphProjector_fix_graph (X : Matrix (Fin m) (Fin r) ℂ) (u : Fin r → ℂ) :
    (graphProjector X).mulVec (Sum.elim u (X.mulVec u)) = Sum.elim u (X.mulVec u) := by
  have hPJ : graphProjector X * graphColumn X = graphColumn X := by
    rw [graphProjector_eq_gram_inv, Matrix.mul_assoc _ (graphColumn X)ᴴ (graphColumn X),
      graphColumn_gram, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (graphGram_isUnit_det X),
      Matrix.mul_one]
  have hgraph : (graphColumn X).mulVec u = Sum.elim u (X.mulVec u) := by
    simp [graphColumn]
  rw [← hgraph, Matrix.mulVec_mulVec, hPJ]

/-- The range of the orthogonal projector is exactly the graph of `X`. -/
theorem graphProjector_range (X : Matrix (Fin m) (Fin r) ℂ) :
    Set.range (graphProjector X).mulVec = Set.range (fun u => Sum.elim u (X.mulVec u)) := by
  ext v
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨((graphGram X)⁻¹).mulVec ((graphColumn X)ᴴ.mulVec w), ?_⟩
    rw [graphProjector_eq_gram_inv, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    simp [graphColumn]
  · rintro ⟨u, rfl⟩
    exact ⟨_, graphProjector_fix_graph X u⟩

/-- The projector kernel consists of the vectors orthogonal to the graph column. -/
theorem graphProjector_kernel_iff (X : Matrix (Fin m) (Fin r) ℂ)
    (w : Fin r ⊕ Fin m → ℂ) : (graphProjector X).mulVec w = 0 ↔
      (graphColumn X)ᴴ.mulVec w = 0 := by
  constructor
  · intro h
    have hJP : (graphColumn X)ᴴ * graphProjector X = (graphColumn X)ᴴ := by
      rw [graphProjector_eq_gram_inv, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc (graphColumn X)ᴴ, graphColumn_gram,
        Matrix.mul_nonsing_inv _ (graphGram_isUnit_det X), Matrix.one_mul]
    have hw := congrArg (fun P : Matrix (Fin r) (Fin r ⊕ Fin m) ℂ => P.mulVec w) hJP
    rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero] at hw
    exact hw.symm
  · intro h
    rw [graphProjector_eq_gram_inv, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]

/-- The support has the same rank as the reference space. -/
theorem graphProjector_rank (X : Matrix (Fin m) (Fin r) ℂ) :
    (graphProjector X).rank = r := by
  have hframe : (graphFrame X).rank = r := by
    apply le_antisymm
    · simpa only [Fintype.card_fin] using Matrix.rank_le_card_width (graphFrame X)
    · have h := Matrix.rank_mul_le_right (graphFrame X)ᴴ (graphFrame X)
      rwa [graphFrame_isometry, Matrix.rank_one, Fintype.card_fin] at h
  apply le_antisymm
  · exact (Matrix.rank_mul_le_left (graphFrame X) (graphFrame X)ᴴ).trans_eq hframe
  · have h := Matrix.rank_mul_le_left (graphProjector X) (graphFrame X)
    rwa [graphProjector_mul_frame, hframe] at h

/-- The state in Eq. (26), uniformly mixed on the graph support. -/
noncomputable def graphState (X : Matrix (Fin m) (Fin r) ℂ) :
    Matrix (Fin r ⊕ Fin m) (Fin r ⊕ Fin m) ℂ :=
  ((r : ℝ)⁻¹) • graphProjector X

/-- For positive reference rank, the graph state is PSD, trace one, and rank `r`. -/
theorem graphState_density_rank (X : Matrix (Fin m) (Fin r) ℂ) (hr : 0 < r) :
    (graphState X).PosSemidef ∧ (graphState X).trace = 1 ∧ (graphState X).rank = r := by
  have hrℝ : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have hrℂ : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  refine ⟨(graphProjector_psd X).smul (inv_nonneg.mpr (Nat.cast_nonneg r)), ?_, ?_⟩
  · rw [graphState, Matrix.trace_smul, graphProjector, Matrix.trace_mul_comm, graphFrame_isometry,
      Matrix.trace_one, Fintype.card_fin, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast,
      inv_mul_cancel₀ hrℂ]
  · change (((((r : ℝ)⁻¹ : ℝ) : ℂ) • graphProjector X).rank) = r
    rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero
      (by exact_mod_cast inv_ne_zero hrℝ)), graphProjector_rank]

/-- The state acts by exactly `1/r` on graph vectors, exhibiting its fixed nonzero spectrum. -/
theorem graphState_mulVec_graph (X : Matrix (Fin m) (Fin r) ℂ) (u : Fin r → ℂ) :
    (graphState X).mulVec (Sum.elim u (X.mulVec u)) =
      ((r : ℝ)⁻¹) • Sum.elim u (X.mulVec u) := by
  rw [graphState, Matrix.smul_mulVec, graphProjector_fix_graph]

/-- The normalized state vanishes on the orthogonal complement of the graph. -/
theorem graphState_mulVec_orthogonal (X : Matrix (Fin m) (Fin r) ℂ)
    (w : Fin r ⊕ Fin m → ℂ) (h : (graphColumn X)ᴴ.mulVec w = 0) :
    (graphState X).mulVec w = 0 := by
  rw [graphState, Matrix.smul_mulVec, (graphProjector_kernel_iff X w).mpr h, smul_zero]

/-- The parameter is reconstructed exactly from the lower-left and upper-left blocks. -/
theorem graphProjector_recovers_parameter (X : Matrix (Fin m) (Fin r) ℂ) :
    (graphProjector X).submatrix Sum.inr Sum.inl *
      ((graphProjector X).submatrix Sum.inl Sum.inl)⁻¹ = X := by
  rw [graphProjector_blocks]
  change X * (graphGram X)⁻¹ * ((graphGram X)⁻¹)⁻¹ = X
  rw [Matrix.nonsing_inv_nonsing_inv _ (graphGram_isUnit_det X), Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (graphGram_isUnit_det X), Matrix.mul_one]

/-- The exact graph projector determines the support parameter globally. -/
theorem graphProjector_injective : Function.Injective
    (graphProjector : Matrix (Fin m) (Fin r) ℂ → _) := by
  intro X Y h
  rw [← graphProjector_recovers_parameter X, h, graphProjector_recovers_parameter]

/-- At positive rank the state itself determines the support parameter. -/
theorem graphState_injective (hr : 0 < r) : Function.Injective
    (graphState : Matrix (Fin m) (Fin r) ℂ → _) := by
  intro X Y h
  apply graphProjector_injective
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have hscaled := congrArg (fun A : Matrix (Fin r ⊕ Fin m) (Fin r ⊕ Fin m) ℂ => (r : ℝ) • A) h
  simpa only [graphState, smul_smul, mul_inv_cancel₀ hr', one_smul] using hscaled

end QatlibQuantumMeasurement.Papers.BoundedJoint26
