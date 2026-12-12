module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

/-!
# Exact matrix cross approximation

The square nonsingular pivot case of arXiv:2207.06397v1, Section I, Eq. (1).
The pivot has full rank relative to the rectangular matrix being reconstructed.
-/

namespace QatlibQuantumMeasurement.Papers.TTCrossQST22

open Matrix

variable {K m n k : Type*} [Field K] [Fintype m] [Fintype n] [Fintype k] [DecidableEq k]

private theorem selected_cross {A : Matrix m n K} (L : Matrix k m K) (J : Matrix n k K)
    (hdet : IsUnit (L * (A * J)).det) (hrank : (L * (A * J)).rank = A.rank) :
    A = (A * J) * (L * (A * J))⁻¹ * (L * A) := by
  let C := A * J
  let U := L * C
  have hle : LinearMap.range C.mulVecLin ≤ LinearMap.range A.mulVecLin := by
    rintro _ ⟨u, rfl⟩
    exact ⟨J.mulVec u, by simp only [C, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]⟩
  have heq : LinearMap.range C.mulVecLin = LinearMap.range A.mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_le hle
    change A.rank ≤ C.rank
    exact hrank.symm.le.trans (Matrix.rank_mul_le_right L C)
  apply Matrix.mulVec_injective
  funext x
  have hAx : A.mulVec x ∈ LinearMap.range C.mulVecLin := by
    rw [heq]
    exact ⟨x, rfl⟩
  obtain ⟨y, hy⟩ := hAx
  change C.mulVec y = A.mulVec x at hy
  have hUy : U.mulVec y = (L * A).mulVec x := by
    rw [show U = L * C from rfl, ← Matrix.mulVec_mulVec, hy, Matrix.mulVec_mulVec]
  have hsolve : U⁻¹.mulVec ((L * A).mulVec x) = y := by
    rw [← hUy, Matrix.mulVec_mulVec, U.nonsing_inv_mul hdet, Matrix.one_mulVec]
  change A.mulVec x = (C * U⁻¹ * (L * A)).mulVec x
  calc
    A.mulVec x = C.mulVec y := hy.symm
    _ = C.mulVec (U⁻¹.mulVec ((L * A).mulVec x)) := by rw [hsolve]
    _ = _ := by rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Picking the prescribed rows is multiplication by this coordinate projection. -/
public def rowPick [DecidableEq m] (rows : k → m) : Matrix k m K :=
  Matrix.of fun i j => if j = rows i then 1 else 0

/-- Picking the prescribed columns is multiplication by this coordinate inclusion. -/
public def colPick [DecidableEq n] (cols : k → n) : Matrix n k K :=
  Matrix.of fun i j => if i = cols j then 1 else 0

omit [Fintype n] [Fintype k] [DecidableEq k] in
/-- The coordinate projection extracts exactly the selected rows. -/
public theorem rowPick_mul [DecidableEq m] (A : Matrix m n K) (rows : k → m) :
    rowPick rows * A = A.submatrix rows id := by
  ext i j
  simp [rowPick, Matrix.mul_apply, ite_mul]

omit [Fintype m] [Fintype k] [DecidableEq k] in
/-- The coordinate inclusion extracts exactly the selected columns. -/
public theorem mul_colPick [DecidableEq n] (A : Matrix m n K) (cols : k → n) :
    A * colPick cols = A.submatrix id cols := by
  ext i j
  simp [colPick, Matrix.mul_apply, mul_ite]

/-- With a square invertible pivot of rank equal to that of `A`, the selected
matrix cross reconstructs `A` as `C U⁻¹ R`. -/
public theorem cross_exact [DecidableEq m] [DecidableEq n]
    (A : Matrix m n K) (rows : k → m) (cols : k → n)
    (hdet : IsUnit (A.submatrix rows cols).det)
    (hrank : (A.submatrix rows cols).rank = A.rank) :
    A = A.submatrix id cols * (A.submatrix rows cols)⁻¹ * A.submatrix rows id := by
  have hpiv : rowPick rows * (A * colPick cols) = A.submatrix rows cols := by
    rw [rowPick_mul, mul_colPick, Matrix.submatrix_submatrix]
    rfl
  have h := selected_cross (rowPick rows) (colPick cols) (hpiv.symm ▸ hdet) (hpiv.symm ▸ hrank)
  rw [hpiv, mul_colPick, rowPick_mul] at h
  exact h

end QatlibQuantumMeasurement.Papers.TTCrossQST22
