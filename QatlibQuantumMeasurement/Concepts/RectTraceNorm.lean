module

public import QuantumInfo.ForMathlib.MatrixNorm.TraceNorm

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Concepts.RectTraceNorm

open Matrix Classical
open scoped Matrix

variable {I J : Type*} [Fintype I] [Fintype J]

private theorem traceNorm_pad {D : Type*} [Fintype D] (B : Matrix I J ℂ)
    (E : Matrix D I ℂ) (F : Matrix D J ℂ) (hE : E.Isometry) (hF : F.Isometry) :
    (E * B * Fᴴ).traceNorm = B.traceNorm :=
  (Matrix.traceNorm_isometry_right (A := E * B) hF).trans
    (Matrix.traceNorm_isometry_left (A := B) hE)

/-- Adjoint preserves the trace norm of a rectangular matrix, by padding its
row and column spaces isometrically into one common space. -/
theorem traceNorm_rect_adjoint (B : Matrix I J ℂ) :
    Bᴴ.traceNorm = B.traceNorm := by
  let E : Matrix (I ⊕ J) I ℂ := (1 : Matrix (I ⊕ J) (I ⊕ J) ℂ).submatrix id Sum.inl
  let F : Matrix (I ⊕ J) J ℂ := (1 : Matrix (I ⊕ J) (I ⊕ J) ℂ).submatrix id Sum.inr
  have hE : E.Isometry := Matrix.submatrix_one_id_right_isometry Sum.inl_injective
  have hF : F.Isometry := Matrix.submatrix_one_id_right_isometry Sum.inr_injective
  have hpad : (E * B * Fᴴ)ᴴ = F * Bᴴ * Eᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  calc
    Bᴴ.traceNorm = (F * Bᴴ * Eᴴ).traceNorm := (traceNorm_pad Bᴴ F E hF hE).symm
    _ = (E * B * Fᴴ)ᴴ.traceNorm := congrArg Matrix.traceNorm hpad.symm
    _ = (E * B * Fᴴ).traceNorm := Matrix.traceNorm_conjTranspose _
    _ = B.traceNorm := traceNorm_pad B E F hE hF

end QatlibQuantumMeasurement.Concepts.RectTraceNorm
