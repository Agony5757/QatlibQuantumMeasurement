module

public import QatlibQuantumMeasurement.Concepts.RectTraceNorm
public import QatlibQuantumMeasurement.Papers.LocalMinimax26.RectBlock

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.LocalMinimax26

open Matrix Classical QatlibQuantumMeasurement.Concepts.RectTraceNorm
open scoped Matrix

variable {I J : Type*} [Fintype I] [Fintype J]

/-- The trace norm of a rectangular off-diagonal block is at most half that
of the whole block matrix. Taking Hermitian diagonal blocks gives Lemma 3.1
of arXiv:2610.05374v1. -/
theorem traceNorm_rect_block_le_half (P : Matrix I I ℂ) (B : Matrix I J ℂ)
    (Q : Matrix J J ℂ) : B.traceNorm ≤ (fromBlocks P B Bᴴ Q).traceNorm / 2 := by
  have h := traceNorm_offdiag_le P B Q
  rw [traceNorm_offdiag_add, traceNorm_rect_adjoint] at h
  linarith

end QatlibQuantumMeasurement.Papers.LocalMinimax26
