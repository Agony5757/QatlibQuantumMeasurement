module

public import QatlibQuantumMeasurement.Papers.LocalMinimax26.BlockNorm
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.LocalMinimax26

open Matrix Classical
open scoped Matrix MatrixOrder ComplexOrder

variable {I J : Type*} [Fintype I] [Fintype J]

private theorem blockDiag_nonneg {P : Matrix I I ℂ} {Q : Matrix J J ℂ}
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) : 0 ≤ fromBlocks P 0 0 Q := by
  rw [Matrix.nonneg_iff_posSemidef] at hP hQ ⊢
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hP.1.fromBlocks (by simp) hQ.1, ?_⟩
  intro x
  have hp := hP.dotProduct_mulVec_nonneg (x ∘ Sum.inl)
  have hq := hQ.dotProduct_mulVec_nonneg (x ∘ Sum.inr)
  rw [Matrix.fromBlocks_mulVec]
  simp only [Matrix.zero_mulVec, add_zero, zero_add]
  simp only [dotProduct, Fintype.sum_sum_type]
  exact add_nonneg hp hq

private theorem sqrt_blockDiag {P : Matrix I I ℂ} {Q : Matrix J J ℂ}
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) :
    CFC.sqrt (fromBlocks P 0 0 Q) = fromBlocks (CFC.sqrt P) 0 0 (CFC.sqrt Q) := by
  apply (CFC.sqrt_eq_iff _ _ (blockDiag_nonneg hP hQ)
    (blockDiag_nonneg (CFC.sqrt_nonneg P) (CFC.sqrt_nonneg Q))).mpr
  rw [Matrix.fromBlocks_multiply]
  simp [CFC.sqrt_mul_sqrt_self P hP, CFC.sqrt_mul_sqrt_self Q hQ]

/-- The trace norm of the Hermitian dilation splits into the trace norms of
the given rectangular block and its adjoint. -/
theorem traceNorm_offdiag_add (B : Matrix I J ℂ) :
    (fromBlocks 0 B Bᴴ 0).traceNorm = Bᴴ.traceNorm + B.traceNorm := by
  have hB : 0 ≤ Bᴴ * B := (Matrix.posSemidef_conjTranspose_mul_self B).nonneg
  have hBt : 0 ≤ B * Bᴴ := (Matrix.posSemidef_self_mul_conjTranspose B).nonneg
  have hsq : (fromBlocks 0 B Bᴴ 0)ᴴ * fromBlocks 0 B Bᴴ 0 =
      fromBlocks (B * Bᴴ) 0 0 (Bᴴ * B) := by
    rw [Matrix.fromBlocks_conjTranspose]
    simp [Matrix.fromBlocks_multiply]
  unfold Matrix.traceNorm
  rw [hsq, sqrt_blockDiag hBt hB]
  have ht : (fromBlocks (CFC.sqrt (B * Bᴴ)) 0 0 (CFC.sqrt (Bᴴ * B))).trace =
      (CFC.sqrt (B * Bᴴ)).trace + (CFC.sqrt (Bᴴ * B)).trace := by
    simp [Matrix.trace, Matrix.diag, Matrix.fromBlocks, Fintype.sum_sum_type]
  rw [ht, map_add]
  rw [Matrix.conjTranspose_conjTranspose]

/-- Lemma 3.1 for a square off-diagonal block. -/
theorem traceNorm_square_block_le_half
    (P B Q : Matrix I I ℂ) : B.traceNorm ≤ (fromBlocks P B Bᴴ Q).traceNorm / 2 := by
  have h := traceNorm_offdiag_le P B Q
  rw [traceNorm_offdiag_add, Matrix.traceNorm_conjTranspose] at h
  linarith

end QatlibQuantumMeasurement.Papers.LocalMinimax26
