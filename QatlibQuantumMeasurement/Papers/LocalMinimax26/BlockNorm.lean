module

/-
# Upper trace-norm step for Lemma 3.1

This module continues
`QatlibQuantumMeasurement.Papers.LocalMinimax26.BlockWitness`.  For a block
matrix `H = [[H11, B], [B†, H22]]` and the signed conjugation
`J = diag (I, -I)`, the block isolation identity gives
`[[0, B], [B†, 0]] = (H - J H J) / 2`.

Here we prove that `J` is unitary and deduce the upper triangle-inequality
step

`‖[[0, B], [B†, 0]]‖₁ ≤ ‖H‖₁`.

The rectangular spectral pairing identifying the left-hand side with
`2 ‖B‖₁`, and hence the full Lemma 3.1 squeeze, is not proved here.
-/
public import QatlibQuantumMeasurement.Papers.LocalMinimax26.BlockWitness
public import QuantumInfo.ForMathlib.MatrixNorm.TraceNorm
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

open Matrix

namespace QatlibQuantumMeasurement.Papers.LocalMinimax26

variable {m n : Type*} [DecidableEq m] [DecidableEq n]

/-- The signed conjugation `diag (I, -I)` is self-adjoint. -/
theorem signedConjugation_conjTranspose :
    Matrix.conjTranspose (signedConjugation m n) = signedConjugation m n := by
  simp [signedConjugation, Matrix.fromBlocks_conjTranspose]

/-- The signed conjugation `diag (I, -I)` squares to the identity. -/
theorem signedConjugation_mul_self [Fintype m] [Fintype n] :
    signedConjugation m n * signedConjugation m n = 1 := by
  unfold signedConjugation
  rw [fromBlocks_multiply]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [fromBlocks, Matrix.one_apply]

/-- The signed conjugation belongs to the unitary group. -/
theorem signedConjugation_mem_unitaryGroup [Fintype m] [Fintype n] :
    signedConjugation m n ∈ Matrix.unitaryGroup (m ⊕ n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    signedConjugation_conjTranspose, signedConjugation_mul_self]

/-- Upper half of the block squeeze: the trace norm of the isolated
off-diagonal block `[[0, B], [B†, 0]]` is at most the trace norm of
`H = [[H11, B], [B†, H22]]`. -/
theorem traceNorm_offdiag_le [Fintype m] [Fintype n]
    (H11 : Matrix m m ℂ) (B : Matrix m n ℂ) (H22 : Matrix n n ℂ) :
    Matrix.traceNorm (fromBlocks 0 B B.conjTranspose 0) ≤
      Matrix.traceNorm (fromBlocks H11 B B.conjTranspose H22) := by
  let H : Matrix (m ⊕ n) (m ⊕ n) ℂ := fromBlocks H11 B B.conjTranspose H22
  let J : Matrix (m ⊕ n) (m ⊕ n) ℂ := signedConjugation m n
  change Matrix.traceNorm (fromBlocks 0 B B.conjTranspose 0) ≤
    Matrix.traceNorm H
  have hJ : J ∈ Matrix.unitaryGroup (m ⊕ n) ℂ := by
    simpa [J] using signedConjugation_mem_unitaryGroup (m := m) (n := n)
  have hJadj : Matrix.conjTranspose J = J := by
    simpa [J] using signedConjugation_conjTranspose (m := m) (n := n)
  have hconj : Matrix.traceNorm (J * H * J) = Matrix.traceNorm H := by
    let U : @Matrix.unitaryGroup (m ⊕ n) (Classical.decEq _) _ ℂ _ _ :=
      ⟨J, (Subsingleton.elim (inferInstance : DecidableEq (m ⊕ n)) (Classical.decEq _)) ▸ hJ⟩
    have hU := Matrix.traceNorm_unitary_conj (A := H) (U := U)
    change Matrix.traceNorm (J * H * J.conjTranspose) = Matrix.traceNorm H at hU
    rwa [hJadj] at hU
  have hiso : fromBlocks 0 B B.conjTranspose 0 =
      (1 / 2 : ℂ) • (H - J * H * J) := by
    simpa [H, J] using (block_isolation H11 B H22).symm
  have htri : Matrix.traceNorm (H - J * H * J) ≤
      2 * Matrix.traceNorm H := by
    calc
      Matrix.traceNorm (H - J * H * J)
          = Matrix.traceNorm (H + -(J * H * J)) := by rw [sub_eq_add_neg]
      _ ≤ Matrix.traceNorm H + Matrix.traceNorm (-(J * H * J)) :=
            Matrix.traceNorm_add_le _ _
      _ = Matrix.traceNorm H + Matrix.traceNorm (J * H * J) := by
            rw [Matrix.traceNorm_neg]
      _ = Matrix.traceNorm H + Matrix.traceNorm H := by rw [hconj]
      _ = 2 * Matrix.traceNorm H := by ring
  have hcoef : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
  rw [hiso, Matrix.traceNorm_smul, hcoef]
  calc
    (1 / 2 : ℝ) * Matrix.traceNorm (H - J * H * J)
        ≤ (1 / 2 : ℝ) * (2 * Matrix.traceNorm H) := by
          exact mul_le_mul_of_nonneg_left htri (by norm_num)
    _ = Matrix.traceNorm H := by ring

end QatlibQuantumMeasurement.Papers.LocalMinimax26
