module

/-
# Block isolation for Lemma 3.1

The source lemma extracts an off-diagonal block `B` from a Hermitian block
matrix `H = [[H11, B], [B†, H22]]` by the signed conjugation
`J = diag (I, -I)`.  This file formalizes the algebraic identity
`(H - J H J) / 2 = [[0, B], [B†, 0]]`.

The analytic trace-norm inequality `‖H‖₁ / 2 ≥ ‖B‖₁` is not formalized here;
the retained gap is recorded in `results/local-minimax.json`.
-/

public import Mathlib.Tactic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Basic.Complex.Basic

@[expose] public section

set_option autoImplicit false

open Matrix

namespace QatlibQuantumMeasurement.Papers.LocalMinimax26

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- The signed conjugation `J = diag (I_m, -I_n)` on the block decomposition
`m ⊕ n`. -/
def signedConjugation (m n : Type*) [DecidableEq m] [DecidableEq n] :
    Matrix (m ⊕ n) (m ⊕ n) ℂ :=
  fromBlocks (1 : Matrix m m ℂ) (0 : Matrix m n ℂ) (0 : Matrix n m ℂ)
    (-1 : Matrix n n ℂ)

/-- Block isolation identity behind Lemma 3.1: for an arbitrary block matrix
`H = [[H11, B], [B†, H22]]`, the signed conjugation `J = diag (I, -I)` gives
`(H - J H J) / 2 = [[0, B], [B†, 0]]`.  No Hermiticity of `H11` or `H22` is
needed for this algebraic identity. -/
theorem block_isolation
    (H11 : Matrix m m ℂ) (B : Matrix m n ℂ) (H22 : Matrix n n ℂ) :
    (1 / 2 : ℂ) •
        (fromBlocks H11 B B.conjTranspose H22 -
          signedConjugation m n * fromBlocks H11 B B.conjTranspose H22 *
            signedConjugation m n) =
      fromBlocks 0 B B.conjTranspose 0 := by
  have hJH :
      signedConjugation m n * fromBlocks H11 B B.conjTranspose H22 =
        fromBlocks H11 B (-B.conjTranspose) (-H22) := by
    simp [signedConjugation, fromBlocks_multiply]
  have hJHJ :
      signedConjugation m n * fromBlocks H11 B B.conjTranspose H22 *
          signedConjugation m n =
        fromBlocks H11 (-B) (-B.conjTranspose) H22 := by
    rw [hJH]
    simp [signedConjugation, fromBlocks_multiply]
  have hdiff :
      fromBlocks H11 B B.conjTranspose H22 -
          signedConjugation m n * fromBlocks H11 B B.conjTranspose H22 *
            signedConjugation m n =
        fromBlocks 0 (B + B) (B.conjTranspose + B.conjTranspose) 0 := by
    rw [hJHJ]
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Matrix.sub_apply, Matrix.add_apply, fromBlocks]
  calc
    (1 / 2 : ℂ) •
        (fromBlocks H11 B B.conjTranspose H22 -
          signedConjugation m n * fromBlocks H11 B B.conjTranspose H22 *
            signedConjugation m n)
        = (1 / 2 : ℂ) •
            fromBlocks 0 (B + B) (B.conjTranspose + B.conjTranspose) 0 := by
          rw [hdiff]
    _ = fromBlocks 0 B B.conjTranspose 0 := by
      ext i j
      rcases i with i | i <;> rcases j with j | j <;>
        simp [Matrix.smul_apply, Matrix.add_apply, fromBlocks]
      all_goals field_simp
      all_goals ring

end QatlibQuantumMeasurement.Papers.LocalMinimax26
