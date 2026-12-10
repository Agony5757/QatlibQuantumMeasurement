module

public import QatlibQuantumMeasurement.Papers.GaussianDyn26.HomodyneRecurrence
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

public section

set_option autoImplicit false

open scoped BigOperators Matrix

namespace QatlibQuantumMeasurement.Papers.GaussianDyn26

/-- A nontrivial one-mode symplectic squeeze in real phase-space coordinates. -/
@[expose] noncomputable def oneModeSqueeze : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![2, 1/2]

/-- The canonical one-mode commutation form. -/
@[expose] def oneModeSymplectic : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]

/-- A unit homodyne direction observing both quadratures of the one-mode squeeze. -/
@[expose] noncomputable def oneModeDirection : Fin 2 → ℝ := ![3/5, 4/5]

/-- In a single mode, a symplectic evolution can have an injective
three-observation covariance readout. The two reciprocal eigenvalues
produce three distinct symmetric-square products. -/
theorem one_mode_symplectic_identifies_covariance :
    oneModeSqueezeᵀ * oneModeSymplectic * oneModeSqueeze = oneModeSymplectic ∧
    oneModeDirection ⬝ᵥ oneModeDirection = 1 ∧
    ∀ A B : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm → B.IsSymm →
      (∀ i < 3, homodyneCov oneModeSqueeze oneModeDirection A i =
        homodyneCov oneModeSqueeze oneModeDirection B i) → A = B := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [oneModeSqueeze, oneModeSymplectic, Matrix.diagonal_transpose,
        Matrix.mul_diagonal, Matrix.diagonal_mul]
  · norm_num [oneModeDirection, dotProduct, Fin.sum_univ_two]
  · intro A B hA hB h
    have h0 := h 0 (by decide)
    have h1 := h 1 (by decide)
    have h2 := h 2 (by decide)
    norm_num [homodyneCov, oneModeSqueeze, oneModeDirection, Matrix.diagonal_pow,
      Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1 h2
    rw [hA.apply 0 1, hB.apply 0 1] at h0 h1 h2
    have h00 : A 0 0 = B 0 0 := by linarith
    have h01 : A 0 1 = B 0 1 := by linarith
    have h11 : A 1 1 = B 1 1 := by linarith
    have h10 : A 1 0 = B 1 0 := by rw [hA.apply 0 1, hB.apply 0 1, h01]
    ext i j
    fin_cases i <;> fin_cases j
    exacts [h00, h01, h10, h11]

variable {N : Type*} [Fintype N] [DecidableEq N]

private theorem window_support (T : Matrix N N ℝ) (b : N → ℝ) (S : Set N)
    (hT : ∀ i ∈ S, ∀ j ∉ S, T i j = 0) (hb : ∀ j ∉ S, b j = 0) :
    ∀ k j, j ∉ S → (b ᵥ* T ^ k) j = 0 := by
  intro k
  induction k with
  | zero =>
    intro j hj
    simpa only [pow_zero, Matrix.vecMul_one] using hb j hj
  | succ k ih =>
    intro j hj
    rw [pow_succ, ← Matrix.vecMul_vecMul, Matrix.vecMul, dotProduct]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : i ∈ S
    · rw [hT i hi j hj, mul_zero]
    · rw [ih i hi, zero_mul]

/-- Corollary 3. If the observed coordinates receive no coupling from
their complement and the fixed homodyne direction is supported on the
observed block, even the whole displacement time series can fail to
identify the state. A displacement of a single unobserved coordinate
has the same record as zero displacement. -/
theorem block_decoupled_not_identifying (T : Matrix N N ℝ) (b : N → ℝ) (S : Set N)
    (hT : ∀ i ∈ S, ∀ j ∉ S, T i j = 0) (hb : ∀ j ∉ S, b j = 0)
    (hS : ∃ j, j ∉ S) : ¬ Function.Injective (fun x : N → ℝ => homodyne T b x) := by
  obtain ⟨j, hj⟩ := hS
  intro hinj
  have hseq : homodyne T b (Pi.single j 1) = homodyne T b 0 := by
    funext k
    rw [homodyne, homodyne, Matrix.mulVec_zero, dotProduct_zero, Matrix.dotProduct_mulVec,
      dotProduct_single_one, window_support T b S hT hb k j hj]
  have hcoord := congrFun (hinj hseq) j
  simp at hcoord

end QatlibQuantumMeasurement.Papers.GaussianDyn26
