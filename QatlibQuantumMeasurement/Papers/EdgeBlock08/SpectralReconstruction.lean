module

public import QatlibQuantumMeasurement.Papers.EdgeBlock08.RepeatedMeasurement
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.EdgeBlock08

open Matrix
open scoped BigOperators

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- The node λₘ λ̄ₙ of the measured Vandermonde system in Eq. (5.6). -/
def spectralNode (eigenvalues : d → ℂ) (p : d × d) : ℂ := eigenvalues p.1 * star (eigenvalues p.2)

/-- The coordinates of the reduced state in the biorthogonal eigenbasis,
weighted by the right-eigenvector inner product, as in Eq. (5.5). -/
def coefficient (S L B : Matrix d d ℂ) (p : d × d) : ℂ :=
  (Sᴴ * S) p.2 p.1 * (L * B * Lᴴ) p.1 p.2

private theorem power_eigenvectors (V S : Matrix d d ℂ) (eigenvalues : d → ℂ)
    (hV : V * S = S * diagonal eigenvalues) (k : ℕ) : V ^ k * S = S * diagonal (eigenvalues ^ k) := by
  rw [← Matrix.diagonal_pow]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc, hV, Matrix.mul_assoc]

/-- With a complete biorthogonal eigenbasis as in Eq. (5.7), the actual reduced
trace has exactly the power-sum coefficients and nodes in Eqs. (5.5)–(5.6). -/
theorem reducedTrace_spectral (V S L B : Matrix d d ℂ) (eigenvalues : d → ℂ)
    (hV : V * S = S * diagonal eigenvalues) (hSL : S * L = 1) (k : ℕ) :
    reducedTrace V B k = ∑ p : d × d, spectralNode eigenvalues p ^ k * coefficient S L B p := by
  let C := L * B * Lᴴ
  have hB : S * C * Sᴴ = B := by
    have hstar : Lᴴ * Sᴴ = 1 := by simpa using congrArg Matrix.conjTranspose hSL
    simp only [C]
    calc
      _ = (S * L) * B * (Lᴴ * Sᴴ) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hSL, hstar, Matrix.one_mul, Matrix.mul_one]
  let A := diagonal (eigenvalues ^ k)
  calc
    _ = ((V ^ k * S) * C * (V ^ k * S)ᴴ).trace := by
      rw [reducedTrace, ← hB]
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_pow, Matrix.mul_assoc]
    _ = ((S * A) * C * (S * A)ᴴ).trace := by rw [power_eigenvectors _ _ _ hV]
    _ = (S * (A * C * Aᴴ * Sᴴ)).trace := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = (A * C * Aᴴ * (Sᴴ * S)).trace := by
      rw [Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [Matrix.trace, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      change (A * C * Aᴴ * (Sᴴ * S)) i i = _
      rw [Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro j _
      simp only [A, C, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul, Matrix.mul_diagonal,
        Pi.pow_apply, Pi.star_apply, star_pow, spectralNode, coefficient, mul_pow]
      ring

/-- The source conditions in (5.9) recover a reduced density from exactly
the first d² success probabilities in this measurement model. -/
theorem reducedTrace_injective (V S L : Matrix d d ℂ) (eigenvalues : d → ℂ)
    (hV : V * S = S * diagonal eigenvalues) (hSL : S * L = 1)
    (hDistinct : Function.Injective (spectralNode eigenvalues))
    (hNonzero : ∀ p : d × d, spectralNode eigenvalues p * (Sᴴ * S) p.2 p.1 ≠ 0)
    {B C : Matrix d d ℂ}
    (hData : ∀ k < Fintype.card (d × d), reducedTrace V B k = reducedTrace V C k) :
    B = C := by
  let e := Fintype.equivFin (d × d)
  let M := (Matrix.vandermonde (spectralNode eigenvalues ∘ e.symm))ᵀ
  have hM : IsUnit M := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr
      (hDistinct.comp e.symm.injective))
  have hSystem (X : Matrix d d ℂ) (k : Fin (Fintype.card (d × d))) :
      M.mulVec (coefficient S L X ∘ e.symm) k = reducedTrace V X (k : ℕ) := by
    rw [reducedTrace_spectral _ _ _ _ _ hV hSL, Matrix.mulVec, dotProduct]
    apply Fintype.sum_equiv e.symm
    intro j
    rfl
  have hCoeffs : coefficient S L B ∘ e.symm = coefficient S L C ∘ e.symm := by
    apply Matrix.mulVec_injective_of_isUnit hM
    funext k
    exact (hSystem B k).trans ((hData k k.isLt).trans (hSystem C k).symm)
  have hBlocks : L * B * Lᴴ = L * C * Lᴴ := by
    ext i j
    have h := congrFun hCoeffs (e (i, j))
    simp only [Function.comp_apply, Equiv.symm_apply_apply, coefficient] at h
    exact mul_left_cancel₀ (right_ne_zero_of_mul (hNonzero (i, j))) h
  have hstar : Lᴴ * Sᴴ = 1 := by simpa using congrArg Matrix.conjTranspose hSL
  have hReconstruct (X : Matrix d d ℂ) : S * (L * X * Lᴴ) * Sᴴ = X := by
    calc
      _ = (S * L) * X * (Lᴴ * Sᴴ) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hSL, hstar, Matrix.one_mul, Matrix.mul_one]
  exact (hReconstruct B).symm.trans ((congrArg (fun X => S * X * Sᴴ) hBlocks).trans (hReconstruct C))

end QatlibQuantumMeasurement.Papers.EdgeBlock08
