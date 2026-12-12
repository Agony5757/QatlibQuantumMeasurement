module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

/-!
# Single-qubit reaped tomography

The actual Pauli probabilities of the controlled interaction and the resulting
linear recovery from arXiv:2206.09562v1, Eqs. (4)–(6).
-/

namespace QatlibQuantumMeasurement.Papers.ReapedQST22

open Matrix

/-- Joint pointer Z probabilities for one computational system outcome, with
the initial pointer amplitude and uniform Pauli-basis choice included. -/
public noncomputable def zProbability (a : ℂ) : ℝ :=
  Complex.normSq a / 6

/-- Pointer X basis readout, where the pointer contributes one `√2` and the chosen
Pauli eigenket contributes the other; the basis is selected with probability 1/3. -/
public noncomputable def xProbability (a b : ℂ) : ℝ :=
  Complex.normSq (a + b) / 12

/-- Pointer Y basis readout on the positive phase eigenket. -/
public noncomputable def yProbability (a b : ℂ) : ℝ :=
  Complex.normSq (a - Complex.I * b) / 12

/-- The complex difference of outcome probabilities whose argument is used in Eq. (5). -/
public noncomputable def pointerCoherence (a b : ℂ) : ℂ :=
  (xProbability a b - xProbability a (-b)) +
    Complex.I * (yProbability a b - yProbability a (-b))

/-- Eq. (4) gives the full complex coherence from actual Pauli pointer probabilities. -/
public theorem coherence_eq (a b : ℂ) :
    pointerCoherence a b = star a * b / 3 := by
  apply Complex.ext
  · simp [pointerCoherence, xProbability, yProbability, Complex.normSq_apply,
      Complex.add_re, Complex.sub_re, Complex.mul_re]
    ring
  · simp [pointerCoherence, xProbability, yProbability, Complex.normSq_apply,
      Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.add_im, Complex.sub_im,
      Complex.mul_im]
    ring

/-- Dividing the two readout differences by twice the reference Z probability
recovers the complex coefficient ratio in Eq. (5) whenever the reference is nonzero. -/
public theorem pointer_ratio (a b : ℂ) (ha : a ≠ 0) :
    pointerCoherence a b / (2 * (zProbability a : ℂ)) = b / a := by
  have hnorm : (Complex.normSq a : ℂ) = a * star a := by
    rw [Complex.star_def, Complex.mul_conj]
  have hnorm_ne : (Complex.normSq a : ℂ) ≠ 0 := by
    rw [hnorm]
    exact mul_ne_zero ha (by simpa using ha)
  rw [coherence_eq, zProbability, Complex.ofReal_div]
  norm_num
  rw [hnorm] at hnorm_ne ⊢
  field_simp [ha, hnorm_ne]
  change star a * b * 6 = b * 3 * 2 * star a
  ring

variable {N : ℕ}

/-- Controlled-unitary output gives the two pointer amplitudes `ψ x` and
`(V ψ) x` before the common normalization. -/
public noncomputable def measuredRatio (V : Matrix (Fin (N+1)) (Fin (N+1)) ℂ)
    (ψ : Fin (N+1) → ℂ) (x : Fin (N+1)) : ℂ :=
  pointerCoherence (ψ x) (V.mulVec ψ x) / (2 * (zProbability (ψ x) : ℂ))

/-- The coefficient matrix of Eq. (6) after dividing each row by the
nonzero `√Pₓ,₀`. -/
public noncomputable def ratioMatrix (V : Matrix (Fin (N+1)) (Fin (N+1)) ℂ)
    (ψ : Fin (N+1) → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal (fun x => measuredRatio V ψ x.succ) - V.submatrix Fin.succ Fin.succ

/-- In the actual ideal readout model the true relative amplitudes satisfy
Eq. (6) in the equivalent row-normalized form. -/
public theorem relative_amplitudes_satisfy
    (V : Matrix (Fin (N+1)) (Fin (N+1)) ℂ) (ψ : Fin (N+1) → ℂ)
    (hψ : ∀ x, ψ x ≠ 0) :
    (ratioMatrix V ψ).mulVec (fun y => ψ y.succ / ψ 0) = fun x => V x.succ 0 := by
  funext x
  have hsplit : V.mulVec ψ x.succ =
      V x.succ 0 * ψ 0 + ∑ y : Fin N, V x.succ y.succ * ψ y.succ := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  have hl : measuredRatio V ψ x.succ * ψ x.succ = V.mulVec ψ x.succ := by
    rw [measuredRatio, pointer_ratio _ _ (hψ _), div_mul_cancel₀ _ (hψ _)]
  rw [ratioMatrix, Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec_diagonal]
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, div_eq_mul_inv, ← mul_assoc]
  rw [← Finset.sum_mul, hl, hsplit, ← sub_mul, add_sub_cancel_right]
  field_simp [hψ 0]


/-- An invertible Eq. (6) coefficient matrix uniquely determines the relative
amplitudes, with explicit reconstruction by its actual inverse. -/
public theorem inverse_relative_amplitudes
    (V : Matrix (Fin (N+1)) (Fin (N+1)) ℂ) (ψ : Fin (N+1) → ℂ)
    (hψ : ∀ x, ψ x ≠ 0) (hdet : IsUnit (ratioMatrix V ψ).det) :
    (ratioMatrix V ψ)⁻¹.mulVec (fun x => V x.succ 0) =
      fun y => ψ y.succ / ψ 0 := by
  rw [← relative_amplitudes_satisfy V ψ hψ, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

end QatlibQuantumMeasurement.Papers.ReapedQST22
