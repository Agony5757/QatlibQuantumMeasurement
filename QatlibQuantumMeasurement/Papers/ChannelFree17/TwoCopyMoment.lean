module

public import QatlibQuantumMeasurement.Papers.ChannelFree17.QubitFidelity
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.ChannelFree17

open Matrix
open scoped Matrix BigOperators Kronecker

variable {J : Type*} [Fintype J]

/-- The actual two-copy CSS moment of Eq. (4) for qubit guesses. -/
noncomputable def twoCopyMoment (w : J → ℝ) (v : J → Fin 3 → ℝ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ∑ j, (w j : ℂ) • (qubit (v j) ⊗ₖ qubit (v j))

/-- The swap on two qubits in the computational basis. -/
def swapTwo : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun i j => if i = j.swap then 1 else 0

/-- The two-copy symmetric projector divided by its dimension three,
from Eq. (4) when d = 2 and M = 2. -/
noncomputable def symmetricTwoMoment : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (1 / 6 : ℂ) • (1 + swapTwo)

private def pauliTerm (a : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  ![1, RehacekMin04.pauliX, RehacekMin04.pauliY, RehacekMin04.pauliZ] a

private def coordinate (x : Fin 3 → ℝ) (a : Fin 4) : ℂ :=
  ![1, (x 0 : ℂ), (x 1 : ℂ), (x 2 : ℂ)] a

private theorem qubit_sum (x : Fin 3 → ℝ) :
    qubit x = (1 / 2 : ℂ) • ∑ a, coordinate x a • pauliTerm a := by
  simp [qubit, RehacekMin04.rho, RehacekMin04.blochOp, coordinate, pauliTerm, Fin.sum_univ_four]

private def coefficientMatrix (w : J → ℝ) (v : J → Fin 3 → ℝ) (a b : Fin 4) : ℂ :=
  ∑ j, (w j : ℂ) * coordinate (v j) a * coordinate (v j) b

private theorem coefficients_css (w : J → ℝ) (v : J → Fin 3 → ℝ)
    (hw : ∑ r, w r = 1) (hMean : ∀ i, meanCoordinate w v i = 0)
    (hSecond : ∀ i k, secondCoordinate w v i k = if i = k then 1 / 3 else 0) :
    ∀ a b, coefficientMatrix w v a b = if a = b then if a = 0 then 1 else 1 / 3 else 0 := by
  intro a b
  have hOne : (∑ j, (w j : ℂ)) = 1 := by rw [← Complex.ofReal_sum, hw]; norm_num
  have hMean' (i : Fin 3) : ∑ j, (w j : ℂ) * (v j i : ℂ) = 0 := by
    simp_rw [← Complex.ofReal_mul]
    rw [← Complex.ofReal_sum, ← meanCoordinate, hMean, Complex.ofReal_zero]
  have hSecond' (i k : Fin 3) :
      ∑ j, (w j : ℂ) * (v j i : ℂ) * (v j k : ℂ) = if i = k then 1 / 3 else 0 := by
    simp_rw [← Complex.ofReal_mul]
    rw [← Complex.ofReal_sum, ← secondCoordinate, hSecond]
    by_cases h : i = k <;> simp [h]
  fin_cases a <;> fin_cases b <;>
    norm_num [coefficientMatrix, coordinate, hOne, hMean', hSecond']

private theorem expand_entries (w : J → ℝ) (v : J → Fin 3 → ℝ) (g h : Fin 4 → ℂ) :
    (∑ j, (w j : ℂ) * (∑ a, coordinate (v j) a * g a) *
      (∑ b, coordinate (v j) b * h b)) =
      ∑ a, ∑ b, coefficientMatrix w v a b * g a * h b := by
  calc
    _ = ∑ j, ∑ a, ∑ b, (w j : ℂ) * coordinate (v j) a * g a *
        (coordinate (v j) b * h b) := by
      apply Finset.sum_congr rfl
      intro j _
      have hLeft : (w j : ℂ) * (∑ a, coordinate (v j) a * g a) =
          ∑ a, (w j : ℂ) * (coordinate (v j) a * g a) := Finset.mul_sum _ _ _
      rw [hLeft, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      ring
    _ = ∑ a, ∑ j, ∑ b, (w j : ℂ) * coordinate (v j) a * g a *
        (coordinate (v j) b * h b) := Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ j, (w j : ℂ) * coordinate (v j) a * g a *
        (coordinate (v j) b * h b) := by
      exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      simp only [coefficientMatrix, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring

private theorem moment_entry (w : J → ℝ) (v : J → Fin 3 → ℝ) (i j : Fin 2 × Fin 2) :
    twoCopyMoment w v i j =
      (1 / 4 : ℂ) *
        ∑ a, ∑ b, coefficientMatrix w v a b * pauliTerm a i.1 j.1 * pauliTerm b i.2 j.2 := by
  simp only [twoCopyMoment, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  change (∑ r, (w r : ℂ) * (qubit (v r) i.1 j.1 * qubit (v r) i.2 j.2)) = _
  simp only [qubit_sum, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  calc
    _ = (1 / 4 : ℂ) * ∑ r, (w r : ℂ) *
        (∑ a, coordinate (v r) a * pauliTerm a i.1 j.1) *
        (∑ b, coordinate (v r) b * pauliTerm b i.2 j.2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      ring
    _ = _ := by rw [expand_entries]

/-- In the source's one-input-qubit product-guess setting, the actual
two-copy moment is forced to be the normalized symmetric projector. -/
theorem universal_qubit_css (w : J → ℝ) (v : J → Fin 3 → ℝ)
    (hw : ∑ r, w r = 1)
    (hUniversal : ∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → fidelity w v x = 2 / 3) :
    twoCopyMoment w v = symmetricTwoMoment := by
  obtain ⟨hMean, hSecond⟩ := universal_qubit_moments w v hw hUniversal
  ext i j
  rw [moment_entry]
  simp_rw [coefficients_css w v hw hMean hSecond]
  obtain ⟨i₁, i₂⟩ := i
  obtain ⟨j₁, j₂⟩ := j
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    norm_num [Fin.sum_univ_four, pauliTerm, symmetricTwoMoment, swapTwo, Matrix.one_apply,
      RehacekMin04.pauliX, RehacekMin04.pauliY, RehacekMin04.pauliZ]
  all_goals
    rw [mul_assoc (1 / 3 : ℂ) Complex.I Complex.I, Complex.I_mul_I]
    norm_num

end QatlibQuantumMeasurement.Papers.ChannelFree17
