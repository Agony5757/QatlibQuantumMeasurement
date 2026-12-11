module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Algebra.Module.NatInt
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.YoshidaSIC22

open Matrix

variable {d n : ℕ}

/-- **Trace of a COB element** (source: Definition 1 and the paragraph following it).

Let `A : Fin n → Matrix (Fin d) (Fin d) ℂ` satisfy `∑ i, A i = 1` and the exact trace
pairing `Tr (A i * A j) = (d : ℂ)⁻¹` for `i = j` and `0` otherwise. Then
`Tr (A i) = (d : ℂ)⁻¹` for every `i`.

The proof is the source's one-line argument
`Tr (A i) = Tr (A i * ∑ j, A j) = ∑ j, Tr (A i * A j) = 1 / d`.
The source has `n = d ^ 2`, but this direction does not use the cardinality. -/
theorem trace_eq_inv_of_sum_eq_one_and_trace_pairing
    (A : Fin n → Matrix (Fin d) (Fin d) ℂ)
    (hcomplete : ∑ i, A i = 1)
    (hpair : ∀ i j, Matrix.trace (A i * A j) = if i = j then (d : ℂ)⁻¹ else 0) :
    ∀ i, Matrix.trace (A i) = (d : ℂ)⁻¹ := by
  intro i
  calc
    Matrix.trace (A i) = Matrix.trace (A i * (∑ j, A j)) := by
      rw [hcomplete, mul_one]
    _ = Matrix.trace (∑ j, A i * A j) := by
      rw [Matrix.mul_sum]
    _ = ∑ j, Matrix.trace (A i * A j) := by
      rw [Matrix.trace_sum]
    _ = ∑ j, (if i = j then (d : ℂ)⁻¹ else 0) := by
      exact Finset.sum_congr rfl (fun j _ => hpair i j)
    _ = (d : ℂ)⁻¹ := by
      rw [Finset.sum_ite_eq]
      simp

/-- **Completeness of the interpolation (10)** (source: eq. (10), lines 191-195).

For `d > 0`, `lambda : ℂ`, and `A : Fin (d * d) → Matrix (Fin d) (Fin d) ℂ` with
`∑ i, A i = 1`, the interpolated family
`G i = lambda • A i + (1 - lambda) • (d ^ 2 : ℂ)⁻¹ • 1` sums to `1`.

Only the completeness half of the source's GSIC statement is proved here. Positivity of
`G i` and the relation between `lambda` and `lambda*` are outside this file. -/
theorem sum_interp_eq_one
    (hd : 0 < d) (lambda : ℂ)
    (A : Fin (d * d) → Matrix (Fin d) (Fin d) ℂ)
    (hcomplete : ∑ i, A i = 1) :
    ∑ i, (lambda • A i +
        (1 - lambda) • (((d : ℂ) ^ 2)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ))) = 1 := by
  have hd' : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hd)
  have hd2 : ((d : ℂ) ^ 2) ≠ 0 := by
    rw [pow_two]
    exact mul_ne_zero hd' hd'
  have hcard : ((d * d : ℕ) : ℂ) = (d : ℂ) ^ 2 := by
    push_cast
    ring
  have hconst : ∀ x : Matrix (Fin d) (Fin d) ℂ, (d * d : ℕ) • x = ((d : ℂ) ^ 2) • x := by
    intro x
    rw [← Nat.cast_smul_eq_nsmul ℂ, hcard]
  have hscalar : ((d : ℂ) ^ 2) * ((1 - lambda) * (((d : ℂ) ^ 2)⁻¹)) = 1 - lambda := by
    rw [mul_comm ((d : ℂ) ^ 2) ((1 - lambda) * (((d : ℂ) ^ 2)⁻¹)), mul_assoc,
      inv_mul_cancel₀ hd2, mul_one]
  calc
    ∑ i, (lambda • A i +
        (1 - lambda) • (((d : ℂ) ^ 2)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ)))
        = ∑ i, lambda • A i +
            ∑ i, (1 - lambda) • (((d : ℂ) ^ 2)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ)) := by
          rw [Finset.sum_add_distrib]
    _ = lambda • (∑ i, A i) +
          (d * d : ℕ) •
            ((1 - lambda) • (((d : ℂ) ^ 2)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ))) := by
          rw [← Finset.smul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    _ = lambda • 1 +
          ((d : ℂ) ^ 2) •
            ((1 - lambda) • (((d : ℂ) ^ 2)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ))) := by
          rw [hcomplete, hconst]
    _ = lambda • 1 + (1 - lambda) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
          congr 1
          rw [← mul_smul, ← mul_smul, mul_assoc, hscalar]
    _ = 1 := by
          rw [← add_smul, show lambda + (1 - lambda) = 1 by ring, one_smul]

end QatlibQuantumMeasurement.Papers.YoshidaSIC22
