module

public import QatlibQuantumMeasurement.Papers.MpoTomog24.MeasurementIsometry
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Data.Nat.Factorial.BigOperators

/-! Tensor moment identities with permutation contractions. -/

public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.MpoTomog24

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]

/-- Tensor product of matrices on the copies of the measurement space. -/
@[expose] def copyTensor {n : ℕ} (A : Fin n → Matrix I I ℂ) :
    Matrix (Fin n → I) (Fin n → I) ℂ :=
  fun x y => ∏ i, A i (x i) (y i)

/-- Permuting the copies gives a permutation matrix on the tensor index. -/
@[expose] def copyPermutation {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Matrix (Fin n → I) (Fin n → I) ℂ :=
  fun x y => if x = y ∘ σ then 1 else 0

/-- The trace contraction along the directed edges of a copy permutation. -/
@[expose] def permutationTrace {n : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Fin n → Matrix I I ℂ) : ℂ :=
  ∑ x : Fin n → I, ∏ i, A i (x i) (x (σ i))

omit [DecidableEq I] in
/-- Multiplication of tensor products multiplies the corresponding factors. -/
theorem copyTensor_mul {n : ℕ} (A B : Fin n → Matrix I I ℂ) :
    copyTensor A * copyTensor B = copyTensor (fun i => A i * B i) := by
  ext x y
  simp only [Matrix.mul_apply, copyTensor, ← Finset.prod_mul_distrib, Fintype.prod_sum]

omit [DecidableEq I] in
/-- The trace of a tensor product multiplies the individual traces. -/
theorem trace_copyTensor {n : ℕ} (A : Fin n → Matrix I I ℂ) :
    (copyTensor A).trace = ∏ i, (A i).trace := by
  simp only [Matrix.trace, Matrix.diag, copyTensor, Fintype.prod_sum]

/-- A permutation matrix in the tensor trace connects the indicated indices. -/
theorem trace_copyTensor_permutation {n : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Fin n → Matrix I I ℂ) :
    (copyTensor A * copyPermutation σ).trace = permutationTrace σ A := by
  classical
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, copyPermutation, copyTensor,
    permutationTrace, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Function.comp_apply]

/-- The finite spherical design moment identity of the specified order.
The denominator is the ascending factorial of the copy-space dimension. -/
@[expose] def UniformTensorMoments (t : ℕ) (P : J → Matrix I I ℂ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ t →
    (∑ k, copyTensor (fun _ : Fin n => P k)) =
      ((Fintype.card J : ℂ) / ((Fintype.card I).ascFactorial n : ℂ)) •
        ∑ σ : Equiv.Perm (Fin n), copyPermutation σ

/-- Mixed products of Born scores are the sum of the corresponding
permutation contractions of a spherical tensor moment. -/
theorem mixed_born_tensor_moment {n t : ℕ} (h₁ : 1 ≤ n) (ht : n ≤ t)
    (P : J → Matrix I I ℂ) (hP : ∀ k, (P k).IsHermitian)
    (hDesign : UniformTensorMoments t P)
    (A : Fin n → Matrix I I ℂ) (hA : ∀ i, (A i).IsHermitian) :
    ((∑ k, ∏ i, born (P k) (A i) : ℝ) : ℂ) =
      ((Fintype.card J : ℂ) / ((Fintype.card I).ascFactorial n : ℂ)) *
        ∑ σ : Equiv.Perm (Fin n), permutationTrace σ A := by
  push_cast
  simp_rw [born_complex_eq_trace _ _ (hP _) (hA _), ← trace_copyTensor, ← copyTensor_mul,
    Matrix.trace_mul_comm (copyTensor (fun _ => _)) (copyTensor A)]
  rw [← Matrix.trace_sum, ← Finset.mul_sum, hDesign n h₁ ht, Matrix.mul_smul,
    Matrix.trace_smul, Finset.mul_sum, Matrix.trace_sum, smul_eq_mul]
  simp_rw [trace_copyTensor_permutation]

end QatlibQuantumMeasurement.Papers.MpoTomog24
