module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import QatlibQuantumMeasurement.Papers.PauliEvol16.Generator

/-! # The one-observable Krylov determinant of arXiv:1601.02002v1 -/

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.PauliEvol16

open scoped Matrix

/-- The actual conjugation generator is self-dual for the trace pairing of Eq. (9). -/
theorem generator_trace_dual (γ : ℝ) (a : Fin 3 → ℝ) (Q X : Qubit) :
    (Q * generator γ a X).trace = (generator γ a Q * X).trace := by
  simp only [generator, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.sub_apply,
    LinearMap.id_apply, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, Matrix.mul_sum,
    Matrix.sum_mul, Matrix.trace_sum, Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  congr 2
  let P := pauli i.succ
  change (Q * (P * X * P)).trace = (P * Q * P * X).trace
  rw [← Matrix.mul_assoc Q, ← Matrix.mul_assoc Q, Matrix.trace_mul_comm _ P]
  simp only [Matrix.mul_assoc]

/-- The canonical four-real-parameter Hermitian observable in Eq. (23). -/
def observable (A B C D : ℝ) : Qubit :=
  !![(A : ℂ), (C : ℂ) + Complex.I * (D : ℂ);
     (C : ℂ) - Complex.I * (D : ℂ), (B : ℂ)]

/-- The source's canonical observable is Hermitian for any real parameters. -/
theorem observable_hermitian (A B C D : ℝ) : (observable A B C D).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [observable, Matrix.conjTranspose_apply, sub_eq_add_neg]

/-- Eq. (25) after the exact Pauli coordinate change, with columns `I, Q, LQ, L²Q`. -/
noncomputable def krylovMatrix (γ : ℝ) (a : Fin 3 → ℝ) (Q : Qubit) : Matrix (Fin 4) (Fin 4) ℂ :=
  fun i j => ![coordinates 1 i, coordinates Q i, coordinates (generator γ a Q) i,
    coordinates (generator γ a (generator γ a Q)) i] j

/-- The Krylov determinant factors into the three actual Pauli coefficients of `Q` and
all three differences between its nonstationary generator rates. -/
theorem krylov_det (γ : ℝ) (a : Fin 3 → ℝ) (Q : Qubit) :
    (krylovMatrix γ a Q).det = coordinates Q 1 * coordinates Q 2 * coordinates Q 3 *
      ((rate γ a 2 : ℂ) - (rate γ a 1 : ℂ)) *
      ((rate γ a 3 : ℂ) - (rate γ a 1 : ℂ)) *
      ((rate γ a 3 : ℂ) - (rate γ a 2 : ℂ)) := by
  have hc (i : Fin 4) : krylovMatrix γ a Q i 0 = if i = 0 then 1 else 0 :=
    coordinates_pauli 0 i
  rw [Matrix.det_succ_column_zero]
  simp only [hc]
  simp [Fin.zero_succAbove, Matrix.det_fin_three,
    Matrix.submatrix_apply, krylovMatrix, coordinates_generator]
  ring

/-- Under distinct generator rates, Eq. (26) is exactly the nonzero determinant condition
for the canonical observable of Eq. (23). -/
theorem krylov_det_ne_zero_iff {γ : ℝ} {a : Fin 3 → ℝ}
    (hd : Function.Injective (rate γ a)) (A B C D : ℝ) :
    (krylovMatrix γ a (observable A B C D)).det ≠ 0 ↔ A ≠ B ∧ C ≠ 0 ∧ D ≠ 0 := by
  have h21 : (rate γ a 2 : ℂ) - (rate γ a 1 : ℂ) ≠ 0 :=
    sub_ne_zero.mpr fun h => (by decide : (2 : Fin 4) ≠ 1) (hd (Complex.ofReal_injective h))
  have h31 : (rate γ a 3 : ℂ) - (rate γ a 1 : ℂ) ≠ 0 :=
    sub_ne_zero.mpr fun h => (by decide : (3 : Fin 4) ≠ 1) (hd (Complex.ofReal_injective h))
  have h32 : (rate γ a 3 : ℂ) - (rate γ a 2 : ℂ) ≠ 0 :=
    sub_ne_zero.mpr fun h => (by decide : (3 : Fin 4) ≠ 2) (hd (Complex.ofReal_injective h))
  have hx : coordinates (observable A B C D) 1 = (C : ℂ) := by
    simp [coordinates, observable]
  have hy : coordinates (observable A B C D) 2 = -(D : ℂ) := by
    simp [coordinates, observable]
    ring_nf
    simp [Complex.I_sq]
  have hz : coordinates (observable A B C D) 3 = ((A : ℂ) - (B : ℂ)) / 2 := rfl
  rw [krylov_det, hx, hy, hz]
  simp [sub_ne_zero, h21, h31, h32, and_comm]

end QatlibQuantumMeasurement.Papers.PauliEvol16
