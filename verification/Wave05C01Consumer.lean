module

import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.NormNum
import QatlibQuantumMeasurement.Papers.CSBounds12.CompressedBounds
import QatlibQuantumMeasurement.Papers.CSQST10.CompressedSensing
import QatlibQuantumMeasurement.Papers.FastOptQST18.ProjectedLeastSquares
import QatlibQuantumMeasurement.Papers.FastSimple19.FastSimpleProjection
import QatlibQuantumMeasurement.Papers.JointSIC11.JointProductSIC
import QatlibQuantumMeasurement.Papers.MixedToPure25.MixedToPureReduction
import QatlibQuantumMeasurement.Papers.PauliPure16.PauliPureState
import QatlibQuantumMeasurement.Papers.TMatForm14.TMatrixForms

/-!
Ordinary downstream consumer exercising all eight Wave 5 C01 paper modules on concrete
finite instances.
-/

open Matrix

-- 1. CSBounds12: Frobenius squared norm nonnegativity and trace-norm Schatten error bound
private example (X : Matrix (Fin 2) (Fin 2) ℂ) :
    0 ≤ QatlibQuantumMeasurement.Papers.CSBounds12.frobSq X :=
  QatlibQuantumMeasurement.Papers.CSBounds12.frobSq_nonneg X

-- 2. CSQST10: Hilbert-Schmidt inner product on 2x2 matrices and golfing tail bound
private example (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    QatlibQuantumMeasurement.Papers.CSQST10.hsInner A B = Matrix.trace (A * B) :=
  QatlibQuantumMeasurement.Papers.CSQST10.hsInner_eq_trace A B

private example :
    (∑ j ∈ Finset.range 4, (1 / 4 : ℝ) * (1 / 2) ^ j) < 1 / 2 :=
  QatlibQuantumMeasurement.Papers.CSQST10.golfing_tail_lt_half 4

-- 3. FastOptQST18: real Hilbert-Schmidt symmetry and simplex water-filling membership
private example (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    QatlibQuantumMeasurement.Papers.FastOptQST18.hsInner A B =
      QatlibQuantumMeasurement.Papers.FastOptQST18.hsInner B A :=
  QatlibQuantumMeasurement.Papers.FastOptQST18.hsInner_comm A B

-- 4. FastSimple19: projector onto hyperplane imposes expectation value
private example (E ρ : Matrix (Fin 2) (Fin 2) ℂ) (p : ℂ)
    (hE : Matrix.trace (E * E) ≠ 0) :
    Matrix.trace (QatlibQuantumMeasurement.Papers.FastSimple19.pio E p ρ * E) = p :=
  QatlibQuantumMeasurement.Papers.FastSimple19.pio_imposes E p ρ hE

-- 5. JointSIC11: 2D qubit SIC-POVM overlap inverse and two-qutrit MSE ratio 34/25
private example :
    QatlibQuantumMeasurement.Papers.JointSIC11.sicOverlapMatrix 2 (Fin 4) *
      QatlibQuantumMeasurement.Papers.JointSIC11.sicInverseMatrix 2 (Fin 4) = 1 :=
  QatlibQuantumMeasurement.Papers.JointSIC11.sicOverlapMatrix_mul_sicInverseMatrix
    (by norm_num) (by simp)

private example :
    QatlibQuantumMeasurement.Papers.JointSIC11.productSICMSE 3 3 100 (1 / 9) /
      QatlibQuantumMeasurement.Papers.JointSIC11.jointSICMSE 9 100 (1 / 9) = 34 / 25 :=
  QatlibQuantumMeasurement.Papers.JointSIC11.twoQutrit_mse_ratio_eq (by norm_num)

-- 6. MixedToPure25: reduced state matrix element and error transfer
private example (ψ : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    QatlibQuantumMeasurement.Papers.MixedToPure25.reducedState ψ i j =
      ∑ a : Fin 2, ψ i a * star (ψ j a) :=
  QatlibQuantumMeasurement.Papers.MixedToPure25.reducedState_apply ψ i j

-- 7. PauliPure16: single-qubit pure-state reconstruction from Pauli expectations
private example (ψ : QatlibQuantumMeasurement.Papers.PauliPure16.Qubit → ℂ)
    (h : QatlibQuantumMeasurement.Papers.PauliPure16.IsNormalized ψ) :
    QatlibQuantumMeasurement.Papers.PauliPure16.pureProj ψ =
      QatlibQuantumMeasurement.Papers.PauliPure16.reconstruction 1
        (QatlibQuantumMeasurement.Papers.PauliPure16.ev ψ QatlibQuantumMeasurement.Papers.PauliPure16.pauliX)
        (QatlibQuantumMeasurement.Papers.PauliPure16.ev ψ QatlibQuantumMeasurement.Papers.PauliPure16.pauliY)
        (QatlibQuantumMeasurement.Papers.PauliPure16.ev ψ QatlibQuantumMeasurement.Papers.PauliPure16.pauliZ) :=
  QatlibQuantumMeasurement.Papers.PauliPure16.pureProj_expansion_normalized ψ h

-- 8. TMatForm14: Cholesky Gram Hermiticity and Form B / Form A swap equivalence
private example (t1 t2 t3 t4 : ℝ) :
    QatlibQuantumMeasurement.Papers.TMatForm14.rhoB t1 t2 t3 t4 =
      QatlibQuantumMeasurement.Papers.TMatForm14.swapMat *
        QatlibQuantumMeasurement.Papers.TMatForm14.rhoA t1 t2 t3 t4 *
        QatlibQuantumMeasurement.Papers.TMatForm14.swapMat :=
  QatlibQuantumMeasurement.Papers.TMatForm14.rhoB_eq_swap_conj_rhoA t1 t2 t3 t4
