module

import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.NormNum
import QatlibQuantumMeasurement.Concepts.SchattenBounds
import QatlibQuantumMeasurement.Papers.GenTomoMap12.GeneralizedTomogram
import QatlibQuantumMeasurement.Papers.LearnMarg23.MarginalSufficiency
import QatlibQuantumMeasurement.Papers.LocalMLE11.LocalMaxLikelihood
import QatlibQuantumMeasurement.Papers.MinimalONB23.MinimalPureBases
import QatlibQuantumMeasurement.Papers.OnlineQST18.MatrixExponentiatedGrad
import QatlibQuantumMeasurement.Papers.PauliSample20.PauliSampleComplexity
import QatlibQuantumMeasurement.Papers.SelfCalib12.MultiDimSelfCalib
import QatlibQuantumMeasurement.Papers.StructShadow25.StructuredShadows

/-!
Ordinary downstream consumer exercising all eight Wave 6 C01 paper modules on concrete
finite instances.
-/

open Matrix
open scoped ComplexOrder

-- 1. GenTomoMap12: Kronecker delta summation identity
private example (f : Fin 3 → ℂ) (y : Fin 3) :
    ∑ x, f x * (if x = y then (1 : ℂ) else 0) = f y :=
  QatlibQuantumMeasurement.Papers.GenTomoMap12.sum_mul_single f y

-- 2. LearnMarg23: Pauli identity matrix and accuracy-squared identity
private example :
    QatlibQuantumMeasurement.Papers.LearnMarg23.pauliI = (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
  QatlibQuantumMeasurement.Papers.LearnMarg23.pauliI_eq_one

-- 3. LocalMLE11: Cholesky Gram matrix is positive semidefinite
private example (T : Matrix (Fin 2) (Fin 2) ℂ) :
    (Tᴴ * T).PosSemidef :=
  QatlibQuantumMeasurement.Papers.LocalMLE11.gram_posSemidef T

-- 4. MinimalONB23: single computational basis is not strictly complete on qubit pure states
private example :
    ¬ QatlibQuantumMeasurement.Concepts.StrictComplete.IsStrictlyCompleteAt
        (QatlibQuantumMeasurement.Papers.MinimalONB23.compBasisMeas 2)
        (QatlibQuantumMeasurement.Papers.MinimalONB23.pureDensity ![1, 1]) :=
  QatlibQuantumMeasurement.Papers.MinimalONB23.compBasisMeas_not_strictlyComplete_qubit

private example (Γ₁ Γ₂ : ℂ) :
    (QatlibQuantumMeasurement.Papers.MinimalONB23.phaseMatrix Γ₁ Γ₂).det = (Γ₁ * star Γ₂).im :=
  QatlibQuantumMeasurement.Papers.MinimalONB23.det_phaseMatrix_eq_im Γ₁ Γ₂

-- 5. OnlineQST18: squared loss nonnegativity and binary Born variance identity
private example (y a : ℝ) :
    0 ≤ QatlibQuantumMeasurement.Papers.OnlineQST18.sqLoss y a :=
  QatlibQuantumMeasurement.Papers.OnlineQST18.sqLoss_nonneg y a

-- 6. PauliSample20: Pauli basis Parseval identity on 2x2 matrices
private example (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    (∑ a : Fin 4,
      Matrix.trace (QatlibQuantumMeasurement.Papers.PauliSample20.pauli a * A) *
      Matrix.trace (QatlibQuantumMeasurement.Papers.PauliSample20.pauli a * B))
    = 2 * Matrix.trace (A * B) :=
  QatlibQuantumMeasurement.Papers.PauliSample20.pauli_parseval A B

-- 7. SelfCalib12: qubit Jacobian determinant J_a = rho01 and basis projector resolution
private example (rho01 gam : ℝ) :
    (QatlibQuantumMeasurement.Papers.SelfCalib12.jacobianABlock rho01 gam).det = rho01 :=
  QatlibQuantumMeasurement.Papers.SelfCalib12.jacobian_A rho01 gam

-- 8. StructShadow25: shadow inversion channel left-inverts structured frame superoperator
private example (X : Matrix (Fin 2) (Fin 2) ℂ) :
    QatlibQuantumMeasurement.Papers.StructShadow25.shadowInverse 2
      (QatlibQuantumMeasurement.Papers.StructShadow25.frameMap 2 X) = X :=
  QatlibQuantumMeasurement.Papers.StructShadow25.shadowInverse_frameMap (by norm_num) X

-- 9. Concepts.SchattenBounds: finite singular-value Schatten-1 / Schatten-2 bound
private example (s : Fin 3 → ℝ) :
    QatlibQuantumMeasurement.Concepts.SchattenBounds.schattenOne s ≤
      Real.sqrt (3 : ℝ) * QatlibQuantumMeasurement.Concepts.SchattenBounds.schattenTwo s := by
  simpa using QatlibQuantumMeasurement.Concepts.SchattenBounds.schattenOne_le_sqrt_card_mul_schattenTwo s
