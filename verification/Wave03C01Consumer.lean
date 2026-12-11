module

import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import QatlibQuantumMeasurement.Concepts.DualFrameTomography
import QatlibQuantumMeasurement.Concepts.StrictComplete
import QatlibQuantumMeasurement.Papers.BoundedRank15.BoundedRank
import QatlibQuantumMeasurement.Papers.FiveBases16.FiveBases
import QatlibQuantumMeasurement.Papers.FourierPurity21.FourierPurity
import QatlibQuantumMeasurement.Papers.GenModelQST18.ProductPOVM
import QatlibQuantumMeasurement.Papers.PartialMUB08.PartialMUB
import QatlibQuantumMeasurement.Papers.PosCompressed15.PosCompressed
import QatlibQuantumMeasurement.Papers.SingleCopy09.SingleCopy
import QatlibQuantumMeasurement.Papers.StabilizerPAC17.StabilizerPAC

/-!
Ordinary downstream consumer exercising the shared `Concepts.StrictComplete` unit
and all eight Wave 3 C01 paper modules on concrete finite instances.
-/

open Matrix
open scoped ComplexOrder

-- 1. Concepts.StrictComplete + PosCompressed15: identity sensing map on 1×1 matrices
private def idMap1 : Matrix (Fin 1) (Fin 1) ℂ →ₗ[ℂ] (Fin 1 → ℂ) where
  toFun A i := A i i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private example :
    QatlibQuantumMeasurement.Concepts.StrictComplete.IsStrictlyCompleteAt idMap1
      (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  rw [QatlibQuantumMeasurement.Concepts.StrictComplete.strictlyCompleteAt_iff_ker_disjoint]
  intro Δ hΔ _
  ext i j
  fin_cases i; fin_cases j
  exact congrFun hΔ 0

private example :
    QatlibQuantumMeasurement.Papers.PosCompressed15.feasibleSet idMap1
      (1 : Matrix (Fin 1) (Fin 1) ℂ) = {(1 : Matrix (Fin 1) (Fin 1) ℂ)} := by
  rw [QatlibQuantumMeasurement.Papers.PosCompressed15.feasibleSet_eq_singleton_iff
    idMap1 1 Matrix.PosSemidef.one]
  ext Δ
  simp only [QatlibQuantumMeasurement.Papers.PosCompressed15.coneKernelDeviations,
    Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hΔne, hΔker, _⟩
  apply hΔne
  ext i j
  fin_cases i; fin_cases j
  exact congrFun hΔker 0

-- 2. BoundedRank15: rank-1 Eq. (23) Schur-complement & 3-point completion on concrete ℂ entries
private example (a b c d : ℂ) (ha : a ≠ 0) (h : a * d = b * c) :
    d = b * c / a :=
  QatlibQuantumMeasurement.Papers.BoundedRank15.eq23_schur_complement_two ha h

-- 3. FiveBases16: pure state density matrix and computational-basis Born rule for |0⟩ on ℂ²
private def ket0 : Fin 2 → ℂ := ![1, 0]

private lemma ket0_unit : QatlibQuantumMeasurement.Papers.FiveBases16.IsUnitVector ket0 := by
  simp [QatlibQuantumMeasurement.Papers.FiveBases16.IsUnitVector,
    QatlibQuantumMeasurement.Papers.FiveBases16.nsq, ket0, Fin.sum_univ_two]

private example :
    QatlibQuantumMeasurement.Papers.FiveBases16.IsDensityMatrix
      (QatlibQuantumMeasurement.Papers.FiveBases16.pureState ket0) :=
  QatlibQuantumMeasurement.Papers.FiveBases16.pureState_isDensityMatrix ket0 ket0_unit

private example (A : Matrix (Fin 2) (Fin 2) ℂ) :
    QatlibQuantumMeasurement.Papers.FiveBases16.qform A
      (QatlibQuantumMeasurement.Papers.FiveBases16.stdBasis (0 : Fin 2)) = (A 0 0).re :=
  QatlibQuantumMeasurement.Papers.FiveBases16.qform_stdBasis A 0

-- 4. FourierPurity21: qubit spin-basis orthogonality and purity sum identity
private example :
    ((QatlibQuantumMeasurement.Papers.FourierPurity21.spinBasisOp 0 1)ᴴ *
      QatlibQuantumMeasurement.Papers.FourierPurity21.spinBasisOp 0 1).trace = 1 := by
  simpa using QatlibQuantumMeasurement.Papers.FourierPurity21.trace_spinBasisOp_orth 0 1 0 1

private example :
    ((1 : Matrix (Fin 2) (Fin 2) ℂ) * (1 : Matrix (Fin 2) (Fin 2) ℂ)).trace =
      ∑ a : Fin 2, ∑ b : Fin 2,
        star ((1 : Matrix (Fin 2) (Fin 2) ℂ) a b) * (1 : Matrix (Fin 2) (Fin 2) ℂ) a b :=
  QatlibQuantumMeasurement.Papers.FourierPurity21.purity_eq_sum_star_mul 1 Matrix.conjTranspose_one

-- 5. GenModelQST18: tetrahedral qubit POVM completeness and overlap inverse
private example :
    (∑ a : Fin 4, QatlibQuantumMeasurement.Papers.GenModelQST18.tetraM a) = 1 :=
  QatlibQuantumMeasurement.Papers.GenModelQST18.tetraPOVM_sum

private example :
    QatlibQuantumMeasurement.Papers.GenModelQST18.IsMatrixInverse
      (QatlibQuantumMeasurement.Papers.GenModelQST18.overlapMatrix
        QatlibQuantumMeasurement.Papers.GenModelQST18.tetraPOVM)
      ((8 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
        (3 / 2 : ℂ) • QatlibQuantumMeasurement.Papers.GenModelQST18.allOnesMatrix 4) :=
  QatlibQuantumMeasurement.Papers.GenModelQST18.tetraPOVM_inverse

-- 6. PartialMUB08: concrete d = 1 trivial group MUB two-particle overlap and normalization
private def mub1 : QatlibQuantumMeasurement.Papers.PartialMUB08.MubData (ZMod 1) :=
  ⟨fun _ _ _ => 1⟩

private lemma mub1_isMUB : QatlibQuantumMeasurement.Papers.PartialMUB08.IsMUB mub1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b c n; simp [mub1]
  · intro b c c'; fin_cases c; fin_cases c'; simp [mub1]; rfl
  · intro b n n'; fin_cases n; fin_cases n'; simp [mub1]; rfl
  · intro b b' hbb; fin_cases b; fin_cases b'; exact (hbb rfl).elim

private example :
    QatlibQuantumMeasurement.Papers.PartialMUB08.hsInner
      (QatlibQuantumMeasurement.Papers.PartialMUB08.twoPart mub1 0 0 0)
      (QatlibQuantumMeasurement.Papers.PartialMUB08.twoPart mub1 0 0 0) = 1 :=
  QatlibQuantumMeasurement.Papers.PartialMUB08.twoPart_normalized mub1_isMUB 0 0 0

-- 7. SingleCopy09: determinant 1 and Cayley–Hamilton identity for reflection-product Umat
private example (c : ℂ) :
    (QatlibQuantumMeasurement.Papers.SingleCopy09.Umat c).det = 1 :=
  QatlibQuantumMeasurement.Papers.SingleCopy09.Umat_det c

private example (c : ℂ) :
    QatlibQuantumMeasurement.Papers.SingleCopy09.Umat c *
        QatlibQuantumMeasurement.Papers.SingleCopy09.Umat c =
      (2 * (2 * (c * QatlibQuantumMeasurement.Papers.SingleCopy09.cconj c) - 1)) •
        QatlibQuantumMeasurement.Papers.SingleCopy09.Umat c - 1 :=
  QatlibQuantumMeasurement.Papers.SingleCopy09.Umat_mul_self c

-- 8. StabilizerPAC17: qubit trace identity and Pauli POVM idempotency on Z
private def pauliZ : QatlibQuantumMeasurement.Papers.StabilizerPAC17.Op 1 :=
  fun i j => if i = j then (if i.val = 0 then 1 else -1) else 0

private lemma pauliZ_sq : pauliZ * pauliZ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliZ, Matrix.mul_apply]

private example :
    QatlibQuantumMeasurement.Papers.StabilizerPAC17.pauliPOVM pauliZ *
      QatlibQuantumMeasurement.Papers.StabilizerPAC17.pauliPOVM pauliZ =
    QatlibQuantumMeasurement.Papers.StabilizerPAC17.pauliPOVM pauliZ :=
  QatlibQuantumMeasurement.Papers.StabilizerPAC17.pauliPOVM_mul_self pauliZ_sq
