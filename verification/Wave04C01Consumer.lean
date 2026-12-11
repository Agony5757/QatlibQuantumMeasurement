module

import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.NormNum
import QatlibQuantumMeasurement.Papers.BayesPost14.DirichletMean
import QatlibQuantumMeasurement.Papers.LocalProj09.LocalProjection
import QatlibQuantumMeasurement.Papers.MultFidel15.RecoveryFidelity
import QatlibQuantumMeasurement.Papers.OverlapTomo21.CoveringPool
import QatlibQuantumMeasurement.Papers.PauliLowRank11.PauliParseval
import QatlibQuantumMeasurement.Papers.RandMeas18.TwoDesignPurity
import QatlibQuantumMeasurement.Papers.SingleApp07.AncillaPOVM
import QatlibQuantumMeasurement.Papers.StrictBound16.StrictKernel

/-!
Ordinary downstream consumer exercising all eight Wave 4 C01 paper modules on concrete
finite instances.
-/

open Matrix
open scoped ComplexOrder

-- 1. BayesPost14: Laplace posterior mean density matrix on Fin 2 with counts (3, 1)
private example :
    QatlibQuantumMeasurement.Papers.BayesPost14.IsDiagDensity
      (QatlibQuantumMeasurement.Papers.BayesPost14.laplaceState (n := ![3, 1])) :=
  QatlibQuantumMeasurement.Papers.BayesPost14.isDiagDensity_laplaceState (by
    simp [QatlibQuantumMeasurement.Papers.BayesPost14.totalCount, Fin.sum_univ_two]
    norm_num)

-- 2. LocalProj09: partial trace over Bob preserves trace on Fin 2 × Fin 2
private example (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    QatlibQuantumMeasurement.Papers.LocalProj09.mtrace
      (QatlibQuantumMeasurement.Papers.LocalProj09.partialTraceB ρ) =
    QatlibQuantumMeasurement.Papers.LocalProj09.mtrace ρ :=
  QatlibQuantumMeasurement.Papers.LocalProj09.trace_partialTraceB ρ

-- 3. MultFidel15: Kronecker trace multiplicativity on 2×2 matrices
private example (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    (QatlibQuantumMeasurement.Papers.MultFidel15.kron M N).trace = M.trace * N.trace :=
  QatlibQuantumMeasurement.Papers.MultFidel15.kron_trace M N

-- 4. OverlapTomo21: string/ring/torus setting counts for k = 2
private example :
    Fintype.card (Fin 2 × (Fin 2 → Fin 3)) = 2 * 3 ^ 2 :=
  QatlibQuantumMeasurement.Papers.OverlapTomo21.ringScheme_settingCount 2

-- 5. PauliLowRank11: Hilbert–Schmidt inner product equals Tr(A† B) on 2×2 matrices
private example (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    QatlibQuantumMeasurement.Papers.PauliLowRank11.hsPair A B =
      QatlibQuantumMeasurement.Papers.PauliLowRank11.mtrace (Aᴴ * B) :=
  QatlibQuantumMeasurement.Papers.PauliLowRank11.hsPair_eq_mtrace A B

-- 6. RandMeas18: purity equals Tr(S (ρ ⊗ ρ)) on 2×2 matrices
private example (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.trace (QatlibQuantumMeasurement.Papers.RandMeas18.swapOp 2 *
      QatlibQuantumMeasurement.Papers.RandMeas18.twoCopy ρ) =
    QatlibQuantumMeasurement.Papers.RandMeas18.purity ρ :=
  QatlibQuantumMeasurement.Papers.RandMeas18.trace_swap_twoCopy ρ

-- 7. SingleApp07: pure ancilla induced POVM element is PSD and satisfies exact Born equivalence
private example (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (α : Fin 2 → ℂ) (v : Fin 2 × Fin 2 → ℂ) :
    (QatlibQuantumMeasurement.Papers.SingleApp07.inducedEffect U
      (QatlibQuantumMeasurement.Papers.SingleApp07.ketBra α) v).PosSemidef :=
  QatlibQuantumMeasurement.Papers.SingleApp07.inducedEffect_pure_posSemidef U α v

private example (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (ρ σ : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 × Fin 2 → ℂ) :
    (QatlibQuantumMeasurement.Papers.SingleApp07.inducedEffect U σ v * ρ).trace =
      (QatlibQuantumMeasurement.Papers.SingleApp07.ketBra v *
        QatlibQuantumMeasurement.Papers.SingleApp07.evolvedJoint U ρ σ).trace :=
  QatlibQuantumMeasurement.Papers.SingleApp07.trace_inducedEffect_mul_eq_joint U ρ σ v

-- 8. StrictBound16: kernel elements of a POVM are traceless (1-outcome identity POVM on Fin 2)
private def trivPOVM : QatlibQuantumMeasurement.Papers.StrictBound16.POVMData (Fin 2) (Fin 1) :=
  ⟨fun _ => 1⟩

private lemma trivPOVM_isPOVM :
    QatlibQuantumMeasurement.Papers.StrictBound16.IsPOVM trivPOVM := by
  refine ⟨fun _ => ⟨Matrix.transpose_one, fun v => ?_⟩, by simp [trivPOVM]⟩
  simp only [trivPOVM, QatlibQuantumMeasurement.Papers.StrictBound16.quad, Matrix.one_mulVec]
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

private example (X : Matrix (Fin 2) (Fin 2) ℝ)
    (hX : QatlibQuantumMeasurement.Papers.StrictBound16.InKernel trivPOVM X) :
    X.trace = 0 :=
  QatlibQuantumMeasurement.Papers.StrictBound16.trace_eq_zero_of_mem_kernel trivPOVM trivPOVM_isPOVM hX
