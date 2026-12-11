module

import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.NormNum
import QatlibQuantumMeasurement.Concepts.SchattenBounds
import QatlibQuantumMeasurement.Papers.AdaptQubit12.AdaptiveQubitDesign
import QatlibQuantumMeasurement.Papers.ContextEnt12.ContextualEntropy
import QatlibQuantumMeasurement.Papers.DeFinettiQST10.FiniteDeFinetti
import QatlibQuantumMeasurement.Papers.EffQST15.EfficientSpectrum
import QatlibQuantumMeasurement.Papers.ErrorProb10.ErrorProbability
import QatlibQuantumMeasurement.Papers.HeraldedQST10.HeraldedMPS
import QatlibQuantumMeasurement.Papers.SampleOpt15.SampleOptimal
import QatlibQuantumMeasurement.Papers.ScalableQST12.ScalableTomography

/-!
Ordinary downstream consumer exercising all eight Wave 7 C01 paper modules on concrete
finite instances, including cross-wave reuse of `Concepts.SchattenBounds`.
-/

-- 1. AdaptQubit12: Born probability normalization and pure-state HS/infidelity coincidence
private example (a s : QatlibQuantumMeasurement.Papers.AdaptQubit12.BlochVec) :
    QatlibQuantumMeasurement.Papers.AdaptQubit12.bornProbPlus a s +
      QatlibQuantumMeasurement.Papers.AdaptQubit12.bornProbMinus a s = 1 :=
  QatlibQuantumMeasurement.Papers.AdaptQubit12.bornProb_sum_eq_one a s

-- 2. ContextEnt12: uniform distribution saturates the MaxEnt contextual entropy bound
private example :
    QatlibQuantumMeasurement.Papers.ContextEnt12.shannonEntropy
      (fun _ : Fin 4 => (1 : ℝ) / (Fintype.card (Fin 4) : ℝ)) =
      Real.log (Fintype.card (Fin 4)) :=
  QatlibQuantumMeasurement.Papers.ContextEnt12.shannonEntropy_uniform

-- 3. DeFinettiQST10: symmetric-subspace Chu-Vandermonde loss weight normalization
private example :
    ∑ s ∈ Finset.range 4,
      QatlibQuantumMeasurement.Papers.DeFinettiQST10.lossWeight 2 5 3 s = 1 :=
  QatlibQuantumMeasurement.Papers.DeFinettiQST10.lossWeight_sum_eq_one 2 5 3 (by norm_num) (by norm_num)

-- 4. EffQST15 (reusing Concepts.SchattenBounds): rank-restricted TV risk bound
private example (e : QatlibQuantumMeasurement.Papers.EffQST15.Spectrum 4)
    (hr : QatlibQuantumMeasurement.Concepts.SchattenBounds.supportRank e ≤ 2)
    (hrisk : QatlibQuantumMeasurement.Papers.EffQST15.l2Sq e ≤ (2 : ℝ) / 100) :
    (QatlibQuantumMeasurement.Papers.EffQST15.tvDist e (fun _ => 0)) ^ 2 ≤
      (2 : ℝ) ^ 2 / (4 * 100) :=
  QatlibQuantumMeasurement.Papers.EffQST15.tv_sq_le_of_supportRank_and_l2_risk e (by norm_num) hr hrisk

-- 5. ErrorProb10: same risk rate does not imply same error-probability rate in 1-qubit QST
private example :
    ∃ (e1 e2 : Fin 3 → ℝ),
      (∀ a, 0 < e1 a) ∧ (∀ a, 0 < e2 a) ∧
      (∀ a, e1 a ≤ e1 0) ∧ (∀ a, e2 a ≤ e2 0) ∧
      QatlibQuantumMeasurement.Papers.ErrorProb10.riskRate e1 =
        QatlibQuantumMeasurement.Papers.ErrorProb10.riskRate e2 ∧
      QatlibQuantumMeasurement.Papers.ErrorProb10.errorProbRate (e1 0) <
        QatlibQuantumMeasurement.Papers.ErrorProb10.errorProbRate (e2 0) :=
  QatlibQuantumMeasurement.Papers.ErrorProb10.same_riskRate_different_errorProbRate

-- 6. HeraldedQST10: MPS parameter scaling bound
private example :
    QatlibQuantumMeasurement.Papers.HeraldedQST10.mps_parameter_count 10 4 ≤ 10 * 2 ^ (2 * 2) :=
  QatlibQuantumMeasurement.Papers.HeraldedQST10.mps_parameter_count_le (by norm_num)

-- 7. SampleOpt15: trace-distance copy complexity positivity
private example :
    0 < QatlibQuantumMeasurement.Papers.SampleOpt15.traceCopies 4 2 (1 / 10) :=
  QatlibQuantumMeasurement.Papers.SampleOpt15.traceCopies_pos 4 2 (1 / 10)
    (by norm_num) (by norm_num) (by norm_num)

-- 8. ScalableQST12: local block data cardinality identity
private example :
    Fintype.card ((Fin (10 - 3 + 1)) × (Fin 3 → Fin (2 ^ 2))) = (10 - 3 + 1) * (2 ^ 2) ^ 3 :=
  QatlibQuantumMeasurement.Papers.ScalableQST12.localData_card 2 10 3
