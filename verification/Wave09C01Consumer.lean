module

import QatlibQuantumMeasurement.Concepts.RelativeEntropy
import QatlibQuantumMeasurement.Papers.BlochWigner11.BlochSphereWigner
import QatlibQuantumMeasurement.Papers.EntAssistQST11.EntanglementAssisted
import QatlibQuantumMeasurement.Papers.FilterConf12.FilterConfidence
import QatlibQuantumMeasurement.Papers.MaxEntVar13.MaxEntVariational
import QatlibQuantumMeasurement.Papers.MeraLearn12.MERALearning
import QatlibQuantumMeasurement.Papers.MinRelEnt13.MinimumRelativeEntropy
import QatlibQuantumMeasurement.Papers.ObsWeakQST10.ObserverWeakQST
import QatlibQuantumMeasurement.Papers.OptConstQST13.ConstrainedOptQST
import QatlibQuantumMeasurement.Papers.OscMarkov11.OscillatorMarkov
import QatlibQuantumMeasurement.Papers.OscNetQST11.OscillatorNetworkQST
import QatlibQuantumMeasurement.Papers.PhotonEffQST13.PhotonDetectionEff
import QatlibQuantumMeasurement.Papers.QuantSmooth07.QuantumSmoothing
import QatlibQuantumMeasurement.Papers.SDistRecon09.SDistReconstruction
import QatlibQuantumMeasurement.Papers.SelfTelep07.SelfTeleportation
import QatlibQuantumMeasurement.Papers.SeqConj12.SequentialConjugate
import QatlibQuantumMeasurement.Papers.SingleShotQST14.SingleShotContinuous
import QatlibQuantumMeasurement.Papers.SuccessiveQST12.SuccessiveMeasurements
import QatlibQuantumMeasurement.Papers.TasksPrem13.TasksAndPremises
import QatlibQuantumMeasurement.Papers.TelepBench10.TeleportationBenchmark
import QatlibQuantumMeasurement.Papers.TomoPicture10.TomographicPicture
import QatlibQuantumMeasurement.Papers.TwoModeGauss08.TwoModeGaussian
import QatlibQuantumMeasurement.Papers.VarQST10.VariationalQST
import QatlibQuantumMeasurement.Papers.WeakMeasQST12.WeakMeasurementQST
import QatlibQuantumMeasurement.Papers.Wigner2Qubit08.WignerTwoQubit

/-!
Ordinary downstream consumer exercising `Concepts.RelativeEntropy` and all 24 Wave 9
C01 paper modules (staging waves 10, 11, and 12), including 3-paper cross-wave reuse.
-/

-- Shared Concept: Concepts.RelativeEntropy
private example {q p : Fin 2 → ℝ} (hq : ∀ i, 0 ≤ q i) (hp : ∀ i, 0 < p i)
    (hsum : ∑ i, q i = ∑ i, p i) :
    0 ≤ QatlibQuantumMeasurement.Concepts.RelativeEntropy.relEntropy q p :=
  QatlibQuantumMeasurement.Concepts.RelativeEntropy.relEntropy_nonneg hq hp hsum

-- Reuse 1: VarQST10 via Concepts.RelativeEntropy
private example {q p : Fin 2 → ℝ} (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1)
    (hp0 : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1) :
    0 ≤ QatlibQuantumMeasurement.Papers.VarQST10.relativeEntropy q p :=
  QatlibQuantumMeasurement.Papers.VarQST10.gibbs_inequality hq0 hq1 hp0 hp1

-- Reuse 2: MinRelEnt13 via Concepts.RelativeEntropy
private example (rho tau : Fin 2 → ℝ) (hr : ∀ i, 0 < rho i) (ht : ∀ i, 0 < tau i)
    (hs : ∑ i, rho i = ∑ i, tau i) :
    0 ≤ QatlibQuantumMeasurement.Papers.MinRelEnt13.relEnt rho tau :=
  QatlibQuantumMeasurement.Papers.MinRelEnt13.relEnt_nonneg rho tau hr ht hs

-- Reuse 3: MaxEntVar13 via Concepts.RelativeEntropy
private example (p q : Fin 2 → ℝ) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hp1 : ∑ i, p i = 1) (hq1 : ∑ i, q i = 1) :
    ∑ i, p i * Real.log (q i) ≤ ∑ i, p i * Real.log (p i) :=
  QatlibQuantumMeasurement.Papers.MaxEntVar13.gibbs_inequality p q hp hq hp1 hq1

#check @QatlibQuantumMeasurement.Papers.SelfTelep07.maxSchmidt_nonneg
#check @QatlibQuantumMeasurement.Papers.QuantSmooth07.EffectFamily.weight_le_one
#check @QatlibQuantumMeasurement.Papers.TwoModeGauss08.star_re
#check @QatlibQuantumMeasurement.Papers.VarQST10.partitionFunction_pos
#check @QatlibQuantumMeasurement.Papers.TomoPicture10.sympForm_skew
#check @QatlibQuantumMeasurement.Papers.EntAssistQST11.BlochMatrix.trace_ofBloch
#check @QatlibQuantumMeasurement.Papers.MeraLearn12.triProduct_nonneg
#check @QatlibQuantumMeasurement.Papers.SuccessiveQST12.rankOne_conjTranspose
#check @QatlibQuantumMeasurement.Papers.Wigner2Qubit08.pauli_trace_orthogonality
#check @QatlibQuantumMeasurement.Papers.SDistRecon09.sOrderKernel_zero
#check @QatlibQuantumMeasurement.Papers.TelepBench10.thermalWeight_nonneg
#check @QatlibQuantumMeasurement.Papers.BlochWigner11.wignerFun_add
#check @QatlibQuantumMeasurement.Papers.SeqConj12.readoutChar_zero
#check @QatlibQuantumMeasurement.Papers.FilterConf12.confidence_nonneg
#check @QatlibQuantumMeasurement.Papers.WeakMeasQST12.pointerPositionShift_eq
#check @QatlibQuantumMeasurement.Papers.MinRelEnt13.relEnt_self
#check @QatlibQuantumMeasurement.Papers.ObsWeakQST10.neg_I_mul_I
#check @QatlibQuantumMeasurement.Papers.OscMarkov11.xiHarmonic_re
#check @QatlibQuantumMeasurement.Papers.OscNetQST11.weylPhase_zero
#check @QatlibQuantumMeasurement.Papers.MaxEntVar13.DensityMatrix.IsState.trace_eq_one
#check @QatlibQuantumMeasurement.Papers.TasksPrem13.rankTotal_eq_rankPlus_add_rankMinus
#check @QatlibQuantumMeasurement.Papers.PhotonEffQST13.binKernel_nonneg
#check @QatlibQuantumMeasurement.Papers.OptConstQST13.ewv_eq_dot
#check @QatlibQuantumMeasurement.Papers.SingleShotQST14.measurementRecord_zero_noise
