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
C01 paper modules (staging waves 10, 11, and 12), including its use in three papers.
-/

open QatlibQuantumMeasurement.Papers
open scoped BigOperators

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

private example (p : ℝ) (h₀ : 0 ≤ p) (h₁ : p ≤ 1) : 1 - p ≤ 1 - p ^ (3 : ℕ) :=
  SelfTelep07.selfTelep_fidelity_decay h₀ h₁ (by decide)

private example (weights prior : Fin 2 → ℝ)
    (h : QuantSmooth07.normalizationConst weights prior ≠ 0) :
    ∑ i, QuantSmooth07.bayesPosterior weights prior i = 1 :=
  QuantSmooth07.bayesPosterior_sum_eq_one weights prior h

private example (p : TwoModeGauss08.CovData) :
    (TwoModeGauss08.Gamma1 p).det =
      (TwoModeGauss08.eta1 p : ℂ) ^ 2 - TwoModeGauss08.absSq (TwoModeGauss08.mu1 p) :=
  TwoModeGauss08.det_Gamma1 p

private example (μ ν : ℝ) :
    TomoPicture10.sympForm μ ν 1 0 = -TomoPicture10.sympForm 1 0 μ ν :=
  TomoPicture10.sympForm_skew μ ν 1 0

private example (v : EntAssistQST11.BlochVec) :
    (EntAssistQST11.BlochMatrix.ofBloch v).rho00 +
      (EntAssistQST11.BlochMatrix.ofBloch v).rho11 = 1 :=
  EntAssistQST11.BlochMatrix.trace_ofBloch v

private example (ε : ℕ → ℝ) (hε : ∀ i, 0 ≤ ε i) :
    MeraLearn12.infidelity ε 4 ≤ ∑ i ∈ Finset.range 4, ε i :=
  MeraLearn12.infidelity_le_sum ε hε 4

private example (ψ : Fin 2 → ℂ) :
    (SuccessiveQST12.rankOne ψ).conjTranspose = SuccessiveQST12.rankOne ψ :=
  SuccessiveQST12.rankOne_conjTranspose ψ

private example :
    Wigner2Qubit08.tr (Wigner2Qubit08.mul (Wigner2Qubit08.pauli true false)
      (Wigner2Qubit08.pauli false true)) = 0 := by
  simpa using Wigner2Qubit08.pauli_trace_orthogonality true false false true

private example (A B : Matrix (Fin 2) (Fin 2) ℂ) (y : Fin 2 → ℂ) (hAB : A * B = 1) :
    A.mulVec (B.mulVec y) = y :=
  SDistRecon09.reconstruction_roundtrip A B y hAB

private example (s : ℝ) (h₀ : 0 ≤ s) (h₁ : s ≤ 1) :
    0 ≤ TelepBench10.thermalWeight s 2 :=
  TelepBench10.thermalWeight_nonneg h₀ h₁ 2

private example (Y : Fin (2 * 1 + 1) → Fin (2 * 1 + 1) → ℝ → ℝ → ℝ)
    (ρ σ : Fin (2 * 1 + 1) → Fin (2 * 1 + 1) → ℝ) (θ φ : ℝ) :
    BlochWigner11.wignerFun (j := 1) Y (fun k q => ρ k q + σ k q) θ φ =
      BlochWigner11.wignerFun (j := 1) Y ρ θ φ +
      BlochWigner11.wignerFun (j := 1) Y σ θ φ :=
  BlochWigner11.wignerFun_add (j := 1) Y ρ σ θ φ

private example (signal detector : ℝ → ℝ) (coupling : ℝ) :
    SeqConj12.readoutChar signal detector coupling 0 = signal 0 * detector 0 :=
  SeqConj12.readoutChar_zero signal detector coupling

private example (prepared retrodicted : FilterConf12.QubitState) :
    0 ≤ FilterConf12.confidence prepared retrodicted :=
  FilterConf12.confidence_nonneg prepared retrodicted

private example (coupling : ℝ) (weakValue : ℂ) :
    WeakMeasQST12.pointerPositionShift coupling weakValue = coupling * weakValue.re :=
  WeakMeasQST12.pointerPositionShift_eq coupling weakValue

private example (x y z : ℝ) : (ObsWeakQST10.blochState x y z).trace = 1 :=
  ObsWeakQST10.trace_blochState x y z

private example (n r φ : ℝ) :
    (OscMarkov11.xiHarmonic n r φ).re ^ 2 +
      (OscMarkov11.xiHarmonic n r φ).im ^ 2 = (n * r) ^ 2 :=
  OscMarkov11.xiHarmonic_normSq n r φ

private example (χ : ℂ) (attenuation : ℝ) :
    OscNetQST11.noisyReadout χ attenuation * (Real.exp attenuation : ℂ) = χ :=
  OscNetQST11.noisyReadout_recovery χ attenuation

private example (e : Fin 4 → ℝ) :
    TasksPrem13.rankTotal e = TasksPrem13.rankPlus e + TasksPrem13.rankMinus e :=
  TasksPrem13.rankTotal_eq_rankPlus_add_rankMinus e

private example (η : ℝ) (h₀ : 0 ≤ η) (h₁ : η ≤ 1) :
    0 ≤ PhotonEffQST13.binKernel 3 2 η :=
  PhotonEffQST13.binKernel_nonneg h₀ h₁

private example (δ : Fin 2 → ℝ) : OptConstQST13.ewv δ = OptConstQST13.dot δ δ :=
  OptConstQST13.ewv_eq_dot δ

private example (κ signal : ℝ) :
    SingleShotQST14.measurementRecord κ 0 signal = Real.sqrt κ * signal :=
  SingleShotQST14.measurementRecord_zero_noise κ signal
