module

import QatlibQuantumMeasurement.Papers.AdaptCompQST18.AdaptiveCompressedTomography
import QatlibQuantumMeasurement.Papers.AdaptPurity18.PurityAdaptiveTomography
import QatlibQuantumMeasurement.Papers.ApproxRecov17.ApproximateRecovery
import QatlibQuantumMeasurement.Papers.BayesCredCert19.CredibleRegions
import QatlibQuantumMeasurement.Papers.BehavMLE16.MaximumLikelihood
import QatlibQuantumMeasurement.Papers.EffQSTII16.SpectrumLearning
import QatlibQuantumMeasurement.Papers.FiveBasesPure14.PureStateBases
import QatlibQuantumMeasurement.Papers.GenericPure17.ReducedDensityMatrices
import QatlibQuantumMeasurement.Papers.HolevoQubit15.HolevoBound
import QatlibQuantumMeasurement.Papers.JointStateMeas18.JointEstimation
import QatlibQuantumMeasurement.Papers.LeastBiasQST15.LeastBiasEstimation
import QatlibQuantumMeasurement.Papers.LocalDataQST14.LocalDataReconstruction
import QatlibQuantumMeasurement.Papers.MinPureQudit17.PureQuditTomography
import QatlibQuantumMeasurement.Papers.MinimaxQST15.MinimaxBounds
import QatlibQuantumMeasurement.Papers.NoisyChanQST17.NoisyChannels
import QatlibQuantumMeasurement.Papers.NonConvexQST17.FactoredGradientDescent
import QatlibQuantumMeasurement.Papers.OptSeqWeak18.SequentialWeakMeasurement
import QatlibQuantumMeasurement.Papers.OptTwoQubit14.ConditionNumbers
import QatlibQuantumMeasurement.Papers.OptWeakPure17.WeakMeasurement
import QatlibQuantumMeasurement.Papers.QuantCVQST17.ContinuousVariableTomography
import QatlibQuantumMeasurement.Papers.SemiAlgQST15.SemialgebraicTomography
import QatlibQuantumMeasurement.Papers.SingleParty17.SinglePartyTomography
import QatlibQuantumMeasurement.Papers.SingleQubitQST14.StokesTomography
import QatlibQuantumMeasurement.Papers.UltPrecQST18.PrecisionBounds

/-! Downstream applications of the finite and scalar results staged for C01 Wave 10. -/

open scoped BigOperators Matrix

namespace QatlibQuantumMeasurement.Papers

private example {fmax fmin : ℕ → ℝ} (hbase : 0 < AdaptCompQST18.dataWidth fmax fmin 1)
    {k : ℕ} (hwidth : AdaptCompQST18.dataWidth fmax fmin k <
      (1 / 10) * AdaptCompQST18.dataWidth fmax fmin 1) :
    AdaptCompQST18.sCVX fmax fmin k < 1 / 10 :=
  (AdaptCompQST18.sCVX_lt_iff hbase).mpr hwidth

private example (a b : ℝ) (hnorm : a ^ 2 + b ^ 2 = 1) :
    (1 / 2) * (1 - b) = (a ^ 2 + (1 - b) ^ 2) / 4 :=
  AdaptPurity18.infidelity_tangential a b hnorm

private example (hAB hBC hB hABC : ℝ) :
    ApproxRecov17.conditionalMutualInformation hAB hBC hB hABC =
      ApproxRecov17.conditionalEntropy hAB hB - ApproxRecov17.conditionalEntropy hABC hBC :=
  ApproxRecov17.conditionalMutualInformation_eq_conditionalEntropy_sub hAB hBC hB hABC

private example (S : ℕ → ℝ) (n k : ℕ) (hnonneg : ∀ j, 0 ≤ S j)
    (hZ : 0 < BayesCredCert19.tailSum S n 0) :
    BayesCredCert19.credibility S n (k + 1) ≤ BayesCredCert19.credibility S n k :=
  BayesCredCert19.credibility_antitone S n hnonneg hZ (Nat.le_succ k)

private example (a q : ℝ) (h : a ≤ q) : BehavMLE16.trunc (a - q) = 0 := by
  unfold BehavMLE16.trunc
  have slack := BehavMLE16.trunc_compl_slack a q
  by_contra hnz
  have hpos : a - q < max (a - q) 0 :=
    lt_of_le_of_lt (sub_nonpos.mpr h) (lt_of_le_of_ne (le_max_right _ _) (Ne.symm hnz))
  exact hnz ((mul_eq_zero.mp slack).resolve_left (sub_ne_zero.mpr (ne_of_gt hpos)))

private example (n : ℝ) (hn : n ≠ 0) (counts : Fin 2 → ℝ) (h : ∑ i, counts i = n) :
    ∑ i, EffQSTII16.eydEstimate counts n i = 1 :=
  EffQSTII16.eyd_sum_eq_one counts hn h

private example {d : ℕ} (state : Fin d → ℂ) :
    FiveBasesPure14.pureStateMatrix (fun i => -state i) =
      FiveBasesPure14.pureStateMatrix state := by
  simpa using FiveBasesPure14.pureStateMatrix_phase_invariant state (-1) (by norm_num)

private example (v : Fin 2 → ℝ) (hv : ∑ i, v i * v i = 1) :
    Matrix.of (fun i j : Fin 2 => v i * v j) * Matrix.of (fun i j : Fin 2 => v i * v j) =
      Matrix.of (fun i j : Fin 2 => v i * v j) :=
  GenericPure17.rankOneProjector_mul_self v hv

private example {cr cz : ℝ} (hcz : 0 ≤ cz) : cr ≤ HolevoQubit15.CH 0 cr cz :=
  HolevoQubit15.CR_le_CH hcz

private example (F : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) {rho sigma : Matrix (Fin 2) (Fin 2) ℂ}
    (h : JointStateMeas18.indistinguishable F rho sigma) :
    (1 / 2 : ℂ) • sigma + (1 / 2 : ℂ) • rho ∈ JointStateMeas18.compatibleSet F rho := by
  have hhalf : (1 : ℂ) - 1 / 2 = 1 / 2 := by norm_num
  simpa only [hhalf] using JointStateMeas18.compatibleSet_mix F h (1 / 2)

private example (p : Fin 2 → ℂ) (P : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
    (hP : ∀ k, Matrix.trace (P k) = 1) (hp : ∑ k, p k = 1) :
    Matrix.trace (∑ k, p k • P k) = 1 :=
  LeastBiasQST15.trace_single_basis_estimator p P hP hp

private example (H : Fin 2 → ℝ) : ∑ x, LocalDataQST14.thermal_state 1 H x = 1 :=
  LocalDataQST14.thermal_state_sum_eq_one H

private example (x y x' y' : ℝ)
    (h1 : MinPureQudit17.psiOutcomeOne 1 x y = MinPureQudit17.psiOutcomeOne 1 x' y')
    (h2 : MinPureQudit17.psiOutcomeTwo 1 x y = MinPureQudit17.psiOutcomeTwo 1 x' y')
    (h3 : MinPureQudit17.psiOutcomeThree 1 x y = MinPureQudit17.psiOutcomeThree 1 x' y') :
    x = x' ∧ y = y' :=
  MinPureQudit17.psiOutcome_determines 1 x y x' y' one_ne_zero h1 h2 h3

private example (x z : ℝ) :
    MinimaxQST15.frobDistSq (MinimaxQST15.rebitState x z) (MinimaxQST15.rebitState 0 0) =
      2 * MinimaxQST15.blochTraceDistSq x z 0 0 :=
  MinimaxQST15.frobDistSq_eq_two_mul_blochTraceDistSq x z 0 0

private example (w : NoisyChanQST17.MixtureWeights (Fin 2)) (hw : w.IsProbability)
    (p : Fin 2 → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) :
    0 ≤ NoisyChanQST17.mixedProbability w p ∧ NoisyChanQST17.mixedProbability w p ≤ 1 :=
  NoisyChanQST17.mixedProbability_mem_unit_interval w hw p hp0 hp1

private example (err : ℕ → ℝ) (hstep : ∀ t, err (t + 1) ≤ (1 / 2) * err t) (t : ℕ) :
    err t ≤ (1 / 2) ^ t * err 0 :=
  NonConvexQST17.dist_sq_decay (by norm_num) hstep t

private example (a b : OptSeqWeak18.Vec3) (ha : OptSeqWeak18.Vec3.dot a a = 1)
    (hb : OptSeqWeak18.Vec3.dot b b = 1) : OptSeqWeak18.blochFidelity a b ≤ 1 :=
  OptSeqWeak18.bloch_fidelity_le_one a b ha hb

private example : OptTwoQubit14.condProtocol5 = 5 :=
  OptTwoQubit14.protocol5_five_times_worse.trans (by rw [OptTwoQubit14.protocol1_cond_eq_one, mul_one])

private example (Delta : ℝ) :
    OptWeakPure17.qubitAveragedErrorArea Delta (1 / 2) (1 / 2) = 64 * Delta ^ 2 :=
  OptWeakPure17.qubit_error_area_at_mub Delta

private example (C : ℝ) (d c delta : ℕ → ℝ) (n : ℕ) (eps : ℝ) (hdelta : ∀ q, |delta q| ≤ eps) :
    |QuantCVQST17.rhoEstimate C d (fun q => c q + delta q) n - QuantCVQST17.rhoEstimate C d c n|
      ≤ |C| * (∑ q ∈ Finset.range (n + 1), |(q.factorial : ℝ) * d q|) * eps :=
  QuantCVQST17.rhoEstimate_noise_bound C d c delta n eps hdelta

private example {m n : ℕ} (v : Fin m → Fin n → ℝ)
    (h : (∑ i, SemiAlgQST15.rankOneMatrix (v i) (v i)) = 1) :
    ∑ i, ∑ j, v i j * v i j = (n : ℝ) :=
  SemiAlgQST15.parseval_trace_sum v h

private example : 0 ≤ SingleParty17.twoOutcomeVariance (1 / 2) 0 1 :=
  SingleParty17.twoOutcomeVariance_gap_nonneg (1 / 2) (by norm_num) (by norm_num)

private example (t1 t2 t3 t4 : ℝ) :
    ((SingleQubitQST14.tMatrix t1 t2 t3 t4)ᴴ * SingleQubitQST14.tMatrix t1 t2 t3 t4).trace =
      (SingleQubitQST14.tNormSq t1 t2 t3 t4 : ℂ) :=
  SingleQubitQST14.trace_tMatrix_conjTranspose_mul t1 t2 t3 t4

private example : (SingleQubitQST14.tDensity 1 1 0 0).det = (1 / 4 : ℂ) := by
  simpa using SingleQubitQST14.stokes_initializer_det (s1 := 0) (s2 := 0) (s3 := 0) (t2 := 1)
    (by norm_num) (by norm_num) (by norm_num)

private example (dp : ℝ) :
    UltPrecQST18.sldFisherDiag (1 / 2) dp = dp ^ 2 / (1 / 2) + dp ^ 2 / (1 - 1 / 2) :=
  UltPrecQST18.sldFisherDiag_eq (by norm_num) (by norm_num)

end QatlibQuantumMeasurement.Papers
