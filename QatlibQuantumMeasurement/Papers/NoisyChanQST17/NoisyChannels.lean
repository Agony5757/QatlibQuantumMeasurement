module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.NoisyChanQST17

open scoped Matrix

/-! ## Fuzzy measurements and the law of total probability -/

/-- Weights `f j q` of a fuzzy measurement: the `q`-th ideal projection
contributes to the `j`-th event with probability `f j q` (equation (4) of the
fixed edition). -/
public structure MixtureWeights (ι : Type*) where
  weight : ι → ℝ

/-- The mixture weights form a probability distribution: all weights are
nonnegative and sum to one (equation (4) of the fixed edition). -/
public def MixtureWeights.IsProbability {ι : Type*} [Fintype ι]
    (w : MixtureWeights ι) : Prop :=
  (∀ q, 0 ≤ w.weight q) ∧ ∑ q, w.weight q = 1

/-- The law of total probability for a fuzzy measurement:
`lambda j = sum_q f j q * lambda j q` (equation (5) of the fixed edition). -/
public def mixedProbability {ι : Type*} [Fintype ι]
    (w : MixtureWeights ι) (p : ι → ℝ) : ℝ :=
  ∑ q, w.weight q * p q

/-- Equation (5) of the fixed edition: a convex mixture of probabilities in
`[0, 1]` is again in `[0, 1]`. -/
public theorem mixedProbability_mem_unit_interval {ι : Type*} [Fintype ι]
    (w : MixtureWeights ι) (hw : w.IsProbability) (p : ι → ℝ)
    (hp0 : ∀ q, 0 ≤ p q) (hp1 : ∀ q, p q ≤ 1) :
    0 ≤ mixedProbability w p ∧ mixedProbability w p ≤ 1 := by
  unfold mixedProbability
  constructor
  · exact Finset.sum_nonneg (fun q _ => mul_nonneg (hw.1 q) (hp0 q))
  · calc
      ∑ q, w.weight q * p q ≤ ∑ q, w.weight q * 1 :=
        Finset.sum_le_sum (fun q _ => mul_le_mul_of_nonneg_left (hp1 q) (hw.1 q))
      _ = ∑ q, w.weight q := by simp
      _ = 1 := hw.2

/-- Equation (5) of the fixed edition: if all ideal projections have the same
probability `c`, the fuzzy measurement has probability `c` as well. -/
public theorem mixedProbability_const {ι : Type*} [Fintype ι]
    (w : MixtureWeights ι) (hw : w.IsProbability) (c : ℝ) :
    mixedProbability w (fun _ => c) = c := by
  unfold mixedProbability
  calc
    ∑ q, w.weight q * c = (∑ q, w.weight q) * c := by rw [Finset.sum_mul]
    _ = 1 * c := by rw [hw.2]
    _ = c := by ring

/-! ## Noisy POVM frame inversion -/

/-- The weighted frame operator `sum_j t j * Lambda j` of a tomography protocol
(left-hand side of equation (3) of the fixed edition). -/
public def frameOperator {m d : Type*} [Fintype m]
    (t : m → ℂ) (Lam : m → Matrix d d ℂ) : Matrix d d ℂ :=
  ∑ j, t j • Lam j

/-- Equations (2) and (3) of the fixed edition: if the weighted measurement
operators form a decomposition of unity, then the weighted event probabilities
of a unit-trace state sum to `n`. -/
public theorem weighted_probability_sum_eq
    {m d : Type*} [Fintype m] [Fintype d] [DecidableEq d]
    (t : m → ℂ) (Lam : m → Matrix d d ℂ) (rho : Matrix d d ℂ) (n : ℂ)
    (hframe : frameOperator t Lam = n • (1 : Matrix d d ℂ))
    (htrace : Matrix.trace rho = 1) :
    ∑ j, t j * Matrix.trace (Lam j * rho) = n := by
  have hframe' : ∑ j, t j • Lam j = n • (1 : Matrix d d ℂ) := by
    simpa only [frameOperator] using hframe
  have hsum : ∑ j, t j • (Lam j * rho) = (∑ j, t j • Lam j) * rho := by
    rw [Finset.sum_mul]
    simp
  calc
    ∑ j, t j * Matrix.trace (Lam j * rho)
        = ∑ j, Matrix.trace (t j • (Lam j * rho)) := by
          refine Finset.sum_congr rfl ?_
          intro j _
          simp [Matrix.trace_smul]
    _ = Matrix.trace (∑ j, t j • (Lam j * rho)) := by
          rw [Matrix.trace_sum]
    _ = Matrix.trace ((∑ j, t j • Lam j) * rho) := by rw [hsum]
    _ = Matrix.trace ((n • (1 : Matrix d d ℂ)) * rho) := by rw [hframe']
    _ = Matrix.trace (n • rho) := by simp
    _ = n * Matrix.trace rho := by simp [Matrix.trace_smul]
    _ = n := by
          rw [htrace]
          ring

/-- The measurement operator obtained by pushing an ideal measurement operator
through a single Kraus term: `E^H * Lambda * E` (equation (8) of the fixed
edition, single-term case). -/
public def noisyMeasurementOperator {d : Type*} [Fintype d]
    (E Lam : Matrix d d ℂ) : Matrix d d ℂ :=
  Eᴴ * Lam * E

/-- Equations (7) and (8) of the fixed edition: the noisy event probability
`trace (Lambda * (E * rho * E^H))` equals `trace ((E^H * Lambda * E) * rho)`. -/
public theorem trace_noisy_measurement
    {d : Type*} [Fintype d]
    (Lam E rho : Matrix d d ℂ) :
    Matrix.trace (Lam * (E * rho * Eᴴ)) =
      Matrix.trace (noisyMeasurementOperator E Lam * rho) := by
  unfold noisyMeasurementOperator
  calc
    Matrix.trace (Lam * (E * rho * Eᴴ))
        = Matrix.trace ((Lam * (E * rho)) * Eᴴ) := by
          exact congrArg Matrix.trace (mul_assoc Lam (E * rho) Eᴴ).symm
    _ = Matrix.trace (Eᴴ * (Lam * (E * rho))) := by
          rw [Matrix.trace_mul_comm (Lam * (E * rho)) Eᴴ]
    _ = Matrix.trace ((Eᴴ * Lam * E) * rho) := by
          simp only [mul_assoc]

/-- The Kraus pushforward `sum_i E_i^H * Lambda * E_i` of a measurement
operator (equation (8) of the fixed edition). -/
public def krausPushforward {k d : Type*} [Fintype k] [Fintype d]
    (E : k → Matrix d d ℂ) (Lam : Matrix d d ℂ) : Matrix d d ℂ :=
  ∑ i, (E i)ᴴ * Lam * E i

/-- Equations (7) and (8) of the fixed edition: summing the single-term trace
identity over a finite Kraus family pushes the measurement operator forward. -/
public theorem trace_kraus_pushforward
    {k d : Type*} [Fintype k] [Fintype d]
    (E : k → Matrix d d ℂ) (Lam rho : Matrix d d ℂ) :
    Matrix.trace (Lam * (∑ i, E i * rho * (E i)ᴴ)) =
      Matrix.trace (krausPushforward E Lam * rho) := by
  unfold krausPushforward
  rw [Finset.mul_sum, Matrix.trace_sum, Finset.sum_mul, Matrix.trace_sum]
  exact Finset.sum_congr rfl (fun i _ => by
    simpa [noisyMeasurementOperator] using trace_noisy_measurement Lam (E i) rho)

/-- The convex mixture `sum_q w_q * A_q` of measurement operators (equation (4)
of the fixed edition). -/
public def mixtureOperator {k d : Type*} [Fintype k] [Fintype d]
    (w : MixtureWeights k) (A : k → Matrix d d ℂ) : Matrix d d ℂ :=
  ∑ q, (w.weight q : ℂ) • A q

/-- Equations (4) and (5) of the fixed edition: the trace against a convex
mixture is the weighted sum of the individual traces. -/
public theorem trace_mixtureOperator_mul
    {k d : Type*} [Fintype k] [Fintype d]
    (w : MixtureWeights k) (A : k → Matrix d d ℂ) (rho : Matrix d d ℂ) :
    Matrix.trace (mixtureOperator w A * rho) =
      ∑ q, (w.weight q : ℂ) * Matrix.trace (A q * rho) := by
  unfold mixtureOperator
  rw [Finset.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl ?_
  intro q _
  simp [Matrix.smul_mul, Matrix.trace_smul]

/-! ## Depolarizing and attenuation rescaling factors -/

/-- Transverse amplitude-relaxation factor `exp (-t / (2 T1))` multiplying
`r_x` and `r_y` in the fuzzy measurement operator of the fixed edition. -/
public noncomputable def amplitudeTransverseFactor (t T1 : ℝ) : ℝ :=
  Real.exp (-t / (2 * T1))

/-- Longitudinal amplitude-relaxation factor `2 exp (-t / T1) - 1` multiplying
`r_z` in the fixed edition. -/
public noncomputable def amplitudeLongitudinalFactor (t T1 : ℝ) : ℝ :=
  2 * Real.exp (-t / T1) - 1

/-- Pure phase-relaxation factor `exp (-t / T2)` multiplying the coherence
terms in the fixed edition. -/
public noncomputable def phaseFactor (t T2 : ℝ) : ℝ :=
  Real.exp (-t / T2)

/-- Bit-flip and phase-flip contraction factor `1 - 2 p` of the fixed edition. -/
public def flipFactor (p : ℝ) : ℝ :=
  1 - 2 * p

/-- At `t = 0` the transverse amplitude-relaxation factor equals one
(Section 2 of the fixed edition). -/
public theorem amplitudeTransverseFactor_zero (T1 : ℝ) :
    amplitudeTransverseFactor 0 T1 = 1 := by
  unfold amplitudeTransverseFactor
  simp

/-- At `t = 0` the longitudinal amplitude-relaxation factor equals one
(Section 2 of the fixed edition). -/
public theorem amplitudeLongitudinalFactor_zero (T1 : ℝ) :
    amplitudeLongitudinalFactor 0 T1 = 1 := by
  unfold amplitudeLongitudinalFactor
  norm_num

/-- At `t = 0` the pure phase-relaxation factor equals one (Section 2 of the
fixed edition). -/
public theorem phaseFactor_zero (T2 : ℝ) :
    phaseFactor 0 T2 = 1 := by
  unfold phaseFactor
  simp

/-- At zero error probability the bit-flip and phase-flip contraction factor
equals one (Section 2 of the fixed edition). -/
public theorem flipFactor_zero : flipFactor 0 = 1 := by
  unfold flipFactor
  norm_num

/-- For `0 <= p <= 1/2` the bit-flip and phase-flip contraction factor `1 - 2p`
lies in `[0, 1]` (Section 2 of the fixed edition). -/
public theorem flipFactor_mem_unit_interval {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    0 ≤ flipFactor p ∧ flipFactor p ≤ 1 := by
  unfold flipFactor
  constructor <;> linarith

/-- Auxiliary estimate for Section 2 of the fixed edition: for `t >= 0` and
`T > 0`, the factor `exp (-t / T)` lies in `(0, 1]`. -/
public theorem exp_neg_div_mem_unit {t T : ℝ} (ht : 0 ≤ t) (hT : 0 < T) :
    0 < Real.exp (-t / T) ∧ Real.exp (-t / T) ≤ 1 := by
  constructor
  · exact Real.exp_pos (-t / T)
  · rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by
      rw [div_le_iff₀ hT]
      linarith)

/-- The transverse attenuation factor lies in `(0, 1]` for `t >= 0` and
`T1 > 0` (Section 2 of the fixed edition). -/
public theorem amplitudeTransverseFactor_mem_unit_interval
    {t T1 : ℝ} (ht : 0 ≤ t) (hT1 : 0 < T1) :
    0 < amplitudeTransverseFactor t T1 ∧ amplitudeTransverseFactor t T1 ≤ 1 := by
  unfold amplitudeTransverseFactor
  exact exp_neg_div_mem_unit ht (by linarith : (0 : ℝ) < 2 * T1)

/-- The longitudinal attenuation factor lies in `(-1, 1]` for `t >= 0` and
`T1 > 0` (Section 2 of the fixed edition). -/
public theorem amplitudeLongitudinalFactor_mem_interval
    {t T1 : ℝ} (ht : 0 ≤ t) (hT1 : 0 < T1) :
    -1 < amplitudeLongitudinalFactor t T1 ∧ amplitudeLongitudinalFactor t T1 ≤ 1 := by
  constructor
  · unfold amplitudeLongitudinalFactor
    have hpos : 0 < Real.exp (-t / T1) := Real.exp_pos _
    linarith
  · unfold amplitudeLongitudinalFactor
    have hle : Real.exp (-t / T1) ≤ 1 := (exp_neg_div_mem_unit ht hT1).2
    linarith

/-- The pure phase-relaxation factor lies in `(0, 1]` for `t >= 0` and
`T2 > 0` (Section 2 of the fixed edition). -/
public theorem phaseFactor_mem_unit_interval
    {t T2 : ℝ} (ht : 0 ≤ t) (hT2 : 0 < T2) :
    0 < phaseFactor t T2 ∧ phaseFactor t T2 ≤ 1 := by
  unfold phaseFactor
  exact exp_neg_div_mem_unit ht hT2

/-- The longitudinal attenuation factor is determined by the transverse one:
`2 exp (-t / T1) - 1 = 2 (exp (-t / (2 T1)))^2 - 1` (Section 2 of the fixed
edition). -/
public theorem amplitudeLongitudinalFactor_eq_two_mul_sq
    (t T1 : ℝ) (hT1 : T1 ≠ 0) :
    amplitudeLongitudinalFactor t T1 =
      2 * (amplitudeTransverseFactor t T1) ^ 2 - 1 := by
  unfold amplitudeLongitudinalFactor amplitudeTransverseFactor
  have h2T1 : (2 : ℝ) * T1 ≠ 0 := mul_ne_zero (by norm_num) hT1
  have h : -t / T1 = -t / (2 * T1) + -t / (2 * T1) := by
    field_simp [hT1, h2T1]
    ring
  rw [h, Real.exp_add]
  ring

/-! ## Fidelity-loss statistics and error amplification -/

/-- Mean fidelity loss `sum_j d j` for the fluctuation parameters `d`
(Section 1 of the fixed edition). -/
public def fidelityLossMean {ι : Type*} [Fintype ι] (d : ι → ℝ) : ℝ :=
  ∑ j, d j

/-- Variance of the fidelity loss `2 sum_j (d j)^2` (Section 1 of the fixed
edition). -/
public def fidelityLossVariance {ι : Type*} [Fintype ι] (d : ι → ℝ) : ℝ :=
  2 * ∑ j, (d j) ^ 2

/-- The sample-size-independent fidelity-loss measure `L = n (1 - F)`
(Section 3 of the fixed edition). -/
public def fidelityLossMeasure {ι : Type*} [Fintype ι] (n : ℝ) (d : ι → ℝ) : ℝ :=
  n * ∑ j, d j

/-- Realized fidelity loss `1 - F = sum_j d j * (xi j)^2` for a fluctuation
vector `xi` (Section 1 of the fixed edition). -/
public def fidelityLoss {ι : Type*} [Fintype ι] (d ξ : ι → ℝ) : ℝ :=
  ∑ j, d j * (ξ j) ^ 2

/-- Principal-component fluctuation variance `d_j = 1 / (2 S_j)` associated
with an eigenvalue `S_j` of the complete information matrix (equation (6)). -/
public noncomputable def principalVariance (S : ℝ) : ℝ :=
  1 / (2 * S)

/-- The mean fidelity loss is nonnegative for nonnegative fluctuation
parameters (Section 1 of the fixed edition). -/
public theorem fidelityLossMean_nonneg {ι : Type*} [Fintype ι]
    (d : ι → ℝ) (hd : ∀ j, 0 ≤ d j) :
    0 ≤ fidelityLossMean d := by
  unfold fidelityLossMean
  exact Finset.sum_nonneg (fun j _ => hd j)

/-- The fidelity-loss variance is always nonnegative (Section 1 of the fixed
edition). -/
public theorem fidelityLossVariance_nonneg {ι : Type*} [Fintype ι] (d : ι → ℝ) :
    0 ≤ fidelityLossVariance d := by
  unfold fidelityLossVariance
  have h : 0 ≤ ∑ j, (d j) ^ 2 :=
    Finset.sum_nonneg (fun j _ => sq_nonneg (d j))
  exact mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) h

/-- The realized fidelity loss is nonnegative for nonnegative fluctuation
parameters (Section 1 of the fixed edition). -/
public theorem fidelityLoss_nonneg {ι : Type*} [Fintype ι]
    (d ξ : ι → ℝ) (hd : ∀ j, 0 ≤ d j) :
    0 ≤ fidelityLoss d ξ := by
  unfold fidelityLoss
  exact Finset.sum_nonneg (fun j _ => mul_nonneg (hd j) (sq_nonneg (ξ j)))

/-- The mean fidelity loss scales linearly with the fluctuation parameters
(Section 1 of the fixed edition). -/
public theorem fidelityLossMean_smul {ι : Type*} [Fintype ι]
    (c : ℝ) (d : ι → ℝ) :
    fidelityLossMean (fun j => c * d j) = c * fidelityLossMean d := by
  unfold fidelityLossMean
  rw [Finset.mul_sum]

/-- The fidelity-loss variance scales quadratically with the fluctuation
parameters (Section 1 of the fixed edition). -/
public theorem fidelityLossVariance_smul {ι : Type*} [Fintype ι]
    (c : ℝ) (d : ι → ℝ) :
    fidelityLossVariance (fun j => c * d j) = c ^ 2 * fidelityLossVariance d := by
  unfold fidelityLossVariance
  have h : (∑ j, (c * d j) ^ 2) = c ^ 2 * ∑ j, (d j) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [h]
  ring

/-- If the noisy fluctuation parameters are `kappa` times the ideal ones, the
required sample-size amplification equals `kappa` (Section 3 of the fixed
edition). -/
public theorem sampleSizeAmplification_eq {ι : Type*} [Fintype ι]
    (dIdeal dNoisy : ι → ℝ) (kappa : ℝ)
    (h : ∀ j, dNoisy j = kappa * dIdeal j)
    (hne : fidelityLossMean dIdeal ≠ 0) :
    fidelityLossMean dNoisy / fidelityLossMean dIdeal = kappa := by
  have hm : fidelityLossMean dNoisy = kappa * fidelityLossMean dIdeal := by
    unfold fidelityLossMean
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => h j)
  rw [hm]
  field_simp [hne]

/-- Section 3 of the fixed edition: `L = n (1 - F)` is independent of `n`
when the fluctuation parameters scale as `1 / n`. -/
public theorem fidelityLossMeasure_eq_sum_of_inv_scaling
    {ι : Type*} [Fintype ι] (n : ℝ) (hn : n ≠ 0) (e : ι → ℝ) :
    fidelityLossMeasure n (fun j => e j / n) = ∑ j, e j := by
  unfold fidelityLossMeasure
  have h : (∑ j, e j / n) = (∑ j, e j) / n := by
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul]
  rw [h]
  field_simp [hn]

/-- Equation (6) of the fixed edition: a positive information-matrix eigenvalue
gives a positive principal-component variance `1 / (2S)`. -/
public theorem principalVariance_pos {S : ℝ} (hS : 0 < S) :
    0 < principalVariance S := by
  unfold principalVariance
  exact div_pos zero_lt_one (by linarith : (0 : ℝ) < 2 * S)

/-- Equation (6) of the fixed edition: larger information-matrix eigenvalues
give smaller principal-component fluctuation variances. -/
public theorem principalVariance_antitone {S1 S2 : ℝ} (h1 : 0 < S1) (h12 : S1 ≤ S2) :
    principalVariance S2 ≤ principalVariance S1 := by
  unfold principalVariance
  rw [div_le_div_iff₀ (by linarith : (0 : ℝ) < 2 * S2)
    (by linarith : (0 : ℝ) < 2 * S1)]
  linarith

/-- Section 3 of the fixed edition, tetrahedron example: the mixed fidelity
loss `17.25` is `11.5` times the ideal value `1.5`. -/
public theorem tetrahedron_amplification_ratio :
    (69 / 4 : ℝ) / (3 / 2) = 23 / 2 := by
  norm_num

end QatlibQuantumMeasurement.Papers.NoisyChanQST17
