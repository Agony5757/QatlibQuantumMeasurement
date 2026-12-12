module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

open scoped BigOperators

namespace QatlibQuantumMeasurement.Papers.SingleShotQST14

@[expose] public section

/-! ## Measurement record and innovation (Eqs. (1)-(2)) -/

/-- Eq. (1): the integrated measurement record is Wiener noise plus
`sqrt kappa` times the integrated conditional signal. -/
public noncomputable def measurementRecord (kappa w signal : ℝ) : ℝ :=
  w + Real.sqrt kappa * signal

/-- Eq. (1): with zero shot noise the record is the scaled integrated signal. -/
public theorem measurementRecord_zero_noise (kappa signal : ℝ) :
    measurementRecord kappa 0 signal = Real.sqrt kappa * signal := by
  simp [measurementRecord]

/-- Eq. (1): with zero signal the record is pure Wiener noise. -/
public theorem measurementRecord_zero_signal (kappa w : ℝ) :
    measurementRecord kappa w 0 = w := by
  simp [measurementRecord]

/-- Eq. (1): at zero measurement strength the record reduces to shot noise. -/
public theorem measurementRecord_zero_kappa (w signal : ℝ) :
    measurementRecord 0 w signal = w := by
  simp [measurementRecord]

/-- Eq. (2): the innovation is the record minus `sqrt kappa` times the
integrated conditional signal. -/
public noncomputable def innovation (kappa y signal : ℝ) : ℝ :=
  y - Real.sqrt kappa * signal

/-- Eq. (1)-(2): inverting the record recovers the Wiener increment, so the
innovation is a Wiener process when the model is correct. -/
public theorem innovation_measurementRecord (kappa w signal : ℝ) :
    innovation kappa (measurementRecord kappa w signal) signal = w := by
  simp [innovation, measurementRecord]

/-- Eq. (1): the measurement gain satisfies `(sqrt kappa)^2 = kappa` for
nonnegative `kappa`. -/
public theorem sqrt_kappa_sq (kappa : ℝ) (hk : 0 ≤ kappa) :
    Real.sqrt kappa * Real.sqrt kappa = kappa := by
  simpa [sq] using Real.sq_sqrt hk

/-! ## Gaussian likelihood and likelihood ratio (Eqs. (7)-(11)) -/

/-- Eq. (8): logarithm of the unnormalized one-step Gaussian likelihood. The
`(2 pi dt)^(-1/2)` normalization is independent of the mean and cancels in
every likelihood ratio. -/
public noncomputable def stepLogLikelihood (dx m dt : ℝ) : ℝ :=
  (-((dx - m * dt) ^ 2)) / (2 * dt)

/-- Eq. (8): the unnormalized one-step Gaussian likelihood. -/
public noncomputable def stepLikelihood (dx m dt : ℝ) : ℝ :=
  Real.exp (stepLogLikelihood dx m dt)

/-- Eqs. (7)-(8): product of Gaussian step likelihoods over the time grid. -/
public noncomputable def likelihood {n : ℕ} (dx m dt : Fin n → ℝ) : ℝ :=
  ∏ i, stepLikelihood (dx i) (m i) (dt i)

/-- Eq. (8): the product of Gaussian step likelihoods is the exponential of
the sum of their logarithms. -/
public theorem likelihood_eq_exp_sum {n : ℕ} (dx m dt : Fin n → ℝ) :
    likelihood dx m dt = Real.exp (∑ i, stepLogLikelihood (dx i) (m i) (dt i)) := by
  simp [likelihood, stepLikelihood, Real.exp_sum]

/-- Eq. (8): every Gaussian step likelihood is strictly positive. -/
public theorem stepLikelihood_pos (dx m dt : ℝ) : 0 < stepLikelihood dx m dt := by
  rw [stepLikelihood]
  exact Real.exp_pos _

/-- Eq. (8): for each step the log-likelihood is maximized at `m = dx / dt`. -/
public theorem stepLogLikelihood_le (dx m dt : ℝ) (hdt : 0 < dt) :
    stepLogLikelihood dx m dt ≤ stepLogLikelihood dx (dx / dt) dt := by
  simp only [stepLogLikelihood]
  have hzero : dx - (dx / dt) * dt = 0 := by
    rw [div_mul_cancel₀ dx (ne_of_gt hdt)]
    ring
  have hzero' : (-((0 : ℝ) ^ 2)) / (2 * dt) = 0 := by
    ring
  rw [hzero, hzero']
  exact div_nonpos_of_nonpos_of_nonneg
    (by nlinarith [sq_nonneg (dx - m * dt)]) (by positivity)

/-- Eq. (8): the log-likelihood drop from its maximum is the Gaussian
quadratic penalty `-((m - dx/dt)^2 dt)/2`. -/
public theorem stepLogLikelihood_sub_max (dx m dt : ℝ) (hdt : 0 < dt) :
    stepLogLikelihood dx m dt - stepLogLikelihood dx (dx / dt) dt
      = (-(((m - dx / dt) ^ 2) * dt)) / 2 := by
  simp only [stepLogLikelihood]
  have hzero : dx - (dx / dt) * dt = 0 := by
    rw [div_mul_cancel₀ dx (ne_of_gt hdt)]
    ring
  rw [hzero]
  simp
  field_simp [ne_of_gt hdt]
  ring

/-- Eq. (8): the step likelihood equals its maximum times the Gaussian
accuracy factor `exp(-((m - dx/dt)^2 dt)/2)`. -/
public theorem stepLikelihood_eq_max_mul (dx m dt : ℝ) (hdt : 0 < dt) :
    stepLikelihood dx m dt
      = stepLikelihood dx (dx / dt) dt
        * Real.exp ((-(((m - dx / dt) ^ 2) * dt)) / 2) := by
  rw [stepLikelihood, stepLikelihood, ← Real.exp_add]
  congr 1
  linarith [stepLogLikelihood_sub_max dx m dt hdt]

/-- Eq. (8): the step likelihood never exceeds its value at `m = dx / dt`. -/
public theorem stepLikelihood_le_max (dx m dt : ℝ) (hdt : 0 < dt) :
    stepLikelihood dx m dt ≤ stepLikelihood dx (dx / dt) dt := by
  rw [stepLikelihood_eq_max_mul dx m dt hdt]
  have hpen : Real.exp ((-(((m - dx / dt) ^ 2) * dt)) / 2) ≤ 1 := by
    rw [← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    have hsq : 0 ≤ (m - dx / dt) ^ 2 := sq_nonneg _
    have hdtle : 0 ≤ dt := le_of_lt hdt
    have hprod : 0 ≤ ((m - dx / dt) ^ 2) * dt := mul_nonneg hsq hdtle
    nlinarith
  calc
    stepLikelihood dx (dx / dt) dt * Real.exp ((-(((m - dx / dt) ^ 2) * dt)) / 2)
        ≤ stepLikelihood dx (dx / dt) dt * 1 :=
          mul_le_mul_of_nonneg_left hpen
            (le_of_lt (stepLikelihood_pos dx (dx / dt) dt))
    _ = stepLikelihood dx (dx / dt) dt := mul_one _

/-- Eqs. (10)-(12): discrete log-likelihood ratio between candidate means
`m1` and `m2` on a finite time grid. The continuum limit is Eq. (11). -/
public noncomputable def llr {n : ℕ} (dx m1 m2 dt : Fin n → ℝ) : ℝ :=
  ∑ i, ((m1 i - m2 i) * dx i - (1 / 2 : ℝ) * ((m1 i) ^ 2 - (m2 i) ^ 2) * dt i)

/-- Eqs. (10)-(11): the likelihood ratio is the exponential of the discrete
log-likelihood ratio; the Gaussian normalizations cancel. -/
public theorem likelihood_ratio {n : ℕ} (dx m1 m2 dt : Fin n → ℝ)
    (hdt : ∀ i, 0 < dt i) :
    likelihood dx m1 dt / likelihood dx m2 dt = Real.exp (llr dx m1 m2 dt) := by
  rw [likelihood_eq_exp_sum, likelihood_eq_exp_sum, ← Real.exp_sub]
  congr 1
  rw [llr, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [stepLogLikelihood]
  have h : dt i ≠ 0 := ne_of_gt (hdt i)
  field_simp [h]
  ring

/-- Eq. (12): the log-likelihood ratio `lambda = ln Lambda` is the discrete
form of the exponentiated Ito integral in Eq. (11). -/
public theorem log_likelihood_ratio {n : ℕ} (dx m1 m2 dt : Fin n → ℝ)
    (hdt : ∀ i, 0 < dt i) :
    Real.log (likelihood dx m1 dt / likelihood dx m2 dt) = llr dx m1 m2 dt := by
  rw [likelihood_ratio dx m1 m2 dt hdt, Real.log_exp]

/-- Eq. (11): exchanging the two candidate parameters reverses the sign of
the log-likelihood ratio. -/
public theorem llr_antisymm {n : ℕ} (dx m1 m2 dt : Fin n → ℝ) :
    llr dx m1 m2 dt = -llr dx m2 m1 dt := by
  rw [llr, llr, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Eq. (10): log-likelihood ratios compose additively through an
intermediate candidate. -/
public theorem llr_additive {n : ℕ} (dx m1 m2 m3 dt : Fin n → ℝ) :
    llr dx m1 m3 dt = llr dx m1 m2 dt + llr dx m2 m3 dt := by
  rw [llr, llr, llr, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Eq. (13): replacing the reference `m2` by `m3` shifts the log-likelihood
ratio by `llr(m3,m2)`, a term independent of the candidate `m1`; hence the
maximum-likelihood estimate is unchanged. -/
public theorem llr_reference_shift {n : ℕ} (dx m1 m2 m3 dt : Fin n → ℝ) :
    llr dx m1 m2 dt - llr dx m1 m3 dt = llr dx m3 m2 dt := by
  rw [llr, llr, llr, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Eq. (12): substituting `m = sqrt kappa * <Jz>` gives the measurement-
strength scaling `sqrt kappa` in the record term and `kappa/2` in the
quadratic term. -/
public theorem llr_sqrt_kappa {n : ℕ} (kappa : ℝ) (hk : 0 ≤ kappa)
    (dy n1 n2 ds : Fin n → ℝ) :
    llr dy (fun i => Real.sqrt kappa * n1 i) (fun i => Real.sqrt kappa * n2 i) ds
      = Real.sqrt kappa * (∑ i, (n1 i - n2 i) * dy i)
        - (kappa / 2) * (∑ i, ((n1 i) ^ 2 - (n2 i) ^ 2) * ds i) := by
  have hterm : ∀ i, (Real.sqrt kappa * n1 i - Real.sqrt kappa * n2 i) * dy i
      - (1 / 2 : ℝ) * ((Real.sqrt kappa * n1 i) ^ 2 - (Real.sqrt kappa * n2 i) ^ 2)
        * ds i
      = Real.sqrt kappa * ((n1 i - n2 i) * dy i)
        - (kappa / 2) * ((n1 i) ^ 2 - (n2 i) ^ 2) * ds i := by
    intro i
    simp only [mul_pow, Real.sq_sqrt hk]
    ring
  rw [llr]
  calc
    (∑ i, ((Real.sqrt kappa * n1 i - Real.sqrt kappa * n2 i) * dy i
        - (1 / 2 : ℝ)
          * ((Real.sqrt kappa * n1 i) ^ 2 - (Real.sqrt kappa * n2 i) ^ 2) * ds i))
        = ∑ i, (Real.sqrt kappa * ((n1 i - n2 i) * dy i)
            - (kappa / 2) * ((n1 i) ^ 2 - (n2 i) ^ 2) * ds i) :=
          Finset.sum_congr rfl (fun i _ => hterm i)
    _ = Real.sqrt kappa * (∑ i, (n1 i - n2 i) * dy i)
          - (kappa / 2) * (∑ i, ((n1 i) ^ 2 - (n2 i) ^ 2) * ds i) := by
        rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl (fun i _ => by ring)

/-! ## Maximum-likelihood estimator update (Eq. (13)) -/

/-- Eq. (13): the maximum-likelihood mean estimate for one time step,
`m_hat = Delta x / Delta t`. -/
public noncomputable def mleMeanEstimate {n : ℕ} (dx dt : Fin n → ℝ) : Fin n → ℝ :=
  fun i => dx i / dt i

private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

/-- Eq. (8): the joint Gaussian likelihood is maximized by the running
estimate `dx/dt` at every time step. -/
public theorem likelihood_le_max {n : ℕ} (dx m dt : Fin n → ℝ)
    (hdt : ∀ i, 0 < dt i) :
    likelihood dx m dt ≤ likelihood dx (fun i => dx i / dt i) dt := by
  apply prod_le_prod_nonneg
  · intro i _
    exact le_of_lt (stepLikelihood_pos (dx i) (m i) (dt i))
  · intro i _
    exact stepLikelihood_le_max (dx i) (m i) (dt i) (hdt i)

/-- Eq. (13): the maximum-likelihood estimator is the running mean estimate
`m_hat = Delta x / Delta t`. -/
public theorem likelihood_le_mle {n : ℕ} (dx m dt : Fin n → ℝ)
    (hdt : ∀ i, 0 < dt i) :
    likelihood dx m dt ≤ likelihood dx (mleMeanEstimate dx dt) dt :=
  likelihood_le_max dx m dt hdt

/-! ## Stochastic master equation maps (Eqs. (2)-(3)) -/

/-- Eq. (2): the commutator appearing in the unitary part of the SME. -/
public noncomputable def commutator {d : ℕ}
    (A B : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  A * B - B * A

/-- Eq. (3): the Lindblad map
`L[rho] = J rho J - (1/2) J^2 rho - (1/2) rho J^2`. -/
public noncomputable def lindbladMap {d : ℕ}
    (J rho : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  J * rho * J - (1 / 2 : ℂ) • (J * J * rho) - (1 / 2 : ℂ) • (rho * (J * J))

/-- Eq. (3): the nonlinear backaction map
`H[rho] = J rho + rho J - 2 Tr(rho J) rho`. -/
public noncomputable def innovationMap {d : ℕ}
    (J rho : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  J * rho + rho * J - (2 * (rho * J).trace) • rho

/-- Eq. (3): auxiliary trace identity `Tr(J rho J) = Tr(J^2 rho)`. -/
public theorem trace_conj_eq {d : ℕ}
    (A B : Matrix (Fin d) (Fin d) ℂ) :
    (A * B * A).trace = (A * A * B).trace := by
  rw [Matrix.trace_mul_comm (A * B) A]
  simp only [mul_assoc]

/-- Eq. (3): the Lindblad map `L[rho]` is traceless. -/
public theorem trace_lindbladMap {d : ℕ}
    (J rho : Matrix (Fin d) (Fin d) ℂ) :
    (lindbladMap J rho).trace = 0 := by
  have h1 : (J * rho * J).trace = (J * J * rho).trace := trace_conj_eq J rho
  have h2 : (rho * (J * J)).trace = (J * J * rho).trace :=
    Matrix.trace_mul_comm rho (J * J)
  simp only [lindbladMap, Matrix.trace_sub, Matrix.trace_smul, h1, h2]
  ring

/-- Eq. (3): for a normalized state, the nonlinear backaction map `H[rho]`
is traceless. -/
public theorem trace_innovationMap {d : ℕ}
    (J rho : Matrix (Fin d) (Fin d) ℂ) (hρ : rho.trace = 1) :
    (innovationMap J rho).trace = 0 := by
  have hcomm : (J * rho).trace = (rho * J).trace := Matrix.trace_mul_comm J rho
  simp only [innovationMap, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul,
    hcomm, hρ]
  ring

/-- Eq. (2): commutators are traceless. -/
public theorem trace_commutator {d : ℕ}
    (A B : Matrix (Fin d) (Fin d) ℂ) :
    (commutator A B).trace = 0 := by
  have h : (A * B).trace = (B * A).trace := Matrix.trace_mul_comm A B
  simp only [commutator, Matrix.trace_sub, h]
  ring

/-- Eq. (2): the unitary generator `-i[H,rho]` is traceless. -/
public theorem trace_unitary_generator {d : ℕ}
    (H rho : Matrix (Fin d) (Fin d) ℂ) :
    ((-Complex.I) • commutator H rho).trace = 0 := by
  rw [Matrix.trace_smul, trace_commutator H rho]
  ring

/-- Eq. (2): the full measurement-conditioned generator (unitary, Lindblad,
and innovation parts) is traceless for `Tr rho = 1`. -/
public theorem trace_sme_generator {d : ℕ} (kappa : ℝ)
    (Hc J rho : Matrix (Fin d) (Fin d) ℂ) (hρ : rho.trace = 1) :
    ((-Complex.I) • commutator Hc rho
      + ((kappa / 4 : ℝ) : ℂ) • lindbladMap J rho
      + ((Real.sqrt kappa / 2 : ℝ) : ℂ) • innovationMap J rho).trace = 0 := by
  have h1 : ((-Complex.I) • commutator Hc rho).trace = 0 :=
    trace_unitary_generator Hc rho
  have h2 : (((kappa / 4 : ℝ) : ℂ) • lindbladMap J rho).trace = 0 := by
    rw [Matrix.trace_smul, trace_lindbladMap J rho]
    ring
  have h3 : (((Real.sqrt kappa / 2 : ℝ) : ℂ) • innovationMap J rho).trace = 0 := by
    rw [Matrix.trace_smul, trace_innovationMap J rho hρ]
    ring
  rw [Matrix.trace_add, Matrix.trace_add, h1, h2, h3]
  ring

/-! ## Control Hamiltonian and Larmor frequency (Eqs. (14)-(15)) -/

/-- Eq. (15): the Larmor frequency `Omega_b = pi / (2 tau)`. -/
public noncomputable def larmorFrequency (tau : ℝ) : ℝ :=
  Real.pi / (2 * tau)

/-- Eq. (15): the rotation angle `Omega_b * tau` accumulated in one control
interval. -/
public noncomputable def controlRotationAngle (tau : ℝ) : ℝ :=
  larmorFrequency tau * tau

/-- Eq. (15): a Larmor frequency `pi/(2 tau)` produces a `pi/2` rotation in
each control interval `tau`. -/
public theorem controlRotationAngle_eq_pi_div_two (tau : ℝ) (htau : tau ≠ 0) :
    controlRotationAngle tau = Real.pi / 2 := by
  simp only [controlRotationAngle, larmorFrequency]
  field_simp [htau]

/-- Eq. (15): the Larmor frequency is positive for positive interval length. -/
public theorem larmorFrequency_pos (tau : ℝ) (htau : 0 < tau) :
    0 < larmorFrequency tau := by
  simp only [larmorFrequency]
  exact div_pos Real.pi_pos (by positivity)

/-- Eqs. (14)-(15): the control field `b(t) = Omega_b e` on one interval. -/
public noncomputable def controlField (tau : ℝ) (e : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun j => larmorFrequency tau * e j

/-- Eqs. (14)-(15): the squared magnitude of the control field is
`Omega_b^2` times the squared magnitude of the direction vector. -/
public theorem controlField_sq_sum (tau : ℝ) (e : Fin 3 → ℝ) :
    (∑ j, (controlField tau e j) ^ 2)
      = (larmorFrequency tau) ^ 2 * (∑ j, (e j) ^ 2) := by
  simp only [controlField, mul_pow]
  rw [Finset.mul_sum]

/-- Eqs. (14)-(15): for a unit direction `e`, the squared control-field
magnitude is `Omega_b^2`. -/
public theorem controlField_unit_sq_sum (tau : ℝ) (e : Fin 3 → ℝ)
    (he : (∑ j, (e j) ^ 2) = 1) :
    (∑ j, (controlField tau e j) ^ 2) = (larmorFrequency tau) ^ 2 := by
  rw [controlField_sq_sum, he, mul_one]

/-! ## Spin covariance and squeezing parameter (Eq. (16)) -/

/-- Eq. (16): the spin covariance matrix
`G_ij = (N/2) (<J_i J_j + J_j J_i>) - (N-1) <J_i> <J_j>`. -/
public noncomputable def spinCovariance (N : ℝ)
    (twoPoint : Fin 3 → Fin 3 → ℝ) (mean : Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  (N / 2) * (twoPoint i j + twoPoint j i) - (N - 1) * mean i * mean j

/-- Eq. (16): the spin covariance matrix is symmetric. -/
public theorem spinCovariance_symm (N : ℝ)
    (twoPoint : Fin 3 → Fin 3 → ℝ) (mean : Fin 3 → ℝ) (i j : Fin 3) :
    spinCovariance N twoPoint mean i j = spinCovariance N twoPoint mean j i := by
  simp only [spinCovariance]
  ring

/-- Eq. (16): the diagonal entries of the spin covariance matrix are
`N <J_i^2> - (N-1) <J_i>^2`. -/
public theorem spinCovariance_diag (N : ℝ)
    (twoPoint : Fin 3 → Fin 3 → ℝ) (mean : Fin 3 → ℝ) (i : Fin 3) :
    spinCovariance N twoPoint mean i i
      = N * twoPoint i i - (N - 1) * (mean i) ^ 2 := by
  simp only [spinCovariance]
  ring

/-- Eq. (16): for a spin coherent state, whose two-point functions factorize
as `n_i n_j`, the covariance matrix entries reduce to `n_i n_j`. -/
public theorem spinCovariance_factorized (N : ℝ)
    (mean : Fin 3 → ℝ) (i j : Fin 3) :
    spinCovariance N (fun a b => mean a * mean b) mean i j = mean i * mean j := by
  simp only [spinCovariance]
  ring

/-- Eq. (16): the spin-squeezing parameter `xi_T^2 = lambda_min / J^2`,
with `J = N/2`. -/
public noncomputable def spinSqueezing (N lamMin : ℝ) : ℝ :=
  lamMin / (N / 2) ^ 2

/-- Eq. (16): the spin-squeezing parameter is nonnegative for nonnegative
minimum eigenvalue. -/
public theorem spinSqueezing_nonneg (N lamMin : ℝ) (hlam : 0 ≤ lamMin) :
    0 ≤ spinSqueezing N lamMin := by
  simp only [spinSqueezing]
  exact div_nonneg hlam (sq_nonneg _)

/-- Eq. (16): for nonzero `N`, the squeezing parameter equals
`4 lambda_min / N^2`. -/
public theorem spinSqueezing_eq (N lamMin : ℝ) (hN : N ≠ 0) :
    spinSqueezing N lamMin = 4 * lamMin / N ^ 2 := by
  have hN2 : N / 2 ≠ 0 := by
    intro h
    apply hN
    linarith
  have hNsq : N ^ 2 ≠ 0 := pow_ne_zero 2 hN
  simp only [spinSqueezing]
  field_simp [hN, hN2, hNsq]
  ring

/-- Eq. (16): spin squeezing (`xi_T^2 < 1`) is equivalent to the minimum
eigenvalue lying below `J^2 = (N/2)^2`. -/
public theorem spinSqueezing_lt_one_iff (N lamMin : ℝ) (hN : 0 < N) :
    spinSqueezing N lamMin < 1 ↔ lamMin < (N / 2) ^ 2 := by
  simp only [spinSqueezing]
  rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (N / 2) ^ 2)]
  simp

/-! ## Pure-qubit fidelity bound (Sec. I) -/

/-- Sec. I (optimal-POVM fidelity benchmark): for pure qubit states the
fidelity is `F = (1 + n.m)/2`, where `n.m` is the Bloch-vector overlap. -/
public noncomputable def qubitFidelity (overlap : ℝ) : ℝ :=
  (1 + overlap) / 2

/-- Sec. I: for a Bloch-vector overlap in `[-1,1]`, the pure-qubit fidelity
lies in `[0,1]`, so the optimal-POVM ceiling is one. -/
public theorem qubitFidelity_bounds (overlap : ℝ) (hlo : -1 ≤ overlap)
    (hhi : overlap ≤ 1) :
    0 ≤ qubitFidelity overlap ∧ qubitFidelity overlap ≤ 1 := by
  constructor
  · simp only [qubitFidelity]
    linarith
  · simp only [qubitFidelity]
    linarith

/-- Sec. I: perfect Bloch-vector overlap gives unit fidelity. -/
public theorem qubitFidelity_perfect : qubitFidelity 1 = 1 := by
  norm_num [qubitFidelity]

/-- Sec. I: orthogonal Bloch vectors give zero fidelity. -/
public theorem qubitFidelity_orthogonal : qubitFidelity (-1) = 0 := by
  norm_num [qubitFidelity]

/-- Sec. I: the pure-qubit fidelity is monotone in the Bloch-vector overlap. -/
public theorem qubitFidelity_mono (a b : ℝ) (h : a ≤ b) :
    qubitFidelity a ≤ qubitFidelity b := by
  simp only [qubitFidelity]
  linarith

end

end QatlibQuantumMeasurement.Papers.SingleShotQST14
