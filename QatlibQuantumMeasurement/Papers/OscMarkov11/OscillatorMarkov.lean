module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.OscMarkov11

/-- A point of oscillator phase space, stored as the real and imaginary parts of the
characteristic-function argument beta. -/
public structure PhasePoint where
  re : ℝ
  im : ℝ

/-- Eq. (13): for the harmonic coupling (12) and the interaction time t_n = 2 pi n / Omega,
the reconstruction point is xi(g_{r,phi}, t_n) = n r e^{i phi}, represented by its real and
imaginary parts. -/
public noncomputable def xiHarmonic (n r phi : ℝ) : PhasePoint :=
  ⟨n * r * Real.cos phi, n * r * Real.sin phi⟩

/-- Eq. (13), real part: Re xi(g_{r,phi}, t_n) = n r cos phi. -/
public theorem xiHarmonic_re (n r phi : ℝ) :
    (xiHarmonic n r phi).re = n * r * Real.cos phi := rfl

/-- Eq. (13), imaginary part: Im xi(g_{r,phi}, t_n) = n r sin phi. -/
public theorem xiHarmonic_im (n r phi : ℝ) :
    (xiHarmonic n r phi).im = n * r * Real.sin phi := rfl

/-- Eq. (13): the squared modulus of the reconstruction point is |xi|^2 = (n r)^2, so the
phase-space reach grows linearly with the number n of mechanical periods. -/
public theorem xiHarmonic_normSq (n r phi : ℝ) :
    (xiHarmonic n r phi).re ^ 2 + (xiHarmonic n r phi).im ^ 2 = (n * r) ^ 2 := by
  simp only [xiHarmonic_re, xiHarmonic_im]
  calc
    (n * r * Real.cos phi) ^ 2 + (n * r * Real.sin phi) ^ 2
        = (n * r) ^ 2 * (Real.cos phi ^ 2 + Real.sin phi ^ 2) := by ring
    _ = (n * r) ^ 2 := by
      have h : Real.cos phi ^ 2 + Real.sin phi ^ 2 = 1 := by
        rw [add_comm, Real.sin_sq_add_cos_sq]
      rw [h, mul_one]

/-- Eq. (13): for fixed r > 0 the squared reach |xi|^2 = (n r)^2 is strictly increasing in
the number n of periods, matching the inversion choice (n - 1) r_max <= |xi| < n r_max. -/
public theorem xiHarmonic_normSq_strictMono {n r phi : ℝ} (hn : 0 ≤ n) (hr : 0 < r) :
    (xiHarmonic n r phi).re ^ 2 + (xiHarmonic n r phi).im ^ 2
      < (xiHarmonic (n + 1) r phi).re ^ 2 + (xiHarmonic (n + 1) r phi).im ^ 2 := by
  simp only [xiHarmonic_normSq, mul_pow]
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  have hn2 : n ^ 2 < (n + 1) ^ 2 := by
    have h : (n + 1) ^ 2 = n ^ 2 + (2 * n + 1) := by ring
    rw [h]
    have hpos : 0 < 2 * n + 1 := by linarith
    linarith
  exact mul_lt_mul_of_pos_right hn2 hr2

/-- Eq. (13): the inversion of Eq. (9) is not unique: any two parameter choices with the same
product n r give the same reconstruction point n r e^{i phi}. -/
public theorem xiHarmonic_eq_of_amplitude_eq {n1 r1 n2 r2 phi : ℝ}
    (h : n1 * r1 = n2 * r2) :
    (xiHarmonic n1 r1 phi).re = (xiHarmonic n2 r2 phi).re ∧
      (xiHarmonic n1 r1 phi).im = (xiHarmonic n2 r2 phi).im := by
  constructor
  · simp only [xiHarmonic_re]
    rw [h]
  · simp only [xiHarmonic_im]
    rw [h]

/-- Eq. (10): the damping exponent f(g,t) = gamma t + Delta (1 - e^{-kappa t}) |mu(g,t)|^2
+ kappa Delta times the integral of |mu(g,s)|^2, with the two mu-functionals of Eq. (11)
supplied as `muSq` and `muInt`. -/
public noncomputable def dampingExponent (gamma Delta kappa t muSq muInt : ℝ) : ℝ :=
  gamma * t + Delta * (1 - Real.exp (-(kappa * t))) * muSq + kappa * Delta * muInt

/-- Eq. (10): for nonnegative gamma, Delta, kappa, t, |mu|^2 and the integrated |mu|^2, the
damping exponent is nonnegative. -/
public theorem dampingExponent_nonneg {gamma Delta kappa t muSq muInt : ℝ}
    (hgamma : 0 ≤ gamma) (hDelta : 0 ≤ Delta) (hkappa : 0 ≤ kappa) (ht : 0 ≤ t)
    (hmuSq : 0 ≤ muSq) (hmuInt : 0 ≤ muInt) :
    0 ≤ dampingExponent gamma Delta kappa t muSq muInt := by
  have hkt : 0 ≤ kappa * t := mul_nonneg hkappa ht
  have hdecay : 0 ≤ 1 - Real.exp (-(kappa * t)) := by
    have h : Real.exp (-(kappa * t)) ≤ Real.exp 0 :=
      Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_zero] at h
    linarith
  unfold dampingExponent
  have h1 : 0 ≤ gamma * t := mul_nonneg hgamma ht
  have h2 : 0 ≤ Delta * (1 - Real.exp (-(kappa * t))) * muSq :=
    mul_nonneg (mul_nonneg hDelta hdecay) hmuSq
  have h3 : 0 ≤ kappa * Delta * muInt := mul_nonneg (mul_nonneg hkappa hDelta) hmuInt
  linarith

/-- Eq. (10): at zero interaction time the damping exponent vanishes when the mu-integral is
empty. -/
public theorem dampingExponent_zero_time (gamma Delta kappa muSq : ℝ) :
    dampingExponent gamma Delta kappa 0 muSq 0 = 0 := by
  unfold dampingExponent
  simp

/-- Eq. (10) at kappa = 0: only the qubit dephasing term gamma t survives. -/
public theorem dampingExponent_zero_kappa (gamma Delta t muSq muInt : ℝ) :
    dampingExponent gamma Delta 0 t muSq muInt = gamma * t := by
  unfold dampingExponent
  simp

/-- Eq. (10): the damping exponent is nondecreasing in Delta = Nm + 1/2, so heating the
oscillator environment increases the damping. -/
public theorem dampingExponent_mono_Delta {gamma kappa t muSq muInt Delta1 Delta2 : ℝ}
    (hD : Delta1 ≤ Delta2) (hkappa : 0 ≤ kappa) (ht : 0 ≤ t)
    (hmuSq : 0 ≤ muSq) (hmuInt : 0 ≤ muInt) :
    dampingExponent gamma Delta1 kappa t muSq muInt ≤
      dampingExponent gamma Delta2 kappa t muSq muInt := by
  have hkt : 0 ≤ kappa * t := mul_nonneg hkappa ht
  have hdecay : 0 ≤ 1 - Real.exp (-(kappa * t)) := by
    have h : Real.exp (-(kappa * t)) ≤ Real.exp 0 :=
      Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_zero] at h
    linarith
  have hcoef : 0 ≤ (1 - Real.exp (-(kappa * t))) * muSq + kappa * muInt :=
    add_nonneg (mul_nonneg hdecay hmuSq) (mul_nonneg hkappa hmuInt)
  have hf : ∀ D : ℝ, dampingExponent gamma D kappa t muSq muInt
      = gamma * t + D * ((1 - Real.exp (-(kappa * t))) * muSq + kappa * muInt) := by
    intro D
    unfold dampingExponent
    ring
  rw [hf Delta1, hf Delta2]
  linarith [mul_le_mul_of_nonneg_right hD hcoef]

/-- Eq. (10): the damping exponent is nondecreasing in gamma = Gamma1 (Nq + 1/2) + 2 Gamma2
for t >= 0. -/
public theorem dampingExponent_mono_gamma {gamma1 gamma2 Delta kappa t muSq muInt : ℝ}
    (hg : gamma1 ≤ gamma2) (ht : 0 ≤ t) :
    dampingExponent gamma1 Delta kappa t muSq muInt ≤
      dampingExponent gamma2 Delta kappa t muSq muInt := by
  unfold dampingExponent
  have h : gamma1 * t ≤ gamma2 * t := mul_le_mul_of_nonneg_right hg ht
  linarith

/-- Eq. (8): the decoherence damping factor e^{-f} multiplying the characteristic function. -/
public noncomputable def dampingFactor (f : ℝ) : ℝ :=
  Real.exp (-f)

/-- Eq. (8): the damping factor e^{-f} is strictly positive for every damping exponent f. -/
public theorem dampingFactor_pos (f : ℝ) : 0 < dampingFactor f := by
  unfold dampingFactor
  exact Real.exp_pos (-f)

/-- Eq. (8): for a nonnegative damping exponent f the damping factor is at most one, so
decoherence can only suppress the measured characteristic function. -/
public theorem dampingFactor_le_one {f : ℝ} (hf : 0 ≤ f) : dampingFactor f ≤ 1 := by
  unfold dampingFactor
  have h : Real.exp (-f) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
  simpa using h

/-- Eq. (8): the measured qubit readout, i.e. the sigma_x expectation plus i times the sigma_y
expectation, equals chi(xi) e^{-f}; stored componentwise. -/
public noncomputable def readout (chi : PhasePoint) (f : ℝ) : PhasePoint :=
  ⟨chi.re * dampingFactor f, chi.im * dampingFactor f⟩

/-- Eq. (8): dividing the measured readout by the damping factor e^{-f} recovers the
characteristic function chi(xi), so decoherence can be filtered out of the data. -/
public theorem readout_recover (chi : PhasePoint) (f : ℝ) :
    (readout chi f).re / dampingFactor f = chi.re ∧
      (readout chi f).im / dampingFactor f = chi.im := by
  have h : dampingFactor f ≠ 0 := ne_of_gt (dampingFactor_pos f)
  constructor
  · change chi.re * dampingFactor f / dampingFactor f = chi.re
    rw [div_eq_mul_inv, mul_assoc, mul_inv_cancel₀ h, mul_one]
  · change chi.im * dampingFactor f / dampingFactor f = chi.im
    rw [div_eq_mul_inv, mul_assoc, mul_inv_cancel₀ h, mul_one]

/-- Eq. (8): correcting the measured readout by multiplying with e^{f}, as done for
Eqs. (15) and (16). -/
public noncomputable def correctedReadout (measured : PhasePoint) (f : ℝ) : PhasePoint :=
  ⟨measured.re * Real.exp f, measured.im * Real.exp f⟩

/-- Eq. (8): multiplying the measured readout chi(xi) e^{-f} by e^{f} recovers chi(xi) exactly. -/
public theorem correctedReadout_readout (chi : PhasePoint) (f : ℝ) :
    (correctedReadout (readout chi f) f).re = chi.re ∧
      (correctedReadout (readout chi f) f).im = chi.im := by
  have hexp : dampingFactor f * Real.exp f = 1 := by
    unfold dampingFactor
    rw [← Real.exp_add]
    have h : -f + f = 0 := by ring
    rw [h, Real.exp_zero]
  constructor
  · change chi.re * dampingFactor f * Real.exp f = chi.re
    rw [mul_assoc, hexp, mul_one]
  · change chi.im * dampingFactor f * Real.exp f = chi.im
    rw [mul_assoc, hexp, mul_one]

/-- Eq. (8) at the origin: for a normalized state chi(0) = 1, the real part of the readout
at xi = 0 is e^{-f}. -/
public theorem readout_origin_re (f : ℝ) :
    (readout (⟨1, 0⟩ : PhasePoint) f).re = dampingFactor f := by
  change 1 * dampingFactor f = dampingFactor f
  rw [one_mul]

/-- Eq. (8) at the origin: for a normalized state chi(0) = 1, the imaginary part of the
readout at xi = 0 vanishes. -/
public theorem readout_origin_im (f : ℝ) :
    (readout (⟨1, 0⟩ : PhasePoint) f).im = 0 := by
  change 0 * dampingFactor f = 0
  rw [zero_mul]

/-- Eq. (8) at the origin: for chi(0) = 1, the damping exponent is recovered from the
measured readout as f = -log(e^{-f}). -/
public theorem log_readout_origin (f : ℝ) :
    -Real.log (readout (⟨1, 0⟩ : PhasePoint) f).re = f := by
  rw [readout_origin_re]
  unfold dampingFactor
  rw [Real.log_exp]
  ring

/-- The modulus |beta| = sqrt(Re beta^2 + Im beta^2) of a phase-space point, used in the
inversion of Eq. (9). -/
public noncomputable def modulus (beta : PhasePoint) : ℝ :=
  Real.sqrt (beta.re ^ 2 + beta.im ^ 2)

/-- Inversion of Eq. (9): the modulus |beta| is nonnegative. -/
public theorem modulus_nonneg (beta : PhasePoint) : 0 ≤ modulus beta := by
  unfold modulus
  exact Real.sqrt_nonneg _

/-- Inversion of Eq. (9): the squared modulus reproduces Re beta^2 + Im beta^2. -/
public theorem modulus_sq (beta : PhasePoint) :
    modulus beta ^ 2 = beta.re ^ 2 + beta.im ^ 2 := by
  unfold modulus
  exact Real.sq_sqrt (add_nonneg (sq_nonneg beta.re) (sq_nonneg beta.im))

/-- Inversion of Eq. (9): the coupling amplitude r = |beta|/n that reaches a target point of
modulus |beta| after n mechanical periods. -/
public noncomputable def inversionRadius (m n : ℝ) : ℝ :=
  m / n

/-- Inversion of Eq. (9): for n nonzero the radius r = m/n satisfies n r = m. -/
public theorem inversionRadius_mul {m n : ℝ} (hn : n ≠ 0) :
    n * inversionRadius m n = m := by
  unfold inversionRadius
  rw [div_eq_mul_inv, ← mul_assoc, mul_comm n m, mul_assoc, mul_inv_cancel₀ hn, mul_one]

/-- Inversion of Eq. (9): if beta = |beta| (cos phi, sin phi), then the harmonic coupling
with n periods and r = |beta|/n realizes xi(g_{r,phi}, t_n) = beta. -/
public theorem inversion_reconstructs {beta : PhasePoint} {n phi : ℝ} (hn : n ≠ 0)
    (hre : beta.re = modulus beta * Real.cos phi)
    (him : beta.im = modulus beta * Real.sin phi) :
    (xiHarmonic n (inversionRadius (modulus beta) n) phi).re = beta.re ∧
      (xiHarmonic n (inversionRadius (modulus beta) n) phi).im = beta.im := by
  have hnr : n * inversionRadius (modulus beta) n = modulus beta :=
    inversionRadius_mul hn
  constructor
  · rw [xiHarmonic_re, hnr, hre]
  · rw [xiHarmonic_im, hnr, him]

/-- Inversion of Eq. (9): the point produced by the inversion has squared modulus
Re beta^2 + Im beta^2. -/
public theorem inversion_modulus_sq {beta : PhasePoint} {n phi : ℝ} (hn : n ≠ 0) :
    (xiHarmonic n (inversionRadius (modulus beta) n) phi).re ^ 2 +
        (xiHarmonic n (inversionRadius (modulus beta) n) phi).im ^ 2
      = beta.re ^ 2 + beta.im ^ 2 := by
  rw [xiHarmonic_normSq]
  have hnr : n * inversionRadius (modulus beta) n = modulus beta :=
    inversionRadius_mul hn
  rw [hnr, modulus_sq]

/-- Eq. (15): the decoherence-corrected sigma_x readout expanded in powers of r = |xi|,
1 - (r^2/2) <X_theta^2> + (r^4/24) <X_theta^4> + ..., truncated to the displayed orders. -/
public noncomputable def sigmaXSeries (r x2 x4 : ℝ) : ℝ :=
  1 - r ^ 2 / 2 * x2 + r ^ 4 / 24 * x4

/-- Eq. (15): at r = 0 the corrected sigma_x expansion equals the normalized value 1. -/
public theorem sigmaXSeries_zero (x2 x4 : ℝ) : sigmaXSeries 0 x2 x4 = 1 := by
  unfold sigmaXSeries
  simp

/-- Eq. (15): the corrected sigma_x expansion is even in r, as only even moments contribute. -/
public theorem sigmaXSeries_even (r x2 x4 : ℝ) :
    sigmaXSeries (-r) x2 x4 = sigmaXSeries r x2 x4 := by
  unfold sigmaXSeries
  ring

/-- Eq. (16): the decoherence-corrected sigma_y readout expanded in powers of r = |xi|,
-r <X_theta> + (r^3/6) <X_theta^3> + ..., truncated to the displayed orders. -/
public noncomputable def sigmaYSeries (r x1 x3 : ℝ) : ℝ :=
  -(r * x1) + r ^ 3 / 6 * x3

/-- Eq. (16): at r = 0 the corrected sigma_y expansion vanishes. -/
public theorem sigmaYSeries_zero (x1 x3 : ℝ) : sigmaYSeries 0 x1 x3 = 0 := by
  unfold sigmaYSeries
  simp

/-- Eq. (16): the corrected sigma_y expansion is odd in r, as only odd moments contribute. -/
public theorem sigmaYSeries_odd (r x1 x3 : ℝ) :
    sigmaYSeries (-r) x1 x3 = -sigmaYSeries r x1 x3 := by
  unfold sigmaYSeries
  ring

end QatlibQuantumMeasurement.Papers.OscMarkov11
