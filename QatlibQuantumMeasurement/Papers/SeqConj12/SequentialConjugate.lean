module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-!
# Sequential measurement of conjugate variables (1205.1238v1)

Algebraic core of A. Di Lorenzo, *Sequential measurement of conjugate variables
as an alternative to tomography*, arXiv:1205.1238v1.

Formalized content:

* Eq. (5): factorization of the readout characteristic function into the system
  quasi-characteristic function at the backaction-attenuated argument and the
  detector characteristic function, with additivity of detector cumulants.
* Eq. (9): the joint quasi-characteristic function of the system and the two
  probes, including the two order-dependent shift vectors `δ`.
* Eq. (10): the measured joint characteristic function for both measurement
  orders (`Q` then `K`, and `K` then `Q`), and the exact inversion that
  reconstructs the system factor.
* Eqs. (11)-(12): the mixed Gaussian probe state and its explicit
  quasi-characteristic function, including the two probe arguments
  `j_{Q,K} = (0, φ_K)` and `j_{K,Q} = (-φ_Q, 0)`.
-/

namespace QatlibQuantumMeasurement.Papers.SeqConj12

@[expose] public section

/-! ## Eq. (5): readout characteristic function and cumulant additivity -/

/-- Eq. (5): the characteristic function of the readout distribution factorizes
as `Z(χ) = Z_S(λ χ) Z_i(χ)`, the system quasi-characteristic function sampled at
the backaction-attenuated argument `λ χ` times the detector characteristic
function. -/
public def readoutChar (Zs Zi : ℝ → ℝ) (lam : ℝ) (χ : ℝ) : ℝ :=
  Zs (lam * χ) * Zi χ

/-- Eq. (5) at `χ = 0`: the readout characteristic function is normalized,
`Z(0) = Z_S(0) Z_i(0)`, since the attenuation leaves the origin fixed. -/
public theorem readoutChar_zero (Zs Zi : ℝ → ℝ) (lam : ℝ) :
    readoutChar Zs Zi lam 0 = Zs 0 * Zi 0 := by
  simp [readoutChar]

/-- Sequential use of Eq. (5): a measurement of strength `λ₁` followed by one of
strength `λ₂` attenuates the system factor by the product `λ₂ λ₁`, while the two
detector factors multiply. -/
public theorem readoutChar_compose (Zs Zi1 Zi2 : ℝ → ℝ) (lam1 lam2 : ℝ) (χ : ℝ) :
    readoutChar (readoutChar Zs Zi1 lam1) Zi2 lam2 χ
      = Zs ((lam2 * lam1) * χ) * (Zi1 (lam2 * χ) * Zi2 χ) := by
  unfold readoutChar
  have harg : lam1 * (lam2 * χ) = (lam2 * lam1) * χ := by ring
  rw [harg]
  ring

/-- Eq. (5) implies that the detector contribution to the cumulants is simply
additive: the logarithm of the readout characteristic function is the sum of the
logarithms of the system and detector factors. -/
public theorem readoutChar_log (Zs Zi : ℝ → ℝ) (lam χ : ℝ)
    (hZs : Zs (lam * χ) ≠ 0) (hZi : Zi χ ≠ 0) :
    Real.log (readoutChar Zs Zi lam χ) = Real.log (Zs (lam * χ)) + Real.log (Zi χ) := by
  unfold readoutChar
  rw [Real.log_mul hZs hZi]

/-- Eq. (5) for two detectors in sequence: the log characteristic function is
the system term at the twice-attenuated argument plus the two detector terms, so
that the cumulants of the two detectors are additive. -/
public theorem readoutChar_log_two (Zs Zi1 Zi2 : ℝ → ℝ) (lam1 lam2 χ : ℝ)
    (hZs : Zs ((lam2 * lam1) * χ) ≠ 0) (h1 : Zi1 (lam2 * χ) ≠ 0)
    (h2 : Zi2 χ ≠ 0) :
    Real.log (readoutChar (readoutChar Zs Zi1 lam1) Zi2 lam2 χ)
      = Real.log (Zs ((lam2 * lam1) * χ)) + Real.log (Zi1 (lam2 * χ))
        + Real.log (Zi2 χ) := by
  rw [readoutChar_compose, Real.log_mul hZs (mul_ne_zero h1 h2), Real.log_mul h1 h2]
  ring

/-- Truncated system cumulant generating function to second order,
`K_S(χ) = κ₁ χ + κ₂ χ² / 2`; its derivatives at zero are the first two
cumulants entering Eq. (5). -/
public noncomputable def cumulantPoly (k1 k2 : ℝ) (χ : ℝ) : ℝ :=
  k1 * χ + k2 * (χ * χ) / 2

/-- Backaction attenuation of the cumulants: evaluating the cumulant polynomial
at the attenuated argument `λ χ` rescales the first cumulant by `λ` and the
second by `λ²`, i.e. `κ_m → λ^m κ_m`. -/
public theorem cumulantPoly_attenuate (k1 k2 lam χ : ℝ) :
    cumulantPoly k1 k2 (lam * χ) = cumulantPoly (lam * k1) (lam * lam * k2) χ := by
  unfold cumulantPoly
  ring

/-- Two sequential attenuations compose: `λ₁` followed by `λ₂` acts as the single
attenuation `λ₂ λ₁` on the cumulants, so attenuation factors multiply. -/
public theorem cumulantPoly_attenuate_compose (k1 k2 lam1 lam2 χ : ℝ) :
    cumulantPoly (lam1 * k1) (lam1 * lam1 * k2) (lam2 * χ)
      = cumulantPoly ((lam2 * lam1) * k1) ((lam2 * lam1) * (lam2 * lam1) * k2) χ := by
  unfold cumulantPoly
  ring

/-- A vanishing attenuation `λ = 0` erases the system cumulants: the readout then
carries no information about the system, the extreme weak-coupling case of
Eq. (5). -/
public theorem cumulantPoly_zero_attenuation (k1 k2 χ : ℝ) :
    cumulantPoly k1 k2 (0 * χ) = 0 := by
  unfold cumulantPoly
  simp

/-- A unit attenuation `λ = 1` leaves the system cumulants unchanged, the ideal
unit-coupling case of Eq. (5). -/
public theorem cumulantPoly_unit_attenuation (k1 k2 χ : ℝ) :
    cumulantPoly k1 k2 (1 * χ) = cumulantPoly k1 k2 χ := by
  simp

/-- Eq. (5) at second-cumulant order: the measured variance is the attenuated
system variance `λ² σ_S²` plus the detector variance `σ_i²`. -/
public def measuredVariance (lam varS varI : ℝ) : ℝ :=
  lam * lam * varS + varI

/-- Detector contributions to the second cumulant are additive, as stated after
Eq. (5): two detectors add their variances to the attenuated system variance. -/
public theorem measuredVariance_add_detector (lam varS varI1 varI2 : ℝ) :
    measuredVariance lam varS (varI1 + varI2)
      = measuredVariance lam varS varI1 + varI2 := by
  unfold measuredVariance
  ring

/-- The measured variance of Eq. (5) is nonnegative for nonnegative system and
detector variances. -/
public theorem measuredVariance_nonneg {lam varS varI : ℝ} (hS : 0 ≤ varS)
    (hI : 0 ≤ varI) : 0 ≤ measuredVariance lam varS varI := by
  unfold measuredVariance
  have h1 : 0 ≤ lam * lam := mul_self_nonneg lam
  have h2 : 0 ≤ lam * lam * varS := mul_nonneg h1 hS
  linarith

/-- With vanishing attenuation `λ = 0` the measured variance is the detector
variance alone, the weak-coupling limit of Eq. (5). -/
public theorem measuredVariance_zero_attenuation (varS varI : ℝ) :
    measuredVariance 0 varS varI = varI := by
  unfold measuredVariance
  ring

/-- With unit attenuation `λ = 1` the measured variance is the sum of the system
and detector variances, the unit-coupling case of Eq. (5). -/
public theorem measuredVariance_unit_attenuation (varS varI : ℝ) :
    measuredVariance 1 varS varI = varS + varI := by
  unfold measuredVariance
  ring

/-! ## Eq. (9): joint quasi-characteristic function and the shift vector `δ` -/

/-- The shift vector `δ = (-k, q + φ_K)` of Eq. (9) in the case where `Q` is
measured first. -/
public def deltaFirst (k q φK : ℝ) : ℝ × ℝ :=
  (-k, q + φK)

/-- The shift vector `δ = (-k - φ_Q, q)` of Eq. (9) in the case where `Q` is
measured second. -/
public def deltaSecond (k q φQ : ℝ) : ℝ × ℝ :=
  (-k - φQ, q)

/-- Eq. (9): the joint quasi-characteristic function of the system and the two
probes factorizes as `Z_S(q + φ_K, k + φ_Q) Z_i(φ, j + δ)`, where the shift `δ`
depends on the measurement order. -/
public def jointQC (Zs : ℝ → ℝ → ℝ) (Zi : ℝ → ℝ → ℝ → ℝ → ℝ)
    (q k φK φQ jK jQ : ℝ) (d : ℝ × ℝ) : ℝ :=
  Zs (q + φK) (k + φQ) * Zi φK φQ (jK + d.1) (jQ + d.2)

/-- Eq. (9) with the `Q`-first shift `δ = (-k, q + φ_K)`: the probe factor is
evaluated at `(j_K - k, j_Q + q + φ_K)`. -/
public theorem jointQC_first (Zs : ℝ → ℝ → ℝ) (Zi : ℝ → ℝ → ℝ → ℝ → ℝ)
    (q k φK φQ jK jQ : ℝ) :
    jointQC Zs Zi q k φK φQ jK jQ (deltaFirst k q φK)
      = Zs (q + φK) (k + φQ) * Zi φK φQ (jK - k) (jQ + (q + φK)) := by
  simp [jointQC, deltaFirst, sub_eq_add_neg]

/-- Eq. (9) with the `K`-first shift `δ = (-k - φ_Q, q)`: the probe factor is
evaluated at `(j_K - k - φ_Q, j_Q + q)`. -/
public theorem jointQC_second (Zs : ℝ → ℝ → ℝ) (Zi : ℝ → ℝ → ℝ → ℝ → ℝ)
    (q k φK φQ jK jQ : ℝ) :
    jointQC Zs Zi q k φK φQ jK jQ (deltaSecond k q φQ)
      = Zs (q + φK) (k + φQ) * Zi φK φQ (jK + (-k - φQ)) (jQ + q) := by
  simp [jointQC, deltaSecond]

/-! ## Eq. (10): the measured joint characteristic function -/

/-- Eq. (10), upper line, derived from Eq. (9): setting `q = 0`, `k = 0`,
`j = 0` turns the `Q`-first shift into `j_{Q,K} = (0, φ_K)`, so the measured
function is `Z_S(φ_K, φ_Q) Z_i(φ_K, φ_Q; 0, φ_K)`. -/
public theorem eq10_first (Zs : ℝ → ℝ → ℝ) (Zi : ℝ → ℝ → ℝ → ℝ → ℝ) (φK φQ : ℝ) :
    jointQC Zs Zi 0 0 φK φQ 0 0 (deltaFirst 0 0 φK)
      = Zs φK φQ * Zi φK φQ 0 φK := by
  simp [jointQC, deltaFirst]

/-- Eq. (10), lower line, derived from Eq. (9): the `K`-first ordering gives the
probe argument `j_{K,Q} = (-φ_Q, 0)`, so the measured function is
`Z_S(φ_K, φ_Q) Z_i(φ_K, φ_Q; -φ_Q, 0)`. -/
public theorem eq10_second (Zs : ℝ → ℝ → ℝ) (Zi : ℝ → ℝ → ℝ → ℝ → ℝ) (φK φQ : ℝ) :
    jointQC Zs Zi 0 0 φK φQ 0 0 (deltaSecond 0 0 φQ)
      = Zs φK φQ * Zi φK φQ (-φQ) 0 := by
  simp [jointQC, deltaSecond]

/-- Data of the reconstruction problem of Eq. (10): the measured joint
characteristic function `Z`, the unknown system quasi-characteristic function
`Z_S`, the known probe factor `Z_i`, and the two coupling strengths `λ_K`,
`λ_Q`. -/
public structure ReconData where
  Z : ℝ → ℝ → ℝ
  Zs : ℝ → ℝ → ℝ
  Zi : ℝ → ℝ → ℝ → ℝ → ℝ
  lamK : ℝ
  lamQ : ℝ

/-- The factorization statement of Eq. (10), upper line (`Q` measured first,
then `K`): `Z(φ_K, φ_Q) = Z_S(λ_K φ_K, λ_Q φ_Q) Z_i(φ_K, φ_Q; 0, φ_K)`. -/
public def ReconData.FactorizesFirst (D : ReconData) : Prop :=
  ∀ φK φQ, D.Z φK φQ = D.Zs (D.lamK * φK) (D.lamQ * φQ) * D.Zi φK φQ 0 φK

/-- The factorization statement of Eq. (10), lower line (`K` measured first,
then `Q`): `Z(φ_K, φ_Q) = Z_S(λ_K φ_K, λ_Q φ_Q) Z_i(φ_K, φ_Q; -φ_Q, 0)`. -/
public def ReconData.FactorizesSecond (D : ReconData) : Prop :=
  ∀ φK φQ, D.Z φK φQ = D.Zs (D.lamK * φK) (D.lamQ * φQ) * D.Zi φK φQ (-φQ) 0

/-- Eq. (10), upper line, inverted: dividing the measured joint characteristic
function by the known probe factor recovers the system quasi-characteristic
function at the attenuated arguments `(λ_K φ_K, λ_Q φ_Q)`, valid wherever the
probe factor is nonzero. -/
public theorem reconstruct_first (D : ReconData) (h : D.FactorizesFirst)
    (hZi : ∀ φK φQ, D.Zi φK φQ 0 φK ≠ 0) (φK φQ : ℝ) :
    D.Zs (D.lamK * φK) (D.lamQ * φQ)
      = D.Z φK φQ / D.Zi φK φQ 0 φK := by
  rw [h φK φQ]
  rw [mul_div_assoc, div_self (hZi φK φQ), mul_one]

/-- Eq. (10), lower line, inverted: the same reconstruction applied to the
`K`-first ordering, with the probe argument `j_{K,Q} = (-φ_Q, 0)`. -/
public theorem reconstruct_second (D : ReconData) (h : D.FactorizesSecond)
    (hZi : ∀ φK φQ, D.Zi φK φQ (-φQ) 0 ≠ 0) (φK φQ : ℝ) :
    D.Zs (D.lamK * φK) (D.lamQ * φQ)
      = D.Z φK φQ / D.Zi φK φQ (-φQ) 0 := by
  rw [h φK φQ]
  rw [mul_div_assoc, div_self (hZi φK φQ), mul_one]

/-- Eq. (10) at `φ_K = φ_Q = 0`: given the normalizations `Z_S(0, 0) = 1` and
`Z_i(0, 0; 0, 0) = 1`, the measured joint characteristic function is normalized,
`Z(0, 0) = 1`, i.e. the joint probability integrates to one. -/
public theorem eq10_normalized (D : ReconData) (h : D.FactorizesFirst)
    (hZs : D.Zs 0 0 = 1) (hZi : D.Zi 0 0 0 0 = 1) :
    D.Z 0 0 = 1 := by
  rw [h 0 0, mul_zero, mul_zero, hZs, hZi, one_mul]

/-- In the ideal strong-measurement regime, where the probe factor vanishes
whenever `j ≠ 0` (the paper's `Z_i = δ_{j_K,0} δ_{j_Q,0}`), the `Q`-first
measured function of Eq. (10) vanishes for `φ_K ≠ 0`, so the inversion fails and
the strong limit cannot be used for reconstruction. -/
public theorem strong_probe_blind_first (D : ReconData) (h : D.FactorizesFirst)
    (hStrong : ∀ φK φQ jK jQ, (jK ≠ 0 ∨ jQ ≠ 0) → D.Zi φK φQ jK jQ = 0)
    (φK φQ : ℝ) (hK : φK ≠ 0) :
    D.Z φK φQ = 0 := by
  rw [h φK φQ, hStrong φK φQ 0 φK (Or.inr hK), mul_zero]

/-- In the ideal strong-measurement regime, the `K`-first measured function of
Eq. (10) vanishes for `φ_Q ≠ 0` because the probe argument `j_{K,Q} = (-φ_Q, 0)`
is nonzero, so the lower line is blind exactly where the upper line is not. -/
public theorem strong_probe_blind_second (D : ReconData) (h : D.FactorizesSecond)
    (hStrong : ∀ φK φQ jK jQ, (jK ≠ 0 ∨ jQ ≠ 0) → D.Zi φK φQ jK jQ = 0)
    (φK φQ : ℝ) (hQ : φQ ≠ 0) :
    D.Z φK φQ = 0 := by
  rw [h φK φQ, hStrong φK φQ (-φQ) 0 (Or.inl (neg_ne_zero.mpr hQ)), mul_zero]

/-! ## Eqs. (11)-(12): mixed Gaussian probe and its explicit factor -/

/-- Eq. (11): the mixed Gaussian probe state in the mean and difference
variables `J̄_a` and `j_a`, `exp(-Σ_a [J̄_a²/(2 Δ_a²) + j_a²/(2 δ_a²)])`; the
positive prefactor `1/(2π Δ_K Δ_Q)` is omitted. -/
public noncomputable def probeState (DeltaK DeltaQ deltaK deltaQ JK JQ jK jQ : ℝ) : ℝ :=
  Real.exp (-(JK * JK / (2 * DeltaK * DeltaK) + jK * jK / (2 * deltaK * deltaK)
            + JQ * JQ / (2 * DeltaQ * DeltaQ) + jQ * jQ / (2 * deltaQ * deltaQ)))

/-- Eq. (11) defines a positive weight, as required of a density matrix in the
`J̄`, `j` variables. -/
public theorem probeState_pos (DeltaK DeltaQ deltaK deltaQ JK JQ jK jQ : ℝ) :
    0 < probeState DeltaK DeltaQ deltaK deltaQ JK JQ jK jQ :=
  Real.exp_pos _

/-- Eq. (11) never vanishes, so the Gaussian probe weight is everywhere
strictly positive. -/
public theorem probeState_ne_zero (DeltaK DeltaQ deltaK deltaQ JK JQ jK jQ : ℝ) :
    probeState DeltaK DeltaQ deltaK deltaQ JK JQ jK jQ ≠ 0 :=
  (probeState_pos DeltaK DeltaQ deltaK deltaQ JK JQ jK jQ).ne'

/-- Eq. (12): the quasi-characteristic function of the mixed Gaussian probe,
`Z_i(φ, j) = exp(-Σ_a [φ_a² Δ_a²/2 + j_a²/(2 δ_a²)])`, with the sum over
`a = K, Q` written out. -/
public noncomputable def probeGauss (DeltaK DeltaQ deltaK deltaQ φK φQ jK jQ : ℝ) : ℝ :=
  Real.exp (-(φK * φK * DeltaK * DeltaK / 2 + jK * jK / (2 * deltaK * deltaK)
            + φQ * φQ * DeltaQ * DeltaQ / 2 + jQ * jQ / (2 * deltaQ * deltaQ)))

/-- Single-probe axis factor of Eq. (12):
`exp(-(φ_a² Δ_a²/2 + j_a²/(2 δ_a²)))`. -/
public noncomputable def probeAxis (Delta delta φ j : ℝ) : ℝ :=
  Real.exp (-(φ * φ * Delta * Delta / 2 + j * j / (2 * delta * delta)))

/-- Eq. (12) is strictly positive for all probe parameters and arguments. -/
public theorem probeGauss_pos (DeltaK DeltaQ deltaK deltaQ φK φQ jK jQ : ℝ) :
    0 < probeGauss DeltaK DeltaQ deltaK deltaQ φK φQ jK jQ :=
  Real.exp_pos _

/-- Eq. (12) never vanishes; consequently the probe factor of Eq. (10) can
always be divided out for Gaussian probes, at any finite measurement strength. -/
public theorem probeGauss_ne_zero (DeltaK DeltaQ deltaK deltaQ φK φQ jK jQ : ℝ) :
    probeGauss DeltaK DeltaQ deltaK deltaQ φK φQ jK jQ ≠ 0 :=
  (probeGauss_pos DeltaK DeltaQ deltaK deltaQ φK φQ jK jQ).ne'

/-- The single-probe axis factor of Eq. (12) is strictly positive. -/
public theorem probeAxis_pos (Delta delta φ j : ℝ) :
    0 < probeAxis Delta delta φ j :=
  Real.exp_pos _

/-- The single-probe axis factor of Eq. (12) never vanishes. -/
public theorem probeAxis_ne_zero (Delta delta φ j : ℝ) :
    probeAxis Delta delta φ j ≠ 0 :=
  (probeAxis_pos Delta delta φ j).ne'

/-- Eq. (12) at vanishing arguments: `Z_i(0, 0) = 1`, the normalization of the
Gaussian probe factor used in Eq. (10). -/
public theorem probeGauss_zero (DeltaK DeltaQ deltaK deltaQ : ℝ) :
    probeGauss DeltaK DeltaQ deltaK deltaQ 0 0 0 0 = 1 := by
  simp [probeGauss]

/-- Eq. (12) factorizes over the two probes: the Gaussian factor is the product
of its `K`-axis and `Q`-axis factors `probeAxis`. -/
public theorem probeGauss_factor (DeltaK DeltaQ deltaK deltaQ φK φQ jK jQ : ℝ) :
    probeGauss DeltaK DeltaQ deltaK deltaQ φK φQ jK jQ
      = probeAxis DeltaK deltaK φK jK * probeAxis DeltaQ deltaQ φQ jQ := by
  unfold probeGauss probeAxis
  rw [← Real.exp_add]
  congr 1
  ring

/-- Eq. (12) evaluated at the `Q`-first probe argument `j_{Q,K} = (0, φ_K)` of
Eq. (10): the shift `φ_K` occupies the `Q`-probe slot, so the coherence scale
`δ_Q` enters the exponent. -/
public theorem probeGauss_jQK (DeltaK DeltaQ deltaK deltaQ φK φQ : ℝ) :
    probeGauss DeltaK DeltaQ deltaK deltaQ φK φQ 0 φK
      = Real.exp (-(φK * φK * DeltaK * DeltaK / 2
          + φQ * φQ * DeltaQ * DeltaQ / 2 + φK * φK / (2 * deltaQ * deltaQ))) := by
  unfold probeGauss
  congr 1
  ring

/-- Eq. (12) evaluated at the `K`-first probe argument `j_{K,Q} = (-φ_Q, 0)` of
Eq. (10): the shift `-φ_Q` occupies the `K`-probe slot, so the coherence scale
`δ_K` enters the exponent. -/
public theorem probeGauss_jKQ (DeltaK DeltaQ deltaK deltaQ φK φQ : ℝ) :
    probeGauss DeltaK DeltaQ deltaK deltaQ φK φQ (-φQ) 0
      = Real.exp (-(φK * φK * DeltaK * DeltaK / 2 + φQ * φQ / (2 * deltaK * deltaK)
          + φQ * φQ * DeltaQ * DeltaQ / 2)) := by
  unfold probeGauss
  congr 1
  ring

/-- Eq. (12) in logarithmic form: the log of the Gaussian probe factor is the
negative sum of the two axis exponents, so its cumulants split additively
between the two probes, as stated after Eq. (5). -/
public theorem probeGauss_log (DeltaK DeltaQ deltaK deltaQ φK φQ jK jQ : ℝ) :
    Real.log (probeGauss DeltaK DeltaQ deltaK deltaQ φK φQ jK jQ)
      = -(φK * φK * DeltaK * DeltaK / 2 + jK * jK / (2 * deltaK * deltaK)
          + φQ * φQ * DeltaQ * DeltaQ / 2 + jQ * jQ / (2 * deltaQ * deltaQ)) := by
  unfold probeGauss
  rw [Real.log_exp]

/-- Inverse of the `Q`-first Gaussian probe factor of Eq. (12):
`1/Z_i(φ_K, φ_Q; 0, φ_K)` equals `exp(+φ_K² Δ_K²/2 + φ_Q² Δ_Q²/2
+ φ_K²/(2 δ_Q²))`, which is what multiplies the measured function in Eq. (10)
during reconstruction. -/
public theorem probeGauss_inv_jQK (DeltaK DeltaQ deltaK deltaQ φK φQ : ℝ) :
    (probeGauss DeltaK DeltaQ deltaK deltaQ φK φQ 0 φK)⁻¹
      = Real.exp (φK * φK * DeltaK * DeltaK / 2
          + φQ * φQ * DeltaQ * DeltaQ / 2 + φK * φK / (2 * deltaQ * deltaQ)) := by
  rw [probeGauss_jQK, Real.exp_neg, inv_inv]

/-- Eq. (10) with the Gaussian probe of Eq. (12), upper line: the measured joint
characteristic function is the system factor at the attenuated arguments times
the explicit Gaussian probe factor at `j_{Q,K} = (0, φ_K)`. -/
public theorem eq10_gauss (Zs : ℝ → ℝ → ℝ) (Z : ℝ → ℝ → ℝ)
    (lamK lamQ DeltaK DeltaQ deltaK deltaQ : ℝ)
    (h : ∀ φK φQ, Z φK φQ = Zs (lamK * φK) (lamQ * φQ)
      * probeGauss DeltaK DeltaQ deltaK deltaQ φK φQ 0 φK)
    (φK φQ : ℝ) :
    Z φK φQ = Zs (lamK * φK) (lamQ * φQ)
      * Real.exp (-(φK * φK * DeltaK * DeltaK / 2
          + φQ * φQ * DeltaQ * DeltaQ / 2 + φK * φK / (2 * deltaQ * deltaQ))) := by
  rw [h φK φQ, probeGauss_jQK]

/-- Exact state-parameter inversion for Gaussian probes (Eq. (10) divided by
Eq. (12)): multiplying the measured joint characteristic function by the
inverse probe factor returns the system quasi-characteristic function,
`Z_S(λ_K φ_K, λ_Q φ_Q)`, at every `(φ_K, φ_Q)`. -/
public theorem reconstruct_first_gauss (D : ReconData)
    (DeltaK DeltaQ deltaK deltaQ : ℝ)
    (hZi : ∀ φK φQ, D.Zi φK φQ 0 φK
      = probeGauss DeltaK DeltaQ deltaK deltaQ φK φQ 0 φK)
    (h : D.FactorizesFirst) (φK φQ : ℝ) :
    D.Zs (D.lamK * φK) (D.lamQ * φQ)
      = D.Z φK φQ * Real.exp (φK * φK * DeltaK * DeltaK / 2
          + φQ * φQ * DeltaQ * DeltaQ / 2 + φK * φK / (2 * deltaQ * deltaQ)) := by
  have hz : ∀ φK φQ, D.Zi φK φQ 0 φK ≠ 0 := by
    intro a b
    rw [hZi a b]
    exact probeGauss_ne_zero DeltaK DeltaQ deltaK deltaQ a b 0 a
  rw [reconstruct_first D h hz φK φQ, hZi φK φQ, div_eq_mul_inv,
    probeGauss_inv_jQK]

end

end QatlibQuantumMeasurement.Papers.SeqConj12
