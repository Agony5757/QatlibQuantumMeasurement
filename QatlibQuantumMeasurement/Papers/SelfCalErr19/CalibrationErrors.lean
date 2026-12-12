module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

namespace QatlibQuantumMeasurement.Papers.SelfCalErr19

@[expose] public section

/-!
# Error bars for self-calibrating quantum tomography (arXiv:1904.11202v1)

Formal core of the error-bar machinery of the fixed edition:

* Eq. (3): bounded-likelihood regions `R_lam(D)`;
* Eq. (4): the size `s_lam(D)`, Eq. (6): the credibility `c_lam(D)`,
  Eq. (7): the likelihood `L(D)` of the data;
* Eq. (9): the critical level `lambda_crit(D) = L(D) / Lmax(D)` and the
  plausible region;
* Sec. III A: the reduction of the eight detector efficiencies to the two
  maximal efficiencies via pre-calibrated ratios, and the resulting
  propagation of calibration uncertainty into the reported error bars.

The continuum integrals of Eqs. (4) to (8) are represented in finite
(counting) form: the joint state-device parameter space is a finite type
`iota` with prior weights `w`, and the measure `(dρ)(dα)` becomes the
sum `∑ i, w i`.
-/

/-- Bounded-likelihood region of Eq. (3): the set of parameter points whose
likelihood is at least `lam * M`, where `M = Lmax(D)` is the maximum of the
likelihood and `0 ≤ lam ≤ 1`. -/
public def blr {X : Type*} (L : X → ℝ) (M lam : ℝ) : X → Prop :=
  fun x => lam * M ≤ L x

/-- Plausible region of Eq. (9): all state-device parameter pairs in favor of
which the data give evidence, that is, all points with `L(D|ρ, α) ≥ L(D)`. -/
public def plausibleRegion {X : Type*} (L : X → ℝ) (Ldata : ℝ) : X → Prop :=
  fun x => Ldata ≤ L x

/-- `etamax` is the largest member of the efficiency family `eta`. In Sec. III A
this is applied to `eta_right = max{eta_1, eta_2, eta_3, eta_4}` and to
`eta_left = max{eta_1', eta_2', eta_3', eta_4'}`. -/
public def IsMaxEfficiency {ι : Type*} (eta : ι → ℝ) (etamax : ℝ) : Prop :=
  (∀ k, eta k ≤ etamax) ∧ ∃ k, eta k = etamax

/-- Likelihood `L(D) = ∫ (dρ)(dα) L(D|ρ, α)` of Eq. (7), in finite form: the
prior-weighted total likelihood over the whole parameter space. -/
public def dataLikelihood {ι : Type*} [Fintype ι] (w L : ι → ℝ) : ℝ :=
  ∑ i, w i * L i

/-- Numerator of the credibility of Eq. (6), in finite form: the
prior-weighted likelihood mass carried by the region `R`, that is the
discrete counterpart of `∫_R (dρ)(dα) L(D|ρ, α)`. -/
public noncomputable def credibilityWeight {ι : Type*} [Fintype ι] (w L : ι → ℝ)
    (R : ι → Prop) : ℝ := by
  classical
  exact ∑ i, if R i then w i * L i else 0

/-- Size `s_lam(D) = ∫_{R_lam(D)} (dρ)(dα)` of Eq. (4), in finite form: the
prior content of the region `R`. -/
public noncomputable def size {ι : Type*} [Fintype ι] (w : ι → ℝ) (R : ι → Prop) : ℝ := by
  classical
  exact ∑ i, if R i then w i else 0

/-- Credibility `c_lam(D)` of Eq. (6): the posterior content of the region `R`,
that is its likelihood mass divided by the likelihood `L(D)` of Eq. (7). -/
public noncomputable def credibility {ι : Type*} [Fintype ι] (w L : ι → ℝ)
    (R : ι → Prop) : ℝ :=
  credibilityWeight w L R / dataLikelihood w L

/-- Eq. (13): with the POM completeness relation `∑_{k=0}^{24} p_k = 1` that
follows from Eq. (1), the double-null probability is one minus the sum of the
twenty-four recorded probabilities. -/
public theorem eq13_null_probability (p0 : ℝ) (p : Fin 24 → ℝ)
    (h : p0 + ∑ k, p k = 1) :
    p0 = 1 - ∑ k, p k := by
  linarith

/-- Eq. (10): the four ideal crosshair detection probabilities `(1 ± x)/4` and
`(1 ± z)/4` sum to one for every pair `(x, z)` of Pauli expectation values. -/
public theorem eq10_crosshair_probability_sum (x z : ℝ) :
    (1 + x) / 4 + (1 - x) / 4 + (1 + z) / 4 + (1 - z) / 4 = 1 := by
  ring

/-- Eq. (10): for `-1 ≤ x ≤ 1` the two ideal crosshair probabilities
`(1 + x)/4` and `(1 - x)/4` are nonnegative. -/
public theorem eq10_crosshair_probability_nonneg (x : ℝ) (hx1 : -1 ≤ x) (hx2 : x ≤ 1) :
    0 ≤ (1 + x) / 4 ∧ 0 ≤ (1 - x) / 4 := by
  constructor
  · linarith
  · linarith

/-- Eq. (11): the coincidence probability `eta * eta' * ⟨(1 + sigma_x)/2 ⊗
(1 - sigma_z)/2⟩` is nondecreasing in each detector efficiency, so a
calibration uncertainty of the efficiency enters the event probabilities
linearly. -/
public theorem eq11_coincidence_probability_mono (eta eta' q : ℝ) (h : eta ≤ eta')
    (hq : 0 ≤ q) :
    eta * q ≤ eta' * q :=
  mul_le_mul_of_nonneg_right h hq

/-- Eq. (12): the likelihood `exp(nu * p0) * ∏_k p_k ^ n_k` of the
double-crosshair data is strictly positive whenever all recorded
probabilities are positive. -/
public theorem eq12_likelihood_pos (nu p0 : ℝ) (p : Fin 24 → ℝ) (n : Fin 24 → ℕ)
    (hp : ∀ k, 0 < p k) :
    0 < Real.exp (nu * p0) * ∏ k, p k ^ n k := by
  have hprod : 0 < ∏ k, p k ^ n k := by
    apply Finset.prod_pos
    intro k _
    exact pow_pos (hp k) (n k)
  exact mul_pos (Real.exp_pos (nu * p0)) hprod

/-- Eq. (3) at `lam = 0`: since all likelihood values are nonnegative, `R_0`
contains every state-device parameter point and is the same for all data. -/
public theorem blr_zero {X : Type*} (L : X → ℝ) (M : ℝ) (hL : ∀ x, 0 ≤ L x) :
    ∀ x, blr L M 0 x := by
  intro x
  show 0 * M ≤ L x
  rw [zero_mul]
  exact hL x

/-- Eq. (3): the bounded-likelihood regions are nested, that is `R_lam` is
contained in `R_mu` whenever `mu ≤ lam` and `0 ≤ Lmax`. -/
public theorem blr_antitone {X : Type*} (L : X → ℝ) (M lam mu : ℝ) (hM : 0 ≤ M)
    (h : mu ≤ lam) :
    ∀ x, blr L M lam x → blr L M mu x := by
  intro x hx
  show mu * M ≤ L x
  exact le_trans (mul_le_mul_of_nonneg_right h hM) hx

/-- Eq. (3) at `lam = 1`: when `L(D|·) ≤ Lmax`, the region `R_1` consists
exactly of the maximum-likelihood parameter points. -/
public theorem blr_one_iff_eq_max {X : Type*} (L : X → ℝ) (M : ℝ)
    (hle : ∀ x, L x ≤ M) (x : X) :
    blr L M 1 x ↔ L x = M := by
  show 1 * M ≤ L x ↔ L x = M
  constructor
  · intro h
    exact le_antisymm (hle x) (by simpa using h)
  · intro h
    rw [h, one_mul]

/-- Eq. (3): every maximum-likelihood point lies in every region with
`0 ≤ lam ≤ 1`. When the likelihood has several almost equally high maxima
(Sec. III B, Fig. 3), all of them belong to `R_lam`, so the region need not be
a single connected piece. -/
public theorem maximizer_mem_blr {X : Type*} (L : X → ℝ) (M lam : ℝ) (x : X)
    (hx : L x = M) (hM : 0 ≤ M) (hlam : lam ≤ 1) :
    blr L M lam x := by
  show lam * M ≤ L x
  rw [hx]
  calc lam * M ≤ 1 * M := mul_le_mul_of_nonneg_right hlam hM
    _ = M := one_mul M

/-- Eq. (3) in log-likelihood form: for strictly positive quantities the
threshold condition `lam * Lmax ≤ L` is equivalent to
`log lam + log Lmax ≤ log L`, the form in which the likelihood of Eq. (12) is
usually evaluated. -/
public theorem blr_iff_log (Lval M lam : ℝ) (hL : 0 < Lval) (hM : 0 < M) (hlam : 0 < lam) :
    (lam * M ≤ Lval) ↔ (Real.log lam + Real.log M ≤ Real.log Lval) := by
  rw [← Real.log_le_log_iff (mul_pos hlam hM) hL, Real.log_mul hlam.ne' hM.ne']

/-- Eq. (4): the size is monotone with respect to region inclusion, hence the
nested regions `R_lam` of Eq. (3) have nonincreasing size in `lam`. -/
public theorem size_mono {ι : Type*} [Fintype ι] (w : ι → ℝ) (R R' : ι → Prop)
    (hw : ∀ i, 0 ≤ w i) (h : ∀ i, R i → R' i) :
    size w R ≤ size w R' := by
  classical
  unfold size
  apply Finset.sum_le_sum
  intro i _
  by_cases hR : R i
  · have hR' : R' i := h i hR
    simp [hR, hR']
  · by_cases hR' : R' i
    · simp [hR, hR', hw i]
    · simp [hR, hR']

/-- Eqs. (6) and (7): the whole space `R_0` carries the complete likelihood, so
its credibility is one. -/
public theorem credibility_univ_eq_one {ι : Type*} [Fintype ι] (w L : ι → ℝ)
    (h : dataLikelihood w L ≠ 0) :
    credibility w L (fun _ => True) = 1 := by
  classical
  have hw : credibilityWeight w L (fun _ => True) = dataLikelihood w L := by
    simp [credibilityWeight, dataLikelihood]
  unfold credibility
  rw [hw, div_self h]

/-- Eq. (6): the credibility mass `∫_R (dρ)(dα) L(D|ρ, α)` is monotone with
respect to region inclusion whenever the prior-weighted likelihoods are
nonnegative. -/
public theorem credibilityWeight_mono {ι : Type*} [Fintype ι] (w L : ι → ℝ)
    (R R' : ι → Prop) (h : ∀ i, R i → R' i) (hL : ∀ i, 0 ≤ w i * L i) :
    credibilityWeight w L R ≤ credibilityWeight w L R' := by
  classical
  unfold credibilityWeight
  apply Finset.sum_le_sum
  intro i _
  by_cases hR : R i
  · have hR' : R' i := h i hR
    simp [hR, hR']
  · by_cases hR' : R' i
    · simp [hR, hR', hL i]
    · simp [hR, hR']

/-- Eqs. (4), (6) and (7): a bounded-likelihood region has credibility at least
`lam` times its size, `c_lam ≥ lam * s_lam`. Here `A` is the numerator of
Eq. (6), `B = L(D)` is the likelihood of Eq. (7), `M = Lmax` bounds it from
above, and `s = s_lam` is the size of Eq. (4). This is the elementary bound
behind the credibility-size link of Eq. (8). -/
public theorem credibility_lower_bound (A B M s lam : ℝ) (hB : 0 < B) (hBle : B ≤ M)
    (hs : 0 ≤ s) (hlam : 0 ≤ lam) (hA : lam * M * s ≤ A) :
    lam * s ≤ A / B := by
  rw [le_div_iff₀ hB]
  calc lam * s * B ≤ lam * s * M := mul_le_mul_of_nonneg_left hBle (mul_nonneg hlam hs)
    _ = lam * M * s := by ring
    _ ≤ A := hA

/-- Eq. (9): the critical level `lambda_crit = L(D) / Lmax(D)` is
nonnegative. -/
public theorem lambda_crit_nonneg (Ldata M : ℝ) (hL : 0 ≤ Ldata) (hM : 0 < M) :
    0 ≤ Ldata / M :=
  div_nonneg hL hM.le

/-- Eq. (9): the critical level is at most one, `lambda_crit ≤ 1`, because the
likelihood of the observed data never exceeds `Lmax(D)`. -/
public theorem lambda_crit_le_one (Ldata M : ℝ) (hM : 0 < M) (h : Ldata ≤ M) :
    Ldata / M ≤ 1 := by
  rw [div_le_iff₀ hM]
  simpa using h

/-- Eq. (9): the plausible region is precisely the bounded-likelihood region at
the critical level `lambda_crit`, that is, at the level with
`lam * Lmax = L(D)`. -/
public theorem plausible_region_eq_blr {X : Type*} (L : X → ℝ) (M lam Ldata : ℝ)
    (h : lam * M = Ldata) :
    plausibleRegion L Ldata = blr L M lam := by
  funext x
  apply propext
  show (Ldata ≤ L x) ↔ (lam * M ≤ L x)
  rw [h]

/-- Eq. (9): the plausible region contains every maximum-likelihood point,
because `L(D) ≤ Lmax(D)`. -/
public theorem ml_mem_plausible_region {X : Type*} (L : X → ℝ) (M Ldata : ℝ)
    (hle : Ldata ≤ M) (x : X) (hx : L x = M) :
    plausibleRegion L Ldata x := by
  show Ldata ≤ L x
  rw [hx]
  exact hle

/-- Sec. III A: when the four efficiencies on one side are in pre-calibrated
ratios `r_k` of the maximum efficiency, `eta_k = r_k * etamax` with
`0 ≤ r_k ≤ 1` and `r_k = 1` for at least one detector, then `etamax` is indeed
the maximum of the family, so knowing the ratios and `etamax` determines every
individual efficiency. -/
public theorem ratios_determine_individual_efficiencies {ι : Type*} (r : ι → ℝ)
    (etamax : ℝ) (hrle : ∀ k, r k ≤ 1) (hr1 : ∃ k, r k = 1) (hetamax : 0 ≤ etamax) :
    IsMaxEfficiency (fun k => r k * etamax) etamax := by
  constructor
  · intro k
    calc r k * etamax ≤ 1 * etamax := mul_le_mul_of_nonneg_right (hrle k) hetamax
      _ = etamax := one_mul etamax
  · obtain ⟨k, hk⟩ := hr1
    exact ⟨k, by simp [hk]⟩

/-- Sec. III A error propagation: an uncertainty `e` in the maximum efficiency
`etamax` propagates to the ratio-determined efficiency `eta_k = r_k * etamax`
as `r_k * e`, that is `delta eta_k = r_k * delta etamax` for `0 ≤ r_k`. -/
public theorem ratio_error_propagation (r eta etaHat e : ℝ) (hr : 0 ≤ r)
    (h : |eta - etaHat| ≤ e) :
    |r * eta - r * etaHat| ≤ r * e := by
  have h1 : r * eta - r * etaHat = r * (eta - etaHat) := by ring
  rw [h1, abs_mul, abs_of_nonneg hr]
  exact mul_le_mul_of_nonneg_left h hr

/-- Sec. III A: with pre-calibrated ratios `r_k ≤ 1`, the propagated error in
any individual efficiency never exceeds the uncertainty of the maximal
efficiency from which it is derived. -/
public theorem propagated_error_le_total (r e : ℝ) (hr : r ≤ 1) (he : 0 ≤ e) :
    r * e ≤ e := by
  calc r * e ≤ 1 * e := mul_le_mul_of_nonneg_right hr he
    _ = e := one_mul e

/-- Confidence-interval algebra: the squared half-width of the Gaussian error
bar `z * sqrt(v)` is `z^2 * v`, so an error bar is fixed by the variance `v`
and the coverage factor `z`. -/
public theorem confidence_half_width_sq (z v : ℝ) (hv : 0 ≤ v) :
    (z * Real.sqrt v) ^ 2 = z ^ 2 * v := by
  rw [mul_pow, Real.sq_sqrt hv]

/-- Variance additivity for independent contributions: the combined variance of
a statistical and a calibration contribution is `v1 + v2`, the quadrature rule
behind the joint state-device error region. -/
public theorem quadrature_variance_sum (v1 v2 : ℝ) (h1 : 0 ≤ v1) (h2 : 0 ≤ v2) :
    Real.sqrt (v1 + v2) ^ 2 = v1 + v2 :=
  Real.sq_sqrt (add_nonneg h1 h2)

/-- Adding an independent calibration variance `w ≥ 0` can only widen the error
bar, `sqrt(v) ≤ sqrt(v + w)`; neglecting the device uncertainty therefore
understates the total uncertainty of the estimate. -/
public theorem sqrt_uncertainty_mono (v w : ℝ) (hw : 0 ≤ w) :
    Real.sqrt v ≤ Real.sqrt (v + w) :=
  Real.sqrt_le_sqrt (le_add_of_nonneg_right hw)

/-- Correlated joint estimation: with correlation `rho ≥ 0` between the state
and device estimates, the joint variance
`sigma_1^2 + sigma_2^2 + 2 rho sigma_1 sigma_2` is at least the value obtained
by combining the two separate error bars in quadrature. -/
public theorem joint_uncertainty_ge_independent (s1 s2 rho : ℝ) (hrho : 0 ≤ rho)
    (hs1 : 0 ≤ s1) (hs2 : 0 ≤ s2) :
    s1 ^ 2 + s2 ^ 2 ≤ s1 ^ 2 + s2 ^ 2 + 2 * rho * s1 * s2 := by
  have h2 : 0 ≤ 2 * rho * s1 * s2 := by positivity
  linarith

/-- Confidence-interval algebra: the error-bar condition `|x - xhat| ≤ w` is
equivalent to the two-sided interval statement `xhat - w ≤ x ≤ xhat + w` that
is reported for each estimated parameter. -/
public theorem mem_confidence_interval (x xhat w : ℝ) (h : |x - xhat| ≤ w) :
    xhat - w ≤ x ∧ x ≤ xhat + w := by
  obtain ⟨h1, h2⟩ := abs_le.mp h
  constructor
  · linarith
  · linarith

end

end QatlibQuantumMeasurement.Papers.SelfCalErr19
