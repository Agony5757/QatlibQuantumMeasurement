module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

open scoped BigOperators

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.BayesCredCert19

/-! ## Eq. (1): size as a volume fraction of the state space -/

/-- The size `S_λ` of a credible region in the sense of Eq. (1): its volume fraction
inside the quantum state space `R_0`, `S_λ = vol(R_λ) / vol(R_0)`. -/
public noncomputable def volumeFraction (volR volR0 : ℝ) : ℝ :=
  volR / volR0

/-- Eq. (1): a credible region `R_λ` contained in `R_0` has size at most one, `S_λ ≤ 1`. -/
public theorem volumeFraction_le_one {volR volR0 : ℝ} (h0 : 0 < volR0)
    (h : volR ≤ volR0) : volumeFraction volR volR0 ≤ 1 := by
  rw [volumeFraction, div_le_one h0]
  exact h

/-- Eq. (1): a region of nonnegative volume has nonnegative size, `0 ≤ S_λ`. -/
public theorem volumeFraction_nonneg {volR volR0 : ℝ} (h0 : 0 < volR0)
    (h : 0 ≤ volR) : 0 ≤ volumeFraction volR volR0 :=
  div_nonneg h (le_of_lt h0)

/-- Eq. (1): the nesting `R_{λ₂} ⊆ R_{λ₁}` for `λ₁ ≤ λ₂` gives the size inequality
`S_{λ₂} ≤ S_{λ₁}`. -/
public theorem volumeFraction_mono {v₁ v₂ v₀ : ℝ} (h0 : 0 < v₀) (h : v₂ ≤ v₁) :
    volumeFraction v₂ v₀ ≤ volumeFraction v₁ v₀ :=
  div_le_div_of_nonneg_right h h0.le

/-! ## Eq. (5): region-average quantities -/

/-- Region average `u_λ` of Eq. (5): the average of `q_{λ,l}` over the `K_smp` sampled
points of the credible region `R_λ`. -/
public noncomputable def regionAverage {ι : Type*} [Fintype ι] (q : ι → ℝ) : ℝ :=
  (∑ l, q l) / (Fintype.card ι : ℝ)

/-- Eq. (5) with a constant probe `q_λ ≡ c`: the region average returns `c`, so the RAC
normalisation `u_λ = 1` corresponds to `q_λ ≡ 1`. -/
public theorem regionAverage_const {ι : Type*} [Fintype ι] [Nonempty ι] (c : ℝ) :
    regionAverage (fun _ : ι => c) = c := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := by
    have h : Fintype.card ι ≠ 0 := Fintype.card_ne_zero
    exact_mod_cast h
  simp only [regionAverage, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- Eq. (5): the region average is additive in the probe function. -/
public theorem regionAverage_add {ι : Type*} [Fintype ι] (q₁ q₂ : ι → ℝ) :
    regionAverage (fun l => q₁ l + q₂ l) = regionAverage q₁ + regionAverage q₂ := by
  simp only [regionAverage, Finset.sum_add_distrib, add_div]

/-- Eq. (5): the region average is homogeneous in the probe function. -/
public theorem regionAverage_smul {ι : Type*} [Fintype ι] (a : ℝ) (q : ι → ℝ) :
    regionAverage (fun l => a * q l) = a * regionAverage q := by
  simp only [regionAverage]
  rw [← mul_div_assoc, ← Finset.mul_sum]

/-! ## Eq. (6): first-order change of the region average -/

/-- Eq. (6), exact difference form: when the region loses the annular quantity `dQ` from its
integral and `dS` from its size, the region average `u_λ = A_λ / S_λ` changes by
`(A dS - S dQ) / (S (S - dS))`. -/
public theorem region_average_change (A S dQ dS : ℝ) (hS : S ≠ 0)
    (hS' : S - dS ≠ 0) :
    (A - dQ) / (S - dS) - A / S = (A * dS - S * dQ) / (S * (S - dS)) := by
  field_simp
  ring

/-- Eq. (6) to first order in `(dS, dQ)`: `δu_λ = (dS/S) u_λ - dQ/S` together with the
explicit second-order remainder `dS (A dS - S dQ) / (S² (S - dS))`. -/
public theorem region_average_change_first_order (A S dQ dS : ℝ) (hS : S ≠ 0)
    (hS' : S - dS ≠ 0) :
    (A - dQ) / (S - dS) - A / S
      = (dS / S) * (A / S) - dQ / S + dS * (A * dS - S * dQ) / (S ^ 2 * (S - dS)) := by
  field_simp
  ring

/-! ## Eqs. (7)-(10): the region-average computation lemma -/

/-- The RAC lemma, Eqs. (7) and (8): if the region integral `A_λ` obeys the differentiated
Eq. (7) with its delta-function boundary term identified as `S_λ'`, and `A_λ = u_λ S_λ`,
then `(d/dλ) [(u_λ - 1) S_λ] = f(λ) u_λ S_λ`. -/
public theorem racLemma {f u S A A' S' : ℝ} (hA : A = u * S) (h7 : A' = S' + f * A) :
    A' - S' = f * u * S := by
  rw [h7, hA]
  ring

/-- Eq. (9): with the substitution `y_λ = (u_λ - 1) S_λ` and `u_λ ≠ 1`, the RAC equation
takes the logarithmic form `y_λ' = f(λ) (u_λ / (u_λ - 1)) y_λ`. -/
public theorem ySubstitution {f u S : ℝ} (hu : u ≠ 1) :
    f * (u / (u - 1)) * ((u - 1) * S) = f * u * S := by
  have h : u - 1 ≠ 0 := sub_ne_zero.mpr hu
  field_simp

/-- One Euler step of Eq. (10):
`y_{λ_{j+1}} = y_{λ_j} + f(λ_j) u_{λ_j} / (u_{λ_j} - 1) y_{λ_j}`. -/
public noncomputable def eulerStep (f u y : ℝ) : ℝ :=
  y + f * (u / (u - 1)) * y

/-- Eq. (10): a single Euler step is the multiplicative update `y ↦ (1 + f u/(u - 1)) y`. -/
public theorem eulerStep_eq_mul (f u y : ℝ) :
    eulerStep f u y = (1 + f * (u / (u - 1))) * y := by
  simp only [eulerStep]
  ring

/-- Eq. (10): for `u_λ > 1` and `f(λ) ≥ 0` one Euler step never decreases `y_λ`. -/
public theorem eulerStep_mono {f u y : ℝ} (hf : 0 ≤ f) (hu : 1 < u) (hy : 0 ≤ y) :
    y ≤ eulerStep f u y := by
  have hq : 0 ≤ u / (u - 1) := div_nonneg (by linarith) (by linarith)
  have hfy : 0 ≤ f * (u / (u - 1)) * y := mul_nonneg (mul_nonneg hf hq) hy
  simp only [eulerStep]
  linarith

/-- Eq. (10): a strictly positive `y_λ` stays strictly positive under the Euler step. -/
public theorem eulerStep_pos {f u y : ℝ} (hf : 0 ≤ f) (hu : 1 < u) (hy : 0 < y) :
    0 < eulerStep f u y := by
  have hq : 0 ≤ u / (u - 1) := div_nonneg (by linarith) (by linarith)
  have hfac : 0 < 1 + f * (u / (u - 1)) := by
    have hfy : 0 ≤ f * (u / (u - 1)) := mul_nonneg hf hq
    linarith
  rw [eulerStep_eq_mul]
  exact mul_pos hfac hy

/-! ## Eq. (2): the dual relation between size and credibility -/

/-- Discrete tail sum of the size profile, `∑_{λ' ≥ λ} S_{λ'}`, on a grid of `n` values of
`λ` indexed by `k`. -/
public def tailSum (S : ℕ → ℝ) (n k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, if k ≤ j then S j else 0

/-- Discrete credibility of Eq. (2): `C_λ = (∑_{λ' ≥ λ} S_{λ'}) / (∑_{λ'} S_{λ'})`. -/
public noncomputable def credibility (S : ℕ → ℝ) (n k : ℕ) : ℝ :=
  tailSum S n k / tailSum S n 0

/-- Eq. (2) at `λ = 0`: the full tail sum is the total sum of the size profile. -/
public theorem tailSum_zero (S : ℕ → ℝ) (n : ℕ) :
    tailSum S n 0 = ∑ j ∈ Finset.range n, S j := by
  simp [tailSum]

/-- Eq. (2) at `λ = 0`: `C_0 = 1` whenever the size profile has nonzero total sum. -/
public theorem credibility_zero (S : ℕ → ℝ) (n : ℕ) (h : tailSum S n 0 ≠ 0) :
    credibility S n 0 = 1 := by
  simp only [credibility]
  exact div_self h

/-- Eq. (2): a common rescaling of the size profile rescales every tail sum. -/
public theorem tailSum_mul (c : ℝ) (S : ℕ → ℝ) (n k : ℕ) :
    tailSum (fun j => c * S j) n k = c * tailSum S n k := by
  simp only [tailSum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  split_ifs <;> ring

/-- Eq. (2): `C_λ` is a normalised tail of the size profile, hence antitone in `λ`. -/
public theorem tailSum_antitone (S : ℕ → ℝ) (n : ℕ) (hS : ∀ j, 0 ≤ S j) {k k' : ℕ}
    (hkk' : k ≤ k') : tailSum S n k' ≤ tailSum S n k := by
  refine Finset.sum_le_sum (fun j _ => ?_)
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (le_trans hkk' h1) h2
  · exact hS j
  · exact le_rfl

/-- Eq. (2): credibility is invariant under a common rescaling of the size profile, so
`S_λ` is only needed up to an arbitrary constant multiple. -/
public theorem credibility_scale (c : ℝ) (hc : c ≠ 0) (S : ℕ → ℝ) (n k : ℕ) :
    credibility (fun j => c * S j) n k = credibility S n k := by
  have hk : tailSum (fun j => c * S j) n k = c * tailSum S n k := tailSum_mul c S n k
  have h0 : tailSum (fun j => c * S j) n 0 = c * tailSum S n 0 := tailSum_mul c S n 0
  simp only [credibility, hk, h0]
  rcases eq_or_ne (tailSum S n 0) 0 with hz | hz
  · simp [hz]
  · field_simp

/-- Eq. (2): credibility decreases as `λ` grows, since both the credible region and its
posterior mass shrink. -/
public theorem credibility_antitone (S : ℕ → ℝ) (n : ℕ) (hS : ∀ j, 0 ≤ S j)
    (hZ : 0 < tailSum S n 0) {k k' : ℕ} (hkk' : k ≤ k') :
    credibility S n k' ≤ credibility S n k :=
  div_le_div_of_nonneg_right (tailSum_antitone S n hS hkk') hZ.le

/-! ## Eqs. (3) and (4): Gaussian credible regions and hyperellipsoids -/

/-- The Gaussian log-likelihood of Eq. (3), `log L = log L_max - Q/2`, where `Q` is the
Fisher quadratic form `(r' - r_ML) · F_ML · (r' - r_ML)`. -/
public noncomputable def gaussianLogLikelihood (logLmax Q : ℝ) : ℝ :=
  logLmax - Q / 2

/-- Eq. (3): for the Gaussian likelihood, the level set `L ≥ λ L_max` is exactly the
hyperellipsoid `(r' - r_ML) · F_ML · (r' - r_ML) ≤ -2 log λ`. -/
public theorem gaussian_level_set {Lmax lam Q : ℝ} (hL : 0 < Lmax) (hlam : 0 < lam) :
    gaussianLogLikelihood (Real.log Lmax) Q ≥ Real.log (lam * Lmax) ↔
      Q ≤ -2 * Real.log lam := by
  rw [Real.log_mul (ne_of_gt hlam) (ne_of_gt hL)]
  simp only [gaussianLogLikelihood]
  constructor
  · intro h
    linarith
  · intro h
    linarith

/-- After Eq. (3): the hyperellipsoids `E_λ` are nested, `E_{λ₂} ⊆ E_{λ₁}` whenever
`λ₁ ≤ λ₂`. -/
public theorem hyperellipsoid_antitone {Q lam₁ lam₂ : ℝ} (h1 : 0 < lam₁)
    (h12 : lam₁ ≤ lam₂) (hQ : Q ≤ -2 * Real.log lam₂) : Q ≤ -2 * Real.log lam₁ := by
  have hlog : Real.log lam₁ ≤ Real.log lam₂ := Real.log_le_log h1 h12
  linarith

/-- After Eq. (4): the effective `λ'` of the truncated Case-B region is fixed by
`2 log(λ/λ') = g · F⁻¹ · g`, equivalently `log λ' = log λ - (g · F⁻¹ · g)/2`. -/
public theorem effective_lambda_log {lam lam' c : ℝ} (hlam : 0 < lam) (hlam' : 0 < lam') :
    2 * Real.log (lam / lam') = c ↔ Real.log lam' = Real.log lam - c / 2 := by
  rw [Real.log_div (ne_of_gt hlam) (ne_of_gt hlam')]
  constructor
  · intro h
    linarith
  · intro h
    linarith

/-- After Eq. (3): along a Fisher eigen-direction of eigenvalue `mu > 0`, the boundary of
`E_λ` sits at `|t| = sqrt(-2 log λ / mu)`, that is `mu t² = -2 log λ`. -/
public theorem hyperellipsoid_semiaxis {mu lam : ℝ} (hmu : 0 < mu) (hlam : 0 < lam)
    (hlam1 : lam ≤ 1) :
    mu * (Real.sqrt (-2 * Real.log lam / mu)) ^ 2 = -2 * Real.log lam := by
  have hlog : Real.log lam ≤ 0 := Real.log_nonpos hlam.le hlam1
  have hnn : 0 ≤ -2 * Real.log lam / mu := div_nonneg (by linarith) (le_of_lt hmu)
  rw [Real.sq_sqrt hnn]
  field_simp

/-- Sec. V B (Fig. 3a): the Case-A complexity carries the aspect ratio
`R_out / R_in = σ_> / σ_<`, which is at least one. -/
public theorem outer_inner_ratio_ge_one {Rout Rin : ℝ} (hRin : 0 < Rin)
    (h : Rin ≤ Rout) : 1 ≤ Rout / Rin := by
  rw [le_div_iff₀ hRin]
  linarith

/-! ## Sec. II: the state space -/

/-- Sec. II: the traceless Hermitian basis `{Ω_j}` of the `D`-dimensional state space has
`d = D² - 1` elements, the number of real parameters of a state `ρ`. -/
public theorem parameter_dimension (D : ℕ) : ((D : ℤ) ^ 2 - 1) + 1 = (D : ℤ) ^ 2 := by
  ring

/-- Sec. II: the identity operator on a `D`-dimensional space has trace `D`, the
normalisation behind the unit-trace maximally mixed state `1/D`. -/
public theorem trace_one_eq_card (D : ℕ) :
    Matrix.trace (1 : Matrix (Fin D) (Fin D) ℂ) = (D : ℂ) := by
  simp

/-! ## Sec. VI A: distance-induced size -/

/-- Distance-induced size of Sec. VI A: the region average of a distance `dist` over all
ordered pairs of points of the credible region. -/
public noncomputable def distanceInducedSize {ι : Type*} [Fintype ι] (dist : ι → ι → ℝ) : ℝ :=
  (∑ p : ι × ι, dist p.1 p.2) / (Fintype.card (ι × ι) : ℝ)

/-- Sec. VI A: a nonnegative distance induces a nonnegative size. -/
public theorem distanceInducedSize_nonneg {ι : Type*} [Fintype ι] (dist : ι → ι → ℝ)
    (h : ∀ a b, 0 ≤ dist a b) : 0 ≤ distanceInducedSize dist := by
  have hsum : 0 ≤ ∑ p : ι × ι, dist p.1 p.2 :=
    Finset.sum_nonneg (fun p _ => h p.1 p.2)
  exact div_nonneg hsum (Nat.cast_nonneg _)

/-- Sec. VI A: the zero distance induces zero size, so a point-like region has size zero. -/
public theorem distanceInducedSize_zero {ι : Type*} [Fintype ι] :
    distanceInducedSize (fun (_ _ : ι) => (0 : ℝ)) = 0 := by
  simp [distanceInducedSize]

end QatlibQuantumMeasurement.Papers.BayesCredCert19
