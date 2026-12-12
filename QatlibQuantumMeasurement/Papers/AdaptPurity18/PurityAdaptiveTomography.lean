module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-!
# Adaptive tomography of qubits: purity versus statistical fluctuations

Algebraic core of arXiv:1805.04808v1 (A. Zhang, Y. Zhang, F. Xu, L. Li and
L. Zhang).  The file formalizes the Bloch-vector parametrization of a qubit
state (Eq. (3)), the four SIC-POVM outcome probabilities (Eq. (5)) and their
purity signature (Eq. (21)), the binomial error bars (Eq. (8)), the Bloch `z`
variance (Eq. (9)) with its uniform bound, the Pauli-vector infidelity
(Eq. (10)) and its pure-state simplifications (Eqs. (11)-(13)), and the
maximum-likelihood effective length (Eqs. (20)-(22)).
-/

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.AdaptPurity18

/-- Bloch vector `(sx, sy, sz)` of a single qubit, so that the state is
`rho = (1 + s . sigma)/2` (Eq. (3)). -/
public structure BlochVector where
  sx : ℝ
  sy : ℝ
  sz : ℝ

namespace BlochVector

/-- Squared Bloch radius `s^2 = sx^2 + sy^2 + sz^2`. -/
public def normSq (v : BlochVector) : ℝ := v.sx ^ 2 + v.sy ^ 2 + v.sz ^ 2

/-- Bloch radius `s = |s|`. -/
public noncomputable def radius (v : BlochVector) : ℝ := Real.sqrt v.normSq

/-- Purity `Tr(rho^2) = (1 + s^2)/2` of the state with Bloch vector `v`. -/
public noncomputable def purity (v : BlochVector) : ℝ := (1 + v.normSq) / 2

/-- The squared Bloch radius is the squared length of the Bloch vector. -/
public theorem radius_sq (v : BlochVector) : v.radius ^ 2 = v.normSq := by
  unfold radius
  exact Real.sq_sqrt (by
    unfold normSq
    positivity)

/-- The purity is at least `1/2`, the purity of the maximally mixed state. -/
public theorem purity_ge_half (v : BlochVector) : 1 / 2 ≤ v.purity := by
  have h : 0 ≤ v.normSq := by
    unfold normSq
    positivity
  unfold purity
  linarith

/-- Inside the Bloch ball `s^2 ≤ 1` the purity is at most one. -/
public theorem purity_le_one {v : BlochVector} (h : v.normSq ≤ 1) : v.purity ≤ 1 := by
  unfold purity
  linarith

/-- A pure state with `s = 1` has unit purity. -/
public theorem purity_pure : purity ⟨0, 0, 1⟩ = 1 := by
  norm_num [purity, normSq]

/-- The purity deficit is half the squared radial gap,
`1 - Tr(rho^2) = (1 - s^2)/2`, the quantity entering the square-root term of
Eq. (10). -/
public theorem one_sub_purity (v : BlochVector) : 1 - v.purity = (1 - v.normSq) / 2 := by
  unfold purity
  ring

end BlochVector

/-- SIC-POVM outcome probability `p_0 = (1 + s_z)/4`, Eq. (5). -/
public noncomputable def sicP0 (v : BlochVector) : ℝ := (1 + v.sz) / 4

/-- SIC-POVM outcome probability `p_1 = (1 + (2 sqrt 2 / 3) s_x - s_z/3)/4`,
Eq. (5). -/
public noncomputable def sicP1 (v : BlochVector) : ℝ :=
  (1 + (2 * Real.sqrt 2 / 3) * v.sx - v.sz / 3) / 4

/-- SIC-POVM outcome probability
`p_2 = (1 - (sqrt 2 / 3) s_x + (sqrt 6 / 3) s_y - s_z/3)/4`, Eq. (5). -/
public noncomputable def sicP2 (v : BlochVector) : ℝ :=
  (1 - (Real.sqrt 2 / 3) * v.sx + (Real.sqrt 6 / 3) * v.sy - v.sz / 3) / 4

/-- SIC-POVM outcome probability
`p_3 = (1 - (sqrt 2 / 3) s_x - (sqrt 6 / 3) s_y - s_z/3)/4`, Eq. (5). -/
public noncomputable def sicP3 (v : BlochVector) : ℝ :=
  (1 - (Real.sqrt 2 / 3) * v.sx - (Real.sqrt 6 / 3) * v.sy - v.sz / 3) / 4

/-- Eq. (5), completeness: the four SIC-POVM outcome probabilities sum to one. -/
public theorem sic_prob_sum (v : BlochVector) :
    sicP0 v + sicP1 v + sicP2 v + sicP3 v = 1 := by
  simp only [sicP0, sicP1, sicP2, sicP3]
  ring

/-- Eq. (21), scaled form: the purity signature of the SIC-POVM statistics is
`48 * sum_i p_i^2 = 4 * (3 + s^2)`. -/
public theorem sic_prob_sq_sum_scaled (v : BlochVector) :
    48 * (sicP0 v ^ 2 + sicP1 v ^ 2 + sicP2 v ^ 2 + sicP3 v ^ 2)
      = 4 * (3 + v.normSq) := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  simp only [sicP0, sicP1, sicP2, sicP3, BlochVector.normSq]
  nlinarith [h2, h6]

/-- Eq. (21): the SIC-POVM statistics carry the purity signature
`sum_i p_i^2 = (3 + s^2)/12`. -/
public theorem sic_prob_sq_sum (v : BlochVector) :
    sicP0 v ^ 2 + sicP1 v ^ 2 + sicP2 v ^ 2 + sicP3 v ^ 2 = (3 + v.normSq) / 12 := by
  have h := sic_prob_sq_sum_scaled v
  linarith

/-- Eq. (21), monotonicity: the SIC-POVM purity signature increases with the
squared Bloch radius. -/
public theorem sic_prob_sq_sum_mono {v w : BlochVector} (h : v.normSq ≤ w.normSq) :
    sicP0 v ^ 2 + sicP1 v ^ 2 + sicP2 v ^ 2 + sicP3 v ^ 2
      ≤ sicP0 w ^ 2 + sicP1 w ^ 2 + sicP2 w ^ 2 + sicP3 w ^ 2 := by
  rw [sic_prob_sq_sum v, sic_prob_sq_sum w]
  linarith

/-- Eq. (5) at `s = 0`: all four SIC-POVM outcomes of the maximally mixed state
are equiprobable. -/
public theorem sic_prob_mixed :
    sicP0 ⟨0, 0, 0⟩ = 1 / 4 ∧ sicP1 ⟨0, 0, 0⟩ = 1 / 4 ∧
      sicP2 ⟨0, 0, 0⟩ = 1 / 4 ∧ sicP3 ⟨0, 0, 0⟩ = 1 / 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [sicP0, sicP1, sicP2, sicP3]

/-- Eq. (21) at `s = 0`: the maximally mixed state saturates the noise floor
`sum_i p_i^2 = 1/4`. -/
public theorem sic_prob_sq_sum_mixed :
    sicP0 ⟨0, 0, 0⟩ ^ 2 + sicP1 ⟨0, 0, 0⟩ ^ 2 + sicP2 ⟨0, 0, 0⟩ ^ 2
      + sicP3 ⟨0, 0, 0⟩ ^ 2 = 1 / 4 := by
  have h := sic_prob_sq_sum (⟨0, 0, 0⟩ : BlochVector)
  norm_num [BlochVector.normSq] at h
  exact h

/-- Eq. (9) at the antiparallel configuration `s_z = -1`: the outcome `p_0`
vanishes, which is the optimal SIC-POVM strategy. -/
public theorem sicP0_antiparallel : sicP0 ⟨0, 0, -1⟩ = 0 := by
  simp [sicP0]

/-- Eq. (8): standard deviation `Delta p = sqrt (p (1 - p)/N)` of the empirical
frequency of an outcome of probability `p` in `N` trials. -/
public noncomputable def binomSd (p N : ℝ) : ℝ := Real.sqrt (p * (1 - p) / N)

/-- Eq. (8), squared form: `(Delta p)^2 = p (1 - p)/N`. -/
public theorem binomSd_sq {p N : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hN : 0 < N) :
    binomSd p N ^ 2 = p * (1 - p) / N := by
  have h1 : 0 ≤ 1 - p := by linarith
  have h2 : 0 ≤ p * (1 - p) / N := div_nonneg (mul_nonneg hp0 h1) (le_of_lt hN)
  unfold binomSd
  exact Real.sq_sqrt h2

/-- Eq. (8) at `p = 0`: an outcome that never occurs carries no fluctuation. -/
public theorem binomSd_zero (N : ℝ) : binomSd 0 N = 0 := by
  unfold binomSd
  simp

/-- Eq. (9): squared statistical uncertainty of the Bloch `z` component
reconstructed from the `p_0` frequency, `(Delta s_z)^2 = (1 + s_z)(3 - s_z)/N`. -/
public noncomputable def blochZVarSq (sz N : ℝ) : ℝ := (1 + sz) * (3 - sz) / N

/-- Eq. (9) in the form printed in the paper:
`(Delta s_z)^2 = (4/N)(1 - ((1 - s_z)/2)^2)`. -/
public theorem blochZVarSq_eq_paper (sz N : ℝ) :
    blochZVarSq sz N = 4 / N * (1 - ((1 - sz) / 2) ^ 2) := by
  unfold blochZVarSq
  ring

/-- Optimal antiparallel configuration: at `s_z = -1` the variance of Eq. (9)
vanishes because `p_0 = 0`. -/
public theorem blochZVarSq_antiparallel (N : ℝ) : blochZVarSq (-1) N = 0 := by
  unfold blochZVarSq
  simp

/-- Eq. (9) is nonnegative on the Bloch ball `-1 ≤ s_z ≤ 1`. -/
public theorem blochZVarSq_nonneg (sz N : ℝ) (hsz0 : -1 ≤ sz) (hsz1 : sz ≤ 1) (hN : 0 < N) :
    0 ≤ blochZVarSq sz N := by
  have ha : 0 ≤ 1 + sz := by linarith
  have hb : 0 ≤ 3 - sz := by linarith
  unfold blochZVarSq
  exact div_nonneg (mul_nonneg ha hb) (le_of_lt hN)

/-- Bloch-radius variance bound: the `z` variance of Eq. (9) never exceeds
`4/N`. -/
public theorem blochZVarSq_le (sz N : ℝ) (hN : 0 < N) : blochZVarSq sz N ≤ 4 / N := by
  have hfac : 0 ≤ 4 - (1 + sz) * (3 - sz) := by nlinarith [sq_nonneg (1 - sz)]
  have heq : 4 / N - blochZVarSq sz N = (4 - (1 + sz) * (3 - sz)) / N := by
    unfold blochZVarSq
    ring
  have hdiv : 0 ≤ (4 - (1 + sz) * (3 - sz)) / N := div_nonneg hfac (le_of_lt hN)
  linarith

/-- Pauli-vector infidelity, Eq. (10):
`1 - F = (1/2)(1 - s . s_est - sqrt(1 - s^2) sqrt(1 - s_est^2))`. -/
public noncomputable def infidelity (s sEst dot : ℝ) : ℝ :=
  (1 / 2) * (1 - dot - Real.sqrt (1 - s ^ 2) * Real.sqrt (1 - sEst ^ 2))

/-- Eq. (10) for a pure target and a pure estimate: the square-root term
vanishes and `1 - F = (1/2)(1 - cos theta)`. -/
public theorem infidelity_pure (cosTheta : ℝ) :
    infidelity 1 1 cosTheta = (1 / 2) * (1 - cosTheta) := by
  simp [infidelity]

/-- Eq. (13): with the geometric angle between the true and the estimated Bloch
vector, the pure-state infidelity is `(1/2)(1 - cos theta)`. -/
public theorem infidelity_pure_cos (theta : ℝ) :
    infidelity 1 1 (Real.cos theta) = (1 / 2) * (1 - Real.cos theta) :=
  infidelity_pure (Real.cos theta)

/-- Eqs. (11) and (13), exact form for unit Bloch vectors: the infidelity is one
quarter of the squared displacement, `1 - F = |delta s|^2/4`. -/
public theorem infidelity_pure_eq_dist_sq (sx sy sz tx ty tz : ℝ)
    (hs : sx ^ 2 + sy ^ 2 + sz ^ 2 = 1) (ht : tx ^ 2 + ty ^ 2 + tz ^ 2 = 1) :
    (1 / 2) * (1 - (sx * tx + sy * ty + sz * tz))
      = ((sx - tx) ^ 2 + (sy - ty) ^ 2 + (sz - tz) ^ 2) / 4 := by
  nlinarith [hs, ht]

/-- Eq. (12): perturbation split of the pure-state infidelity,
`1 - F = (1/2)(1 - s . s) + (1/2) s . delta s` with `delta s = s - s_est`. -/
public theorem infidelity_split (sx sy sz dx dy dz : ℝ) :
    (1 / 2) * (1 - (sx * (sx - dx) + sy * (sy - dy) + sz * (sz - dz)))
      = (1 / 2) * (1 - (sx ^ 2 + sy ^ 2 + sz ^ 2))
        + (1 / 2) * (sx * dx + sy * dy + sz * dz) := by
  ring

/-- Risk comparison, linear branch (Eq. (12)): a radial displacement `eps` along
the true Bloch direction produces `1 - F = eps/2`, first order in `eps`. -/
public theorem infidelity_radial (eps : ℝ) : (1 / 2) * (1 - (1 - eps)) = eps / 2 := by
  ring

/-- Risk comparison, quadratic branch (Eqs. (11) and (13)): a tangential unit
displacement produces `1 - F = |delta s|^2/4`, second order in the displacement. -/
public theorem infidelity_tangential (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) :
    (1 / 2) * (1 - b) = (a ^ 2 + (1 - b) ^ 2) / 4 := by
  nlinarith [h]

/-- Second-order model behind Eqs. (13) and (22): with
`cos theta = 1 - theta^2/2` the infidelity is `theta^2/4`. -/
public theorem infidelity_quadratic_model (theta : ℝ) :
    (1 / 2) * (1 - (1 - theta ^ 2 / 2)) = theta ^ 2 / 4 := by
  ring

/-- Adaptive `O(1/N)` scaling (Eq. (13)): a squared displacement bounded by `c/N`
bounds the pure-state infidelity by `(c/N)/4`, i.e. `c/(4N)`. -/
public theorem infidelity_scaling {c N d2 : ℝ} (hd : d2 ≤ c / N) : d2 / 4 ≤ c / N / 4 := by
  linarith

/-- Difference-of-squares form of the purity gap in Eq. (10):
`1 - s^2 = (1 - s)(1 + s)`. -/
public theorem purity_gap (s : ℝ) : 1 - s ^ 2 = (1 - s) * (1 + s) := by
  ring

/-- Nearly-pure regime of Eq. (10): for `s = 1 - eps` the purity gap is
`1 - s^2 = eps (2 - eps)`, which is `2 eps` to first order, so the square-root
term of Eq. (10) scales like `sqrt eps`. -/
public theorem purity_gap_factor (eps : ℝ) : 1 - (1 - eps) ^ 2 = eps * (2 - eps) := by
  ring

/-- Eq. (21): multinomial second moment of the SIC-POVM frequencies.  With
`sum_i p_i^2 = (3 + s^2)/12`, the summed empirical second moment
`1/N + ((N - 1)/N) sum_i p_i^2` equals `(3 + s^2)/12 + ((9 - s^2)/12)/N`. -/
public theorem multinomial_second_moment (s N : ℝ) (hN : N ≠ 0) :
    1 / N + (N - 1) / N * ((3 + s ^ 2) / 12)
      = (3 + s ^ 2) / 12 + ((9 - s ^ 2) / 12) / N := by
  field_simp
  ring

/-- Effective squared Bloch radius after maximum-likelihood compression,
Eqs. (20) and (21): `s_eff^2 = s^2 + (9 - s^2)/N`. -/
public noncomputable def effSq (s N : ℝ) : ℝ := s ^ 2 + (9 - s ^ 2) / N

/-- Eqs. (20) and (21): the effective squared radius written through the summed
multinomial second moment `M = sum_i <p_i^2>` as `12 M - 3`. -/
public theorem effSq_eq_twelve (s N : ℝ) :
    effSq s N = 12 * ((3 + s ^ 2) / 12 + ((9 - s ^ 2) / 12) / N) - 3 := by
  unfold effSq
  ring

/-- Eqs. (20) and (21) for a pure state: `s_eff^2 = 1 + 8/N`. -/
public theorem effSq_pure (N : ℝ) : effSq 1 N = 1 + 8 / N := by
  unfold effSq
  ring

/-- Eq. (22): squared MLE discrepancy angle in the optimal SIC-POVM
configuration, `theta^2 = (9 - s^2)/(4N)`. -/
public noncomputable def thetaSq (s N : ℝ) : ℝ := (9 - s ^ 2) / 4 / N

/-- Eq. (22) at a pure state: `theta^2 = 2/N`. -/
public theorem thetaSq_pure (N : ℝ) : thetaSq 1 N = 2 / N := by
  unfold thetaSq
  ring

/-- Eq. (22): the optimal-configuration infidelity of a pure state is `1/(2N)`,
since `1 - F = theta^2/4` with `theta^2 = 2/N`. -/
public theorem infidelity_pure_optimal (N : ℝ) : thetaSq 1 N / 4 = 1 / 2 / N := by
  unfold thetaSq
  ring

end QatlibQuantumMeasurement.Papers.AdaptPurity18
