module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Fourier-connecting-basis tomography of pure states

Algebraic core of Wang and Li, *Adaptive Tomography Schemes for N-qubit Pure
States with Fourier Transformation*, arXiv:2008.09079v1 (fixed edition).

Contents:

* Eq. (1): amplitude and phase of one coefficient, `a e^{i θ}`, and the
  computational-basis probability `a²`.
* Eq. (5): the `C1` outcome probabilities of a level pair, their completeness,
  and the recovery of `cos` and `sin` of the phase difference.
* Eq. (16): the four-basis outcome probabilities of the earlier scheme and their
  relation to the `C1` outcomes.
* Eq. (8): the `D1` and `D2` outcome probabilities of protocol 2.
* Eq. (9): the trace identity behind the circuit implementation.
* The outcome count of the redundance analysis.
-/

namespace QatlibQuantumMeasurement.Papers.FourierPure20

open scoped Matrix

@[expose] public section

/-! ### Amplitude and phase data, Eq. (1) -/

/-- Amplitude and phase of one computational-basis coefficient, Eq. (1): the
coefficient `a_k e^{i θ_k}` is stored as the pair `(a_k, θ_k)`. -/
public structure AmpPhase where
  /-- The amplitude `a_k`, taken to be nonnegative in Eq. (1). -/
  amp : ℝ
  /-- The phase `θ_k`, an angle in radians. -/
  phase : ℝ

/-- Real part `a_k cos θ_k` of the coefficient `a_k e^{i θ_k}` of Eq. (1). -/
public noncomputable def AmpPhase.re (c : AmpPhase) : ℝ := c.amp * Real.cos c.phase

/-- Imaginary part `a_k sin θ_k` of the coefficient `a_k e^{i θ_k}` of Eq. (1). -/
public noncomputable def AmpPhase.im (c : AmpPhase) : ℝ := c.amp * Real.sin c.phase

/-- Eq. (1) together with Eq. (2): the computational-basis probability
`|⟨k|φ⟩|²` of the coefficient `a_k e^{i θ_k}` is `|a_k e^{i θ_k}|² = a_k²`,
which is how the amplitudes are read off from the basis `C0`. -/
public theorem AmpPhase.re_sq_add_im_sq (c : AmpPhase) :
    c.re ^ 2 + c.im ^ 2 = c.amp ^ 2 := by
  unfold AmpPhase.re AmpPhase.im
  simp only [mul_pow]
  rw [← mul_add, Real.cos_sq_add_sin_sq, mul_one]

/-! ### The `C1` outcomes of protocol 1, Eq. (5) -/

/-- Eq. (5): the `C1` outcome `P00` attached to the level pair with amplitudes
`a`, `b` and phases `p`, `q`. It is the Born probability `|α + β|² / 4` of the
projection of `α = a e^{i p}`, `β = b e^{i q}` onto the basis state
`|2k_f⟩ = (|2k⟩ + |2k+1⟩ + |2k ⊕ 1 + d⟩ + |2k ⊕ 2 + d⟩)/2` of Eq. (3). -/
public noncomputable def probC00 (a b p q : ℝ) : ℝ :=
  ((a * Real.cos p + b * Real.cos q) ^ 2 + (a * Real.sin p + b * Real.sin q) ^ 2) / 4

/-- Eq. (5): the `C1` outcome `P01` attached to the same level pair, i.e. the
Born probability `|α - i β|² / 4` of the projection onto
`|2k+1_f⟩ = (|2k⟩ + i|2k+1⟩ - |2k ⊕ 1 + d⟩ - i|2k ⊕ 2 + d⟩)/2` of Eq. (3). -/
public noncomputable def probC01 (a b p q : ℝ) : ℝ :=
  ((a * Real.cos p + b * Real.sin q) ^ 2 + (a * Real.sin p - b * Real.cos q) ^ 2) / 4

/-- Eq. (3): the `C1` outcome attached to
`|2k ⊕ 1 + d⟩_f = (|2k⟩ - |2k+1⟩ + |2k ⊕ 1 + d⟩ - |2k ⊕ 2 + d⟩)/2`, i.e. the
Born probability `|α - β|² / 4` of the same level pair. -/
public noncomputable def probC10 (a b p q : ℝ) : ℝ :=
  ((a * Real.cos p - b * Real.cos q) ^ 2 + (a * Real.sin p - b * Real.sin q) ^ 2) / 4

/-- Eq. (3): the `C1` outcome attached to
`|2k ⊕ 2 + d⟩_f = (|2k⟩ - i|2k+1⟩ - |2k ⊕ 1 + d⟩ + i|2k ⊕ 2 + d⟩)/2`, i.e. the
Born probability `|α + i β|² / 4` of the same level pair. -/
public noncomputable def probC11 (a b p q : ℝ) : ℝ :=
  ((a * Real.cos p - b * Real.sin q) ^ 2 + (a * Real.sin p + b * Real.cos q) ^ 2) / 4

private theorem squaredComponents (a p : ℝ) :
    (a * Real.cos p) ^ 2 + (a * Real.sin p) ^ 2 = a ^ 2 := by
  calc
    _ = a ^ 2 * (Real.sin p ^ 2 + Real.cos p ^ 2) := by ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one]

/-- Eq. (5), first line: `P00 = a²/4 + b²/4 + (a b/2) cos(θ_b - θ_a)`. -/
public theorem probC00_eq (a b p q : ℝ) :
    probC00 a b p q = a ^ 2 / 4 + b ^ 2 / 4 + a * b / 2 * Real.cos (q - p) := by
  unfold probC00
  rw [Real.cos_sub q p]
  nlinarith [squaredComponents a p, squaredComponents b q]

/-- Eq. (5), second line: `P01 = a²/4 + b²/4 + (a b/2) sin(θ_b - θ_a)`. -/
public theorem probC01_eq (a b p q : ℝ) :
    probC01 a b p q = a ^ 2 / 4 + b ^ 2 / 4 + a * b / 2 * Real.sin (q - p) := by
  unfold probC01
  rw [Real.sin_sub q p]
  nlinarith [squaredComponents a p, squaredComponents b q]

/-- Eq. (5): `P00` is a probability, hence nonnegative. -/
public theorem probC00_nonneg (a b p q : ℝ) : 0 ≤ probC00 a b p q := by
  unfold probC00
  positivity

/-- Eq. (5): `P01` is a probability, hence nonnegative. -/
public theorem probC01_nonneg (a b p q : ℝ) : 0 ≤ probC01 a b p q := by
  unfold probC01
  positivity

/-- Eqs. (3) and (5): the four `C1` outcomes attached to one level pair are
complete, i.e. they add up to the squared norm `a² + b²` of the pair. This is the
algebra behind the `4d` measurement probabilities of protocol 1. -/
public theorem probC_outcomes_sum (a b p q : ℝ) :
    probC00 a b p q + probC01 a b p q + probC10 a b p q + probC11 a b p q
      = a ^ 2 + b ^ 2 := by
  unfold probC00 probC01 probC10 probC11
  nlinarith [squaredComponents a p, squaredComponents b q]

/-- Eq. (5): `4 P00 - (a² + b²) = 2 a b cos(θ_b - θ_a)`, so `P00` yields the
cosine of the phase difference once the amplitudes are known from `C0`. -/
public theorem probC00_recover_cos (a b p q : ℝ) :
    4 * probC00 a b p q - (a ^ 2 + b ^ 2) = 2 * a * b * Real.cos (q - p) := by
  rw [probC00_eq]
  ring

/-- Eq. (5): `4 P01 - (a² + b²) = 2 a b sin(θ_b - θ_a)`, so `P01` yields the
sine of the same phase difference. -/
public theorem probC01_recover_sin (a b p q : ℝ) :
    4 * probC01 a b p q - (a ^ 2 + b ^ 2) = 2 * a * b * Real.sin (q - p) := by
  rw [probC01_eq]
  ring

/-- Eq. (5): for positive amplitudes `a`, `b`, equal measured pairs `(P00, P01)`
force equal `(cos(θ_b - θ_a), sin(θ_b - θ_a))`. This is the phase-recovery step
of protocol 1: the two probabilities determine the phase data. -/
public theorem phase_data_eq_of_probs_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {p q p' q' : ℝ} (hc : probC00 a b p q = probC00 a b p' q')
    (hs : probC01 a b p q = probC01 a b p' q') :
    Real.cos (q - p) = Real.cos (q' - p') ∧ Real.sin (q - p) = Real.sin (q' - p') := by
  have h2ab : (2 * a * b : ℝ) ≠ 0 := by
    have h : (0 : ℝ) < 2 * a * b := by positivity
    exact ne_of_gt h
  constructor
  · have h1 := probC00_recover_cos a b p q
    have h2 := probC00_recover_cos a b p' q'
    rw [hc] at h1
    have h4 : 2 * a * b * Real.cos (q - p) = 2 * a * b * Real.cos (q' - p') :=
      h1.symm.trans h2
    have h3 : (2 * a * b) * (Real.cos (q - p) - Real.cos (q' - p')) = 0 := by
      rw [mul_sub, h4, sub_self]
    rcases mul_eq_zero.mp h3 with h0 | h0
    · exact absurd h0 h2ab
    · linarith
  · have h1 := probC01_recover_sin a b p q
    have h2 := probC01_recover_sin a b p' q'
    rw [hs] at h1
    have h4 : 2 * a * b * Real.sin (q - p) = 2 * a * b * Real.sin (q' - p') :=
      h1.symm.trans h2
    have h3 : (2 * a * b) * (Real.sin (q - p) - Real.sin (q' - p')) = 0 := by
      rw [mul_sub, h4, sub_self]
    rcases mul_eq_zero.mp h3 with h0 | h0
    · exact absurd h0 h2ab
    · linarith

/-- Eq. (5) and the global-phase convention of the paper: the global phase is
unmeasurable, so one may set `θ₀ = 0`; then the whole phase vector is determined
by the measurable consecutive differences `θ_{k+1} - θ_k`. -/
public theorem phases_eq_of_increments_eq (θ θ' : ℕ → ℝ) (h0 : θ 0 = θ' 0)
    (hstep : ∀ k : ℕ, θ (k + 1) - θ k = θ' (k + 1) - θ' k) : θ = θ' := by
  funext k
  induction k with
  | zero => exact h0
  | succ n ih =>
      have h := hstep n
      linarith

/-! ### The four-basis scheme, Eq. (16) -/

/-- Eq. (16): `2 p_{l±} = a_l² + a_{l+1}² ± 2 a_l a_{l+1} cos(θ_l - θ_{l+1})`,
encoded as `p_{l±}`; the sign parameter `s` is `1` for `p_{l+}` and `-1` for
`p_{l-}`. -/
public noncomputable def probB (a b p q s : ℝ) : ℝ :=
  (a ^ 2 + b ^ 2) / 2 + s * a * b * Real.cos (p - q)

/-- Eq. (16), first line with the plus sign:
`p_{l+} = (a_l² + a_{l+1}²)/2 + a_l a_{l+1} cos(θ_l - θ_{l+1})`. -/
public theorem probB_plus (a b p q : ℝ) :
    probB a b p q 1 = (a ^ 2 + b ^ 2) / 2 + a * b * Real.cos (p - q) := by
  simp only [probB, one_mul]

/-- Eq. (16), first line with the minus sign:
`p_{l-} = (a_l² + a_{l+1}²)/2 - a_l a_{l+1} cos(θ_l - θ_{l+1})`. -/
public theorem probB_minus (a b p q : ℝ) :
    probB a b p q (-1) = (a ^ 2 + b ^ 2) / 2 - a * b * Real.cos (p - q) := by
  simp only [probB]
  ring

/-- Eq. (16): the two `B1` outcomes are complementary and add up to
`a_l² + a_{l+1}²`. -/
public theorem probB_pair_sum (a b p q : ℝ) :
    probB a b p q 1 + probB a b p q (-1) = a ^ 2 + b ^ 2 := by
  simp only [probB]
  ring

/-- Eq. (16), second line: the `B2` outcomes `2 p̃_{l±}`, with sign parameter
`s`. -/
public noncomputable def probBsin (a b p q s : ℝ) : ℝ :=
  (a ^ 2 + b ^ 2) / 2 + s * a * b * Real.sin (p - q)

/-- Eq. (16), second line with the plus sign:
`p̃_{l+} = (a_l² + a_{l+1}²)/2 + a_l a_{l+1} sin(θ_l - θ_{l+1})`. -/
public theorem probBsin_plus (a b p q : ℝ) :
    probBsin a b p q 1 = (a ^ 2 + b ^ 2) / 2 + a * b * Real.sin (p - q) := by
  simp only [probBsin, one_mul]

/-- Eq. (16): the two `B2` outcomes are complementary and add up to
`a_l² + a_{l+1}²`. -/
public theorem probBsin_pair_sum (a b p q : ℝ) :
    probBsin a b p q 1 + probBsin a b p q (-1) = a ^ 2 + b ^ 2 := by
  simp only [probBsin]
  ring

/-- Eq. (5) versus Eq. (16): `cos` is even, so the phase difference may be
written in either order. -/
public theorem cos_sub_comm (p q : ℝ) : Real.cos (p - q) = Real.cos (q - p) := by
  have h : q - p = -(p - q) := by ring
  rw [h, Real.cos_neg]

/-- Eqs. (5) and (16): the `C1` outcome `P00` is exactly half of the `B1` outcome
`p_{l+}`. Protocol 1 measures the same cosine combination as the four-basis
scheme, the factor `1/2` coming from the two-qubit Fourier weights of Eq. (3). -/
public theorem probC00_eq_half_probB (a b p q : ℝ) :
    probC00 a b p q = probB a b p q 1 / 2 := by
  rw [probC00_eq, probB_plus, cos_sub_comm p q]
  ring

/-! ### Protocol 2, Eq. (8) -/

/-- Eq. (8): the `D1`/`D2` outcome of protocol 2 attached to the level pair with
amplitudes `a`, `b` and phases `p`, `q`. The parameter `shift` is `0` for
`P00'` and `2π/3` for `P01'`. -/
public noncomputable def probD (a b p q shift : ℝ) : ℝ :=
  (a ^ 2 + b ^ 2) / 3 + 2 * a * b / 3 * Real.cos (q - p - shift)

/-- Eq. (8), first line: `P00' = a²/3 + b²/3 + (2 a b/3) cos(θ_b - θ_a)`. -/
public theorem probD_zero (a b p q : ℝ) :
    probD a b p q 0 = a ^ 2 / 3 + b ^ 2 / 3 + 2 * a * b / 3 * Real.cos (q - p) := by
  simp only [probD, sub_zero]
  ring

/-- Eq. (8), second line: `P01'` is the same expression with the phase difference
shifted by `2π/3`. -/
public theorem probD_shift (a b p q : ℝ) :
    probD a b p q (2 * Real.pi / 3) =
      a ^ 2 / 3 + b ^ 2 / 3 + 2 * a * b / 3 * Real.cos (q - p - 2 * Real.pi / 3) := by
  simp only [probD]
  ring

/-- Eq. (8): `3 P' - (a² + b²) = 2 a b cos(θ_b - θ_a - shift)`, so each `D1`
outcome yields a cosine of the phase difference at the corresponding shift. -/
public theorem probD_recover (a b p q shift : ℝ) :
    3 * probD a b p q shift - (a ^ 2 + b ^ 2) = 2 * a * b * Real.cos (q - p - shift) := by
  rw [probD]
  ring

/-- Eqs. (5) and (8): the first outcomes of the two protocols both encode
`2 a b cos(θ_b - θ_a)`, the `1/4` and `1/3` normalisations of the two Fourier
basis sets cancelling against the number of basis states. -/
public theorem probC_probD_agree (a b p q : ℝ) :
    4 * probC00 a b p q - (a ^ 2 + b ^ 2) = 3 * probD a b p q 0 - (a ^ 2 + b ^ 2) := by
  rw [probC00_recover_cos, probD_recover, sub_zero]

/-! ### Implementation identity, Eq. (9) -/

/-- Eq. (9): cyclicity of the trace gives
`tr[ρ (U |k⟩⟨k| U†)] = tr[(U† ρ U) |k⟩⟨k|]`, i.e. measuring the rotated
projector `U |k⟩⟨k| U†` is the same as measuring `|k⟩⟨k|` after applying `U†` to
the state. -/
public theorem trace_projective_measurement {n : Type*} [Fintype n] [DecidableEq n]
    (rho U P : Matrix n n ℂ) :
    (rho * (U * P * Uᴴ)).trace = ((Uᴴ * rho * U) * P).trace := by
  calc (rho * (U * P * Uᴴ)).trace
      = ((rho * (U * P)) * Uᴴ).trace := by simp only [Matrix.mul_assoc]
    _ = (Uᴴ * (rho * (U * P))).trace := Matrix.trace_mul_comm _ _
    _ = ((Uᴴ * rho * U) * P).trace := by simp only [Matrix.mul_assoc]

/-! ### Redundance analysis -/

/-- Redundance analysis of the paper: the four-basis scheme
`{B0, B1, B2, B3, B4}` records `5d` outcomes, while protocol 2 records only
`d + 3d = 4d` of them, saving `d` outcomes. -/
public theorem outcome_counts (d : ℕ) :
    Fintype.card (Fin d × Fin 5) = d + (d + Fintype.card (Fin d × Fin 3)) := by
  simp only [Fintype.card_prod, Fintype.card_fin]
  ring

end

end QatlibQuantumMeasurement.Papers.FourierPure20
