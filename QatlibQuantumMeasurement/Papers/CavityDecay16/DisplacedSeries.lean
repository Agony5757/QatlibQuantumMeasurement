module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Polarization and displaced populations in a lossy cavity

[CavityDecay16], arXiv:1610.03036v1, Eqs. (2), (39)–(44). We take k as
the common summation index in (42) and (43). At phase π the kth coefficient
alternates, so the ordering parameter printed above (43) requires a sign
correction when the magnitude μ is positive.
-/

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.CavityDecay16

open Real Finset
noncomputable section

/-- Sum the n = 0,…,k contributions in Eq. (39) at fixed photon number k.
Here z is the complex decay factor exp(−2(γ+iχ)t). -/
theorem collapse_block (γ χ z : ℂ) (h : γ + Complex.I * χ ≠ 0) (k : ℕ) :
    ∑ n ∈ range (k + 1), z ^ n * (γ / (γ + Complex.I * χ) * (1 - z)) ^ (k - n) *
      k.choose n = ((γ + Complex.I * χ * z) / (γ + Complex.I * χ)) ^ k := by
  rw [← add_pow]
  congr 1
  field_simp
  ring

/-- Taking the real part of the complex power in Eq. (40) gives the
cosine harmonic in Eq. (42) for any specified polar coordinates. -/
theorem polar_weight (μ φ : ℝ) (k : ℕ) :
    (((μ : ℂ) * Complex.exp (φ * Complex.I)) ^ k).re = μ ^ k * cos (k * φ) := by
  rw [mul_pow, ← Complex.exp_nat_mul, ← mul_assoc, Complex.exp_mul_I,
    ← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_pow]
  simp only [Complex.re_ofReal_mul, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
    Complex.ofReal_im, neg_zero, add_zero]

/-- The displaced number-state generating series of Eq. (2). -/
def moment (p : ℕ → ℝ) (r : ℝ) : ℝ := ∑' k, r ^ k * p k

/-- The paper's normalization convention for the quasiprobability. -/
def quasi (p : ℕ → ℝ) (s : ℝ) : ℝ :=
  moment p ((s + 1) / (s - 1)) / (π * (1 - s))

/-- The kth displaced population is multiplied by the kth cosine
harmonic in Eq. (42). The gain includes the atomic decay. -/
def polarization (p : ℕ → ℝ) (μ φ θ Γ t : ℝ) : ℝ :=
  (sin (2 * θ) * exp (-Γ * t) / 2) * ∑' k : ℕ, μ ^ k * cos (k * φ) * p k

/-- The ordering parameter that sends the ratio in Eq. (2) to −μ. -/
def corrected (μ : ℝ) : ℝ := (μ - 1) / (μ + 1)

/-- For a normalized population and |r| ≤ 1 the defining series is
absolutely summable, including the Wigner parity endpoint. -/
theorem moment_summable {p : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k) (hs : HasSum p 1)
    {r : ℝ} (hr : |r| ≤ 1) : Summable (fun k => r ^ k * p k) := by
  apply Summable.of_norm_bounded hs.summable
  intro k
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (hp k)]
  exact mul_le_of_le_one_left (hp k) (pow_le_one₀ (abs_nonneg r) hr)

/-- At phase π the cosine harmonic in Eq. (42) contributes (−1)^k. -/
theorem parity_readout (p : ℕ → ℝ) (μ θ Γ t : ℝ) :
    polarization p μ π θ Γ t = (sin (2 * θ) * exp (-Γ * t) / 2) * moment p (-μ) := by
  unfold polarization moment
  congr 1
  apply tsum_congr
  intro k
  rw [cos_nat_mul_pi, ← mul_pow, mul_neg_one]

/-- The corrected ordering is nonsingular and gives the alternating ratio. -/
theorem ratio_corrected {μ : ℝ} (hμ : 0 ≤ μ) :
    corrected μ < 1 ∧ (corrected μ + 1) / (corrected μ - 1) = -μ := by
  have hd : 0 < μ + 1 := by positivity
  have h : corrected μ < 1 := by
    rw [corrected, div_lt_iff₀ hd]
    linarith
  refine ⟨h, (div_eq_iff (sub_ne_zero.mpr h.ne)).mpr ?_⟩
  unfold corrected
  field_simp
  ring

/-- At φ = π, Eq. (44) holds with the corrected ordering parameter
for normalized displaced populations and 0 ≤ μ ≤ 1. Both series converge. -/
theorem reconstructed {p : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k) (hs : HasSum p 1)
    {μ : ℝ} (hμ : 0 ≤ μ) (hu : μ ≤ 1) (θ Γ t : ℝ) :
    Summable (fun k => (-μ) ^ k * p k) ∧
    polarization p μ π θ Γ t =
      ((1 - corrected μ) * π / 2) * sin (2 * θ) * exp (-Γ * t) * quasi p (corrected μ) := by
  obtain ⟨hlt, hr⟩ := ratio_corrected hμ
  refine ⟨moment_summable hp hs (by rwa [abs_neg, abs_of_nonneg hμ]), ?_⟩
  rw [parity_readout, quasi, hr]
  have hne := (sub_pos.mpr hlt).ne'
  field_simp [Real.pi_ne_zero]

/-- The ratio from the printed choice of s is +μ for μ ≠ 1. -/
theorem printed_ratio {μ : ℝ} (h : μ ≠ 1) :
    ((μ + 1) / (μ - 1) + 1) / ((μ + 1) / (μ - 1) - 1) = μ := by
  have hd := sub_ne_zero.mpr h
  have hne : (μ + 1) / (μ - 1) - 1 ≠ 0 := by
    rw [sub_ne_zero, Ne, div_eq_iff hd]
    linarith
  rw [div_eq_iff hne]
  field_simp
  ring

/-- A normalized displaced one-photon input has opposite moments in
the printed and alternating formulas whenever 0 < μ < 1. -/
theorem one_photon_gap {μ : ℝ} (hμ : 0 < μ) (hu : μ < 1) :
    let p : ℕ → ℝ := fun k => if k = 1 then 1 else 0
    moment p (((μ + 1) / (μ - 1) + 1) / ((μ + 1) / (μ - 1) - 1)) ≠ moment p (-μ) := by
  dsimp only
  have single (r : ℝ) : moment (fun k => if k = 1 then 1 else 0) r = r := by
    unfold moment
    rw [tsum_eq_single 1 (fun k hk => by simp [hk])]
    simp
  rw [printed_ratio hu.ne, single, single]
  exact ne_of_gt (by linarith)

end
end QatlibQuantumMeasurement.Papers.CavityDecay16
