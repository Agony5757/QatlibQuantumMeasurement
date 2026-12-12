module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Calibrated recovery from induced-coherence fringes

[UnseenPhoton22], arXiv:2211.10304v1, Eq. (1) and Eqs. (4)–(7).
The starting data are ideal pump-balanced count rates. Coherence multiplies
the vertical amplitude outside the square root. Reconstructing the complex
matrix entry directly avoids dividing by a potentially dark fringe.
-/

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.UnseenPhoton22

open Real
noncomputable section

/-- Pump-balanced count rate as a function of scanned phase φ. -/
def fringe (a ξ φ : ℝ) : ℝ := (1 + a * cos (φ + ξ)) / 4

/-- The actual Michelson visibility from the full range of the rate. -/
def visibility (f : ℝ → ℝ) : ℝ :=
  (sSup (Set.range f) - sInf (Set.range f)) / (sSup (Set.range f) + sInf (Set.range f))

/-- The peak of a shifted fringe is attained at phase −ξ. -/
theorem peak {a : ℝ} (ha : 0 ≤ a) (ξ : ℝ) :
    IsGreatest (Set.range (fringe a ξ)) ((1 + a) / 4) := by
  refine ⟨⟨-ξ, by simp [fringe]⟩, ?_⟩
  rintro _ ⟨φ, rfl⟩
  unfold fringe
  linarith [mul_le_mul_of_nonneg_left (cos_le_one (φ + ξ)) ha]

/-- The trough of a shifted fringe is attained at phase π−ξ. -/
theorem trough {a : ℝ} (ha : 0 ≤ a) (ξ : ℝ) :
    IsLeast (Set.range (fringe a ξ)) ((1 - a) / 4) := by
  refine ⟨⟨π - ξ, by simp [fringe, sub_eq_add_neg]⟩, ?_⟩
  rintro _ ⟨φ, rfl⟩
  unfold fringe
  linarith [mul_le_mul_of_nonneg_left (neg_one_le_cos (φ + ξ)) ha]

/-- Visibility extracts exactly the nonnegative amplitude at every phase. -/
theorem contrast {a : ℝ} (ha : 0 ≤ a) (ξ : ℝ) :
    visibility (fringe a ξ) = a := by
  rw [visibility, (peak ha ξ).csSup_eq, (trough ha ξ).csInf_eq]
  have h : (1 + a) / 4 + (1 - a) / 4 = 1 / 2 := by ring
  rw [h]
  ring

/-- The H setting of Eq. (4) for calibrated amplitude transmission T. -/
def horizontal (T p : ℝ) := fringe (|T| * √p) 0

/-- The V setting of Eq. (5) with coherence r and local phase ξ. -/
def vertical (T q r ξ : ℝ) := fringe (r * |T| * √q) ξ

/-- Eqs. (6) and (7) hold together even if one fringe is flat. -/
theorem visibilities (H V p q : ℝ) {r : ℝ} (hr : 0 ≤ r) (ξ : ℝ) :
    visibility (horizontal H p) = |H| * √p ∧
      visibility (vertical V q r ξ) = r * |V| * √q :=
  ⟨contrast (by positivity) _, contrast (by positivity) _⟩

/-- Calibration of the H visibility recovers the population for nonzero transmission. -/
theorem recover_population {H p : ℝ} (hH : H ≠ 0) (hp : 0 ≤ p) :
    (visibility (horizontal H p) / |H|) ^ 2 = p := by
  rw [horizontal, contrast (by positivity), mul_div_cancel_left₀ _ (abs_ne_zero.mpr hH),
    Real.sq_sqrt hp]

/-- The vertical visibility determines coherence if the vertical population
and transmission are both nonzero. -/
theorem recover_coherence {V q r : ℝ} (hV : V ≠ 0) (hq : 0 < q) (hr : 0 ≤ r) (ξ : ℝ) :
    visibility (vertical V q r ξ) / (|V| * √q) = r := by
  rw [vertical, contrast (by positivity), mul_assoc, mul_div_cancel_right₀ _ (by positivity)]

/-- Quadrature samples at phase zero and minus a quarter turn. -/
def phasor (f : ℝ → ℝ) : ℂ := ⟨4 * f 0 - 1, 4 * f (-(π / 2)) - 1⟩

/-- The measured quadratures form the complex amplitude a exp(iξ). -/
theorem phasor_fringe (a ξ : ℝ) :
    phasor (fringe a ξ) = (a : ℂ) * Complex.exp (ξ * Complex.I) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  apply Complex.ext <;>
    simp [phasor, fringe, Real.cos_add, -Complex.ofReal_cos, -Complex.ofReal_sin] <;> ring

/-- Relative phase is identified as a unit complex number when both
fringes have positive amplitude, modulo the choice of phase origin. -/
theorem relative_phase {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (θ ξ : ℝ) :
    (phasor (fringe b (θ + ξ)) / (visibility (fringe b (θ + ξ)) : ℂ)) /
      (phasor (fringe a θ) / (visibility (fringe a θ) : ℂ)) =
        Complex.exp (ξ * Complex.I) := by
  rw [phasor_fringe, phasor_fringe, contrast hb.le, contrast ha.le,
    Complex.ofReal_add, add_mul, Complex.exp_add]
  have hA : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hB : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  field_simp [Complex.exp_ne_zero]

/-- The lower-left entry of Eq. (1) follows directly from the two
calibrated rates. No division by a fringe visibility is needed, even for
a diagonal state or a zero population. -/
theorem recover_entry {H V p : ℝ} (hH : H ≠ 0) (hV : V ≠ 0) (hp : 0 ≤ p)
    (q r ξ : ℝ) :
    (visibility (horizontal H p) / |H| : ℝ) * phasor (vertical V q r ξ) / (|V| : ℝ) =
      ((r * √(p * q) : ℝ) : ℂ) * Complex.exp (ξ * Complex.I) := by
  rw [horizontal, vertical, contrast (by positivity), mul_div_cancel_left₀ _ (abs_ne_zero.mpr hH),
    phasor_fringe, Real.sqrt_mul hp]
  have h : ((|V| : ℝ) : ℂ) ≠ 0 := by exact_mod_cast abs_ne_zero.mpr hV
  push_cast
  field_simp

/-- A flat V fringe cannot identify the local phase. -/
theorem phase_blind (V q ξ ξ' : ℝ) : vertical V q 0 ξ = vertical V q 0 ξ' := by
  funext φ
  simp [vertical, fringe]

end
end QatlibQuantumMeasurement.Papers.UnseenPhoton22
