module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Minimum-measurement determination of pure spatial qudits

Formal core of arXiv:1707.03306v1, Q. Pears Stefano, S. Ledesma, C. Iemmi and
L. Rebón, "Determination of any pure spatial qudits from a minimum number of
measurements by phase stepping interferometry".

Three groups of results are recorded.

* Counting: the `3 (d - 1)` phase-stepping projectors of Eq. (4) together with
  the `d` canonical-basis projectors of Eq. (1) give the `4 d - 3` outcomes of
  the adaptive protocol, while four fixed settings need `4 d` outcomes.
* Demodulation: the three probabilities of Eq. (5) determine the complex
  amplitude of every non-reference slit through the identities of Eq. (6), and
  their fringe contrast is the purity certificate of the Letter.
* Amplitude and phase: the coefficients of Eq. (1) have the form
  `c k = |c k| e^{i φ k}`, with the modulus given by the square root of the
  measured slit intensity.
-/

namespace QatlibQuantumMeasurement.Papers.MinPureQudit17

@[expose] public section

/-! ### Outcome counting -/

/-- Number of phase-stepping projectors of Eq. (4): three projectors, one for
each phase step `l = 1, 2, 3`, on every one of the `d - 1` slits that are not
used as the reference slit. -/
public def psiProjectorCount (d : ℕ) : ℕ := 3 * (d - 1)

/-- Total number of measurement outcomes of the tomographic scheme: the `d`
projectors `|k⟩⟨k|` of the canonical basis of Eq. (1) plus the `3 (d - 1)`
phase-stepping projectors of Eq. (4). -/
public def totalOutcomeCount (d : ℕ) : ℕ := d + psiProjectorCount d

/-- Closing paragraph of the Letter: the adaptive three-step scheme needs
exactly `4 d - 3` outcome probabilities. -/
public theorem totalOutcomeCount_eq (d : ℕ) : totalOutcomeCount d = 4 * d - 3 := by
  unfold totalOutcomeCount psiProjectorCount
  omega

/-- Four fixed measurement settings, each recording `d` outcomes, give the
`4 d` outcome probabilities quoted in the Abstract and in the closing
paragraph of the Letter. -/
public theorem fixedSettingOutcomeCount (d : ℕ) : d + 3 * d = 4 * d := by
  ring

/-- The comparison with standard quantum state tomography, whose number of
settings grows as `d ^ 2`: for every dimension `d ≥ 4` the scheme needs fewer
than `d ^ 2` outcomes. -/
public theorem outcomes_lt_standard (d : ℕ) (hd : 4 ≤ d) : 4 * d - 3 < d * d := by
  have hle : 4 * d ≤ d * d := by
    rw [Nat.mul_comm 4 d]
    exact Nat.mul_le_mul_left d hd
  have hlt : 4 * d - 3 < 4 * d := by omega
  exact lt_of_lt_of_le hlt hle

/-- The qubit example of the Letter: `d = 2` needs `4 * 2 - 3 = 5` outcomes. -/
public theorem totalOutcomeCount_two : totalOutcomeCount 2 = 5 := by
  unfold totalOutcomeCount psiProjectorCount
  norm_num

/-- The highest dimension reconstructed in the Letter: `d = 14` needs
`4 * 14 - 3 = 53` outcomes. -/
public theorem totalOutcomeCount_fourteen : totalOutcomeCount 14 = 53 := by
  unfold totalOutcomeCount psiProjectorCount
  norm_num

/-! ### Phase-stepping outcomes (Eqs. (4) and (5)) -/

/-- The normalization `√2` of the phase-stepping states of Eq. (4) satisfies
`(√2) ^ 2 = 2`. -/
public theorem sqrt_two_sq : (Real.sqrt 2) ^ 2 = 2 :=
  Real.sq_sqrt (by norm_num)

/-- The normalization `√2` of Eq. (4) is nonzero, so the demodulation of
Eq. (6) may divide by it. -/
public theorem sqrt_two_ne_zero : Real.sqrt 2 ≠ 0 := by
  intro h
  have h2 : (Real.sqrt 2) ^ 2 = 2 := sqrt_two_sq
  rw [h] at h2
  norm_num at h2

/-- Outcome probability of the `l = 1` phase-stepping projector of Eq. (4),
i.e. Eq. (5) for a real reference amplitude `c₀ = a` and `c k = x + i y`:
`(|c₀|² + |c k|²)/2 + Re{c₀ (c k)* e^{i π/4}}`. -/
public noncomputable def psiOutcomeOne (a x y : ℝ) : ℝ :=
  (a ^ 2 + x ^ 2 + y ^ 2) / 2 + a * (x + y) / Real.sqrt 2

/-- Outcome probability of the `l = 2` phase-stepping projector of Eq. (4),
i.e. Eq. (5) with phase `3π/4`: `(|c₀|² + |c k|²)/2 + a (y - x)/√2`. -/
public noncomputable def psiOutcomeTwo (a x y : ℝ) : ℝ :=
  (a ^ 2 + x ^ 2 + y ^ 2) / 2 + a * (y - x) / Real.sqrt 2

/-- Outcome probability of the `l = 3` phase-stepping projector of Eq. (4),
i.e. Eq. (5) with phase `5π/4`: `(|c₀|² + |c k|²)/2 - a (x + y)/√2`. -/
public noncomputable def psiOutcomeThree (a x y : ℝ) : ℝ :=
  (a ^ 2 + x ^ 2 + y ^ 2) / 2 - a * (x + y) / Real.sqrt 2

/-- Eq. (6), first real component, solved for the outcome difference:
`p₁ - p₂ = 2 a x / √2`. -/
public theorem psiOutcomeOne_sub_two_div (a x y : ℝ) :
    psiOutcomeOne a x y - psiOutcomeTwo a x y = 2 * a * x / Real.sqrt 2 := by
  unfold psiOutcomeOne psiOutcomeTwo
  ring_nf

/-- Eq. (6), second real component, solved for the outcome difference:
`p₃ - p₂ = - 2 a y / √2`. -/
public theorem psiOutcomeThree_sub_two_div (a x y : ℝ) :
    psiOutcomeThree a x y - psiOutcomeTwo a x y = (-(2 * a * y)) / Real.sqrt 2 := by
  unfold psiOutcomeThree psiOutcomeTwo
  ring_nf

/-- Eq. (6) in the normalization of Eq. (4): `√2 (p₁ - p₂) = 2 a x`, the real
part of `2 c₀ (c k)*`. -/
public theorem psiOutcomeOne_sub_two (a x y : ℝ) :
    Real.sqrt 2 * (psiOutcomeOne a x y - psiOutcomeTwo a x y) = 2 * a * x := by
  rw [psiOutcomeOne_sub_two_div]
  field_simp [sqrt_two_ne_zero]

/-- Eq. (6) in the normalization of Eq. (4): `√2 (p₃ - p₂) = - 2 a y`, minus
the imaginary part of `2 c₀ (c k)*`. -/
public theorem psiOutcomeThree_sub_two (a x y : ℝ) :
    Real.sqrt 2 * (psiOutcomeThree a x y - psiOutcomeTwo a x y) = -(2 * a * y) := by
  rw [psiOutcomeThree_sub_two_div]
  field_simp [sqrt_two_ne_zero]

/-- Eq. (5): the first and third phase-stepping outcomes add up to
`|c₀|² + |c k|² = a ^ 2 + x ^ 2 + y ^ 2`, the total intensity measured by the
canonical scan of Eq. (1). -/
public theorem psiOutcomeOne_add_three (a x y : ℝ) :
    psiOutcomeOne a x y + psiOutcomeThree a x y = a ^ 2 + x ^ 2 + y ^ 2 := by
  unfold psiOutcomeOne psiOutcomeThree
  ring_nf

/-- The Letter's caveat that the reference slit must have non-null intensity:
for `c₀ = 0` the three phase-stepping outcomes of Eq. (5) collapse to the
common value `(|c k| ^ 2)/2`, so the phase of `c k` is lost. -/
public theorem nullReference_degenerates (x y : ℝ) :
    psiOutcomeOne 0 x y = (x ^ 2 + y ^ 2) / 2
      ∧ psiOutcomeTwo 0 x y = (x ^ 2 + y ^ 2) / 2
      ∧ psiOutcomeThree 0 x y = (x ^ 2 + y ^ 2) / 2 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [psiOutcomeOne]
  · simp [psiOutcomeTwo]
  · simp [psiOutcomeThree]

/-- Eq. (6) determines the state: once the canonical scan fixes the real
reference amplitude `c₀ = a ≠ 0` and hence the global phase, the three
phase-stepping outcomes of Eq. (5) determine `Re c k` and `Im c k`, so two
pure states with the same outcomes have the same amplitude `c k`. -/
public theorem psiOutcome_determines (a x y x' y' : ℝ) (ha : a ≠ 0)
    (h1 : psiOutcomeOne a x y = psiOutcomeOne a x' y')
    (h2 : psiOutcomeTwo a x y = psiOutcomeTwo a x' y')
    (h3 : psiOutcomeThree a x y = psiOutcomeThree a x' y') :
    x = x' ∧ y = y' := by
  have h2a : 2 * a ≠ 0 := by
    intro h
    exact ha (by linarith)
  have e1 : 2 * a * x = 2 * a * x' := by
    rw [← psiOutcomeOne_sub_two a x y, ← psiOutcomeOne_sub_two a x' y', h1, h2]
  have e3 : 2 * a * y = 2 * a * y' := by
    have h : -(2 * a * y) = -(2 * a * y') := by
      rw [← psiOutcomeThree_sub_two a x y, ← psiOutcomeThree_sub_two a x' y', h3, h2]
    linarith
  exact ⟨mul_left_cancel₀ h2a e1, mul_left_cancel₀ h2a e3⟩

/-- Purity certificate of the Letter: for a pure state the fringe contrast
saturates at `(p₁ - p₂) ^ 2 + (p₃ - p₂) ^ 2 = 2 |c₀|² |c k|²`, the value
predicted from the canonical intensities of Eq. (1) through Eq. (5). -/
public theorem psiOutcome_purityCertificate (a x y : ℝ) :
    (psiOutcomeOne a x y - psiOutcomeTwo a x y) ^ 2
        + (psiOutcomeThree a x y - psiOutcomeTwo a x y) ^ 2
      = 2 * a ^ 2 * (x ^ 2 + y ^ 2) := by
  rw [psiOutcomeOne_sub_two_div, psiOutcomeThree_sub_two_div]
  simp only [div_pow, sqrt_two_sq]
  ring

/-- Eq. (6) solved for the real part: with the reference phase fixed so that
`c₀ = a` is real and nonzero, the canonical outcome `p₀ = a ^ 2` and the first
two phase-stepping outcomes give `Re c k = √2 (p₁ - p₂) / (2 a)`. -/
public theorem psiReconstruction_re (a x y : ℝ) (ha : a ≠ 0) :
    x = Real.sqrt 2 * (psiOutcomeOne a x y - psiOutcomeTwo a x y) / (2 * a) := by
  rw [psiOutcomeOne_sub_two]
  have h2a : 2 * a ≠ 0 := by
    intro h
    exact ha (by linarith)
  field_simp [h2a]

/-- Eq. (6) solved for the imaginary part:
`Im c k = - √2 (p₃ - p₂) / (2 a)`. -/
public theorem psiReconstruction_im (a x y : ℝ) (ha : a ≠ 0) :
    y = - (Real.sqrt 2 * (psiOutcomeThree a x y - psiOutcomeTwo a x y)) / (2 * a) := by
  rw [psiOutcomeThree_sub_two]
  have h2a : 2 * a ≠ 0 := by
    intro h
    exact ha (by linarith)
  field_simp [h2a]

/-! ### Amplitude and phase reconstruction (Eq. (1)) -/

/-- Eq. (1): the complex transmission amplitude `c k = |c k| e^{i φ k}` of the
slit `k`, expressed through its modulus `m = |c k|` and its argument `φ k`. -/
public noncomputable def amplitudeOfModulusPhase (m phi : ℝ) : ℂ :=
  (↑(m * Real.cos phi) : ℂ) + (↑(m * Real.sin phi) : ℂ) * Complex.I

/-- Eq. (1): the real part of `c k = |c k| e^{i φ k}` is `|c k| cos φ k`. -/
public theorem amplitudeOfModulusPhase_re (m phi : ℝ) :
    (amplitudeOfModulusPhase m phi).re = m * Real.cos phi := by
  rw [amplitudeOfModulusPhase, Complex.add_re, Complex.ofReal_re, Complex.mul_re]
  simp

/-- Eq. (1): the imaginary part of `c k = |c k| e^{i φ k}` is `|c k| sin φ k`. -/
public theorem amplitudeOfModulusPhase_im (m phi : ℝ) :
    (amplitudeOfModulusPhase m phi).im = m * Real.sin phi := by
  rw [amplitudeOfModulusPhase, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re]
  simp

/-- Eq. (1): the squared modulus of `c k = |c k| e^{i φ k}` is `|c k| ^ 2`,
i.e. the intensity `p k` measured in the canonical basis. -/
public theorem amplitudeOfModulusPhase_sq (m phi : ℝ) :
    (m * Real.cos phi) ^ 2 + (m * Real.sin phi) ^ 2 = m ^ 2 := by
  have h : Real.cos phi ^ 2 + Real.sin phi ^ 2 = 1 := Real.cos_sq_add_sin_sq phi
  calc (m * Real.cos phi) ^ 2 + (m * Real.sin phi) ^ 2
      = m ^ 2 * (Real.cos phi ^ 2 + Real.sin phi ^ 2) := by ring
    _ = m ^ 2 := by rw [h]; ring

/-- Paragraph after Eq. (3) of the Letter: the moduli of the coefficients are
the square roots of the slit intensities, `|c k| = √(p k)`; equivalently
`√(m ^ 2) = m` for the modulus `m = |c k| ≥ 0`. -/
public theorem modulus_eq_sqrt_intensity (m : ℝ) (hm : 0 ≤ m) :
    Real.sqrt (m ^ 2) = m := by
  rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hm]

/-- Eq. (5): the reference amplitude is fixed to `c₀ = + √(p₀) > 0` from the
canonical outcome `p₀ = |c₀| ^ 2`, which fixes the global phase. -/
public theorem referenceAmplitude_sq (p0 : ℝ) (hp : 0 ≤ p0) :
    (Real.sqrt p0) ^ 2 = p0 :=
  Real.sq_sqrt hp

/-- Eq. (5): for `p₀ > 0` the reference amplitude `√(p₀)` is strictly
positive, so the demodulation of Eq. (6) can divide by it. -/
public theorem referenceAmplitude_pos (p0 : ℝ) (hp : 0 < p0) :
    0 < Real.sqrt p0 := by
  have h2 : (Real.sqrt p0) ^ 2 = p0 := Real.sq_sqrt (le_of_lt hp)
  nlinarith [Real.sqrt_nonneg p0]

end

end QatlibQuantumMeasurement.Papers.MinPureQudit17
