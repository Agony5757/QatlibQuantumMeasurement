module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite-strength postselection for superconducting qubits

The moment quotient and the phase-corrected amplitude inverse of
arXiv:1606.04659v1, Eqs. (14)–(19) and (21)–(22).
-/

namespace QatlibQuantumMeasurement.Papers.WeakCircuit16

/-- For phase-corrected products `u` and `v` of the two branch amplitudes
and the conjugated postselection amplitudes, this is Eq. (15). -/
public noncomputable def weakValue (u v : ℂ) : ℂ := (u - v) / (u + v)

/-- The integrated postselection weight Eq. (18), with dephasing factor `k`. -/
public def postMass (k : ℝ) (u v : ℂ) : ℝ :=
  Complex.normSq u + Complex.normSq v + 2 * k * (v * star u).re

/-- The integrated first current moment Eq. (17). The physical phase
and dephasing are absorbed in `u, v` and the coefficient `ε₂`. -/
public def currentMoment (ε₁ ε₂ : ℝ) (u v : ℂ) : ℝ :=
  -ε₁ * (Complex.normSq u - Complex.normSq v) + 2 * ε₂ * (v * star u).im

private theorem w_mul (u v : ℂ) (h : u + v ≠ 0) :
    weakValue u v * (u + v) = u - v :=
  div_mul_cancel₀ _ h

/-- The exact finite denominator is the stated blend of constructive
and destructive branch norms. -/
public theorem postMass_blend (k : ℝ) (u v : ℂ) :
    postMass k u v = ((1 + k) / 2) * Complex.normSq (u + v) +
      ((1 - k) / 2) * Complex.normSq (u - v) := by
  simp [postMass, Complex.normSq_apply, Complex.mul_re]
  ring

/-- For a physical dephasing factor the integrated postselection mass
is positive whenever the unattenuated overlap is nonzero. -/
public theorem postMass_pos {k : ℝ} (hk : 0 ≤ k) (hk' : k ≤ 1) {u v : ℂ} (h : u + v ≠ 0) :
    0 < postMass k u v := by
  rw [postMass_blend]
  exact add_pos_of_pos_of_nonneg
    (mul_pos (by linarith) (Complex.normSq_pos.mpr h))
    (mul_nonneg (by linarith) (Complex.normSq_nonneg _))

/-- The integrated moments give the nonlinear finite-strength weak-value
formula, including the postselection correction in the denominator. -/
public theorem finite_response (k ε₁ ε₂ : ℝ) {u v : ℂ} (h : u + v ≠ 0) :
    let w := weakValue u v
    currentMoment ε₁ ε₂ u v / postMass k u v =
      -(ε₁ * w.re + ε₂ * w.im) / (1 + ((1 - k) / 2) * (Complex.normSq w - 1)) := by
  dsimp
  have moment := w_mul u v h
  have pair : weakValue u v * (Complex.normSq (u + v) : ℂ) =
      (u - v) * star (u + v) := by
    simpa only [mul_assoc, Complex.star_def, Complex.mul_conj] using
      congrArg (fun z : ℂ => z * star (u + v)) moment
  have hr : (weakValue u v).re * Complex.normSq (u + v) =
      Complex.normSq u - Complex.normSq v := by
    have hreal := congrArg Complex.re pair
    simp [Complex.mul_re, Complex.normSq_apply] at hreal ⊢
    linear_combination hreal
  have hi : (weakValue u v).im * Complex.normSq (u + v) =
      -2 * (v * star u).im := by
    have himag := congrArg Complex.im pair
    simp [Complex.mul_im] at himag ⊢
    linear_combination himag
  have hsq : Complex.normSq (weakValue u v) * Complex.normSq (u + v) =
      Complex.normSq (u - v) := by
    rw [← map_mul, moment]
  have hden : postMass k u v = Complex.normSq (u + v) *
      (1 + ((1 - k) / 2) * (Complex.normSq (weakValue u v) - 1)) := by
    rw [postMass_blend, ← hsq]
    ring
  have hnum : currentMoment ε₁ ε₂ u v = Complex.normSq (u + v) *
      -(ε₁ * (weakValue u v).re + ε₂ * (weakValue u v).im) := by
    unfold currentMoment
    linear_combination ε₁ * hr + ε₂ * hi
  rw [hnum, hden, mul_div_mul_left _ _ (ne_of_gt (Complex.normSq_pos.mpr h))]

/-- The fractional inverse in Eq. (22) reconstructs the ratio of the
phase-corrected branches when the chosen reference is nonzero. -/
public theorem branch_ratio {u v : ℂ} (hu : u ≠ 0) (h : u + v ≠ 0) :
    (1 - weakValue u v) / (1 + weakValue u v) = v / u := by
  have encoded := w_mul u v h
  have hsum : (1 + weakValue u v) * (u + v) = 2 * u := by linear_combination encoded
  have hplus : 1 + weakValue u v ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hsum
    exact (mul_ne_zero (by norm_num) hu) hsum.symm
  rw [div_eq_div_iff hplus hu]
  linear_combination -encoded

/-- Undoing the known postselection amplitudes gives the corrected input
coefficient in Eq. (22). -/
public theorem input_amplitude_ratio {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (c : ℂ) (hoverlap : star a + star b * c ≠ 0) :
    let w := weakValue (star a) (star b * c)
    ((1 - w) / (1 + w)) * (star a / star b) = c := by
  dsimp only
  have ha' : star a ≠ 0 := by simpa using ha
  have hb' : star b ≠ 0 := by simpa using hb
  rw [branch_ratio ha' hoverlap]
  field_simp

end QatlibQuantumMeasurement.Papers.WeakCircuit16
