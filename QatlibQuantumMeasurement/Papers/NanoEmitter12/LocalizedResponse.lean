module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.NanoEmitter12

open scoped BigOperators

variable {Site Mode Double : Type*} [Fintype Site] [Fintype Mode] [Fintype Double]

/-- The field contractions and complex transition frequencies shared by
the two double-quantum-coherence pathways in Eq. (5). -/
structure PathwayData (Mode Double : Type*) where
  /-- Contractions of the double-exciton dipole with pulse 4 or pulse 3. -/
  toDoubleFourth : Mode → Double → ℂ
  /-- Contraction of the double-exciton dipole with conjugated pulse 3. -/
  toDoubleThird : Mode → Double → ℂ
  /-- Contraction of the ground-state dipole with conjugated pulse 3. -/
  toGroundThird : Mode → ℂ
  /-- Contraction of the ground-state dipole with conjugated pulse 4. -/
  toGroundFourth : Mode → ℂ
  /-- Contraction of the conjugated excited-state dipole with pulse 2. -/
  secondPulse : Mode → Double → ℂ
  /-- The complex single-exciton transition frequency ξₑg. -/
  singleFrequency : Mode → ℂ
  /-- The complex double-exciton transition frequency ξfg. -/
  doubleFrequency : Double → ℂ
  /-- The complex transition frequency ξfₑ′. -/
  doubleToSingleFrequency : Double → Mode → ℂ

/-- The two signed far-field pathways from Eq. (5), with
the localized factor from pulse 1 still omitted. -/
noncomputable def pathwayKernel (data : PathwayData Mode Double)
    (hbar Ω₁ Ω₂ delay : ℂ) (e e' : Mode) (f : Double) : ℂ :=
  let pathOne := data.toDoubleFourth e' f * data.toGroundThird e' *
    Complex.exp (-Complex.I * data.doubleToSingleFrequency f e' * delay)
  let pathTwo := data.toDoubleThird e' f * data.toGroundFourth e' *
    Complex.exp (-Complex.I * data.singleFrequency e' * delay)
  (pathOne - pathTwo) * data.secondPulse e f /
    (hbar ^ 3 * (Ω₂ - data.doubleFrequency f) * (Ω₁ - data.singleFrequency e))

/-- The site-resolved DQCS of Eq. (5), grouping the scalar factors
from the first pulse separately from the other optical pathways. -/
def localizedSignal (c : Mode → Site → ℂ) (μ : Site → ℂ)
    (field : Site → Mode → Site → ℂ) (kernel : Mode → Mode → Double → ℂ) (i : Site) : ℂ :=
  ∑ e, (∑ j, star (c e j) * star (μ j) * field i e j) * ∑ e', ∑ f, kernel e e' f

/-- The calibrated field that illuminates precisely the chosen dot,
with the same amplitude at each addressed dot for a given transition. -/
def idealPulse [DecidableEq Site] (amplitude : Mode → ℂ) (i : Site) (e : Mode) (j : Site) : ℂ :=
  if j = i then amplitude e else 0

/-- The line amplitude left after factoring out the addressed
dot's conjugate expansion coefficient and dipole. -/
def lineAmplitude (amplitude : Mode → ℂ) (kernel : Mode → Mode → Double → ℂ) (e : Mode) : ℂ :=
  amplitude e * ∑ e', ∑ f, kernel e e' f

/-- The local spectrum is a superposition of conjugated expansion coefficients,
conjugated local dipoles and their shared line amplitudes, as in endnote [34]. -/
def siteSpectrum (c : Mode → Site → ℂ) (μ : Site → ℂ) (lines : Mode → ℂ) (i : Site) : ℂ :=
  ∑ e, star (c e i) * star (μ i) * lines e

/-- Perfect localization in Eq. (5) gives the modal site-signal equation
used in the reconstruction on p. 8 and filtering on p. 9. -/
theorem localizedSignal_ideal [DecidableEq Site] (c : Mode → Site → ℂ) (μ : Site → ℂ)
    (amplitude : Mode → ℂ) (kernel : Mode → Mode → Double → ℂ) (i : Site) :
    localizedSignal c μ (idealPulse amplitude) kernel i =
      siteSpectrum c μ (lineAmplitude amplitude kernel) i := by
  unfold localizedSignal siteSpectrum
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.sum_eq_single i]
  · simp [idealPulse, lineAmplitude, mul_assoc]
  · intro j _ hj
    simp [idealPulse, hj]
  · simp

omit [Fintype Site] in
/-- After dividing by the local conjugate dipole, an isolated line gives
the conjugate expansion coefficients up to one common scalar, as on p. 8. -/
theorem isolated_proportional [DecidableEq Mode] (c : Mode → Site → ℂ) (μ : Site → ℂ)
    (lines : Mode → ℂ) (e : Mode) (i : Site)
    (hIsolated : ∀ a ≠ e, lines a = 0) (hDipole : μ i ≠ 0) :
    siteSpectrum c μ lines i / star (μ i) = star (c e i) * lines e := by
  unfold siteSpectrum
  rw [Finset.sum_eq_single e]
  · rw [mul_assoc, mul_comm (star (μ i)) (lines e), ← mul_assoc,
      mul_div_cancel_right₀ _ (star_ne_zero.mpr hDipole)]
  · intro a _ ha
    rw [hIsolated a ha, mul_zero]
  · simp

omit [Fintype Site] in
/-- If the nonzero common resonance amplitude is also calibrated,
the isolated-line formula returns the expansion coefficient itself up to conjugation. -/
theorem recover_isolated [DecidableEq Mode] (c : Mode → Site → ℂ) (μ : Site → ℂ)
    (lines : Mode → ℂ) (e : Mode) (i : Site)
    (hIsolated : ∀ a ≠ e, lines a = 0) (hDipole : μ i ≠ 0) (hResonance : lines e ≠ 0) :
    siteSpectrum c μ lines i / star (μ i) / lines e = star (c e i) := by
  rw [isolated_proportional c μ lines e i hIsolated hDipole, mul_div_cancel_right₀ _ hResonance]

/-- The calibrated ideal excitation in Eq. (5) recovers the conjugated
coefficient of an isolated state from its measured local DQCS. -/
theorem localized_coefficient [DecidableEq Site] [DecidableEq Mode]
    (c : Mode → Site → ℂ) (μ : Site → ℂ) (data : PathwayData Mode Double)
    (hbar Ω₁ Ω₂ delay : ℂ) (amplitude : Mode → ℂ) (e : Mode) (i : Site)
    (hIsolated : ∀ a ≠ e, lineAmplitude amplitude (pathwayKernel data hbar Ω₁ Ω₂ delay) a = 0)
    (hDipole : μ i ≠ 0)
    (hResonance : lineAmplitude amplitude (pathwayKernel data hbar Ω₁ Ω₂ delay) e ≠ 0) :
    localizedSignal c μ (idealPulse amplitude) (pathwayKernel data hbar Ω₁ Ω₂ delay) i /
      star (μ i) / lineAmplitude amplitude (pathwayKernel data hbar Ω₁ Ω₂ delay) e = star (c e i) := by
  rw [localizedSignal_ideal]
  exact recover_isolated c μ _ e i hIsolated hDipole hResonance

end QatlibQuantumMeasurement.Papers.NanoEmitter12
