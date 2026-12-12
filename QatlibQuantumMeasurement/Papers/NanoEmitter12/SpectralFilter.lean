module

public import QatlibQuantumMeasurement.Papers.NanoEmitter12.LocalizedResponse
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.NanoEmitter12

open scoped BigOperators

variable {Site Mode : Type*} [Fintype Site] [Fintype Mode]

/-- The line-amplitude formula on p. 9 uses the conjugated dipole
in the denominator, as in the signal model of endnote [34]. -/
noncomputable def extractLine (c : Mode → Site → ℂ) (μ observed : Site → ℂ) (a : Mode) : ℂ :=
  ∑ i, c a i * (observed i / star (μ i))

/-- Divide by the conjugated local dipole and project on the chosen orthonormal
exciton. This recovers its amplitude, even when other resonances overlap. -/
theorem extractLine_eq [DecidableEq Mode] (c : Mode → Site → ℂ) (μ : Site → ℂ)
    (lines : Mode → ℂ)
    (hOrth : ∀ e a, ∑ i, star (c e i) * c a i = if e = a then 1 else 0)
    (hDipole : ∀ i, μ i ≠ 0) (a : Mode) :
    extractLine c μ (siteSpectrum c μ lines) a = lines a := by
  have hNorm (i : Site) :
      siteSpectrum c μ lines i / star (μ i) = ∑ e, star (c e i) * lines e := by
    have h : siteSpectrum c μ lines i = (∑ e, star (c e i) * lines e) * star (μ i) := by
      rw [siteSpectrum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro e _
      ring
    rw [h, mul_div_cancel_right₀ _ (star_ne_zero.mpr (hDipole i))]
  simp only [extractLine, hNorm, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ e, (∑ i, star (c e i) * c a i) * lines e := by
      apply Finset.sum_congr rfl
      intro e _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      simp only [hOrth]
      rw [Finset.sum_eq_single a]
      · simp
      · intro e _ he
        simp [he]
      · simp

/-- The far-field signal obtained by summing the measured localized spectra. -/
def farField (observed : Site → ℂ) : ℂ := ∑ i, observed i

/-- Subtract the estimated contribution of the chosen line from the far-field
spectrum, with the same site coefficients as in the p. 9 expression. -/
noncomputable def filteredSpectrum (c : Mode → Site → ℂ) (μ observed : Site → ℂ) (a : Mode) : ℂ :=
  farField observed - ∑ i, star (c a i) * star (μ i) * extractLine c μ observed a

/-- The source filter leaves exactly the other lines, with their original
amplitudes and dipole weights. The identity holds at each spectral point. -/
theorem filteredSpectrum_eq [DecidableEq Mode] (c : Mode → Site → ℂ) (μ : Site → ℂ)
    (lines : Mode → ℂ)
    (hOrth : ∀ e a, ∑ i, star (c e i) * c a i = if e = a then 1 else 0)
    (hDipole : ∀ i, μ i ≠ 0) (a : Mode) :
    filteredSpectrum c μ (siteSpectrum c μ lines) a =
      ∑ e ∈ Finset.univ.erase a, ∑ i, star (c e i) * star (μ i) * lines e := by
  rw [filteredSpectrum, extractLine_eq c μ lines hOrth hDipole a]
  unfold farField siteSpectrum
  rw [Finset.sum_comm, ← Finset.sum_erase_add _ _ (Finset.mem_univ a), add_sub_cancel_right]

end QatlibQuantumMeasurement.Papers.NanoEmitter12
