module

import QatlibQuantumMeasurement.Papers.NanoEmitter12.SpectralFilter
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin

namespace QatlibQuantumMeasurement.Verification.NanoEmitter12

open QatlibQuantumMeasurement.Papers.NanoEmitter12
open scoped BigOperators

private noncomputable def coefficients : Fin 3 → Fin 3 → ℂ :=
  ![![3 / 5, 4 / 5, 0], ![4 / 5, -(3 / 5), 0], ![0, 0, 1]]

private def dipoles : Fin 3 → ℂ := ![Complex.I, -Complex.I, 1]

private def amplitudes : Fin 3 → ℂ := ![2, 3, 5]

private def optics : PathwayData (Fin 3) (Fin 3) where
  toDoubleFourth e f := if e = 0 ∧ f = 0 then 1 else 0
  toDoubleThird _ _ := 0
  toGroundThird _ := 1
  toGroundFourth _ := 0
  secondPulse e _ := amplitudes e
  singleFrequency _ := 0
  doubleFrequency _ := 0
  doubleToSingleFrequency _ _ := 0

private noncomputable def observations (i : Fin 3) : ℂ :=
  localizedSignal coefficients dipoles (idealPulse fun _ => 1) (pathwayKernel optics 1 1 1 0) i

private theorem kernelSum (e : Fin 3) :
    (∑ e', ∑ f, pathwayKernel optics 1 1 1 0 e e' f) = amplitudes e := by
  simp [pathwayKernel, optics, Fin.sum_univ_three]

private theorem observations_eq :
    observations = siteSpectrum coefficients dipoles amplitudes := by
  have h : lineAmplitude (fun _ => 1) (pathwayKernel optics 1 1 1 0) = amplitudes := by
    funext e
    rw [lineAmplitude, kernelSum, one_mul]
  funext i
  rw [observations, localizedSignal_ideal, h]

private theorem orthonormal (a b : Fin 3) :
    ∑ i, star (coefficients a i) * coefficients b i = if a = b then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> norm_num [coefficients, Fin.sum_univ_three, star_div₀, Complex.conj_ofNat]

private theorem dipolesNonzero (i : Fin 3) : dipoles i ≠ 0 := by
  fin_cases i <;> simp [dipoles, Complex.I_ne_zero]

private def selectFirst (e : Fin 3) : ℂ := if e = 0 then 1 else 0

/-- With an isolated line, the calibrated local DQCS at the second dot
recovers the 4/5 coefficient of the first coupled mode. -/
theorem isolatedAtSecondDot :
    localizedSignal coefficients dipoles (idealPulse selectFirst) (pathwayKernel optics 1 1 1 0) 1 /
      star (dipoles 1) / 2 = 4 / 5 := by
  have hLines (e : Fin 3) : lineAmplitude selectFirst (pathwayKernel optics 1 1 1 0) e =
      selectFirst e * amplitudes e := by
    rw [lineAmplitude, kernelSum]
  have hIsolated (e : Fin 3) (he : e ≠ 0) :
      lineAmplitude selectFirst (pathwayKernel optics 1 1 1 0) e = 0 := by
    simp [hLines, selectFirst, he]
  have hRes : lineAmplitude selectFirst (pathwayKernel optics 1 1 1 0) 0 ≠ 0 := by
    norm_num [hLines, selectFirst, amplitudes]
  have h := localized_coefficient coefficients dipoles optics 1 1 1 0 selectFirst 0 1
    hIsolated (dipolesNonzero 1) hRes
  simpa [hLines, selectFirst, amplitudes, coefficients, star_div₀, Complex.conj_ofNat] using h

/-- Recover the first of three overlapping resonances from the phase-sensitive
local spectra of nontrivially mixed emitters. -/
theorem threeDotFirstLine :
    extractLine coefficients dipoles observations 0 = 2 := by
  rw [observations_eq, extractLine_eq coefficients dipoles amplitudes orthonormal dipolesNonzero]
  rfl

/-- Removing the first resonance keeps the amplitudes and relative phases
of the other two, whose combined far-field signal is 5 − 21i/5. -/
theorem threeDotFiltered :
    filteredSpectrum coefficients dipoles observations 0 =
      5 - (21 / 5 : ℂ) * Complex.I := by
  rw [observations_eq, filteredSpectrum_eq coefficients dipoles amplitudes orthonormal dipolesNonzero]
  have h : Finset.univ.erase (0 : Fin 3) = {1, 2} := by
    decide
  rw [h, Finset.sum_insert (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3))),
    Finset.sum_singleton]
  norm_num [coefficients, dipoles, amplitudes, Fin.sum_univ_three, Complex.conj_ofNat]
  ring

end QatlibQuantumMeasurement.Verification.NanoEmitter12
