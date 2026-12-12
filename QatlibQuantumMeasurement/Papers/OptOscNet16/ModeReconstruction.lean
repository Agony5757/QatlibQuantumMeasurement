module

public import QatlibQuantumMeasurement.Papers.OptOscNet16.ReadoutMoments
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.OptOscNet16

open Matrix
open scoped BigOperators

variable {C M Mode : Type*} [Fintype C] [Fintype M] [Fintype Mode]
  [DecidableEq C] [DecidableEq M] [DecidableEq Mode]

/-- A unit gain on the requested mode, using the selected quadrature phase
of that mode, and zero gain on the other modes. -/
def singleSetting (j : Mode) (k : Mode) : ℝ := if k = j then 1 else 0

/-- The jointly measured signal of two selected modes. -/
def pairSetting (i j : Mode) : Mode → ℝ := singleSetting i + singleSetting j

omit [Fintype M] [DecidableEq M] in
private theorem mechanicalReadout_single (Q : Mode → Matrix M M ℂ) (j : Mode) :
    mechanicalReadout Q (singleSetting j) = Q j := by
  unfold mechanicalReadout
  rw [Finset.sum_eq_single j]
  · simp [singleSetting]
  · intro k _ hk
    simp [singleSetting, hk]
  · simp

omit [Fintype M] [DecidableEq M] in
private theorem mechanicalReadout_pair (Q : Mode → Matrix M M ℂ) (i j : Mode) :
    mechanicalReadout Q (pairSetting i j) = Q i + Q j := by
  unfold mechanicalReadout pairSetting
  simp only [Pi.add_apply, Complex.ofReal_add, add_smul, Finset.sum_add_distrib]
  exact congrArg₂ (· + ·) (mechanicalReadout_single Q i) (mechanicalReadout_single Q j)

/-- One single-mode setting gives the mode's expectation, with the sign
from Eq. (36). -/
theorem reconstruct_mode_mean (V : Matrix C C ℂ) (ρ : Matrix M M ℂ) (P : Matrix C C ℂ)
    (Q : Mode → Matrix M M ℂ) (j : Mode)
    (hV : V.trace = 1) (hρ : ρ.trace = 1) (hCentered : (V * P).trace = 0) :
    (ρ * Q j).trace = -readoutMoment V ρ P Q (singleSetting j) 1 := by
  rw [readout_first V ρ P Q _ hV hρ hCentered, mechanicalReadout_single, neg_neg]

/-- The diagonal second moment is the measured second moment minus the
optical vacuum contribution. -/
theorem reconstruct_mode_square (V : Matrix C C ℂ) (ρ : Matrix M M ℂ) (P : Matrix C C ℂ)
    (Q : Mode → Matrix M M ℂ) (j : Mode)
    (hV : V.trace = 1) (hρ : ρ.trace = 1) (hCentered : (V * P).trace = 0) :
    (ρ * Q j ^ 2).trace =
      readoutMoment V ρ P Q (singleSetting j) 2 - (V * P ^ 2).trace := by
  rw [readout_second V ρ P Q _ hV hρ hCentered, mechanicalReadout_single]
  ring

/-- Two single-mode settings and their joint setting recover the
symmetrized cross moment. The calibrated optical variance is added once
because two single-mode second moments are subtracted. -/
theorem reconstruct_mode_cross (V : Matrix C C ℂ) (ρ : Matrix M M ℂ) (P : Matrix C C ℂ)
    (Q : Mode → Matrix M M ℂ) (i j : Mode)
    (hV : V.trace = 1) (hρ : ρ.trace = 1) (hCentered : (V * P).trace = 0) :
    ((ρ * (Q i * Q j)).trace + (ρ * (Q j * Q i)).trace) / 2 =
      (readoutMoment V ρ P Q (pairSetting i j) 2 -
        readoutMoment V ρ P Q (singleSetting i) 2 -
        readoutMoment V ρ P Q (singleSetting j) 2 + (V * P ^ 2).trace) / 2 := by
  simp only [readout_second V ρ P Q _ hV hρ hCentered, mechanicalReadout_single,
    mechanicalReadout_pair, pow_two, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add]
  ring

/-- For quadratures on distinct commuting normal modes, Eq. (37)'s
cross moment is recovered directly by the same three settings. -/
theorem reconstruct_commuting_modes (V : Matrix C C ℂ) (ρ : Matrix M M ℂ) (P : Matrix C C ℂ)
    (Q : Mode → Matrix M M ℂ) (i j : Mode)
    (hV : V.trace = 1) (hρ : ρ.trace = 1) (hCentered : (V * P).trace = 0)
    (hComm : Commute (Q i) (Q j)) :
    (ρ * (Q i * Q j)).trace =
      (readoutMoment V ρ P Q (pairSetting i j) 2 -
        readoutMoment V ρ P Q (singleSetting i) 2 -
        readoutMoment V ρ P Q (singleSetting j) 2 + (V * P ^ 2).trace) / 2 := by
  have h := reconstruct_mode_cross V ρ P Q i j hV hρ hCentered
  rw [← hComm.eq] at h
  convert h using 1
  ring

end QatlibQuantumMeasurement.Papers.OptOscNet16
