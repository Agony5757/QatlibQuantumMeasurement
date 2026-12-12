module

import Mathlib.Tactic.NormNum
import QatlibQuantumMeasurement.Papers.IncompLowRank15.PauliSettingKernel

/-! A two-ion tomography design omitting the XZ setting. -/

open QatlibQuantumMeasurement.Papers.IncompLowRank15

private def omitted : Setting 2 := ![0, 2]

private def retained : Setting 2 := ![0, 1]

private theorem retained_ne : omitted ≠ retained := by
  intro h
  have h₁ := congrFun h (1 : Fin 2)
  norm_num [omitted, retained] at h₁

example (o : Outcome 2) :
    born (witness omitted true) retained o = 1 / 4 ∧
    born (witness omitted false) retained o = 1 / 4 := by
  constructor <;> rw [witness_born, ite_eq_right retained_ne, dimension_eq_pow] <;> norm_num

example :
    born (witness omitted true) omitted (fun _ => true) = 1 / 2 ∧
    born (witness omitted false) omitted (fun _ => true) = 0 := by
  constructor <;> rw [witness_born, ite_eq_left rfl, dimension_eq_pow] <;> norm_num [sign]

example (ρ : Matrix (Basis 2) (Basis 2) ℂ) :
    (ρ * maskedPauli omitted ![true, false]).trace.re =
      ∑ o, maskedSign ![true, false] o * born ρ omitted o :=
  masked_expectation_eq ρ omitted ![true, false]
