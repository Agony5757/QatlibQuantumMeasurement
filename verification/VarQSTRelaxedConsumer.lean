module

import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import QatlibQuantumMeasurement.Papers.VarQST10.RelaxedSDP

open Matrix QatlibQuantumMeasurement.Papers.VarQST10
open scoped ComplexOrder

/-! Two projectors resolve the identity, but the supplied positive outcomes
sum to `3/2`. The measured bands nevertheless admit a state with finite
relative slack, and the midpoint of two explicit feasible pairs is feasible. -/

private def measured (i : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  diagonal fun j => if i = j then 1 else 0

private noncomputable def noisy (_ : Fin 2) : ℝ := 3 / 4

private def pureZero : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, 0]

private theorem mixed_value (i : Fin 2) : effectValue (measured i) (mixedState 2) = 1 / 2 := by
  have hTrace : (measured i).trace = 1 := by
    fin_cases i <;> norm_num [measured, Matrix.trace_fin_two]
  rw [effectValue, mixedState, Matrix.smul_mul, one_mul, Matrix.trace_smul, hTrace,
    Complex.real_smul, mul_one]
  norm_num

private theorem mixed_fit : SDPFeasible measured noisy (mixedState 2) (fun _ => 1 / 3) := by
  have h : ∀ i, 0 < noisy i := by intro i; norm_num [noisy]
  have hWitness := mixed_feasible (by decide) measured noisy h
  convert hWitness using 1
  funext i
  rw [mixed_value]
  norm_num [fitSlack, noisy]

private theorem pure_fit : SDPFeasible measured noisy pureZero (fun _ => 1) := by
  have hPSD : pureZero.PosSemidef :=
    Matrix.PosSemidef.diagonal fun i => by fin_cases i <;> simp
  refine ⟨hPSD, by norm_num [pureZero, Matrix.trace_fin_two], ?_⟩
  intro i
  fin_cases i <;>
    norm_num [noisy, effectValue, pureZero, measured, Matrix.trace_fin_two]

private example :
    ((1 / 2 : ℝ) • (mixedState 2, fun _ : Fin 2 => (1 / 3 : ℝ)) +
      (1 / 2 : ℝ) • (pureZero, fun _ : Fin 2 => (1 : ℝ))) ∈
      {x : Matrix (Fin 2) (Fin 2) ℂ × (Fin 2 → ℝ) | SDPFeasible measured noisy x.1 x.2} :=
  feasible_convex measured noisy mixed_fit pure_fit (by norm_num) (by norm_num) (by norm_num)
