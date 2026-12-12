module

import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import QatlibQuantumMeasurement.Papers.MaxEntVar13.EigenbasisVQT

open Matrix QatlibQuantumMeasurement.Papers.MaxEntVar13
open scoped ComplexOrder

/-! In a three-level computational basis with zero measured probability in
the first level, the minimax and entropy criteria favor the assembled matrix
with diagonal `(0, 1/2, 1/2)` over a pure state on an unmeasured level. -/

private def measured : Finset (Fin 3) := {0}

private def data (_ : Fin 3) : ℝ := 0

private def projectors (i : Fin 3) : Matrix (Fin 3) (Fin 3) ℂ :=
  diagonal fun j => if j = i then 1 else 0

private def competitor : Fin 3 → ℝ := ![0, 1, 0]

private theorem unmeasured : measuredᶜ.Nonempty := by decide

private theorem feasible : FitsEigenData measured data competitor := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [competitor]
  · norm_num [competitor, Fin.sum_univ_three]
  · intro i hi
    have he : i = 0 := by simpa [measured] using hi
    subst i
    norm_num [competitor, data]

private example :
    (eigenDensity projectors (eq22Coeffs measured data)).mat = diagonal ![0, 1 / 2, 1 / 2] ∧
      measuredᶜ.sup' unmeasured (eq22Coeffs measured data) ≤ measuredᶜ.sup' unmeasured competitor ∧
      entropy competitor ≤ entropy (eq22Coeffs measured data) := by
  refine ⟨?_, (eq29_unique measured unmeasured data competitor feasible).1,
    (eq22_entropy measured unmeasured data competitor feasible).1⟩
  have hcard : (({0} : Finset (Fin 3))ᶜ).card = 2 := by decide
  have hmean : residualMean ({0} : Finset (Fin 3)) data = 1 / 2 := by
    norm_num [residualMean, hcard, data]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [eigenDensity, projectors, eq22Coeffs, measured, data, hmean, Fin.sum_univ_three]

private example : (eigenDensity projectors (eq22Coeffs measured data)).IsState ∧
    vqtExpectation (projectors 0) (eigenDensity projectors (eq22Coeffs measured data)) = 0 := by
  have hfit := eq22_feasible measured unmeasured data
    (by intro i _; norm_num [data]) (by norm_num [data])
  refine ⟨eigen_state projectors _ ?_ ?_ hfit.1 hfit.2.1, ?_⟩
  · intro i
    apply Matrix.PosSemidef.diagonal
    intro j
    by_cases h : j = i <;> simp [h]
  · intro i
    fin_cases i <;> norm_num [projectors, Matrix.trace, Fin.sum_univ_three]
  · have hOrth : ∀ i j : Fin 3, (projectors i * projectors j).trace = if i = j then 1 else 0 := by
      intro i j
      fin_cases i <;> fin_cases j <;> norm_num [projectors, Matrix.trace, Fin.sum_univ_three]
    rw [eigen_expect projectors _ hOrth]
    exact hfit.2.2 0 (by simp [measured])
