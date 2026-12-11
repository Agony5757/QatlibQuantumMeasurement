module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.DeBurgh08

/-- The four signs of a regular tetrahedron, in a fixed Bloch coordinate frame. -/
def tetraSigns : Fin 4 → Fin 3 → ℝ :=
  ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]]

/-- The tetrahedral qubit effect (I + a · σ)/4 for the normalized sign axis a. -/
noncomputable def tetraEffect (i : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  let x := ((tetraSigns i 0 / Real.sqrt 3 : ℝ) : ℂ)
  let y := ((tetraSigns i 1 / Real.sqrt 3 : ℝ) : ℂ)
  let z := ((tetraSigns i 2 / Real.sqrt 3 : ℝ) : ℂ)
  fun i j => if i = j then (if i = 0 then 1 + z else 1 - z) / 4
    else (if i = 0 then x - Complex.I * y else x + Complex.I * y) / 4

/-- The tetrahedron supplies the resolution of the identity used in Eq. (18). -/
theorem sum_tetraEffect : (∑ i : Fin 4, tetraEffect i) = 1 := by
  ext i j
  rw [Matrix.sum_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;>
    norm_num [tetraEffect, tetraSigns, Matrix.one_apply] <;> ring

/-- The four effects have Born weights summing to the state trace. -/
theorem sum_tetraBorn (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    (∑ i : Fin 4, (ρ * tetraEffect i).trace) = ρ.trace := by
  rw [← Matrix.trace_sum, ← Matrix.mul_sum, sum_tetraEffect, mul_one]

open MeasureTheory in
/-- Eq. (19) is unbiased under the count means of the complete measurement set. -/
theorem flux_estimator_mean {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (counts : Fin 4 → Ω → ℝ) (prob : Fin 4 → ℝ) (flux t : ℝ) (ht : t ≠ 0)
    (hcount : ∀ i, Integrable (counts i) μ)
    (hmean : ∀ i, (∫ x, counts i x ∂μ) = (flux * t) * prob i)
    (htotal : ∑ i, prob i = 1) :
    (∫ x, (∑ i, counts i x) / t ∂μ) = flux := by
  simp_rw [div_eq_mul_inv]
  rw [integral_mul_const, integral_finsetSum Finset.univ (fun i _ => hcount i)]
  simp_rw [hmean]
  rw [← Finset.mul_sum, htotal, mul_one]
  field_simp

end QatlibQuantumMeasurement.Papers.DeBurgh08
