module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.Sugiyama13

/-- The affine offset for the positive, negative and no-detection outcomes. -/
noncomputable def lossyOffset (η : ℝ) : Fin 3 → ℝ :=
  ![η / 2, η / 2, 1 - η]

/-- The coefficient of the measured Bloch coordinate at each outcome. -/
noncomputable def lossyRow (η : ℝ) : Fin 3 → ℝ :=
  ![η / 2, -(η / 2), 0]

/-- The coordinate reconstruction row for the lossy Pauli setting. -/
noncomputable def lossyInvRow (η : ℝ) : Fin 3 → ℝ :=
  ![1 / η, -(1 / η), 0]

/-- The affine design has one nonzero coordinate row per detected setting. -/
noncomputable def lossyDesign (η : ℝ) (j a k : Fin 3) : ℝ :=
  if j = k then lossyRow η a else 0

/-- The inverse reads each coordinate from its own setting. -/
noncomputable def lossyInverse (η : ℝ) (i j a : Fin 3) : ℝ :=
  if j = i then lossyInvRow η a else 0

/-- The actual left inverse in (B12) for one qubit with positive efficiency. -/
theorem lossy_inverse_left (η : ℝ) (hη : η ≠ 0) (i k : Fin 3) :
    (∑ j, ∑ a, lossyInverse η i j a * lossyDesign η j a k) =
      if i = k then 1 else 0 := by
  rw [Finset.sum_eq_single i]
  · rw [Fin.sum_univ_three]
    by_cases h : i = k
    · simp [lossyInverse, lossyDesign, lossyInvRow, lossyRow, h]
      field_simp
      norm_num
    · simp [lossyInverse, lossyDesign, h]
  · intro j _ hj
    simp [lossyInverse, hj]
  · simp

/-- The absolute coefficient radius is zero for other settings and 1/η
for the setting used to reconstruct the coordinate. -/
noncomputable def lossyRadius (η : ℝ) (i j : Fin 3) : ℝ :=
  if j = i then 1 / η else 0

/-- Each coefficient lies in the interval used by the Hoeffding bound. -/
theorem lossy_coeff_range (η : ℝ) (hη : 0 < η) (i j a : Fin 3) :
    lossyInverse η i j a ∈ Set.Icc (-lossyRadius η i j) (lossyRadius η i j) := by
  have hp : 0 < 1 / η := one_div_pos.mpr hη
  by_cases h : j = i
  · fin_cases a <;> simp [lossyInverse, lossyRadius, lossyInvRow, h, Set.mem_Icc] <;> linarith
  · simp [lossyInverse, lossyRadius, h]

/-- The squared coefficient width divided by the shot count, summed over
settings, is 4/(η² nᵢ). -/
theorem lossy_coeff_width (η : ℝ) (n : Fin 3 → ℕ) (i : Fin 3) :
    (∑ j : Fin 3, (lossyRadius η i j - -lossyRadius η i j) ^ 2 / n j) =
      4 / (η ^ 2 * n i) := by
  rw [Finset.sum_eq_single i]
  · rw [show lossyRadius η i i = 1 / η by simp [lossyRadius], sub_neg_eq_add]
    rw [← add_div, show (1 : ℝ) + 1 = 2 by norm_num, div_pow, div_div]
    norm_num
  · intro j _ hj
    simp [lossyRadius, hj]
  · simp

end QatlibQuantumMeasurement.Papers.Sugiyama13
