module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.LocalSICTomo24

/-! ## Finite real-coordinate risk -/

section RealRisk

variable {W Coord : Type*} [Fintype W] [Fintype Coord]

/-- Total risk of a finite family of real coordinate tables: the weight `p w`
of outcome `w` times the squared deviation of the whole coordinate table from
the target, summed over outcomes. -/
noncomputable def totalRisk (p : W → ℝ) (T : W → Coord → ℝ)
    (target : Coord → ℝ) : ℝ :=
  ∑ w, p w * (∑ r, (T w r - target r) ^ 2)

/-- Risk contributed by a single coordinate `r`: the weighted squared deviation
`Σ_w p_w (T_w,r - target_r)²`. -/
noncomputable def coordRisk (p : W → ℝ) (T : W → Coord → ℝ)
    (target : Coord → ℝ) (r : Coord) : ℝ :=
  ∑ w, p w * (T w r - target r) ^ 2

/-- The total risk is exactly the sum of the coordinate risks: for finite index
sets the two summations commute, so
`Σ_w p_w Σ_r (T_w,r - target_r)² = Σ_r Σ_w p_w (T_w,r - target_r)²`. -/
theorem totalRisk_eq_sum_coordRisk (p : W → ℝ) (T : W → Coord → ℝ)
    (target : Coord → ℝ) :
    totalRisk p T target = ∑ r, coordRisk p T target r := by
  unfold totalRisk coordRisk
  calc (∑ w, p w * (∑ r, (T w r - target r) ^ 2))
      = ∑ w, ∑ r, p w * (T w r - target r) ^ 2 := by
        refine Finset.sum_congr rfl ?_
        intro w _
        rw [Finset.mul_sum]
    _ = ∑ r, ∑ w, p w * (T w r - target r) ^ 2 := Finset.sum_comm

/-- Comparison with abstract coordinate bounds: if every coordinate risk is at
least `L r`, then the total risk is at least `Σ_r L r`. This is the algebraic
step that turns coordinate-level lower bounds (for instance the diagonal
contributions of a Cramér–Rao bound) into a bound on the total risk. -/
theorem sum_coordLowerBound_le_totalRisk (p : W → ℝ) (T : W → Coord → ℝ)
    (target : Coord → ℝ) (L : Coord → ℝ)
    (hL : ∀ r, L r ≤ coordRisk p T target r) :
    ∑ r, L r ≤ totalRisk p T target := by
  rw [totalRisk_eq_sum_coordRisk]
  exact Finset.sum_le_sum fun r _ => hL r

end RealRisk

/-! ## Complex matrix entries -/

section ComplexRisk

variable {W I J : Type*} [Fintype W] [Fintype I] [Fintype J]

/-- Exact split of the entry error: the squared modulus of the difference of
two complex numbers is the sum of the squared differences of their real and
imaginary parts, with no cross term. -/
theorem normSq_sub_eq_re_im (a b : ℂ) :
    Complex.normSq (a - b) = (a.re - b.re) ^ 2 + (a.im - b.im) ^ 2 := by
  rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  ring

/-- Entry-summed complex risk: the weighted sum over outcomes of the squared
moduli of all matrix-entry errors. -/
noncomputable def matrixEntryRisk (p : W → ℝ) (T : W → Matrix I J ℂ)
    (target : Matrix I J ℂ) : ℝ :=
  ∑ w, p w * (∑ i, ∑ j, Complex.normSq (T w i j - target i j))

/-- The entry-summed complex risk is the entry-summed sum of the two real
quadratic risks of the real and imaginary coordinate tables. -/
theorem matrixEntryRisk_eq_realImag (p : W → ℝ) (T : W → Matrix I J ℂ)
    (target : Matrix I J ℂ) :
    matrixEntryRisk p T target
      = ∑ w, p w * (∑ i, ∑ j,
          (((T w i j).re - (target i j).re) ^ 2
            + ((T w i j).im - (target i j).im) ^ 2)) := by
  unfold matrixEntryRisk
  refine Finset.sum_congr rfl ?_
  intro w _
  refine congrArg (fun x => p w * x) ?_
  refine Finset.sum_congr rfl ?_
  intro i _
  refine Finset.sum_congr rfl ?_
  intro j _
  exact normSq_sub_eq_re_im (T w i j) (target i j)

end ComplexRisk

end QatlibQuantumMeasurement.Papers.LocalSICTomo24
