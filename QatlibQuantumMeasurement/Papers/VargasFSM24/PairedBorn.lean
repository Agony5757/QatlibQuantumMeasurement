module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.VargasFSM24

open scoped ComplexConjugate

noncomputable section

/-- For complex amplitudes `u` and `z`, the difference of the squared moduli
`‖u+z‖² - ‖u-z‖²` equals `4 Re(conj u * z)`. -/
theorem normSq_add_sub_normSq (u z : ℂ) :
    Complex.normSq (u + z) - Complex.normSq (u - z) =
      4 * (conj u * z).re := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- Real specialization of the polarization identity: for a real scalar `r`
and a complex overlap `z`, `‖r+z‖² - ‖r-z‖² = 4 r Re z`. -/
theorem normSq_add_sub_normSq_ofReal (r : ℝ) (z : ℂ) :
    Complex.normSq ((r : ℂ) + z) - Complex.normSq ((r : ℂ) - z) =
      4 * r * z.re := by
  rw [normSq_add_sub_normSq]
  rw [Complex.conj_ofReal, Complex.re_ofReal_mul]
  ring

/-- A single complex overlap with real magnitude `a`, real coefficients
`β` and `γ`, and phase `φ`, written as
`a (β - i γ) (cos φ + i sin φ)`. -/
noncomputable def overlap (a β γ φ : ℝ) : ℂ :=
  (a : ℂ) * ((β : ℂ) - Complex.I * (γ : ℂ)) *
    ((Real.cos φ : ℂ) + Complex.I * (Real.sin φ : ℂ))

/-- The real part of the mixed real/imaginary overlap is
`a (β cos φ + γ sin φ)`. -/
lemma overlap_re (a β γ φ : ℝ) :
    (overlap a β γ φ).re = a * (β * Real.cos φ + γ * Real.sin φ) := by
  unfold overlap
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

/-- Finite-overlap form of Eq. (C8): with real `u = β₀ a₀` and overlaps
`z_j = a_j (β_j - i γ_j) (cos φ_j + i sin φ_j)`, the measurement probability
difference is
`P₊ - P₋ = 4 β₀ a₀ Σ_j a_j (β_j cos φ_j + γ_j sin φ_j)`. -/
theorem probability_difference (β0 a0 : ℝ) {ι : Type*} [Fintype ι]
    (a β γ φ : ι → ℝ) :
    Complex.normSq (((β0 * a0 : ℝ) : ℂ) +
        ∑ j, overlap (a j) (β j) (γ j) (φ j)) -
      Complex.normSq (((β0 * a0 : ℝ) : ℂ) -
        ∑ j, overlap (a j) (β j) (γ j) (φ j)) =
    4 * (β0 * a0) *
      ∑ j, a j * (β j * Real.cos (φ j) + γ j * Real.sin (φ j)) := by
  rw [normSq_add_sub_normSq_ofReal]
  change _ * Complex.reAddGroupHom (∑ j, overlap (a j) (β j) (γ j) (φ j)) = _
  rw [map_sum]
  have h : (∑ j, (overlap (a j) (β j) (γ j) (φ j)).re) =
      ∑ j, a j * (β j * Real.cos (φ j) + γ j * Real.sin (φ j)) := by
    exact Finset.sum_congr rfl
      (fun j _ => overlap_re (a j) (β j) (γ j) (φ j))
  change _ * (∑ j, (overlap (a j) (β j) (γ j) (φ j)).re) = _
  rw [h]

end

end QatlibQuantumMeasurement.Papers.VargasFSM24
