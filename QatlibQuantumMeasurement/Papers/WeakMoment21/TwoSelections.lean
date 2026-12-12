module

public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Fixed arXiv:2107.00573v1, Section II.A and Appendix A. The pure-state
recursion is expressed on a complex inner product space, with the inner product
conjugate-linear in its first input. -/

@[expose] public noncomputable section

namespace QatlibQuantumMeasurement.Papers.WeakMoment21

open scoped InnerProductSpace ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (A : Module.End ℂ H) (φ ψ : H)

/-- The component left after removing the mean from the acted-on postselection. -/
def residual : H := A φ - ⟪φ, A φ⟫_ℂ • φ

/-- The second postselection of Appendix A, defined by the normalized residual. -/
def partner : H := (‖residual A φ‖ : ℂ)⁻¹ • residual A φ

/-- The weak moment of order n for the two fixed states. -/
def moment (n : ℕ) : ℂ := ⟪φ, (A ^ n) ψ⟫_ℂ / ⟪φ, ψ⟫_ℂ

/-- The second postselection is orthogonal to a unit first postselection. -/
theorem partner_orthogonal (hφ : ‖φ‖ = 1) : ⟪φ, partner A φ⟫_ℂ = 0 := by
  simp [partner, residual, inner_smul_right, inner_sub_right, inner_self_eq_norm_sq_to_K, hφ]

/-- A nonzero residual gives a normalized, hence usable, partner. -/
theorem partner_unit (h : residual A φ ≠ 0) : ‖partner A φ‖ = 1 := by
  rw [partner, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

/-- The squared residual norm is the variance in Appendix A for a unit ket. -/
theorem spread_sq (hA : A.IsSymmetric) (hφ : ‖φ‖ = 1) :
    (‖residual A φ‖ : ℂ) ^ 2 = ⟪φ, A (A φ)⟫_ℂ - ⟪φ, A φ⟫_ℂ ^ 2 := by
  have ho : ⟪φ, residual A φ⟫_ℂ = 0 := by
    simp [residual, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hφ]
  calc
    _ = ⟪residual A φ, residual A φ⟫_ℂ := (inner_self_eq_norm_sq_to_K _).symm
    _ = ⟪A φ, residual A φ⟫_ℂ := by
      change ⟪A φ - ⟪φ, A φ⟫_ℂ • φ, residual A φ⟫_ℂ = _
      rw [inner_sub_left, inner_smul_left, ho, mul_zero, sub_zero]
    _ = _ := by
      rw [residual, inner_sub_right, inner_smul_right, hA φ (A φ), hA φ φ, pow_two]

/-- Equation (2) with the standard deviation written as the residual norm.
The identity continues to hold when the second component vanishes. -/
theorem split_postselection :
    A φ = ⟪φ, A φ⟫_ℂ • φ + (‖residual A φ‖ : ℂ) • partner A φ := by
  have hs : (‖residual A φ‖ : ℂ) • partner A φ = residual A φ := by
    by_cases h : residual A φ = 0
    · simp [partner, h]
    · exact smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h)) _
  rw [hs, residual, add_sub_cancel]

/-- The numerator split in Eq. (5) works before division, including dark outcomes. -/
theorem split_amplitude (hA : A.IsSymmetric) (x : H) :
    ⟪φ, A x⟫_ℂ = ⟪φ, A φ⟫_ℂ * ⟪φ, x⟫_ℂ +
      (‖residual A φ‖ : ℂ) * ⟪partner A φ, x⟫_ℂ := by
  have he : conj ⟪φ, A φ⟫_ℂ = ⟪φ, A φ⟫_ℂ := by
    rw [inner_conj_symm, hA φ φ]
  calc
    _ = ⟪A φ, x⟫_ℂ := (hA φ x).symm
    _ = ⟪⟪φ, A φ⟫_ℂ • φ + (‖residual A φ‖ : ℂ) • partner A φ, x⟫_ℂ :=
      congrArg (fun y => ⟪y, x⟫_ℂ) (split_postselection A φ)
    _ = _ := by rw [inner_add_left, inner_smul_left, inner_smul_left, he, Complex.conj_ofReal]

/-- Equation (3) eliminates the overlap ratio using just the first weak value. -/
theorem first_moment (hA : A.IsSymmetric) (h : ⟪φ, ψ⟫_ℂ ≠ 0) :
    moment A φ ψ 1 = ⟪φ, A φ⟫_ℂ +
      (‖residual A φ‖ : ℂ) * ⟪partner A φ, ψ⟫_ℂ / ⟪φ, ψ⟫_ℂ := by
  rw [moment, pow_one, split_amplitude A φ hA, add_div, mul_div_cancel_right₀ _ h]

/-- Equation (6) for any positive order, assuming both postselection overlaps
are nonzero. The only moment at the higher order is the output. -/
theorem step (hA : A.IsSymmetric) (h : ⟪φ, ψ⟫_ℂ ≠ 0)
    (hp : ⟪partner A φ, ψ⟫_ℂ ≠ 0) (n : ℕ) :
    moment A φ ψ (n + 1) =
      ⟪φ, A φ⟫_ℂ * (moment A φ ψ n - moment A (partner A φ) ψ n) +
        moment A (partner A φ) ψ n * moment A φ ψ 1 := by
  rw [first_moment A φ ψ hA h]
  unfold moment
  rw [pow_succ', Module.End.mul_apply, split_amplitude A φ hA]
  field_simp
  ring

/-- Result 1, Eq. (4), uses only first moments measured at the two postselections. -/
theorem second_moment (hA : A.IsSymmetric) (h : ⟪φ, ψ⟫_ℂ ≠ 0)
    (hp : ⟪partner A φ, ψ⟫_ℂ ≠ 0) :
    moment A φ ψ 2 = ⟪φ, A φ⟫_ℂ * (moment A φ ψ 1 - moment A (partner A φ) ψ 1) +
      moment A (partner A φ) ψ 1 * moment A φ ψ 1 :=
  step A φ ψ hA h hp 1

/-- In the zero-spread case all moments are powers of the mean, with no
second postselection denominator. -/
theorem zero_spread (hA : A.IsSymmetric) (h : ⟪φ, ψ⟫_ℂ ≠ 0)
    (hr : residual A φ = 0) (n : ℕ) :
    moment A φ ψ n = ⟪φ, A φ⟫_ℂ ^ n := by
  induction n with
  | zero => simp [moment, div_self h]
  | succ n ih =>
    rw [pow_succ', ← ih]
    unfold moment
    rw [pow_succ', Module.End.mul_apply, split_amplitude A φ hA, hr]
    simp [mul_div_assoc]

end QatlibQuantumMeasurement.Papers.WeakMoment21
