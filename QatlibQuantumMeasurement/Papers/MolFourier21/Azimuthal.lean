module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Fixed arXiv:2107.13310v1, main Eqs. (2)–(3) and Supplementary
Eqs. (22)–(25). At a fixed polar angle and time, each magnetic projection
pair has a complex block amplitude. We integrate the azimuthal factors
with the 1/(2π) normalization of supplementary Eq. (22). -/

@[expose] public noncomputable section

namespace QatlibQuantumMeasurement.Papers.MolFourier21

open scoped ComplexConjugate Real
open MeasureTheory

/-- Two magnetic quantum numbers labelling a block of the rotational state. -/
abbrev Block := ℤ × ℤ

/-- The Fourier index of a single magnetic block. -/
def order (p : Block) : ℤ := p.1 - p.2

/-- The azimuthal phase of the spherical harmonic with projection m. -/
def mode (m : ℤ) (φ : ℝ) : ℂ := Complex.exp (Complex.I * m * φ)

/-- The measured finite azimuthal trace, with the polar and temporal data
absorbed in the reduced block densities b as in main Eq. (3). -/
def profile (s : Finset Block) (b : Block → ℂ) (φ : ℝ) : ℂ :=
  ∑ p ∈ s, b p / (2 * π) * mode (order p) φ

/-- The total reduced density visible in one Fourier sector. -/
def sector (s : Finset Block) (b : Block → ℂ) (k : ℤ) : ℂ :=
  ∑ p ∈ s with order p = k, b p

variable (s : Finset Block) (b : Block → ℂ) (k : ℤ)

/-- The product of two azimuthal phases, conjugating the second as in
main Eq. (2), is the difference mode. -/
theorem pair_mode (p : Block) (φ : ℝ) :
    mode p.1 φ * conj (mode p.2 φ) = mode (order p) φ := by
  simp only [mode, order, ← Complex.exp_conj, ← Complex.exp_add, map_mul, Complex.conj_I,
    Complex.conj_ofReal, map_intCast, Int.cast_sub]
  congr 1
  ring

/-- The full-period integral of each nonconstant integer mode vanishes. -/
theorem integrate_mode (m : ℤ) :
    (∫ φ in (0 : ℝ)..2 * π, mode m φ) = if m = 0 then (2 * π : ℂ) else 0 := by
  by_cases hm : m = 0
  · simp [hm, mode, intervalIntegral.integral_const, Complex.real_smul]
  · have hc : Complex.I * m ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)
    unfold mode
    rw [integral_exp_mul_complex hc, ite_eq_right hm]
    have he : Complex.I * m * ((↑(2 * π : ℝ)) : ℂ) = (m : ℂ) * (2 * π * Complex.I) := by
      push_cast
      ring
    rw [he, Complex.exp_int_mul_two_pi_mul_I]
    simp

/-- A single block contributes its full reduced amplitude at its own
difference index and zero at any other index. -/
theorem project_block (p : Block) (z : ℂ) :
    (∫ φ in (0 : ℝ)..2 * π, z / (2 * π) * mode (order p) φ * mode (-k) φ) =
      if order p = k then z else 0 := by
  have hp (φ : ℝ) : mode (order p) φ * mode (-k) φ = mode (order p - k) φ := by
    rw [mode, mode, mode, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [mul_assoc, hp]
  rw [intervalIntegral.integral_const_mul, integrate_mode]
  simp only [sub_eq_zero]
  split
  · exact div_mul_cancel₀ z (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  · rw [mul_zero]

/-- Supplementary Eqs. (22)–(23). The negative Fourier exponent selects the
whole sector, including all distinct pairs with the same difference. -/
theorem angular_integral :
    (∫ φ in (0 : ℝ)..2 * π, profile s b φ * mode (-k) φ) = sector s b k := by
  simp only [profile, Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum, sector, Finset.sum_filter]
  · exact Finset.sum_congr rfl fun p _ => project_block k p (b p)
  · intro p _
    apply Continuous.intervalIntegrable
    unfold mode
    fun_prop

/-- The positive exponent printed immediately after main Eq. (3) instead
selects the opposite difference under the same basis convention. -/
theorem positive_integral :
    (∫ φ in (0 : ℝ)..2 * π, profile s b φ * mode k φ) = sector s b (-k) := by
  simpa only [neg_neg] using angular_integral s b (-k)

/-- The common factor of supplementary Eq. (25) enforces the observed sum
when the current sector total is nonzero. -/
theorem scale_sector (measured : ℂ) (h : sector s b k ≠ 0) :
    sector s (fun p => measured / sector s b k * b p) k = measured := by
  unfold sector at *
  rw [← Finset.mul_sum, div_mul_cancel₀ _ h]

/-- Any redistribution preserving the sum of two colliding blocks is
invisible for the whole azimuthal trace. -/
theorem collision (p q : Block) (hpq : p ≠ q) (ho : order p = order q)
    (b' : Block → ℂ) (hs : b p + b q = b' p + b' q) :
    profile {p, q} b = profile {p, q} b' := by
  funext x
  simp only [profile, Finset.sum_pair hpq, ho, ← add_mul, ← add_div, hs]

/-- The two-mode outer product of (1, i) divided by its squared norm.
Only the four pairs with indices zero and one are used. -/
def phaseBlock (p : Block) : ℂ :=
  let v : ℤ → ℂ := fun m => if m = 0 then 1 else Complex.I
  v p.1 * conj (v p.2) / 2

/-- For a Hermitian rank-one coefficient array the two signed first
harmonics are opposite and nonzero. -/
theorem sign_witness :
    let s : Finset Block := {(0, 0), (0, 1), (1, 0), (1, 1)}
    (∫ φ in (0 : ℝ)..2 * π, profile s phaseBlock φ * mode (-1) φ) = Complex.I / 2 ∧
    (∫ φ in (0 : ℝ)..2 * π, profile s phaseBlock φ * mode 1 φ) = -Complex.I / 2 := by
  dsimp only
  rw [angular_integral, positive_integral]
  unfold sector
  simp only [Finset.sum_filter]
  norm_num [order, phaseBlock, Finset.sum_insert]

end QatlibQuantumMeasurement.Papers.MolFourier21
