module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-! Fixed arXiv:2212.14627v1, Section III.B. The finite spectral model
uses the rotating-frame zero-frequency matrix. Physical applications of
Eq. (8) require nonsingular transition denominators. -/

@[expose] public noncomputable section

namespace QatlibQuantumMeasurement.Papers.KerrProbe22

open scoped ComplexConjugate

variable {ι : Type*}

/-- Coefficient of the population commutator sum in Eq. (8). The detuning
for the ordered transition m → n is denoted by δ m n. -/
def calibration (κex κtot : ℝ) (δ : ι → ι → ℝ) (X : ι → ι → ℂ)
    (Y : ι → ℝ) (m n : ι) : ℂ :=
  κex * X m n / (Complex.I * δ m n + κtot * X n n * conj (X m m) -
    κtot / 2 * ((Y n : ℂ) + Y m))

variable [Fintype ι] [DecidableEq ι]

/-- The zero-frequency matrix with diagonal populations w. -/
def diagonal (w : ι → ℂ) (m n : ι) : ℂ := if m = n then w m else 0

/-- Two logical populations in Eq. (9), supported on levels a and b. -/
def weights (a b : ι) (p : ℂ) (m : ι) : ℂ :=
  (if m = a then p else 0) + (if m = b then 1 - p else 0)

/-- The sum over k in the numerator of Eq. (8). -/
def numerator (X ρ : ι → ι → ℂ) (m n : ι) : ℂ :=
  ∑ k, (conj (X k n) * ρ k m - ρ n k * conj (X m k))

/-- Reflection coefficient in Eqs. (7)–(8), with the fixed calibration
factored out of the sum over k. -/
def reflection (C X ρ : ι → ι → ℂ) : ℂ :=
  1 + ∑ m, ∑ n, C m n * numerator X ρ m n

/-- The weak-probe, negligible-bit-flip approximation of Eq. (9). -/
def response (C X : ι → ι → ℂ) (a b : ι) (p : ℂ) : ℂ :=
  reflection C X (diagonal (weights a b p))

variable (C X : ι → ι → ℂ) (a b : ι)

/-- The two-level input has unit trace for every complex interpolation parameter. -/
theorem weight_total (p : ℂ) : ∑ m, weights a b p m = 1 := by
  simp [weights, Finset.sum_add_distrib]

/-- Substitution of a diagonal matrix collapses the two k sums to the
population difference of the individual transition. -/
theorem diagonal_numerator (w : ι → ℂ) (m n : ι) :
    numerator X (diagonal w) m n = conj (X m n) * (w m - w n) := by
  simp [numerator, diagonal, Finset.sum_sub_distrib, mul_ite, ite_mul]
  ring

/-- Equal populations of a pair remove that transition from the signal. -/
theorem equal_populations (w : ι → ℂ) (m n : ι) (h : w m = w n) :
    numerator X (diagonal w) m n = 0 := by
  rw [diagonal_numerator, h, sub_self, mul_zero]

omit [Fintype ι] in
private theorem weights_affine (p : ℂ) (m : ι) :
    weights a b p m = weights a b 0 m + p * (weights a b 1 m - weights a b 0 m) := by
  unfold weights
  split_ifs <;> ring

/-- The whole finite sum of transitions is affine in the initial population,
without selecting a single resonance. -/
theorem affine (p : ℂ) :
    response C X a b p = response C X a b 0 +
      p * (response C X a b 1 - response C X a b 0) := by
  unfold response reflection
  simp only [diagonal_numerator, add_sub_add_left_eq_sub]
  rw [add_assoc, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [weights_affine a b p m, weights_affine a b p n]
  ring

/-- The complex difference of two readouts equals the contrast times
the difference of their real populations. -/
theorem difference (p q : ℝ) :
    response C X a b p - response C X a b q =
      ((p - q : ℝ) : ℂ) * (response C X a b 1 - response C X a b 0) := by
  rw [affine _ _ _ _ (p : ℂ), affine _ _ _ _ (q : ℂ), Complex.ofReal_sub]
  ring

/-- The absolute sensitivity used in Section IV is the exact real-axis
distance scaling, including vanishing contrast. -/
theorem distance (p q : ℝ) :
    ‖response C X a b p - response C X a b q‖ =
      |p - q| * ‖response C X a b 1 - response C X a b 0‖ := by
  rw [difference, norm_mul, Complex.norm_real, Real.norm_eq_abs]

/-- Endpoint calibration recovers the population in the complex plane. -/
theorem recover (p : ℝ) (hc : response C X a b 1 ≠ response C X a b 0) :
    (response C X a b p - response C X a b 0) /
      (response C X a b 1 - response C X a b 0) = (p : ℂ) := by
  rw [affine _ _ _ _ (p : ℂ), add_sub_cancel_left, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hc)]

/-- A nonzero complex contrast is necessary and sufficient to distinguish
all real interpolation parameters, hence all physical populations. -/
theorem injective_iff :
    Function.Injective (fun p : ℝ => response C X a b p) ↔
      response C X a b 1 ≠ response C X a b 0 := by
  constructor
  · intro hi h
    exact one_ne_zero (hi (a₁ := 1) (a₂ := 0) (by simpa using h))
  · intro hc p q he
    dsimp only at he
    apply Complex.ofReal_injective
    rw [← recover C X a b p hc, ← recover C X a b q hc, he]

/-- The exact amplification of additive calibration noise in the inferred
complex population is the reciprocal sensitivity. -/
theorem noise_error (p : ℝ) (noise : ℂ) (hc : response C X a b 1 ≠ response C X a b 0) :
    ‖(response C X a b p + noise - response C X a b 0) /
      (response C X a b 1 - response C X a b 0) - (p : ℂ)‖ =
      ‖noise‖ / ‖response C X a b 1 - response C X a b 0‖ := by
  rw [add_sub_right_comm, add_div, recover C X a b p hc, add_sub_cancel_left, norm_div]

end QatlibQuantumMeasurement.Papers.KerrProbe22
