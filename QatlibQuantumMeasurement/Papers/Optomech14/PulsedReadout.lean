module

public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Pulsed optomechanical readout

[Optomech14], arXiv:1406.1013v1, Sec. IV, Eqs. (14)–(17). We start after
linearization with independent shot and phase noise and the fixed-angle
mechanical marginal. No oscillator dynamics or quantum instrument is assumed
to have been derived from this classical model.
-/

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.Optomech14

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal
noncomputable section

/-- Eq. (15) in shot-noise units, with phase-noise standard deviation σ. -/
def ordering (χ σ : ℝ) : ℝ := -(1 + 2 * σ ^ 2) / χ ^ 2

/-- The marginal of the scaled readout. Shot noise has variance 1/2,
phase noise has variance σ², and both are divided by the pulse gain χ. -/
def readout (χ σ : ℝ) (μ : Measure ℝ) : Measure ℝ :=
  ((μ.map (χ * ·)) ∗ (gaussianReal 0 (1 / 2) ∗ gaussianReal 0 (σ ^ 2).toNNReal)).map (χ⁻¹ * ·)

/-- The two independent noises yield the Fourier smoothing in Eq. (15),
for any finite input marginal at a fixed homodyne angle. -/
theorem readout_char {χ : ℝ} (hχ : χ ≠ 0) (σ : ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    charFun (readout χ σ μ) t =
      charFun μ t * Complex.exp ((ordering χ σ : ℂ) * t ^ 2 / 4) := by
  rw [readout, charFun_map_mul, charFun_conv, charFun_map_mul, ← mul_assoc χ,
    mul_inv_cancel₀ hχ, one_mul, gaussianReal_conv_gaussianReal,
    charFun_gaussianReal, add_zero]
  have hσ : ((σ ^ 2).toNNReal : ℂ) = (σ : ℂ) ^ 2 := by
    exact_mod_cast Real.coe_toNNReal _ (sq_nonneg σ)
  congr 2
  unfold ordering
  push_cast
  rw [hσ]
  ring

/-- Exact knowledge of the readout law identifies the clean marginal.
This cancellation gives no stability bound for a noisy Fourier estimate. -/
theorem readout_injective {χ : ℝ} (hχ : χ ≠ 0) (σ : ℝ) (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : readout χ σ μ = readout χ σ ν) : μ = ν := by
  apply Measure.ext_of_charFun
  funext t
  apply mul_right_cancel₀ (Complex.exp_ne_zero ((ordering χ σ : ℂ) * t ^ 2 / 4))
  rw [← readout_char hχ, ← readout_char hχ, h]

/-- The negativity prerequisite s > −1 in the paragraph following Eq. (15)
uses twice the phase variance when translated back into pulse gain. -/
theorem ordering_threshold {χ : ℝ} (hχ : χ ≠ 0) (σ : ℝ) :
    -1 < ordering χ σ ↔ 1 + 2 * σ ^ 2 < χ ^ 2 := by
  rw [ordering, lt_div_iff₀ (sq_pos_of_ne_zero hχ)]
  simp only [neg_one_mul, neg_lt_neg_iff]

/-- At gain 3 and phase deviation 2 the printed inequality holds, yet the
ordering parameter equals the Husimi endpoint, exposing the missing factor. -/
theorem printed_gap : 1 + (2 : ℝ) ^ 2 < 3 ^ 2 ∧ ordering 3 2 = -1 := by
  norm_num [ordering]

/-- Eq. (17)'s posterior denominator for mean thermal occupation n. -/
def precision (χ σ n : ℝ) : ℝ := χ ^ 2 + (1 + 2 * σ ^ 2) / (1 + 2 * n)

/-- The posterior location for optical outcome p. -/
def position (χ σ n p : ℝ) : ℝ := χ * p / precision χ σ n

/-- The posterior width squared in Eq. (17). -/
def widthSq (χ σ n : ℝ) : ℝ := (1 + 2 * σ ^ 2) / (2 * precision χ σ n)

private theorem precision_pos (χ σ : ℝ) {n : ℝ} (hn : 0 ≤ n) : 0 < precision χ σ n := by
  unfold precision
  positivity

/-- Multiplying the Gaussian likelihood from Eq. (14) by the thermal
prior completes the square at exactly the mean and variance in Eq. (17).
The residual term is independent of the mechanical position x. -/
theorem conditional_square (χ σ : ℝ) {n : ℝ} (hn : 0 ≤ n) (p x : ℝ) :
    (p - χ * x) ^ 2 / (1 + 2 * σ ^ 2) + x ^ 2 / (1 + 2 * n) =
      (x - position χ σ n p) ^ 2 / (2 * widthSq χ σ n) +
        p ^ 2 / ((1 + 2 * n) * precision χ σ n) := by
  have hd := (precision_pos χ σ hn).ne'
  have hs : 0 < 1 + 2 * σ ^ 2 := by positivity
  have ht : 0 < 1 + 2 * n := by positivity
  unfold position widthSq
  field_simp
  unfold precision
  field_simp
  ring

private theorem precision_limit (χ σ : ℝ) :
    Tendsto (precision χ σ) atTop (nhds (χ ^ 2)) := by
  have ht : Tendsto (fun n : ℝ => 1 + 2 * n) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  unfold precision
  simpa only [add_zero] using
    (tendsto_const_nhds (x := χ ^ 2)).add
      ((tendsto_const_nhds (x := 1 + 2 * σ ^ 2)).div_atTop ht)

/-- In the large thermal occupation limit the posterior mean is the
scaled optical outcome at every nonzero pulse gain. -/
theorem position_limit {χ : ℝ} (hχ : χ ≠ 0) (σ p : ℝ) :
    Tendsto (fun n => position χ σ n p) atTop (nhds (p / χ)) := by
  have he : χ * p / χ ^ 2 = p / χ := by field_simp
  rw [← he]
  exact tendsto_const_nhds.div (precision_limit χ σ) (pow_ne_zero _ hχ)

/-- The limiting position variance is precisely minus half the tomography
ordering parameter, the link between Eqs. (15) and (17). -/
theorem width_limit {χ : ℝ} (hχ : χ ≠ 0) (σ : ℝ) :
    Tendsto (widthSq χ σ) atTop (nhds (-ordering χ σ / 2)) := by
  have he : -ordering χ σ / 2 = (1 + 2 * σ ^ 2) / (2 * χ ^ 2) := by
    unfold ordering
    ring
  rw [he]
  exact tendsto_const_nhds.div (tendsto_const_nhds.mul (precision_limit χ σ))
    (mul_ne_zero (by norm_num) (pow_ne_zero _ hχ))

end
end QatlibQuantumMeasurement.Papers.Optomech14
