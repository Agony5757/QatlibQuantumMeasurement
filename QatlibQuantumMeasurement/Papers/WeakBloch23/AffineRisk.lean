module

public import QatlibQuantumMeasurement.Papers.LocalSICTomo24.EmpiricalMSE
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-!
# Calibrated weak readout and the geometry of Bloch risk

[WeakBloch23], arXiv:2305.04579v1, pp. 2–3, Eqs. (1)–(3) and Fig. 2.
Each of three orthogonal Pauli axes receives n independent Bernoulli shots,
so the total is N = 3n. Equation (3) is interpreted as the mean squared
Euclidean error, not the variance of its scalar length.
-/

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.WeakBloch23

open QatlibQuantumMeasurement.Papers.LocalSICTomo24
noncomputable section

/-- Calibrated probability of recording zero on an axis with coordinate x. -/
def probability (a b x : ℝ) : ℝ := (a + b * x) / 2

/-- Inverse readout calibration of the observed zero frequency f. -/
def estimate (a b f : ℝ) : ℝ := (2 * f - a) / b

/-- Probability mass on a single bit. True denotes the recorded zero event. -/
def mass (p : ℝ) (z : Bool) : ℝ := if z then p else 1 - p

/-- The indicator whose empirical mean is the measured zero frequency. -/
def hit (z : Bool) : ℝ := if z then 1 else 0

/-- Binomial frequency error on one axis obtained directly from the
product law of n individual binary outcomes, including p=0 and p=1. -/
theorem frequency_mse {n : ℕ} (hn : 0 < n) (p : ℝ) :
    ∑ z : Fin n → Bool, iidMass (mass p) z * (empMean hit z - p) ^ 2 = p * (1 - p) / n := by
  have hsum : ∑ z, mass p z = 1 := by simp [mass]
  have hmean : ∑ z, mass p z * hit z = p := by simp [mass, hit]
  have h := empiricalMean_mse (mass p) hsum hn.ne' hit
  dsimp only at h
  rw [hmean] at h
  rw [h]
  congr 1
  simp [mass, hit]
  ring

/-- Inverse calibration multiplies the one-axis frequency residual by 2/b. -/
theorem residual (a : ℝ) {b : ℝ} (hb : b ≠ 0) (x f : ℝ) :
    estimate a b f - x = (2 / b) * (f - probability a b x) := by
  unfold estimate probability
  field_simp
  ring

/-- Expected squared error of the calibrated coordinate over all bit strings. -/
def axisRisk (n : ℕ) (a b x : ℝ) : ℝ :=
  ∑ z : Fin n → Bool, iidMass (mass (probability a b x)) z * (estimate a b (empMean hit z) - x) ^ 2

/-- One-axis risk propagates the exact binomial variance through a
nonzero readout contrast. -/
theorem axis_risk {n : ℕ} (hn : 0 < n) (a : ℝ) {b : ℝ} (hb : b ≠ 0) (x : ℝ) :
    axisRisk n a b x = 4 / (n * b ^ 2) * (probability a b x * (1 - probability a b x)) := by
  have h (z : Fin n → Bool) :
      iidMass (mass (probability a b x)) z * (estimate a b (empMean hit z) - x) ^ 2 =
        (2 / b) ^ 2 * (iidMass (mass (probability a b x)) z *
          (empMean hit z - probability a b x) ^ 2) := by
    rw [residual a hb]
    ring
  unfold axisRisk
  simp_rw [h]
  rw [← Finset.mul_sum, frequency_mse hn]
  ring

/-- Sum of the marginal risks, equal to mean squared Euclidean error
in the three orthogonal Pauli coordinates. -/
def risk (n : ℕ) (a b : ℝ) (r : Fin 3 → ℝ) : ℝ := ∑ j, axisRisk n a b (r j)

/-- The coefficient of Eq. (3) is 12/(N b²) for N=3n total shots. -/
theorem bloch_mse {n : ℕ} (hn : 0 < n) (a : ℝ) {b : ℝ} (hb : b ≠ 0) (r : Fin 3 → ℝ) :
    risk n a b r = 12 / ((3 * n : ℝ) * b ^ 2) *
      ∑ j, probability a b (r j) * (1 - probability a b (r j)) := by
  unfold risk
  simp_rw [axis_risk hn a hb]
  rw [← Finset.mul_sum]
  ring

/-- Probability-space form of Eq. (3): risk decreases with squared
distance from the center of the probability cube. -/
theorem centered_risk {n : ℕ} (hn : 0 < n) (a : ℝ) {b : ℝ} (hb : b ≠ 0) (r : Fin 3 → ℝ) :
    risk n a b r = 12 / ((3 * n : ℝ) * b ^ 2) *
      (3 / 4 - ∑ j, (probability a b (r j) - 1 / 2) ^ 2) := by
  rw [bloch_mse hn a hb, Fin.sum_univ_three, Fin.sum_univ_three]
  ring

/-- On the fixed-radius Bloch sphere through (t,t,t), the excess risk
over the diagonal point is a constant times the squared chord distance. -/
theorem excess_risk {n : ℕ} (hn : 0 < n) (a : ℝ) {b t : ℝ} (hb : b ≠ 0) (ht : t ≠ 0)
    (r : Fin 3 → ℝ) (hr : ∑ j, r j ^ 2 = 3 * t ^ 2) :
    risk n a b r - risk n a b (fun _ => t) =
      (a - 1) * b / ((n : ℝ) * b ^ 2 * t) * ∑ j, (r j - t) ^ 2 := by
  rw [bloch_mse hn a hb, bloch_mse hn a hb]
  simp only [Fin.sum_univ_three, probability] at hr ⊢
  have hn' : (n : ℝ) ≠ 0 := by positivity
  field_simp
  linear_combination -12 * b * (a + b * t - 1) * hr

/-- A diagonal direction with the sign selected by the calibration offset
minimizes the exact risk among all points with the same Bloch radius. -/
theorem diagonal_optimal {n : ℕ} (hn : 0 < n) (a : ℝ) {b t : ℝ} (hb : b ≠ 0)
    (ht : 0 < t) (hs : 0 ≤ (a - 1) * b) (r : Fin 3 → ℝ) (hr : ∑ j, r j ^ 2 = 3 * t ^ 2) :
    risk n a b (fun _ => t) ≤ risk n a b r := by
  rw [← sub_nonneg, excess_risk hn a hb ht.ne' r hr]
  exact mul_nonneg (div_nonneg hs (by positivity)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- At the Bloch origin, ideal calibration and one shot per axis yield
constant squared error 3 on every outcome. Thus scalar length has zero
variance even though Eq. (3) gives a positive mean squared error. -/
theorem constant_error (z : Fin 3 → Bool) :
    ∑ j, (estimate 1 1 (hit (z j)) - 0) ^ 2 = 3 := by
  have h (b : Bool) : (estimate 1 1 (hit b) - 0) ^ 2 = 1 := by
    cases b <;> norm_num [estimate, hit]
  simp_rw [h]
  simp

end
end QatlibQuantumMeasurement.Papers.WeakBloch23
