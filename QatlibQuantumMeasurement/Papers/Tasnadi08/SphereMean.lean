module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory

namespace QatlibQuantumMeasurement.Papers.Tasnadi08

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The affine density of the continuous Bloch-sphere measurement in Eq. (51). -/
noncomputable def sphereDensity (r n : Fin 3 → ℝ) : ℝ :=
  1 + ∑ j, r j * n j

/-- The first and second spherical moments in Eq. (58) give one third of the
input Bloch coordinate under the outcome density, as used in Eq. (59). -/
theorem integral_outcome_coordinate (μ : Measure Ω) (n : Ω → Fin 3 → ℝ) (r : Fin 3 → ℝ)
    (i : Fin 3) (hi : Integrable (fun x => n x i) μ)
    (hij : ∀ j, Integrable (fun x => n x i * n x j) μ)
    (hfirst : ∫ x, n x i ∂μ = 0)
    (hsecond : ∀ j, (∫ x, n x i * n x j ∂μ) = if j = i then 1 / 3 else 0) :
    (∫ x, n x i * sphereDensity r (n x) ∂μ) = r i / 3 := by
  have hsum : ∀ j, Integrable (fun x => r j * (n x i * n x j)) μ :=
    fun j => (hij j).const_mul (r j)
  have hpoint (x : Ω) :
      n x i * sphereDensity r (n x) = n x i + ∑ j, r j * (n x i * n x j) := by
    rw [sphereDensity, mul_add, mul_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  simp_rw [hpoint]
  rw [integral_add hi (integrable_finsetSum Finset.univ fun j _ => hsum j),
    integral_finsetSum Finset.univ (fun j _ => hsum j), hfirst, zero_add]
  simp_rw [integral_const_mul, hsecond]
  simp [mul_ite, div_eq_mul_inv]

/-- Given the outcome means from Eq. (59), the rescaled sample mean in Eq. (57)
is unbiased in each Bloch coordinate. -/
theorem integral_rescaled_mean (μ : Measure Ω) (N : ℕ) (hN : 0 < N)
    (samples : Fin N → Ω → ℝ) (r : ℝ)
    (hi : ∀ k, Integrable (samples k) μ)
    (hmeans : ∀ k, (∫ x, samples k x ∂μ) = r / 3) :
    (∫ x, (3 / (N : ℝ)) * ∑ k, samples k x ∂μ) = r := by
  rw [integral_const_mul, integral_finsetSum Finset.univ (fun k _ => hi k)]
  simp only [hmeans, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  field_simp

end QatlibQuantumMeasurement.Papers.Tasnadi08
