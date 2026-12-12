module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

@[expose] public section

/-!
# The one-normal-coordinate boundary Laplace moment

The monomial moment in arXiv:1607.00948v1, Eqs. (8)–(9), for a strictly
linear normal phase and a constant amplitude with no tangent coordinates.
-/

namespace QatlibQuantumMeasurement.Papers.LaplaceQST16

open Filter MeasureTheory Set
open scoped Topology

/-- Eq. (8) on the original unit interval, with inward slope `-a` and
the maximum value set to zero. -/
public noncomputable def normalMoment (m : ℕ) (a N : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, x ^ m * Real.exp (-(a * N * x))

/-- The rescaling to the positive half-line used in the normal direction of Eq. (9). -/
public theorem scaled_normal_moment (m : ℕ) (a N : ℝ) (h : a * N ≠ 0) :
    (a * N) ^ (m + 1) * normalMoment m a N =
      ∫ t in (0 : ℝ)..(a * N), t ^ m * Real.exp (-t) := by
  have hcomp := intervalIntegral.integral_comp_mul_right
    (f := fun t : ℝ => t ^ m * Real.exp (-t)) (a := 0) (b := 1) h
  have hfun (x : ℝ) :
      (x * (a * N)) ^ m * Real.exp (-(x * (a * N))) =
        (a * N) ^ m * (x ^ m * Real.exp (-(a * N * x))) := by
    rw [mul_comm x (a * N), mul_pow]
    ring
  simp only [hfun, zero_mul, one_mul, smul_eq_mul, intervalIntegral.integral_const_mul] at hcomp
  rw [normalMoment, pow_succ, mul_comm ((a * N) ^ m), mul_assoc, hcomp, ← mul_assoc,
    mul_inv_cancel₀ h, one_mul]

private theorem model_integrable (m : ℕ) :
    IntegrableOn (fun t : ℝ => t ^ m * Real.exp (-t)) (Ioi 0) := by
  have h := Real.GammaIntegral_convergent (s := (m : ℝ) + 1) (by positivity)
  simpa only [add_sub_cancel_right, Real.rpow_natCast, mul_comm] using h

private theorem model_integral (m : ℕ) :
    (∫ t : ℝ in Ioi 0, t ^ m * Real.exp (-t)) = m.factorial := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (m : ℝ) + 1) (r := 1)
    (by positivity) zero_lt_one
  simpa only [add_sub_cancel_right, Real.rpow_natCast, one_mul, div_one,
    Real.one_rpow, Real.Gamma_nat_eq_factorial] using h

/-- For a constant amplitude and strictly linear inward phase, the normalized
moment in Eq. (9) converges to the exact factorial coefficient. -/
public theorem tendsto_normal_moment (m : ℕ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun N : ℝ => (a * N) ^ (m + 1) * normalMoment m a N)
      atTop (𝓝 (m.factorial : ℝ)) := by
  have hN : Tendsto (fun N : ℝ => a * N) atTop atTop := Tendsto.const_mul_atTop ha tendsto_id
  have hg := intervalIntegral_tendsto_integral_Ioi 0 (model_integrable m) hN
  rw [model_integral] at hg
  refine hg.congr' ?_
  filter_upwards [hN.eventually (eventually_gt_atTop (0 : ℝ))] with N hN
  exact (scaled_normal_moment m a N (ne_of_gt hN)).symm

end QatlibQuantumMeasurement.Papers.LaplaceQST16
