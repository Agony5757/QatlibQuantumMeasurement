module

public import QatlibQuantumMeasurement.Papers.LocalSICTomo24.SICLaw
public import QatlibQuantumMeasurement.Papers.LocalSICTomo24.FisherGram
public import QatlibQuantumMeasurement.Papers.LocalSICTomo24.ScalarCR
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.FieldSimp

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.LocalSICTomo24

open Filter Matrix
open scoped Topology

/-- The finite Eq. (11) Fisher form is nonnegative for the actual normalized
product-SIC law of a physical MPDO. The scores specify the chosen parameters. -/
theorem sicFisher_quadratic_nonneg {I K J : Type*}
    [Fintype I] [DecidableEq I] [Fintype K] [Fintype J]
    (C : List (K → Bool → Matrix I I ℂ))
    (hpos : 0 < (densityOperator (C.map mpdoTensor)).trace.re)
    (score : (Fin (C.map mpdoTensor).length → Fin 4) → J → ℝ) (x : J → ℝ) :
    0 ≤ ∑ α, ∑ β, x α * fisherEntry (chainWeight C) score α β * x β :=
  fisherEntry_quadratic_nonneg _ _ (chainWeight_nonneg C hpos) x

/-- At an interior parameter of a differentiable finite probability model,
local unbiasedness and normalization give the scalar score moment required
by the Cramér–Rao inequality. -/
theorem scalarScore_moment {W : Type*} [Fintype W]
    (p : W → ℝ → ℝ) (p' v : W → ℝ) (θ : ℝ)
    (hd : ∀ w, HasDerivAt (p w) (p' w) θ) (hp : ∀ w, 0 < p w θ)
    (hn : (fun t => ∑ w, p w t) =ᶠ[𝓝 θ] fun _ => 1)
    (hu : (fun t => ∑ w, v w * p w t) =ᶠ[𝓝 θ] fun t => t) :
    (∑ w, p w θ * (v w - θ) * deriv (fun t => Real.log (p w t)) θ) = 1 := by
  have hn' : HasDerivAt (fun t => ∑ w, p w t) (∑ w, p' w) θ :=
    HasDerivAt.fun_sum (u := Finset.univ) (fun w _ => hd w)
  have hu' : HasDerivAt (fun t => ∑ w, v w * p w t) (∑ w, v w * p' w) θ :=
    HasDerivAt.fun_sum (u := Finset.univ) (fun w _ => (hd w).const_mul (v w))
  have hz : ∑ w, p' w = 0 :=
    hn'.unique ((hasDerivAt_const θ (1 : ℝ)).congr_of_eventuallyEq hn)
  have hb : ∑ w, v w * p' w = 1 :=
    hu'.unique ((hasDerivAt_id θ).congr_of_eventuallyEq hu)
  have hscore (w : W) : deriv (fun t => Real.log (p w t)) θ = p' w / p w θ :=
    ((hd w).log (hp w).ne').deriv
  calc
    (∑ w, p w θ * (v w - θ) * deriv (fun t => Real.log (p w t)) θ) =
        ∑ w, (v w * p' w - θ * p' w) := by
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [hscore]
      field_simp [(hp w).ne']
    _ = 1 := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hb, hz, mul_zero, sub_zero]

/-- The finite scalar Cramér–Rao inequality for a differentiable positive
model and a locally unbiased estimate, with no score-moment premise. -/
theorem scalarCR_local_unbiased {W : Type*} [Fintype W]
    (p : W → ℝ → ℝ) (p' v : W → ℝ) (θ : ℝ)
    (hd : ∀ w, HasDerivAt (p w) (p' w) θ) (hp : ∀ w, 0 < p w θ)
    (hn : (fun t => ∑ w, p w t) =ᶠ[𝓝 θ] fun _ => 1)
    (hu : (fun t => ∑ w, v w * p w t) =ᶠ[𝓝 θ] fun t => t)
    (hI : 0 < ∑ w, p w θ * (deriv (fun t => Real.log (p w t)) θ) ^ 2) :
    1 / (∑ w, p w θ * (deriv (fun t => Real.log (p w t)) θ) ^ 2) ≤
      ∑ w, p w θ * (v w - θ) ^ 2 :=
  scalar_cramer_rao (fun w => p w θ) v (fun w => deriv (fun t => Real.log (p w t)) θ)
    θ (fun w => (hp w).le) (scalarScore_moment p p' v θ hd hp hn hu) hI

/-- The normalized trace pairing with the actual product SIC effects. -/
noncomputable def sicBornWeight {N : ℕ} (ρ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)
    (w : Fin N → Fin 4) : ℝ :=
  (ρ * wordEffect w).trace.re / ρ.trace.re

/-- The word weights sum to one whenever the real state trace is nonzero,
by completeness of the product SIC effects. -/
theorem sum_sicBornWeight {N : ℕ} (ρ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)
    (hρ : ρ.trace.re ≠ 0) : ∑ w, sicBornWeight ρ w = 1 := by
  unfold sicBornWeight
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul]
  change (∑ w, Complex.reAddGroupHom (ρ * wordEffect w).trace) * ρ.trace.re⁻¹ = 1
  rw [← map_sum, ← Matrix.trace_sum, ← Matrix.mul_sum, sum_wordEffect, Matrix.mul_one]
  exact mul_inv_cancel₀ hρ

/-- Scalar Cramér–Rao for a differentiable one-parameter family measured by
the concrete product SIC POVM, under local unbiasedness and strict positivity
of the word probabilities at the parameter being estimated. -/
theorem sicBorn_scalarCR {N : ℕ} (ρ : ℝ → Matrix (Fin N → Bool) (Fin N → Bool) ℂ)
    (p' v : (Fin N → Fin 4) → ℝ) (θ : ℝ)
    (htr : ∀ᶠ t in 𝓝 θ, (ρ t).trace.re ≠ 0)
    (hd : ∀ w, HasDerivAt (fun t => sicBornWeight (ρ t) w) (p' w) θ)
    (hp : ∀ w, 0 < sicBornWeight (ρ θ) w)
    (hu : (fun t => ∑ w, v w * sicBornWeight (ρ t) w) =ᶠ[𝓝 θ] fun t => t)
    (hI : 0 < ∑ w, sicBornWeight (ρ θ) w *
      (deriv (fun t => Real.log (sicBornWeight (ρ t) w)) θ) ^ 2) :
    1 / (∑ w, sicBornWeight (ρ θ) w *
      (deriv (fun t => Real.log (sicBornWeight (ρ t) w)) θ) ^ 2) ≤
      ∑ w, sicBornWeight (ρ θ) w * (v w - θ) ^ 2 := by
  apply scalarCR_local_unbiased (fun w t => sicBornWeight (ρ t) w) p' v θ hd hp _ hu hI
  exact htr.mono fun t ht => sum_sicBornWeight (ρ t) ht

end QatlibQuantumMeasurement.Papers.LocalSICTomo24
