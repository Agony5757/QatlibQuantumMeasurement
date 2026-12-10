module

public import QatlibQuantumMeasurement.Papers.NussCher09.ClassicalLimit
public import Mathlib.Topology.UniformSpace.Dini

/-! Finite approximation of the Chernoff exponent, including a vanishing
optimal moment. The density and product-measure bounds are supplied separately. -/

public section

set_option autoImplicit false

open Set Filter
open scoped Topology

namespace QatlibQuantumMeasurement.Papers.NussCher09

private theorem minimum_value {g : ℝ → ℝ} {s : Set ℝ} {x : ℝ}
    (hx : x ∈ s) (hm : IsMinOn g s x) : sInf (g '' s) = g x := by
  apply IsLeast.csInf_eq
  exact ⟨⟨x, hx, rfl⟩, fun _ ⟨y, hy, he⟩ => he ▸ hm hy⟩

/-- The minimum of a monotone continuous approximation converges to the
minimum of its pointwise continuous limit on the compact Chernoff interval. -/
theorem chernoff_minima_tendsto (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ)
    (hF : ∀ k, ContinuousOn (F k) (Icc 0 1))
    (hmono : ∀ t ∈ Icc (0 : ℝ) 1, Monotone (F · t))
    (hf : ContinuousOn f (Icc 0 1))
    (h : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (F · t) atTop (𝓝 (f t))) :
    Tendsto (fun k => sInf (F k '' Icc 0 1)) atTop (𝓝 (sInf (f '' Icc 0 1))) := by
  have hs : (Icc (0 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
  obtain ⟨x, hx, hxMin⟩ := isCompact_Icc.exists_isMinOn hs hf
  have hu := Monotone.tendstoUniformlyOn_of_forall_tendsto isCompact_Icc hF hmono hf h
  rw [minimum_value hx hxMin]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hu) ε hε] with k hk
  obtain ⟨y, hy, hyMin⟩ := isCompact_Icc.exists_isMinOn hs (hF k)
  rw [minimum_value hy hyMin, Real.dist_eq, abs_lt]
  have hx' := hk x hx
  have hy' := hk y hy
  rw [Real.dist_eq, abs_lt] at hx' hy'
  have hxy : f x ≤ f y := hxMin hy
  have hyx : F k y ≤ F k x := hyMin hx
  exact ⟨by linarith [hy'.2], by linarith [hx'.1]⟩

/-- Nonnegative risks squeezed between a Chernoff moment's power and
finite-alphabet overlaps with limiting optimal moment have the same log rate. -/
theorem chernoff_limit_of_finite_bounds {I : ℕ → Type*} [∀ k, Fintype (I k)]
    (p q : ∀ k, I k → ℝ) (hp : ∀ k i, 0 ≤ p k i) (hq : ∀ k i, 0 ≤ q k i)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (m : ℝ) (hm : 0 ≤ m)
    (happrox : Tendsto (fun k => sInf (chernoffMass (p k) (q k) '' Icc 0 1))
      atTop (𝓝 m))
    (hlower : ∀ k n, productOverlap (p k) (q k) n ≤ r n)
    (hupper : ∀ n, r n ≤ m ^ n) :
    Tendsto (fun n => logRiskRate (r n) n) atTop (𝓝 (ENNReal.log (ENNReal.ofReal m))) := by
  rcases hm.eq_or_lt with hzero | hmPos
  · subst m
    rw [ENNReal.ofReal_zero, ENNReal.log_zero]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hne : n ≠ 0 := by omega
    have he : r n = 0 := le_antisymm (by simpa only [zero_pow hne] using hupper n) (hr n)
    simp [he, logRiskRate]
  · rw [ENNReal.log_ofReal_of_pos hmPos]
    let M := fun k => sInf (chernoffMass (p k) (q k) '' Icc 0 1)
    have hPos : ∀ᶠ k in atTop, 0 < M k :=
      happrox.eventually (Ioi_mem_nhds hmPos)
    have hLog : Tendsto (fun k => (Real.log (M k) : EReal)) atTop (𝓝 (Real.log m : EReal)) :=
      EReal.tendsto_coe.mpr ((Real.continuousAt_log hmPos.ne').tendsto.comp happrox)
    refine tendsto_order.2 ⟨?_, ?_⟩
    · intro lo hlo
      obtain ⟨k, hk, hkPos⟩ := ((hLog.eventually (Ioi_mem_nhds hlo)).and hPos).exists
      have hfin := finite_chernoff_extended (p k) (q k) (hp k) (hq k)
        (by norm_num : (0 : ℝ) < 1)
      change Tendsto (fun n => logRiskRate (1 * productOverlap (p k) (q k) n) n) atTop
        (𝓝 (ENNReal.log (ENNReal.ofReal (M k)))) at hfin
      rw [ENNReal.log_ofReal_of_pos hkPos] at hfin
      filter_upwards [hfin.eventually (Ioi_mem_nhds hk)] with n hn
      exact hn.trans_le (logRiskRate_mono (by simpa only [one_mul] using hlower k n) n)
    · intro hi hhi
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      have hne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      have he : logRiskRate (m^n) n = (Real.log m : EReal) := by
        rw [logRiskRate, ite_eq_left (pow_pos hmPos _), Real.log_pow]
        congr 1
        field_simp
      exact ((logRiskRate_mono (hupper n) n).trans_eq he).trans_lt hhi

end QatlibQuantumMeasurement.Papers.NussCher09
