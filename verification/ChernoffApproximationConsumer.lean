import QatlibQuantumMeasurement.Papers.NussCher09.MeasurableApproximation

open Set Filter
open scoped Topology
open QatlibQuantumMeasurement.Papers.NussCher09

/-- The approximation theorem can use the existing finite Chernoff overlap,
including alphabets with unequal or disjoint support. -/
example {I : Type*} [Fintype I] (p q : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) :
    Tendsto (fun n => logRiskRate (productOverlap p q n) n) atTop
      (𝓝 (ENNReal.log (ENNReal.ofReal (sInf (chernoffMass p q '' Icc 0 1))))) := by
  obtain ⟨s, hs, hmin⟩ := exists_supportMoment_min p q
  have he := supportMoment_eq_inf p q hp hq hs hmin
  have hm : 0 ≤ sInf (chernoffMass p q '' Icc 0 1) := by
    rw [← he]
    unfold supportMoment chernoffMass
    exact Finset.sum_nonneg fun i _ => mul_nonneg (Real.rpow_nonneg (hp i) _)
      (Real.rpow_nonneg (hq i) _)
  exact chernoff_limit_of_finite_bounds (I := fun _ => I) (fun _ => p) (fun _ => q)
    (fun _ => hp) (fun _ => hq) (productOverlap p q)
    (fun n => Finset.sum_nonneg fun i _ => le_min (copyWeight_nonneg hp n i)
      (copyWeight_nonneg hq n i))
    _ hm tendsto_const_nhds (fun _ _ => le_rfl) (fun n => he ▸ productOverlap_le_supportMoment p q hp hq hs n)

open MeasureTheory in
/-- On a probability space, constant densities recover the minimum of
their constant masses raised to the power of the copy count. -/
example {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (c d : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d) (n : ℕ) :
    measuredOverlap μ (fun _ => c) (fun _ => d) n ≤ (min c d)^n := by
  have h₀ := measured_overlap_le_moment μ (fun _ => c) (fun _ => d)
    (fun _ => hc) (fun _ => hd) (integrable_const c) (integrable_const d)
    (s := 0) (by norm_num) n
  have h₁ := measured_overlap_le_moment μ (fun _ => c) (fun _ => d)
    (fun _ => hc) (fun _ => hd) (integrable_const c) (integrable_const d)
    (s := 1) (by norm_num) n
  by_cases h : c ≤ d
  · simpa [measuredMoment, min_eq_left h] using h₀
  · simpa [measuredMoment, min_eq_right (le_of_not_ge h)] using h₁
