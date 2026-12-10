module

import QatlibQuantumMeasurement.Papers.NussCher09.MeasuredBayes

open Set Filter MeasureTheory
open scoped Topology
open QatlibQuantumMeasurement.Papers.NussCher09

/-- Disjoint point masses on the real sample space have zero optimal error. -/
example : measuredBayesError (Measure.dirac (0 : ℝ)) (Measure.dirac 1) = 0 := by
  classical
  unfold measuredBayesError
  apply IsLeast.csInf_eq
  constructor
  · let test := ({1} : Set ℝ).indicator (fun _ : ℝ => (1 : ℝ))
    have ht : Measurable test := measurable_const.indicator (measurableSet_singleton _)
    have hb (x : ℝ) : test x ∈ Icc (0 : ℝ) 1 := by
      by_cases h : x = 1 <;> simp [test, h]
    refine ⟨test, ⟨ht,hb⟩, ?_⟩
    simp only [integral_dirac]
    norm_num [test]
  · rintro _ ⟨t, ⟨ht,hb⟩, rfl⟩
    simp only [integral_dirac]
    exact div_nonneg (add_nonneg (hb 0).1 (sub_nonneg.mpr (hb 1).2)) (by norm_num)

/-- The theorem imports for arbitrary probability measures on the real line,
with their Radon–Nikodym densities over the sum measure. -/
example (P Q : Measure ℝ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    let μ := P + Q
    let p := fun x => (P.rnDeriv μ x).toReal
    let q := fun x => (Q.rnDeriv μ x).toReal
    Tendsto (fun n => logRiskRate
      (measuredBayesError (Measure.pi fun _ : Fin n => P) (Measure.pi fun _ => Q)) n) atTop
      (𝓝 (sInf ((fun s => ENNReal.log (ENNReal.ofReal (measuredMoment μ p q s))) '' Icc 0 1))) :=
  classical_chernoff_measurable P Q
