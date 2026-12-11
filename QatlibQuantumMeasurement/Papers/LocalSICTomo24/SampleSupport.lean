module

public import QatlibQuantumMeasurement.Papers.LocalSICTomo24.IIDFisher
public import Mathlib.MeasureTheory.Measure.Real

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.LocalSICTomo24

open MeasureTheory

/-- A finite law whose singleton masses are iid products assigns measure
zero to tuples containing a zero-weight observation. -/
theorem zero_sample_support {W : Type*} [Fintype W] {M : ℕ}
    [MeasurableSpace (Fin M → W)] [MeasurableSingletonClass (Fin M → W)]
    (p : W → ℝ) (μ : Measure (Fin M → W)) [IsFiniteMeasure μ]
    (hμ : ∀ x : Fin M → W, μ.real {x} = iidMass p x) :
    μ.real {x | ∃ i, p (x i) = 0} = 0 := by
  classical
  let s : Finset (Fin M → W) := Finset.univ.filter (fun x => ∃ i, p (x i) = 0)
  have hs : {x | ∃ i, p (x i) = 0} = (s : Set (Fin M → W)) := by
    ext x
    simp [s]
  rw [hs, ← sum_measureReal_singleton]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [hμ, iidMass]
  obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hx).2
  exact Finset.prod_eq_zero (Finset.mem_univ i) hi

end QatlibQuantumMeasurement.Papers.LocalSICTomo24
