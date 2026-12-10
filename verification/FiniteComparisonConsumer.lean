module

import QatlibQuantumMeasurement.Papers.NussCher09.ErrorComparison

open QatlibQuantumMeasurement.Papers.NussCher09

/-- Equal weights reduce the classical overlap to a single sum of squared norms. -/
example {ι : Type*} (s : Finset ι) (x y : ι → ℂ) :
    (1 / 4 : ℝ) * (∑ i ∈ s, Complex.normSq (x i + y i)) ≤
      (1 / 2 : ℝ) * (∑ i ∈ s, (Complex.normSq (x i) + Complex.normSq (y i))) := by
  simpa only [one_mul, min_self] using
    quarter_classical_overlap_le s (fun _ => 1) (fun _ => 1) x y
      (fun _ _ => zero_le_one) (fun _ _ => zero_le_one)
