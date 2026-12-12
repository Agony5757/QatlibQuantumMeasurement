module

import QatlibQuantumMeasurement.Papers.DerkaFinite97.MeanFidelity

namespace QatlibQuantumMeasurement.Verification.DerkaFinite97

open Matrix MeasureTheory QatlibQuantumMeasurement.Papers.DerkaFinite97
open scoped ComplexOrder

/-- The nine equally spaced angular effects for two identical qubits
are positive, resolve the identity, and attain isotropic mean fidelity 3/4. -/
theorem twoCopyAngularPOVM (μ : Measure Spinor) (hμ : IsotropicQubit μ) :
    (∀ r s, (effect 2 twoAngles twoWeights r s).PosSemidef) ∧
    (∑ r, ∑ s, effect 2 twoAngles twoWeights r s) = 1 ∧
    meanFidelity 2 twoAngles twoWeights μ = 3 / 4 := by
  refine ⟨angular_effect_positive 2 twoAngles twoWeights two_polar_complete.2,
    angular_effect_complete 2 twoAngles twoWeights two_polar_complete.1, ?_⟩
  rw [angular_mean_fidelity 2 twoAngles twoWeights two_polar_complete.1 μ hμ]
  norm_num

end QatlibQuantumMeasurement.Verification.DerkaFinite97
