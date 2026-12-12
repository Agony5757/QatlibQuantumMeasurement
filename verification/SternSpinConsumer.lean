module

import QatlibQuantumMeasurement.Papers.SternSpin20.SymmetricEvolution

open QatlibQuantumMeasurement.Papers.SternSpin20
open scoped BigOperators

namespace SternSpinConsumer

private theorem zeroKinetic_reflect : ReflectionInvariant 0 := by
  intro u v hUnit f q
  rfl

private theorem immediateDetection_reflect : ReflectionInvariant LinearMap.id := by
  intro u v hUnit f q
  rfl

/-- In a two-term launch from the circular Gaussian with the magnetic
coupling turned on and immediate detection, opposite σ₂ eigenstates
agree at every pixel, including the center of the screen. -/
theorem oppositeYSpin_same_pixels (q : Screen) :
    intensity (detectorTaylor 0 LinearMap.id 1 0 2 q) 0 1 0 =
      intensity (detectorTaylor 0 LinearMap.id 1 0 2 q) 0 (-1) 0 :=
  detectorTaylor_ignores_s₂ 0 LinearMap.id zeroKinetic_reflect immediateDetection_reflect
    1 0 2 q 0 1 (-1) 0

/-- A finite two-pixel bin is also unable to distinguish the two spin inputs. -/
theorem oppositeYSpin_same_bin :
    ∑ q ∈ ({((3 : ℝ), (4 : ℝ)), ((0 : ℝ), (0 : ℝ))} : Finset Screen),
      intensity (detectorTaylor 0 LinearMap.id 1 0 2 q) 0 1 0 =
    ∑ q ∈ ({((3 : ℝ), (4 : ℝ)), ((0 : ℝ), (0 : ℝ))} : Finset Screen),
      intensity (detectorTaylor 0 LinearMap.id 1 0 2 q) 0 (-1) 0 := by
  exact Finset.sum_congr rfl (fun q _ => oppositeYSpin_same_pixels q)

end SternSpinConsumer
