module

import QatlibQuantumMeasurement.Papers.LocalSICTomo24.IIDBasisBias

open MeasureTheory
open scoped ComplexOrder

namespace PhysicalBiasC01Consumer

open QatlibQuantumMeasurement.Papers.LocalSICTomo24

/-- A physical one-qubit estimate from two actual SIC measurements cannot
have the correct first population simultaneously at both basis states. -/
theorem twoShotBias (T : (Fin 2 → (Fin 1 → Fin 4)) → WordMatrix 1)
    (hpsd : ∀ x, (T x).PosSemidef) (htr : ∀ x, (T x).trace = 1) :
    ¬ ((∫ x, (T x (fun _ => false) (fun _ => false)).re ∂basisLaw 2 false) = 1 ∧
       (∫ x, (T x (fun _ => false) (fun _ => false)).re ∂basisLaw 2 true) = 0) :=
  sicBasisBias 2 T hpsd htr

end PhysicalBiasC01Consumer
