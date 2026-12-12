module

import QatlibQuantumMeasurement.Papers.FrameLip21.SecantSpectrum

open QatlibQuantumMeasurement.Papers.FrameLip21

/-- Test injectivity for two-column factors using only the polarized bound. -/
example (A : Fin 16 → Factor 4 4) (c : ℝ) (hc : 0 < c)
    (h : ∀ Z V : Factor 4 2, c * frobSq (tangent Z V) ≤ energy A (tangent Z V))
    (X Y : Factor 4 2) (hdata : beta A X = beta A Y) :
    QatlibQuantumMeasurement.Papers.FrameLip21.lift X = QatlibQuantumMeasurement.Papers.FrameLip21.lift Y :=
  lift_identified A hc ((lower_iff A c).mpr h) X Y hdata
