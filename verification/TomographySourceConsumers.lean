module

import QatlibQuantumMeasurement.Papers.AdaptiveQubit13.BinomialVariance
import QatlibQuantumMeasurement.Papers.CramerMPS10.EnergyCertificate
import QatlibQuantumMeasurement.Papers.LocalSICTomo24.PureStateLoss
import QatlibQuantumMeasurement.Papers.ProjTomog25.NormalizedProjection

open scoped ComplexConjugate ComplexOrder

example (N₀ n p : ℝ) (hn : 0 < n) (hp : p ≤ 1 / N₀) :
    p * (1 - p) / n ≤ 1 / (N₀ * n) :=
  QatlibQuantumMeasurement.Papers.AdaptiveQubit13.binomial_variance_le 1 N₀ n p hn hp

example {I : Type*} [Fintype I] [DecidableEq I] (g : I) (E w : I → ℝ)
    (hEg : E g = 0) (hE : ∀ i, i ≠ g → 1 ≤ E i)
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) :
    1 - w g ≤ ∑ i, E i * w i := by
  simpa only [one_mul] using
    QatlibQuantumMeasurement.Papers.CramerMPS10.spectral_energy_lower_bound hEg hE hw hsum

open QatlibQuantumMeasurement.Papers.LocalSICTomo24 in
example {I : Type*} [Fintype I] (x y : I → ℂ)
    (hx : ∑ i, Complex.normSq (x i) = 1) (hy : ∑ i, Complex.normSq (y i) = 1)
    (hxy : (∑ i, conj (x i) * y i) = 0) :
    (∑ i, ∑ j, Complex.normSq (pureDensity x i j - pureDensity y i j)) = 2 := by
  rw [pure_state_sq_hilbert_schmidt_eq x y hx hy, hxy, Complex.normSq_zero, sub_zero, mul_one]

open QatlibQuantumMeasurement.Papers.ProjTomog25 in
example {I : Type*} [Fintype I] (P : Matrix I I ℂ)
    (hP : P.conjTranspose = P) (hPP : P * P = P)
    {r : ℝ} (hr : 0 < r) (htrace : P.trace = (r : ℂ)) :
    (normalizedProjection P r).trace = 1 :=
  (normalizedProjection_isState P hP hPP hr htrace).2
