module

import QatlibQuantumMeasurement.Papers.Ling08.CountLikelihood
import QatlibQuantumMeasurement.Papers.Ling08.MultinomialAccuracy

/-!
# Ordinary consumer for `Ling08` (`0807.0991v1`)

Exercises the tetrahedral instrument matrix and its exact inverse (Eq. 1), the single-qubit
trace-distance identity, exact multinomial pattern multiplicities and Eq. (3) expected trace
distance, unbiasedness, exact `E[D²] = (9 - ‖s‖²) / (4 N)`, `O(N^{-1/2})` scaling, and the
finite-copy sample-complexity guarantee.
-/

namespace Ling08Consumer

open QatlibQuantumMeasurement.Papers.Ling08 Filter Topology

example (S : Fin 4 → ℝ) :
    (instrumentMatrixInv lingTetrahedron).mulVec ((instrumentMatrix lingTetrahedron).mulVec S) = S :=
  linear_reconstruction_exact lingTetrahedron_isRegular S

example (s₁ s₂ : Fin 3 → ℝ) :
    (1 / 2 : ℝ) * (qubitDensity s₁ - qubitDensity s₂).traceNorm =
      (1 / 2 : ℝ) * Real.sqrt (∑ k : Fin 3, (s₁ k - s₂ k) ^ 2) :=
  qubit_traceDist_eq_half_blochDist s₁ s₂

example {N : ℕ} (p : Fin 4 → ℝ) (loss : (Fin 4 → ℕ) → ℝ) :
    ∑ data : Fin N → Fin 4, (∏ i : Fin N, p (data i)) * loss (seqCounts data) =
      ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 4)) N,
        (Nat.multinomial (Finset.univ : Finset (Fin 4)) k : ℝ) *
          (∏ j : Fin 4, p j ^ k j) * loss k :=
  expected_loss_eq_multinomial_sum p loss

example (s : Fin 3 → ℝ) {N : ℕ} (hN : 0 < N) :
    expectedSqTraceDist lingTetrahedron s N = (9 - ∑ k : Fin 3, s k ^ 2) / (4 * (N : ℝ)) :=
  expectedSqTraceDist_eq lingTetrahedron_isRegular s hN

example {s : Fin 3 → ℝ} (hs : ∑ k : Fin 3, s k ^ 2 ≤ 1) :
    Tendsto (fun N : ℕ => expectedTraceDist lingTetrahedron s N) atTop (𝓝 0) :=
  expectedTraceDist_tendsto_zero lingTetrahedron_isRegular hs

example {s : Fin 3 → ℝ} (hs : ∑ k : Fin 3, s k ^ 2 ≤ 1) {ε : ℝ} (hε : 0 < ε)
    {N : ℕ} (hN : (9 - ∑ k : Fin 3, s k ^ 2) / (4 * ε ^ 2) ≤ (N : ℝ)) :
    expectedTraceDist lingTetrahedron s N ≤ ε :=
  sample_complexity_tetrahedral lingTetrahedron_isRegular hs hε hN

end Ling08Consumer
