import QatlibQuantumMeasurement.Papers.ExcRing16.FockRingGram

open QatlibQuantumMeasurement.Papers.ExcRing16
open scoped BigOperators

private noncomputable def threePhase : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / 3)

private theorem threePhase_primitive : IsPrimitiveRoot threePhase (2 * 1 + 1) := by
  simpa [threePhase] using Complex.isPrimitiveRoot_exp 3 (by decide)

example : (∑ n ∈ Finset.range 3, gramContribution (c := 1) 1 n threePhase (0,0) (0,1)) = 0 :=
  resolved_ring_blocks 1 2 threePhase_primitive (0,0) (0,1) (by simp [frequency])

example : gramContribution (c := 1) 1 0 threePhase (0,0) (0,0) =
    3 * ((Real.exp (-1) : ℂ)) * ((Real.exp (-1) : ℂ)) := by
  rw [ring_gram 1 0 threePhase_primitive]
  norm_num [radial, laguerre, Finset.sum_range_succ]
