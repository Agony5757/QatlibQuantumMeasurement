module

import Mathlib.Tactic.NormNum
import QatlibQuantumMeasurement.Papers.WilliamsLoss16.PairMean

open scoped BigOperators

namespace LossMarginalC01Consumer

open QatlibQuantumMeasurement.Papers.WilliamsLoss16

private noncomputable def inputPair (i : Bool × Bool) : ℝ :=
  if i.1 = i.2 then 1 / 2 else 0

private noncomputable def halfEff (_ : Bool) : ℝ := 1 / 2

private def hit : Visible := ⟨(some false, some false), by simp⟩

private def counts (o : Visible) : ℕ := if o = hit then 1 else 0

private theorem inputPairNN (i : Bool × Bool) : 0 ≤ inputPair i := by
  unfold inputPair
  split <;> norm_num

private theorem halfEffIcc (i : Bool) : halfEff i ∈ Set.Icc (0 : ℝ) 1 := by
  norm_num [halfEff, Set.mem_Icc]

private theorem jointLoss : obsMass inputPair halfEff halfEff (none, none) = 1 / 4 := by
  rw [lostMass, Fintype.sum_prod_type]
  norm_num [inputPair, halfEff]

private theorem oneSeen : seenCount counts = 1 := by
  simp [seenCount, counts]

private theorem seenValue : seenProd inputPair halfEff halfEff counts = 1 / 8 := by
  have hh : obsMass inputPair halfEff halfEff hit.val = 1 / 8 := by
    dsimp only [hit]
    rw [bothMass]
    norm_num [inputPair, halfEff]
  unfold seenProd
  rw [Finset.prod_eq_single hit]
  · simpa [counts] using hh
  · intro o _ ho
    simp [counts, ho]
  · simp

private theorem lossBound : obsMass inputPair halfEff halfEff (none, none) < 1 := by
  rw [jointLoss]
  norm_num

/-- For a perfectly correlated bit pair with half-efficient detectors, the
summed likelihood of one observed false-false coincidence is 2/9. -/
theorem correlatedOnce :
    (∑' m, knownLike inputPair halfEff halfEff counts m) = 2 / 9 := by
  have hf : seenFacts counts = 1 := by
    unfold seenFacts
    apply Finset.prod_eq_one
    intro o _
    unfold counts
    split <;> rfl
  rw [(lossMarginal counts inputPairNN halfEffIcc halfEffIcc lossBound).tsum_eq,
    oneSeen, hf, seenValue, jointLoss]
  norm_num

/-- The same recorded coincidence has conditional mean 5/3 emitted pairs
under the fixed probabilities and detector efficiencies. -/
theorem correlatedMean :
    (∑' m : ℕ, ((m + seenCount counts : ℕ) : ℝ) *
      knownLike inputPair halfEff halfEff counts m) /
      (∑' m : ℕ, knownLike inputPair halfEff halfEff counts m) = 5 / 3 := by
  have hvis : 0 < seenProd inputPair halfEff halfEff counts := by
    rw [seenValue]
    norm_num
  have h := pairCountMean counts inputPairNN halfEffIcc halfEffIcc lossBound hvis
  dsimp only at h
  rw [h, oneSeen, jointLoss]
  norm_num

end LossMarginalC01Consumer
