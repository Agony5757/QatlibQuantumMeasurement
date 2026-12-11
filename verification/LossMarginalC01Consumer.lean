module

import Mathlib.Tactic.NormNum
import QatlibQuantumMeasurement.Papers.WilliamsLoss16.Marginal

open scoped BigOperators

namespace LossMarginalC01Consumer

open QatlibQuantumMeasurement.Papers.WilliamsLoss16

private noncomputable def inputPair (i : Bool × Bool) : ℝ :=
  if i.1 = i.2 then 1 / 2 else 0

private noncomputable def halfEff (_ : Bool) : ℝ := 1 / 2

private def hit : Visible := ⟨(some false, some false), by simp⟩

private def counts (o : Visible) : ℕ := if o = hit then 1 else 0

/-- For a perfectly correlated bit pair with half-efficient detectors, the
summed likelihood of one observed false-false coincidence is 2/9. -/
theorem correlatedOnce :
    (∑' m, knownLike inputPair halfEff halfEff counts m) = 2 / 9 := by
  have hp (i : Bool × Bool) : 0 ≤ inputPair i := by
    unfold inputPair
    split <;> norm_num
  have ha (i : Bool) : halfEff i ∈ Set.Icc (0 : ℝ) 1 := by
    norm_num [halfEff, Set.mem_Icc]
  have hl : obsMass inputPair halfEff halfEff (none, none) = 1 / 4 := by
    rw [lostMass, Fintype.sum_prod_type]
    norm_num [inputPair, halfEff]
  have hh : obsMass inputPair halfEff halfEff hit.val = 1 / 8 := by
    dsimp only [hit]
    rw [bothMass]
    norm_num [inputPair, halfEff]
  have hc : seenCount counts = 1 := by simp [seenCount, counts]
  have hf : seenFacts counts = 1 := by
    unfold seenFacts
    apply Finset.prod_eq_one
    intro o _
    unfold counts
    split <;> rfl
  have hv : seenProd inputPair halfEff halfEff counts = 1 / 8 := by
    unfold seenProd
    rw [Finset.prod_eq_single hit]
    · simpa [counts] using hh
    · intro o _ ho
      simp [counts, ho]
    · simp
  have h : obsMass inputPair halfEff halfEff (none, none) < 1 := by
    rw [hl]
    norm_num
  rw [(lossMarginal counts hp ha ha h).tsum_eq, hc, hf, hv, hl]
  norm_num

end LossMarginalC01Consumer
