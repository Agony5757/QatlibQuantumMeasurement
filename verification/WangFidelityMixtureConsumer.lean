module

import QatlibQuantumMeasurement.Papers.WangFidelity18.ProductMixture

namespace QatlibQuantumMeasurement.Verification.WangFidelity18

open Matrix QatlibQuantumMeasurement.Papers.WangFidelity18
open scoped ComplexOrder

private abbrev Site := Fin 2

private def zKets : LocalKets Site Unit Bool :=
  fun _ _ c m => Pi.single (if c then !m else m) 1

private def flipLabels : Site → Bool → Bool ≃ Bool :=
  fun _ c => if c then ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩ else Equiv.refl _

private theorem flip_preserves (j : Site) (n : Unit) (c m : Bool) :
    projector (zKets j n c (flipLabels j c m)) = projector (zKets j n false m) := by
  cases c <;> simp [zKets, flipLabels]

private theorem local_complete (j : Site) (n : Unit) : ∑ m, projector (zKets j n false m) = 1 := by
  ext i k
  cases i <;> cases k <;>
    simp [projector, zKets, Matrix.vecMulVec_apply]

private def ground : Site → Bool := fun _ => false

private def state : Operator Site Bool := projector (Pi.single ground 1)

private theorem state_trace : state.trace = 1 := by
  simp [state, projector, Matrix.trace_vecMulVec, dotProduct, Pi.single_apply]

private noncomputable def basisMass : (Site → Unit) → (Site → Bool) → ℝ := fun _ _ => 1 / 4

private theorem mass_sum : ∑ n, ∑ c, basisMass n c = 1 := by
  norm_num [basisMass, Fintype.card_fun]

private def zeroSample : Sample Site Unit Bool := fun _ => ((), false)

private theorem zero_effect : canonicalEffect zKets zeroSample = state := by
  rw [canonicalEffect, product_effect_projector, state]
  congr 1
  funext x
  by_cases hx : x = ground
  · subst x
    simp [zKets, ground, zeroSample]
  · obtain ⟨j, hj⟩ := not_forall.mp (fun heq => hx (funext heq))
    have hz : zKets j () false false (x j) = 0 := by
      change (Pi.single false 1 : Bool → ℂ) (x j) = 0
      have hn : x j ≠ false := hj
      cases h : x j
      · exact (hn h).elim
      · simp
    rw [Finset.prod_eq_zero (Finset.mem_univ j) hz]
    simp [Ne.symm hx]

/-- A two-site computational measurement of |00⟩ reports the |00⟩
product outcome with probability one after all four sign settings are relabeled. -/
theorem relabeledComputationalLaw : outcomeLaw zKets flipLabels basisMass state zeroSample = 1 ∧
    ∑ z, outcomeLaw zKets flipLabels basisMass state z = 1 := by
  constructor
  · rw [outcome_law_factor zKets flipLabels flip_preserves, zero_effect]
    have hf : orbitWeight basisMass (fun _ => ()) = 1 := by
      norm_num [orbitWeight, basisMass, Fintype.card_fun]
    have hm : state * state = state := by
      simp [state, projector, Matrix.vecMulVec_mul_vecMulVec, dotProduct, Pi.single_apply]
    change orbitWeight basisMass (fun _ => ()) * born state state = 1
    rw [hf, one_mul, born, hm, state_trace, Complex.one_re]
  · exact outcome_law_sum zKets flipLabels flip_preserves local_complete basisMass mass_sum state state_trace

end QatlibQuantumMeasurement.Verification.WangFidelity18
