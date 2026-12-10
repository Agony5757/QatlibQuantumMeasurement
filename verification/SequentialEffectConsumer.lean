module

import QatlibQuantumMeasurement.Papers.SeqTomog20.SequentialNecessity

open Qatlib.Concepts.AdaptiveCP.BranchTrace (Instrument)
open QatlibQuantumMeasurement.Papers.SeqTomog20

example {O : Type*} [Fintype O] {d : ℕ} (I : Instrument O d d)
    (h : Submodule.span ℂ (Set.range (recordEffect I 2)) = ⊤) :
    d ≤ Fintype.card O := by
  have hcard := dimension_le_record_count I 2 h
  exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hcard

example {O : Type*} [Fintype O] {d : ℕ} (I : Instrument O d d)
    (hinj : ∀ A B : Qatlib.Foundations.PureStateMath.Operator d,
      Qatlib.Foundations.PureStateMath.IsDensityOperator A →
      Qatlib.Foundations.PureStateMath.IsDensityOperator B →
      (∀ word : Fin 2 → O,
        (repeatBranch I 2 word A).trace.re = (repeatBranch I 2 word B).trace.re) → A = B) :
    d ≤ Fintype.card O := by
  have hcard := pow_card_ge_of_injective_record_probs I 2 hinj
  exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hcard
