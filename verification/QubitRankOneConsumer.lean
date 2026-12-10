module

import QatlibQuantumMeasurement.Papers.SeqTomog20.QubitRankOne

open Qatlib.Concepts.AdaptiveCP.BranchTrace (Instrument)
open Qatlib.Foundations.PureStateMath (Operator IsDensityOperator)
open QatlibQuantumMeasurement.Papers.SeqTomog20
open scoped Matrix

example :
    ∃ I : Instrument (Fin 2) 2 2,
      (∀ A B : Operator 2, IsDensityOperator A → IsDensityOperator B →
        (∀ word : Fin 2 → Fin 2, (repeatBranch I 2 word A).trace.re =
          (repeatBranch I 2 word B).trace.re) → A = B) ∧
      ¬ (∀ A B : Operator 2, IsDensityOperator A → IsDensityOperator B →
        (∀ word : Fin 1 → Fin 2, (repeatBranch I 1 word A).trace.re =
          (repeatBranch I 1 word B).trace.re) → A = B) := by
  obtain ⟨I, _, h2⟩ := example_two_informationally_complete (1 / 2) (by norm_num) (by norm_num)
  refine ⟨I, h2, ?_⟩
  intro h1
  have h := pow_card_ge_of_injective_record_probs I 1 h1
  norm_num at h
