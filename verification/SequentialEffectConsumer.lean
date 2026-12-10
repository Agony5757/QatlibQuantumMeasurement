module

import QatlibQuantumMeasurement.Papers.SeqTomog20.SequentialEffects

open Qatlib.Concepts.AdaptiveCP.BranchTrace (Instrument)
open QatlibQuantumMeasurement.Papers.SeqTomog20

example {O : Type*} [Fintype O] {d : ℕ} (I : Instrument O d d)
    (h : Submodule.span ℂ (Set.range (recordEffect I 2)) = ⊤) :
    d ≤ Fintype.card O := by
  have hcard := dimension_le_record_count I 2 h
  exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hcard
