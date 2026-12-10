module

import QatlibQuantumMeasurement.Papers.SeqTomog20.InstrumentObstruction

open Qatlib.Concepts.AdaptiveCP.BranchTrace (Instrument)
open Qatlib.Foundations.PureStateMath (Operator IsDensityOperator)
open QatlibQuantumMeasurement.Papers.SeqTomog20
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

example {O : Type*} [Fintype O] {d n : ℕ} (I : Instrument O d d) (hd : 1 < d)
    (hproj : ∀ j, IsStarProjection (traceDual (I.branch j) 1)) :
    ∃ A B : Operator d, IsDensityOperator A ∧ IsDensityOperator B ∧ A ≠ B ∧
      ∀ word : Fin n → O, (repeatBranch I n word A).trace.re =
        (repeatBranch I n word B).trace.re := by
  have h := sharp_not_informationally_complete I n hd hproj
  push Not at h
  rcases h with ⟨A, B, hA, hB, hprob, hne⟩
  exact ⟨A, B, hA, hB, hne, hprob⟩

example {d n : ℕ} (I : Instrument (Fin 2) d d) (hd : 1 < d)
    (E : Operator d) (hE : E.PosSemidef) (hEc : (1 - E).PosSemidef)
    (h0 : ∀ A, I.branch 0 A = CFC.sqrt E * A * CFC.sqrt E)
    (h1 : ∀ A, I.branch 1 A = CFC.sqrt (1 - E) * A * CFC.sqrt (1 - E)) :
    ∃ A B : Operator d, IsDensityOperator A ∧ IsDensityOperator B ∧ A ≠ B ∧
      ∀ word : Fin n → Fin 2, (repeatBranch I n word A).trace.re =
        (repeatBranch I n word B).trace.re := by
  have h := luders_not_informationally_complete I n hd E hE hEc h0 h1
  push Not at h
  rcases h with ⟨A, B, hA, hB, hprob, hne⟩
  exact ⟨A, B, hA, hB, hne, hprob⟩
