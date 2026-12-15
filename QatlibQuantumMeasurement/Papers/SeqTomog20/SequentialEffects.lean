module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Qatlib.Concepts.Information.Instruments.AdaptiveCP.BranchTrace.Instrument

@[expose] public section

open scoped ComplexOrder

namespace QatlibQuantumMeasurement.Papers.SeqTomog20

open Qatlib.Concepts.AdaptiveCP.BranchTrace (Instrument)
open Qatlib.Foundations.PureStateMath (Operator)

variable {O : Type*} [Fintype O] {d : ℕ}

/-- The trace dual of a finite linear map transports an output observable to the input. -/
noncomputable def traceDual (Φ : Operator d →ₗ[ℂ] Operator d) (M : Operator d) : Operator d :=
  fun i j => (M * Φ (Matrix.single j i 1)).trace

/-- The trace dual is characterized by its pairing against every input operator. -/
theorem trace_dual_mul (Φ : Operator d →ₗ[ℂ] Operator d) (M A : Operator d) :
    (traceDual Φ M * A).trace = (M * Φ A).trace := by
  have h : A = ∑ i : Fin d, ∑ j : Fin d, A i j • Matrix.single i j (1 : ℂ) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single A]
    simp only [Matrix.smul_single, smul_eq_mul, mul_one]
  conv_lhs => rw [h]
  conv_rhs => rw [h]
  simp only [map_sum, Matrix.mul_sum, Matrix.trace_sum, map_smul, Matrix.mul_smul,
    Matrix.trace_smul, Matrix.trace_mul_single, traceDual, MulOpposite.op_one, one_smul]

/-- The unnormalized branch map for the record of repeated uses of a single quantum instrument. -/
noncomputable def repeatBranch (I : Instrument O d d) : (n : ℕ) →
    (Fin n → O) → Operator d →ₗ[ℂ] Operator d
  | 0, _ => LinearMap.id
  | n + 1, word => (repeatBranch I n (Fin.tail word)).comp (I.branch (word 0))

/-- The effect of an outcome record is the trace dual of its unnormalized branch applied to the identity. -/
noncomputable def recordEffect (I : Instrument O d d) (n : ℕ) (word : Fin n → O) : Operator d :=
  traceDual (repeatBranch I n word) 1

/-- A record's joint probability is obtained by tracing its effect against the input state, as in Eq. (6). -/
theorem trace_recordEffect (I : Instrument O d d) (n : ℕ) (word : Fin n → O) (A : Operator d) :
    (recordEffect I n word * A).trace = (repeatBranch I n word A).trace := by
  rw [recordEffect, trace_dual_mul, one_mul]

/-- The effective measurement operator is obtained by applying the branch trace duals backwards,
as in Eq. (7). -/
theorem recordEffect_succ (I : Instrument O d d) (n : ℕ) (word : Fin (n + 1) → O) :
    recordEffect I (n + 1) word = traceDual (I.branch (word 0)) (recordEffect I n (Fin.tail word)) := by
  apply Matrix.ext_iff_trace_mul_right.mpr
  intro A
  rw [trace_recordEffect, trace_dual_mul, trace_recordEffect]
  rfl

/-- Proposition 3 in its integer form. Informational completeness of the joint effects requires
at least `d²` outcome records when the same instrument is used `n` times. -/
theorem dimension_le_record_count (I : Instrument O d d) (n : ℕ)
    (hspan : Submodule.span ℂ (Set.range (recordEffect I n)) = ⊤) :
    d ^ 2 ≤ Fintype.card O ^ n := by
  have h := finrank_range_le_card (R := ℂ) (recordEffect I n)
  change Module.finrank ℂ ↥(Submodule.span ℂ (Set.range (recordEffect I n))) ≤
    Fintype.card (Fin n → O) at h
  rw [hspan, finrank_top ℂ (Operator d), Module.finrank_matrix] at h
  simpa [pow_two, Fintype.card_fun] using h

/-- Repeated branches preserve the positivity of the input. -/
theorem repeatBranch_posSemidef (I : Instrument O d d) (n : ℕ) (word : Fin n → O)
    {A : Operator d} (hA : A.PosSemidef) : (repeatBranch I n word A).PosSemidef := by
  induction n generalizing A with
  | zero => exact hA
  | succ n ih => exact ih (Fin.tail word) ((I.cp (word 0)).positive hA)

private theorem trace_im_eq_zero {A : Operator d} (hA : A.PosSemidef) : A.trace.im = 0 :=
  (Complex.nonneg_iff.mp hA.trace_nonneg).2.symm

/-- The spanning condition of Theorem 1 is sufficient for identifying a density
operator from repeated measurements of the same instrument. -/
theorem eq_of_spanning_record_probs (I : Instrument O d d) (n : ℕ)
    (hspan : Submodule.span ℂ (Set.range (recordEffect I n)) = ⊤)
    (A B : Operator d) (hA : A.PosSemidef) (hB : B.PosSemidef)
    (h : ∀ word : Fin n → O, (repeatBranch I n word A).trace.re = (repeatBranch I n word B).trace.re) :
    A = B := by
  apply Matrix.ext_iff_trace_mul_left.mpr
  intro X
  have hX : X ∈ Submodule.span ℂ (Set.range (recordEffect I n)) := by rw [hspan]; trivial
  have each word : (recordEffect I n word * A).trace = (recordEffect I n word * B).trace := by
    rw [trace_recordEffect, trace_recordEffect]
    apply Complex.ext (h word)
    simp only [trace_im_eq_zero (repeatBranch_posSemidef I n word hA),
      trace_im_eq_zero (repeatBranch_posSemidef I n word hB)]
  induction hX using Submodule.span_induction with
  | mem Y hY =>
      obtain ⟨word, rfl⟩ := hY
      exact each word
  | zero => simp
  | add Y Z _ _ hY hZ => simp [add_mul, Matrix.trace_add, hY, hZ]
  | smul c Y _ hY => simp [Matrix.trace_smul, hY]

end QatlibQuantumMeasurement.Papers.SeqTomog20
