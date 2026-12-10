module

public import QuantumInfo.Channels.Dual
public import QatlibQuantumMeasurement.Papers.SeqTomog20.SequentialEffects

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace QatlibQuantumMeasurement.Papers.SeqTomog20

open Qatlib.Concepts.AdaptiveCP.BranchTrace (Instrument)
open Qatlib.Foundations.PureStateMath (Operator)

variable {O : Type*} [Fintype O] {d : ℕ}

/-- The concrete trace pairing agrees with the existing Physlib matrix-map dual. -/
theorem traceDual_eq_dual (Φ : Operator d →ₗ[ℂ] Operator d) (A : Operator d) :
    traceDual Φ A = MatrixMap.dual Φ A := by
  apply Matrix.ext_iff_trace_mul_right.mpr
  intro B
  calc
    _ = (A * Φ B).trace := trace_dual_mul Φ A B
    _ = (Φ B * A).trace := Matrix.trace_mul_comm _ _
    _ = (B * MatrixMap.dual Φ A).trace := MatrixMap.Dual.trace_eq Φ B A
    _ = _ := Matrix.trace_mul_comm _ _

/-- A length-N record of a finite quantum instrument has a positive semidefinite effect. -/
theorem recordEffect_posSemidef (I : Instrument O d d) (n : ℕ) (word : Fin n → O) :
    (recordEffect I n word).PosSemidef := by
  rw [recordEffect, traceDual_eq_dual]
  have h : MatrixMap.IsPositive (repeatBranch I n word : MatrixMap (Fin d) (Fin d) ℂ) :=
    fun _ hA => repeatBranch_posSemidef I n word hA
  exact MatrixMap.IsPositive.dual h Matrix.PosSemidef.one

/-- Summing the traces of all repeated records preserves the input trace. -/
theorem sum_repeatBranch_trace (I : Instrument O d d) (n : ℕ) (A : Operator d) :
    (∑ w : Fin n → O, (repeatBranch I n w A).trace) = A.trace := by
  induction n generalizing A with
  | zero =>
      have : Unique (Fin 0 → O) := Pi.uniqueOfIsEmpty _
      simp [repeatBranch]
  | succ n ih =>
      let e : (O × (Fin n → O)) ≃ (Fin (n + 1) → O) := Fin.consEquiv (fun _ => O)
      let f := fun op : O × (Fin n → O) => (repeatBranch I n op.2 (I.branch op.1 A)).trace
      let g := fun w : Fin (n + 1) → O => (repeatBranch I (n + 1) w A).trace
      have h := Fintype.sum_equiv e f g (by
        intro p
        rcases p with ⟨o, w⟩
        simp [f, g, e, Fin.consEquiv, repeatBranch])
      change (∑ w : Fin (n + 1) → O, g w) = A.trace
      rw [← h, Fintype.sum_prod_type]
      change (∑ o, ∑ w : Fin n → O, (repeatBranch I n w (I.branch o A)).trace) = A.trace
      simp_rw [ih]
      rw [← Matrix.trace_sum, I.total]

/-- The effects of all repeated records form a normalized operator family. -/
theorem sum_recordEffect (I : Instrument O d d) (n : ℕ) :
    (∑ w : Fin n → O, recordEffect I n w) = 1 := by
  apply Matrix.ext_iff_trace_mul_right.mpr
  intro A
  rw [Finset.sum_mul, Matrix.trace_sum, one_mul]
  simp_rw [trace_recordEffect]
  apply sum_repeatBranch_trace

end QatlibQuantumMeasurement.Papers.SeqTomog20
