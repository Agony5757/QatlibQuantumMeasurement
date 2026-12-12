module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Phase-damping tomography

Theorem 3.1 and the explicit qubit reconstruction in Eqs. (33)–(43)
of arXiv:1509.09318v1.
-/

namespace QatlibQuantumMeasurement.Papers.PhaseDamp15

open Matrix
open scoped Matrix

/-- Theorem 3.1, written for the observable `Q` as in Eq. (24). -/
public theorem trace_hadamard_transfer {m n : Type*} [Fintype m] [Fintype n]
    (Q : Matrix m n ℂ) (A ρ : Matrix n m ℂ) :
    (Q * (A ⊙ ρ)).trace = ((Q ⊙ Aᵀ) * ρ).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.hadamard_apply, Matrix.transpose_apply]
  exact (mul_assoc _ _ _).symm

/-- Substituting the coefficient expansion of the channel in the actual
trace data gives the linear system of Eqs. (24) and (26). -/
public theorem timed_observation_system {d k t : Type*} [Fintype d] [Fintype k]
    (Q ρ : Matrix d d ℂ) (A : k → Matrix d d ℂ) (Λ : Matrix t k ℂ) :
    (fun j => (Q * (∑ i, Λ j i • (A i ⊙ ρ))).trace) =
      Λ *ᵥ (fun i => ((Q ⊙ (A i)ᵀ) * ρ).trace) := by
  funext j
  simp [Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul,
    trace_hadamard_transfer, Matrix.mulVec, dotProduct]

/-- A left inverse suffices for exact recovery, including square
invertible designs from Theorem 3.2 and rectangular redundant designs. -/
public theorem timed_observations_recover {d k t : Type*}
    [Fintype d] [Fintype k] [Fintype t] [DecidableEq k]
    (Q ρ : Matrix d d ℂ) (A : k → Matrix d d ℂ) (Λ : Matrix t k ℂ)
    (L : Matrix k t ℂ) (hL : L * Λ = 1) :
    L *ᵥ (fun j => (Q * (∑ i, Λ j i • (A i ⊙ ρ))).trace) =
      fun i => ((Q ⊙ (A i)ᵀ) * ρ).trace := by
  rw [timed_observation_system, Matrix.mulVec_mulVec, hL, Matrix.one_mulVec]

abbrev Qubit := Matrix (Fin 2) (Fin 2) ℂ

public def σx : Qubit := !![0, 1; 1, 0]
public def σy : Qubit := !![0, -Complex.I; Complex.I, 0]
public def σz : Qubit := !![1, 0; 0, -1]

/-- The channel of Eqs. (33)–(35) with off-diagonal attenuation `a`. -/
public def dephase (a : ℂ) (ρ : Qubit) : Qubit :=
  !![ρ 0 0, a * ρ 0 1; a * ρ 1 0, ρ 1 1]

/-- The two experimental observables of Eq. (37). -/
public def firstReading (a : ℂ) (ρ : Qubit) : ℂ := (σx * dephase a ρ).trace
public def secondReading (a : ℂ) (ρ : Qubit) : ℂ := ((σy + σz) * dephase a ρ).trace

/-- The first observable sees only the attenuated X projection, Eq. (38). -/
public theorem firstReading_eq (a : ℂ) (ρ : Qubit) :
    firstReading a ρ = a * (σx * ρ).trace := by
  simp [firstReading, σx, dephase, Matrix.trace_fin_two, Matrix.vecMul,
    dotProduct, Fin.sum_univ_two]
  ring

/-- The second observable sees the unattenuated Z and attenuated Y projections, Eq. (40). -/
public theorem secondReading_eq (a : ℂ) (ρ : Qubit) :
    secondReading a ρ = (σz * ρ).trace + a * (σy * ρ).trace := by
  simp [secondReading, σy, σz, dephase, Matrix.trace_fin_two, Matrix.vecMul,
    dotProduct, Fin.sum_univ_two]
  ring

/-- The exact inverse of the two-time data gives the Y projection in Eq. (41). -/
public theorem recover_y (a : ℂ) (ha : a ≠ 1) (ρ : Qubit) :
    (secondReading a ρ - secondReading 1 ρ) / (a - 1) = (σy * ρ).trace := by
  rw [secondReading_eq, secondReading_eq, div_eq_iff (sub_ne_zero.mpr ha)]
  ring

/-- The exact inverse of the two-time data gives the Z projection in Eq. (41). -/
public theorem recover_z (a : ℂ) (ha : a ≠ 1) (ρ : Qubit) :
    (secondReading 1 ρ * a - secondReading a ρ) / (a - 1) = (σz * ρ).trace := by
  rw [secondReading_eq, secondReading_eq, div_eq_iff (sub_ne_zero.mpr ha)]
  ring

/-- The Pauli expansion of any trace-one two-by-two matrix, Eq. (42). -/
public theorem pauli_expand (ρ : Qubit) (hρ : ρ.trace = 1) :
    ρ = (1 / 2 : ℂ) • (1 + (σx * ρ).trace • σx + (σy * ρ).trace • σy +
      (σz * ρ).trace • σz) := by
  rw [Matrix.trace_fin_two] at hρ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [σx, σy, σz, Matrix.smul_apply, Matrix.trace_fin_two,
      Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  · linear_combination hρ / 2
  · linear_combination ((ρ 0 1 - ρ 1 0) / 2) * Complex.I_mul_I
  · linear_combination ((ρ 1 0 - ρ 0 1) / 2) * Complex.I_mul_I
  · linear_combination hρ / 2

/-- The original two-observable reconstruction using exact readings at zero and time `t`. -/
public theorem reconstruct (ρ : Qubit) (hρ : ρ.trace = 1) {a : ℂ} (ha : a ≠ 1) :
    ρ = (1 / 2 : ℂ) • (1 + firstReading 1 ρ • σx +
      ((secondReading a ρ - secondReading 1 ρ) / (a - 1)) • σy +
      ((secondReading 1 ρ * a - secondReading a ρ) / (a - 1)) • σz) := by
  rw [recover_y _ ha, recover_z _ ha, firstReading_eq, one_mul]
  exact pauli_expand ρ hρ

/-- Positive decay and time give the nondegenerate denominator in Eq. (43). -/
public theorem reconstruct_positive_time (ρ : Qubit) (hρ : ρ.trace = 1)
    {γ t : ℝ} (hγ : 0 < γ) (ht : 0 < t) :
    let a : ℂ := Real.exp (-(γ * t))
    ρ = (1 / 2 : ℂ) • (1 + firstReading 1 ρ • σx +
      ((secondReading a ρ - secondReading 1 ρ) / (a - 1)) • σy +
      ((secondReading 1 ρ * a - secondReading a ρ) / (a - 1)) • σz) := by
  dsimp
  apply reconstruct ρ hρ
  have hfactor : Real.exp (-(γ * t)) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hγ ht))
  exact_mod_cast ne_of_lt hfactor

end QatlibQuantumMeasurement.Papers.PhaseDamp15
