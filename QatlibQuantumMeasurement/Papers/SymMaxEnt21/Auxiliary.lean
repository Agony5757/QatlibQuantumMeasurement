module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Generator constraints for symmetry-adapted maximum entropy

Tielas, Losada, Rebón and Holik, arXiv:2109.10806v1, Section II,
Eq. (4) and Section III. Real spanning suffices for the Hermitian test family.
The identity does not require a full-rank density matrix or a Gibbs parametrization.
-/

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.SymMaxEnt21

open Matrix
open scoped ComplexOrder

variable {n J K : Type*} [Fintype n]

/-- The auxiliary observable i[Q,O] in the symmetry constraints. -/
noncomputable def auxiliary (Q O : Matrix n n ℂ) : Matrix n n ℂ :=
  Complex.I • (Q * O - O * Q)

/-- Hermitian generators and tests give Hermitian auxiliary observables. -/
theorem hermitian_aux {Q O : Matrix n n ℂ} (hQ : Q.IsHermitian) (hO : O.IsHermitian) :
    (auxiliary Q O).IsHermitian := by
  rw [IsHermitian, auxiliary, conjTranspose_smul, conjTranspose_sub, conjTranspose_mul,
    conjTranspose_mul, hQ.eq, hO.eq, Complex.star_def, Complex.conj_I, neg_smul,
    ← smul_neg, neg_sub]

/-- The identity component of any operator basis contributes no constraint. -/
theorem identity_test [DecidableEq n] (Q : Matrix n n ℂ) : auxiliary Q 1 = 0 := by
  simp [auxiliary]

/-- Cyclicity transfers the test operator to the right of i[ρ,Q]. -/
theorem cyclic_pairing (ρ Q O : Matrix n n ℂ) :
    (auxiliary Q O * ρ).trace = (auxiliary ρ Q * O).trace := by
  simp only [auxiliary, Matrix.smul_mul, Matrix.trace_smul, Matrix.sub_mul, Matrix.trace_sub]
  rw [trace_mul_cycle Q O ρ, trace_mul_cycle Q ρ O]

/-- A Hermitian operator is determined by its trace pairings with any
real spanning family, including an overcomplete family. -/
theorem hermitian_separation [Fintype J] (O : J → Matrix n n ℂ)
    (spans : ∀ H : Matrix n n ℂ, H.IsHermitian → ∃ c : J → ℝ, H = ∑ j, c j • O j)
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (zero : ∀ j, (H * O j).trace = 0) :
    H = 0 := by
  obtain ⟨c, hc⟩ := spans H hH
  apply Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp
  have expansion : Hᴴ = ∑ j, c j • O j := hH.eq.trans hc
  rw [expansion, Matrix.mul_sum, Matrix.trace_sum]
  exact Finset.sum_eq_zero fun j _ => by rw [Matrix.mul_smul, Matrix.trace_smul, zero j, smul_zero]

/-- The full set of auxiliary means vanishes exactly on the commutant of Q. -/
theorem zero_iff_commute [Fintype J] {ρ Q : Matrix n n ℂ}
    (hρ : ρ.IsHermitian) (hQ : Q.IsHermitian) (O : J → Matrix n n ℂ)
    (spans : ∀ H : Matrix n n ℂ, H.IsHermitian → ∃ c : J → ℝ, H = ∑ j, c j • O j) :
    (∀ j, (auxiliary Q (O j) * ρ).trace = 0) ↔ ρ * Q = Q * ρ := by
  simp_rw [cyclic_pairing ρ Q]
  constructor
  · intro zero
    have h := hermitian_separation O spans (hermitian_aux hρ hQ) zero
    exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_left Complex.I_ne_zero)
  · intro comm
    simp [auxiliary, comm]

/-- Eq. (4) for a whole family of generators, including the empty family. -/
theorem constraint_family [Fintype J] {ρ : Matrix n n ℂ} (hρ : ρ.IsHermitian)
    (Q : K → Matrix n n ℂ) (hQ : ∀ k, (Q k).IsHermitian) (O : J → Matrix n n ℂ)
    (spans : ∀ H : Matrix n n ℂ, H.IsHermitian → ∃ c : J → ℝ, H = ∑ j, c j • O j) :
    (∀ k j, (auxiliary (Q k) (O j) * ρ).trace = 0) ↔ ∀ k, ρ * Q k = Q k * ρ :=
  forall_congr' fun k => zero_iff_commute hρ (hQ k) O spans

/-- A list of generators may contain repetitions. Its ordered product still
commutes with every state satisfying the full auxiliary constraints. -/
theorem product_commutes [Fintype J] [DecidableEq n] {ρ : Matrix n n ℂ}
    (hρ : ρ.IsHermitian) (Q : K → Matrix n n ℂ) (hQ : ∀ k, (Q k).IsHermitian)
    (O : J → Matrix n n ℂ)
    (spans : ∀ H : Matrix n n ℂ, H.IsHermitian → ∃ c : J → ℝ, H = ∑ j, c j • O j)
    (zero : ∀ k j, (auxiliary (Q k) (O j) * ρ).trace = 0) (word : List K) :
    ρ * (word.map Q).prod = (word.map Q).prod * ρ := by
  have comm := (constraint_family hρ Q hQ O spans).mp zero
  induction word with
  | nil => simp
  | cons k tail ih =>
    rw [List.map_cons, List.prod_cons, ← Matrix.mul_assoc, comm k, Matrix.mul_assoc,
      ih, ← Matrix.mul_assoc]

/-- If a discrete symmetry acts unitarily, commutation is equivalent to
invariance under its conjugation action. -/
theorem conjugation_iff [DecidableEq n] (ρ U : Matrix n n ℂ)
    (left : Uᴴ * U = 1) (right : U * Uᴴ = 1) :
    U * ρ * Uᴴ = ρ ↔ ρ * U = U * ρ := by
  constructor
  · intro h
    calc
      ρ * U = (U * ρ * Uᴴ) * U := congrArg (· * U) h.symm
      _ = U * ρ := by rw [Matrix.mul_assoc, left, Matrix.mul_one]
  · intro h
    rw [← h, Matrix.mul_assoc, right, Matrix.mul_one]

end QatlibQuantumMeasurement.Papers.SymMaxEnt21
