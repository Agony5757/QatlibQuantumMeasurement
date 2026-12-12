module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Complex.Basic

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.EdgeBlock08

open Matrix
open scoped BigOperators

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- The product-coordinate isometry embedding the unmeasured chain with its
edge qubit fixed at the up outcome. -/
def upEmbedding : Matrix (Fin 2 × d) d ℂ :=
  fun i j => if i = (0, j) then 1 else 0

/-- The edge-up embedding preserves the inner product on the other sites. -/
theorem upEmbedding_isometry :
    (upEmbedding (d := d))ᴴ * upEmbedding (d := d) = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl, Finset.sum_eq_single (0, i)]
    · simp [upEmbedding]
    · intro k _ hk
      simp [Matrix.conjTranspose_apply, upEmbedding, hk]
    · simp
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k = (0, i)
    · subst k
      simp [upEmbedding, h]
    · simp [Matrix.conjTranspose_apply, upEmbedding, hk]

/-- The compressed one-round transition V of Eq. (5.4a), where W is
the joint wait followed by the edge rotation. -/
def transition (W : Matrix (Fin 2 × d) (Fin 2 × d) ℂ) : Matrix d d ℂ :=
  (upEmbedding (d := d))ᴴ * W * upEmbedding (d := d)

/-- The compressed transition consists exactly of the up-to-up entries
of the full wait and rotation matrix. -/
theorem transition_apply (W : Matrix (Fin 2 × d) (Fin 2 × d) ℂ) (i j : d) :
    transition W i j = W (0, i) (0, j) := by
  rw [transition, Matrix.mul_apply, Finset.sum_eq_single (0, j)]
  · simp only [upEmbedding]
    rw [Matrix.mul_apply, Finset.sum_eq_single (0, i)]
    · simp [Matrix.conjTranspose_apply, upEmbedding]
    · intro a _ ha
      simp [Matrix.conjTranspose_apply, upEmbedding, ha]
    · simp
  · intro a _ ha
    simp [upEmbedding, ha]
  · simp

/-- The unnormalized conditional state of Eq. (5.4b) just after the first
up outcome, where R is the initial edge rotation. -/
def initialBlock (R ρ : Matrix (Fin 2 × d) (Fin 2 × d) ℂ) : Matrix d d ℂ :=
  (upEmbedding (d := d))ᴴ * R * ρ * Rᴴ * upEmbedding (d := d)

/-- The joint trace for the first up result and k further up results,
where k equals N−1 in Eqs. (5.1) and (5.3). -/
def jointTrace (W R ρ : Matrix (Fin 2 × d) (Fin 2 × d) ℂ) (k : ℕ) : ℂ :=
  let P := upEmbedding (d := d) * upEmbeddingᴴ
  let K := (P * W) ^ k * P * R
  (K * ρ * Kᴴ).trace

/-- The reduced trace on the unmeasured chain, using the compressed
transition and the unnormalized initial state. -/
def reducedTrace (V B : Matrix d d ℂ) (k : ℕ) : ℂ :=
  (V ^ k * B * (Vᴴ) ^ k).trace

private theorem step_power_embedding (W : Matrix (Fin 2 × d) (Fin 2 × d) ℂ) (k : ℕ) :
    (upEmbedding (d := d) * upEmbeddingᴴ * W) ^ k * upEmbedding = upEmbedding * transition W ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ', Matrix.mul_assoc, ih, transition]
    simp only [Matrix.mul_assoc]

/-- The actual spin-blockade trace over the full chain equals the reduced
chain trace of Eq. (5.3), with the operators of Eqs. (5.4a)–(5.4b). -/
theorem joint_eq_reduced (W R ρ : Matrix (Fin 2 × d) (Fin 2 × d) ℂ) (k : ℕ) :
    jointTrace W R ρ k = reducedTrace (transition W) (initialBlock R ρ) k := by
  unfold jointTrace reducedTrace initialBlock
  have hK :
      (upEmbedding * upEmbeddingᴴ * W) ^ k * (upEmbedding * upEmbeddingᴴ) * R =
        upEmbedding * transition W ^ k * upEmbeddingᴴ * R := by
    rw [← Matrix.mul_assoc ((upEmbedding * upEmbeddingᴴ * W) ^ k), step_power_embedding]
  dsimp only
  rw [hK]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_pow, Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc, upEmbedding_isometry, Matrix.mul_one]

end QatlibQuantumMeasurement.Papers.EdgeBlock08
