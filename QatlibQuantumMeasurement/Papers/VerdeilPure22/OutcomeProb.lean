module

/-
Outcome probabilities in an orthonormal complex eigenbasis.

Source: arXiv:2208.04013v1, Sec. II B--C, pp. 3--4.
Fixed PDF SHA-256: 60354413a20af84420a03871bd2005a7b1b2a96990073ee98a612b8b2a6ab183.
-/

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix ComplexConjugate
open Complex

/-!
# Outcome probabilities in an orthonormal complex eigenbasis

Let `ι` be the finite outcome type (the paper's `d` outcomes) and let
`E : Matrix ι ι ℂ` be a unitary coordinate matrix, `Eᴴ * E = 1`.  Row `k` of
`E` is the eigenbra `e_k†`, so that for a state vector `v`

`p k = Complex.normSq ((E *ᵥ v) k) = |e_k† v|^2`

is the `k`-th entry of the paper's probability vector `p_M(v) = |E_M* v|^2`.

This file proves:

* `sum_outcomeProb_eq_one`: the probabilities of a normalized state sum to
  one, i.e. the paper's remark that the last entry of `p_M(v)` is redundant;
* `eq_on_last_of_eq_on_all_but_one`: two probability vectors summing to one
  that agree on all but one outcome agree on the remaining one;
* `outcomeProb_eq_on_last`: the same statement for two normalized states.

Only the numerical redundancy of the final outcome is formalized.  The file
does not cover pure-state identifiability, nor the convergence of sample
frequencies to `p_M(v)`; those are separate claims in the source.
-/

namespace QatlibQuantumMeasurement.Papers.VerdeilPure22

variable {ι : Type*} [Fintype ι]

/-- The outcome probability `p k = |e_k† v|^2`, written in coordinates as the
squared modulus of the `k`-th entry of the matrix-vector product `E *ᵥ v`. -/
noncomputable def outcomeProb (E : Matrix ι ι ℂ) (v : ι → ℂ) (k : ι) : ℝ :=
  Complex.normSq (∑ i, E k i * v i)

/-- Coordinate form of the matrix action: `outcomeProb E v k` is the squared
modulus of the `k`-th entry of `E *ᵥ v`. -/
theorem outcomeProb_eq_mulVec (E : Matrix ι ι ℂ) (v : ι → ℂ) (k : ι) :
    outcomeProb E v k = Complex.normSq ((E *ᵥ v) k) := rfl

/-- Outcome probabilities are nonnegative. -/
theorem outcomeProb_nonneg (E : Matrix ι ι ℂ) (v : ι → ℂ) (k : ι) :
    0 ≤ outcomeProb E v k := by
  unfold outcomeProb
  apply Complex.normSq_nonneg

/-- Normalization in complex form: for a unitary `E` and a normalized state
`v`, the outcomes sum to one.  This is the formal version of
`∑ k, p_M(v) k = 1` in the paper. -/
theorem sum_outcomeProb_cast_eq_one [DecidableEq ι] {E : Matrix ι ι ℂ}
    (hE : Eᴴ * E = (1 : Matrix ι ι ℂ))
    {v : ι → ℂ} (hv : ∑ i, Complex.normSq (v i) = 1) :
    (∑ k, (outcomeProb E v k : ℂ)) = 1 := by
  have hrow : ∀ i j : ι, ∑ k, conj (E k i) * E k j = if i = j then 1 else 0 := by
    intro i j
    have h := congrArg (fun M : Matrix ι ι ℂ => M i j) hE
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
  have hconj_sum : ∀ f : ι → ℂ, conj (∑ i, f i) = ∑ i, conj (f i) := by
    intro f
    simp
  have hconj_mul : ∀ a b : ℂ, conj (a * b) = conj a * conj b := by
    intro a b
    simp
  calc
    ∑ k, (outcomeProb E v k : ℂ)
        = ∑ k, conj (∑ i, E k i * v i) * (∑ i, E k i * v i) := by
          apply Finset.sum_congr rfl
          intro k _
          unfold outcomeProb
          rw [Complex.normSq_eq_conj_mul_self]
    _ = ∑ k, (∑ i, conj (E k i) * conj (v i)) * (∑ j, E k j * v j) := by
          apply Finset.sum_congr rfl
          intro k _
          rw [hconj_sum]
          simp only [hconj_mul]
    _ = ∑ k, ∑ i, ∑ j, (conj (E k i) * conj (v i)) * (E k j * v j) := by
          apply Finset.sum_congr rfl
          intro k _
          rw [Finset.sum_mul_sum]
    _ = ∑ i, ∑ k, ∑ j, (conj (E k i) * conj (v i)) * (E k j * v j) := by
          rw [Finset.sum_comm]
    _ = ∑ i, ∑ j, ∑ k, (conj (E k i) * conj (v i)) * (E k j * v j) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_comm]
    _ = ∑ i, ∑ j, (conj (v i) * v j) * (∑ k, conj (E k i) * E k j) := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          calc
            ∑ k, (conj (E k i) * conj (v i)) * (E k j * v j)
                = ∑ k, (conj (v i) * v j) * (conj (E k i) * E k j) := by
                  apply Finset.sum_congr rfl
                  intro k _
                  ring
            _ = (conj (v i) * v j) * (∑ k, conj (E k i) * E k j) := by
                  rw [Finset.mul_sum]
    _ = ∑ i, ∑ j, (conj (v i) * v j) * (if i = j then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          rw [hrow i j]
    _ = ∑ i, conj (v i) * v i := by
          apply Finset.sum_congr rfl
          intro i _
          calc
            ∑ j, (conj (v i) * v j) * (if i = j then 1 else 0)
                = (conj (v i) * v i) * (if i = i then 1 else 0) := by
                  apply Finset.sum_eq_single i
                  · intro j _ hj
                    have hji : i ≠ j := fun h => hj h.symm
                    simp [hji]
                  · intro hi
                    exact absurd (Finset.mem_univ i) hi
            _ = conj (v i) * v i := by simp
    _ = ((∑ i, Complex.normSq (v i) : ℝ) : ℂ) := by
          push_cast
          apply Finset.sum_congr rfl
          intro i _
          rw [← Complex.normSq_eq_conj_mul_self]
    _ = 1 := by
          rw [hv]
          norm_num

/-- Normalization: for a normalized state the outcome probabilities sum to
one.  This is the paper's observation that the last outcome is redundant. -/
theorem sum_outcomeProb_eq_one [DecidableEq ι] {E : Matrix ι ι ℂ}
    (hE : Eᴴ * E = (1 : Matrix ι ι ℂ))
    {v : ι → ℂ} (hv : ∑ i, Complex.normSq (v i) = 1) :
    ∑ k, outcomeProb E v k = 1 := by
  apply Complex.ofReal_injective
  push_cast
  simpa using sum_outcomeProb_cast_eq_one hE hv

/-- If two probability vectors sum to one and agree on every outcome except
`k₀`, then they agree at `k₀`.  This is the numerical content of the paper's
remark that no information is lost by removing one element of `p_M(v)`. -/
theorem eq_on_last_of_eq_on_all_but_one [DecidableEq ι] {p q : ι → ℝ}
    (hp : ∑ k, p k = 1) (hq : ∑ k, q k = 1) (k₀ : ι)
    (h : ∀ k, k ≠ k₀ → p k = q k) : p k₀ = q k₀ := by
  have hp' : p k₀ + (Finset.univ.erase k₀).sum p = 1 := by
    have h' := hp
    rw [← Finset.insert_erase (Finset.mem_univ k₀),
      Finset.sum_insert (by simp)] at h'
    simpa using h'
  have hq' : q k₀ + (Finset.univ.erase k₀).sum q = 1 := by
    have h' := hq
    rw [← Finset.insert_erase (Finset.mem_univ k₀),
      Finset.sum_insert (by simp)] at h'
    simpa using h'
  have hsum : (Finset.univ.erase k₀).sum p = (Finset.univ.erase k₀).sum q := by
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k ≠ k₀ := by simpa using hk
    exact h k hk'
  linarith

/-- The last-outcome determination for two normalized states in orthonormal
eigenbases. -/
theorem outcomeProb_eq_on_last [DecidableEq ι] {E F : Matrix ι ι ℂ}
    (hE : Eᴴ * E = (1 : Matrix ι ι ℂ))
    (hF : Fᴴ * F = (1 : Matrix ι ι ℂ))
    {v w : ι → ℂ} (hv : ∑ i, Complex.normSq (v i) = 1)
    (hw : ∑ i, Complex.normSq (w i) = 1)
    (k₀ : ι)
    (h : ∀ k, k ≠ k₀ → outcomeProb E v k = outcomeProb F w k) :
    outcomeProb E v k₀ = outcomeProb F w k₀ :=
  eq_on_last_of_eq_on_all_but_one
    (sum_outcomeProb_eq_one hE hv) (sum_outcomeProb_eq_one hF hw) k₀ h

end QatlibQuantumMeasurement.Papers.VerdeilPure22
