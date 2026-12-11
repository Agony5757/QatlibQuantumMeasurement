module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Positive-Cone Strict Informational Completeness

Shared finite-dimensional algebraic framework for strict informational completeness
of linear measurement maps on the positive semidefinite cone `PosSemidef`:

* cone-restricted uniqueness / strict completeness at a target state `ρ₀ ≥ 0`;
* equivalence with the null-space obstruction (`ker(A)` contains no nonzero `Δ`
  with `ρ₀ + Δ ≥ 0`);
* trace-preserving positivity uniqueness (automatic trace conservation when `I` lies
  in the span of the measurement operators);
* cone-restricted lower-bound (RIP-style) sufficiency for strict completeness;
* exact noiseless recovery and noisy feasible-set stability bounds.
-/

namespace QatlibQuantumMeasurement.Concepts.StrictComplete

open Matrix
open scoped ComplexOrder

variable {d m : ℕ}

/-- Positive-semidefinite feasible set `{ρ ≥ 0 | A ρ = A ρ₀}` for a linear measurement map
`A : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] (Fin m → ℂ)` at a target matrix `ρ₀`. -/
public def psdFeasibleSet (A : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] (Fin m → ℂ))
    (ρ₀ : Matrix (Fin d) (Fin d) ℂ) : Set (Matrix (Fin d) (Fin d) ℂ) :=
  {ρ | ρ.PosSemidef ∧ A ρ = A ρ₀}

/-- Strict informational completeness of `A` at a PSD state `ρ₀`: every positive semidefinite
matrix yielding the same measurement outcomes as `ρ₀` must equal `ρ₀`. -/
public def IsStrictlyCompleteAt (A : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] (Fin m → ℂ))
    (ρ₀ : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∀ ρ : Matrix (Fin d) (Fin d) ℂ, ρ.PosSemidef → A ρ = A ρ₀ → ρ = ρ₀

/-- Strict informational completeness on a target state class `S`: `A` is strictly complete
at every `ρ₀ ∈ S`. -/
public def IsStrictlyCompleteOn (A : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] (Fin m → ℂ))
    (S : Set (Matrix (Fin d) (Fin d) ℂ)) : Prop :=
  ∀ ρ₀ ∈ S, IsStrictlyCompleteAt A ρ₀

/-- Null-space characterization of strict completeness at `ρ₀`: `A` is strictly complete at
`ρ₀` iff `ker(A)` contains no nonzero perturbation `Δ` such that `ρ₀ + Δ` is positive
semidefinite. -/
public theorem strictlyCompleteAt_iff_ker_disjoint
    (A : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] (Fin m → ℂ))
    (ρ₀ : Matrix (Fin d) (Fin d) ℂ) :
    IsStrictlyCompleteAt A ρ₀ ↔
      ∀ Δ : Matrix (Fin d) (Fin d) ℂ, A Δ = 0 → (ρ₀ + Δ).PosSemidef → Δ = 0 := by
  constructor
  · intro h Δ hΔ hpsd
    have hEq : A (ρ₀ + Δ) = A ρ₀ := by
      rw [map_add, hΔ, add_zero]
    have hρ := h (ρ₀ + Δ) hpsd hEq
    have : Δ = (ρ₀ + Δ) - ρ₀ := by abel
    rw [this, hρ, sub_self]
  · intro h ρ hpsd hEq
    have hker : A (ρ - ρ₀) = 0 := by
      rw [map_sub, hEq, sub_self]
    have hadd : ρ₀ + (ρ - ρ₀) = ρ := by abel
    have hΔ0 := h (ρ - ρ₀) hker (by rwa [hadd])
    exact sub_eq_zero.mp hΔ0

/-- Singleton characterization of the PSD feasible set: for `ρ₀ ≥ 0`,
`psdFeasibleSet A ρ₀ = {ρ₀}` iff `A` is strictly complete at `ρ₀`. -/
public theorem psdFeasibleSet_eq_singleton_iff
    (A : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] (Fin m → ℂ))
    {ρ₀ : Matrix (Fin d) (Fin d) ℂ} (hρ₀ : ρ₀.PosSemidef) :
    psdFeasibleSet A ρ₀ = {ρ₀} ↔ IsStrictlyCompleteAt A ρ₀ := by
  constructor
  · intro h ρ hpsd hEq
    have hmem : ρ ∈ psdFeasibleSet A ρ₀ := ⟨hpsd, hEq⟩
    rw [h] at hmem
    exact hmem
  · intro h
    ext ρ
    simp only [psdFeasibleSet, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro ⟨hpsd, hEq⟩
      exact h ρ hpsd hEq
    · rintro rfl
      exact ⟨hρ₀, rfl⟩

/-- Monotonicity of strict completeness: if `ker(A') ⊆ ker(A)` (i.e. `A'` is at least as
informative as `A`) and `A` is strictly complete at `ρ₀`, then `A'` is also strictly
complete at `ρ₀`. -/
public theorem strictlyCompleteAt_mono
    {A A' : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] (Fin m → ℂ)}
    {ρ₀ : Matrix (Fin d) (Fin d) ℂ}
    (hker : ∀ Δ, A' Δ = 0 → A Δ = 0)
    (hA : IsStrictlyCompleteAt A ρ₀) :
    IsStrictlyCompleteAt A' ρ₀ := by
  rw [strictlyCompleteAt_iff_ker_disjoint] at hA ⊢
  intro Δ hΔ hpsd
  exact hA Δ (hker Δ hΔ) hpsd

/-- Strict completeness on `S` implies standard completeness (injectivity on `S`) whenever
every element of `S` is positive semidefinite. -/
public theorem injOn_of_strictlyCompleteOn
    {A : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] (Fin m → ℂ)}
    {S : Set (Matrix (Fin d) (Fin d) ℂ)}
    (hS : ∀ ρ ∈ S, ρ.PosSemidef)
    (hstrict : IsStrictlyCompleteOn A S) :
    Set.InjOn A S := by
  intro ρ hρ σ hσ hEq
  exact (hstrict ρ hρ σ (hS σ hσ) hEq.symm).symm

/-- Trace conservation from measurement feasibility: if a linear functional `w : (Fin m → ℂ) → ℂ`
satisfies `∑_i w_i (A X)_i = Tr(X)` for all `X` (e.g. a POVM summing to `I`), then any two
matrices with identical measurement records `A ρ = A ρ₀` have identical trace. -/
public theorem trace_eq_of_meas_eq
    (A : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] (Fin m → ℂ))
    (w : Fin m → ℂ)
    (htr : ∀ X : Matrix (Fin d) (Fin d) ℂ, (∑ i : Fin m, w i * A X i) = X.trace)
    {ρ ρ₀ : Matrix (Fin d) (Fin d) ℂ} (hEq : A ρ = A ρ₀) :
    ρ.trace = ρ₀.trace := by
  rw [← htr ρ, ← htr ρ₀, hEq]

/-- Cone-restricted lower-bound sufficiency (RIP-style criterion): if every PSD perturbation
`Δ = ρ - ρ₀` (`ρ ≥ 0`) obeys `c * ∑_{i,j} ‖Δ_{ij}‖^2 ≤ ∑_k ‖(A Δ)_k‖^2` with `c > 0`,
then `A` is strictly complete at `ρ₀`. -/
public theorem strictlyCompleteAt_of_cone_lower_bound
    (A : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] (Fin m → ℂ))
    (ρ₀ : Matrix (Fin d) (Fin d) ℂ) {c : ℝ} (hc : 0 < c)
    (hlb : ∀ Δ : Matrix (Fin d) (Fin d) ℂ, (ρ₀ + Δ).PosSemidef →
      c * (∑ i : Fin d, ∑ j : Fin d, ‖Δ i j‖ ^ 2) ≤ ∑ k : Fin m, ‖A Δ k‖ ^ 2) :
    IsStrictlyCompleteAt A ρ₀ := by
  rw [strictlyCompleteAt_iff_ker_disjoint]
  intro Δ hΔ hpsd
  have hbound := hlb Δ hpsd
  have hrhs : (∑ k : Fin m, ‖A Δ k‖ ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    have hk : A Δ k = 0 := congrFun hΔ k
    simp [hk]
  rw [hrhs] at hbound
  have hsum_nonneg : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, ‖Δ i j‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hsum_zero : (∑ i : Fin d, ∑ j : Fin d, ‖Δ i j‖ ^ 2) = 0 := by
    nlinarith
  ext i j
  have hi : (∑ j' : Fin d, ‖Δ i j'‖ ^ 2) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun i' _ =>
      Finset.sum_nonneg fun j' _ => sq_nonneg _)).mp hsum_zero i (Finset.mem_univ i)
  have hij : ‖Δ i j‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j' _ => sq_nonneg _)).mp hi j (Finset.mem_univ j)
  have hnorm : ‖Δ i j‖ = 0 := sq_eq_zero_iff.mp hij
  exact norm_eq_zero.mp hnorm

/-- Noisy measurement-space triangle bound: if `ρ` and `ρ₀` both lie within Euclidean data
radius `ε` of an observed data vector `y`, then `‖A ρ - A ρ₀‖_2 ≤ 2 ε` in squared-norm form
`∑_k ‖(A ρ)_k - (A ρ₀)_k‖^2 ≤ 4 ε^2` (using `(a + b)^2 ≤ 2 a^2 + 2 b^2`). -/
public theorem noisy_feasible_sq_dist_le
    (A : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] (Fin m → ℂ))
    (y : Fin m → ℂ) {ε : ℝ}
    {ρ ρ₀ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : (∑ k : Fin m, ‖A ρ k - y k‖ ^ 2) ≤ ε ^ 2)
    (hρ₀ : (∑ k : Fin m, ‖A ρ₀ k - y k‖ ^ 2) ≤ ε ^ 2) :
    (∑ k : Fin m, ‖A ρ k - A ρ₀ k‖ ^ 2) ≤ 4 * ε ^ 2 := by
  have hpt : ∀ k : Fin m, ‖A ρ k - A ρ₀ k‖ ^ 2 ≤
      2 * ‖A ρ k - y k‖ ^ 2 + 2 * ‖A ρ₀ k - y k‖ ^ 2 := by
    intro k
    have htri : ‖A ρ k - A ρ₀ k‖ ≤ ‖A ρ k - y k‖ + ‖A ρ₀ k - y k‖ := by
      have heq : A ρ k - A ρ₀ k = (A ρ k - y k) + (y k - A ρ₀ k) := by ring
      calc ‖A ρ k - A ρ₀ k‖ = ‖(A ρ k - y k) + (y k - A ρ₀ k)‖ := by rw [heq]
        _ ≤ ‖A ρ k - y k‖ + ‖y k - A ρ₀ k‖ := norm_add_le _ _
        _ = ‖A ρ k - y k‖ + ‖A ρ₀ k - y k‖ := by rw [norm_sub_rev (y k) (A ρ₀ k)]
    have h0 : 0 ≤ ‖A ρ k - A ρ₀ k‖ := norm_nonneg _
    have hsq : ‖A ρ k - A ρ₀ k‖ ^ 2 ≤ (‖A ρ k - y k‖ + ‖A ρ₀ k - y k‖) ^ 2 := by
      nlinarith
    have ham : (‖A ρ k - y k‖ + ‖A ρ₀ k - y k‖) ^ 2 ≤
        2 * ‖A ρ k - y k‖ ^ 2 + 2 * ‖A ρ₀ k - y k‖ ^ 2 := by
      nlinarith [sq_nonneg (‖A ρ k - y k‖ - ‖A ρ₀ k - y k‖)]
    linarith
  calc ∑ k : Fin m, ‖A ρ k - A ρ₀ k‖ ^ 2
      ≤ ∑ k : Fin m, (2 * ‖A ρ k - y k‖ ^ 2 + 2 * ‖A ρ₀ k - y k‖ ^ 2) :=
        Finset.sum_le_sum fun k _ => hpt k
    _ = 2 * (∑ k : Fin m, ‖A ρ k - y k‖ ^ 2) + 2 * (∑ k : Fin m, ‖A ρ₀ k - y k‖ ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ 4 * ε ^ 2 := by linarith

end QatlibQuantumMeasurement.Concepts.StrictComplete

end
