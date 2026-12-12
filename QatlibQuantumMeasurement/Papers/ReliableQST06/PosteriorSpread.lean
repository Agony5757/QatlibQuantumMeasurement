module

public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Posterior projection uncertainty and annihilated supports

Finite posterior models of arXiv:quant-ph/0611080v1, Section II C 2 and Appendix A.
-/

namespace QatlibQuantumMeasurement.Papers.ReliableQST06

open Matrix
open scoped ComplexOrder

variable {d S : Type*} [Fintype d] [Fintype S]

private def reHom : ℂ →+ ℝ :=
  { toFun := Complex.re, map_zero' := Complex.zero_re, map_add' := Complex.add_re }

private theorem diag_in_unit (ρ : Matrix d d ℂ) (hρ : ρ.PosSemidef)
    (htrace : ρ.trace = 1) (j : d) : 0 ≤ (ρ j j).re ∧ (ρ j j).re ≤ 1 := by
  have hn (i : d) : 0 ≤ (ρ i i).re := (Complex.nonneg_iff.mp hρ.diag_nonneg).1
  refine ⟨hn j, ?_⟩
  have hsum : ∑ i, (ρ i i).re = 1 := by
    change (∑ i, reHom (ρ i i)) = 1
    rw [← map_sum]
    change ρ.trace.re = 1
    rw [htrace, Complex.one_re]
  rw [← hsum]
  exact Finset.single_le_sum (fun i _ => hn i) (Finset.mem_univ j)

/-- Finite posterior expectation of the state in Eqs. (10)–(11). -/
public def posteriorMean (w : S → ℝ) (ρ : S → Matrix d d ℂ) : Matrix d d ℂ :=
  ∑ s, (w s : ℂ) • ρ s

/-- Posterior second cumulant from Eq. (28) for a rank-one coordinate projection.
The chosen coordinate is in the basis which diagonalizes the posterior mean. -/
public def posteriorVariance (w : S → ℝ) (ρ : S → Matrix d d ℂ) (j : d) : ℝ :=
  (∑ s, w s * (ρ s j j).re ^ 2) - (posteriorMean w ρ j j).re ^ 2

omit [Fintype d] in
private theorem projectionMean (w : S → ℝ) (ρ : S → Matrix d d ℂ) (j : d) :
    (posteriorMean w ρ j j).re = ∑ s, w s * (ρ s j j).re := by
  rw [posteriorMean, Matrix.sum_apply]
  change reHom (∑ s, ((w s : ℂ) • ρ s) j j) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun s _ => by
    change ((w s : ℂ) * ρ s j j).re = _
    simp [Complex.mul_re]

/-- For a trace-one positive posterior family, the projection variance is bounded
by the Bernoulli variance and by the projection mean, as in Section II C 2. -/
public theorem posterior_variance_le (w : S → ℝ) (ρ : S → Matrix d d ℂ) (j : d)
    (hw : ∀ s, 0 ≤ w s) (hw₁ : ∑ s, w s = 1)
    (hρ : ∀ s, (ρ s).PosSemidef) (ht : ∀ s, (ρ s).trace = 1)
    (p : ℝ) (hp : p = (posteriorMean w ρ j j).re) :
    0 ≤ p ∧ p ≤ 1 ∧ posteriorVariance w ρ j ≤ p * (1 - p) ∧ p * (1 - p) ≤ p := by
  have h s := diag_in_unit (ρ s) (hρ s) (ht s) j
  have hp₀ : 0 ≤ p := by
    rw [hp, projectionMean]
    exact Finset.sum_nonneg (fun s _ => mul_nonneg (hw s) (h s).1)
  have hp₁ : p ≤ 1 := by
    rw [hp, projectionMean, ← hw₁]
    exact Finset.sum_le_sum (fun s _ => mul_le_of_le_one_right (hw s) (h s).2)
  have h2 : (∑ s, w s * (ρ s j j).re ^ 2) ≤ p := by
    rw [hp, projectionMean]
    apply Finset.sum_le_sum
    intro s _
    apply mul_le_mul_of_nonneg_left _ (hw s)
    rw [pow_two]
    exact mul_le_of_le_one_right (h s).1 (h s).2
  have hfirst : posteriorVariance w ρ j ≤ p * (1 - p) := by
    rw [posteriorVariance, ← hp]
    nlinarith
  refine ⟨hp₀, hp₁, hfirst, ?_⟩
  nlinarith [sq_nonneg p]

/-- Bernoulli equality for a finite posterior forces every positively weighted
projection probability to be supported on zero or one. -/
public theorem posterior_bernoulli_eq_support (w : S → ℝ) (ρ : S → Matrix d d ℂ) (j : d)
    (hw : ∀ s, 0 ≤ w s) (hρ : ∀ s, (ρ s).PosSemidef) (ht : ∀ s, (ρ s).trace = 1)
    (p : ℝ) (hp : p = (posteriorMean w ρ j j).re)
    (heq : posteriorVariance w ρ j = p * (1 - p)) (s : S) (hs : 0 < w s) :
    (ρ s j j).re = 0 ∨ (ρ s j j).re = 1 := by
  let q : S → ℝ := fun t => (ρ t j j).re
  have h t : 0 ≤ q t ∧ q t ≤ 1 := diag_in_unit (ρ t) (hρ t) (ht t) j
  have hwq : (∑ t, w t * q t) = p := by
    rw [hp, projectionMean]
  have hsq : (∑ t, w t * q t ^ 2) = p := by
    rw [posteriorVariance, ← hp] at heq
    dsimp [q]
    nlinarith
  have hsum : ∑ t, w t * (q t * (1 - q t)) = 0 := by
    calc
      _ = (∑ t, w t * q t) - ∑ t, w t * q t ^ 2 := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro t _
        ring
      _ = 0 := by rw [hwq, hsq, sub_self]
  have hn (t : S) : 0 ≤ w t * (q t * (1 - q t)) :=
    mul_nonneg (hw t) (mul_nonneg (h t).1 (sub_nonneg.mpr (h t).2))
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => hn t)).mp hsum s (Finset.mem_univ s)
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hs.ne') with hzero | hone
  · exact Or.inl hzero
  · exact Or.inr (by linarith)

/-- The finite-record likelihood of Eq. (5), with the true matrix Born traces. -/
public def recordLikelihood {n : ℕ} (E : Fin n → Matrix d d ℂ) (ρ : Matrix d d ℂ) : ℂ :=
  ∏ k, (E k * ρ).trace

/-- The zero-likelihood support in Appendix A is a union of Born-zero sets. -/
public theorem finite_record_zero_iff {n : ℕ} (E : Fin n → Matrix d d ℂ) (ρ : Matrix d d ℂ) :
    recordLikelihood E ρ = 0 ↔ ∃ k, (E k * ρ).trace = 0 := by
  simp [recordLikelihood, Finset.prod_eq_zero_iff]

/-- The qubit computational-basis projectors defining a two-point prior. -/
public def qubitBasisState (j : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun k => if k = j then 1 else 0

/-- Observing one outcome of each kind annihilates both computational basis states. -/
public theorem two_point_prior_annihilated :
    ∀ j, recordLikelihood qubitBasisState (qubitBasisState j) = 0 := by
  intro j
  apply (finite_record_zero_iff _ _).mpr
  fin_cases j
  · exact ⟨1, by norm_num [qubitBasisState, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal,
        Fin.sum_univ_two]⟩
  · exact ⟨0, by norm_num [qubitBasisState, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal,
        Fin.sum_univ_two]⟩

/-- The two-point support is contained in neither of the component Born-zero
sets, and therefore not in their intersection. -/
public theorem two_point_prior_not_in_each_zero_set :
    ∀ k, ∃ j, (qubitBasisState k * qubitBasisState j).trace ≠ 0 := by
  intro k
  refine ⟨k, ?_⟩
  fin_cases k <;> norm_num [qubitBasisState, Matrix.diagonal_mul_diagonal,
    Matrix.trace_diagonal, Fin.sum_univ_two]

/-- No singleton tangent set can contain both states of the qubit prior. -/
public theorem two_point_prior_not_singleton (τ : Matrix (Fin 2) (Fin 2) ℂ) :
    ¬ ∀ j, qubitBasisState j = τ := by
  intro h
  have heq := (h 0).trans (h 1).symm
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) heq
  norm_num [qubitBasisState] at h00

end QatlibQuantumMeasurement.Papers.ReliableQST06
