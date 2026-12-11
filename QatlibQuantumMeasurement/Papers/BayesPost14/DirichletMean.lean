module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Bayesian posterior estimate of a quantum state (1403.5158v1)

Finite-dimensional algebraic core of the multinomial likelihood and of the
Beta/Dirichlet closed-form posterior mean of Secs. 2-3 of
V. S. Shchesnovich, *Explicit form of the Bayesian posterior estimate of a
quantum state under the Hilbert-Schmidt prior*, arXiv:1403.5158v1.

The results below formalise the likelihood of Eq. (3), the normalisation and
positivity of the posterior weights of Eqs. (12) and (15), the exact
Beta/Dirichlet shrinkage form `(n_i + α_i)/(N + ∑ α_j)` of the commuting
(von Neumann POVM) case, and the convexity and trace preservation of the
finite weighted-ensemble posterior mean of Eq. (4).
-/

namespace QatlibQuantumMeasurement.Papers.BayesPost14

variable {ι : Type*} [Fintype ι]

/-! ## Multinomial likelihood (Sec. 2, Eq. (3)) -/

/-- The multinomial likelihood kernel `∏ k, p k ^ n k` of Eq. (3) of
1403.5158v1, where `p k = |⟨φ_k|ψ⟩|²` is the Born probability of the outcome
`k` and `n k` is the observed frequency of that outcome. The multinomial
combinatorial prefactor is dropped, since it cancels in the normalised
posterior (footnote k of the paper). -/
public def likelihood (p : ι → ℝ) (n : ι → ℕ) : ℝ :=
  ∏ i ∈ Finset.univ, p i ^ n i

/-- Eq. (3) of 1403.5158v1: the multinomial likelihood of the observed
frequencies is nonnegative whenever all Born probabilities are nonnegative. -/
public theorem likelihood_nonneg {p : ι → ℝ} {n : ι → ℕ} (hp : ∀ i, 0 ≤ p i) :
    0 ≤ likelihood p n := by
  unfold likelihood
  exact Finset.prod_nonneg fun i _ => pow_nonneg (hp i) (n i)

/-- Eq. (3) of 1403.5158v1: the multinomial likelihood is strictly positive
whenever every outcome has strictly positive Born probability, so that the
Bayesian posterior of Eq. (4) is well defined. -/
public theorem likelihood_pos {p : ι → ℝ} {n : ι → ℕ} (hp : ∀ i, 0 < p i) :
    0 < likelihood p n := by
  unfold likelihood
  exact Finset.prod_pos fun i _ => pow_pos (hp i) (n i)

/-! ## Posterior weights of the Dirichlet closed form (Eqs. (12), (15)) -/

/-- The total number of measurements `N = ∑ k, n k` of Sec. 2 of
1403.5158v1, as a real number. -/
public def totalCount (n : ι → ℕ) : ℝ :=
  ∑ i ∈ Finset.univ, (n i : ℝ)

/-- The total prior weight `∑ k, α k`, i.e. the parameter `∑ α_j` of the
Beta/Dirichlet posterior mean. -/
public def priorTotal (α : ι → ℝ) : ℝ :=
  ∑ i ∈ Finset.univ, α i

/-- The normalising denominator `N + ∑ α_j` of the Dirichlet posterior mean,
i.e. the total probability of Eq. (5) of 1403.5158v1 in the commuting case
(up to the outcome-independent prefactor). -/
public def posteriorDenom (n : ι → ℕ) (α : ι → ℝ) : ℝ :=
  totalCount n + priorTotal α

/-- The Beta/Dirichlet posterior mean weight `(n_i + α_i)/(N + ∑ α_j)` of the
closed-form shrinkage estimator for commuting POVM counts (the `α ≡ 1` case is
Eq. (15) of 1403.5158v1). -/
public noncomputable def posteriorWeight (n : ι → ℕ) (α : ι → ℝ) (i : ι) : ℝ :=
  ((n i : ℝ) + α i) / posteriorDenom n α

/-- The Laplace-rule weights `(n_k + 1)/(N + d)` of Eq. (15) of 1403.5158v1,
i.e. the posterior mean weights under the uniform (von Neumann POVM) case. -/
public noncomputable def laplaceWeight (n : ι → ℕ) (i : ι) : ℝ :=
  ((n i : ℝ) + 1) / (totalCount n + (Fintype.card ι : ℝ))

/-- The posterior mean of a real-valued observable `o` for the finite posterior
weight ensemble of Eq. (4) of 1403.5158v1. -/
public noncomputable def posteriorMean (n : ι → ℕ) (α : ι → ℝ) (o : ι → ℝ) : ℝ :=
  ∑ i ∈ Finset.univ, posteriorWeight n α i * o i

/-! ## Diagonal density matrices (Eq. (15)) -/

/-- A diagonal (commuting) density matrix over a finite outcome index set,
given by its diagonal entries. This is the form taken by the posterior mean in
the von Neumann POVM case of Eq. (15) of 1403.5158v1. -/
public structure DiagState (α : Type*) where
  /-- The diagonal entries of the state. -/
  entry : α → ℝ

/-- Predicate: the diagonal state `s` is a density matrix, i.e. has
nonnegative entries (positivity) and unit trace (trace preservation). -/
public def IsDiagDensity (s : DiagState ι) : Prop :=
  (∀ i, 0 ≤ s.entry i) ∧ ∑ i ∈ Finset.univ, s.entry i = 1

/-- The Laplace posterior mean of Eq. (15) of 1403.5158v1 as a diagonal state,
with entries `(n_k + 1)/(N + d)`. -/
public noncomputable def laplaceState (n : ι → ℕ) : DiagState ι :=
  ⟨laplaceWeight n⟩

/-! ## Finite weighted-ensemble form (Eq. (4)) -/

/-- Finite weighted-ensemble form of the Bayesian posterior mean of Eq. (4) of
1403.5158v1: the normalised posterior average `∑ i, c i • ρ i` of the states
`ρ i` with posterior weights `c i` (in Eq. (4) the weights are `p(D|ψ)/P(D)`).
-/
public def weightedEnsemble {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (c : ι → ℝ) (ρ : ι → V) : V :=
  ∑ i ∈ Finset.univ, c i • ρ i

/-! ## Proved statements -/

/-- Eq. (12) of 1403.5158v1 (denominator expansion): the numerator weights of
the posterior mean add up to the normalising denominator `N + ∑ α_j`. -/
public theorem sum_add_priorTotal {n : ι → ℕ} {α : ι → ℝ} :
    ∑ i ∈ Finset.univ, ((n i : ℝ) + α i) = posteriorDenom n α := by
  unfold posteriorDenom totalCount priorTotal
  rw [Finset.sum_add_distrib]

/-- Eq. (15) of 1403.5158v1 (normalisation): the Dirichlet posterior mean
weights sum to one, `∑ i, (n_i + α_i)/(N + ∑ α_j) = 1`. -/
public theorem sum_posteriorWeight {n : ι → ℕ} {α : ι → ℝ}
    (h : posteriorDenom n α ≠ 0) :
    ∑ i ∈ Finset.univ, posteriorWeight n α i = 1 := by
  unfold posteriorWeight
  rw [← Finset.sum_div, sum_add_priorTotal (n := n) (α := α)]
  exact div_self h

/-- Eq. (15) of 1403.5158v1 (positivity): the Dirichlet posterior mean weights
are nonnegative for nonnegative prior parameters `α`, so the estimator is a
positive operator in the commuting case. -/
public theorem posteriorWeight_nonneg {n : ι → ℕ} {α : ι → ℝ} (hα : ∀ i, 0 ≤ α i)
    (hD : 0 < posteriorDenom n α) (i : ι) : 0 ≤ posteriorWeight n α i := by
  have h1 : (0 : ℝ) ≤ (n i : ℝ) := Nat.cast_nonneg (n i)
  unfold posteriorWeight
  exact div_nonneg (add_nonneg h1 (hα i)) hD.le

/-- Eq. (15) of 1403.5158v1 (Beta/Dirichlet shrinkage, scalar form): for
nonzero totals `T`, `A` the normalised weight `(x + y)/(T + A)` is the convex
combination of the observed frequency `x/T` and the prior mean `y/A` with
weights `T/(T+A)` and `A/(T+A)`. -/
public theorem add_div_shrinkage {T A x y : ℝ} (hT : T ≠ 0) (hA : A ≠ 0)
    (hD : T + A ≠ 0) :
    (x + y) / (T + A) = T / (T + A) * (x / T) + A / (T + A) * (y / A) := by
  field_simp

/-- Eq. (15) of 1403.5158v1: the Dirichlet posterior mean weight `(n_i + α_i)/
(N + ∑ α_j)` is a convex combination (shrinkage) of the observed frequency
`n_i/N` and the prior mean `α_i/∑ α_j`. -/
public theorem posteriorWeight_shrinkage {n : ι → ℕ} {α : ι → ℝ} {i : ι}
    (hN : totalCount n ≠ 0) (hA : priorTotal α ≠ 0)
    (hD : posteriorDenom n α ≠ 0) :
    posteriorWeight n α i =
      totalCount n / posteriorDenom n α * ((n i : ℝ) / totalCount n) +
        priorTotal α / posteriorDenom n α * (α i / priorTotal α) := by
  unfold posteriorWeight posteriorDenom
  exact add_div_shrinkage hN hA hD

/-- Eq. (15) of 1403.5158v1 (uniform case): for `α ≡ 1` the total prior weight
is the dimension `d` of the outcome space, `∑ k, 1 = d`. -/
public theorem priorTotal_one :
    priorTotal (fun _ : ι => (1 : ℝ)) = (Fintype.card ι : ℝ) := by
  unfold priorTotal
  simp

/-- Eq. (15) of 1403.5158v1: with `α ≡ 1` the Dirichlet posterior mean weight
reduces to the Laplace weight `(n_k + 1)/(N + d)` of the von Neumann POVM
posterior mean. -/
public theorem posteriorWeight_one_eq_laplaceWeight {n : ι → ℕ} {i : ι} :
    posteriorWeight n (fun _ : ι => (1 : ℝ)) i = laplaceWeight n i := by
  simp [posteriorWeight, posteriorDenom, laplaceWeight, priorTotal_one]

/-- Eq. (15) of 1403.5158v1 (trace preservation): the Laplace weights sum to
one, `∑ k, (n_k + 1)/(N + d) = 1`, i.e. the von Neumann POVM posterior mean has
unit trace. -/
public theorem sum_laplaceWeight {n : ι → ℕ}
    (h : totalCount n + (Fintype.card ι : ℝ) ≠ 0) :
    ∑ i ∈ Finset.univ, laplaceWeight n i = 1 := by
  have hnum : ∑ i ∈ Finset.univ, ((n i : ℝ) + 1) =
      totalCount n + (Fintype.card ι : ℝ) := by
    unfold totalCount
    rw [Finset.sum_add_distrib]
    have hone : ∑ _i ∈ (Finset.univ : Finset ι), (1 : ℝ) = (Fintype.card ι : ℝ) := by simp
    rw [hone]
  unfold laplaceWeight
  rw [← Finset.sum_div, hnum, div_self h]

/-- Eq. (15) of 1403.5158v1 (positivity): the Laplace weights `(n_k + 1)/(N + d)`
are nonnegative. -/
public theorem laplaceWeight_nonneg {n : ι → ℕ}
    (h : 0 < totalCount n + (Fintype.card ι : ℝ)) (i : ι) :
    0 ≤ laplaceWeight n i := by
  unfold laplaceWeight
  exact div_nonneg (by positivity) h.le

/-- Eq. (15) of 1403.5158v1 (Laplace's rule of succession): every outcome keeps
probability at least `1/(N + d)` under the posterior mean. -/
public theorem one_div_le_laplaceWeight {n : ι → ℕ} {i : ι}
    (h : 0 < totalCount n + (Fintype.card ι : ℝ)) :
    1 / (totalCount n + (Fintype.card ι : ℝ)) ≤ laplaceWeight n i := by
  unfold laplaceWeight
  have h1 : (0 : ℝ) ≤ (n i : ℝ) := Nat.cast_nonneg (n i)
  exact div_le_div_of_nonneg_right (by linarith) h.le

/-- Eq. (15) of 1403.5158v1: the von Neumann POVM posterior mean with diagonal
entries `(n_k + 1)/(N + d)` is a density matrix, i.e. positive with unit trace.
-/
public theorem isDiagDensity_laplaceState {n : ι → ℕ}
    (h : 0 < totalCount n + (Fintype.card ι : ℝ)) :
    IsDiagDensity (laplaceState n) := by
  refine ⟨fun i => laplaceWeight_nonneg h i, ?_⟩
  exact sum_laplaceWeight h.ne'

/-- Eq. (4) of 1403.5158v1 (convexity): the posterior mean of any real
observable whose values lie in `[a, b]` again lies in `[a, b]`, i.e. the
posterior mean estimator is a convex combination of the point values. -/
public theorem posteriorMean_mem_Icc {n : ι → ℕ} {α : ι → ℝ} {o : ι → ℝ}
    {a b : ℝ} (hα : ∀ i, 0 ≤ α i) (hD : 0 < posteriorDenom n α)
    (ha : ∀ i, a ≤ o i) (hb : ∀ i, o i ≤ b) :
    a ≤ posteriorMean n α o ∧ posteriorMean n α o ≤ b := by
  have hw : ∑ i ∈ Finset.univ, posteriorWeight n α i = 1 :=
    sum_posteriorWeight (n := n) (α := α) hD.ne'
  have hwn : ∀ i, 0 ≤ posteriorWeight n α i := fun i => posteriorWeight_nonneg hα hD i
  constructor
  · have h1 : a = ∑ i ∈ Finset.univ, posteriorWeight n α i * a := by
      rw [← Finset.sum_mul, hw, one_mul]
    unfold posteriorMean
    rw [h1]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ha i) (hwn i)
  · unfold posteriorMean
    calc ∑ i ∈ Finset.univ, posteriorWeight n α i * o i
        ≤ ∑ i ∈ Finset.univ, posteriorWeight n α i * b :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hb i) (hwn i)
      _ = (∑ i ∈ Finset.univ, posteriorWeight n α i) * b := by rw [Finset.sum_mul]
      _ = b := by rw [hw, one_mul]

/-- Eq. (4) of 1403.5158v1 in finite weighted-ensemble form (trace
preservation): a linear trace functional that is normalised on every state of
the ensemble is normalised on the posterior mean. -/
public theorem trace_weightedEnsemble {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (τ : V →ₗ[ℝ] ℝ) {c : ι → ℝ} {ρ : ι → V}
    (hρ : ∀ i, τ (ρ i) = 1) (hc : ∑ i ∈ Finset.univ, c i = 1) :
    τ (weightedEnsemble c ρ) = 1 := by
  have hstep : τ (weightedEnsemble c ρ) = ∑ i ∈ Finset.univ, c i := by
    unfold weightedEnsemble
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by simp [hρ i]
  rw [hstep, hc]

end QatlibQuantumMeasurement.Papers.BayesPost14
