module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import QatlibQuantumMeasurement.Concepts.RelativeEntropy
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Minimum relative entropy for quantum state estimation: algebraic core

Formalization of the algebraic core of

  M. Zorzi, F. Ticozzi, A. Ferrante,
  *Minimum Relative Entropy for Quantum Estimation: Feasibility and General
  Solution*, arXiv:1301.6658v1.

The matrix theory is developed in its commutative (diagonal) shadow: a density
operator on `n` levels is represented by the vector of its diagonal entries in
a basis diagonalizing both the state and the prior, so that traces become
finite sums over `Fin n`.  On this shadow we formalize

* eq. (3): Umegaki's relative entropy `S(rho ‖ tau)`, its nonnegativity
  (Gibbs'/Klein's inequality) and its strictness;
* eq. (2): the linear data constraints `tr (rho Z_a) = f_a` and convexity of
  the feasible set of Problem 1;
* eq. (13): the isotropic contraction of the data that restores feasibility;
* Lemma 3.1, Step 1: the lower bound `mu ≥ -1/sqrt n` for the auxiliary
  minimum eigenvalue problem of eq. (11)-(12);
* the closed-form Gibbs solution of Problem 3, eq. (4), together with the
  Pythagorean (Gibbs optimality) identity, minimality, and uniqueness of the
  MinRelEnt estimator.
-/

namespace QatlibQuantumMeasurement.Papers.MinRelEnt13

open scoped BigOperators

variable {n m : ℕ}

/-! ### States and data -/

/-- Diagonal density operators of an `n`-level quantum system, cf. eq. (1):
entrywise nonnegativity and unit trace. -/
public def IsDensity (rho : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ rho i) ∧ (∑ i, rho i) = 1

/-- The expectation `tr (rho Z)` of a diagonal observable `Z` in the state
`rho`. -/
public def expect (rho Z : Fin n → ℝ) : ℝ :=
  ∑ i, rho i * Z i

/-- The data of Problem 1, eq. (2): `tr (rho Z_a) = f_a` for every constraint
`a = 1, …, m`. -/
public def SatisfiesData (Z : Fin m → Fin n → ℝ) (f : Fin m → ℝ) (rho : Fin n → ℝ) : Prop :=
  ∀ a, expect rho (Z a) = f a

noncomputable section

/-! ### Relative entropy, eq. (3) -/

/-- Umegaki's quantum relative entropy, eq. (3), in the diagonal shadow:
`S(rho ‖ tau) = tr (rho log rho - rho log tau) = ∑ i, rho i * log (rho i / tau i)`. -/
public def relEnt (rho tau : Fin n → ℝ) : ℝ :=
  ∑ i, rho i * Real.log (rho i / tau i)

/-- `S(rho ‖ rho) = 0`: the relative entropy of a full-rank state with itself
vanishes, cf. eq. (3), via `Concepts.RelativeEntropy.relEntropy_self`. -/
public theorem relEnt_self (rho : Fin n → ℝ) (hrho : ∀ i, rho i ≠ 0) :
    relEnt rho rho = 0 :=
  QatlibQuantumMeasurement.Concepts.RelativeEntropy.relEntropy_self rho hrho

/-- Gibbs' (Klein's) inequality: the relative entropy of eq. (3) is
nonnegative, `S(rho ‖ tau) ≥ 0`, for full-rank states with equal trace, via
`Concepts.RelativeEntropy.relEntropy_nonneg`. -/
public theorem relEnt_nonneg (rho tau : Fin n → ℝ)
    (hrho : ∀ i, 0 < rho i) (htau : ∀ i, 0 < tau i)
    (hsum : ∑ i, rho i = ∑ i, tau i) :
    0 ≤ relEnt rho tau :=
  QatlibQuantumMeasurement.Concepts.RelativeEntropy.relEntropy_nonneg
    (fun i => (hrho i).le) htau hsum

/-- The Gibbs/Pythagorean identity for the relative entropy of eq. (3): if `r`
is an exponential tilt of `q`, `log (r i) = log (q i) + c i`, and `p` and `r`
have the same `c`-expectation, then
`S(p ‖ q) = S(p ‖ r) + S(r ‖ q)`.
This is the algebraic content of the optimality of the MinRelEnt estimator of
Problem 3, eq. (4): the optimal state is the Gibbs state `r`, and the identity
shows that no feasible state can beat it. -/
public theorem relEnt_pythagoras {p q r c : Fin n → ℝ}
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (hr : ∀ i, 0 < r i)
    (hlog : ∀ i, Real.log (r i) = Real.log (q i) + c i)
    (hcon : ∑ i, p i * c i = ∑ i, r i * c i) :
    relEnt p q = relEnt p r + relEnt r q := by
  have hdiff : relEnt p q - relEnt p r - relEnt r q
      = ∑ i, (p i - r i) * (Real.log (r i) - Real.log (q i)) := by
    simp only [relEnt, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.log_div (hp i).ne' (hq i).ne', Real.log_div (hp i).ne' (hr i).ne',
      Real.log_div (hr i).ne' (hq i).ne']
    ring
  have hstep : ∑ i, (p i - r i) * (Real.log (r i) - Real.log (q i))
      = ∑ i, (p i - r i) * c i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hlog i]
    ring
  have hfin : ∑ i, (p i - r i) * c i = 0 := by
    have h1 : ∑ i, (p i - r i) * c i = (∑ i, p i * c i) - ∑ i, r i * c i := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h1, hcon, sub_self]
  linarith

/-- The strict pointwise Gibbs inequality `p - q < p log (p / q)` for `p ≠ q`,
obtained from `log (q / p) < q / p - 1`. -/
private lemma log_ratio_lt {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hne : p ≠ q) :
    p - q < p * Real.log (p / q) := by
  have hdiv : 0 < q / p := div_pos hq hp
  have hne' : q / p ≠ 1 := by
    intro h
    apply hne
    have hmul := congrArg (fun x => x * p) h
    rw [div_mul_cancel₀ q hp.ne', one_mul] at hmul
    exact hmul.symm
  have hlog : Real.log (q / p) < q / p - 1 := Real.log_lt_sub_one_of_pos hdiv hne'
  have hmul : p * Real.log (q / p) < q - p := by
    have h1 : p * Real.log (q / p) < p * (q / p - 1) :=
      mul_lt_mul_of_pos_left hlog hp
    have h2 : p * (q / p - 1) = q - p := by
      rw [mul_sub, mul_one, mul_div_cancel₀ q hp.ne']
    linarith
  have hsym : Real.log (p / q) = -Real.log (q / p) := by
    rw [Real.log_div hp.ne' hq.ne', Real.log_div hq.ne' hp.ne']
    ring
  rw [hsym]
  linarith

/-- Strictness of Gibbs' inequality for eq. (3): for full-rank states of equal
trace, `S(p ‖ q) = 0` forces `p = q`.  This is the equality case of the
nonnegativity of the relative entropy, and it is what makes the MinRelEnt
estimator unique. -/
public theorem relEnt_eq_zero {p q : Fin n → ℝ}
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hsum : ∑ i, p i = ∑ i, q i) (hzero : relEnt p q = 0) : p = q :=
  QatlibQuantumMeasurement.Concepts.RelativeEntropy.relEntropy_eq_zero_imp
    (fun i => le_of_lt (hp i)) hq hsum hzero

/-! ### Feasibility, Problem 1 and eq. (13) -/

/-- Convexity of the feasible set of Problem 1, eq. (2): a convex combination
of two diagonal density operators satisfying the same data is again a density
operator satisfying those data.  This is the structural property underlying the
convex feasibility analysis of Section III. -/
public theorem feasible_convex (Z : Fin m → Fin n → ℝ) (f : Fin m → ℝ)
    {rho sigma : Fin n → ℝ}
    (hrho : IsDensity rho) (hdata_rho : SatisfiesData Z f rho)
    (hsigma : IsDensity sigma) (hdata_sigma : SatisfiesData Z f sigma)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    IsDensity (fun i => t * rho i + (1 - t) * sigma i) ∧
      SatisfiesData Z f (fun i => t * rho i + (1 - t) * sigma i) := by
  have hrho' : (∀ i, 0 ≤ rho i) ∧ (∑ i, rho i) = 1 := hrho
  have hsigma' : (∀ i, 0 ≤ sigma i) ∧ (∑ i, sigma i) = 1 := hsigma
  have hdata_rho' : ∀ a, ∑ i, rho i * Z a i = f a := hdata_rho
  have hdata_sigma' : ∀ a, ∑ i, sigma i * Z a i = f a := hdata_sigma
  constructor
  · refine ⟨?_, ?_⟩
    · intro i
      have h1 : 0 ≤ t * rho i := mul_nonneg ht0 (hrho'.1 i)
      have h2 : 0 ≤ (1 - t) * sigma i := mul_nonneg (by linarith) (hsigma'.1 i)
      linarith
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hrho'.2, hsigma'.2]
      ring
  · simp only [SatisfiesData, expect]
    intro a
    have hpt : ∀ i, (t * rho i + (1 - t) * sigma i) * Z a i
        = t * (rho i * Z a i) + (1 - t) * (sigma i * Z a i) := fun i => by ring
    rw [show ∑ i, (t * rho i + (1 - t) * sigma i) * Z a i
        = ∑ i, (t * (rho i * Z a i) + (1 - t) * (sigma i * Z a i)) from
      Finset.sum_congr rfl fun i _ => hpt i]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hdata_rho' a,
      hdata_sigma' a]
    ring

/-- The normalization step of eq. (13): a nonnegative operator `sigma` of trace
`c` with data `g` becomes, after division by `c`, a density operator whose data
are the contracted values `g / c`.  This is the isotropic contraction of the
data used in Section III-B to force feasibility of Problem 1. -/
public theorem normalized_feasible {sigma : Fin n → ℝ} {c : ℝ} (hc : 0 < c)
    (hpos : ∀ i, 0 ≤ sigma i) (hsum : ∑ i, sigma i = c)
    (Z : Fin m → Fin n → ℝ) (g : Fin m → ℝ)
    (hdata : ∀ a, ∑ i, sigma i * Z a i = g a) :
    IsDensity (fun i => sigma i / c) ∧
      SatisfiesData Z (fun a => g a / c) (fun i => sigma i / c) := by
  constructor
  · refine ⟨?_, ?_⟩
    · intro i
      exact div_nonneg (hpos i) hc.le
    · simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, hsum, mul_inv_cancel₀ hc.ne']
  · simp only [SatisfiesData, expect]
    intro a
    have hpt : ∀ i, (sigma i / c) * Z a i = (sigma i * Z a i) * c⁻¹ := fun i => by
      rw [div_eq_mul_inv]; ring
    rw [show ∑ i, (sigma i / c) * Z a i = ∑ i, (sigma i * Z a i) * c⁻¹ from
      Finset.sum_congr rfl fun i _ => hpt i]
    rw [← Finset.sum_mul, hdata a, ← div_eq_mul_inv]

/-- Step 1 of Lemma 3.1: if a nonnegative operator `H` has trace
`1 + sqrt n * mu`, then `mu ≥ -1 / sqrt n`.  This is the bound that makes the
objective `cᵀ v = mu` of Problem 4, eq. (11), bounded below on the set
`I = {v | H(v) ≥ 0}`; it is stated here for the trace identity
`tr H(v) = 1 + sqrt n * v_{n²-m+1}` of eq. (12). -/
public theorem minEigenvalue_lower_bound (hn : 0 < n) {sigma : Fin n → ℝ} {mu : ℝ}
    (hpos : ∀ i, 0 ≤ sigma i) (htr : ∑ i, sigma i = 1 + Real.sqrt n * mu) :
    -(1 / Real.sqrt n) ≤ mu := by
  have hnr : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnr
  have hnonneg : 0 ≤ ∑ i, sigma i := Finset.sum_nonneg fun i _ => hpos i
  have h1 : 0 ≤ 1 + Real.sqrt n * mu := by
    rw [← htr]
    exact hnonneg
  rw [← neg_div, div_le_iff₀ hsq]
  linarith

/-! ### The Gibbs state and the MinRelEnt estimator (Problem 3, Section IV) -/

/-- The unnormalized Gibbs weights `tau i * exp (∑ a, lam a * Z a i)` attached
to the Lagrange multipliers `lam` of the MinRelEnt problem, Problem 3, eq. (4). -/
public def gibbsWeight (tau : Fin n → ℝ) (Z : Fin m → Fin n → ℝ) (lam : Fin m → ℝ) :
    Fin n → ℝ :=
  fun i => tau i * Real.exp (∑ a, lam a * Z a i)

/-- The partition function normalizing the Gibbs weights, i.e. the trace of the
unnormalized Gibbs operator of Section IV. -/
public def partition (tau : Fin n → ℝ) (Z : Fin m → Fin n → ℝ) (lam : Fin m → ℝ) : ℝ :=
  ∑ i, gibbsWeight tau Z lam i

/-- The Gibbs (MinRelEnt) state associated with the prior `tau` and the
multipliers `lam`, i.e. the closed-form solution of Problem 3, eq. (4),
discussed in Section IV. -/
public def gibbsState (tau : Fin n → ℝ) (Z : Fin m → Fin n → ℝ) (lam : Fin m → ℝ) :
    Fin n → ℝ :=
  fun i => gibbsWeight tau Z lam i / partition tau Z lam

/-- `rho` is a minimum relative entropy estimator for the data induced by the
Gibbs state `gibbsState tau Z lam`, i.e. a full-rank state that is feasible for
Problem 3, eq. (4), and attains the minimum of `S(· ‖ tau)` over the feasible
set. -/
public def IsMinRelEntEstimator (tau : Fin n → ℝ) (Z : Fin m → Fin n → ℝ) (lam : Fin m → ℝ)
    (rho : Fin n → ℝ) : Prop :=
  (∀ i, 0 < rho i) ∧ (∑ i, rho i) = 1 ∧
    (∀ a, ∑ i, rho i * Z a i = ∑ i, gibbsState tau Z lam i * Z a i) ∧
      ∀ x : Fin n → ℝ, (∀ i, 0 < x i) → (∑ i, x i) = 1 →
        (∀ a, ∑ i, x i * Z a i = ∑ i, gibbsState tau Z lam i * Z a i) →
          relEnt rho tau ≤ relEnt x tau

/-- The Gibbs weights are strictly positive whenever the prior is strictly
positive. -/
private lemma gibbsWeight_pos (tau : Fin n → ℝ) (htau : ∀ i, 0 < tau i)
    (Z : Fin m → Fin n → ℝ) (lam : Fin m → ℝ) :
    ∀ i, 0 < gibbsWeight tau Z lam i := by
  intro i
  simp only [gibbsWeight]
  exact mul_pos (htau i) (Real.exp_pos _)

/-- The partition function of the Gibbs family is strictly positive. -/
private lemma partition_pos (hn : 0 < n) (tau : Fin n → ℝ) (htau : ∀ i, 0 < tau i)
    (Z : Fin m → Fin n → ℝ) (lam : Fin m → ℝ) :
    0 < partition tau Z lam := by
  simp only [partition]
  refine Finset.sum_pos' (fun j _ => (gibbsWeight_pos tau htau Z lam j).le) ?_
  exact ⟨⟨0, hn⟩, Finset.mem_univ _, gibbsWeight_pos tau htau Z lam ⟨0, hn⟩⟩

/-- The Gibbs state is a full-rank state, i.e. it is strictly positive
definite, whenever the prior `tau` is; cf. the closed-form solution of
Section IV. -/
public theorem gibbsState_pos (hn : 0 < n) (tau : Fin n → ℝ) (htau : ∀ i, 0 < tau i)
    (Z : Fin m → Fin n → ℝ) (lam : Fin m → ℝ) :
    ∀ i, 0 < gibbsState tau Z lam i := by
  intro i
  simp only [gibbsState]
  exact div_pos (gibbsWeight_pos tau htau Z lam i) (partition_pos hn tau htau Z lam)

/-- The Gibbs state has unit trace, so it is a density operator in the sense of
eq. (1); cf. the closed-form solution of Problem 3, eq. (4), in Section IV. -/
public theorem gibbsState_sum_one (hn : 0 < n) (tau : Fin n → ℝ) (htau : ∀ i, 0 < tau i)
    (Z : Fin m → Fin n → ℝ) (lam : Fin m → ℝ) :
    (∑ i, gibbsState tau Z lam i) = 1 := by
  have hP : partition tau Z lam ≠ 0 := (partition_pos hn tau htau Z lam).ne'
  simp only [gibbsState]
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul]
  exact mul_inv_cancel₀ hP

/-- The logarithm of the Gibbs state: with `Λ i = ∑ a, lam a * Z a i` and
`Z = partition tau Z lam`,
`log (gibbsState tau Z lam i) = log (tau i) + Λ i - log Z`, which is the
exponential form `rho = exp (log tau + ∑ λ_a Z_a - log Z)` of the closed-form
MinRelEnt solution of Section IV. -/
public theorem gibbsState_log (hn : 0 < n) (tau : Fin n → ℝ) (htau : ∀ i, 0 < tau i)
    (Z : Fin m → Fin n → ℝ) (lam : Fin m → ℝ) (i : Fin n) :
    Real.log (gibbsState tau Z lam i)
      = Real.log (tau i) + (∑ a, lam a * Z a i) - Real.log (partition tau Z lam) := by
  have hw : 0 < gibbsWeight tau Z lam i := gibbsWeight_pos tau htau Z lam i
  have hP : 0 < partition tau Z lam := partition_pos hn tau htau Z lam
  simp only [gibbsState]
  rw [Real.log_div hw.ne' hP.ne']
  simp only [gibbsWeight]
  rw [Real.log_mul (htau i).ne' (Real.exp_pos _).ne', Real.log_exp]

/-- `∑ i, a i * (Lam i - C) = (∑ i, a i * Lam i) - C * ∑ i, a i`: subtraction of
a constant inside a weighted sum. -/
private lemma sum_mul_sub_const (a Lam : Fin n → ℝ) (C : ℝ) :
    ∑ i, a i * (Lam i - C) = (∑ i, a i * Lam i) - C * ∑ i, a i := by
  have h : ∀ i, a i * (Lam i - C) = a i * Lam i - C * a i := fun i => by ring
  simp only [h, Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- `∑ i, a i * (∑ b, lam b * Z b i) = ∑ b, lam b * ∑ i, a i * Z b i`: the
`lam`-expectation of the observable family, exchanged with the sum over the
constraints. -/
private lemma sum_lam_mul (a : Fin n → ℝ) (Z : Fin m → Fin n → ℝ) (lam : Fin m → ℝ) :
    ∑ i, a i * (∑ b, lam b * Z b i) = ∑ b, lam b * ∑ i, a i * Z b i := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => by ring

/-- The Pythagorean (Gibbs optimality) identity for the MinRelEnt estimator: if
`rho` is a full-rank state with the same data as the Gibbs state `rho_lam`,
then `S(rho ‖ tau) = S(rho ‖ rho_lam) + S(rho_lam ‖ tau)`.  This is the
identity behind the optimality statement of Problem 3, eq. (4): the Gibbs state
sits on the relative-entropy geodesic from any feasible state to the prior. -/
public theorem gibbs_pythagoras (hn : 0 < n) (tau : Fin n → ℝ) (htau : ∀ i, 0 < tau i)
    (Z : Fin m → Fin n → ℝ) (lam : Fin m → ℝ)
    {rho : Fin n → ℝ} (hrho : ∀ i, 0 < rho i) (hsum_rho : ∑ i, rho i = 1)
    (hdata : ∀ a, ∑ i, rho i * Z a i = ∑ i, gibbsState tau Z lam i * Z a i) :
    relEnt rho tau
      = relEnt rho (gibbsState tau Z lam) + relEnt (gibbsState tau Z lam) tau := by
  have hg : ∀ i, 0 < gibbsState tau Z lam i := gibbsState_pos hn tau htau Z lam
  have hLam : ∑ i, rho i * (∑ a, lam a * Z a i)
      = ∑ i, gibbsState tau Z lam i * (∑ a, lam a * Z a i) := by
    rw [sum_lam_mul rho Z lam, sum_lam_mul (gibbsState tau Z lam) Z lam]
    exact Finset.sum_congr rfl fun a _ => by rw [hdata a]
  have hcon : ∑ i, rho i * ((∑ a, lam a * Z a i) - Real.log (partition tau Z lam))
      = ∑ i, gibbsState tau Z lam i *
          ((∑ a, lam a * Z a i) - Real.log (partition tau Z lam)) := by
    rw [sum_mul_sub_const rho (fun i => ∑ a, lam a * Z a i)
        (Real.log (partition tau Z lam)),
      sum_mul_sub_const (gibbsState tau Z lam) (fun i => ∑ a, lam a * Z a i)
        (Real.log (partition tau Z lam)),
      hLam, hsum_rho, gibbsState_sum_one hn tau htau Z lam]
  refine relEnt_pythagoras hrho htau hg (fun i => ?_) hcon
  rw [gibbsState_log hn tau htau Z lam i]
  ring

/-- Minimality of the Gibbs state: it minimizes the relative entropy to the
prior among all full-rank states with the same data, i.e. it solves Problem 3,
eq. (4), on the full-rank part of the feasible set. -/
public theorem gibbs_minimal (hn : 0 < n) (tau : Fin n → ℝ) (htau : ∀ i, 0 < tau i)
    (Z : Fin m → Fin n → ℝ) (lam : Fin m → ℝ)
    {rho : Fin n → ℝ} (hrho : ∀ i, 0 < rho i) (hsum_rho : ∑ i, rho i = 1)
    (hdata : ∀ a, ∑ i, rho i * Z a i = ∑ i, gibbsState tau Z lam i * Z a i) :
    relEnt (gibbsState tau Z lam) tau ≤ relEnt rho tau := by
  have hpy := gibbs_pythagoras hn tau htau Z lam hrho hsum_rho hdata
  have hnn : 0 ≤ relEnt rho (gibbsState tau Z lam) :=
    relEnt_nonneg rho (gibbsState tau Z lam) hrho
      (gibbsState_pos hn tau htau Z lam)
      (by rw [hsum_rho, gibbsState_sum_one hn tau htau Z lam])
  linarith

/-- Uniqueness of the MinRelEnt estimator (Section IV): two full-rank
minimizers of the relative entropy to the prior among the states satisfying the
data of the Gibbs state coincide. -/
public theorem minRelEnt_unique (hn : 0 < n) (tau : Fin n → ℝ) (htau : ∀ i, 0 < tau i)
    (Z : Fin m → Fin n → ℝ) (lam : Fin m → ℝ)
    {rho sigma : Fin n → ℝ}
    (hrho : IsMinRelEntEstimator tau Z lam rho)
    (hsigma : IsMinRelEntEstimator tau Z lam sigma) :
    rho = sigma := by
  obtain ⟨hrho_pos, hrho_sum, hrho_data, hrho_min⟩ := hrho
  obtain ⟨hsigma_pos, hsigma_sum, hsigma_data, hsigma_min⟩ := hsigma
  have hg : ∀ i, 0 < gibbsState tau Z lam i := gibbsState_pos hn tau htau Z lam
  have hg_sum : (∑ i, gibbsState tau Z lam i) = 1 := gibbsState_sum_one hn tau htau Z lam
  have hg_data : ∀ a, ∑ i, gibbsState tau Z lam i * Z a i
      = ∑ i, gibbsState tau Z lam i * Z a i := fun a => rfl
  have hrho_le : relEnt rho tau = relEnt (gibbsState tau Z lam) tau := by
    refine le_antisymm ?_ ?_
    · exact hrho_min (gibbsState tau Z lam) hg hg_sum hg_data
    · exact gibbs_minimal hn tau htau Z lam hrho_pos hrho_sum hrho_data
  have hzero_rho : relEnt rho (gibbsState tau Z lam) = 0 := by
    have hpy := gibbs_pythagoras hn tau htau Z lam hrho_pos hrho_sum hrho_data
    linarith
  have hrho_eq : rho = gibbsState tau Z lam :=
    relEnt_eq_zero hrho_pos hg (by rw [hrho_sum, hg_sum]) hzero_rho
  have hsigma_le : relEnt sigma tau = relEnt (gibbsState tau Z lam) tau := by
    refine le_antisymm ?_ ?_
    · exact hsigma_min (gibbsState tau Z lam) hg hg_sum hg_data
    · exact gibbs_minimal hn tau htau Z lam hsigma_pos hsigma_sum hsigma_data
  have hzero_sigma : relEnt sigma (gibbsState tau Z lam) = 0 := by
    have hpy := gibbs_pythagoras hn tau htau Z lam hsigma_pos hsigma_sum hsigma_data
    linarith
  have hsigma_eq : sigma = gibbsState tau Z lam :=
    relEnt_eq_zero hsigma_pos hg (by rw [hsigma_sum, hg_sum]) hzero_sigma
  rw [hrho_eq, hsigma_eq]

end

end QatlibQuantumMeasurement.Papers.MinRelEnt13
