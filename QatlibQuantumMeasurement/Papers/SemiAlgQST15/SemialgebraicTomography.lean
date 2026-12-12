module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

open scoped BigOperators
open scoped Matrix

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.SemiAlgQST15

/-!
# Constrained quantum tomography of semi-algebraic sets (1507.00903v1)

Algebraic core of Kech--Wolf: the dimension `r (2n - r)` of the real algebraic set
`P_r^n` of hermitian matrices of rank at most `r` (Lemma II.1), the dimensions
`r (2n - r) - 1` and `r (2n - r) - 2` of the slices `D_1` and `D_2` (Corollary II.2),
the generic-injectivity counting criteria of Section III, the rank-one POVM trace
normalisation of Definition II.1 and Proposition II.3, and the scalar core of the
stability estimate of Lemma IV.1.
-/

/-! ## Dimension counting for hermitian matrices of bounded rank -/

/-- Dimension `r (2n - r)` of the real algebraic set `P_r^n` of hermitian `n × n`
matrices of rank at most `r` (Lemma II.1 of the fixed edition). -/
public def boundedRankDim (n r : ℕ) : ℕ := r * (2 * n - r)

/-- Dimension `r (2n - r) - 1` of the normalised slice `D_1 = {X : tr(X^2) = 2}` of
Corollary II.2 of the fixed edition. -/
public def diffSetDim (n r : ℕ) : ℕ := boundedRankDim n r - 1

/-- Dimension `r (2n - r) - 2` of the traceless slice
`D_2 = {X : tr(X^2) = 2, tr X = 0}` of Corollary II.2 of the fixed edition. -/
public def tracelessDiffSetDim (n r : ℕ) : ℕ := boundedRankDim n r - 2

/-- The threshold `4 r (n - r)` of Proposition III.1 of the fixed edition, i.e. the
dimension of the rank-`2r` difference set `P_{2r}^n`. -/
public def frameThreshold (n r : ℕ) : ℕ := 4 * r * (n - r)

/-- The dimension-counting criterion of Section III of the fixed edition: once more
independent equations than `dim D` are imposed, the non-injective measurement schemes
form a set of measure zero. -/
public def injectivityCriterion (equations dimD : ℕ) : Prop := dimD < equations

/-- The counting criterion `dim D < k (m - 1)` for `k` POVMs with `m` outcomes each, as
used in Section III of the fixed edition (each POVM contributes only `m - 1` independent
equations because its effects sum to the identity). -/
public def povmInjectivityCriterion (k outcomes dimD : ℕ) : Prop :=
  dimD < k * (outcomes - 1)

/-- Lemma II.1, dimension of the unitary quotient: the orbit count
`n^2 - (n - r)^2 - r = r (2n - r) - r`, the dimension of `U(n)/(U(n - r) × U(1)^r)`.
Stated for integer parameters. -/
public theorem quotient_dim_identity (n r : ℤ) :
    n ^ 2 - (n - r) ^ 2 - r = r * (2 * n - r) - r := by
  ring

/-- Lemma II.1, degenerate case `r = 0`: the set `P_0^n = {0}` has dimension `0`. -/
public theorem boundedRankDim_zero (n : ℕ) : boundedRankDim n 0 = 0 := by
  simp [boundedRankDim]

/-- Lemma II.1 with `r = 1`: the set `P_1^n` of rank-one hermitian matrices has real
dimension `2n - 1`, the dimension of the complex projective space `CP^(n-1)`. -/
public theorem boundedRankDim_one (n : ℕ) : boundedRankDim n 1 = 2 * n - 1 := by
  simp [boundedRankDim]

/-- Lemma II.1 with `r = n`: the full space of hermitian `n × n` matrices has real
dimension `n^2`. -/
public theorem boundedRankDim_self (n : ℕ) : boundedRankDim n n = n * n := by
  have h : 2 * n - n = n := by omega
  simp [boundedRankDim, h]

/-- Lemma II.1, auxiliary bound: for `1 ≤ r ≤ n` the dimension `r (2n - r)` is at least
`r`, which yields the decomposition `dim P_r^n = dim V_r^n + r`. -/
public theorem le_boundedRankDim {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    r ≤ boundedRankDim n r := by
  have h1 : 1 ≤ 2 * n - r := by omega
  calc r = r * 1 := (mul_one r).symm
    _ ≤ r * (2 * n - r) := Nat.mul_le_mul_left r h1
    _ = boundedRankDim n r := rfl

/-- Lemma II.1, dimension decomposition: `P_r^n` is the image of `ℝ^r × V_r^n` under the
map `(λ, P_1, …, P_r) ↦ ∑ i, λ_i P_i`, so `dim P_r^n = dim V_r^n + r`, i.e.
`(r (2n - r) - r) + r = r (2n - r)`. -/
public theorem boundedRankDim_sub_add {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    (boundedRankDim n r - r) + r = boundedRankDim n r :=
  Nat.sub_add_cancel (le_boundedRankDim hr hrn)

/-- Corollary II.2: imposing `tr(X^2) = 2` cuts the dimension of `P_r^n` down by one,
i.e. `dim D_1 + 1 = r (2n - r)`. -/
public theorem diffSetDim_add_one {n r : ℕ} (h : 1 ≤ boundedRankDim n r) :
    diffSetDim n r + 1 = boundedRankDim n r := by
  unfold diffSetDim
  exact Nat.sub_add_cancel h

/-- Corollary II.2: the traceless slice `D_2` has dimension two below `r (2n - r)`,
i.e. `dim D_2 + 2 = r (2n - r)`. -/
public theorem tracelessDiffSetDim_add_two {n r : ℕ} (h : 2 ≤ boundedRankDim n r) :
    tracelessDiffSetDim n r + 2 = boundedRankDim n r := by
  unfold tracelessDiffSetDim
  exact Nat.sub_add_cancel h

/-- Lemma II.1 and Corollary II.2: for `r ≤ n` the rank-`2r` difference set has dimension
`2r (2n - 2r) = 4r (n - r)`, hence its unit-trace slice `D` has dimension
`4r (n - r) - 1`. -/
public theorem diffSetDim_two_mul {n r : ℕ} (hrn : r ≤ n) :
    diffSetDim n (2 * r) = 4 * r * (n - r) - 1 := by
  have hsub : 2 * n - 2 * r = 2 * (n - r) := by omega
  unfold diffSetDim boundedRankDim
  rw [hsub]
  have h : 2 * r * (2 * (n - r)) = 4 * r * (n - r) := by ring
  rw [h]

/-- Corollary II.2: for `r ≤ n` the traceless representing set used for differences of two
rank-`r` states (`tr X = 0`) has dimension `4r (n - r) - 2`. -/
public theorem tracelessDiffSetDim_two_mul {n r : ℕ} (hrn : r ≤ n) :
    tracelessDiffSetDim n (2 * r) = 4 * r * (n - r) - 2 := by
  have hsub : 2 * n - 2 * r = 2 * (n - r) := by omega
  unfold tracelessDiffSetDim boundedRankDim
  rw [hsub]
  have h : 2 * r * (2 * (n - r)) = 4 * r * (n - r) := by ring
  rw [h]

/-- Corollary III.2 (phase retrieval, `r = 1`): the threshold `4r (n - r)` equals `4n - 4`. -/
public theorem frameThreshold_one (n : ℕ) : frameThreshold n 1 = 4 * (n - 1) := by
  simp [frameThreshold]

/-- Proposition III.1, dimension count: for `1 ≤ r < n` the slice `D` has dimension
`4r (n - r) - 1`, so `m ≥ 4r (n - r)` frame-vector equations satisfy the criterion
`dim D < m` of Section III of the fixed edition. -/
public theorem frame_injectivity_criterion {n r : ℕ} (hr : 1 ≤ r) (hrn : r < n) :
    injectivityCriterion (4 * r * (n - r)) (diffSetDim n (2 * r)) := by
  have hdim : diffSetDim n (2 * r) = 4 * r * (n - r) - 1 := diffSetDim_two_mul (by omega)
  have hpos : 0 < 4 * r * (n - r) := by
    rw [mul_assoc]
    have h4 : (0 : ℕ) < 4 := by norm_num
    have hr' : 0 < r := by omega
    have hn' : 0 < n - r := by omega
    exact Nat.mul_pos h4 (Nat.mul_pos hr' hn')
  unfold injectivityCriterion
  rw [hdim]
  omega

/-- The rank-`r` bound of the abstract: `k` generic von Neumann measurements satisfying
`k (n - 1) > 4r (n - r) - 2` meet the counting criterion `k (n - 1) > dim D_2`. -/
public theorem povm_injectivity_criterion {n r k : ℕ} (hrn : r ≤ n)
    (hk : 4 * r * (n - r) - 2 < k * (n - 1)) :
    povmInjectivityCriterion k n (tracelessDiffSetDim n (2 * r)) := by
  have hdim : tracelessDiffSetDim n (2 * r) = 4 * r * (n - r) - 2 :=
    tracelessDiffSetDim_two_mul hrn
  unfold povmInjectivityCriterion
  rw [hdim]
  exact hk

/-- The abstract of the fixed edition: for the full state space of an `n`-level system,
whose real dimension is `n^2 - 1`, the criterion `k (n - 1) > 2 dim` is equivalent to
`k > 2 (n + 1)`; stated as the integer dimension count. -/
public theorem state_space_criterion (n k : ℤ) (hn : 1 < n)
    (hk : 2 * (n + 1) < k) : 2 * (n ^ 2 - 1) < k * (n - 1) := by
  have hn1 : 0 < n - 1 := by linarith
  have hfac : 2 * (n ^ 2 - 1) = (2 * (n + 1)) * (n - 1) := by ring
  rw [hfac]
  exact mul_lt_mul_of_pos_right hk hn1

/-! ## Rank-one effects, POVM normalisation and projections -/

/-- The rank-one operator `|v⟩⟨w|` with entries `(rankOneMatrix v w) i j = v i * w j`
(Section II of the fixed edition). -/
public def rankOneMatrix {n : ℕ} {α : Type*} [Mul α] (v w : Fin n → α) :
    Matrix (Fin n) (Fin n) α :=
  fun i j => v i * w j

/-- A hermitian projection, `P * P = P` and `Pᴴ = P`: the effect operators of a von
Neumann measurement (Section II of the fixed edition). -/
public def IsProjection {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  P * P = P ∧ Pᴴ = P

/-- The normalised slice `D = {X : tr(X^2) = 1}` which represents the difference set
`P_{2r}^n \ {0}` in the proof of Proposition III.1 of the fixed edition. -/
public def unitTraceSqSet (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  {X | Matrix.trace (X * X) = 1}

/-- Section II: the trace of the rank-one operator `|v⟩⟨w|` in the standard basis is the
pairing `∑ i, v i * w i`. -/
public theorem rankOneMatrix_trace {n : ℕ} {α : Type*} [CommRing α]
    (v w : Fin n → α) :
    Matrix.trace (rankOneMatrix v w) = ∑ i, v i * w i := by
  simp [Matrix.trace, rankOneMatrix]

/-- Section III, additivity: the trace of a finite sum of effect operators is the sum of
their traces, the step behind the POVM normalisation `∑ i, Q i = 1`. -/
public theorem trace_sum_eq {m n : ℕ} {α : Type*} [CommRing α]
    (Q : Fin m → Matrix (Fin n) (Fin n) α) :
    Matrix.trace (∑ i, Q i) = ∑ i, Matrix.trace (Q i) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.sum_apply]
  exact Finset.sum_comm

/-- Definition II.1: for a POVM `P = (Q_1, …, Q_m)` with `∑ i, Q i = 1` the traces of the
effects add up to the dimension `n`, the trace of the identity operator. -/
public theorem trace_eq_card_of_sum_eq_one {m n : ℕ}
    (Q : Fin m → Matrix (Fin n) (Fin n) ℂ) (h : (∑ i, Q i) = 1) :
    (∑ i, Matrix.trace (Q i)) = (n : ℂ) := by
  rw [← trace_sum_eq Q, h]
  simp [Matrix.trace]

/-- Proposition II.3 (real model): if a Parseval frame of `m` vectors in `ℝ^n` is a POVM,
i.e. `∑ i, |v_i⟩⟨v_i| = 1`, then the squared norms add up to the dimension `n`. -/
public theorem parseval_trace_sum {m n : ℕ} (v : Fin m → Fin n → ℝ)
    (h : (∑ i, rankOneMatrix (v i) (v i)) = 1) :
    (∑ i, ∑ j, v i j * v i j) = (n : ℝ) := by
  have hstep : (∑ i, Matrix.trace (rankOneMatrix (v i) (v i))) = (n : ℝ) := by
    rw [← trace_sum_eq (fun i => rankOneMatrix (v i) (v i)), h]
    simp [Matrix.trace]
  rw [← hstep]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  exact (rankOneMatrix_trace (v i) (v i)).symm

/-- Section II, equation (4): `tr(|u⟩⟨u| |v⟩⟨v|) = (∑ i, u i * v i)^2`, the overlap
identity behind the phase-retrieval measurement map `|⟨v_i, x⟩|^2`. -/
public theorem trace_rankOne_mul_rankOne {n : ℕ} (u v : Fin n → ℝ) :
    Matrix.trace (rankOneMatrix u u * rankOneMatrix v v)
      = (∑ i, u i * v i) * (∑ i, u i * v i) := by
  rw [Finset.sum_mul_sum]
  simp [Matrix.trace, Matrix.mul_apply, rankOneMatrix]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  refine Finset.sum_congr rfl (fun k _ => ?_)
  ring

/-- Section II: for a projection `P` the idempotence `P * P = P` gives the low-rank
identity `tr(P^2) = tr(P)`, the rank normalisation used for effect operators. -/
public theorem trace_mul_self_of_isProjection {n : ℕ} {P : Matrix (Fin n) (Fin n) ℂ}
    (h : IsProjection P) : Matrix.trace (P * P) = Matrix.trace P := by
  rw [h.1]

/-- Section II, linearity of the trace on difference sets: `tr(A - B) = tr A - tr B`. -/
public theorem trace_sub_eq {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.trace (A - B) = Matrix.trace A - Matrix.trace B := by
  simp [Matrix.trace, Finset.sum_sub_distrib]

/-- Section II/III: two matrices with equal trace have traceless difference; this is the
constraint `tr X = 0` defining the set `D_2` of Corollary II.2 for `X = ρ - σ`. -/
public theorem trace_sub_eq_zero {n : ℕ} {P Q : Matrix (Fin n) (Fin n) ℂ} {c : ℂ}
    (hP : Matrix.trace P = c) (hQ : Matrix.trace Q = c) :
    Matrix.trace (P - Q) = 0 := by
  rw [trace_sub_eq, hP, hQ, sub_self]

/-- Section III, equation (5): the difference equations `tr(Q_i (X - Y)) = 0` are the
linear equations `tr(Q_i X) = tr(Q_i Y)` for two candidate states. -/
public theorem trace_mul_sub {n : ℕ} (Q X Y : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.trace (Q * (X - Y)) = Matrix.trace (Q * X) - Matrix.trace (Q * Y) := by
  rw [Matrix.mul_sub, trace_sub_eq]

/-- Proposition III.1: the representing set `D = {X : tr(X^2) = 1}` does not contain the
zero matrix. -/
public theorem zero_not_mem_unitTraceSqSet (n : ℕ) :
    (0 : Matrix (Fin n) (Fin n) ℂ) ∉ unitTraceSqSet n := by
  simp [unitTraceSqSet, Matrix.trace]

/-! ## The kernel criterion of Section III -/

/-- Section III, equations (5) and (6): for an additive measurement map, a trivial kernel
on the difference set is equivalent to injectivity, i.e. `R`-completeness. -/
public theorem injective_of_kernel_trivial {V W : Type*} [AddCommGroup V]
    [AddCommGroup W] (f : V →+ W) (h : ∀ x, f x = 0 → x = 0) :
    Function.Injective f := by
  intro x y hxy
  have hz : f (x - y) = 0 := by
    rw [map_sub, hxy, sub_self]
  have hzero : x - y = 0 := h (x - y) hz
  exact sub_eq_zero.mp hzero

/-- Section III, equation (5), converse: an injective additive measurement map has trivial
kernel, so the only solution of the difference equations is the zero difference. -/
public theorem kernel_trivial_of_injective {V W : Type*} [AddCommGroup V]
    [AddCommGroup W] (f : V →+ W) (hf : Function.Injective f) :
    ∀ x, f x = 0 → x = 0 := by
  intro x hx
  have h0 : f x = f 0 := by
    rw [hx, map_zero]
  exact hf h0

/-! ## Stability (Lemma IV.1) -/

/-- Lemma IV.1, perturbation estimate: if the deviation `e` of a perturbed scheme from
`h_M` is smaller than `κ/2`, then `h_{M'}` stays at distance at least `κ/2` from zero on
`D`, i.e. `κ - e > κ / 2`. -/
public theorem stable_gap {κ e : ℝ} (he : e < κ / 2) : κ / 2 < κ - e := by
  linarith

/-- Lemma IV.1, final step: with `κ = min_X ‖h_M(X)‖ > 0` and a deviation `e < κ/2`, the
perturbed measurement scheme is still bounded away from zero on `D`, `κ - e > 0`. -/
public theorem stable_gap_pos {κ e : ℝ} (hκ : 0 < κ) (he : e < κ / 2) :
    0 < κ - e := by
  linarith

end QatlibQuantumMeasurement.Papers.SemiAlgQST15
