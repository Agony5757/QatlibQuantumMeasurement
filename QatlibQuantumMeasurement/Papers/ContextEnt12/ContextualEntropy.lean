module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Contextual entropy and reconstruction of quantum states (arXiv:1208.2046v1)

Shannon and contextual entropy nonnegativity and concavity, Gibbs/MaxEnt optimality
inequalities, and reconstruction uniqueness from compatible contexts, following
Constantin and Doering, "Contextual Entropy and Reconstruction of Quantum States".
-/

namespace QatlibQuantumMeasurement.Papers.ContextEnt12

open scoped Matrix ComplexOrder

/-- A probability distribution on a finite outcome type: nonnegative weights summing to one. -/
public def IsProb {ι : Type*} [Fintype ι] (p : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

/-- In a distribution `P_C = (p_1, ..., p_k)` every probability is at most one, the bound used
    for the range `E_rho : C -> [0, ln n]` of the contextual entropy. -/
public theorem IsProb.le_one {ι : Type*} [Fintype ι] {p : ι → ℝ} (h : IsProb p) (i : ι) :
    p i ≤ 1 := by
  have hle : p i ≤ ∑ j, p j :=
    Finset.single_le_sum (f := p) (fun j _ => h.1 j) (Finset.mem_univ i)
  linarith [h.2]

/-- Shannon entropy `H(P_C) = -sum_i p_i ln p_i`, the entropy assigned to a measurement context
    in the definition of contextual entropy `E_rho(C) = H(P_C)`. -/
public noncomputable def shannonEntropy {ι : Type*} [Fintype ι] (p : ι → ℝ) : ℝ :=
  -∑ i, p i * Real.log (p i)

/-- A single summand `x * ln x` of the Shannon entropy is nonpositive for `0 <= x <= 1`. -/
private theorem mul_log_nonpos {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x * Real.log x ≤ 0 := by
  rcases eq_or_lt_of_le hx0 with h | h
  · rw [← h]
    simp
  · exact mul_nonpos_of_nonneg_of_nonpos hx0 (Real.log_nonpos (le_of_lt h) hx1)

/-- Nonnegativity of the Shannon entropy, `0 <= H(P_C)` for every probability distribution:
    the lower bound of the contextual entropy range `E_rho : C -> [0, ln n]`. -/
public theorem shannonEntropy_nonneg {ι : Type*} [Fintype ι] {p : ι → ℝ} (h : IsProb p) :
    0 ≤ shannonEntropy p := by
  unfold shannonEntropy
  rw [neg_nonneg]
  exact Finset.sum_nonpos (fun i _ => mul_log_nonpos (h.1 i) (IsProb.le_one h i))

/-- Relative entropy `D(p||q) = sum_i p_i ln(p_i / q_i)`. -/
public noncomputable def relativeEntropy {ι : Type*} [Fintype ι] (p q : ι → ℝ) : ℝ :=
  ∑ i, p i * Real.log (p i / q i)

/-- Gibbs' inequality `0 <= D(p||q)`: the relative entropy of probability distributions is
    nonnegative when `q` has full support. -/
public theorem relativeEntropy_nonneg {ι : Type*} [Fintype ι] {p q : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i)
    (hsp : ∑ i, p i = 1) (hsq : ∑ i, q i = 1) :
    0 ≤ relativeEntropy p q := by
  unfold relativeEntropy
  have hterm : ∀ i, p i - q i ≤ p i * Real.log (p i / q i) := by
    intro i
    rcases eq_or_lt_of_le (hp i) with h | h
    · have hzero : p i * Real.log (p i / q i) = 0 := by
        rw [← h]
        simp
      rw [hzero, ← h]
      linarith [hq i]
    · have hratio : 0 < q i / p i := div_pos (hq i) h
      have hlog : Real.log (q i / p i) ≤ q i / p i - 1 := Real.log_le_sub_one_of_pos hratio
      have hlog' : Real.log (p i / q i) = -Real.log (q i / p i) := by
        rw [Real.log_div (ne_of_gt h) (ne_of_gt (hq i)),
            Real.log_div (ne_of_gt (hq i)) (ne_of_gt h)]
        ring
      have hmul : p i * Real.log (q i / p i) ≤ p i * (q i / p i - 1) :=
        mul_le_mul_of_nonneg_left hlog (le_of_lt h)
      have hqsub : p i * (q i / p i - 1) = q i - p i := by
        have hpne : p i ≠ 0 := ne_of_gt h
        field_simp
      rw [hqsub] at hmul
      rw [hlog']
      linarith
  have hsum : ∑ i, (p i - q i) ≤ ∑ i, p i * Real.log (p i / q i) :=
    Finset.sum_le_sum (fun i _ => hterm i)
  have hsum' : ∑ i, (p i - q i) = 0 := by
    rw [Finset.sum_sub_distrib, hsp, hsq]
    ring
  linarith

/-- Gibbs' inequality in entropy form: `H(p) <= -sum_i p_i ln q_i` for a full-support
    probability distribution `q` (the MaxEnt optimality inequality). -/
public theorem shannonEntropy_le_neg_sum_log {ι : Type*} [Fintype ι] {p q : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i)
    (hsp : ∑ i, p i = 1) (hsq : ∑ i, q i = 1) :
    shannonEntropy p ≤ -∑ i, p i * Real.log (q i) := by
  have hD := relativeEntropy_nonneg hp hq hsp hsq
  have hsplit : relativeEntropy p q
      = (∑ i, p i * Real.log (p i)) - (∑ i, p i * Real.log (q i)) := by
    unfold relativeEntropy
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rcases eq_or_lt_of_le (hp i) with h | h
    · rw [← h]
      simp
    · rw [Real.log_div (ne_of_gt h) (ne_of_gt (hq i))]
      ring
  unfold shannonEntropy
  linarith

/-- MaxEnt upper bound of the contextual entropy range: a distribution on `k` outcomes has
    Shannon entropy at most `ln k` (the upper end of `E_rho : C -> [0, ln n]`). -/
public theorem shannonEntropy_le_log_card {ι : Type*} [Fintype ι] [Nonempty ι]
    {p : ι → ℝ} (h : IsProb p) :
    shannonEntropy p ≤ Real.log (Fintype.card ι) := by
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hne : (Fintype.card ι : ℝ) ≠ 0 := ne_of_gt hcard
  have hcast : (Fintype.card ι : ℝ) * ((1 : ℝ) / (Fintype.card ι : ℝ)) = 1 := by
    field_simp
  have hqpos : ∀ i : ι, 0 < (1 : ℝ) / (Fintype.card ι : ℝ) :=
    fun _ => div_pos one_pos hcard
  have hqsum : ∑ _i : ι, (1 : ℝ) / (Fintype.card ι : ℝ) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact hcast
  have hlog : Real.log ((1 : ℝ) / (Fintype.card ι : ℝ)) = -Real.log (Fintype.card ι) := by
    rw [Real.log_div one_ne_zero hne, Real.log_one]
    ring
  have hg := shannonEntropy_le_neg_sum_log h.1 hqpos h.2 hqsum
  have hrhs : -∑ i : ι, p i * Real.log ((1 : ℝ) / (Fintype.card ι : ℝ))
      = Real.log (Fintype.card ι) := by
    rw [hlog, ← Finset.sum_mul, h.2]
    ring
  linarith

/-- The uniform distribution saturates the MaxEnt bound `ln k` and hence maximises the
    Shannon (contextual) entropy on `k` outcomes. -/
public theorem shannonEntropy_uniform {ι : Type*} [Fintype ι] [Nonempty ι] :
    shannonEntropy (fun _ : ι => (1 : ℝ) / (Fintype.card ι : ℝ)) =
      Real.log (Fintype.card ι) := by
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hne : (Fintype.card ι : ℝ) ≠ 0 := ne_of_gt hcard
  have hcast : (Fintype.card ι : ℝ) * ((1 : ℝ) / (Fintype.card ι : ℝ)) = 1 := by
    field_simp
  have hlog : Real.log ((1 : ℝ) / (Fintype.card ι : ℝ)) = -Real.log (Fintype.card ι) := by
    rw [Real.log_div one_ne_zero hne, Real.log_one]
    ring
  have hsum : ∑ _i : ι, (1 : ℝ) / (Fintype.card ι : ℝ)
        * Real.log ((1 : ℝ) / (Fintype.card ι : ℝ))
      = Real.log ((1 : ℝ) / (Fintype.card ι : ℝ)) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← mul_assoc, hcast, one_mul]
  unfold shannonEntropy
  change -∑ _i : ι, (1 : ℝ) / (Fintype.card ι : ℝ)
        * Real.log ((1 : ℝ) / (Fintype.card ι : ℝ)) = Real.log (Fintype.card ι)
  rw [hsum, hlog]
  ring

/-- Von Neumann entropy `S(rho) = -sum_i lam_i ln lam_i` of a state with eigenvalue vector
    `lam`. -/
public noncomputable def vonNeumannEntropy {ι : Type*} [Fintype ι] (lam : ι → ℝ) : ℝ :=
  -∑ i, lam i * Real.log (lam i)

/-- Von Neumann entropy from contextual entropy: on a context in which the state is diagonal,
    `E_rho(C_rho) = H(lam_1, ..., lam_n) = S(rho)`. -/
public theorem contextualEntropy_diagonal_eq_vonNeumann {ι : Type*} [Fintype ι] (lam : ι → ℝ) :
    vonNeumannEntropy lam = shannonEntropy lam := rfl

/-- Binary entropy `-x ln x - (1-x) ln(1-x)`, the contextual entropy of the two-outcome
    context `(P_i, 1 - P_i)` in Step 2 of the reconstruction algorithm. -/
public noncomputable def binaryEntropy (x : ℝ) : ℝ :=
  -(x * Real.log x + (1 - x) * Real.log (1 - x))

/-- Symmetry `H(x) = H(1-x)` of the binary entropy: solving `E_rho(C_i) = -x ln x
    - (1-x) ln(1-x)` in Step 2 of the reconstruction yields the two candidates `c_i` and
    `1 - c_i`. -/
public theorem binaryEntropy_symm (x : ℝ) : binaryEntropy (1 - x) = binaryEntropy x := by
  unfold binaryEntropy
  rw [show (1 : ℝ) - (1 - x) = x by ring]
  ring

/-- Nonnegativity of the binary entropy on `[0,1]`, the contextual entropy of the binary
    context `(P_i, 1 - P_i)` of Step 2. -/
public theorem binaryEntropy_nonneg {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    0 ≤ binaryEntropy x := by
  unfold binaryEntropy
  have hx : x * Real.log x ≤ 0 := mul_log_nonpos h0 h1
  have hy : (1 - x) * Real.log (1 - x) ≤ 0 := mul_log_nonpos (by linarith) (by linarith)
  linarith

/-- The binary entropy vanishes exactly for deterministic distributions, `H(x) = 0` iff
    `x = 0` or `x = 1`; this is the purity criterion `E_rho(C_rho) = 0` of the section
    'Pure states'. -/
public theorem binaryEntropy_eq_zero_iff {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    binaryEntropy x = 0 ↔ x = 0 ∨ x = 1 := by
  have hx : x * Real.log x ≤ 0 := mul_log_nonpos h0 h1
  have hy : (1 - x) * Real.log (1 - x) ≤ 0 := mul_log_nonpos (by linarith) (by linarith)
  constructor
  · intro h
    unfold binaryEntropy at h
    have hsum : x * Real.log x + (1 - x) * Real.log (1 - x) = 0 := by linarith
    have hx0 : x * Real.log x = 0 := by linarith
    rcases mul_eq_zero.mp hx0 with hxzero | hxlog
    · exact Or.inl hxzero
    · rcases eq_or_lt_of_le h0 with hxz | hxpos
      · exact Or.inl hxz.symm
      · by_cases hxone : x = 1
        · exact Or.inr hxone
        · have hxlt : x < 1 := lt_of_le_of_ne h1 hxone
          have hneg : Real.log x < 0 := Real.log_neg hxpos hxlt
          linarith
  · intro h
    unfold binaryEntropy
    rcases h with h | h
    · rw [h]
      simp
    · rw [h]
      simp

/-- The weighted sum identity behind concavity:
    `lam * sum_i p_i ln R_i + (1-lam) * sum_i q_i ln R_i = sum_i (lam p_i + (1-lam) q_i) ln R_i`
    with `R_i = lam p_i + (1-lam) q_i`. -/
private theorem weighted_log_sum {ι : Type*} [Fintype ι] (p q : ι → ℝ) (lam : ℝ) :
    lam * (∑ i, p i * Real.log (lam * p i + (1 - lam) * q i))
        + (1 - lam) * (∑ i, q i * Real.log (lam * p i + (1 - lam) * q i))
      = ∑ i, (lam * p i + (1 - lam) * q i)
          * Real.log (lam * p i + (1 - lam) * q i) := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

/-- Concavity of the Shannon entropy (hence of the contextual entropy as a function of the
    state): `H(lam p + (1-lam) q) >= lam H(p) + (1-lam) H(q)` for `lam` in `[0,1]`. -/
public theorem shannonEntropy_concave {ι : Type*} [Fintype ι] {p q : ι → ℝ} {lam : ℝ}
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hsp : ∑ i, p i = 1) (hsq : ∑ i, q i = 1)
    (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    lam * shannonEntropy p + (1 - lam) * shannonEntropy q ≤
      shannonEntropy (fun i => lam * p i + (1 - lam) * q i) := by
  have hrpos : ∀ i, 0 < lam * p i + (1 - lam) * q i := by
    intro i
    rcases eq_or_lt_of_le h0 with hz | hpos
    · rw [← hz]
      simp only [zero_mul, zero_add, sub_zero, one_mul]
      exact hq i
    · have hA : 0 < lam * p i := mul_pos hpos (hp i)
      have hB : 0 ≤ (1 - lam) * q i := mul_nonneg (sub_nonneg.mpr h1) (le_of_lt (hq i))
      linarith
  have hrsum : ∑ i, (lam * p i + (1 - lam) * q i) = 1 := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsp, hsq]
    ring
  have hgp := shannonEntropy_le_neg_sum_log (p := p)
    (q := fun i => lam * p i + (1 - lam) * q i)
    (fun i => le_of_lt (hp i)) hrpos hsp hrsum
  have hgq := shannonEntropy_le_neg_sum_log (p := q)
    (q := fun i => lam * p i + (1 - lam) * q i)
    (fun i => le_of_lt (hq i)) hrpos hsq hrsum
  have hgp' : -∑ i, p i * Real.log (p i) ≤
      -∑ i, p i * Real.log (lam * p i + (1 - lam) * q i) := by
    simpa [shannonEntropy] using hgp
  have hgq' : -∑ i, q i * Real.log (q i) ≤
      -∑ i, q i * Real.log (lam * p i + (1 - lam) * q i) := by
    simpa [shannonEntropy] using hgq
  have h1' : lam * (-∑ i, p i * Real.log (p i)) ≤
      lam * (-∑ i, p i * Real.log (lam * p i + (1 - lam) * q i)) :=
    mul_le_mul_of_nonneg_left hgp' h0
  have h2' : (1 - lam) * (-∑ i, q i * Real.log (q i)) ≤
      (1 - lam) * (-∑ i, q i * Real.log (lam * p i + (1 - lam) * q i)) :=
    mul_le_mul_of_nonneg_left hgq' (sub_nonneg.mpr h1)
  have hid := weighted_log_sum p q lam
  have hneg : lam * (-∑ i, p i * Real.log (lam * p i + (1 - lam) * q i))
        + (1 - lam) * (-∑ i, q i * Real.log (lam * p i + (1 - lam) * q i))
      = -(∑ i, (lam * p i + (1 - lam) * q i)
          * Real.log (lam * p i + (1 - lam) * q i)) := by
    rw [← hid]
    ring
  have hfinal : lam * (-∑ i, p i * Real.log (p i))
        + (1 - lam) * (-∑ i, q i * Real.log (q i))
      ≤ -(∑ i, (lam * p i + (1 - lam) * q i)
          * Real.log (lam * p i + (1 - lam) * q i)) := by
    linarith [h1', h2', hneg]
  simpa [shannonEntropy] using hfinal

/-- A state diagonal in a context `P` with spectrum `lam`, written as `rho = sum_i lam_i P_i`. -/
public def diagonalState {κ M : Type*} [Fintype κ] [AddCommMonoid M] [Module ℝ M]
    (P : κ → M) (lam : κ → ℝ) : M :=
  ∑ i, lam i • P i

/-- Reconstruction uniqueness in a maximal context: two states diagonal in the same context,
    `rho = sum_i lam_i P_i` and `sigma = sum_i mu_i P_i`, coincide when their spectra agree
    (Step 1 of the mixed-state reconstruction). -/
public theorem diagonalState_unique {κ M : Type*} [Fintype κ] [AddCommMonoid M] [Module ℝ M]
    (P : κ → M) {lam mu : κ → ℝ} (h : ∀ i, lam i = mu i) :
    diagonalState P lam = diagonalState P mu := by
  unfold diagonalState
  exact Finset.sum_congr rfl (fun i _ => by rw [h i])

/-- Step 3(a) of the reconstruction algorithm: if the top-row values `c_i` with
    `0 <= c_i <= 1/2` already sum to one, the only spectrum `lam_i` with `lam_i = c_i` or
    `lam_i = 1 - c_i` and `sum_i lam_i = 1` is `lam = c`. -/
public theorem reconstruction_top_row_unique {ι : Type*} [Fintype ι]
    {c lam : ι → ℝ}
    (_hc0 : ∀ i, 0 ≤ c i) (hc1 : ∀ i, c i ≤ 1 / 2)
    (hlam : ∀ i, lam i = c i ∨ lam i = 1 - c i)
    (hsumc : ∑ i, c i = 1) (hsumlam : ∑ i, lam i = 1) :
    lam = c := by
  funext i
  have hdiff : ∀ j, 0 ≤ lam j - c j := by
    intro j
    rcases hlam j with h | h
    · rw [h]
      simp
    · rw [h]
      linarith [hc1 j]
  have hsumdiff : ∑ j, (lam j - c j) = 0 := by
    rw [Finset.sum_sub_distrib, hsumlam, hsumc]
    ring
  have hzero : ∀ j, lam j - c j = 0 := by
    intro j
    by_contra hne
    have hpos : 0 < lam j - c j := lt_of_le_of_ne (hdiff j) (Ne.symm hne)
    have hsumpos : 0 < ∑ k, (lam k - c k) :=
      Finset.sum_pos' (fun k _ => hdiff k) ⟨j, Finset.mem_univ j, hpos⟩
    linarith
  linarith [hzero i]

/-- Compatible coarse-grained contexts determine the state: if two probability assignments
    agree on every coarse-graining `S -> sum_{i in S} p_i`, then `p = q` (uniqueness of the
    reconstruction from compatible context data). -/
public theorem reconstruction_from_coarse_graining {ι : Type*} [Fintype ι]
    {p q : ι → ℝ} (h : ∀ S : Finset ι, ∑ i ∈ S, p i = ∑ i ∈ S, q i) :
    p = q := by
  funext i
  have hi := h {i}
  simpa using hi

/-- A density matrix: Hermitian, positive semidefinite and of unit trace (the matrix
    representation rho of a quantum state). -/
public def IsDensityMatrix {n : ℕ} (ρ : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ρᴴ = ρ ∧ Matrix.PosSemidef ρ ∧ ρ.trace = 1

/-- A projection operator: idempotent and Hermitian, `P * P = P` and `P^dagger = P`. -/
public def IsProjection {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  P * P = P ∧ Pᴴ = P

/-- A measurement context `C = (P_1, ..., P_k)`: orthogonal projections summing to the
    identity, `P_i P_j = delta_ij P_i` and `sum_i P_i = 1`. -/
public def IsContext {n : ℕ} {κ : Type*} [Fintype κ]
    (P : κ → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  (∀ i, IsProjection (P i)) ∧
  (∀ i j, i ≠ j → P i * P j = 0) ∧
  (∑ i, P i) = 1

/-- Born rule: the probability of outcome `i` is `p_i = tr(rho P_i)`. -/
public def bornProb {n : ℕ} (ρ P : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  (ρ * P).trace.re

/-- Contextual entropy of a context with Born probability vector `p`, `E_rho(C) = H(P_C)`. -/
public noncomputable def contextualEntropy {κ : Type*} [Fintype κ] (p : κ → ℝ) : ℝ :=
  shannonEntropy p

/-- Definition of the contextual entropy of a state in a context:
    `E_rho(C) = H(tr(rho P_1), ..., tr(rho P_k))`. -/
public theorem contextualEntropy_born {n : ℕ} {κ : Type*} [Fintype κ]
    (ρ : Matrix (Fin n) (Fin n) ℂ) (P : κ → Matrix (Fin n) (Fin n) ℂ) :
    contextualEntropy (fun i => bornProb ρ (P i)) =
      shannonEntropy (fun i => bornProb ρ (P i)) :=
  rfl

/-- `E_rho(C) >= 0`: the lower bound of the contextual entropy range `E_rho : C -> [0, ln n]`. -/
public theorem contextualEntropy_nonneg {κ : Type*} [Fintype κ] {p : κ → ℝ}
    (h : IsProb p) : 0 ≤ contextualEntropy p := by
  unfold contextualEntropy
  exact shannonEntropy_nonneg h

/-- `E_rho(C) <= ln k` for a context with `k` outcomes: the upper bound of
    `E_rho : C -> [0, ln n]`. -/
public theorem contextualEntropy_le_log_card {κ : Type*} [Fintype κ] [Nonempty κ]
    {p : κ → ℝ} (h : IsProb p) :
    contextualEntropy p ≤ Real.log (Fintype.card κ) := by
  unfold contextualEntropy
  exact shannonEntropy_le_log_card h

/-- Concavity of the contextual entropy in the Born probability vector:
    `E(lam p + (1-lam) q) >= lam E(p) + (1-lam) E(q)` for `lam` in `[0,1]`. -/
public theorem contextualEntropy_concave {κ : Type*} [Fintype κ] {p q : κ → ℝ} {lam : ℝ}
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hsp : ∑ i, p i = 1) (hsq : ∑ i, q i = 1)
    (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    lam * contextualEntropy p + (1 - lam) * contextualEntropy q ≤
      contextualEntropy (fun i => lam * p i + (1 - lam) * q i) := by
  unfold contextualEntropy
  exact shannonEntropy_concave hp hq hsp hsq h0 h1

end QatlibQuantumMeasurement.Papers.ContextEnt12
