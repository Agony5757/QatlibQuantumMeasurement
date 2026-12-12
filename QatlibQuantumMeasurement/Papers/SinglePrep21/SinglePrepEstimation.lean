module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Single-Preparation Unsupervised Quantum Estimation and Blind Hamiltonian Grid Identification

Formalization of the own mathematical theorems of Yannick Deville and Alain Deville,
*Single-preparation unsupervised quantum machine learning: concepts and applications*,
fixed edition `2101.01442v1`:

1. **Appendix B (pp. 21–22, Eqs. (B1)–(B13)) — Single-preparation pooled estimator `X = (1/L) ∑ X_ℓ`**:
   - **Scenario 1 (deterministic probabilities `p : Fin L → ℝ`, `p ℓ ∈ [0, 1]`)**:
     exact product-Bernoulli expectation `E₁[X_ℓ] = p ℓ` (Eq. B2), finite-`L` mean
     `E₁[X] = (1/L) ∑ p ℓ` (Eq. B3), asymptotic unbiasedness (Eq. B6), exact variance
     `Var₁(X) = (1/L²) ∑ p ℓ (1 - p ℓ)` (Eqs. B7–B8), universal bound `0 ≤ Var₁(X) ≤ 1/(4L)`
     (Eq. B9), asymptotic efficiency `Var₁(X) → 0` (Eq. B12), and explicit Chebyshev sample bound.
   - **Scenario 2 (stochastic i.i.d. single-copy trials `K = 1` on a probability space `(Ω, P)`)**:
     finite-`L` unbiasedness `E₂[X] = μ` (Eqs. B4–B5), exact variance `Var₂(X) = (μ - μ²)/L`
     (Eq. B10), universal bound `0 ≤ Var₂(X) ≤ 1/(4L)` (Eq. B11), asymptotic efficiency
     `Var₂(X) → 0` (Eq. B13), and Chebyshev finite-sample complexity `L ≥ 1/(4 ε² δ) ⇒ P(|X - μ| ≥ ε) ≤ δ`.

2. **Sec. IV B 1 (pp. 10–11, Eqs. (24)–(28)) — Irrational-ratio blind Hamiltonian grid uniqueness**:
   - Under ideal phase estimates Eq. (28), both grids `Ĵ_xy1` (step `ħ π / τ₁₁`) and `Ĵ_xy2`
     (step `ħ π / τ₁₂`) contain `J_xy`.
   - When `τ₁₂ / τ₁₁` is irrational, `J_xy` is the **unique** intersection point of the two grids.
   - Conversely, when `τ₁₂ / τ₁₁` is rational, infinitely many spurious intersections exist.

3. **Appendix D (pp. 24–25, Eqs. (D2)–(D7)) — Bounded-interval rational desynchronization**:
   - Choosing `τ₁₂ / τ₁₁ = (2 M + 1) / (2 M)` (Eqs. D2–D3) guarantees unique intersection on
     `|Δk₁| ≤ M` with explicit worst-case separation gap `≥ ħ π / ((2 M + 1) τ₁₁)` for `J_xy`
     (and `≥ 2 ħ π / ((2 M + 1) τ₂₁)` for `J_z` under Eqs. D4–D7).
-/

namespace QatlibQuantumMeasurement.Papers.SinglePrep21

open scoped BigOperators
open Filter MeasureTheory ProbabilityTheory Topology

/-! ### Part 1: Appendix B — Scenario 1 (Deterministic state probabilities, Eqs. (B1)–(B3), (B6)–(B9), (B12)) -/

/-- Exact product-Bernoulli weight of a length-`L` binary outcome sequence `ω : Fin L → Bool`
under deterministic success probabilities `p : Fin L → ℝ`. -/
public def bernoulliSeqProb {L : ℕ} (p : Fin L → ℝ) (ω : Fin L → Bool) : ℝ :=
  ∏ ℓ : Fin L, if ω ℓ then p ℓ else 1 - p ℓ

/-- Pooled single-preparation estimator `X(ω) = (1/L) ∑_{ℓ : Fin L} X_ℓ(ω)` (Eq. (B1)). -/
public noncomputable def pooledEst {L : ℕ} (ω : Fin L → Bool) : ℝ :=
  (∑ ℓ : Fin L, if ω ℓ then (1 : ℝ) else 0) / (L : ℝ)

/-- Exact product-Bernoulli expectation of a function `f : (Fin L → Bool) → ℝ`. -/
public def bernoulliExp {L : ℕ} (p : Fin L → ℝ) (f : (Fin L → Bool) → ℝ) : ℝ :=
  ∑ ω : Fin L → Bool, bernoulliSeqProb p ω * f ω

/-- Exact product-Bernoulli weights are nonnegative whenever `p ℓ ∈ [0, 1]`. -/
public theorem bernoulliSeqProb_nonneg {L : ℕ} {p : Fin L → ℝ}
    (hp : ∀ ℓ, 0 ≤ p ℓ ∧ p ℓ ≤ 1) (ω : Fin L → Bool) :
    0 ≤ bernoulliSeqProb p ω := by
  unfold bernoulliSeqProb
  refine Finset.prod_nonneg fun ℓ _ => ?_
  cases ω ℓ <;> simp [(hp ℓ).1, sub_nonneg.mpr (hp ℓ).2]

/-- Exact product-Bernoulli weights sum to 1 (normalization over all `2^L` sequences). -/
public theorem sum_bernoulliSeqProb {L : ℕ} (p : Fin L → ℝ) :
    ∑ ω : Fin L → Bool, bernoulliSeqProb p ω = 1 := by
  unfold bernoulliSeqProb
  rw [← Fintype.prod_sum (fun ℓ (b : Bool) => if b then p ℓ else 1 - p ℓ)]
  refine Finset.prod_eq_one fun ℓ _ => ?_
  simp

/-- **Appendix B, Eq. (B2) of `2101.01442v1`**: `E₁[X_ℓ] = p ℓ`. -/
public theorem bernoulliExp_indicator {L : ℕ} (p : Fin L → ℝ) (k : Fin L) :
    bernoulliExp p (fun ω => if ω k then (1 : ℝ) else 0) = p k := by
  unfold bernoulliExp bernoulliSeqProb
  have hfactor : ∀ ω : Fin L → Bool,
      (∏ ℓ : Fin L, if ω ℓ then p ℓ else 1 - p ℓ) * (if ω k then (1 : ℝ) else 0) =
      ∏ ℓ : Fin L, (if ℓ = k then (if ω ℓ then p ℓ else 0) else (if ω ℓ then p ℓ else 1 - p ℓ)) := by
    intro ω
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
      ← Finset.mul_prod_erase Finset.univ
        (fun ℓ => if ℓ = k then (if ω ℓ then p ℓ else 0) else (if ω ℓ then p ℓ else 1 - p ℓ))
        (Finset.mem_univ k)]
    have hrest :
        ∏ ℓ ∈ Finset.univ.erase k,
          (if ℓ = k then (if ω ℓ then p ℓ else 0) else (if ω ℓ then p ℓ else 1 - p ℓ)) =
        ∏ ℓ ∈ Finset.univ.erase k, (if ω ℓ then p ℓ else 1 - p ℓ) := by
      refine Finset.prod_congr rfl fun ℓ hℓ => ?_
      simp [Finset.ne_of_mem_erase hℓ]
    rw [hrest]
    cases ω k <;> simp [mul_comm]
  simp_rw [hfactor]
  rw [← Fintype.prod_sum (fun ℓ (b : Bool) => if ℓ = k then (if b then p ℓ else 0) else (if b then p ℓ else 1 - p ℓ))]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  have h1 : (∑ b : Bool, if k = k then (if b then p k else 0) else (if b then p k else 1 - p k)) = p k := by
    simp
  have h2 : ∏ ℓ ∈ Finset.univ.erase k,
      (∑ b : Bool, if ℓ = k then (if b then p ℓ else 0) else (if b then p ℓ else 1 - p ℓ)) = 1 := by
    refine Finset.prod_eq_one fun ℓ hℓ => ?_
    simp [Finset.ne_of_mem_erase hℓ]
  rw [h1, h2, mul_one]

/-- Pairwise product expectation `E₁[X_j X_k]` equals `p j` when `j = k` and `p j * p k` when `j ≠ k`. -/
public theorem bernoulliExp_indicator_mul {L : ℕ} (p : Fin L → ℝ) (j k : Fin L) :
    bernoulliExp p (fun ω => (if ω j then (1 : ℝ) else 0) * (if ω k then (1 : ℝ) else 0)) =
      if j = k then p j else p j * p k := by
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte]
    have heq : (fun ω : Fin L → Bool => (if ω j then (1 : ℝ) else 0) * (if ω j then (1 : ℝ) else 0)) =
        (fun ω => if ω j then (1 : ℝ) else 0) := by
      funext ω; cases ω j <;> simp
    rw [heq]
    exact bernoulliExp_indicator p j
  · simp only [hjk, ↓reduceIte]
    unfold bernoulliExp bernoulliSeqProb
    have hfactor : ∀ ω : Fin L → Bool,
        (∏ ℓ : Fin L, if ω ℓ then p ℓ else 1 - p ℓ) *
          ((if ω j then (1 : ℝ) else 0) * (if ω k then (1 : ℝ) else 0)) =
        ∏ ℓ : Fin L,
          (if ℓ = j ∨ ℓ = k then (if ω ℓ then p ℓ else 0) else (if ω ℓ then p ℓ else 1 - p ℓ)) := by
      intro ω
      have hk_mem : k ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨Ne.symm hjk, Finset.mem_univ k⟩
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
        ← Finset.mul_prod_erase (Finset.univ.erase j) _ hk_mem]
      rw [← Finset.mul_prod_erase Finset.univ
          (fun ℓ => if ℓ = j ∨ ℓ = k then (if ω ℓ then p ℓ else 0) else (if ω ℓ then p ℓ else 1 - p ℓ))
          (Finset.mem_univ j),
        ← Finset.mul_prod_erase (Finset.univ.erase j)
          (fun ℓ => if ℓ = j ∨ ℓ = k then (if ω ℓ then p ℓ else 0) else (if ω ℓ then p ℓ else 1 - p ℓ))
          hk_mem]
      have hrest :
          ∏ ℓ ∈ (Finset.univ.erase j).erase k,
            (if ℓ = j ∨ ℓ = k then (if ω ℓ then p ℓ else 0) else (if ω ℓ then p ℓ else 1 - p ℓ)) =
          ∏ ℓ ∈ (Finset.univ.erase j).erase k, (if ω ℓ then p ℓ else 1 - p ℓ) := by
        refine Finset.prod_congr rfl fun ℓ hℓ => ?_
        have hne_k : ℓ ≠ k := (Finset.mem_erase.mp hℓ).1
        have hne_j : ℓ ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hℓ).2).1
        simp [hne_j, hne_k]
      rw [hrest]
      cases ω j <;> cases ω k <;> simp
    simp_rw [hfactor]
    rw [← Fintype.prod_sum (fun ℓ (b : Bool) => if ℓ = j ∨ ℓ = k then (if b then p ℓ else 0) else (if b then p ℓ else 1 - p ℓ))]
    have hk_mem : k ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨Ne.symm hjk, Finset.mem_univ k⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase (Finset.univ.erase j) _ hk_mem]
    have hrest : ∏ ℓ ∈ (Finset.univ.erase j).erase k,
        (∑ b : Bool, if ℓ = j ∨ ℓ = k then (if b then p ℓ else 0) else (if b then p ℓ else 1 - p ℓ)) = 1 := by
      refine Finset.prod_eq_one fun ℓ hℓ => ?_
      have hne_k : ℓ ≠ k := (Finset.mem_erase.mp hℓ).1
      have hne_j : ℓ ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hℓ).2).1
      simp [hne_j, hne_k]
    rw [hrest, mul_one]
    simp

/-- **Appendix B, Eq. (B3) of `2101.01442v1`**: finite-`L` unbiasedness
`E₁[X] = (1/L) ∑_{ℓ} p ℓ`. -/
public theorem bernoulliExp_pooledEst {L : ℕ} (p : Fin L → ℝ) :
    bernoulliExp p pooledEst = (∑ ℓ : Fin L, p ℓ) / (L : ℝ) := by
  unfold bernoulliExp pooledEst
  simp_rw [mul_div_assoc', ← Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun ℓ _ => bernoulliExp_indicator p ℓ

/-- **Appendix B, Eq. (B6)**: asymptotic unbiasedness under deterministic state probabilities. -/
public theorem scenario1_asymptotic_unbiased (p : ℕ → ℝ) (pbar : ℝ)
    (hlim : Tendsto (fun L : ℕ => (∑ ℓ : Fin L, p ℓ.1) / (L : ℝ)) atTop (𝓝 pbar)) :
    Tendsto (fun L : ℕ => bernoulliExp (fun ℓ : Fin L => p ℓ.1) pooledEst) atTop (𝓝 pbar) := by
  simpa only [bernoulliExp_pooledEst] using hlim

/-- **Appendix B, Eqs. (B7)–(B8) of `2101.01442v1`**: exact variance of the pooled estimator
in Scenario 1: `Var₁(X) = (1/L²) ∑_{ℓ} (p ℓ - (p ℓ)²)`. -/
public theorem scenario1_variance_eq {L : ℕ} (hL : 0 < L) (p : Fin L → ℝ) :
    bernoulliExp p (fun ω => (pooledEst ω - (∑ ℓ : Fin L, p ℓ) / (L : ℝ)) ^ 2) =
      (∑ ℓ : Fin L, (p ℓ - p ℓ ^ 2)) / ((L : ℝ) ^ 2) := by
  have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  set μ : ℝ := (∑ ℓ : Fin L, p ℓ) / (L : ℝ)
  have hsq : bernoulliExp p (fun ω => (pooledEst ω - μ) ^ 2) =
      bernoulliExp p (fun ω => pooledEst ω ^ 2) - μ ^ 2 := by
    unfold bernoulliExp
    have hexp : ∀ ω : Fin L → Bool,
        bernoulliSeqProb p ω * (pooledEst ω - μ) ^ 2 =
        bernoulliSeqProb p ω * pooledEst ω ^ 2 -
          2 * μ * (bernoulliSeqProb p ω * pooledEst ω) +
          μ ^ 2 * bernoulliSeqProb p ω := fun ω => by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h1 : ∑ ω : Fin L → Bool, bernoulliSeqProb p ω * pooledEst ω = μ := bernoulliExp_pooledEst p
    rw [h1, sum_bernoulliSeqProb]
    ring
  rw [hsq]
  have h2nd : bernoulliExp p (fun ω => pooledEst ω ^ 2) =
      (∑ j : Fin L, ∑ k : Fin L, if j = k then p j else p j * p k) / ((L : ℝ) ^ 2) := by
    unfold bernoulliExp pooledEst
    have hexp : ∀ ω : Fin L → Bool,
        bernoulliSeqProb p ω * ((∑ ℓ : Fin L, if ω ℓ then (1 : ℝ) else 0) / (L : ℝ)) ^ 2 =
        (∑ j : Fin L, ∑ k : Fin L,
          bernoulliSeqProb p ω * ((if ω j then (1 : ℝ) else 0) * (if ω k then (1 : ℝ) else 0))) /
          ((L : ℝ) ^ 2) := by
      intro ω
      rw [div_pow, mul_div_assoc', sq, Finset.sum_mul_sum, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
    simp_rw [hexp, ← Finset.sum_div]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => bernoulliExp_indicator_mul p j k
  rw [h2nd]
  have hsplit : (∑ j : Fin L, ∑ k : Fin L, if j = k then p j else p j * p k) =
      (∑ ℓ : Fin L, (p ℓ - p ℓ ^ 2)) + (∑ ℓ : Fin L, p ℓ) ^ 2 := by
    rw [sq, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hinner : (∑ k : Fin L, if j = k then p j else p j * p k) =
        (p j - p j ^ 2) + ∑ k : Fin L, p j * p k := by
      have hterm : ∀ k : Fin L,
          (if j = k then p j else p j * p k) =
          (if j = k then p j - p j ^ 2 else 0) + p j * p k := by
        intro k
        by_cases hjk : j = k
        · subst hjk; simp [sq]
        · simp [hjk]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq]
      simp
    exact hinner
  rw [hsplit]
  dsimp only [μ]
  field_simp [hLne]
  ring

/-- **Appendix B, Eq. (B9) of `2101.01442v1`**: universal variance bound `0 ≤ Var₁(X) ≤ 1/(4L)`. -/
public theorem scenario1_variance_bounds {L : ℕ} (hL : 0 < L) {p : Fin L → ℝ}
    (hp : ∀ ℓ, 0 ≤ p ℓ ∧ p ℓ ≤ 1) :
    0 ≤ bernoulliExp p (fun ω => (pooledEst ω - (∑ ℓ : Fin L, p ℓ) / (L : ℝ)) ^ 2) ∧
    bernoulliExp p (fun ω => (pooledEst ω - (∑ ℓ : Fin L, p ℓ) / (L : ℝ)) ^ 2) ≤ 1 / (4 * (L : ℝ)) := by
  rw [scenario1_variance_eq hL p]
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  constructor
  · refine div_nonneg ?_ (sq_nonneg _)
    refine Finset.sum_nonneg fun ℓ _ => ?_
    nlinarith [(hp ℓ).1, (hp ℓ).2]
  · have hsum : ∑ ℓ : Fin L, (p ℓ - p ℓ ^ 2) ≤ (L : ℝ) * (1 / 4 : ℝ) := by
      calc ∑ ℓ : Fin L, (p ℓ - p ℓ ^ 2)
          ≤ ∑ _ℓ : Fin L, (1 / 4 : ℝ) := by
            refine Finset.sum_le_sum fun ℓ _ => ?_
            nlinarith [sq_nonneg (p ℓ - 1 / 2)]
        _ = (L : ℝ) * (1 / 4 : ℝ) := by simp
    rw [div_le_div_iff₀ (sq_pos_of_pos hLpos) (by positivity)]
    nlinarith

/-- **Appendix B, Eq. (B12) of `2101.01442v1`**: asymptotic efficiency `Var₁(X) → 0` as `L → ∞`. -/
public theorem scenario1_variance_tendsto_zero (p : ℕ → ℝ) (hp : ∀ n, 0 ≤ p n ∧ p n ≤ 1) :
    Tendsto
      (fun L : ℕ =>
        bernoulliExp (fun ℓ : Fin L => p ℓ.1)
          (fun ω => (pooledEst ω - (∑ ℓ : Fin L, p ℓ.1) / (L : ℝ)) ^ 2))
      atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_
    (show Tendsto (fun L : ℕ => (1 / 4 : ℝ) * ((L : ℝ)⁻¹)) atTop (𝓝 0) by
      simpa using tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop |>.const_mul (1 / 4 : ℝ))
  · filter_upwards [Filter.eventually_ge_atTop 1] with L hL
    exact (scenario1_variance_bounds hL (fun ℓ => hp ℓ.1)).1
  · filter_upwards [Filter.eventually_ge_atTop 1] with L hL
    have hle := (scenario1_variance_bounds hL (fun ℓ => hp ℓ.1)).2
    have heq : 1 / (4 * (L : ℝ)) = (1 / 4 : ℝ) * (L : ℝ)⁻¹ := by ring
    linarith

/-- Finite-sample Chebyshev tail bound for Scenario 1:
`P(|X - E₁[X]| ≥ ε) ≤ 1 / (4 L ε²)`, so `L ≥ 1/(4 ε² δ)` guarantees tail error `≤ δ`. -/
public theorem scenario1_chebyshev_sample_bound {L : ℕ} (hL : 0 < L) {p : Fin L → ℝ}
    (hp : ∀ ℓ, 0 ≤ p ℓ ∧ p ℓ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    (∑ ω : Fin L → Bool,
      if ε ≤ |pooledEst ω - (∑ ℓ : Fin L, p ℓ) / (L : ℝ)| then bernoulliSeqProb p ω else 0) ≤
      1 / (4 * (L : ℝ) * ε ^ 2) := by
  set μ : ℝ := (∑ ℓ : Fin L, p ℓ) / (L : ℝ)
  have hvar := (scenario1_variance_bounds hL hp).2
  have hmarkov : ε ^ 2 *
      (∑ ω : Fin L → Bool, if ε ≤ |pooledEst ω - μ| then bernoulliSeqProb p ω else 0) ≤
      bernoulliExp p (fun ω => (pooledEst ω - μ) ^ 2) := by
    unfold bernoulliExp
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ω _ => ?_
    have hw : 0 ≤ bernoulliSeqProb p ω := bernoulliSeqProb_nonneg hp ω
    by_cases h : ε ≤ |pooledEst ω - μ|
    · simp only [h, ↓reduceIte]
      have hsq : ε ^ 2 ≤ (pooledEst ω - μ) ^ 2 := by
        rw [← sq_abs (pooledEst ω - μ)]
        exact pow_le_pow_left₀ hε.le h 2
      nlinarith
    · simp only [h, ↓reduceIte, mul_zero]
      exact mul_nonneg hw (sq_nonneg _)
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  have h1 : (∑ ω : Fin L → Bool, if ε ≤ |pooledEst ω - μ| then bernoulliSeqProb p ω else 0) ≤
      (1 / (4 * (L : ℝ))) / ε ^ 2 := by
    rw [le_div_iff₀ hε2]
    linarith
  have heq : (1 / (4 * (L : ℝ))) / ε ^ 2 = 1 / (4 * (L : ℝ) * ε ^ 2) := by ring
  linarith

/-! ### Part 2: Appendix B — Scenario 2 (Stochastic i.i.d. single-copy trials, Eqs. (B4)–(B5), (B10)–(B11), (B13)) -/

section ScenarioTwo

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- **Appendix B, Eqs. (B4)–(B5) of `2101.01442v1`**: for stochastic single-copy binary trials
`X_ℓ : Ω → ℝ` with identical expectation `E[X_ℓ] = μ` (`= E[P(A_k)]`), the pooled estimator
`X = (1/L) ∑ X_ℓ` is unbiased for every finite `L > 0`. -/
public theorem scenario2_unbiased {L : ℕ} (hL : 0 < L) (X : Fin L → Ω → ℝ) (μ : ℝ)
    (hint : ∀ ℓ, Integrable (X ℓ) P) (hmean : ∀ ℓ, ∫ ω, X ℓ ω ∂P = μ) :
    ∫ ω, (∑ ℓ : Fin L, X ℓ ω) / (L : ℝ) ∂P = μ := by
  have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  simp_rw [div_eq_mul_inv, mul_comm _ ((L : ℝ)⁻¹)]
  rw [integral_const_mul, integral_finsetSum _ (fun ℓ _ => hint ℓ)]
  simp only [hmean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hLne]

/-- **Appendix B, Eq. (B10) of `2101.01442v1`**: for pairwise uncorrelated (e.g. independent)
`{0, 1}`-valued random variables `X_ℓ` with `E[X_ℓ] = μ`, the exact variance of the pooled
estimator is `Var₂(X) = (μ - μ²) / L`. -/
public theorem scenario2_variance_eq {L : ℕ} (hL : 0 < L) (X : Fin L → Ω → ℝ) (μ : ℝ)
    (h01 : ∀ ℓ ω, X ℓ ω = 0 ∨ X ℓ ω = 1)
    (hint : ∀ ℓ, Integrable (X ℓ) P)
    (hint2 : ∀ j k, Integrable (fun ω => X j ω * X k ω) P)
    (hmean : ∀ ℓ, ∫ ω, X ℓ ω ∂P = μ)
    (huncorr : ∀ j k, j ≠ k → ∫ ω, X j ω * X k ω ∂P = μ * μ) :
    ∫ ω, ((∑ ℓ : Fin L, X ℓ ω) / (L : ℝ) - μ) ^ 2 ∂P = (μ - μ ^ 2) / (L : ℝ) := by
  have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  have hXsq : ∀ ℓ ω, X ℓ ω * X ℓ ω = X ℓ ω := fun ℓ ω => by
    rcases h01 ℓ ω with h | h <;> simp [h]
  have hint_sum : Integrable (fun ω => ∑ ℓ : Fin L, X ℓ ω) P :=
    integrable_finsetSum _ fun ℓ _ => hint ℓ
  have hint_sum_sq : Integrable (fun ω => (∑ ℓ : Fin L, X ℓ ω) ^ 2) P := by
    have heq : (fun ω => (∑ ℓ : Fin L, X ℓ ω) ^ 2) =
        fun ω => ∑ j : Fin L, ∑ k : Fin L, X j ω * X k ω := by
      funext ω; rw [sq, Finset.sum_mul_sum]
    rw [heq]
    exact integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hint2 j k
  have hI2 : ∫ ω, (∑ ℓ : Fin L, X ℓ ω) ^ 2 ∂P = (L : ℝ) * μ + (L : ℝ) * ((L : ℝ) - 1) * μ ^ 2 := by
    have heq : (fun ω => (∑ ℓ : Fin L, X ℓ ω) ^ 2) =
        fun ω => ∑ j : Fin L, ∑ k : Fin L, X j ω * X k ω := by
      funext ω; rw [sq, Finset.sum_mul_sum]
    rw [heq, integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun k _ => hint2 j k))]
    have hinner : ∀ j : Fin L,
        (∫ ω, ∑ k : Fin L, X j ω * X k ω ∂P) = μ + ((L : ℝ) - 1) * μ ^ 2 := by
      intro j
      rw [integral_finsetSum _ (fun k _ => hint2 j k)]
      have hterm : ∀ k : Fin L,
          (∫ ω, X j ω * X k ω ∂P) = if k = j then μ else μ ^ 2 := by
        intro k
        by_cases hkj : k = j
        · subst hkj
          simp only [↓reduceIte, hXsq, hmean]
        · simp only [hkj, ↓reduceIte, sq]
          exact huncorr j k (Ne.symm hkj)
      simp_rw [hterm]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      simp only [↓reduceIte]
      have herase : ∑ k ∈ Finset.univ.erase j, (if k = j then μ else μ ^ 2) = ((L : ℝ) - 1) * μ ^ 2 := by
        have hcongr : ∑ k ∈ Finset.univ.erase j, (if k = j then μ else μ ^ 2) =
            ∑ _k ∈ Finset.univ.erase j, μ ^ 2 :=
          Finset.sum_congr rfl fun k hk => by simp [Finset.ne_of_mem_erase hk]
        rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have h1 : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hL
        rw [h1]
      rw [herase]
    simp_rw [hinner]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hexpand : (fun ω => ((∑ ℓ : Fin L, X ℓ ω) / (L : ℝ) - μ) ^ 2) =
      fun ω => (((L : ℝ) ^ 2)⁻¹ * (∑ ℓ : Fin L, X ℓ ω) ^ 2 -
        (2 * μ / (L : ℝ)) * (∑ ℓ : Fin L, X ℓ ω)) + μ ^ 2 := by
    funext ω; field_simp [hLne]; ring
  have hint_a : Integrable (fun ω => ((L : ℝ) ^ 2)⁻¹ * (∑ ℓ : Fin L, X ℓ ω) ^ 2) P :=
    hint_sum_sq.const_mul _
  have hint_b : Integrable (fun ω => (2 * μ / (L : ℝ)) * (∑ ℓ : Fin L, X ℓ ω)) P :=
    hint_sum.const_mul _
  have hint_ab : Integrable (fun ω => ((L : ℝ) ^ 2)⁻¹ * (∑ ℓ : Fin L, X ℓ ω) ^ 2 -
      (2 * μ / (L : ℝ)) * (∑ ℓ : Fin L, X ℓ ω)) P := hint_a.sub hint_b
  rw [hexpand, integral_add hint_ab (integrable_const _),
    integral_sub hint_a hint_b, integral_const_mul, integral_const_mul, integral_const,
    probReal_univ, one_smul, integral_finsetSum _ (fun ℓ _ => hint ℓ)]
  simp only [hmean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hI2]
  field_simp [hLne]
  ring

/-- **Appendix B, Eq. (B11) of `2101.01442v1`**: universal variance bound `0 ≤ Var₂(X) ≤ 1/(4L)`. -/
public theorem scenario2_variance_bounds {L : ℕ} (hL : 0 < L) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    0 ≤ (μ - μ ^ 2) / (L : ℝ) ∧ (μ - μ ^ 2) / (L : ℝ) ≤ 1 / (4 * (L : ℝ)) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  constructor
  · exact div_nonneg (by nlinarith) hLpos.le
  · rw [div_le_div_iff₀ hLpos (by positivity)]
    nlinarith [sq_nonneg (μ - 1 / 2)]

/-- **Appendix B, Eq. (B13) of `2101.01442v1`**: asymptotic efficiency `Var₂(X) → 0` as `L → ∞`. -/
public theorem scenario2_variance_tendsto_zero {μ : ℝ} :
    Tendsto (fun L : ℕ => (μ - μ ^ 2) / (L : ℝ)) atTop (𝓝 0) := by
  have h := tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop |>.const_mul (μ - μ ^ 2)
  simpa [div_eq_mul_inv] using h

end ScenarioTwo

/-! ### Part 3: Sec. IV B 1 (pp. 10–11, Eqs. (24)–(28)) — Irrational-ratio blind grid uniqueness -/

/-- The `J_xy` candidate grid Eq. (24)/(26):
`Ĵ_xy(Δk) = J_xy + (ħ / τ) (ΔE_err + Δk · π)`. -/
public noncomputable def jxyGrid (Jxy ħ τ ΔE_err : ℝ) (Δk : ℤ) : ℝ :=
  Jxy + (ħ / τ) * (ΔE_err + (Δk : ℝ) * Real.pi)

/-- **Sec. IV B 1, Eqs. (24)–(28) of `2101.01442v1` (pp. 10–11) — Irrational-ratio uniqueness**:
under the ideal phase-estimation condition Eq. (28) (`ΔE_err = 0`), if `ħ > 0`, `τ₁₁ > 0`,
`τ₁₂ > 0`, and `τ₁₂ / τ₁₁` is irrational, then `J_xy` is the **unique** value shared by the two
grids `jxyGrid Jxy ħ τ₁₁ 0` and `jxyGrid Jxy ħ τ₁₂ 0`. -/
public theorem jxy_irrational_grid_unique {Jxy ħ τ₁₁ τ₁₂ : ℝ}
    (hħ : 0 < ħ) (hτ₁₁ : 0 < τ₁₁) (hτ₁₂ : 0 < τ₁₂)
    (hirr : Irrational (τ₁₂ / τ₁₁)) (Δk₁ Δk₂ : ℤ) :
    jxyGrid Jxy ħ τ₁₁ 0 Δk₁ = jxyGrid Jxy ħ τ₁₂ 0 Δk₂ ↔ Δk₁ = 0 ∧ Δk₂ = 0 := by
  constructor
  · intro heq
    unfold jxyGrid at heq
    have hsub : (ħ / τ₁₁) * ((Δk₁ : ℝ) * Real.pi) = (ħ / τ₁₂) * ((Δk₂ : ℝ) * Real.pi) := by
      linarith
    have hħpi : ħ * Real.pi ≠ 0 := mul_ne_zero hħ.ne' Real.pi_pos.ne'
    have hdiv : (Δk₁ : ℝ) / τ₁₁ = (Δk₂ : ℝ) / τ₁₂ := by
      have h1 : (ħ * Real.pi) * ((Δk₁ : ℝ) / τ₁₁) = (ħ * Real.pi) * ((Δk₂ : ℝ) / τ₁₂) := by
        linear_combination hsub
      exact mul_left_cancel₀ hħpi h1
    by_cases hk1 : Δk₁ = 0
    · subst hk1
      simp only [Int.cast_zero, zero_div] at hdiv
      have hk2R : (Δk₂ : ℝ) = 0 := (div_eq_zero_iff.mp hdiv.symm).resolve_right hτ₁₂.ne'
      exact ⟨rfl, by exact_mod_cast hk2R⟩
    · exfalso
      have hk1R : (Δk₁ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk1
      have hrat : τ₁₂ / τ₁₁ = ((Δk₂ : ℚ) / (Δk₁ : ℚ) : ℚ) := by
        push_cast
        field_simp [hτ₁₁.ne', hτ₁₂.ne', hk1R] at hdiv ⊢
        linarith
      exact hirr ⟨(Δk₂ : ℚ) / (Δk₁ : ℚ), hrat.symm⟩
  · rintro ⟨rfl, rfl⟩
    simp [jxyGrid]

/-- **Necessity of irrationality (p. 11)**: if `τ₁₂ / τ₁₁ = (a : ℝ) / (b : ℝ)` is rational
with `a, b ∈ ℤ` and `b ≠ 0`, then every integer multiple `(m * b, m * a)` produces a common point
of both grids (spurious coincidences for every `m ≠ 0`). -/
public theorem jxy_rational_grid_nonunique {Jxy ħ τ₁₁ τ₁₂ : ℝ}
    (hτ₁₁ : τ₁₁ ≠ 0) (hτ₁₂ : τ₁₂ ≠ 0) {a b : ℤ} (hb : b ≠ 0)
    (hrat : τ₁₂ / τ₁₁ = (a : ℝ) / (b : ℝ)) (m : ℤ) :
    jxyGrid Jxy ħ τ₁₁ 0 (m * b) = jxyGrid Jxy ħ τ₁₂ 0 (m * a) := by
  unfold jxyGrid
  have hbR : (b : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb
  have hcross : τ₁₂ * (b : ℝ) = (a : ℝ) * τ₁₁ := by
    have := hrat
    field_simp [hτ₁₁, hbR] at this
    linarith
  push_cast
  field_simp [hτ₁₁, hτ₁₂]
  linear_combination ħ * Real.pi * (m : ℝ) * hcross

/-! ### Part 4: Appendix D (pp. 24–25, Eqs. (D2)–(D7)) — Bounded-interval rational desynchronization -/

/-- **Appendix D, Eqs. (D2)–(D3) of `2101.01442v1` (p. 24) — Bounded-interval uniqueness and
worst-case separation gap for `J_xy`**: setting `τ₁₂ / τ₁₁ = (2 M + 1) / (2 M)` (where
`M = k_max - k_min ≥ 1`) guarantees that for any `(Δk₁, Δk₂) ≠ (0, 0)` with `|Δk₁| ≤ M`,
the two grids remain separated by at least `ħ π / ((2 M + 1) τ₁₁)`. -/
public theorem jxy_bounded_desync_gap {Jxy ħ τ₁₁ τ₁₂ : ℝ} {M : ℕ} (hM : 1 ≤ M)
    (hħ : 0 < ħ) (hτ₁₁ : 0 < τ₁₁)
    (hratio : τ₁₂ = ((2 * M + 1 : ℕ) : ℝ) / ((2 * M : ℕ) : ℝ) * τ₁₁)
    {Δk₁ Δk₂ : ℤ} (hbd : |Δk₁| ≤ (M : ℤ)) (hne : Δk₁ ≠ 0 ∨ Δk₂ ≠ 0) :
    ħ * Real.pi / (((2 * M + 1 : ℕ) : ℝ) * τ₁₁) ≤
      |jxyGrid Jxy ħ τ₁₁ 0 Δk₁ - jxyGrid Jxy ħ τ₁₂ 0 Δk₂| := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have h2M1_pos : (0 : ℝ) < ((2 * M + 1 : ℕ) : ℝ) := by positivity
  have h2M_pos : (0 : ℝ) < ((2 * M : ℕ) : ℝ) := by positivity
  have hτ₁₂_ne : τ₁₂ ≠ 0 := by rw [hratio]; positivity
  set z : ℤ := (2 * (M : ℤ) + 1) * Δk₁ - 2 * (M : ℤ) * Δk₂
  have hz_ne : z ≠ 0 := by
    intro hz0
    have heq : (2 * (M : ℤ) + 1) * Δk₁ = 2 * (M : ℤ) * Δk₂ := sub_eq_zero.mp hz0
    have hdvd : (2 * (M : ℤ)) ∣ Δk₁ := by
      have h1 : (2 * (M : ℤ)) ∣ (2 * (M : ℤ) + 1) * Δk₁ := ⟨Δk₂, heq⟩
      have h2 : (2 * (M : ℤ)) ∣ (2 * (M : ℤ)) * Δk₁ := dvd_mul_right _ _
      have hsub := dvd_sub h1 h2
      simpa [add_mul, one_mul] using hsub
    rcases hdvd with ⟨q, hq⟩
    have hq0 : q = 0 := by
      by_contra hqne
      have habsq : 1 ≤ |q| := Int.one_le_abs hqne
      have h1 : |Δk₁| = 2 * (M : ℤ) * |q| := by
        rw [hq, abs_mul, abs_of_pos (by omega : (0 : ℤ) < 2 * (M : ℤ))]
      nlinarith
    have hk1 : Δk₁ = 0 := by rw [hq, hq0, mul_zero]
    rw [hk1, mul_zero] at heq
    have hk2 : Δk₂ = 0 := by
      rcases mul_eq_zero.mp heq.symm with h0 | h0
      · omega
      · exact h0
    rcases hne with h | h <;> exact h (by assumption)
  have hz_abs : (1 : ℝ) ≤ |(z : ℝ)| := by
    have : (1 : ℤ) ≤ |z| := Int.one_le_abs hz_ne
    exact_mod_cast this
  have hdiff : jxyGrid Jxy ħ τ₁₁ 0 Δk₁ - jxyGrid Jxy ħ τ₁₂ 0 Δk₂ =
      (z : ℝ) * (ħ * Real.pi / (((2 * M + 1 : ℕ) : ℝ) * τ₁₁)) := by
    unfold jxyGrid
    rw [hratio]
    dsimp only [z]
    push_cast
    field_simp [hτ₁₁.ne', h2M1_pos.ne', h2M_pos.ne']
    ring
  rw [hdiff, abs_mul, abs_of_pos (by positivity : 0 < ħ * Real.pi / (((2 * M + 1 : ℕ) : ℝ) * τ₁₁))]
  nlinarith [show 0 < ħ * Real.pi / (((2 * M + 1 : ℕ) : ℝ) * τ₁₁) by positivity]

/-- The `J_z` candidate grid Eq. (D4):
`Ĵ_z(Δk) = J_z + (ħ / τ) (ΔΦ_err + 2 Δk · π) + δJ_xy`. -/
public noncomputable def jzGrid (Jz ħ τ ΔΦ_err δJxy : ℝ) (Δk : ℤ) : ℝ :=
  Jz + (ħ / τ) * (ΔΦ_err + 2 * (Δk : ℝ) * Real.pi) + δJxy

/-- **Appendix D, Eqs. (D4)–(D7) of `2101.01442v1` (p. 25)**: identical bounded-interval
desynchronization gap `≥ 2 ħ π / ((2 M + 1) τ₂₁)` for `J_z` under `τ₂₂ / τ₂₁ = (2 M + 1) / (2 M)`. -/
public theorem jz_bounded_desync_gap {Jz ħ τ₂₁ τ₂₂ : ℝ} {M : ℕ} (hM : 1 ≤ M)
    (hħ : 0 < ħ) (hτ₂₁ : 0 < τ₂₁)
    (hratio : τ₂₂ = ((2 * M + 1 : ℕ) : ℝ) / ((2 * M : ℕ) : ℝ) * τ₂₁)
    {Δk₁ Δk₂ : ℤ} (hbd : |Δk₁| ≤ (M : ℤ)) (hne : Δk₁ ≠ 0 ∨ Δk₂ ≠ 0) :
    2 * ħ * Real.pi / (((2 * M + 1 : ℕ) : ℝ) * τ₂₁) ≤
      |jzGrid Jz ħ τ₂₁ 0 0 Δk₁ - jzGrid Jz ħ τ₂₂ 0 0 Δk₂| := by
  have hgap := jxy_bounded_desync_gap (Jxy := Jz) (ħ := 2 * ħ) (τ₁₁ := τ₂₁) (τ₁₂ := τ₂₂)
    hM (by linarith) hτ₂₁ hratio hbd hne
  have heq : jzGrid Jz ħ τ₂₁ 0 0 Δk₁ - jzGrid Jz ħ τ₂₂ 0 0 Δk₂ =
      jxyGrid Jz (2 * ħ) τ₂₁ 0 Δk₁ - jxyGrid Jz (2 * ħ) τ₂₂ 0 Δk₂ := by
    unfold jzGrid jxyGrid; ring
  rw [heq]
  exact hgap

end QatlibQuantumMeasurement.Papers.SinglePrep21

end
