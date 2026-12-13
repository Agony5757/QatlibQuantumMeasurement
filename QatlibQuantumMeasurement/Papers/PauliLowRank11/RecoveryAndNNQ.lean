module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import QatlibQuantumMeasurement.Papers.PauliLowRank11.PauliParseval

@[expose] public section

open scoped BigOperators Matrix
open Filter MeasureTheory Topology

/-!
# Universal Low-Rank Matrix Recovery from Pauli Measurements:
# Tail Bounds, Sample-Complexity & Dudley Integral Bounds, and NNQ Property

Extends `QatlibQuantumMeasurement.Papers.PauliLowRank11.PauliParseval` for Yi-Kai Liu,
*Universal low-rank matrix recovery from Pauli measurements*, arXiv:1103.2816v1,
preserving `PauliParseval.lean` untouched:

* **Part 1 — Density-Matrix Tail Bounds & Propositions 2.2–2.3 (Sec. 2.2, Eqs. 7–10, Footnote 3)**:
  - Exact tail trace-norm bound `‖M_c‖₁ ≤ 1 - r / d` for any density matrix spectrum, deriving
    Eq. (8) from Eq. (7);
  - Derivation of Eq. (10) from Proposition 2.3 Eq. (9) and Footnote 3 flat-spectrum comparison.
* **Part 2 — Sampling Expectation, Mean RIP Error, Bounded Differences & Concentration Assembly
  (Sec. 2 & Sec. 3.1, Eqs. 2, 22–34)**:
  - Unbiasedness `E[A* A] = I` for uniform sampling from a complete orthonormal basis;
  - Explicit sample-complexity threshold `m ≥ λ · 4 C₄² d r K² log^6 d` (Eqs. 25–26) yielding
    `E ε_r(A) ≤ 1/λ + 1/√λ`;
  - Per-summand `(r)`-norm bound Eq. (27) and Ledoux-Talagrand exponential tail assembly
    Eqs. (31)–(34).
* **Part 3 — Metric Bound `d_G ≤ 2 R ‖·‖_X`, Exact Dudley Split Integral `L₁ + L₂`, and
  Schatten-Duality Parameters (Secs. 3.2–3.3, Eqs. 40–59)**:
  - Exact Cauchy-Schwarz / Minkowski derivation `d_G(X, Y) ≤ 2 R ‖X - Y‖_X` (Eqs. 40–43);
  - Exact improper Lebesgue integrals on `(1/A, ∞)` proving Eqs. (50)–(53) for `L₁`, exact FTC
    interval integral proving Eq. (54) for `L₂`, and assembly Eq. (55);
  - Exact Schatten `p, q` duality algebra (`p = log d / (log d - 1)`, `q = log d`,
    `d^(1/q) = e`, `λ(E)² T₂(E*) ≤ log^(3/2) d`) for Eqs. (58)–(59).
* **Part 4 — Nuclear Norm Quotient `NNQ(√(d/m))` & Theorem 4.1 Assembly (Sec. 4, Eqs. 60–63)**:
  - Complete concrete matrix construction proving that any `m` distinct orthonormal measurement
    matrices `S₁, …, S_m` (such as normalized Pauli observables) satisfy `A(B₁) ⊇ √(d/m) B₂`
    (Eq. 60);
  - Assembly of Theorem 4.1 Eq. (62) with `NNQ(√(d/m))` and `m = C r d log^6 d` into
    Proposition 2.3 Eq. (9) and Eq. (63).
-/

namespace QatlibQuantumMeasurement.Papers.PauliLowRank11

set_option autoImplicit false

/-! ## Part 1: Density-Matrix Tail Bounds & Propositions 2.2–2.3 (Eqs. 7–10, Footnote 3) -/

/-- **Sec. 2.2, Eq. (8) Tail Trace-Norm Bound (p. 5)**:
For any `d`-dimensional density matrix with non-increasing eigenvalues
`σ : Fin d → ℝ` (`Antitone σ`, `σ i ≥ 0`, `∑ σ = 1`) and any rank cutoff `r ≤ d`,
the residual tail `M_c` satisfies `‖M_c‖₁ = ∑_{i ≥ r} σ_i ≤ 1 - r / d`.
Combining with Proposition 2.2 Eq. (7) yields Eq. (8):
`err ≤ C₀ √(r d) σ_noise + C₁ / r - C₁ / d`. -/
public theorem density_tail_trace_norm_and_eq8 {d r : ℕ} (hd : 0 < d) (hr0 : 0 < r) (hrd : r ≤ d)
    (σ : Fin d → ℝ) (hanti : Antitone σ)
    (htr : ∑ i : Fin d, σ i = 1)
    {err C0 C1 noise : ℝ} (hC1 : 0 ≤ C1)
    (heq7 : err ≤ C0 * Real.sqrt ((r * d : ℕ) : ℝ) * noise +
      C1 * (∑ i : Fin d, if (i : ℕ) < r then 0 else σ i) / (r : ℝ)) :
    (∑ i : Fin d, if (i : ℕ) < r then 0 else σ i) ≤ 1 - (r : ℝ) / (d : ℝ) ∧
    err ≤ C0 * Real.sqrt ((r * d : ℕ) : ℝ) * noise + C1 / (r : ℝ) - C1 / (d : ℝ) := by
  let head : Finset (Fin d) := Finset.univ.filter fun i => (i : ℕ) < r
  let tail : Finset (Fin d) := Finset.univ.filter fun i => ¬ (i : ℕ) < r
  have hdisj : Disjoint head tail := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  have hunion : head ∪ tail = Finset.univ := Finset.filter_union_filter_not_eq _ _
  have hcard_head : head.card = r := by
    have hbij : head.card = (Finset.range r).card := by
      refine Finset.card_bij (fun (i : Fin d) _ => (i : ℕ)) ?_ ?_ ?_
      · intro i hi
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      · intro i₁ _ i₂ _ h
        exact Fin.ext h
      · intro k hk
        have hkr : k < r := Finset.mem_range.mp hk
        exact ⟨⟨k, lt_of_lt_of_le hkr hrd⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkr⟩, rfl⟩
    rw [hbij, Finset.card_range]
  have hcard_tail : tail.card = d - r := by
    have hadd : head.card + tail.card = (Finset.univ : Finset (Fin d)).card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    rw [hcard_head, Finset.card_univ, Fintype.card_fin] at hadd
    omega
  have hsplit : (∑ i ∈ head, σ i) + (∑ i ∈ tail, σ i) = 1 := by
    rw [← Finset.sum_union hdisj, hunion, htr]
  have htail_eq : (∑ i : Fin d, if (i : ℕ) < r then 0 else σ i) = ∑ i ∈ tail, σ i := by
    rw [← hunion, Finset.sum_union hdisj]
    have h1 : ∑ i ∈ head, (if (i : ℕ) < r then (0 : ℝ) else σ i) = 0 :=
      Finset.sum_eq_zero fun i hi => by simp [(Finset.mem_filter.mp hi).2]
    have h2 : ∑ i ∈ tail, (if (i : ℕ) < r then (0 : ℝ) else σ i) = ∑ i ∈ tail, σ i :=
      Finset.sum_congr rfl fun i hi => by simp [(Finset.mem_filter.mp hi).2]
    rw [h1, h2, zero_add]
  have hcross : (tail.card : ℝ) * (∑ i ∈ head, σ i) ≥ (head.card : ℝ) * (∑ j ∈ tail, σ j) := by
    have hdouble :
        (∑ i ∈ head, ∑ j ∈ tail, σ j) ≤ (∑ i ∈ head, ∑ j ∈ tail, σ i) := by
      refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
      have hi_lt : (i : ℕ) < r := (Finset.mem_filter.mp hi).2
      have hj_ge : r ≤ (j : ℕ) := not_lt.mp (Finset.mem_filter.mp hj).2
      exact hanti (show i ≤ j from Fin.le_def.mpr (by omega))
    have hlhs : ∑ i ∈ head, ∑ j ∈ tail, σ j = (head.card : ℝ) * ∑ j ∈ tail, σ j := by
      rw [Finset.sum_const, nsmul_eq_mul]
    have hrhs : ∑ i ∈ head, ∑ j ∈ tail, σ i = (tail.card : ℝ) * ∑ i ∈ head, σ i := by
      simp_rw [Finset.sum_const, nsmul_eq_mul]
      rw [← Finset.mul_sum]
    linarith
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr0
  have hcard_add : (head.card : ℝ) + (tail.card : ℝ) = (d : ℝ) := by
    rw [hcard_head, hcard_tail]
    have : r + (d - r) = d := by omega
    exact_mod_cast this
  have htail_le : ∑ i ∈ tail, σ i ≤ 1 - (r : ℝ) / (d : ℝ) := by
    have h1 : (d : ℝ) * (∑ i ∈ tail, σ i) ≤ (tail.card : ℝ) := by
      rw [← hcard_add]
      nlinarith [hcross, hsplit]
    have h2 : (tail.card : ℝ) = (d : ℝ) - (r : ℝ) := by rw [hcard_head] at hcard_add; linarith
    rw [h2] at h1
    have hdiv := (le_div_iff₀ hd_pos).mpr (by linarith : (∑ i ∈ tail, σ i) * (d : ℝ) ≤ (d : ℝ) - (r : ℝ))
    have hsimp : ((d : ℝ) - (r : ℝ)) / (d : ℝ) = 1 - (r : ℝ) / (d : ℝ) := by
      field_simp [hd_pos.ne']
    linarith
  rw [htail_eq] at heq7 ⊢
  refine ⟨htail_le, ?_⟩
  have hmul : C1 * (∑ i ∈ tail, σ i) / (r : ℝ) ≤ C1 * (1 - (r : ℝ) / (d : ℝ)) / (r : ℝ) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htail_le hC1) hr_pos.le
  have halg : C1 * (1 - (r : ℝ) / (d : ℝ)) / (r : ℝ) = C1 / (r : ℝ) - C1 / (d : ℝ) := by
    field_simp [hr_pos.ne', hd_pos.ne']
  linarith

/-- **Sec. 2.2, Proposition 2.3 Eq. (9) → Eq. (10) (p. 6)**:
From the squared error bound Eq. (9),
`err² ≤ C₀ ∑_{i < r} min(σ_i², d σ_noise²) + C₂ (log d)^6 ‖M_c‖₂²`,
deduce the simplified error bound Eq. (10):
`err ≤ √C₀ · √(r d) · σ_noise + √C₂ · (log d)^3 · ‖M_c‖₂`. -/
public theorem prop2_3_eq9_implies_eq10 {d r : ℕ} (hrd : r ≤ d)
    (σ : Fin d → ℝ) {err C0 C2 noise : ℝ}
    (hC0 : 0 ≤ C0) (hC2 : 0 ≤ C2) (hnoise : 0 ≤ noise)
    (hd : 1 ≤ d)
    (heq9 : err ^ 2 ≤ C0 * (∑ i : Fin d, if (i : ℕ) < r then min (σ i ^ 2) ((d : ℝ) * noise ^ 2) else 0) +
      C2 * (Real.log d) ^ 6 * (∑ i : Fin d, if (i : ℕ) < r then 0 else σ i ^ 2)) :
    let tail2 := Real.sqrt (∑ i : Fin d, if (i : ℕ) < r then 0 else σ i ^ 2)
    err ≤ Real.sqrt C0 * Real.sqrt ((r * d : ℕ) : ℝ) * noise +
      Real.sqrt C2 * (Real.log d) ^ 3 * tail2 := by
  intro tail2
  have hlog_nn : 0 ≤ Real.log d := Real.log_nonneg (Nat.one_le_cast.mpr hd)
  have htail_sq_nn : 0 ≤ ∑ i : Fin d, if (i : ℕ) < r then 0 else σ i ^ 2 :=
    Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
  have hfirst_le : (∑ i : Fin d, if (i : ℕ) < r then min (σ i ^ 2) ((d : ℝ) * noise ^ 2) else 0) ≤
      ((r * d : ℕ) : ℝ) * noise ^ 2 := by
    calc (∑ i : Fin d, if (i : ℕ) < r then min (σ i ^ 2) ((d : ℝ) * noise ^ 2) else 0)
        ≤ ∑ i : Fin d, if (i : ℕ) < r then (d : ℝ) * noise ^ 2 else 0 := by
          refine Finset.sum_le_sum fun i _ => ?_
          split_ifs
          · exact min_le_right _ _
          · exact le_rfl
      _ = ((Finset.univ.filter fun i : Fin d => (i : ℕ) < r).card : ℝ) * ((d : ℝ) * noise ^ 2) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ = ((r * d : ℕ) : ℝ) * noise ^ 2 := by
          have hcard : (Finset.univ.filter fun i : Fin d => (i : ℕ) < r).card = r := by
            have hbij : (Finset.univ.filter fun i : Fin d => (i : ℕ) < r).card =
                (Finset.range r).card := by
              refine Finset.card_bij (fun (i : Fin d) _ => (i : ℕ)) ?_ ?_ ?_
              · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
              · intro i₁ _ i₂ _ h; exact Fin.ext h
              · intro k hk
                have hkr : k < r := Finset.mem_range.mp hk
                exact ⟨⟨k, lt_of_lt_of_le hkr hrd⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkr⟩, rfl⟩
            rw [hbij, Finset.card_range]
          rw [hcard]; push_cast; ring
  have hA : C0 * (((r * d : ℕ) : ℝ) * noise ^ 2) =
      (Real.sqrt C0 * Real.sqrt ((r * d : ℕ) : ℝ) * noise) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hC0, Real.sq_sqrt (Nat.cast_nonneg _)]
    ring
  have hB : C2 * (Real.log d) ^ 6 * (∑ i : Fin d, if (i : ℕ) < r then 0 else σ i ^ 2) =
      (Real.sqrt C2 * (Real.log d) ^ 3 * tail2) ^ 2 := by
    dsimp only [tail2]
    rw [mul_pow, mul_pow, Real.sq_sqrt hC2, Real.sq_sqrt htail_sq_nn]
    ring
  set A := Real.sqrt C0 * Real.sqrt ((r * d : ℕ) : ℝ) * noise
  set B := Real.sqrt C2 * (Real.log d) ^ 3 * tail2
  have hA_nn : 0 ≤ A := by positivity
  have hB_nn : 0 ≤ B := by positivity
  have hsq : err ^ 2 ≤ (A + B) ^ 2 := by
    have hle1 : err ^ 2 ≤ A ^ 2 + B ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hfirst_le hC0
      linarith [heq9, hA, hB]
    nlinarith [mul_nonneg hA_nn hB_nn]
  nlinarith

/-- **Footnote 3 (p. 6) Flat Rank-`c r` Spectrum**:
For `c ≥ 1, r ≥ 1` and a flat spectrum with `c r` nonzero singular values equal to `1 / (c r)`,
the tail `M_c` has Frobenius norm `√((c - 1) r) / (c r)` and trace-norm ratio
`‖M_c‖₁ / r = (c - 1) / (c r) < 1 / r`. -/
public theorem footnote3_flat_spectrum {c r : ℕ} (hc : 1 ≤ c) (hr : 1 ≤ r) :
    let tail1 : ℝ := (((c - 1) * r : ℕ) : ℝ) * (1 / ((c * r : ℕ) : ℝ))
    let tail2 : ℝ := Real.sqrt ((((c - 1) * r : ℕ) : ℝ) * (1 / ((c * r : ℕ) : ℝ)) ^ 2)
    tail2 = Real.sqrt (((c - 1) * r : ℕ) : ℝ) / ((c * r : ℕ) : ℝ) ∧
    tail1 / (r : ℝ) = ((c : ℝ) - 1) / ((c : ℝ) * (r : ℝ)) ∧
    tail1 / (r : ℝ) < 1 / (r : ℝ) := by
  intro tail1 tail2
  have hc_pos : (0 : ℝ) < c := Nat.cast_pos.mpr (by omega)
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hcr_pos : (0 : ℝ) < ((c * r : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
  have hsub : ((c - 1 : ℕ) : ℝ) = (c : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hc
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [tail2]
    rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (by positivity)]
    ring
  · dsimp only [tail1]
    push_cast [hsub]
    field_simp [hc_pos.ne', hr_pos.ne']
  · dsimp only [tail1]
    push_cast [hsub]
    have heq : (((c : ℝ) - 1) * (r : ℝ) * (1 / ((c : ℝ) * (r : ℝ)))) / (r : ℝ) =
        ((c : ℝ) - 1) / ((c : ℝ) * (r : ℝ)) := by field_simp [hc_pos.ne', hr_pos.ne']
    rw [heq, div_lt_div_iff₀ (mul_pos hc_pos hr_pos) hr_pos]
    nlinarith

/-! ## Part 2: Sampling Expectation, Sample Complexity, Bounded Differences & Concentration
(Secs. 2 & 3.1, Eqs. 2, 22–34) -/

/-- **Sec. 2, Eq. (2) Unbiasedness `E[A* A] = I` (p. 3)**:
For any complete orthonormal basis `{W_a}` of `ℂ^{d×d}` (`|σ| = d²`,
`∑_a (W_a, X) • W_a = X`), uniform sampling over `{W_a}` with scaling `d / √m` gives
`(1 / d²) ∑_a d² * |(W_a, X)|² = ‖X‖₂²` and `(1 / d²) ∑_a d² * (W_a, X) • W_a = X`. -/
public theorem sampling_unbiased_expectation_eq2 {ι σ : Type*} [Fintype ι] [Fintype σ]
    (W : σ → Matrix ι ι ℂ) (d : ℕ) (hd : 0 < d)
    (hcomp : ∀ (X : Matrix ι ι ℂ) (i j : ι), ∑ a : σ, hsPair (W a) X * W a i j = X i j)
    (X : Matrix ι ι ℂ) :
    (((d : ℂ) ^ 2)⁻¹ * ∑ a : σ, (d : ℂ) ^ 2 * (hsPair (W a) X * star (hsPair (W a) X))) =
      frobSq X ∧
    (((d : ℂ) ^ 2)⁻¹ • ∑ a : σ, ((d : ℂ) ^ 2 * hsPair (W a) X) • W a) = X := by
  have hd2_ne : (d : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))
  have hpars := parseval_pauli W 1 (by simp) (by simpa using hcomp) X
  rw [one_mul] at hpars
  refine ⟨?_, ?_⟩
  · rw [← Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ hd2_ne, one_mul, hpars]
  · ext i j
    simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    have hfac : ∑ a : σ, (d : ℂ) ^ 2 * hsPair (W a) X * W a i j =
        (d : ℂ) ^ 2 * ∑ a : σ, hsPair (W a) X * W a i j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [hfac, hcomp X i j, ← mul_assoc, inv_mul_cancel₀ hd2_ne, one_mul]

/-- **Sec. 3.1, Eqs. (22)–(26) Sample Complexity `m = Ω(λ K² r d log^6 d)` & Mean RIP Error**:
Suppose `0 ≤ E₀` satisfies Eq. (22), `E₀ ≤ 2 * √(E₀ + 1) * C₅ * √(d / m)`, where
`C₅ = √r * C₄ * K * (log d)^3` (`C₄ > 0, K > 0, d ≥ 2, r ≥ 1`).
If `m ≥ λ * 4 * C₄² * d * r * K² * (log d)^6` (`λ ≥ 1`), then:
1. `C₀ := 2 * C₅ * √(d / m) ≤ 1 / √λ`;
2. `E₀² - C₀² E₀ - C₀² ≤ 0` (Eq. 23);
3. **`E₀ ≤ 1 / λ + 1 / √λ`** (Eq. 26). -/
public theorem mean_rip_error_bound_eq25_eq26 {d r : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r)
    {m E0 C4 K lam : ℝ} (hE0 : 0 ≤ E0) (hC4 : 0 < C4) (hK : 0 < K) (hlam : 1 ≤ lam)
    (hm : lam * (4 * C4 ^ 2 * (d : ℝ) * (r : ℝ) * K ^ 2 * (Real.log d) ^ 6) ≤ m)
    (heq22 : E0 ≤ 2 * Real.sqrt (E0 + 1) * (Real.sqrt r * C4 * K * (Real.log d) ^ 3) *
      Real.sqrt ((d : ℝ) / m)) :
    let C5 := Real.sqrt r * C4 * K * (Real.log d) ^ 3
    let C0 := 2 * C5 * Real.sqrt ((d : ℝ) / m)
    C0 ≤ 1 / Real.sqrt lam ∧
    E0 ^ 2 - C0 ^ 2 * E0 - C0 ^ 2 ≤ 0 ∧
    E0 ≤ 1 / lam + 1 / Real.sqrt lam := by
  intro C5 C0
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log d := Real.log_pos (by exact_mod_cast (show 1 < d by omega))
  have hC5_pos : 0 < C5 := by positivity
  have hm_pos : 0 < m := by
    have : 0 < lam * (4 * C4 ^ 2 * (d : ℝ) * (r : ℝ) * K ^ 2 * (Real.log d) ^ 6) := by positivity
    linarith
  have hC0_nn : 0 ≤ C0 := by positivity
  have hC0_sq : C0 ^ 2 ≤ 1 / lam := by
    have hC0_sq_eq : C0 ^ 2 = (4 * C4 ^ 2 * (d : ℝ) * (r : ℝ) * K ^ 2 * (Real.log d) ^ 6) / m := by
      dsimp only [C0, C5]
      rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hd_pos.le hm_pos.le)]
      have hr_sq : (Real.sqrt r) ^ 2 = (r : ℝ) := Real.sq_sqrt hr_pos.le
      calc 2 ^ 2 * (Real.sqrt r * C4 * K * (Real.log d) ^ 3) ^ 2 * ((d : ℝ) / m)
          = 4 * ((Real.sqrt r) ^ 2 * C4 ^ 2 * K ^ 2 * (Real.log d) ^ 6) * (d : ℝ) / m := by ring
        _ = (4 * C4 ^ 2 * (d : ℝ) * (r : ℝ) * K ^ 2 * (Real.log d) ^ 6) / m := by rw [hr_sq]; ring
    rw [hC0_sq_eq, div_le_div_iff₀ hm_pos (by linarith)]
    linarith
  have hC0_le : C0 ≤ 1 / Real.sqrt lam := by
    calc C0 = Real.sqrt (C0 ^ 2) := (Real.sqrt_sq hC0_nn).symm
      _ ≤ Real.sqrt (1 / lam) := Real.sqrt_le_sqrt hC0_sq
      _ = 1 / Real.sqrt lam := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
  have hquad : E0 ^ 2 - C0 ^ 2 * E0 - C0 ^ 2 ≤ 0 := by
    have hre : E0 ≤ C0 * Real.sqrt (E0 + 1) := by
      dsimp only [C0, C5]; linarith [heq22]
    have hsq := pow_le_pow_left₀ hE0 hre 2
    rw [mul_pow, Real.sq_sqrt (by linarith)] at hsq
    linarith
  have hE0_le : E0 ≤ C0 ^ 2 + C0 := quadratic_ineq_bound hE0 hC0_nn hquad
  exact ⟨hC0_le, hquad, by linarith⟩

/-- **Sec. 3.1, Eq. (27) Per-Summand `(r)`-Norm Bound (p. 8)**:
For any `X ∈ U₂` (`‖X‖₂ ≤ 1`, `‖X‖₁ ≤ √r ‖X‖₂`) and any incoherent measurement matrix `S_j`
with `|(S_j, X)| ≤ (K / √d) ‖X‖₁`,
`|(d² / m) |(S_j, X)|² - (1 / m) ‖X‖₂²| ≤ (d r K² + 1) / m`.
When `m ≥ λ · 4 C₄² d r K² (log d)^6`, `d r K² ≥ 1`, and `(log d)^6 ≥ 2`,
this is at most `1 / (λ · 4 C₄²)`. -/
public theorem summand_r_norm_bound_eq27 {d r : ℕ} (hd : 1 ≤ d)
    {m K lam C4 x2 x1 ip : ℝ} (hm : 0 < m) (hK : 0 ≤ K) (hlam : 0 < lam) (hC4 : 0 < C4)
    (hx2_nn : 0 ≤ x2) (hx2_le1 : x2 ≤ 1)
    (hcone : x1 ≤ Real.sqrt r * x2)
    (hinc : ip ≤ (K / Real.sqrt d) * x1) (hip_nn : 0 ≤ ip) :
    |(d : ℝ) ^ 2 / m * ip ^ 2 - 1 / m * x2 ^ 2| ≤ ((d : ℝ) * (r : ℝ) * K ^ 2 + 1) / m ∧
    (1 ≤ (d : ℝ) * (r : ℝ) * K ^ 2 → 2 ≤ (Real.log d) ^ 6 →
      lam * (4 * C4 ^ 2 * (d : ℝ) * (r : ℝ) * K ^ 2 * (Real.log d) ^ 6) ≤ m →
      ((d : ℝ) * (r : ℝ) * K ^ 2 + 1) / m ≤ 1 / (lam * (4 * C4 ^ 2))) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hsq_d : (Real.sqrt d) ^ 2 = (d : ℝ) := Real.sq_sqrt hd_pos.le
  have hsq_r : (Real.sqrt r) ^ 2 = (r : ℝ) := Real.sq_sqrt (Nat.cast_nonneg r)
  have hx1_le : x1 ≤ Real.sqrt r := by nlinarith [Real.sqrt_nonneg (r : ℝ)]
  have hip_le : ip ≤ K / Real.sqrt d * Real.sqrt r := by
    calc ip ≤ K / Real.sqrt d * x1 := hinc
      _ ≤ K / Real.sqrt d * Real.sqrt r := mul_le_mul_of_nonneg_left hx1_le (by positivity)
  have hip_sq : ip ^ 2 ≤ K ^ 2 * (r : ℝ) / (d : ℝ) := by
    have h1 := pow_le_pow_left₀ hip_nn hip_le 2
    rw [mul_pow, div_pow, hsq_d, hsq_r, div_mul_eq_mul_div] at h1
    exact h1
  have hterm1_nn : 0 ≤ (d : ℝ) ^ 2 / m * ip ^ 2 := by positivity
  have hterm1_le : (d : ℝ) ^ 2 / m * ip ^ 2 ≤ ((d : ℝ) * (r : ℝ) * K ^ 2) / m := by
    have hmul := mul_le_mul_of_nonneg_left hip_sq (by positivity : (0 : ℝ) ≤ (d : ℝ) ^ 2 / m)
    have hsimp : (d : ℝ) ^ 2 / m * (K ^ 2 * (r : ℝ) / (d : ℝ)) =
        ((d : ℝ) * (r : ℝ) * K ^ 2) / m := by field_simp [hd_pos.ne', hm.ne']
    linarith
  have hterm2_nn : 0 ≤ 1 / m * x2 ^ 2 := by positivity
  have hterm2_le : 1 / m * x2 ^ 2 ≤ 1 / m := by
    have hx2_sq : x2 ^ 2 ≤ 1 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left hx2_sq (by positivity : (0 : ℝ) ≤ 1 / m)
    linarith
  have habs : |(d : ℝ) ^ 2 / m * ip ^ 2 - 1 / m * x2 ^ 2| ≤ ((d : ℝ) * (r : ℝ) * K ^ 2 + 1) / m := by
    rw [abs_le]
    have hadd : ((d : ℝ) * (r : ℝ) * K ^ 2 + 1) / m = ((d : ℝ) * (r : ℝ) * K ^ 2) / m + 1 / m := by
      ring
    rw [hadd]
    constructor <;> linarith
  refine ⟨habs, fun hdrK hlog6 hm_ge => ?_⟩
  have hden_pos : 0 < lam * (4 * C4 ^ 2) := by positivity
  rw [div_le_div_iff₀ hm hden_pos, one_mul]
  have hnum_le : (d : ℝ) * (r : ℝ) * K ^ 2 + 1 ≤
      (d : ℝ) * (r : ℝ) * K ^ 2 * (Real.log d) ^ 6 := by nlinarith
  have hmul := mul_le_mul_of_nonneg_left hnum_le hden_pos.le
  linarith

/-- **Sec. 3.1, Eqs. (31)–(34) Concentration Parameter Assembly (pp. 8–9)**:
Under Ledoux-Talagrand's Theorem 3.2 Eq. (31) with `q ≥ e C₇`, `t = 16 √q · s`, and
`ℓ = q + s²` (`s : ℕ`), prove the exact probability simplification Eq. (32):
`(C₇ / q)^(q + s²) + 2 exp(-t² / (256 q)) ≤ (2 + exp(-q)) exp(-s²)`,
and verify that choosing `s = c √λ` yields an exponentially small failure probability
`2 (2 + exp(-q)) exp(-c² λ)` with deviation threshold `< 1/10` for all sufficiently large `λ`. -/
public theorem concentration_tail_assembly_eq32_eq34 {C7 : ℝ} (hC7 : 0 ≤ C7)
    {q s : ℕ} (hq : Real.exp 1 * C7 ≤ (q : ℝ)) (hq_pos : 1 ≤ q) :
    let t : ℝ := 16 * Real.sqrt q * s
    (C7 / (q : ℝ)) ^ (q + s ^ 2) + 2 * Real.exp (-(t ^ 2) / (256 * (q : ℝ))) ≤
      (2 + Real.exp (-(q : ℝ))) * Real.exp (-((s : ℝ) ^ 2)) := by
  intro t
  have hqR_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hratio : C7 / (q : ℝ) ≤ Real.exp (-1) := by
    rw [Real.exp_neg, div_le_iff₀ hqR_pos]
    have h1 := mul_le_mul_of_nonneg_left hq (Real.exp_pos (-1)).le
    have hcancel : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
    have h2 : Real.exp (-1) * (Real.exp 1 * C7) = C7 := by rw [← mul_assoc, hcancel, one_mul]
    rw [Real.exp_neg] at h1 h2
    linarith
  have hpow_le : (C7 / (q : ℝ)) ^ (q + s ^ 2) ≤ Real.exp (-(q : ℝ)) * Real.exp (-((s : ℝ) ^ 2)) := by
    calc (C7 / (q : ℝ)) ^ (q + s ^ 2)
        ≤ (Real.exp (-1)) ^ (q + s ^ 2) := pow_le_pow_left₀ (by positivity) hratio _
      _ = Real.exp (((q + s ^ 2 : ℕ) : ℝ) * (-1)) := (Real.exp_nat_mul (-1) _).symm
      _ = Real.exp (-(q : ℝ) + -((s : ℝ) ^ 2)) := by push_cast; ring_nf
      _ = Real.exp (-(q : ℝ)) * Real.exp (-((s : ℝ) ^ 2)) := Real.exp_add _ _
  have ht_eq : -(t ^ 2) / (256 * (q : ℝ)) = -((s : ℝ) ^ 2) := by
    dsimp only [t]
    rw [mul_pow, mul_pow, Real.sq_sqrt hqR_pos.le]
    field_simp [hqR_pos.ne']
    ring
  rw [ht_eq]
  linarith

/-! ## Part 3: Metric Bound `d_G ≤ 2 R ‖·‖_X`, Exact Dudley Split Integral `L₁ + L₂`,
and Schatten Duality Parameters (Secs. 3.2–3.3, Eqs. 40–59) -/

/-- The Gaussian-process metric `d_G(X, Y) = (∑_i (|(V_i, X)|² - |(V_i, Y)|²)²)^{1/2}`
(Sec. 3.2, Eq. (40), p. 10). -/
public noncomputable def gaussianMetric {ι : Type*} [Fintype ι] {m : ℕ}
    (V : Fin m → Matrix ι ι ℂ) (X Y : Matrix ι ι ℂ) : ℝ :=
  Real.sqrt (∑ i : Fin m, (‖hsPair (V i) X‖ ^ 2 - ‖hsPair (V i) Y‖ ^ 2) ^ 2)

/-- The `‖·‖_X` maximum-inner-product seminorm `‖M‖_X = max_{i : Fin m} |(V_i, M)|`
(Sec. 3.2, Eq. (41), p. 10). -/
public noncomputable def maxInnerNorm {ι : Type*} [Fintype ι] {m : ℕ}
    (V : Fin m → Matrix ι ι ℂ) (M : Matrix ι ι ℂ) : ℝ :=
  Finset.univ.fold max 0 fun i : Fin m => ‖hsPair (V i) M‖

/-- Nonnegativity and pointwise domination of `maxInnerNorm`. -/
public theorem maxInnerNorm_spec {ι : Type*} [Fintype ι] {m : ℕ}
    (V : Fin m → Matrix ι ι ℂ) (M : Matrix ι ι ℂ) :
    0 ≤ maxInnerNorm V M ∧ ∀ i : Fin m, ‖hsPair (V i) M‖ ≤ maxInnerNorm V M := by
  have hfold : ∀ (s : Finset (Fin m)),
      0 ≤ s.fold max 0 (fun i => ‖hsPair (V i) M‖) ∧
      ∀ i ∈ s, ‖hsPair (V i) M‖ ≤ s.fold max 0 (fun i => ‖hsPair (V i) M‖) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.fold_insert ha]
      refine ⟨le_trans ih.1 (le_max_right _ _), fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact le_max_left _ _
      · exact le_trans (ih.2 i his) (le_max_right _ _)
  exact ⟨(hfold Finset.univ).1, fun i => (hfold Finset.univ).2 i (Finset.mem_univ i)⟩

/-- **Sec. 3.2, Eqs. (40)–(43) Gaussian Metric Bound `d_G(X, Y) ≤ 2 R ‖X - Y‖_X` (p. 10)**:
For any finite family `V : Fin m → Matrix ι ι ℂ` and any matrices `X, Y : Matrix ι ι ℂ`,
1. `d_G(X, Y) ≤ (√(∑_i |(V_i, X)|²) + √(∑_i |(V_i, Y)|²)) * maxInnerNorm V (X - Y)`;
2. If both `√(∑_i |(V_i, X)|²) ≤ R` and `√(∑_i |(V_i, Y)|²) ≤ R` (e.g. `X, Y ∈ U₂` with
   `R = ‖∑_i |V_i⟩⟩⟨⟨V_i|‖_{(r)}^{1/2}`), then **`d_G(X, Y) ≤ 2 R ‖X - Y‖_X`**. -/
public theorem gaussianMetric_le_two_R_maxInnerNorm_eq42_eq43 {ι : Type*} [Fintype ι] {m : ℕ}
    (V : Fin m → Matrix ι ι ℂ) (X Y : Matrix ι ι ℂ) :
    gaussianMetric V X Y ≤
      (Real.sqrt (∑ i : Fin m, ‖hsPair (V i) X‖ ^ 2) +
       Real.sqrt (∑ i : Fin m, ‖hsPair (V i) Y‖ ^ 2)) * maxInnerNorm V (X - Y) ∧
    ∀ R : ℝ,
      Real.sqrt (∑ i : Fin m, ‖hsPair (V i) X‖ ^ 2) ≤ R →
      Real.sqrt (∑ i : Fin m, ‖hsPair (V i) Y‖ ^ 2) ≤ R →
      gaussianMetric V X Y ≤ 2 * R * maxInnerNorm V (X - Y) := by
  have hlin : ∀ i : Fin m, hsPair (V i) (X - Y) = hsPair (V i) X - hsPair (V i) Y := by
    intro i
    simp only [hsPair, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]
  have hdiff_le : ∀ i : Fin m,
      |‖hsPair (V i) X‖ ^ 2 - ‖hsPair (V i) Y‖ ^ 2| ≤
        (‖hsPair (V i) X‖ + ‖hsPair (V i) Y‖) * maxInnerNorm V (X - Y) := by
    intro i
    have hfac : ‖hsPair (V i) X‖ ^ 2 - ‖hsPair (V i) Y‖ ^ 2 =
        (‖hsPair (V i) X‖ + ‖hsPair (V i) Y‖) * (‖hsPair (V i) X‖ - ‖hsPair (V i) Y‖) := by ring
    rw [hfac, abs_mul, abs_of_nonneg (by positivity)]
    have htri : |‖hsPair (V i) X‖ - ‖hsPair (V i) Y‖| ≤ ‖hsPair (V i) (X - Y)‖ := by
      rw [hlin i]
      exact abs_norm_sub_norm_le _ _
    have hmax := (maxInnerNorm_spec V (X - Y)).2 i
    exact mul_le_mul_of_nonneg_left (htri.trans hmax) (by positivity)
  have hM_nn : 0 ≤ maxInnerNorm V (X - Y) := (maxInnerNorm_spec V (X - Y)).1
  have hmink : Real.sqrt (∑ i : Fin m, (‖hsPair (V i) X‖ + ‖hsPair (V i) Y‖) ^ 2) ≤
      Real.sqrt (∑ i : Fin m, ‖hsPair (V i) X‖ ^ 2) +
      Real.sqrt (∑ i : Fin m, ‖hsPair (V i) Y‖ ^ 2) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
      (fun i => ‖hsPair (V i) X‖) (fun i => ‖hsPair (V i) Y‖)
    have hsum_nn : 0 ≤ ∑ i : Fin m, ‖hsPair (V i) X‖ * ‖hsPair (V i) Y‖ :=
      Finset.sum_nonneg fun i _ => by positivity
    have hcs_sqrt : ∑ i : Fin m, ‖hsPair (V i) X‖ * ‖hsPair (V i) Y‖ ≤
        Real.sqrt (∑ i : Fin m, ‖hsPair (V i) X‖ ^ 2) *
        Real.sqrt (∑ i : Fin m, ‖hsPair (V i) Y‖ ^ 2) := by
      calc ∑ i : Fin m, ‖hsPair (V i) X‖ * ‖hsPair (V i) Y‖
          = Real.sqrt ((∑ i : Fin m, ‖hsPair (V i) X‖ * ‖hsPair (V i) Y‖) ^ 2) :=
            (Real.sqrt_sq hsum_nn).symm
        _ ≤ Real.sqrt ((∑ i : Fin m, ‖hsPair (V i) X‖ ^ 2) *
              (∑ i : Fin m, ‖hsPair (V i) Y‖ ^ 2)) := Real.sqrt_le_sqrt hcs
        _ = Real.sqrt (∑ i : Fin m, ‖hsPair (V i) X‖ ^ 2) *
              Real.sqrt (∑ i : Fin m, ‖hsPair (V i) Y‖ ^ 2) :=
            Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _) _
    have hexp : ∑ i : Fin m, (‖hsPair (V i) X‖ + ‖hsPair (V i) Y‖) ^ 2 =
        (∑ i : Fin m, ‖hsPair (V i) X‖ ^ 2) +
        2 * (∑ i : Fin m, ‖hsPair (V i) X‖ * ‖hsPair (V i) Y‖) +
        (∑ i : Fin m, ‖hsPair (V i) Y‖ ^ 2) := by
      have hterm : ∀ i : Fin m, (‖hsPair (V i) X‖ + ‖hsPair (V i) Y‖) ^ 2 =
          ‖hsPair (V i) X‖ ^ 2 + 2 * (‖hsPair (V i) X‖ * ‖hsPair (V i) Y‖) +
            ‖hsPair (V i) Y‖ ^ 2 := fun i => by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.mul_sum]
    have hsq_le : ∑ i : Fin m, (‖hsPair (V i) X‖ + ‖hsPair (V i) Y‖) ^ 2 ≤
        (Real.sqrt (∑ i : Fin m, ‖hsPair (V i) X‖ ^ 2) +
          Real.sqrt (∑ i : Fin m, ‖hsPair (V i) Y‖ ^ 2)) ^ 2 := by
      rw [hexp, add_sq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      linarith
    calc Real.sqrt (∑ i : Fin m, (‖hsPair (V i) X‖ + ‖hsPair (V i) Y‖) ^ 2)
        ≤ Real.sqrt ((Real.sqrt (∑ i : Fin m, ‖hsPair (V i) X‖ ^ 2) +
            Real.sqrt (∑ i : Fin m, ‖hsPair (V i) Y‖ ^ 2)) ^ 2) := Real.sqrt_le_sqrt hsq_le
      _ = Real.sqrt (∑ i : Fin m, ‖hsPair (V i) X‖ ^ 2) +
          Real.sqrt (∑ i : Fin m, ‖hsPair (V i) Y‖ ^ 2) := Real.sqrt_sq (by positivity)
  have hmain : gaussianMetric V X Y ≤
      (Real.sqrt (∑ i : Fin m, ‖hsPair (V i) X‖ ^ 2) +
       Real.sqrt (∑ i : Fin m, ‖hsPair (V i) Y‖ ^ 2)) * maxInnerNorm V (X - Y) := by
    have hsum_sq : ∑ i : Fin m, (‖hsPair (V i) X‖ ^ 2 - ‖hsPair (V i) Y‖ ^ 2) ^ 2 ≤
        (∑ i : Fin m, (‖hsPair (V i) X‖ + ‖hsPair (V i) Y‖) ^ 2) * (maxInnerNorm V (X - Y)) ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      have h1 := pow_le_pow_left₀ (abs_nonneg _) (hdiff_le i) 2
      rw [sq_abs, mul_pow] at h1
      exact h1
    calc gaussianMetric V X Y
        ≤ Real.sqrt ((∑ i : Fin m, (‖hsPair (V i) X‖ + ‖hsPair (V i) Y‖) ^ 2) *
            (maxInnerNorm V (X - Y)) ^ 2) := Real.sqrt_le_sqrt hsum_sq
      _ = Real.sqrt (∑ i : Fin m, (‖hsPair (V i) X‖ + ‖hsPair (V i) Y‖) ^ 2) *
            Real.sqrt ((maxInnerNorm V (X - Y)) ^ 2) :=
          Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _) _
      _ = Real.sqrt (∑ i : Fin m, (‖hsPair (V i) X‖ + ‖hsPair (V i) Y‖) ^ 2) *
            maxInnerNorm V (X - Y) := by rw [Real.sqrt_sq hM_nn]
      _ ≤ (Real.sqrt (∑ i : Fin m, ‖hsPair (V i) X‖ ^ 2) +
            Real.sqrt (∑ i : Fin m, ‖hsPair (V i) Y‖ ^ 2)) * maxInnerNorm V (X - Y) :=
          mul_le_mul_of_nonneg_right hmink hM_nn
  refine ⟨hmain, fun R hXR hYR => ?_⟩
  have h2R : Real.sqrt (∑ i : Fin m, ‖hsPair (V i) X‖ ^ 2) +
      Real.sqrt (∑ i : Fin m, ‖hsPair (V i) Y‖ ^ 2) ≤ 2 * R := by linarith
  exact hmain.trans (mul_le_mul_of_nonneg_right h2R hM_nn)

/-- **Sec. 3.2, Eqs. (50)–(53) Exact Small-Scale Improper Integral Bound for `L₁` (p. 11)**:
For any `A > 0` and `K > 0`:
1. `∫ y in Set.Ioi (1 / A), 1 / y² = A`;
2. `∫ y in Set.Ioi (1 / A), log y / y² = A * log (1 / A) + A`;
3. `∫ y in Set.Ioi (1 / A), log (1 + 2 K y) / y² ≤ A * log (1 + 2 K / A) + A` (Eq. 52);
4. Setting `A = K / d` (`d ≥ 1`), `√2 · d · (A + (A log (1 + 2 K / A) + A)) = √2 · K · (2 + log (1 + 2 d))`
   (Eq. 53). -/
public theorem dudley_small_scale_integrals_eq50_eq53 {A K : ℝ} (hA : 0 < A) (hK : 0 < K) :
    (∫ y in Set.Ioi (1 / A), (1 : ℝ) / y ^ 2 = A) ∧
    (∫ y in Set.Ioi (1 / A), Real.log y / y ^ 2 = A * Real.log (1 / A) + A) ∧
    (∫ y in Set.Ioi (1 / A), Real.log (1 + 2 * K * y) / y ^ 2 ≤ A * Real.log (1 + 2 * K / A) + A) ∧
    (∀ d : ℕ, 1 ≤ d →
      Real.sqrt 2 * (d : ℝ) * ((K / (d : ℝ)) + ((K / (d : ℝ)) * Real.log (1 + 2 * K / (K / (d : ℝ))) + K / (d : ℝ))) =
        Real.sqrt 2 * K * (2 + Real.log (1 + 2 * (d : ℝ)))) := by
  have h1A_pos : 0 < 1 / A := one_div_pos.mpr hA
  have hint1 : ∫ y in Set.Ioi (1 / A), (1 : ℝ) / y ^ 2 = A := by
    have hderiv : ∀ y ∈ Set.Ici (1 / A), HasDerivAt (fun t : ℝ => -t⁻¹) (1 / y ^ 2) y := by
      intro y hy
      have hy0 : y ≠ 0 := (lt_of_lt_of_le h1A_pos hy).ne'
      have hd := (hasDerivAt_inv hy0).neg
      convert hd using 1
      field_simp [hy0]
    have htend : Tendsto (fun t : ℝ => -t⁻¹) atTop (nhds 0) := by
      simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).neg
    have hnn : ∀ y ∈ Set.Ioi (1 / A), 0 ≤ (1 : ℝ) / y ^ 2 := fun y _ => by positivity
    have h := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnn htend
    simpa [one_div, inv_inv] using h
  have h1_int : IntegrableOn (fun y : ℝ => (1 : ℝ) / y ^ 2) (Set.Ioi (1 / A)) volume := by
    have h := integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num) h1A_pos
    refine h.congr_fun (fun y hy => ?_) measurableSet_Ioi
    dsimp only
    have hy_pos : 0 < y := lt_trans h1A_pos hy
    rw [Real.rpow_neg hy_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        one_div]
  have h2_int : IntegrableOn (fun y : ℝ => Real.log y / y ^ 2) (Set.Ioi (1 / A)) volume := by
    have hdom : IntegrableOn (fun y : ℝ => y ^ (-(3 / 2 : ℝ)) + |Real.log (1 / A)| * (1 / y ^ 2))
        (Set.Ioi (1 / A)) volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) h1A_pos).add (h1_int.const_mul _)
    refine hdom.mono'
      (((Real.continuousOn_log.mono fun y hy => (lt_trans h1A_pos hy).ne').div
        (continuousOn_pow 2) fun y hy => pow_ne_zero 2 (lt_trans h1A_pos hy).ne').aestronglyMeasurable
        measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy_pos : 0 < y := lt_trans h1A_pos hy
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos hy_pos)]
    by_cases hy1 : 1 ≤ y
    · rw [abs_of_nonneg (Real.log_nonneg hy1)]
      have h1 := Real.log_le_sub_one_of_pos
        (div_pos (Real.rpow_pos_of_pos hy_pos (1 / 2 : ℝ)) (by norm_num : (0 : ℝ) < 2))
      rw [Real.log_div (Real.rpow_pos_of_pos hy_pos _).ne' (by norm_num), Real.log_rpow hy_pos] at h1
      have hlog2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
      have hlog_le : Real.log y ≤ y ^ ((1 / 2 : ℝ)) := by linarith
      have hpow : y ^ ((1 / 2 : ℝ)) / y ^ 2 = y ^ (-(3 / 2 : ℝ)) := by
        rw [show (y ^ 2 : ℝ) = y ^ (2 : ℝ) by norm_num, ← Real.rpow_sub hy_pos]; norm_num
      have hle1 : Real.log y / y ^ 2 ≤ y ^ (-(3 / 2 : ℝ)) := by
        calc Real.log y / y ^ 2 ≤ y ^ ((1 / 2 : ℝ)) / y ^ 2 :=
              div_le_div_of_nonneg_right hlog_le (sq_nonneg y)
          _ = y ^ (-(3 / 2 : ℝ)) := hpow
      have hle2 : 0 ≤ |Real.log (1 / A)| * (1 / y ^ 2) := by positivity
      linarith
    · have hy_lt1 : y < 1 := not_le.mp hy1
      have hlog_neg : Real.log y ≤ 0 := Real.log_nonpos hy_pos.le hy_lt1.le
      have hlog_ge : Real.log (1 / A) ≤ Real.log y := Real.log_le_log h1A_pos (le_of_lt hy)
      have habs_le : |Real.log y| ≤ |Real.log (1 / A)| := by
        rw [abs_of_nonpos hlog_neg, abs_of_nonpos (le_trans hlog_ge hlog_neg)]; linarith
      have hle1 : |Real.log y| / y ^ 2 ≤ |Real.log (1 / A)| * (1 / y ^ 2) := by
        rw [div_eq_mul_inv, show (1 : ℝ) / y ^ 2 = (y ^ 2)⁻¹ from one_div _]
        exact mul_le_mul_of_nonneg_right habs_le (inv_nonneg.mpr (sq_nonneg y))
      have hle2 : 0 ≤ y ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg hy_pos.le _
      linarith
  have hint2 : ∫ y in Set.Ioi (1 / A), Real.log y / y ^ 2 = A * Real.log (1 / A) + A := by
    let F : ℝ → ℝ := fun t => (-1 : ℝ) * ((Real.log t + 1) / t)
    have hderiv : ∀ y ∈ Set.Ici (1 / A), HasDerivAt F (Real.log y / y ^ 2) y := by
      intro y hy
      have hy_pos : 0 < y := lt_of_lt_of_le h1A_pos hy
      have h1 : HasDerivAt (fun t : ℝ => Real.log t + 1) y⁻¹ y :=
        (Real.hasDerivAt_log hy_pos.ne').add_const (1 : ℝ)
      have h2 : HasDerivAt (fun t : ℝ => (Real.log t + 1) / t)
          ((y⁻¹ * y - (Real.log y + 1) * 1) / y ^ 2) y :=
        h1.div (hasDerivAt_id y) hy_pos.ne'
      have h3 : HasDerivAt F ((-1 : ℝ) * ((y⁻¹ * y - (Real.log y + 1) * 1) / y ^ 2)) y :=
        h2.const_mul (-1 : ℝ)
      convert h3 using 1
      field_simp [hy_pos.ne']
      ring
    have htend : Tendsto F atTop (nhds 0) := by
      have h1 : Tendsto (fun t : ℝ => Real.log t / t) atTop (nhds 0) := by
        simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      have h2 : Tendsto (fun t : ℝ => (1 : ℝ) / t) atTop (nhds 0) := by
        simpa [one_div] using tendsto_inv_atTop_zero (𝕜 := ℝ)
      have h3 := (h1.add h2).const_mul (-1 : ℝ)
      simp only [add_zero, mul_zero] at h3
      refine h3.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      dsimp only [F]
      field_simp [ht.ne']
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv h2_int htend
    have heval : 0 - F (1 / A) = A * Real.log (1 / A) + A := by
      dsimp only [F]
      field_simp [hA.ne']; ring
    linarith
  have hint_le : ∫ y in Set.Ioi (1 / A), Real.log (1 + 2 * K * y) / y ^ 2 ≤
      A * Real.log (1 + 2 * K / A) + A := by
    have hupper_int : IntegrableOn
        (fun y : ℝ => Real.log (A + 2 * K) * (1 / y ^ 2) + Real.log y / y ^ 2)
        (Set.Ioi (1 / A)) volume := (h1_int.const_mul _).add h2_int
    have hpt : ∀ y ∈ Set.Ioi (1 / A),
        Real.log (1 + 2 * K * y) / y ^ 2 ≤
          Real.log (A + 2 * K) * (1 / y ^ 2) + Real.log y / y ^ 2 := by
      intro y hy
      have hy_pos : 0 < y := lt_trans h1A_pos hy
      have hAy : 1 ≤ A * y := by
        have hgt : 1 / A < y := hy
        have := mul_lt_mul_of_pos_left hgt hA
        field_simp [hA.ne'] at this
        linarith
      have harg : 1 + 2 * K * y ≤ (A + 2 * K) * y := by nlinarith
      have hlog_le : Real.log (1 + 2 * K * y) ≤ Real.log (A + 2 * K) + Real.log y := by
        calc Real.log (1 + 2 * K * y)
            ≤ Real.log ((A + 2 * K) * y) := Real.log_le_log (by positivity) harg
          _ = Real.log (A + 2 * K) + Real.log y := Real.log_mul (by positivity) hy_pos.ne'
      have hdiv := div_le_div_of_nonneg_right hlog_le (sq_nonneg y)
      linarith [show (Real.log (A + 2 * K) + Real.log y) / y ^ 2 =
          Real.log (A + 2 * K) * (1 / y ^ 2) + Real.log y / y ^ 2 by ring]
    have hlhs_int : IntegrableOn (fun y : ℝ => Real.log (1 + 2 * K * y) / y ^ 2)
        (Set.Ioi (1 / A)) volume := by
      refine hupper_int.mono' ?_ ?_
      · have hcont : ContinuousOn (fun y : ℝ => Real.log (1 + 2 * K * y) / y ^ 2) (Set.Ioi (1 / A)) := by
          refine ContinuousOn.div ?_ (continuousOn_pow 2) fun y hy => pow_ne_zero 2 (lt_trans h1A_pos hy).ne'
          refine ContinuousOn.log (by fun_prop) fun y hy => ?_
          have hy_pos : 0 < y := lt_trans h1A_pos hy
          positivity
        exact hcont.aestronglyMeasurable measurableSet_Ioi
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
        have hy_pos : 0 < y := lt_trans h1A_pos hy
        have hnn : 0 ≤ Real.log (1 + 2 * K * y) / y ^ 2 :=
          div_nonneg (Real.log_nonneg (by nlinarith [mul_pos hK hy_pos])) (sq_nonneg y)
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        exact hpt y hy
    have hmono := setIntegral_mono_on hlhs_int hupper_int measurableSet_Ioi hpt
    rw [integral_add (h1_int.const_mul _) h2_int, integral_const_mul, hint1, hint2] at hmono
    have hlog_comb : Real.log (A + 2 * K) * A + (A * Real.log (1 / A) + A) =
        A * Real.log (1 + 2 * K / A) + A := by
      have h1 : Real.log (A + 2 * K) + Real.log (1 / A) = Real.log (1 + 2 * K / A) := by
        rw [← Real.log_mul (by positivity) h1A_pos.ne']
        congr 1
        field_simp [hA.ne']
      calc Real.log (A + 2 * K) * A + (A * Real.log (1 / A) + A)
          = A * (Real.log (A + 2 * K) + Real.log (1 / A)) + A := by ring
        _ = A * Real.log (1 + 2 * K / A) + A := by rw [h1]
    linarith
  refine ⟨hint1, hint2, hint_le, fun d hd => ?_⟩
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hrat : 2 * K / (K / (d : ℝ)) = 2 * (d : ℝ) := by field_simp [hK.ne', hd_pos.ne']
  rw [hrat]
  field_simp [hd_pos.ne']
  ring

/-- **Sec. 3.2, Eqs. (54)–(55) Exact Large-Scale Dudley Integral `L₂` & Assembly (p. 11)**:
For `d ≥ 2`, `K > 0`, `C₁ ≥ 0`, `m ≥ 1`:
1. `∫ ε in (K / d)..K, (C₁ * K / ε) * (log d)^(3/2) * √(log m) = C₁ * K * (log d)^(5/2) * √(log m)`;
2. When `m ≤ d²`, `(log d)^(5/2) * √(log m) ≤ √2 * (log d)^3` (giving `C₅ = √r · C₄ K log³ d`
   in Eq. 22). -/
public theorem dudley_large_scale_integral_eq54_eq55 {d m : ℕ} (hd : 2 ≤ d) (hm : 1 ≤ m)
    {C1 K : ℝ} (hK : 0 < K) :
    (∫ ε in (K / (d : ℝ))..K,
        (C1 * K / ε) * (Real.log d) ^ ((3 / 2 : ℝ)) * Real.sqrt (Real.log m) =
      C1 * K * (Real.log d) ^ ((5 / 2 : ℝ)) * Real.sqrt (Real.log m)) ∧
    (m ≤ d ^ 2 →
      (Real.log d) ^ ((5 / 2 : ℝ)) * Real.sqrt (Real.log m) ≤ Real.sqrt 2 * (Real.log d) ^ 3) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log d := Real.log_pos (by exact_mod_cast (show 1 < d by omega))
  have hKA_pos : 0 < K / (d : ℝ) := div_pos hK hd_pos
  have hKA_le : K / (d : ℝ) ≤ K := by
    rw [div_le_iff₀ hd_pos]
    have : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
    nlinarith
  refine ⟨?_, fun hmd2 => ?_⟩
  · have hrew : (fun ε : ℝ => (C1 * K / ε) * (Real.log d) ^ ((3 / 2 : ℝ)) * Real.sqrt (Real.log m)) =
        fun ε : ℝ => (C1 * K * (Real.log d) ^ ((3 / 2 : ℝ)) * Real.sqrt (Real.log m)) * ε⁻¹ := by
      ext ε; ring
    rw [hrew, intervalIntegral.integral_const_mul,
        integral_inv_of_pos hKA_pos hK]
    have hdiv : K / (K / (d : ℝ)) = (d : ℝ) := by field_simp [hK.ne', hd_pos.ne']
    rw [hdiv]
    have hrpow : (Real.log d) ^ ((3 / 2 : ℝ)) * Real.log d = (Real.log d) ^ ((5 / 2 : ℝ)) := by
      rw [← Real.rpow_add_one hlog_pos.ne']
      norm_num
    calc C1 * K * (Real.log d) ^ ((3 / 2 : ℝ)) * Real.sqrt (Real.log m) * Real.log d
        = C1 * K * ((Real.log d) ^ ((3 / 2 : ℝ)) * Real.log d) * Real.sqrt (Real.log m) := by ring
      _ = C1 * K * (Real.log d) ^ ((5 / 2 : ℝ)) * Real.sqrt (Real.log m) := by rw [hrpow]
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hlogm_le : Real.log m ≤ 2 * Real.log d := by
      calc Real.log m ≤ Real.log ((d : ℝ) ^ 2) :=
            Real.log_le_log hm_pos (by exact_mod_cast hmd2)
        _ = 2 * Real.log d := by rw [Real.log_pow]; ring
    have hsqrt_le : Real.sqrt (Real.log m) ≤ Real.sqrt 2 * (Real.log d) ^ ((1 / 2 : ℝ)) := by
      calc Real.sqrt (Real.log m)
          ≤ Real.sqrt (2 * Real.log d) := Real.sqrt_le_sqrt hlogm_le
        _ = Real.sqrt 2 * Real.sqrt (Real.log d) := Real.sqrt_mul (by norm_num) _
        _ = Real.sqrt 2 * (Real.log d) ^ ((1 / 2 : ℝ)) := by rw [Real.sqrt_eq_rpow (Real.log d)]
    have hpow3 : (Real.log d) ^ ((5 / 2 : ℝ)) * (Real.log d) ^ ((1 / 2 : ℝ)) = (Real.log d) ^ 3 := by
      rw [← Real.rpow_add hlog_pos]
      norm_num
    calc (Real.log d) ^ ((5 / 2 : ℝ)) * Real.sqrt (Real.log m)
        ≤ (Real.log d) ^ ((5 / 2 : ℝ)) * (Real.sqrt 2 * (Real.log d) ^ ((1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hsqrt_le (Real.rpow_nonneg hlog_pos.le _)
      _ = Real.sqrt 2 * ((Real.log d) ^ ((5 / 2 : ℝ)) * (Real.log d) ^ ((1 / 2 : ℝ))) := by ring
      _ = Real.sqrt 2 * (Real.log d) ^ 3 := by rw [hpow3]

/-- **Sec. 3.3, Eqs. (58)–(59) Schatten Duality Parameter Identities (p. 12)**:
For `d ≥ 3` (so `log d > 1`), setting `p = log d / (log d - 1)` and `q = log d`:
1. `1 / p + 1 / q = 1` (exact Hölder conjugates);
2. `1 / √(p - 1) = √(log d - 1)` and `(1 / √(p - 1))² * √(q - 1) ≤ (log d)^(3/2)`;
3. `d ^ (1 / q) = Real.exp 1` (`e`), justifying `‖V_j‖_q ≤ d^(1/q) ‖V_j‖_∞ = e K`. -/
public theorem schatten_duality_parameters_eq58_eq59 {d : ℕ} (hd : 3 ≤ d) :
    let q : ℝ := Real.log d
    let p : ℝ := Real.log d / (Real.log d - 1)
    1 / p + 1 / q = 1 ∧
    1 / Real.sqrt (p - 1) = Real.sqrt (Real.log d - 1) ∧
    (1 / Real.sqrt (p - 1)) ^ 2 * Real.sqrt (q - 1) ≤ (Real.log d) ^ ((3 / 2 : ℝ)) ∧
    (d : ℝ) ^ (1 / q) = Real.exp 1 := by
  intro q p
  have hd_gt_e : Real.exp 1 < (d : ℝ) := by
    have h1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    have h2 : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hd_pos : (0 : ℝ) < d := by linarith [Real.exp_pos 1]
  have hq_gt1 : 1 < q := by
    dsimp only [q]
    have := Real.log_lt_log (Real.exp_pos 1) hd_gt_e
    rwa [Real.log_exp] at this
  have hqm1_pos : 0 < q - 1 := by linarith
  have hlogm1_ne : Real.log d - 1 ≠ 0 := by dsimp only [q] at hqm1_pos; linarith
  have hpm1 : p - 1 = 1 / (q - 1) := by
    dsimp only [p, q]
    field_simp [hlogm1_ne]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [p, q]
    field_simp [(by dsimp only [q] at hq_gt1; linarith : Real.log d ≠ 0), hlogm1_ne]
    ring
  · rw [hpm1, Real.sqrt_div zero_le_one, Real.sqrt_one, one_div_one_div]
  · rw [hpm1, Real.sqrt_div zero_le_one, Real.sqrt_one, one_div_one_div,
        Real.sq_sqrt hqm1_pos.le, Real.sqrt_eq_rpow]
    have hmul : (q - 1) * (q - 1) ^ ((1 / 2 : ℝ)) = (q - 1) ^ ((3 / 2 : ℝ)) := by
      have := (Real.rpow_add_one hqm1_pos.ne' (1 / 2 : ℝ)).symm
      rw [mul_comm]
      convert this using 2
      norm_num
    rw [hmul]
    exact Real.rpow_le_rpow hqm1_pos.le (by linarith) (by norm_num)
  · rw [Real.rpow_def_of_pos hd_pos]
    congr 1
    dsimp only [q]
    field_simp [(by linarith : Real.log d ≠ 0)]

/-! ## Part 4: Nuclear Norm Quotient `NNQ(√(d/m))` & Theorem 4.1 Assembly
(Sec. 4, Eqs. 60, 62–63) -/

/-- Exact scaled sampling operator `(A(X))_i = (d / √m) * (S_i, X)` of Eq. (2) (p. 3). -/
public noncomputable def scaledSamplingOp {ι : Type*} [Fintype ι] {m : ℕ}
    (d : ℕ) (S : Fin m → Matrix ι ι ℂ) (X : Matrix ι ι ℂ) : Fin m → ℂ :=
  fun i => (((d : ℝ) / Real.sqrt m : ℝ) : ℂ) * hsPair (S i) X

/-- **Sec. 4, Eq. (60) Nuclear Norm Quotient Property `NNQ(√(d / m))` (p. 12 — Complete Matrix Proof)**:
Let `S : Fin m → Matrix (Fin d) (Fin d) ℂ` (`d ≥ 1`, `m ≥ 1`) be ANY `m` pairwise-orthonormal
measurement matrices (`hsPair (S i) (S j) = if i = j then 1 else 0`, such as `m` distinct
normalized Pauli observables `W_i = P_i / √d`).
Then for EVERY `y : Fin m → ℂ` in the `√(d / m)`-radius Euclidean ball
(`∑ i, ‖y i‖² ≤ d / m`), the explicit witness matrix
`X = ((√m / d : ℝ) : ℂ) • ∑ i : Fin m, y i • S i` satisfies:
1. `scaledSamplingOp d S X = y` (exact surjectivity `A(X) = y`);
2. `(frobSq X).re = ((m : ℝ) / (d : ℝ)²) * (∑ i, ‖y i‖²) ≤ 1 / d`;
3. `√d * √((frobSq X).re) ≤ 1` (hence `‖X‖₁ ≤ √d ‖X‖₂ ≤ 1`, i.e., `X ∈ B₁` and
   **`A(B₁) ⊇ √(d / m) B₂`**). -/
public theorem pauli_sampling_nnq_property_eq60 {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (S : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (horth : ∀ i j : Fin m, hsPair (S i) (S j) = if i = j then 1 else 0)
    (y : Fin m → ℂ) (hy : ∑ i : Fin m, ‖y i‖ ^ 2 ≤ (d : ℝ) / (m : ℝ)) :
    let X : Matrix (Fin d) (Fin d) ℂ :=
      (((Real.sqrt m / (d : ℝ) : ℝ) : ℂ)) • ∑ i : Fin m, y i • S i
    scaledSamplingOp d S X = y ∧
    (frobSq X).re = ((m : ℝ) / (d : ℝ) ^ 2) * (∑ i : Fin m, ‖y i‖ ^ 2) ∧
    Real.sqrt d * Real.sqrt (frobSq X).re ≤ 1 := by
  intro X
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsqrtm_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
  have hs_lin_add : ∀ A B C : Matrix (Fin d) (Fin d) ℂ,
      hsPair A (B + C) = hsPair A B + hsPair A C := by
    intro A B C
    simp only [hsPair, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  have hs_lin_smul : ∀ (A B : Matrix (Fin d) (Fin d) ℂ) (c : ℂ),
      hsPair A (c • B) = c * hsPair A B := by
    intro A B c
    simp only [hsPair, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ => by ring
  have hs_lin_sum : ∀ (A : Matrix (Fin d) (Fin d) ℂ) (F : Fin m → Matrix (Fin d) (Fin d) ℂ),
      hsPair A (∑ i : Fin m, F i) = ∑ i : Fin m, hsPair A (F i) := by
    intro A F
    have hgen : ∀ s : Finset (Fin m), hsPair A (∑ i ∈ s, F i) = ∑ i ∈ s, hsPair A (F i) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp [hsPair]
      | @insert a s ha ih => rw [Finset.sum_insert ha, hs_lin_add, ih, Finset.sum_insert ha]
    exact hgen Finset.univ
  have hs_antilin_smul : ∀ (A B : Matrix (Fin d) (Fin d) ℂ) (c : ℂ),
      hsPair (c • A) B = star c * hsPair A B := by
    intro A B c
    rw [← star_star (hsPair (c • A) B), hsPair_conj_symm, hs_lin_smul, star_mul',
        hsPair_conj_symm]
  have hs_antilin_sum : ∀ (F : Fin m → Matrix (Fin d) (Fin d) ℂ) (B : Matrix (Fin d) (Fin d) ℂ),
      hsPair (∑ i : Fin m, F i) B = ∑ i : Fin m, hsPair (F i) B := by
    intro F B
    rw [← star_star (hsPair (∑ i, F i) B), hsPair_conj_symm, hs_lin_sum, star_sum]
    refine Finset.sum_congr rfl fun i _ => hsPair_conj_symm B (F i)
  have hinner_S : ∀ j : Fin m, hsPair (S j) X = (((Real.sqrt m / (d : ℝ) : ℝ) : ℂ)) * y j := by
    intro j
    dsimp only [X]
    rw [hs_lin_smul, hs_lin_sum]
    congr 1
    rw [Finset.sum_eq_single j]
    · rw [hs_lin_smul, horth j j, ite_eq_left rfl, mul_one]
    · intro i _ hij
      rw [hs_lin_smul, horth j i, ite_eq_right (Ne.symm hij), mul_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hsurj : scaledSamplingOp d S X = y := by
    ext j
    dsimp only [scaledSamplingOp]
    rw [hinner_S j, ← mul_assoc, ← Complex.ofReal_mul]
    have hcancel : ((d : ℝ) / Real.sqrt m) * (Real.sqrt m / (d : ℝ)) = 1 := by
      field_simp [hd_pos.ne', hsqrtm_pos.ne']
    rw [hcancel, Complex.ofReal_one, one_mul]
  have hfrob : (frobSq X).re = ((m : ℝ) / (d : ℝ) ^ 2) * (∑ i : Fin m, ‖y i‖ ^ 2) := by
    have hfrobC : frobSq X =
        ((((m : ℝ) / (d : ℝ) ^ 2 : ℝ) : ℂ)) * ∑ i : Fin m, (‖y i‖ ^ 2 : ℂ) := by
      dsimp only [frobSq]
      conv_lhs =>
        arg 1
        dsimp only [X]
      rw [hs_antilin_smul, hs_antilin_sum]
      have hterm : ∀ i : Fin m, hsPair (y i • S i) X =
          (((Real.sqrt m / (d : ℝ) : ℝ) : ℂ)) * ((‖y i‖ ^ 2 : ℝ) : ℂ) := by
        intro i
        rw [hs_antilin_smul, hinner_S i]
        have hconj : star (y i) * y i = ((‖y i‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
        calc star (y i) * ((((Real.sqrt m / (d : ℝ) : ℝ) : ℂ)) * y i)
            = (((Real.sqrt m / (d : ℝ) : ℝ) : ℂ)) * (star (y i) * y i) := by ring
          _ = (((Real.sqrt m / (d : ℝ) : ℝ) : ℂ)) * ((‖y i‖ ^ 2 : ℝ) : ℂ) := by rw [hconj]
      simp_rw [hterm, ← Finset.mul_sum, ← mul_assoc]
      have hcoef : star (((Real.sqrt m / (d : ℝ) : ℝ) : ℂ)) * (((Real.sqrt m / (d : ℝ) : ℝ) : ℂ)) =
          (((m : ℝ) / (d : ℝ) ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
        congr 1
        rw [div_mul_div_comm, Real.mul_self_sqrt hm_pos.le, sq]
      rw [hcoef]
      simp only [Complex.ofReal_pow]
    rw [hfrobC, Complex.re_ofReal_mul, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    norm_cast
  refine ⟨hsurj, hfrob, ?_⟩
  have hle_invd : (frobSq X).re ≤ 1 / (d : ℝ) := by
    rw [hfrob]
    have hmul := mul_le_mul_of_nonneg_left hy (by positivity : (0 : ℝ) ≤ (m : ℝ) / (d : ℝ) ^ 2)
    have hsimp : ((m : ℝ) / (d : ℝ) ^ 2) * ((d : ℝ) / (m : ℝ)) = 1 / (d : ℝ) := by
      field_simp [hd_pos.ne', hm_pos.ne']
    linarith
  calc Real.sqrt d * Real.sqrt (frobSq X).re
      ≤ Real.sqrt d * Real.sqrt (1 / (d : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle_invd) (Real.sqrt_nonneg _)
    _ = Real.sqrt ((d : ℝ) * (1 / (d : ℝ))) := (Real.sqrt_mul hd_pos.le _).symm
    _ = 1 := by rw [mul_one_div_cancel hd_pos.ne', Real.sqrt_one]

/-- **Sec. 4, Theorem 4.1 → Proposition 2.3 Assembly (Eqs. 9, 62–63, p. 13)**:
1. Inserting `μ = 1` (from `NNQ(√(d/m))`) and `m = C r d (log d)^6` (`d ≥ 2`) into Theorem 4.1
   Eq. (62) yields Proposition 2.3 Eq. (9) with `C'₂ = C₁ / (log 2)^6 + C₂ * C`;
2. Inserting `‖A(M_c)‖₂ ≤ √(3 / 2) ‖M_c‖₂` (Eq. 61), `λ = 16 √d σ`, `μ = 1`, and
   `m = C r d (log d)^6` into Eq. (63) bounds the recovery error by
   `(16 C₀) √(r d) σ + (1 + √(3 / 2) * (C₁ + C₂ √C (log d)^3)) ‖M_c‖₂`. -/
public theorem thm4_1_implies_prop2_3_eq62_eq63 {d r : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r)
    {m C C0 C1 C2 err_sq err head_term tail_sq tail2 noise normAMc : ℝ}
    (hC : 0 ≤ C) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (htail_nn : 0 ≤ tail_sq)
    (hm_eq : m = C * (r : ℝ) * (d : ℝ) * (Real.log d) ^ 6)
    (heq62 : err_sq ≤ C0 * head_term + (C1 + C2 * m / (1 ^ 2 * ((r : ℝ) * (d : ℝ)))) * tail_sq)
    (heq61 : normAMc ≤ Real.sqrt (3 / 2) * tail2)
    (heq63 : err ≤ C0 * (16 * Real.sqrt d * noise) * Real.sqrt r +
      (C1 + C2 / 1 * Real.sqrt (m / ((r : ℝ) * (d : ℝ)))) * normAMc + tail2) :
    err_sq ≤ C0 * head_term + (C1 / (Real.log 2) ^ 6 + C2 * C) * (Real.log d) ^ 6 * tail_sq ∧
    err ≤ (16 * C0) * Real.sqrt ((r * d : ℕ) : ℝ) * noise +
      ((C1 + C2 * Real.sqrt C * (Real.log d) ^ 3) * Real.sqrt (3 / 2) + 1) * tail2 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_ge : Real.log 2 ≤ Real.log d :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hd)
  have hlog_pos : 0 < Real.log d := lt_of_lt_of_le hlog2_pos hlog_ge
  have hrat : m / (1 ^ 2 * ((r : ℝ) * (d : ℝ))) = C * (Real.log d) ^ 6 := by
    rw [hm_eq]; field_simp [hr_pos.ne', hd_pos.ne']
  have hrat2 : m / ((r : ℝ) * (d : ℝ)) = C * (Real.log d) ^ 6 := by
    rw [hm_eq]; field_simp [hr_pos.ne', hd_pos.ne']
  refine ⟨?_, ?_⟩
  · have hC1_le : C1 ≤ (C1 / (Real.log 2) ^ 6) * (Real.log d) ^ 6 := by
      have hpow : (Real.log 2) ^ 6 ≤ (Real.log d) ^ 6 := pow_le_pow_left₀ hlog2_pos.le hlog_ge 6
      have h1 : C1 = (C1 / (Real.log 2) ^ 6) * (Real.log 2) ^ 6 := by
        field_simp [(pow_pos hlog2_pos 6).ne']
      calc C1 = (C1 / (Real.log 2) ^ 6) * (Real.log 2) ^ 6 := h1
        _ ≤ (C1 / (Real.log 2) ^ 6) * (Real.log d) ^ 6 :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
    rw [mul_div_assoc, hrat] at heq62
    have hcoef : C1 + C2 * (C * (Real.log d) ^ 6) ≤
        (C1 / (Real.log 2) ^ 6 + C2 * C) * (Real.log d) ^ 6 := by linarith
    have hmul := mul_le_mul_of_nonneg_right hcoef htail_nn
    linarith
  · rw [hrat2] at heq63
    have hsqrt_m : Real.sqrt (C * (Real.log d) ^ 6) = Real.sqrt C * (Real.log d) ^ 3 := by
      rw [Real.sqrt_mul hC, show (Real.log d) ^ 6 = ((Real.log d) ^ 3) ^ 2 by ring,
          Real.sqrt_sq (pow_nonneg hlog_pos.le 3)]
    rw [hsqrt_m, div_one] at heq63
    have hsqrt_rd : Real.sqrt d * Real.sqrt r = Real.sqrt ((r * d : ℕ) : ℝ) := by
      rw [← Real.sqrt_mul hd_pos.le, mul_comm, Nat.cast_mul]
    have hcoef_nn : 0 ≤ C1 + C2 * Real.sqrt C * (Real.log d) ^ 3 := by positivity
    have hmul := mul_le_mul_of_nonneg_left heq61 hcoef_nn
    have hnoise_eq : C0 * (16 * Real.sqrt d * noise) * Real.sqrt r =
        (16 * C0) * Real.sqrt ((r * d : ℕ) : ℝ) * noise := by
      rw [← hsqrt_rd]; ring
    linarith

end QatlibQuantumMeasurement.Papers.PauliLowRank11
