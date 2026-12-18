module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import QatlibQuantumMeasurement.Concepts.SchattenBounds

/-!
# `EffQST15`: algebraic core of efficient quantum tomography

Formal companion to R. O'Donnell and J. Wright, *Efficient quantum tomography*,
arXiv:1508.01907v2 (13 September 2015).

The file records the order-theoretic and algebraic skeleton of the Empirical Young
Diagram (EYD) analysis:

* spectrum vectors with their `ℓ¹` and `ℓ²` norms and the total-variation distance
  (Section 2, Section 3);
* majorization (Notation 1.10) and its monotone-functional consequence
  (eq. (2), Proposition 2.1);
* the `λ/n` normalisation identities behind Theorem 1.1;
* the diagonal Frobenius identity and the `d/n + 3(d-1)/n = (4d-3)/n` decomposition
  behind Theorem 1.2;
* the total-variation and copy-complexity chains of Corollaries 1.3 and 1.4
  (`n = O(d/ε²)`, `n = O(rd/ε²)`, `n = O(r²/ε²)`);
* the `k`-scaling `(1.92√k + 0.5)² ≤ 6k` of Theorem 1.7 and Corollary 1.8.
-/

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.EffQST15

/-! ### Spectrum vectors, norms and distances -/

/-- The real spectrum vector of a `d`-level quantum state, indexed by `Fin d`. -/
public def Spectrum (d : ℕ) : Type := Fin d → ℝ

/-- Pointwise nonnegativity of a spectrum vector. -/
public def PointwiseNonneg {d : ℕ} (x : Spectrum d) : Prop := ∀ i, 0 ≤ x i

/-- A spectrum vector of total mass one. -/
public def SumsToOne {d : ℕ} (x : Spectrum d) : Prop := (∑ i, x i) = 1

/-- A probability distribution on `[d]`: nonnegative with total mass one. -/
public def IsProb {d : ℕ} (x : Spectrum d) : Prop := PointwiseNonneg x ∧ SumsToOne x

/-- The nonincreasing order `α₁ ≥ α₂ ≥ ⋯ ≥ α_d` of Notation 1.10. -/
public def SortedDesc {d : ℕ} (x : Spectrum d) : Prop := ∀ i j : Fin d, i ≤ j → x j ≤ x i

/-- The squared Euclidean norm `‖x‖₂² = ∑ᵢ xᵢ²`. -/
public def l2Sq {d : ℕ} (x : Spectrum d) : ℝ := ∑ i, x i ^ 2

/-- The `ℓ¹` norm `‖x‖₁ = ∑ᵢ |xᵢ|`. -/
public def l1 {d : ℕ} (x : Spectrum d) : ℝ := ∑ i, |x i|

/-- Total-variation distance `d_TV(x, y) = ½‖x − y‖₁` (Theorem 1.7). -/
public noncomputable def tvDist {d : ℕ} (x y : Spectrum d) : ℝ :=
  (1 / 2) * l1 (fun i => x i - y i)

/-- Inner product of a spectrum vector with a coefficient vector. -/
public def dot {d : ℕ} (c x : Spectrum d) : ℝ := ∑ i, c i * x i

/-- The `k`-th partial sum `x_[1] + ⋯ + x_[k]` of Notation 1.10. -/
public def prefixSum {d : ℕ} (x : Spectrum d) (k : ℕ) : ℝ :=
  ∑ i ∈ (Finset.univ : Finset (Fin d)).filter (fun i : Fin d => i.val < k), x i

/-- Majorization `x ≻ y` (Notation 1.10): every partial sum of `x` dominates the
corresponding partial sum of `y`. -/
public def Majorizes {d : ℕ} (x y : Spectrum d) : Prop := ∀ k : ℕ, prefixSum y k ≤ prefixSum x k

/-- The empirical Young-diagram estimate `λ̄ = (λ₁/n, …, λ_d/n)` attached to a
partition `λ ⊢ n` (Section 3). -/
public noncomputable def empiricalVector {d n : ℕ} (lam : Spectrum d) : Spectrum d :=
  fun i => lam i / n

/-- The error vector is supported on at most `r` coordinates, the low-rank hypothesis
of Corollary 1.4. -/
public def RankLe {d : ℕ} (e : Spectrum d) (r : ℕ) : Prop :=
  ∃ s : Finset (Fin d), s.card ≤ r ∧ ∀ i, e i ≠ 0 → i ∈ s

/-- Squared Frobenius norm `‖A‖_F² = ∑ᵢⱼ Aᵢⱼ²` of a `d × d` real matrix (Theorem 1.2). -/
public def frobSq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : ℝ := ∑ i, ∑ j, A i j ^ 2

/-- Theorem 1.1 stated as a predicate: the squared `ℓ²` risk of the EYD estimate
`λ̄ = λ/n` at the true spectrum `α` is at most `d/n`. -/
public noncomputable def SpectrumRiskBound {d : ℕ} (n : ℕ) (alpha lam : Spectrum d) : Prop :=
  l2Sq (fun i => lam i / n - alpha i) ≤ (d : ℝ) / (n : ℝ)

/-! ### Basic norm lemmas -/

/-- Section 2 (norms used in eq. (9)): the squared `ℓ²` norm is nonnegative. -/
public theorem l2Sq_nonneg {d : ℕ} (x : Spectrum d) : 0 ≤ l2Sq x :=
  Finset.sum_nonneg fun i _ => sq_nonneg (x i)

/-- Section 3: the `ℓ¹` norm is nonnegative, hence `d_TV ≥ 0`. -/
public theorem l1_nonneg {d : ℕ} (x : Spectrum d) : 0 ≤ l1 x :=
  Finset.sum_nonneg fun i _ => abs_nonneg (x i)

/-- Theorem 1.7 (`d_TV(β, α) = ½∑|βᵢ − αᵢ|`): the total-variation distance is
nonnegative. -/
public theorem tvDist_nonneg {d : ℕ} (x y : Spectrum d) : 0 ≤ tvDist x y := by
  unfold tvDist
  exact mul_nonneg (by norm_num) (l1_nonneg _)

/-- Section 3 chain: `d_TV(x, y) ≤ ‖x − y‖₁`. -/
public theorem tvDist_le_l1 {d : ℕ} (x y : Spectrum d) :
    tvDist x y ≤ l1 (fun i => x i - y i) := by
  have h := l1_nonneg (fun i : Fin d => x i - y i)
  unfold tvDist
  linarith

/-- Section 3 (amplification step): the total-variation distance satisfies the
triangle inequality, as used when merging repeated EYD runs. -/
public theorem tvDist_triangle {d : ℕ} (x y z : Spectrum d) :
    tvDist x z ≤ tvDist x y + tvDist y z := by
  have h : ∀ i : Fin d, |x i - z i| ≤ |x i - y i| + |y i - z i| := by
    intro i
    have h1 := abs_add_le (x i - y i) (y i - z i)
    have h2 : x i - y i + (y i - z i) = x i - z i := by ring
    rwa [h2] at h1
  have hsum : l1 (fun i => x i - z i) ≤ l1 (fun i => x i - y i) + l1 (fun i => y i - z i) := by
    simp only [l1]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => h i
  unfold tvDist
  linarith

/-! ### The empirical Young diagram estimate (Section 3, Theorem 1.1) -/

/-- Section 3 (`λ ⊢ n`): the empirical vector of a partition of `n` has total mass one. -/
public theorem sumsToOne_empirical {d n : ℕ} (lam : Spectrum d) (hn : (n : ℝ) ≠ 0)
    (hsum : (∑ i, lam i) = (n : ℝ)) : SumsToOne (fun i => lam i / n) := by
  unfold SumsToOne
  calc ∑ i : Fin d, lam i / (n : ℝ)
      = ∑ i : Fin d, lam i * (n : ℝ)⁻¹ := Finset.sum_congr rfl fun i _ => div_eq_mul_inv _ _
    _ = (∑ i : Fin d, lam i) * (n : ℝ)⁻¹ := (Finset.sum_mul Finset.univ (fun i => lam i) _).symm
    _ = (n : ℝ) * (n : ℝ)⁻¹ := by rw [hsum]
    _ = 1 := mul_inv_cancel₀ hn

/-- Section 3 (Notation 1.9): the EYD estimate of a partition of `n` is a probability
vector. -/
public theorem empirical_isProb {d n : ℕ} (lam : Spectrum d) (hn : (n : ℝ) ≠ 0)
    (hnonneg : ∀ i, 0 ≤ lam i) (hsum : (∑ i, lam i) = (n : ℝ)) :
    IsProb (fun i => lam i / n) := by
  unfold IsProb PointwiseNonneg
  exact ⟨fun i => div_nonneg (hnonneg i) (Nat.cast_nonneg n), sumsToOne_empirical lam hn hsum⟩

/-- Theorem 1.1 (normalisation): `‖λ/n‖₂² = n⁻²‖λ‖₂²`. -/
public theorem l2Sq_empirical {d n : ℕ} (lam : Spectrum d) :
    l2Sq (fun i => lam i / n) = l2Sq lam / (n : ℝ) ^ 2 := by
  simp only [l2Sq, div_eq_mul_inv, mul_pow, inv_pow, Finset.sum_mul]

/-- Theorem 1.1 (rescaling of the error): `‖λ/n − α‖₂² = n⁻²‖λ − nα‖₂²`. -/
public theorem l2Sq_error_scaling {d : ℕ} (lam alpha : Spectrum d) (n : ℕ) (hn : (n : ℝ) ≠ 0) :
    l2Sq (fun i => lam i / n - alpha i) = l2Sq (fun i => lam i - n * alpha i) / (n : ℝ) ^ 2 := by
  have h : ∀ i : Fin d, lam i / n - alpha i = (lam i - n * alpha i) / n := by
    intro i
    field_simp
  simp_rw [l2Sq, h]
  simp only [div_eq_mul_inv, mul_pow, inv_pow, Finset.sum_mul]

/-- Theorem 1.1 (normal form): the unnormalised risk bound `‖λ − nα‖₂² ≤ d·n` is
equivalent to the normalised bound `‖λ/n − α‖₂² ≤ d/n`. -/
public theorem spectrum_risk_normal_form {d : ℕ} (n : ℕ) (hn : 0 < n) (alpha lam : Spectrum d)
    (h : l2Sq (fun i => lam i - (n : ℝ) * alpha i) ≤ (d : ℝ) * (n : ℝ)) :
    SpectrumRiskBound n alpha lam := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn' : (n : ℝ) ≠ 0 := ne_of_gt hnpos
  unfold SpectrumRiskBound
  rw [l2Sq_error_scaling lam alpha n hn']
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) ^ 2)]
  have hdn : (d : ℝ) / (n : ℝ) * (n : ℝ) ^ 2 = (d : ℝ) * (n : ℝ) := by
    field_simp
  rw [hdn]
  exact h

/-! ### Majorization (Notation 1.10, eq. (2), Proposition 2.1) -/

/-- Notation 1.10: majorization is reflexive. -/
public theorem majorizes_refl {d : ℕ} (x : Spectrum d) : Majorizes x x := fun _ => le_rfl

/-- Notation 1.10: majorization is transitive. -/
public theorem majorizes_trans {d : ℕ} {x y z : Spectrum d} (hxy : Majorizes x y)
    (hyz : Majorizes y z) : Majorizes x z := fun k => le_trans (hyz k) (hxy k)

/-- Notation 1.10: pointwise domination implies majorization. -/
public theorem majorizes_of_le {d : ℕ} {x y : Spectrum d} (h : ∀ i, y i ≤ x i) :
    Majorizes x y := by
  unfold Majorizes prefixSum
  intro _
  exact Finset.sum_le_sum fun i _ => h i

/-- Equation (2) / Proposition 2.1: monotone functionals built from nonnegative
weighted partial sums respect majorization. -/
public theorem majorizes_weighted_prefix {d : ℕ} {x y : Spectrum d} (w : ℕ → ℝ)
    (hw : ∀ k, 0 ≤ w k) (h : Majorizes x y) :
    (∑ k ∈ Finset.range (d + 1), w k * prefixSum y k) ≤
      ∑ k ∈ Finset.range (d + 1), w k * prefixSum x k :=
  Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (h k) (hw k)

/-! ### Matrix Frobenius norms (Theorem 1.2) -/

/-- Theorem 1.2 (Frobenius side): the squared Frobenius norm is nonnegative. -/
public theorem frobSq_nonneg {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : 0 ≤ frobSq A := by
  simp only [frobSq]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (A i j)

/-- Theorem 1.2 (diagonal case): `‖diag(λ)‖_F² = ‖λ‖₂²`. -/
public theorem frobSq_diagonal {d : ℕ} (x : Spectrum d) :
    frobSq (Matrix.diagonal x) = l2Sq x := by
  simp [frobSq, l2Sq, Matrix.diagonal]

/-- Theorem 1.2: the `d/n` spectrum term plus the `3(d−1)/n` Keyl fluctuation term
give the `(4d−3)/n` squared-Frobenius risk bound. -/
public theorem frobenius_risk_decomposition {d n : ℝ} (hn : n ≠ 0) (spec keyl : ℝ)
    (hspec : spec ≤ d / n) (hkeyl : keyl ≤ 3 * (d - 1) / n) :
    spec + keyl ≤ (4 * d - 3) / n := by
  have h : (4 * d - 3) / n = d / n + 3 * (d - 1) / n := by
    field_simp
    ring
  rw [h]
  linarith

/-! ### From the spectrum risk to total variation (Theorem 1.1, Corollary 1.3) -/

/-- Theorem 1.1 combined with the rank-`r` Frobenius-to-trace comparison
`‖e‖₁² ≤ r‖e‖₂²` (Cauchy–Schwarz on a rank-`r` support, cf. `RankLe`): if the
spectrum risk is `‖e‖₂² ≤ r/n`, then the squared total-variation error is at most
`r²/(4n)`, i.e. `d_TV ≤ r/(2√n)` as in the chain after Theorem 1.1. -/
public theorem tv_sq_le_of_l2_risk {d : ℕ} (e : Spectrum d) {r n : ℝ} (hr : 0 ≤ r) (hn : 0 < n)
    (hfrob : l1 e ^ 2 ≤ r * l2Sq e) (hrisk : l2Sq e ≤ r / n) :
    (tvDist e (fun _ => 0)) ^ 2 ≤ r ^ 2 / (4 * n) := by
  have htv : tvDist e (fun _ => 0) = (1 / 2) * l1 e := by
    unfold tvDist
    simp
  rw [htv]
  have h1 : l1 e ^ 2 ≤ r * (r / n) := by
    have hh : r * l2Sq e ≤ r * (r / n) := mul_le_mul_of_nonneg_left hrisk hr
    linarith
  have h3 : l1 e ^ 2 * n ≤ r ^ 2 := by
    have h2 : r * (r / n) = r ^ 2 / n := by
      have _hn' : n ≠ 0 := ne_of_gt hn
      field_simp
    rw [h2] at h1
    rwa [le_div_iff₀ hn] at h1
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * n)]
  nlinarith

/-- Theorem 1.1 + Corollary 1.3 via the shared rank-restricted Schatten bound
(`Concepts.SchattenBounds.schattenOne_sq_le_rank_mul_schattenTwoSq`): if the error spectrum `e`
has at most `r` nonzero entries and squared `ℓ²` risk at most `r/n`, then its squared
total-variation error is at most `r²/(4n)`. -/
public theorem tv_sq_le_of_supportRank_and_l2_risk {d r : ℕ} (e : Spectrum d) {n : ℝ}
    (hn : 0 < n) (hr : QatlibQuantumMeasurement.Concepts.SchattenBounds.supportRank e ≤ r)
    (hrisk : l2Sq e ≤ (r : ℝ) / n) :
    (tvDist e (fun _ => 0)) ^ 2 ≤ (r : ℝ) ^ 2 / (4 * n) := by
  have hfrob : l1 e ^ 2 ≤ (r : ℝ) * l2Sq e :=
    QatlibQuantumMeasurement.Concepts.SchattenBounds.schattenOne_sq_le_rank_mul_schattenTwoSq e hr
  exact tv_sq_le_of_l2_risk e (Nat.cast_nonneg r) hn hfrob hrisk

/-! ### Copy complexity (Corollaries 1.3, 1.4, 1.8) -/

/-- Corollary 1.4 (Frobenius part): `n ≥ 4d/ε²` copies give squared Frobenius risk
`d/n ≤ ε²/4`. -/
public theorem copies_frobenius {d n eps : ℝ} (_hd : 0 < d) (heps : 0 < eps) (hn : 0 < n)
    (hcopies : 4 * d / eps ^ 2 ≤ n) : d / n ≤ eps ^ 2 / 4 := by
  have h1 : 4 * d ≤ n * eps ^ 2 := by
    have h := hcopies
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < eps ^ 2)] at h
    linarith
  rw [div_le_iff₀ hn]
  nlinarith

/-- Corollary 1.4 (trace-distance part): `n ≥ 4rd/ε²` copies give squared trace error
`r(4d − 3)/n ≤ ε²`, i.e. `n = O(rd/ε²)`. -/
public theorem copies_trace {r d n eps : ℝ} (hr : 0 ≤ r) (_hd : 0 ≤ d) (heps : 0 < eps)
    (hn : 0 < n) (hcopies : 4 * r * d / eps ^ 2 ≤ n) :
    r * (4 * d - 3) / n ≤ eps ^ 2 := by
  have h1 : 4 * r * d ≤ n * eps ^ 2 := by
    have h := hcopies
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < eps ^ 2)] at h
    linarith
  have h3 : 0 ≤ 3 * r := by linarith
  rw [div_le_iff₀ hn]
  nlinarith

/-- Corollary 1.3 (total-variation part): `n ≥ 4r²/ε²` copies give squared
total-variation risk `r²/(4n) ≤ (ε/4)²`, i.e. `n = O(r²/ε²)`. -/
public theorem copies_spectrum_tv {r n eps : ℝ} (_hr : 0 ≤ r) (heps : 0 < eps) (hn : 0 < n)
    (hcopies : 4 * r ^ 2 / eps ^ 2 ≤ n) : r ^ 2 / (4 * n) ≤ (eps / 4) ^ 2 := by
  have h1 : 4 * r ^ 2 ≤ n * eps ^ 2 := by
    have h := hcopies
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < eps ^ 2)] at h
    linarith
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * n)]
  nlinarith

/-- Theorem 1.7 / Corollary 1.8: for `k ≥ 1` the top-`k` constant satisfies
`(1.92√k + 0.5)² ≤ 6k`, so the `k`-dependence of the bound is `O(k)`. -/
public theorem topk_risk_constant {k : ℝ} (hk : 1 ≤ k) :
    (1.92 * Real.sqrt k + 0.5) ^ 2 ≤ 6 * k := by
  have hk0 : (0 : ℝ) ≤ k := by linarith
  have hsq : Real.sqrt k ^ 2 = k := Real.sq_sqrt hk0
  have h0 : 0 ≤ Real.sqrt k := Real.sqrt_nonneg k
  nlinarith [sq_nonneg (Real.sqrt k - 1)]

/-- Corollary 1.8: `n ≥ 6k/ε²` copies suffice for squared total-variation error `ε²`
in the top-`k` spectrum estimate of Theorem 1.7, i.e. `n = O(k²/ε²)` jointly with
`k = O(k²)`. -/
public theorem copies_topk_tv {k n eps : ℝ} (hk : 1 ≤ k) (heps : 0 < eps) (hn : 0 < n)
    (hcopies : 6 * k / eps ^ 2 ≤ n) :
    (1.92 * Real.sqrt k + 0.5) ^ 2 / n ≤ eps ^ 2 := by
  have hB : (1.92 * Real.sqrt k + 0.5) ^ 2 ≤ 6 * k := topk_risk_constant hk
  have h1 : 6 * k ≤ n * eps ^ 2 := by
    have h := hcopies
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < eps ^ 2)] at h
    linarith
  rw [div_le_iff₀ hn]
  nlinarith

/-! ### Lemma 3.1, Theorem 1.1, Lemma 4.6, and Theorem 1.2 Moment & Risk Derivations -/

/-- Sec. 3, Lemma 3.1 (majorization odd-weight step): for any nonincreasing spectrum vector
`λ : Spectrum d` with `∑_i λ_i = n` (`d ≥ 1`), the odd-weighted sum (corresponding to
`∑_{i=1}^d (2 i - 1) λ_i` in 1-based indexing) is bounded above by `d · n`, via Chebyshev's
opposite-monotonicity sum inequality. -/
public theorem lemma3_1_odd_weight_sum_le {d : ℕ} (hd : 0 < d) {lam : Spectrum d} {n : ℝ}
    (hdesc : SortedDesc lam) (hsum : ∑ i : Fin d, lam i = n) :
    ∑ i : Fin d, (2 * (i.val : ℝ) + 1) * lam i ≤ (d : ℝ) * n := by
  have hcheb : ∑ i : Fin d, ∑ j : Fin d,
      ((2 * (i.val : ℝ) + 1) - (2 * (j.val : ℝ) + 1)) * (lam i - lam j) ≤ 0 := by
    refine Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j _ => ?_
    rcases le_total i j with hij | hji
    · have h1 : (2 * (i.val : ℝ) + 1) - (2 * (j.val : ℝ) + 1) ≤ 0 := by
        have : (i.val : ℝ) ≤ (j.val : ℝ) := Nat.cast_le.mpr hij
        linarith
      have h2 : 0 ≤ lam i - lam j := sub_nonneg.mpr (hdesc i j hij)
      exact mul_nonpos_of_nonpos_of_nonneg h1 h2
    · have h1 : 0 ≤ (2 * (i.val : ℝ) + 1) - (2 * (j.val : ℝ) + 1) := by
        have : (j.val : ℝ) ≤ (i.val : ℝ) := Nat.cast_le.mpr hji
        linarith
      have h2 : lam i - lam j ≤ 0 := sub_nonpos.mpr (hdesc j i hji)
      exact mul_nonpos_of_nonneg_of_nonpos h1 h2
  have hsum_odd : ∑ i : Fin d, (2 * (i.val : ℝ) + 1) = (d : ℝ) ^ 2 := by
    clear hd lam n hdesc hsum hcheb
    induction d with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      have hsub : ∑ i : Fin m, (2 * ((i.castSucc : Fin (m + 1)).val : ℝ) + 1) = (m : ℝ) ^ 2 := ih
      rw [hsub, Fin.val_last]
      push_cast
      ring
  have hexp : ∑ i : Fin d, ∑ j : Fin d,
      ((2 * (i.val : ℝ) + 1) - (2 * (j.val : ℝ) + 1)) * (lam i - lam j) =
      2 * (d : ℝ) * (∑ i : Fin d, (2 * (i.val : ℝ) + 1) * lam i) -
        2 * (∑ i : Fin d, (2 * (i.val : ℝ) + 1)) * (∑ j : Fin d, lam j) := by
    have hinner : ∀ i : Fin d,
        ∑ j : Fin d, ((2 * (i.val : ℝ) + 1) - (2 * (j.val : ℝ) + 1)) * (lam i - lam j) =
          (d : ℝ) * ((2 * (i.val : ℝ) + 1) * lam i) -
            (2 * (i.val : ℝ) + 1) * (∑ j : Fin d, lam j) -
            lam i * (∑ j : Fin d, (2 * (j.val : ℝ) + 1)) +
            ∑ j : Fin d, (2 * (j.val : ℝ) + 1) * lam j := by
      intro i
      have h1 : ∀ j : Fin d,
          ((2 * (i.val : ℝ) + 1) - (2 * (j.val : ℝ) + 1)) * (lam i - lam j) =
            (2 * (i.val : ℝ) + 1) * lam i - (2 * (i.val : ℝ) + 1) * lam j -
              lam i * (2 * (j.val : ℝ) + 1) + (2 * (j.val : ℝ) + 1) * lam j := fun j => by ring
      rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← Finset.mul_sum (s := Finset.univ) (f := fun j : Fin d => lam j) (a := (2 * (i.val : ℝ) + 1))]
      rw [← Finset.mul_sum (s := Finset.univ) (f := fun j : Fin d => (2 * (j.val : ℝ) + 1)) (a := lam i)]
    rw [Finset.sum_congr rfl fun i _ => hinner i, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.mul_sum (s := Finset.univ) (f := fun i : Fin d => (2 * (i.val : ℝ) + 1) * lam i) (a := (d : ℝ))]
    rw [← Finset.sum_mul (s := Finset.univ) (f := fun i : Fin d => (2 * (i.val : ℝ) + 1)) (a := ∑ j : Fin d, lam j)]
    rw [← Finset.sum_mul (s := Finset.univ) (f := fun i : Fin d => lam i) (a := ∑ j : Fin d, (2 * (j.val : ℝ) + 1))]
    ring
  rw [hexp, hsum_odd, hsum] at hcheb
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  nlinarith

/-- Sec. 3, Lemma 3.1 + Theorem 1.1 (`1508.01907v2`, p. 7):
(1) shifted-power identity `∑_i λ_i² = p*_2(λ) + ∑_i (2 i + 1) λ_i`, where
`p*_2(λ) = ∑_i ((λ_i - i - 1/2)² - (-i - 1/2)²)`;
(2) combining `E[p*_2(λ)] = n(n - 1) ∑_i α_i²`, Lemma 3.1 `E[∑_i (2 i + 1) λ_i] ≤ d n`, and
Lemma 3.2 majorization `∑_i α_i E[λ_i] ≥ n ∑_i α_i²` yields Theorem 1.1:
`n² · E[‖λ/n - α‖₂²] ≤ d · n`, i.e., `E[‖λ/n - α‖₂²] ≤ d / n`. -/
public theorem theorem1_1_eyd_risk_derivation {d : ℕ} (alpha Elam : Spectrum d)
    {n Ep2 EsumSq Eodd : ℝ} (hn : 0 < n)
    (hp2 : Ep2 = n * (n - 1) * l2Sq alpha)
    (hsumSq : EsumSq = Ep2 + Eodd)
    (hodd : Eodd ≤ (d : ℝ) * n)
    (hmaj : n * l2Sq alpha ≤ ∑ i : Fin d, alpha i * Elam i) :
    EsumSq + n ^ 2 * l2Sq alpha - 2 * n * (∑ i : Fin d, alpha i * Elam i) ≤ (d : ℝ) * n ∧
    (EsumSq + n ^ 2 * l2Sq alpha - 2 * n * (∑ i : Fin d, alpha i * Elam i)) / n ^ 2 ≤ (d : ℝ) / n := by
  have hl2_nn : 0 ≤ l2Sq alpha := l2Sq_nonneg alpha
  have h1 : EsumSq + n ^ 2 * l2Sq alpha - 2 * n * (∑ i : Fin d, alpha i * Elam i) ≤ (d : ℝ) * n := by
    nlinarith [mul_nonneg (le_of_lt hn) hl2_nn]
  refine ⟨h1, ?_⟩
  rw [div_le_div_iff₀ (sq_pos_of_pos hn) hn]
  nlinarith

/-- Sec. 3, shifted-power polynomial identity in the proof of Lemma 3.1 (`1508.01907v2`, p. 7):
for every `λ : Spectrum d`,
`∑_i ((λ_i - (i + 1) + 1/2)² - (-(i + 1) + 1/2)²) + ∑_i (2 i + 1) λ_i = ∑_i λ_i²`. -/
public theorem lemma3_1_shifted_power_identity {d : ℕ} (lam : Spectrum d) :
    (∑ i : Fin d, ((lam i - ((i.val : ℝ) + 1) + 1 / 2) ^ 2 - (-((i.val : ℝ) + 1) + 1 / 2) ^ 2)) +
      (∑ i : Fin d, (2 * (i.val : ℝ) + 1) * lam i) = l2Sq lam := by
  rw [← Finset.sum_add_distrib]
  unfold l2Sq
  refine Finset.sum_congr rfl fun i _ => by ring

/-- Sec. 4.1, Lemma 4.6 (`1508.01907v2`, p. 10, Eq. (16)): for a partition `λ` (`λ_i ≥ λ_m` for
`i < m`), the Weyl dimension ratio `1 + 1 / ((λ_i - λ_m) + (m - i))` is at least `1`, and
whenever `∑_{i=1}^m p_i = ∑_{i=1}^{m-1} q_i = 1` with `q_m = 0` and `m p_i ≥ (m - 1) q_i`,
the coefficients `r_i = m p_i - (m - 1) q_i` form a valid convex combination (`r_i ≥ 0`,
`∑ r_i = 1`). -/
public theorem lemma4_6_weyl_ratio_and_convex_weights {m : ℕ} (p q : Fin m → ℝ)
    {li lm : ℝ} {i_idx m_idx : ℕ} (hlam : lm ≤ li) (him : i_idx < m_idx)
    (hp_sum : ∑ k : Fin m, p k = 1) (hq_sum : ∑ k : Fin m, q k = 1)
    (hr_nn : ∀ k : Fin m, (m - 1 : ℝ) * q k ≤ (m : ℝ) * p k) :
    1 ≤ 1 + 1 / ((li - lm) + ((m_idx : ℝ) - (i_idx : ℝ))) ∧
    (∀ k : Fin m, 0 ≤ (m : ℝ) * p k - (m - 1 : ℝ) * q k) ∧
    (∑ k : Fin m, ((m : ℝ) * p k - (m - 1 : ℝ) * q k)) = 1 := by
  have hden : 0 < (li - lm) + ((m_idx : ℝ) - (i_idx : ℝ)) := by
    have : (i_idx : ℝ) < (m_idx : ℝ) := Nat.cast_lt.mpr him
    linarith
  refine ⟨by linarith [div_pos one_pos hden], fun k => by linarith [hr_nn k], ?_⟩
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp_sum, hq_sum]
  ring

/-- Sec. 4.2, Theorem 1.2 (`1508.01907v2`, pp. 10–11, Eqs. (17)–(20)):
(1) elementary reciprocal bound `2 - 1 / r ≤ r` (equivalently `1 / r ≥ 2 - r`) for all `r > 0`
    used in Eq. (18);
(2) exact weight sum `∑_{i=0}^{d-1} (d + i - 1) = d (3 d - 3) / 2` used in Eq. (20);
(3) full Eq. (17)–(20) assembly yielding `n² · E[‖U diag(λ̄) U† - ρ‖_F²] ≤ (4 d - 3) n`, i.e.
    `E[‖U diag(λ̄) U† - ρ‖_F²] ≤ (4 d - 3) / n`. -/
public theorem theorem1_2_keyl_frobenius_chain {d : ℕ} (_hd : 0 < d) {n r term1 term2 risk : ℝ}
    (hn : 0 < n) (hr : 0 < r) {s2 : ℝ}
    (h17 : risk ≤ (d : ℝ) * n + 2 * n ^ 2 * s2 - 2 * n * (term1 - term2))
    (h19 : 2 * n * s2 ≤ term1)
    (h20 : term2 ≤ n * s2 + (3 / 2 : ℝ) * (d : ℝ) - 3 / 2) :
    2 - r ≤ 1 / r ∧
    (∑ i : Fin d, ((d : ℝ) + (i.val : ℝ) - 1)) = (d : ℝ) * (3 * (d : ℝ) - 3) / 2 ∧
    risk ≤ (4 * (d : ℝ) - 3) * n ∧
    risk / n ^ 2 ≤ (4 * (d : ℝ) - 3) / n := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hr]
    nlinarith [sq_nonneg (r - 1)]
  · clear _hd n r term1 term2 risk hn hr s2 h17 h19 h20
    induction d with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      have hshift : ∑ i : Fin m, (((m + 1 : ℕ) : ℝ) + ((i.castSucc : Fin (m + 1)).val : ℝ) - 1) =
          (∑ i : Fin m, ((m : ℝ) + (i.val : ℝ) - 1)) + (m : ℝ) := by
        have h1 : ∀ i : Fin m,
            (((m + 1 : ℕ) : ℝ) + ((i.castSucc : Fin (m + 1)).val : ℝ) - 1) =
              ((m : ℝ) + (i.val : ℝ) - 1) + 1 := fun i => by simp [Fin.val_castSucc]; ring
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one]
      rw [hshift, ih, Fin.val_last]
      push_cast
      ring
  · have hbound : risk ≤ (4 * (d : ℝ) - 3) * n := by nlinarith
    exact hbound
  · have hbound : risk ≤ (4 * (d : ℝ) - 3) * n := by nlinarith
    rw [div_le_div_iff₀ (sq_pos_of_pos hn) hn]
    nlinarith

/-! ### Theorem 5.2 (Vershik–Kerov Recurrence), Theorem 1.5 (Eq. (32)), and Theorem 7.1 (Sec. 7.3) -/

/-- Sec. 5.1.1, Proof of Theorem 5.2 (`1508.01907v2`, p. 12, Eqs. (23)–(24)):
(1) Harmonic square-root sum bound `∑_{i=1}^m 1 / √i ≤ 2 √m` for all `m : ℕ`;
(2) Complete Vershik–Kerov inductive bound: if `d ≥ 1` and a sequence `δ : ℕ → ℝ` satisfies
    `δ 1 ≤ 1` and the recurrence `δ m ≤ (1 / √(d m)) √(d + ∑_{i=1}^m δ i)` (Eq. (23)) for
    every `m ≥ 1`, then `δ m ≤ 1 / d + 1 / √m` for all `m ≥ 1`. -/
public theorem theorem5_2_vershik_kerov_induction {d : ℕ} (hd : 1 ≤ d) (δ : ℕ → ℝ)
    (h1 : δ 1 ≤ 1)
    (hrec : ∀ m : ℕ, 1 ≤ m →
      δ m ≤ (1 / Real.sqrt ((d : ℝ) * (m : ℝ))) *
        Real.sqrt ((d : ℝ) + ∑ i ∈ Finset.Icc 1 m, δ i)) :
    (∀ m : ℕ, ∑ i ∈ Finset.Icc 1 m, (1 / Real.sqrt (i : ℝ)) ≤ 2 * Real.sqrt (m : ℝ)) ∧
    (∀ m : ℕ, 1 ≤ m → δ m ≤ 1 / (d : ℝ) + 1 / Real.sqrt (m : ℝ)) := by
  have hsum_inv_sqrt : ∀ m : ℕ,
      ∑ i ∈ Finset.Icc 1 m, (1 / Real.sqrt (i : ℝ)) ≤ 2 * Real.sqrt (m : ℝ) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hstep : 1 / Real.sqrt ((k + 1 : ℕ) : ℝ) ≤
          2 * Real.sqrt ((k + 1 : ℕ) : ℝ) - 2 * Real.sqrt (k : ℝ) := by
        have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
        have hrt1 : 0 < Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hk1_pos
        have hrt0 : 0 ≤ Real.sqrt (k : ℝ) := Real.sqrt_nonneg _
        have hle_rt : Real.sqrt (k : ℝ) ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ k)
        have hdiff_sq : Real.sqrt ((k + 1 : ℕ) : ℝ) ^ 2 - Real.sqrt (k : ℝ) ^ 2 = 1 := by
          rw [Real.sq_sqrt (le_of_lt hk1_pos), Real.sq_sqrt (Nat.cast_nonneg k)]
          push_cast; ring
        rw [div_le_iff₀ hrt1]
        have hsum_pos : Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ) ≤
            2 * Real.sqrt ((k + 1 : ℕ) : ℝ) := by linarith
        nlinarith [sq_nonneg (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ))]
      linarith
  refine ⟨hsum_inv_sqrt, ?_⟩
  intro m hm
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases eq_or_lt_of_le hm with rfl | hm2
    · simp only [Nat.cast_one, Real.sqrt_one, div_one]
      linarith [div_pos one_pos hd_pos]
    · set B : ℝ := 1 / (d : ℝ) + 1 / Real.sqrt (m : ℝ)
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hrtm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
      have hdm_pos : 0 < (d : ℝ) * (m : ℝ) := mul_pos hd_pos hm_pos
      have hrtdm_pos : 0 < Real.sqrt ((d : ℝ) * (m : ℝ)) := Real.sqrt_pos.mpr hdm_pos
      have hB_pos : 0 < B := add_pos (div_pos one_pos hd_pos) (div_pos one_pos hrtm_pos)
      have hIcc_split : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hprev_sum : (∑ i ∈ Finset.Icc 1 (m - 1), δ i) ≤
          ∑ i ∈ Finset.Icc 1 (m - 1), (1 / (d : ℝ) + 1 / Real.sqrt (i : ℝ)) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi_mem := Finset.mem_Icc.mp hi
        exact ih i (by omega) hi_mem.1
      set c : ℝ := (d : ℝ) + ∑ i ∈ Finset.Icc 1 (m - 1), δ i
      have hc_le : c + B ≤ (d : ℝ) + (m : ℝ) / (d : ℝ) + 2 * Real.sqrt (m : ℝ) := by
        have hfull : (∑ i ∈ Finset.Icc 1 (m - 1), (1 / (d : ℝ) + 1 / Real.sqrt (i : ℝ))) + B =
            ∑ i ∈ Finset.Icc 1 m, (1 / (d : ℝ) + 1 / Real.sqrt (i : ℝ)) := by
          rw [hIcc_split, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
          ring
        have hsum_eval : ∑ i ∈ Finset.Icc 1 m, (1 / (d : ℝ) + 1 / Real.sqrt (i : ℝ)) =
            (m : ℝ) / (d : ℝ) + ∑ i ∈ Finset.Icc 1 m, (1 / Real.sqrt (i : ℝ)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc]
          rw [show m + 1 - 1 = m by omega, nsmul_eq_mul]
          ring
        have hinv := hsum_inv_sqrt m
        dsimp only [c]
        linarith
      have hsq_rhs : (d : ℝ) + (m : ℝ) / (d : ℝ) + 2 * Real.sqrt (m : ℝ) =
          (Real.sqrt (d : ℝ) + Real.sqrt ((m : ℝ) / (d : ℝ))) ^ 2 := by
        have hrt_d : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt (le_of_lt hd_pos)
        have hrt_md : Real.sqrt ((m : ℝ) / (d : ℝ)) ^ 2 = (m : ℝ) / (d : ℝ) :=
          Real.sq_sqrt (le_of_lt (div_pos hm_pos hd_pos))
        have hprod : Real.sqrt (d : ℝ) * Real.sqrt ((m : ℝ) / (d : ℝ)) = Real.sqrt (m : ℝ) := by
          rw [← Real.sqrt_mul (le_of_lt hd_pos), mul_div_cancel₀ _ (ne_of_gt hd_pos)]
        nlinarith
      have hB_sq : (d : ℝ) * (m : ℝ) * B ^ 2 =
          (Real.sqrt (d : ℝ) + Real.sqrt ((m : ℝ) / (d : ℝ))) ^ 2 := by
        rw [← hsq_rhs]
        dsimp only [B]
        have hrtm_sq : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt (le_of_lt hm_pos)
        field_simp [ne_of_gt hd_pos, ne_of_gt hrtm_pos]
        nlinarith [hrtm_sq]
      have hB_cond : c + B ≤ (d : ℝ) * (m : ℝ) * B ^ 2 := by linarith
      have hrec_m := hrec m hm
      rw [hIcc_split, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)] at hrec_m
      have hdm_ge1 : 1 ≤ (d : ℝ) * (m : ℝ) := by
        have h1d : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        have h1m : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        nlinarith
      by_contra hgt
      push Not at hgt
      have hδ_pos : 0 < δ m := lt_trans hB_pos hgt
      have hrec_sq : (d : ℝ) * (m : ℝ) * (δ m) ^ 2 ≤ c + δ m := by
        have h1 : Real.sqrt ((d : ℝ) * (m : ℝ)) * δ m ≤ Real.sqrt (c + δ m) := by
          have h := mul_le_mul_of_nonneg_left hrec_m (le_of_lt hrtdm_pos)
          have hcancel : Real.sqrt ((d : ℝ) * (m : ℝ)) *
              ((1 / Real.sqrt ((d : ℝ) * (m : ℝ))) * Real.sqrt (c + δ m)) = Real.sqrt (c + δ m) := by
            field_simp [ne_of_gt hrtdm_pos]
          have hcomm : (d : ℝ) + (δ m + ∑ i ∈ Finset.Icc 1 (m - 1), δ i) = c + δ m := by
            dsimp only [c]; ring
          rw [hcomm, hcancel] at h
          exact h
        have hnn_lhs : 0 ≤ Real.sqrt ((d : ℝ) * (m : ℝ)) * δ m :=
          mul_nonneg (le_of_lt hrtdm_pos) (le_of_lt hδ_pos)
        have hsq := mul_self_le_mul_self hnn_lhs h1
        have hcd_nn : 0 ≤ c + δ m := by
          by_contra hneg; push Not at hneg
          have hrt0 : Real.sqrt (c + δ m) = 0 := Real.sqrt_eq_zero_of_nonpos (le_of_lt hneg)
          rw [hrt0] at h1
          have : 0 < Real.sqrt ((d : ℝ) * (m : ℝ)) * δ m := mul_pos hrtdm_pos hδ_pos
          linarith
        rw [Real.mul_self_sqrt hcd_nn] at hsq
        have hdm_sq : Real.sqrt ((d : ℝ) * (m : ℝ)) * Real.sqrt ((d : ℝ) * (m : ℝ)) =
            (d : ℝ) * (m : ℝ) := Real.mul_self_sqrt (le_of_lt hdm_pos)
        nlinarith
      -- Now dm * (δ m)² - δ m ≤ c ≤ dm * B² - B, impossible for δ m > B > 0 and dm ≥ 1!
      have hdiff : (d : ℝ) * (m : ℝ) * (δ m ^ 2 - B ^ 2) ≤ δ m - B := by linarith
      have hfac : (δ m - B) * ((d : ℝ) * (m : ℝ) * (δ m + B) - 1) ≤ 0 := by
        have hid : (δ m - B) * ((d : ℝ) * (m : ℝ) * (δ m + B) - 1) =
            (d : ℝ) * (m : ℝ) * (δ m ^ 2 - B ^ 2) - (δ m - B) := by ring
        linarith
      have h2B : 1 < (d : ℝ) * (m : ℝ) * (2 * B) := by
        have hm2_r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
        have hdmB : (d : ℝ) * (m : ℝ) * B = (m : ℝ) + (d : ℝ) * Real.sqrt (m : ℝ) := by
          dsimp only [B]
          have hrtm_sq : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt (le_of_lt hm_pos)
          field_simp [ne_of_gt hd_pos, ne_of_gt hrtm_pos]
          nlinarith [hrtm_sq]
        have hdm_rt : 0 < (d : ℝ) * Real.sqrt (m : ℝ) := mul_pos hd_pos hrtm_pos
        linarith
      have hB_gt1 : 1 < (d : ℝ) * (m : ℝ) * (δ m + B) := by
        have hmul_lt : (d : ℝ) * (m : ℝ) * (2 * B) < (d : ℝ) * (m : ℝ) * (δ m + B) :=
          mul_lt_mul_of_pos_left (by linarith) hdm_pos
        linarith
      have hpos_prod : 0 < (δ m - B) * ((d : ℝ) * (m : ℝ) * (δ m + B) - 1) :=
        mul_pos (sub_pos.mpr hgt) (sub_pos.mpr hB_gt1)
      linarith

/-- Sec. 6, Proof of Theorem 1.5 (Eq. (32) of `1508.01907v2`): for every `r ≥ 0`,
`min 2 (√(32 r) + r) ≤ 6 √r`. -/
public theorem theorem1_5_eq32_min_bound {r : ℝ} (hr : 0 ≤ r) :
    min 2 (Real.sqrt (32 * r) + r) ≤ 6 * Real.sqrt r := by
  by_cases h : 1 / 9 ≤ r
  · refine le_trans (min_le_left _ _) ?_
    have hrt : 1 / 3 ≤ Real.sqrt r := by
      have := Real.sqrt_le_sqrt h
      rwa [show (1 / 9 : ℝ) = (1 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
    linarith
  · push Not at h
    refine le_trans (min_le_right _ _) ?_
    have hrt_nn : 0 ≤ Real.sqrt r := Real.sqrt_nonneg r
    have hrt_lt : Real.sqrt r < 1 / 3 := by
      have := Real.sqrt_lt_sqrt hr h
      rwa [show (1 / 9 : ℝ) = (1 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
    have hr_le : r ≤ (1 / 3) * Real.sqrt r := by
      have hsq : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr
      nlinarith
    have h32 : Real.sqrt (32 * r) ≤ (17 / 3) * Real.sqrt r := by
      rw [Real.sqrt_mul (by norm_num)]
      have hsqrt32 : Real.sqrt 32 ≤ 17 / 3 := by
        rw [Real.sqrt_le_iff]
        constructor <;> norm_num
      exact mul_le_mul_of_nonneg_right hsqrt32 hrt_nn
    linarith

/-- Sec. 7.3, Proof of Theorem 7.1 (`1508.01907v2`, p. 23): for `0 < r ≤ 1/2` and `2 ℓ < n`,
the derivative sign factor of `L_r(ℓ)` is nonpositive:
`-r ^ ℓ · (1 - r) ^ (n - 1 - ℓ) + r ^ (n - 1 - ℓ) · (1 - r) ^ ℓ ≤ 0`. -/
public theorem theorem7_1_deriv_L_nonpos {r : ℝ} {n l : ℕ}
    (hr0 : 0 < r) (hr1 : r ≤ 1 / 2) (hl : 2 * l < n) :
    -(r ^ l * (1 - r) ^ (n - 1 - l)) + r ^ (n - 1 - l) * (1 - r) ^ l ≤ 0 := by
  have h1mr : r ≤ 1 - r := by linarith
  have hk : l ≤ n - 1 - l := by omega
  have hsplit : n - 1 - l = l + (n - 1 - 2 * l) := by omega
  rw [hsplit, pow_add, pow_add]
  have hr_pow_nn : 0 ≤ r ^ l := pow_nonneg (le_of_lt hr0) l
  have h1mr_pow_nn : 0 ≤ (1 - r) ^ l := pow_nonneg (by linarith) l
  have hpow_le : r ^ (n - 1 - 2 * l) ≤ (1 - r) ^ (n - 1 - 2 * l) :=
    pow_le_pow_left₀ (le_of_lt hr0) h1mr _
  have hmul := mul_le_mul_of_nonneg_left hpow_le (mul_nonneg hr_pow_nn h1mr_pow_nn)
  linarith

/-! ### Source Errata Witnesses (`e001` pp. 19–20 Remarks 7.11 & 7.18; `e002` p. 22 Corollary 7.24) -/

/-- Longest weakly increasing subsequence length of a finite list of naturals whose entries
are all at least `lb` (structurally recursive for kernel evaluation). -/
public def lisLenGe (lb : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs =>
      if lb ≤ x then max (lisLenGe lb xs) (1 + lisLenGe x xs)
      else lisLenGe lb xs

/-- Longest weakly increasing subsequence length of a finite list of naturals. -/
public def lisLen (w : List ℕ) : ℕ := lisLenGe 0 w

/-- Witness for confirmed source erratum `e001` on pp. 19–20 of `1508.01907v2` (Remark 7.11 and
Remark 7.18, which both swap prefix-LIS-domination and suffix-LIS-domination):
Take length-3 binary strings `w' = [1, 2, 1]` and `w = [2, 1, 1]`.
- Their RSK recording tableaux first rows are `Q'₁ = [1, 2]` and `Q₁ = [1, 3]`, satisfying
  `Q'₁[j] ≤ Q₁[j]` for every `j`;
- Their corresponding Dyck paths are `W' = UUD` (step heights `[1, 2, 1]`) and `W = UDU`
  (step heights `[1, 0, 1]`), satisfying `ht(W')[t] ≥ ht(W)[t]` at every step `t`;
- Yet on the suffix starting at position 2, `LIS([2, 1]) = 1 < 2 = LIS([1, 1])`, so `w'` does
  NOT suffix-LIS-dominate `w` (refuting both Remark 7.11 and Remark 7.18; the condition
  characterizes prefix-LIS-domination instead). -/
public theorem erratum_e001_p19_p20_rem7_11_rem7_18_prefix_suffix_swap :
    let Q'row1 : Fin 2 → ℕ := ![1, 2]
    let Qrow1  : Fin 2 → ℕ := ![1, 3]
    let htW'   : Fin 3 → ℕ := ![1, 2, 1]
    let htW    : Fin 3 → ℕ := ![1, 0, 1]
    (∀ j : Fin 2, Q'row1 j ≤ Qrow1 j) ∧
    (∀ t : Fin 3, htW t ≤ htW' t) ∧
    (lisLen [2, 1] < lisLen [1, 1]) := by
  decide

/-- Witness for confirmed source erratum `e002` on p. 22 of `1508.01907v2` (Corollary 7.24):
Corollary 7.24 states the coupling between `SYT_n(= λ₂)` and `SYT_n(≤ λ₂ - 1)` for
`0 ≤ λ₂ ≤ ⌊n / 2⌋` (whereas Theorem 7.20 on p. 20 requires `1 ≤ λ₂ ≤ ⌊n / 2⌋`). At `λ₂ = 0`,
no 2-row standard Young tableau has at most `-1` boxes in its second row (`SYT_n(≤ -1) = ∅`),
so no probability distribution or coupling exists on `SYT_n(≤ -1)`. -/
public theorem erratum_e002_p22_cor7_24_empty_syt_at_zero :
    (∀ n : ℕ, 2 ≤ n → (0 : ℕ) ≤ n / 2) ∧
    (∀ k : ℕ, ¬ ((k : ℤ) ≤ (0 : ℤ) - 1)) := by
  exact ⟨fun n _ => Nat.zero_le _, fun k hk => by omega⟩

end QatlibQuantumMeasurement.Papers.EffQST15
