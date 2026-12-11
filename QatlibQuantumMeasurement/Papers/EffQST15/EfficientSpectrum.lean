module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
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

end QatlibQuantumMeasurement.Papers.EffQST15
