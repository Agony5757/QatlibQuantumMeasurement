module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Efficient quantum tomography II

Algebraic and analytic core of O'Donnell and Wright, *Efficient quantum tomography II*
(arXiv:1612.00034v1): the Hellinger-squared, fidelity, infidelity, and Bures relations, the
comparison of the KL and chi-squared divergences, the `min {1, alpha d}` Schur-Weyl bounds,
and the `O(d^2 / eps)` and `O(k d / eps)` sample-complexity scalings of Theorems 1.7, 1.9,
1.10, 1.16, and 1.18.
-/

namespace QatlibQuantumMeasurement.Papers.EffQSTII16

/-- A probability vector on the alphabet `Fin d`. -/
public def IsProbVec {d : ℕ} (p : Fin d → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

/-- A probability vector on `Fin d` with strictly positive entries. -/
public def IsStrictProbVec {d : ℕ} (p : Fin d → ℝ) : Prop :=
  (∀ i, 0 < p i) ∧ ∑ i, p i = 1

/-- The quantity `nu k = min {1, alpha k * d}` of Theorem 1.4. -/
public def nu (alpha : ℝ) (d : ℕ) : ℝ :=
  min 1 (alpha * (d : ℝ))

/-- Hellinger-squared distance between two distributions on `Fin d`. -/
public noncomputable def hellingerSq {d : ℕ} (p q : Fin d → ℝ) : ℝ :=
  ∑ i, (Real.sqrt (p i) - Real.sqrt (q i)) ^ 2

/-- Bhattacharyya coefficient, the fidelity of two distributions on `Fin d`. -/
public noncomputable def bhattacharyya {d : ℕ} (p q : Fin d → ℝ) : ℝ :=
  ∑ i, Real.sqrt (p i * q i)

/-- Infidelity `1 - F` for the fidelity `F = bhattacharyya p q`. -/
public noncomputable def infidelity {d : ℕ} (p q : Fin d → ℝ) : ℝ :=
  1 - bhattacharyya p q

/-- Squared Bures distance `2 - 2 sqrt F` as a function of the fidelity `F`. -/
public noncomputable def buresDistanceSq (F : ℝ) : ℝ :=
  2 - 2 * Real.sqrt F

/-- Kullback-Leibler divergence of `p` from `q`, in nats. -/
public noncomputable def klDiv {d : ℕ} (p q : Fin d → ℝ) : ℝ :=
  ∑ i, p i * Real.log (p i / q i)

/-- Chi-squared divergence `sum (p - q)^2 / q`. -/
public noncomputable def chiSq {d : ℕ} (p q : Fin d → ℝ) : ℝ :=
  ∑ i, (p i - q i) ^ 2 / q i

/-- The empirical Young diagram estimator `lam / n` of the spectrum. -/
public noncomputable def eydEstimate {d : ℕ} (lam : Fin d → ℝ) (n : ℝ) : Fin d → ℝ :=
  fun i => lam i / n

/-- The copy count `d^2 / eps` of Theorem 1.16. -/
public noncomputable def spectrumSampleComplexity (d : ℕ) (eps : ℝ) : ℝ :=
  (d : ℝ) ^ 2 / eps

/-- The copy count `46 k d / eps` induced by the bound of Theorem 1.10. -/
public noncomputable def truncatedHellingerSampleComplexity (k d : ℕ) (eps : ℝ) : ℝ :=
  46 * (k : ℝ) * (d : ℝ) / eps

/-- The copy count `46 k / eps` induced by the bound of Theorem 1.9. -/
public noncomputable def truncatedL2SampleComplexity (k : ℕ) (eps : ℝ) : ℝ :=
  46 * (k : ℝ) / eps

/-- `lam` is a partition of `n` with at most `d` rows. -/
public def IsPartitionOf {d : ℕ} (lam : Fin d → ℕ) (n : ℕ) : Prop :=
  (∀ i j : Fin d, i ≤ j → lam j ≤ lam i) ∧ ∑ i, lam i = n

/-- The pointwise Hellinger identity `(sqrt p - sqrt q)^2 = p + q - 2 sqrt (p q)` for
nonnegative `p` and `q`, the algebraic core of the Hellinger-squared and fidelity relation of
Section 2. -/
public theorem hellingerSq_term {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (Real.sqrt p - Real.sqrt q) ^ 2 = p + q - 2 * Real.sqrt (p * q) := by
  rw [sub_sq, Real.sq_sqrt hp, Real.sq_sqrt hq, Real.sqrt_mul hp]
  ring

/-- The Hellinger-squared distance is twice the infidelity, `d_H^2 = 2 (1 - F)`, the
identification of quantum Hellinger-squared distance with infidelity up to a factor of two
used in Theorem 1.17 and Section 2. -/
public theorem hellingerSq_eq_two_mul_infidelity {d : ℕ} (p q : Fin d → ℝ)
    (hp : IsProbVec p) (hq : IsProbVec q) :
    hellingerSq p q = 2 * infidelity p q := by
  obtain ⟨hp0, hp1⟩ := hp
  obtain ⟨hq0, hq1⟩ := hq
  unfold hellingerSq infidelity bhattacharyya
  rw [show (∑ i, (Real.sqrt (p i) - Real.sqrt (q i)) ^ 2)
      = ∑ i, (p i + q i - 2 * Real.sqrt (p i * q i)) from
    Finset.sum_congr rfl (fun i _ => hellingerSq_term (hp0 i) (hq0 i))]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hp1, hq1]
  ring

/-- The Hellinger-squared distance is the squared Bures distance `2 - 2 sqrt F` evaluated at
the squared fidelity `F = (sum sqrt (p q))^2` (Section 2). -/
public theorem hellingerSq_eq_buresDistanceSq {d : ℕ} (p q : Fin d → ℝ)
    (hp : IsProbVec p) (hq : IsProbVec q) :
    hellingerSq p q = buresDistanceSq (bhattacharyya p q ^ 2) := by
  rw [hellingerSq_eq_two_mul_infidelity p q hp hq]
  have hB : 0 ≤ bhattacharyya p q := by
    unfold bhattacharyya
    exact Finset.sum_nonneg (fun i _ => Real.sqrt_nonneg (p i * q i))
  unfold buresDistanceSq infidelity
  rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hB]
  ring

/-- The Hellinger-squared distance is nonnegative. -/
public theorem hellingerSq_nonneg {d : ℕ} (p q : Fin d → ℝ) : 0 ≤ hellingerSq p q := by
  unfold hellingerSq
  exact Finset.sum_nonneg (fun i _ => sq_nonneg _)

/-- For probability vectors the Hellinger-squared distance is at most `2`, its maximal value
on the simplex (Section 2). -/
public theorem hellingerSq_le_two {d : ℕ} (p q : Fin d → ℝ) (hp : IsProbVec p)
    (hq : IsProbVec q) : hellingerSq p q ≤ 2 := by
  rw [hellingerSq_eq_two_mul_infidelity p q hp hq]
  have hB : 0 ≤ bhattacharyya p q := by
    unfold bhattacharyya
    exact Finset.sum_nonneg (fun i _ => Real.sqrt_nonneg (p i * q i))
  unfold infidelity
  linarith

/-- For a fidelity `0 ≤ F ≤ 1`, the squared Bures distance `2 - 2 sqrt F` is nonnegative
(Section 2). -/
public theorem buresDistanceSq_nonneg {F : ℝ} (hF0 : 0 ≤ F) (hF1 : F ≤ 1) :
    0 ≤ buresDistanceSq F := by
  unfold buresDistanceSq
  have hsq : (Real.sqrt F) ^ 2 = F := Real.sq_sqrt hF0
  have hnn : 0 ≤ Real.sqrt F := Real.sqrt_nonneg F
  nlinarith [sq_nonneg (Real.sqrt F - 1)]

/-- The squared Bures distance `2 - 2 sqrt F` is at most `2`. -/
public theorem buresDistanceSq_le_two (F : ℝ) : buresDistanceSq F ≤ 2 := by
  unfold buresDistanceSq
  have hnn : 0 ≤ Real.sqrt F := Real.sqrt_nonneg F
  linarith

/-- The pointwise estimate `p log (p / q) <= (p - q)^2 / q + (p - q)`, obtained from
`log x <= x - 1`, underlying the KL and chi-squared comparison of Section 2. -/
public theorem kl_term_le_chiSq_term {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    p * Real.log (p / q) ≤ (p - q) ^ 2 / q + (p - q) := by
  have hlog : Real.log (p / q) ≤ p / q - 1 := Real.log_le_sub_one_of_pos (div_pos hp hq)
  have hmul : p * Real.log (p / q) ≤ p * (p / q - 1) :=
    mul_le_mul_of_nonneg_left hlog (le_of_lt hp)
  have hid : p * (p / q - 1) = (p - q) ^ 2 / q + (p - q) := by
    have hq0 : q ≠ 0 := ne_of_gt hq
    field_simp [hq0]; ring
  linarith

/-- The chi-squared divergence dominates the KL divergence, `d_KL(p, q) <= d_chiSq(p, q)`,
which transfers the `d^2 / n` bound of Theorem 1.7 between these distance measures. -/
public theorem klDiv_le_chiSq {d : ℕ} (p q : Fin d → ℝ) (hp : IsStrictProbVec p)
    (hq : IsStrictProbVec q) : klDiv p q ≤ chiSq p q := by
  obtain ⟨hp0, hp1⟩ := hp
  obtain ⟨hq0, hq1⟩ := hq
  calc klDiv p q = ∑ i, p i * Real.log (p i / q i) := rfl
    _ ≤ ∑ i, ((p i - q i) ^ 2 / q i + (p i - q i)) :=
        Finset.sum_le_sum (fun i _ => kl_term_le_chiSq_term (hp0 i) (hq0 i))
    _ = (∑ i, (p i - q i) ^ 2 / q i) + ∑ i, (p i - q i) := by
        rw [Finset.sum_add_distrib]
    _ = chiSq p q + ((∑ i, p i) - ∑ i, q i) := by
        rw [Finset.sum_sub_distrib]; rfl
    _ = chiSq p q := by
        rw [hp1, hq1]
        ring

/-- The chi-squared divergence is nonnegative whenever the reference distribution is
entrywise nonnegative (Section 2). -/
public theorem chiSq_nonneg {d : ℕ} (p q : Fin d → ℝ) (hq : ∀ i, 0 ≤ q i) :
    0 ≤ chiSq p q := by
  unfold chiSq
  exact Finset.sum_nonneg (fun i _ => div_nonneg (sq_nonneg _) (hq i))

/-- Theorem 1.4: `nu k = min {1, alpha k d}` is at most `1`. -/
public theorem nu_le_one (alpha : ℝ) (d : ℕ) : nu alpha d ≤ 1 :=
  min_le_left _ _

/-- Theorem 1.4: `nu k = min {1, alpha k d}` is at most `alpha k d`, so it upper bounds
`alpha k d_k` for every multiplicity `d_k <= d`. -/
public theorem nu_le_alpha_mul (alpha : ℝ) (d : ℕ) : nu alpha d ≤ alpha * (d : ℝ) :=
  min_le_right _ _

/-- If `n >= C m / eps` then `C m / n <= eps`, the step converting the distance bounds of
Theorems 1.7, 1.9, and 1.10 into the copy counts of Theorems 1.16 and 1.18. -/
public theorem sampleComplexity_div_le {C m eps n : ℝ} (heps : 0 < eps) (hn : 0 < n)
    (h : C * m / eps ≤ n) : C * m / n ≤ eps := by
  rw [div_le_iff₀ heps] at h
  rw [div_le_iff₀ hn]
  linarith

/-- The algebraic copy-count conversion in Theorem 1.16: the bound `d^2/n` drops below
`eps` at the stated copy count. -/
public theorem spectrum_learning_copies (d : ℕ) {eps n : ℝ} (heps : 0 < eps) (hn : 0 < n)
    (h : spectrumSampleComplexity d eps ≤ n) : (d : ℝ) ^ 2 / n ≤ eps := by
  unfold spectrumSampleComplexity at h
  simpa using sampleComplexity_div_le (C := 1) (m := (d : ℝ) ^ 2) heps hn (by simpa using h)

/-- For the copy count in Theorem 1.18, the top-k bound from Theorem 1.10 is at most `eps`. -/
public theorem top_k_hellinger_learning_copies (k d : ℕ) {eps n : ℝ} (heps : 0 < eps)
    (hn : 0 < n) (h : truncatedHellingerSampleComplexity k d eps ≤ n) :
    46 * (k : ℝ) * (d : ℝ) / n ≤ eps := by
  unfold truncatedHellingerSampleComplexity at h
  exact sampleComplexity_div_le (C := 46 * (k : ℝ)) (m := (d : ℝ)) heps hn h

/-- For the copy count in Theorem 1.18, the top-k bound from Theorem 1.9 is at most `eps`. -/
public theorem top_k_l2_learning_copies (k : ℕ) {eps n : ℝ} (heps : 0 < eps) (hn : 0 < n)
    (h : truncatedL2SampleComplexity k eps ≤ n) : 46 * (k : ℝ) / n ≤ eps := by
  unfold truncatedL2SampleComplexity at h
  simpa using sampleComplexity_div_le (C := 46 * (k : ℝ)) (m := 1) heps hn (by simpa using h)

/-- The coordinate identity `(l / n - a)^2 = (l - a n)^2 / n^2` behind the empirical Young
diagram estimator of Theorem 1.6. -/
public theorem eyd_sq_error_eq {l a n : ℝ} (hn : n ≠ 0) :
    (l / n - a) ^ 2 = (l - a * n) ^ 2 / n ^ 2 := by
  field_simp [hn]

/-- The empirical Young diagram estimator of an entrywise nonnegative diagram is entrywise
nonnegative. -/
public theorem eydEstimate_nonneg {d : ℕ} (lam : Fin d → ℝ) {n : ℝ} (hn : 0 < n)
    (hlam : ∀ i, 0 ≤ lam i) : ∀ i, 0 ≤ eydEstimate lam n i := by
  intro i
  unfold eydEstimate
  exact div_nonneg (hlam i) (le_of_lt hn)

/-- The EYD estimator `lam / n` of a diagram of total mass `n` is a probability vector, as
required of the Schur-Weyl spectrum estimator of Section 1.3. -/
public theorem eyd_sum_eq_one {d : ℕ} (lam : Fin d → ℝ) {n : ℝ} (hn : n ≠ 0)
    (h : ∑ i, lam i = n) : ∑ i, eydEstimate lam n i = 1 := by
  unfold eydEstimate
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, h]
  exact mul_inv_cancel₀ hn

/-- Summing the coordinate mean-squared error bound of Theorem 1.5 with `nu k <= 1` gives a
total squared error of at most `d n`. -/
public theorem mse_sum_le {d : ℕ} (lam alpha nu : Fin d → ℝ) {n : ℝ} (hn : 0 ≤ n)
    (hnu : ∀ i, nu i ≤ 1) (h : ∀ i, (lam i - alpha i * n) ^ 2 ≤ n * nu i) :
    ∑ i, (lam i - alpha i * n) ^ 2 ≤ (d : ℝ) * n := by
  calc ∑ i, (lam i - alpha i * n) ^ 2 ≤ ∑ i, n * nu i :=
        Finset.sum_le_sum (fun i _ => h i)
    _ ≤ ∑ i, n * 1 := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hnu i) hn)
    _ = (d : ℝ) * n := by simp

/-- Theorem 1.6: under the coordinate bound of Theorem 1.5 with `nu k <= 1`, the empirical
Young diagram estimator satisfies `sum (lam_i / n - alpha_i)^2 <= d / n`. -/
public theorem spectrum_l2_error_le {d : ℕ} (lam alpha nu : Fin d → ℝ) {n : ℝ} (hn : 0 < n)
    (hnu : ∀ i, nu i ≤ 1) (h : ∀ i, (lam i - alpha i * n) ^ 2 ≤ n * nu i) :
    ∑ i, (eydEstimate lam n i - alpha i) ^ 2 ≤ (d : ℝ) / n := by
  unfold eydEstimate
  have hn0 : n ≠ 0 := ne_of_gt hn
  have hsum : ∑ i, (lam i / n - alpha i) ^ 2
      = (∑ i, (lam i - alpha i * n) ^ 2) / n ^ 2 := by
    rw [show (∑ i, (lam i / n - alpha i) ^ 2)
        = ∑ i, (lam i - alpha i * n) ^ 2 / n ^ 2 from
      Finset.sum_congr rfl (fun i _ => eyd_sq_error_eq (l := lam i) (a := alpha i) hn0)]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul]
  rw [hsum]
  have hbound : ∑ i, (lam i - alpha i * n) ^ 2 ≤ (d : ℝ) * n :=
    mse_sum_le lam alpha nu (le_of_lt hn) hnu h
  have hn2 : 0 < n ^ 2 := pow_pos hn 2
  rw [div_le_iff₀ hn2]
  have hdn : (d : ℝ) / n * n ^ 2 = (d : ℝ) * n := by
    field_simp [hn0]
  rw [hdn]
  exact hbound

/-- The arithmetic-geometric mean inequality `2 sqrt (x y) <= x + y` for nonnegative `x` and
`y`, the estimate behind the geometric-mean term `Z_2` of Theorem 1.19. -/
public theorem two_mul_sqrt_le_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    2 * Real.sqrt (x * y) ≤ x + y := by
  rw [Real.sqrt_mul hx]
  nlinarith [sq_nonneg (Real.sqrt x - Real.sqrt y), Real.sq_sqrt hx, Real.sq_sqrt hy]

/-- Theorem 1.8: the constant `1.5` obtained from Theorem 1.4 improves the `1.92` of the
earlier truncated total-variation bound, for every `k >= 0` and `n > 0`. -/
public theorem tv_constant_improvement {k n : ℝ} (hk : 0 ≤ k) (hn : 0 < n) :
    (1.5 * k + 0.5) / n ≤ (1.92 * k + 0.5) / n := by
  exact div_le_div_of_nonneg_right (by linarith) hn.le

/-- The first row of a partition of `n` is at most `n`; for the Young diagram
`lam = shRSK(w)` of a word of length `n` this is the easy half of Schensted's theorem
`lam_1 = LIS(w)` from Definition 1.1. -/
public theorem firstRow_le_total {d n : ℕ} (hd : 0 < d) (lam : Fin d → ℕ)
    (h : IsPartitionOf lam n) : lam ⟨0, hd⟩ ≤ n := by
  obtain ⟨-, hsum⟩ := h
  have hmem : (⟨0, hd⟩ : Fin d) ∈ Finset.univ := Finset.mem_univ _
  have hle : lam ⟨0, hd⟩ ≤ ∑ i, lam i := by
    simpa using Finset.single_le_sum (s := Finset.univ) (f := lam)
      (fun i _ => Nat.zero_le (lam i)) hmem
  omega

end QatlibQuantumMeasurement.Papers.EffQSTII16
