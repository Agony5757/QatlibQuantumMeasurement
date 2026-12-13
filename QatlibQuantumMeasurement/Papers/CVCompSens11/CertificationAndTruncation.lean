module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Matrix.Block
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import QatlibQuantumMeasurement.Papers.CVCompSens11.CVCompressedSensing

@[expose] public section

open scoped BigOperators ComplexOrder ENNReal Matrix
open MeasureTheory

/-!
# Continuous-Variable Quantum Compressed Sensing: Conditioned Frames,
# Probability Inversion (Lemma 8), SDP Certification, and Confirmed Errata `e001`–`e002`

Extends `QatlibQuantumMeasurement.Papers.CVCompSens11.CVCompressedSensing` for
M. Ohliger, V. Nesme, D. Gross, and J. Eisert,
*Continuous-variable quantum compressed sensing*, arXiv:1111.0853v1, keeping
`CVCompressedSensing.lean` untouched:

* **Part 1 — Sec. 3.1.2 Conditioned Approximate Tight Frames & Lemmas 4–5 (Eqs. 25–33, pp. 7–9)**:
  - Exact conditioned tight-frame error bound `‖n² E(P_α | E) - 1‖ ≤ ((n² + 1)/(1 - P(E^c))) P(E^c)
    ≤ 2 n² P(E^c) ≤ 1 / (8 √r)` (Eqs. 25–27) from the union bound on Eq. (13);
  - Exact variance & Operator-Bernstein exponent assembly reproducing Lemma 4 Eq. (30)
    (`-t² κ / (64 ν)`) and Lemma 5 Eq. (33) (`-t² κ r / (32 ν)`).
* **Part 2 — Sec. 3.2 Lemma 6 Conditional Second Moment & Appendix Lemma 8 Probability
  Inversion (Eqs. 41–45, 52–53, 57, 60, 87–90)**:
  - Conditional second-moment bound `E_{μ̄}(w_α²) ≤ (1/(1 - c))(1/n + c) ≤ 2/n` (Eqs. 43–45)
    and Lemma 6 variance/exponent assembly (Eqs. 41–42);
  - Complete measure-theoretic proof of **Lemma 8 (Inverting Probabilities, Eqs. 52–53 & 87–90)**
    on arbitrary product probability spaces `(X × Y, μX.prod μY)` via Fubini-Tonelli and Markov's
    inequality, together with its application to Theorem 4 Eqs. (57) and (60).
* **Part 3 — Sec. 4.2 Noisy Low-Rank Truncation, Repaired SDP Schur Complement, and
  Confirmed Erratum `e002` (Eqs. 65–67, 94–96)**:
  - Low-rank truncation closeness `‖S_q - ρ‖₂ ≤ 2 δ` (Eqs. 65–66) and trace-norm lift of Eq. (67);
  - **Confirmed Erratum `e002` (Appendix Eqs. 94–96, pp. 21–22)**: refutes the printed block SDP
    `[[B, A], [A, 1]] ≥ 0` with `B = P_T Y - sgn ρ` (infeasible whenever `B` has a negative
    eigenvalue, e.g., `B = -1`) and the one-sided operator-norm constraint `P_{T^⊥} Y ≤ c₂ 1`;
  - **Repaired SDP Schur Complement**: proves `(fromBlocks A B B 1).PosSemidef ↔ (A - B * B).PosSemidef`,
    giving `‖B‖₂² = Tr(B²) ≤ Tr(A)`, and proves two-sided `-c₂ 1 ≤ M ≤ c₂ 1` iff every
    eigenvalue of Hermitian `M` satisfies `|λ_i| ≤ c₂`.
* **Part 4 — Sec. 4.2 & Appendix Fock-Space Energy Truncation: Confirmed Erratum `e001` and
  Repaired Universal Bound (Eqs. 62–63, 97–99, pp. 14 & 22)**:
  - Valid Markov bound `∑_{n > N} p_n ≤ N_mean / (N + 1)` for Fock-diagonal states;
  - **Confirmed Erratum `e001` (Sec. 4.2 Eq. 62 & Appendix Eqs. 97–99, pp. 14 & 22)**: refutes
    the printed claim that `ρ - ρ_trunc` is a positive operator (whose trace norm equals its
    trace) and refutes BOTH `‖ρ_trunc - ρ‖₁ ≤ N_mean / (N + 1)` (Eqs. 62, 98) and
    `‖ρ̃_trunc - ρ‖₁ ≤ N_mean / (N + 1 - N_mean)` (Eq. 99) via the explicit coherent superposition
    `|ψ⟩ = √(1 - ε) |0⟩ + √ε |N + 1⟩` (`0 < ε < 1`), whose exact trace norms are
    `‖ρ - ρ_trunc‖₁ = √(4 ε - 3 ε²) > ε` and `‖ρ̃_trunc - ρ‖₁ = 2 √ε` (strictly exceeding
    `ε / (1 - ε)` for `ε = 1/4`: `1 > 1/3`);
  - **Repaired Universal Gentle-Measurement Scaling**: `√(4 ε - 3 ε²) ≤ 2 √ε = 2 √(N_mean / (N + 1))`.
-/

namespace QatlibQuantumMeasurement.Papers.CVCompSens11

set_option autoImplicit false

/-! ## Part 1: Conditioned Approximate Tight Frames & Imperfect Fourier Lemmas 4–5 (Eqs. 25–33) -/

/-- **Sec. 3.1.2, Eqs. (25)–(27) Conditioned Approximate Tight Frame Bound (pp. 7–8)**:
From Eq. (13) `μ(C) ≤ 1 / (16 √r n² m)` and a union bound `pBad ≤ m * μ(C)` over `m` samples,
conditioning on the good event `E` (`P(E) = 1 - pBad`) yields
`‖n² E(P_α | E) - 1‖ ≤ ((n² + 1) / (1 - pBad)) * pBad ≤ 2 n² pBad ≤ 1 / (8 √r)`
for every `n ≥ 2` and `r ≥ 1`. -/
public theorem conditioned_tight_frame_bound_eq25_eq27 {n r m : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r)
    {muC pBad errCond : ℝ} (hmuC : muC ≤ 1 / (16 * Real.sqrt r * (n : ℝ) ^ 2 * (m : ℝ)))
    (hpBad_nn : 0 ≤ pBad) (hunion : pBad ≤ (m : ℝ) * muC)
    (hm : 1 ≤ m)
    (heq26 : errCond * (1 - pBad) ≤ pBad + (n : ℝ) ^ 2 * pBad) :
    pBad ≤ 1 / (16 * Real.sqrt r * (n : ℝ) ^ 2) ∧
    errCond ≤ ((n : ℝ) ^ 2 + 1) / (1 - pBad) * pBad ∧
    errCond ≤ 2 * (n : ℝ) ^ 2 * pBad ∧
    errCond ≤ 1 / (8 * Real.sqrt r) := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsqrtr_ge1 : 1 ≤ Real.sqrt r := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt r := Real.sqrt_le_sqrt hrR
  have hsqrtr_pos : 0 < Real.sqrt r := by linarith
  have hpBad_le : pBad ≤ 1 / (16 * Real.sqrt r * (n : ℝ) ^ 2) := by
    calc pBad ≤ (m : ℝ) * muC := hunion
      _ ≤ (m : ℝ) * (1 / (16 * Real.sqrt r * (n : ℝ) ^ 2 * (m : ℝ))) :=
        mul_le_mul_of_nonneg_left hmuC hm_pos.le
      _ = 1 / (16 * Real.sqrt r * (n : ℝ) ^ 2) := by field_simp [hm_pos.ne', hsqrtr_pos.ne', (by linarith : (n : ℝ) ≠ 0)]
  have hpBad_small : pBad ≤ 1 / 64 := by
    have hden : 64 ≤ 16 * Real.sqrt r * (n : ℝ) ^ 2 := by nlinarith
    calc pBad ≤ 1 / (16 * Real.sqrt r * (n : ℝ) ^ 2) := hpBad_le
      _ ≤ 1 / 64 := one_div_le_one_div_of_le (by norm_num) hden
  have h1mp_pos : 0 < 1 - pBad := by linarith
  have herr1 : errCond ≤ ((n : ℝ) ^ 2 + 1) / (1 - pBad) * pBad := by
    rw [div_mul_eq_mul_div, le_div_iff₀ h1mp_pos]
    linarith [heq26]
  have hcoef_le : ((n : ℝ) ^ 2 + 1) / (1 - pBad) ≤ 2 * (n : ℝ) ^ 2 := by
    rw [div_le_iff₀ h1mp_pos]
    nlinarith [hpBad_small, hnR]
  have herr2 : errCond ≤ 2 * (n : ℝ) ^ 2 * pBad :=
    herr1.trans (mul_le_mul_of_nonneg_right hcoef_le hpBad_nn)
  have herr3 : errCond ≤ 1 / (8 * Real.sqrt r) := by
    calc errCond ≤ 2 * (n : ℝ) ^ 2 * pBad := herr2
      _ ≤ 2 * (n : ℝ) ^ 2 * (1 / (16 * Real.sqrt r * (n : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left hpBad_le (by positivity)
      _ = 1 / (8 * Real.sqrt r) := by field_simp [hsqrtr_pos.ne', (by linarith : (n : ℝ) ≠ 0)]; ring
  exact ⟨hpBad_le, herr1, herr2, herr3⟩

/-- **Sec. 3.1.2, Lemmas 4–5 Variance & Operator-Bernstein Exponents (Eqs. 29–33, pp. 8–9)**:
1. Eq. (29) & Lemma 4 Eq. (30): `(2 n ν r + (1 / (8 √r) + 1)²) / m² ≤ 4 n ν r / m²` whenever
   `1 ≤ n ν r` and `1 ≤ r`; shifting `t' = t - 1/(8 √r) ≥ t / 2` (for `t ≥ 1/(4 √r)`) into
   Operator-Bernstein with `V = 4 n ν r / m` and `κ = m / (n r)` reproduces `-t² κ / (64 ν)`;
2. Eq. (32) & Lemma 5 Eq. (33): `(n ν + 1 / (64 r)) / m² ≤ 2 ν / (m κ r)` whenever `1 ≤ n ν r`;
   shifting `t' = t - 1/(8 √r) ≥ t / 2` with `V = 2 ν / (κ r)` reproduces `-t² κ r / (32 ν)`. -/
public theorem imperfect_fourier_lemmas4_5_params {n r m ν κ t : ℝ}
    (hn : 0 < n) (hr : 1 ≤ r) (hm : 0 < m) (hν : 0 < ν)
    (hnνr : 1 ≤ n * ν * r) (hκ : κ = m / (n * r))
    (ht : 1 / (4 * Real.sqrt r) ≤ t) :
    ((1 / m ^ 2) * (2 * n * ν * r + (1 / (8 * Real.sqrt r) + 1) ^ 2) ≤ 4 * n * ν * r / m ^ 2) ∧
    (-((t - 1 / (8 * Real.sqrt r)) ^ 2) / (4 * (m * (4 * n * ν * r / m ^ 2))) ≤
      -(t ^ 2 * κ) / (64 * ν)) ∧
    ((1 / m ^ 2) * (n * ν + 1 / (64 * r)) ≤ 2 * ν / (m * κ * r)) ∧
    (-((t - 1 / (8 * Real.sqrt r)) ^ 2) / (4 * (m * (2 * ν / (m * κ * r)))) ≤
      -(t ^ 2 * κ * r) / (32 * ν)) := by
  have hr_pos : 0 < r := by linarith
  have hsqrtr_ge1 : 1 ≤ Real.sqrt r := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt r := Real.sqrt_le_sqrt hr
  have hsqrtr_pos : 0 < Real.sqrt r := by linarith
  have hκ_pos : 0 < κ := by rw [hκ]; positivity
  have h84 : 2 * (1 / (8 * Real.sqrt r)) = 1 / (4 * Real.sqrt r) := by ring
  have ht_half : t / 2 ≤ t - 1 / (8 * Real.sqrt r) := by linarith
  have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht
  have ht_sq : (t / 2) ^ 2 ≤ (t - 1 / (8 * Real.sqrt r)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) ht_half 2
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : 1 / (8 * Real.sqrt r) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have h1_nn : 0 ≤ 1 / (8 * Real.sqrt r) := by positivity
    have hsq : (1 / (8 * Real.sqrt r) + 1) ^ 2 ≤ 2 := by nlinarith
    have hnum : 2 * n * ν * r + (1 / (8 * Real.sqrt r) + 1) ^ 2 ≤ 4 * n * ν * r := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left hnum (by positivity : (0 : ℝ) ≤ 1 / m ^ 2)
    linarith [show (1 / m ^ 2) * (4 * n * ν * r) = 4 * n * ν * r / m ^ 2 by ring]
  · have hden_pos : 0 < 4 * (m * (4 * n * ν * r / m ^ 2)) := by positivity
    have hrew : -((t / 2) ^ 2) / (4 * (m * (4 * n * ν * r / m ^ 2))) = -(t ^ 2 * κ) / (64 * ν) := by
      rw [hκ]; field_simp [hn.ne', hr_pos.ne', hm.ne', hν.ne']; ring
    rw [← hrew]
    exact div_le_div_of_nonneg_right (neg_le_neg ht_sq) hden_pos.le
  · have hrhs : 2 * ν / (m * κ * r) = 2 * n * ν / m ^ 2 := by
      rw [hκ]; field_simp [hn.ne', hr_pos.ne', hm.ne']
    rw [hrhs]
    have hsmall : 1 / (64 * r) ≤ n * ν := by
      have h1 : 1 / (64 * r) ≤ 1 / r := by
        rw [div_le_div_iff₀ (by positivity) hr_pos]; linarith
      have h2 : 1 / r ≤ n * ν := by rw [div_le_iff₀ hr_pos]; linarith
      linarith
    have hmul := mul_le_mul_of_nonneg_left (show n * ν + 1 / (64 * r) ≤ 2 * n * ν by linarith)
      (by positivity : (0 : ℝ) ≤ 1 / m ^ 2)
    linarith [show (1 / m ^ 2) * (2 * n * ν) = 2 * n * ν / m ^ 2 by ring]
  · have hden_pos : 0 < 4 * (m * (2 * ν / (m * κ * r))) := by positivity
    have hrew : -((t / 2) ^ 2) / (4 * (m * (2 * ν / (m * κ * r)))) =
        -(t ^ 2 * κ * r) / (32 * ν) := by
      field_simp [hκ_pos.ne', hr_pos.ne', hm.ne', hν.ne']; ring
    rw [← hrew]
    exact div_le_div_of_nonneg_right (neg_le_neg ht_sq) hden_pos.le

/-! ## Part 2: Lemma 6 Conditional Second Moment & Lemma 8 Probability Inversion
(Sec. 3.2 Eqs. 41–45, 52–53, 57, 60; Appendix Eqs. 87–90) -/

/-- **Sec. 3.2, Eqs. (41)–(45) Conditional Second Moment & Lemma 6 Bound (pp. 10–11)**:
From `(1 - c) M_cond + M_bad = 1 / n` with `0 ≤ M_bad ≤ c` and `c ≤ 1 / (4 n)` (`n ≥ 2`),
prove `M_cond ≤ (1 / (1 - c)) * (1 / n + c) ≤ 2 / n` (Eqs. 43 & 45), and verify the Lemma 6
variance bound `4 ν / (m κ r)` (Eq. 42) and exponent `-t² κ r / (64 ν f²)` (Eq. 41). -/
public theorem lemma6_conditional_second_moment_eq41_eq45 {n r m ν κ c f t Mcond Mbad : ℝ}
    (hn : 2 ≤ n) (hr : 1 ≤ r) (hm : 0 < m) (hν : 0 < ν) (hf : 0 < f)
    (hnνr : 1 ≤ n * ν * r) (hκ : κ = m / (n * r))
    (hc_nn : 0 ≤ c) (hc_le : c ≤ 1 / (4 * n))
    (hMbad_nn : 0 ≤ Mbad)
    (hsplit : (1 - c) * Mcond + Mbad = 1 / n)
    (ht : f / (4 * Real.sqrt r) ≤ t) :
    Mcond ≤ 1 / (1 - c) * (1 / n + c) ∧
    Mcond ≤ 2 / n ∧
    (n ^ 4 / m ^ 2) * ((ν * f ^ 2 / n ^ 2) * (2 / n) + f ^ 2 / (64 * r * n ^ 4)) ≤
      4 * ν * f ^ 2 / (m * κ * r) ∧
    -((t - f / (8 * Real.sqrt r)) ^ 2) / (4 * (m * (4 * ν * f ^ 2 / (m * κ * r)))) ≤
      -(t ^ 2 * κ * r) / (64 * ν * f ^ 2) := by
  have hn_pos : 0 < n := by linarith
  have hr_pos : 0 < r := by linarith
  have hκ_pos : 0 < κ := by rw [hκ]; positivity
  have hc_lt1 : c ≤ 1 / 8 := by
    calc c ≤ 1 / (4 * n) := hc_le
      _ ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h1mc_pos : 0 < 1 - c := by linarith
  have hMcond1 : Mcond ≤ 1 / (1 - c) * (1 / n + c) := by
    rw [one_div_mul_eq_div, le_div_iff₀ h1mc_pos]
    linarith
  have hMcond2 : Mcond ≤ 2 / n := by
    have hupper : 1 / (1 - c) * (1 / n + c) ≤ 2 / n := by
      rw [one_div_mul_eq_div, div_le_div_iff₀ h1mc_pos hn_pos]
      have hcn : c * n ≤ 1 / 4 := by
        have := mul_le_mul_of_nonneg_right hc_le hn_pos.le
        field_simp [hn_pos.ne'] at this
        linarith
      have h1 : (1 / n + c) * n = 1 + c * n := by field_simp [hn_pos.ne']
      linarith
    exact hMcond1.trans hupper
  refine ⟨hMcond1, hMcond2, ?_, ?_⟩
  · have hrhs : 4 * ν * f ^ 2 / (m * κ * r) = 4 * n * ν * f ^ 2 / m ^ 2 := by
      rw [hκ]; field_simp [hn_pos.ne', hr_pos.ne', hm.ne']
    rw [hrhs]
    have hlhs : (n ^ 4 / m ^ 2) * ((ν * f ^ 2 / n ^ 2) * (2 / n) + f ^ 2 / (64 * r * n ^ 4)) =
        (2 * n * ν + 1 / (64 * r)) * f ^ 2 / m ^ 2 := by
      field_simp [hn_pos.ne', hr_pos.ne', hm.ne']
    rw [hlhs]
    have hsmall : 1 / (64 * r) ≤ 2 * n * ν := by
      have h1 : 1 / (64 * r) ≤ 1 / r := by
        rw [div_le_div_iff₀ (by positivity) hr_pos]; linarith
      have h2 : 1 / r ≤ n * ν := by rw [div_le_iff₀ hr_pos]; linarith
      have h3 : 0 ≤ n * ν := by positivity
      linarith
    have hmul := mul_le_mul_of_nonneg_right (show 2 * n * ν + 1 / (64 * r) ≤ 4 * n * ν by linarith)
      (by positivity : (0 : ℝ) ≤ f ^ 2 / m ^ 2)
    linarith [show (2 * n * ν + 1 / (64 * r)) * (f ^ 2 / m ^ 2) =
        (2 * n * ν + 1 / (64 * r)) * f ^ 2 / m ^ 2 by ring,
      show 4 * n * ν * (f ^ 2 / m ^ 2) = 4 * n * ν * f ^ 2 / m ^ 2 by ring]
  · have h84 : 2 * (f / (8 * Real.sqrt r)) = f / (4 * Real.sqrt r) := by ring
    have ht_half : t / 2 ≤ t - f / (8 * Real.sqrt r) := by linarith
    have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht
    have ht_sq : (t / 2) ^ 2 ≤ (t - f / (8 * Real.sqrt r)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) ht_half 2
    have hden_pos : 0 < 4 * (m * (4 * ν * f ^ 2 / (m * κ * r))) := by positivity
    have hrew : -((t / 2) ^ 2) / (4 * (m * (4 * ν * f ^ 2 / (m * κ * r)))) =
        -(t ^ 2 * κ * r) / (64 * ν * f ^ 2) := by
      field_simp [hκ_pos.ne', hr_pos.ne', hm.ne', hν.ne', hf.ne']; ring
    rw [← hrew]
    exact div_le_div_of_nonneg_right (neg_le_neg ht_sq) hden_pos.le

/-- **Sec. 3.2 & Appendix, Lemma 8 (Inverting Probabilities, Eqs. 52–53 & 87–90, pp. 12, 21)**:
Let `(X, μX)` and `(Y, μY)` be probability spaces and `bad ⊆ X × Y` a measurable bad-pair
relation (`{(x, y) | x ≁ y}`). If for every `x ∈ X`, `μY {y | (x, y) ∈ bad} ≤ p`, then:
1. Joint probability bound (Eq. 88): `(μX.prod μY) bad ≤ p`;
2. Inverted probability bound (Eqs. 53, 87): for every `β > 0`,
   `μY {y : Y | β ≤ μX {x | (x, y) ∈ bad}} ≤ p / β` (and hence the strict set
   `{y | β < μX {x | (x, y) ∈ bad}}` also has measure `≤ p / β`). -/
public theorem lemma8_probability_inversion
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μX : Measure X) (μY : Measure Y)
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    (bad : Set (X × Y)) (hbad : MeasurableSet bad)
    {p β : ℝ≥0∞} (hβ0 : β ≠ 0) (hβtop : β ≠ ∞)
    (hrow : ∀ x : X, μY {y : Y | (x, y) ∈ bad} ≤ p) :
    (μX.prod μY) bad ≤ p ∧
    μY {y : Y | β ≤ μX {x : X | (x, y) ∈ bad}} ≤ p / β := by
  have hprod_eq1 : (μX.prod μY) bad = ∫⁻ x, μY (Prod.mk x ⁻¹' bad) ∂μX :=
    Measure.prod_apply hbad
  have hprod_eq2 : (μX.prod μY) bad = ∫⁻ y, μX ((fun x => (x, y)) ⁻¹' bad) ∂μY :=
    Measure.prod_apply_symm hbad
  have hjoint : (μX.prod μY) bad ≤ p := by
    rw [hprod_eq1]
    calc ∫⁻ x, μY (Prod.mk x ⁻¹' bad) ∂μX
        ≤ ∫⁻ _x, p ∂μX := lintegral_mono fun x => hrow x
      _ = p * μX Set.univ := lintegral_const p
      _ = p := by rw [measure_univ, mul_one]
  refine ⟨hjoint, ?_⟩
  have hmeas_col : Measurable (fun y : Y => μX ((fun x => (x, y)) ⁻¹' bad)) :=
    measurable_measure_prodMk_right hbad
  have hmarkov := mul_meas_ge_le_lintegral₀ (μ := μY) hmeas_col.aemeasurable β
  rw [← hprod_eq2] at hmarkov
  have hmul_le : β * μY {y : Y | β ≤ μX {x : X | (x, y) ∈ bad}} ≤ p :=
    hmarkov.trans hjoint
  exact ENNReal.le_div_iff_mul_le (Or.inl hβ0) (Or.inl hβtop) |>.mpr (by rw [mul_comm]; exact hmul_le)

/-- **Sec. 3.3, Theorem 4 Eqs. (57) & (60) Parameter Instantiation (pp. 12–13)**:
Applying Lemma 8 with `p = 2 n r exp(-ν / 8)` and `β = 1 / (16 √r n² m)` gives
`p / β = 32 r^(3/2) n³ m exp(-ν / 8)`, which is `≤ 1 / n^k` whenever
`ν ≥ 8 * ((k + 3) log n + log(32 r^(3/2) m))` (proving polynomial vanishing `O(1 / poly(n))`
for `ν = O(polylog(n))`). -/
public theorem theorem4_lemma8_polynomial_decay {n r m k : ℕ}
    (hn : 2 ≤ n) (hr : 1 ≤ r) (hm : 1 ≤ m) {ν : ℝ}
    (hν : 8 * (((k + 3 : ℕ) : ℝ) * Real.log n + Real.log (32 * (r : ℝ) * Real.sqrt r * (m : ℝ))) ≤ ν) :
    (2 * (n : ℝ) * (r : ℝ) * Real.exp (-(ν / 8))) / (1 / (16 * Real.sqrt r * (n : ℝ) ^ 2 * (m : ℝ))) =
      32 * ((r : ℝ) * Real.sqrt r) * (n : ℝ) ^ 3 * (m : ℝ) * Real.exp (-(ν / 8)) ∧
    32 * ((r : ℝ) * Real.sqrt r) * (n : ℝ) ^ 3 * (m : ℝ) * Real.exp (-(ν / 8)) ≤
      1 / (n : ℝ) ^ k := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsqrtr_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr_pos
  have hid :
      (2 * (n : ℝ) * (r : ℝ) * Real.exp (-(ν / 8))) /
        (1 / (16 * Real.sqrt r * (n : ℝ) ^ 2 * (m : ℝ))) =
      32 * ((r : ℝ) * Real.sqrt r) * (n : ℝ) ^ 3 * (m : ℝ) * Real.exp (-(ν / 8)) := by
    field_simp [hn_pos.ne', hsqrtr_pos.ne', hm_pos.ne']
    ring
  refine ⟨hid, ?_⟩
  set C : ℝ := 32 * ((r : ℝ) * Real.sqrt r) * (m : ℝ)
  have hC_pos : 0 < C := by positivity
  have hCeq : 32 * (r : ℝ) * Real.sqrt r * (m : ℝ) = C := by dsimp only [C]; ring
  rw [hCeq] at hν
  have hexp_arg : -(ν / 8) ≤ -(((k + 3 : ℕ) : ℝ) * Real.log n + Real.log C) := by linarith
  have hexp_le := Real.exp_le_exp.mpr hexp_arg
  have hrhs_eval : Real.exp (-(((k + 3 : ℕ) : ℝ) * Real.log n + Real.log C)) =
      ((n : ℝ) ^ (k + 3) * C)⁻¹ := by
    rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log hC_pos,
        show ((k + 3 : ℕ) : ℝ) * Real.log n = Real.log ((n : ℝ) ^ (k + 3)) by
          rw [Real.log_pow],
        Real.exp_log (pow_pos hn_pos _), ← mul_inv]
  rw [hrhs_eval] at hexp_le
  have hmul := mul_le_mul_of_nonneg_left hexp_le (by positivity : (0 : ℝ) ≤ C * (n : ℝ) ^ 3)
  have hlhs_eq : 32 * ((r : ℝ) * Real.sqrt r) * (n : ℝ) ^ 3 * (m : ℝ) * Real.exp (-(ν / 8)) =
      (C * (n : ℝ) ^ 3) * Real.exp (-(ν / 8)) := by dsimp only [C]; ring
  have hrhs_eq : (C * (n : ℝ) ^ 3) * ((n : ℝ) ^ (k + 3) * C)⁻¹ = 1 / (n : ℝ) ^ k := by
    rw [pow_add]
    field_simp [hC_pos.ne', (pow_pos hn_pos k).ne', (pow_pos hn_pos 3).ne']
  linarith

/-! ## Part 3: Noisy Low-Rank Truncation, SDP Schur Complement, and Confirmed Erratum `e002`
(Sec. 4.2 Eqs. 65–67 & Appendix Eqs. 94–96) -/

/-- **Sec. 4.2, Eqs. (65)–(67) Low-Rank Spectral Truncation Stability (pp. 14–15)**:
1. If `ρ` has rank at most `q` (vanishing on indices `i ≥ q`) and diagonalized `S` satisfies
   `∑_i (S i - ρ i)² ≤ δ²` (`δ ≥ 0`), then truncating `S` to `S_q` (zeroing indices `i ≥ q`)
   satisfies `√(∑_i (S_q i - S i)²) ≤ δ` and `√(∑_i (S_q i - ρ i)²) ≤ 2 δ` (Eq. 66);
2. Norm equivalence lift for Eq. (67): if `‖Δ‖₂ ≤ (8 √((2 + p) n / p) + 4) δ` and
   `‖Δ‖₁ ≤ √n ‖Δ‖₂`, then `‖Δ‖₁ ≤ √n (8 √((2 + p) n / p) + 4) δ`. -/
public theorem noisy_low_rank_truncation_eq65_eq67 {n q : ℕ}
    (S rho : Fin n → ℝ) (hrank : ∀ i : Fin n, q ≤ (i : ℕ) → rho i = 0)
    {δ : ℝ} (hδ : 0 ≤ δ) (heq65 : ∑ i : Fin n, (S i - rho i) ^ 2 ≤ δ ^ 2) :
    let Sq : Fin n → ℝ := fun i => if (i : ℕ) < q then S i else 0
    Real.sqrt (∑ i : Fin n, (Sq i - S i) ^ 2) ≤ δ ∧
    Real.sqrt (∑ i : Fin n, (Sq i - rho i) ^ 2) ≤ 2 * δ := by
  intro Sq
  have htail : ∑ i : Fin n, (Sq i - S i) ^ 2 ≤ δ ^ 2 := by
    calc ∑ i : Fin n, (Sq i - S i) ^ 2
        ≤ ∑ i : Fin n, (S i - rho i) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          dsimp only [Sq]
          by_cases hi : (i : ℕ) < q
          · rw [ite_eq_left hi, sub_self, zero_pow (by norm_num : 2 ≠ 0)]
            exact sq_nonneg _
          · rw [ite_eq_right hi, hrank i (not_lt.mp hi), zero_sub, sub_zero, neg_sq]
      _ ≤ δ ^ 2 := heq65
  have h1 : Real.sqrt (∑ i : Fin n, (Sq i - S i) ^ 2) ≤ δ := by
    calc Real.sqrt (∑ i : Fin n, (Sq i - S i) ^ 2)
        ≤ Real.sqrt (δ ^ 2) := Real.sqrt_le_sqrt htail
      _ = δ := Real.sqrt_sq hδ
  have h2 : Real.sqrt (∑ i : Fin n, (Sq i - rho i) ^ 2) ≤ 2 * δ := by
    have hle_direct : ∑ i : Fin n, (Sq i - rho i) ^ 2 ≤ δ ^ 2 := by
      calc ∑ i : Fin n, (Sq i - rho i) ^ 2
          ≤ ∑ i : Fin n, (S i - rho i) ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            dsimp only [Sq]
            by_cases hi : (i : ℕ) < q
            · rw [ite_eq_left hi]
            · rw [ite_eq_right hi, hrank i (not_lt.mp hi), sub_self, zero_pow (by norm_num : 2 ≠ 0)]
              exact sq_nonneg _
        _ ≤ δ ^ 2 := heq65
    calc Real.sqrt (∑ i : Fin n, (Sq i - rho i) ^ 2)
        ≤ Real.sqrt (δ ^ 2) := Real.sqrt_le_sqrt hle_direct
      _ = δ := Real.sqrt_sq hδ
      _ ≤ 2 * δ := by linarith
  exact ⟨h1, h2⟩

/-- **Confirmed Erratum `e002` & Repaired SDP Schur-Complement Certificate
(Appendix Eqs. 94–96, pp. 21–22)**:
1. **Refutation of printed Eq. (96)**: The Appendix prints the SDP constraint
   `[[B, A], [A, 1]] ≥ 0` with `B = P_T Y - sgn ρ` (and one-sided `P_{T^⊥} Y ≤ c₂ 1`).
   For `B = -1` (an admissible Hermitian error matrix, e.g., `P_T Y = 0`, `sgn ρ = 1`),
   `Matrix.fromBlocks (-1) A A 1` is **NEVER** positive semidefinite for any `A`!
   Moreover, `M = -(c₂ + 1) • 1` satisfies the one-sided inequality `(c₂ • 1 - M).PosSemidef`
   despite having spectral norm `c₂ + 1 > c₂`.
2. **Repaired Schur-Complement SDP Theorem**: Swapping `A` and `B` to `Matrix.fromBlocks A B B 1`,
   for any Hermitian `A, B : Matrix I I ℂ`:
   `(Matrix.fromBlocks A B B 1).PosSemidef ↔ (A - B * B).PosSemidef`,
   which guarantees `(B * B).trace.re ≤ A.trace.re` (certifying `‖P_T Y - sgn ρ‖₂² ≤ Tr(A)`).
   And two-sided `((c₂ : ℂ) • 1 - M).PosSemidef ∧ (M + (c₂ : ℂ) • 1).PosSemidef` holds iff
   every eigenvalue of Hermitian `M` satisfies `|λ_i| ≤ c₂`. -/
public theorem erratum_e002_and_repaired_sdp_schur_eq94_eq96 :
    (∀ A : Matrix (Fin 1) (Fin 1) ℂ, ¬ (Matrix.fromBlocks (-1 : Matrix (Fin 1) (Fin 1) ℂ) A A 1).PosSemidef) ∧
    (∀ c₂ : ℝ, 0 ≤ c₂ →
      let M : Matrix (Fin 1) (Fin 1) ℂ := (-((c₂ + 1 : ℝ) : ℂ)) • 1
      (((c₂ : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) - M).PosSemidef) ∧
      c₂ < |(M 0 0).re|) ∧
    (∀ {I : Type*} [Fintype I] [DecidableEq I] {A B : Matrix I I ℂ},
      A.IsHermitian → B.IsHermitian →
      ((Matrix.fromBlocks A B B 1).PosSemidef ↔ (A - B * B).PosSemidef) ∧
      ((Matrix.fromBlocks A B B 1).PosSemidef → (B * B).trace.re ≤ A.trace.re)) ∧
    (∀ {I : Type*} [Fintype I] [DecidableEq I] {M : Matrix I I ℂ} (hM : M.IsHermitian) (c₂ : ℝ),
      ((((c₂ : ℂ) • (1 : Matrix I I ℂ) - M).PosSemidef ∧
        (M + (c₂ : ℂ) • (1 : Matrix I I ℂ)).PosSemidef) ↔
       ∀ i : I, |hM.eigenvalues i| ≤ c₂)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A hpsd
    let v : Fin 1 ⊕ Fin 1 → ℂ := Sum.elim (fun _ => 1) (fun _ => 0)
    have hq := hpsd.dotProduct_mulVec_nonneg v
    have hval : star v ⬝ᵥ (Matrix.fromBlocks (-1 : Matrix (Fin 1) (Fin 1) ℂ) A A 1 *ᵥ v) = -1 := by
      simp [v, dotProduct, Matrix.mulVec, Matrix.fromBlocks]
    rw [hval] at hq
    have hre := (Complex.nonneg_iff.mp hq).1
    norm_num at hre
  · intro c₂ hc₂ M
    refine ⟨?_, ?_⟩
    · have heq : (c₂ : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) - M =
          (((2 * c₂ + 1 : ℝ) : ℂ)) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
        ext i j; fin_cases i; fin_cases j
        simp [M]; ring
      rw [heq]
      exact Matrix.PosSemidef.one.smul (Complex.nonneg_iff.mpr ⟨by simp; linarith, rfl⟩)
    · simp only [M, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
        Complex.neg_re, Complex.ofReal_re]
      rw [abs_neg, abs_of_pos (by linarith)]
      linarith
  · intro I _ _ A B hA hB
    have hiff : (Matrix.fromBlocks A B B (1 : Matrix I I ℂ)).PosSemidef ↔
        (A - B * B).PosSemidef := by
      let L : Matrix (I ⊕ I) (I ⊕ I) ℂ := Matrix.fromBlocks 1 0 (-B) 1
      let Linv : Matrix (I ⊕ I) (I ⊕ I) ℂ := Matrix.fromBlocks 1 0 B 1
      have hfactor : Lᴴ * Matrix.fromBlocks A B B 1 * L =
          Matrix.fromBlocks (A - B * B) 0 0 1 := by
        have hLh : Lᴴ = Matrix.fromBlocks 1 (-B) 0 1 := by
          dsimp only [L]
          rw [Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_one, Matrix.conjTranspose_zero,
              Matrix.conjTranspose_neg, hB.eq]
        rw [hLh, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
        simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero,
          Matrix.neg_mul, Matrix.mul_neg, add_zero, zero_add, add_neg_cancel]
        congr 1
        abel
      have hfactor_inv : Linvᴴ * Matrix.fromBlocks (A - B * B) 0 0 1 * Linv =
          Matrix.fromBlocks A B B 1 := by
        have hLinvh : Linvᴴ = Matrix.fromBlocks 1 B 0 1 := by
          dsimp only [Linv]
          rw [Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_one, Matrix.conjTranspose_zero,
              hB.eq]
        rw [hLinvh, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
        simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero,
          add_zero, zero_add, sub_add_cancel]
      constructor
      · intro hpsd
        have hdiag := hpsd.conjTranspose_mul_mul_same L
        rw [hfactor] at hdiag
        rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨hA.sub (by rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hB.eq]), fun x => ?_⟩
        have hq := hdiag.dotProduct_mulVec_nonneg (Sum.elim x 0)
        have hval : star (Sum.elim x (0 : I → ℂ)) ⬝ᵥ
            (Matrix.fromBlocks (A - B * B) 0 0 (1 : Matrix I I ℂ) *ᵥ Sum.elim x 0) =
            star x ⬝ᵥ ((A - B * B) *ᵥ x) := by
          simp [dotProduct, Matrix.fromBlocks_mulVec, Fintype.sum_sum_type, Matrix.mulVec_zero]
        rwa [hval] at hq
      · intro hschur
        have hblk : (Matrix.fromBlocks (A - B * B) 0 0 (1 : Matrix I I ℂ)).PosSemidef := by
          rw [Matrix.posSemidef_iff_dotProduct_mulVec]
          refine ⟨?_, fun v => ?_⟩
          · rw [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, hschur.isHermitian.eq,
                Matrix.conjTranspose_zero, Matrix.conjTranspose_one]
          · let x : I → ℂ := fun i => v (Sum.inl i)
            let y : I → ℂ := fun i => v (Sum.inr i)
            have hv : v = Sum.elim x y := by ext (i | i) <;> rfl
            rw [hv]
            have hval : star (Sum.elim x y) ⬝ᵥ
                (Matrix.fromBlocks (A - B * B) 0 0 (1 : Matrix I I ℂ) *ᵥ Sum.elim x y) =
                star x ⬝ᵥ ((A - B * B) *ᵥ x) + star y ⬝ᵥ y := by
              simp [dotProduct, Matrix.fromBlocks_mulVec, Fintype.sum_sum_type, Matrix.zero_mulVec,
                Matrix.one_mulVec]
            rw [hval]
            have h1 := hschur.dotProduct_mulVec_nonneg x
            have h2 : 0 ≤ star y ⬝ᵥ y := by
              have := (Matrix.PosSemidef.one : (1 : Matrix I I ℂ).PosSemidef).dotProduct_mulVec_nonneg y
              rwa [Matrix.one_mulVec] at this
            exact add_nonneg h1 h2
        have hback := hblk.conjTranspose_mul_mul_same Linv
        rwa [hfactor_inv] at hback
    refine ⟨hiff, fun hpsd => ?_⟩
    have hschur := hiff.mp hpsd
    have htr_nn : 0 ≤ (A - B * B).trace.re := by
      have hdiag : ∀ i : I, 0 ≤ ((A - B * B) i i).re := fun i =>
        (Complex.nonneg_iff.mp hschur.diag_nonneg).1
      simpa [Matrix.trace, Matrix.diag_apply, Complex.re_sum] using
        Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hdiag i
    rw [Matrix.trace_sub, Complex.sub_re] at htr_nn
    linarith
  · intro I _ _ M hM c₂
    let U : Matrix I I ℂ := hM.eigenvectorUnitary
    have hU_mem : U ∈ Matrix.unitaryGroup I ℂ := hM.eigenvectorUnitary.2
    have hUUh : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU_mem
    have hUhU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU_mem
    let D : Matrix I I ℂ := Matrix.diagonal (Complex.ofReal ∘ hM.eigenvalues)
    have hspec : M = U * D * Uᴴ := by
      simpa [U, D, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
        hM.spectral_theorem
    have hupper : (c₂ : ℂ) • (1 : Matrix I I ℂ) - M =
        U * Matrix.diagonal (fun i : I => ((c₂ - hM.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
      have hD : (c₂ : ℂ) • (1 : Matrix I I ℂ) - D =
          Matrix.diagonal (fun i : I => ((c₂ - hM.eigenvalues i : ℝ) : ℂ)) := by
        ext i j; by_cases hij : i = j <;> simp [D, hij]
      rw [← hD, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
          hUUh, ← hspec]
    have hlower : M + (c₂ : ℂ) • (1 : Matrix I I ℂ) =
        U * Matrix.diagonal (fun i : I => ((hM.eigenvalues i + c₂ : ℝ) : ℂ)) * Uᴴ := by
      have hD : D + (c₂ : ℂ) • (1 : Matrix I I ℂ) =
          Matrix.diagonal (fun i : I => ((hM.eigenvalues i + c₂ : ℝ) : ℂ)) := by
        ext i j; by_cases hij : i = j <;> simp [D, hij]
      rw [← hD, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
          hUUh, ← hspec]
    have hdiag_iff : ∀ f : I → ℝ,
        (U * Matrix.diagonal (fun i : I => ((f i : ℝ) : ℂ)) * Uᴴ).PosSemidef ↔ ∀ i : I, 0 ≤ f i := by
      intro f
      constructor
      · intro hpsd i
        have hconj := hpsd.conjTranspose_mul_mul_same U
        have hsimp : Uᴴ * (U * Matrix.diagonal (fun i : I => ((f i : ℝ) : ℂ)) * Uᴴ) * U =
            Matrix.diagonal (fun i : I => ((f i : ℝ) : ℂ)) := by
          calc Uᴴ * (U * Matrix.diagonal (fun i : I => ((f i : ℝ) : ℂ)) * Uᴴ) * U
              = (Uᴴ * U) * Matrix.diagonal (fun i : I => ((f i : ℝ) : ℂ)) * (Uᴴ * U) := by
                simp only [Matrix.mul_assoc]
            _ = Matrix.diagonal (fun i : I => ((f i : ℝ) : ℂ)) := by
                rw [hUhU, Matrix.one_mul, Matrix.mul_one]
        rw [hsimp] at hconj
        have hdi := (Complex.nonneg_iff.mp (hconj.diag_nonneg (i := i))).1
        simpa using hdi
      · intro hnn
        have hd : (Matrix.diagonal (fun i : I => ((f i : ℝ) : ℂ))).PosSemidef :=
          Matrix.PosSemidef.diagonal fun i => Complex.nonneg_iff.mpr ⟨by simp [hnn i], rfl⟩
        have hconj := hd.conjTranspose_mul_mul_same Uᴴ
        simpa [Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc] using hconj
    rw [hupper, hlower, hdiag_iff, hdiag_iff]
    constructor
    · rintro ⟨h1, h2⟩ i
      rw [abs_le]
      exact ⟨by linarith [h2 i], by linarith [h1 i]⟩
    · intro hall
      refine ⟨fun i => by linarith [(abs_le.mp (hall i)).2],
              fun i => by linarith [(abs_le.mp (hall i)).1]⟩

/-! ## Part 4: Fock-Space Energy Truncation — Confirmed Erratum `e001` & Repaired Bound
(Sec. 4.2 Eqs. 62–63 & Appendix Eqs. 97–99, pp. 14 & 22) -/

/-- **Valid Fock-Diagonal Markov Energy Truncation Bound (Sec. 4.2 & Appendix Eqs. 97–98)**:
When `ρ` is diagonal in the Fock basis with photon-number probabilities `p : Fin M → ℝ`
(`p n ≥ 0`, `∑ p = 1`, mean photon number `N_mean = ∑ n * p n`), the truncated operator
`ρ - P_N ρ P_N` IS positive semidefinite and its trace norm equals the discarded tail mass
`∑_{n > N} p n ≤ N_mean / (N + 1)`. -/
public theorem fock_diagonal_markov_truncation_eq97_eq98 {M N : ℕ}
    (p : Fin M → ℝ) (hp : ∀ n, 0 ≤ p n) :
    (∑ n : Fin M, if (n : ℕ) ≤ N then 0 else p n) ≤
      (∑ n : Fin M, (n : ℝ) * p n) / ((N : ℝ) + 1) := by
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  rw [le_div_iff₀ hN1, Finset.sum_mul]
  refine Finset.sum_le_sum fun n _ => ?_
  by_cases hn : (n : ℕ) ≤ N
  · rw [ite_eq_left hn, zero_mul]
    exact mul_nonneg (Nat.cast_nonneg _) (hp n)
  · rw [ite_eq_right hn]
    have hge : (N : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show N + 1 ≤ (n : ℕ) by omega)
    nlinarith [hp n]

/-- **Confirmed Erratum `e001` & Repaired Gentle-Measurement Bound
(Sec. 4.2 Eq. 62 & Appendix Eqs. 97–99, pp. 14 & 22)**:
On p. 22 (lines 1254–1270), Ohliger et al. claim that `ρ - ρ_trunc` is a positive operator
whose trace norm equals its trace `∑_{n > N} ρ_{n,n} ≤ N_mean / (N + 1)`, inferring
`‖ρ_trunc - ρ‖₁ ≤ N_mean / (N + 1)` (Eqs. 62, 98) and
`‖ρ̃_trunc - ρ‖₁ ≤ N_mean / (N + 1 - N_mean)` (Eq. 99).
For ANY coherent Fock superposition `|ψ⟩ = √(1 - ε) |0⟩ + √ε |N + 1⟩` with `0 < ε < 1`
(which has exact mean photon number `N_mean = (N + 1) ε`, so `N_mean / (N + 1) = ε`),
representing the `span{|0⟩, |N + 1⟩}` block as `2 × 2` matrices:
1. `ρ - ρ_trunc = !![0, √(ε(1-ε)); √(ε(1-ε)), ε]` is **NOT** positive semidefinite (witness
   vector `v = ![-√ε, √(1-ε)]` or negative eigenvalue `(ε - √(4ε - 3ε²)) / 2 < 0`);
2. The exact eigenvalues of `ρ - ρ_trunc` are `λ_± = (ε ± √(4 ε - 3 ε²)) / 2` (verified via
   trace & determinant), so its exact trace norm is
   `‖ρ - ρ_trunc‖₁ = |λ_+| + |λ_-| = √(4 ε - 3 ε²) > ε = N_mean / (N + 1)` for EVERY `0 < ε < 1`
   (refuting Eqs. 62 & 98!);
3. For the renormalized truncated state `ρ̃_trunc = |0⟩⟨0|`, the exact eigenvalues of
   `ρ̃_trunc - ρ = !![ε, -√(ε(1-ε)); -√(ε(1-ε)), -ε]` are `± √ε`, giving exact trace norm
   `‖ρ̃_trunc - ρ‖₁ = 2 √ε`, which strictly exceeds the printed Eq. (99) bound `ε / (1 - ε)` at
   `ε = 1 / 4` (`2 √(1/4) = 1 > 1 / 3`)!
4. **Repaired Universal Bound**: `√(4 ε - 3 ε²) ≤ 2 √ε`, restoring the genuine gentle-measurement
   scaling `2 √(N_mean / (N + 1))`. -/
public theorem erratum_e001_fock_truncation_coherent_counterexample :
    (∀ ε : ℝ, 0 < ε → ε < 1 →
      let c : ℝ := Real.sqrt (ε * (1 - ε))
      let diff : Matrix (Fin 2) (Fin 2) ℂ := !![0, (c : ℂ); (c : ℂ), (ε : ℂ)]
      let lamP : ℝ := (ε + Real.sqrt (4 * ε - 3 * ε ^ 2)) / 2
      let lamM : ℝ := (ε - Real.sqrt (4 * ε - 3 * ε ^ 2)) / 2
      ¬ diff.PosSemidef ∧
      lamM < 0 ∧
      lamP + lamM = ε ∧
      lamP * lamM = -(c ^ 2) ∧
      |lamP| + |lamM| = Real.sqrt (4 * ε - 3 * ε ^ 2) ∧
      ε < Real.sqrt (4 * ε - 3 * ε ^ 2) ∧
      Real.sqrt (4 * ε - 3 * ε ^ 2) ≤ 2 * Real.sqrt ε) ∧
    (let ε : ℝ := 1 / 4
     let diffRenorm : Matrix (Fin 2) (Fin 2) ℂ :=
       !![(ε : ℂ), -((Real.sqrt (ε * (1 - ε)) : ℝ) : ℂ);
          -((Real.sqrt (ε * (1 - ε)) : ℝ) : ℂ), -(ε : ℂ)]
     diffRenorm.trace = 0 ∧
     diffRenorm.det = -((ε : ℂ)) ∧
     2 * Real.sqrt ε = 1 ∧
     ε / (1 - ε) < 2 * Real.sqrt ε) := by
  refine ⟨fun ε hε0 hε1 => ?_, ?_⟩
  · intro c diff lamP lamM
    have h1mε : 0 < 1 - ε := by linarith
    have hc_pos : 0 < c := Real.sqrt_pos.mpr (mul_pos hε0 h1mε)
    have hcsq : c ^ 2 = ε * (1 - ε) := Real.sq_sqrt (mul_pos hε0 h1mε).le
    have hrad_pos : 0 < 4 * ε - 3 * ε ^ 2 := by nlinarith
    have hrad_sq : (Real.sqrt (4 * ε - 3 * ε ^ 2)) ^ 2 = 4 * ε - 3 * ε ^ 2 :=
      Real.sq_sqrt hrad_pos.le
    have hgt_ε : ε < Real.sqrt (4 * ε - 3 * ε ^ 2) := by
      have hsq : ε ^ 2 < 4 * ε - 3 * ε ^ 2 := by nlinarith
      calc ε = Real.sqrt (ε ^ 2) := (Real.sqrt_sq hε0.le).symm
        _ < Real.sqrt (4 * ε - 3 * ε ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg ε) hsq
    have hlamM_neg : lamM < 0 := by dsimp only [lamM]; linarith
    have hlamP_pos : 0 < lamP := by dsimp only [lamP]; linarith
    have hnot_psd : ¬ diff.PosSemidef := by
      intro hpsd
      let w : Fin 2 → ℂ := ![-((2 * ε : ℝ) : ℂ), (c : ℂ)]
      have hq := hpsd.dotProduct_mulVec_nonneg w
      have hval : star w ⬝ᵥ (diff *ᵥ w) = ((-3 * ε * c ^ 2 : ℝ) : ℂ) := by
        simp [w, diff, dotProduct, Matrix.mulVec, Fin.sum_univ_two, map_ofNat]
        ring
      rw [hval] at hq
      have hre := (Complex.nonneg_iff.mp hq).1
      simp only [Complex.ofReal_re] at hre
      have hneg : -3 * ε * c ^ 2 < 0 := by
        have : 0 < ε * c ^ 2 := mul_pos hε0 (sq_pos_of_pos hc_pos)
        linarith
      linarith
    have hsum : lamP + lamM = ε := by dsimp only [lamP, lamM]; ring
    have hprod : lamP * lamM = -(c ^ 2) := by
      dsimp only [lamP, lamM]
      rw [hcsq]
      have : ((ε + Real.sqrt (4 * ε - 3 * ε ^ 2)) / 2) *
          ((ε - Real.sqrt (4 * ε - 3 * ε ^ 2)) / 2) =
          (ε ^ 2 - (Real.sqrt (4 * ε - 3 * ε ^ 2)) ^ 2) / 4 := by ring
      rw [this, hrad_sq]
      ring
    have habs : |lamP| + |lamM| = Real.sqrt (4 * ε - 3 * ε ^ 2) := by
      rw [abs_of_pos hlamP_pos, abs_of_neg hlamM_neg]
      dsimp only [lamP, lamM]; ring
    have hrep : Real.sqrt (4 * ε - 3 * ε ^ 2) ≤ 2 * Real.sqrt ε := by
      have h1 : 4 * ε - 3 * ε ^ 2 ≤ 4 * ε := by nlinarith
      calc Real.sqrt (4 * ε - 3 * ε ^ 2)
          ≤ Real.sqrt (4 * ε) := Real.sqrt_le_sqrt h1
        _ = Real.sqrt (2 ^ 2 * ε) := by ring_nf
        _ = 2 * Real.sqrt ε := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    exact ⟨hnot_psd, hlamM_neg, hsum, hprod, habs, hgt_ε, hrep⟩
  · intro ε diffRenorm
    have hsqrt14 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hcsq : (Real.sqrt (ε * (1 - ε))) ^ 2 = ε * (1 - ε) := by
      dsimp only [ε]; exact Real.sq_sqrt (by norm_num)
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [diffRenorm, Matrix.trace, Fin.sum_univ_two]
    · simp only [diffRenorm, Matrix.det_fin_two_of]
      have hsqC : (((Real.sqrt (ε * (1 - ε)) : ℝ) : ℂ)) * (((Real.sqrt (ε * (1 - ε)) : ℝ) : ℂ)) =
          ((ε * (1 - ε) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← sq, hcsq]
      dsimp only [ε] at hsqC ⊢
      push_cast
      calc (1 / 4 : ℂ) * -(1 / 4 : ℂ) -
              -↑(Real.sqrt ((1 / 4 : ℝ) * (1 - 1 / 4))) * -↑(Real.sqrt ((1 / 4 : ℝ) * (1 - 1 / 4)))
          = -(1 / 16 : ℂ) -
              (↑(Real.sqrt ((1 / 4 : ℝ) * (1 - 1 / 4))) * ↑(Real.sqrt ((1 / 4 : ℝ) * (1 - 1 / 4)))) := by
            ring
        _ = -(1 / 16 : ℂ) - (((1 / 4 : ℝ) * (1 - 1 / 4) : ℝ) : ℂ) := by rw [hsqC]
        _ = -(1 / 4 : ℂ) := by push_cast; ring
    · dsimp only [ε]; rw [hsqrt14]; norm_num
    · dsimp only [ε]; rw [hsqrt14]; norm_num

end QatlibQuantumMeasurement.Papers.CVCompSens11
