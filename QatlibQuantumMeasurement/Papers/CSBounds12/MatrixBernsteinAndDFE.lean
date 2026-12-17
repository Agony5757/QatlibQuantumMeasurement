module

public import QatlibQuantumMeasurement.Papers.CSBounds12.CompressedBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

set_option autoImplicit false

/-!
# Flammia, Gross, Liu & Eisert (2012) — Matrix Bernstein Sample Complexity,
Fano Minimax Lower Bounds, Lemma 5 Pinching/Lipschitz Geometry, Low-Rank DFE Certification,
and Ancilla-Free Compressed Process Tomography

Extends `QatlibQuantumMeasurement.Papers.CSBounds12.CompressedBounds` across Sections II.C–VI of
arXiv:1205.2300v2 ("Quantum Tomography via Compressed Sensing: Error Bounds, Sample Complexity,
and Efficient Estimators", 2012):

1. **Sec. II.C–D (Theorems 1–2, Eqs. 6–16)**:
   Full-rank tail error reduction (Eqs. 6–7), exact Pauli empirical estimator `y`, adjoint
   `A*(y - A(ρ)) = ∑ X_{ij}`, exact second-moment identity `E[X_{ij}²] = (d²/t²)(1 - (Tr P_i ρ)²) I`
   (Eq. 13), variance bound `σ² ≤ d²/t` (Eq. 14), Matrix Bernstein exponent reduction `σ² + Rλ/3 ≤ d(d+1)/t`
   (Eq. 15), and `t ≥ 2 C₄ (C₀ r / ε)² d(d+1) log d ⇒ d exp(-t λ² / (2d(d+1))) ≤ d^{1-C₄}` (Eqs. 8, 16).
2. **Sec. III (Lemma 4 & Theorem 6, Eqs. 17–18)**:
   Exact binary entropy quadratic bound `h₂(1/2 + α) ≥ 1 - 4 α²` for `|α| ≤ 1/2`, repaired
   Fano minimax reduction under `Δ(ρ_i, ρ_j) > 2 ε`, and exact `t = Ω(r² d² / log d)` lower bound.
3. **Sec. III (Lemma 5, Eqs. 19–20)**:
   Pinching expectation `1 + Tr((I - 2 R_i)(I/d)) = 2(1 - r/d)`, repaired `4 / √r` Frobenius-Lipschitz
   derivation for `O ↦ ‖ρ_i - O ρ_0 O^T‖_tr`, `2 / √r` gradient bound for Pauli expectations, and
   exact Lévy union-bound exponent cancellations for Eqs. (19)–(20).
4. **Sec. IV (Theorem 7, Eqs. 21–33)**:
   Modified DFE unbiasedness `E[X] = ⟨φ_j|ρ|φ_k⟩` and variance bound `Var(X) ≤ Tr(ρ²) ≤ 1`,
   perturbation Frobenius norm `‖E‖_F ≤ ε₀` (Eq. 27), fidelity error `|F - F̂| ≤ 2 Δ` (Eq. 28),
   corrected Jordan decomposition `G - [G+E]_+ = -E - [G+E]_-` (Eq. 30), trace-norm bound
   `‖G - Ĝ_+‖_tr ≤ 2 ‖E‖_tr` (Eq. 31), `Δ ≤ r^{3/4} √(2 ε₀)` (Eq. 32), `r⁵ / ε⁴` sample-complexity
   algebra (Eqs. 22, 24), and exact tightness example `Δ = √(1 + r ε₀) - 1` (Eq. 33).
5. **Sec. VI (Eq. 37)**:
   Exact Choi–Jamiołkowski Pauli expectation identity `Tr((P_A ⊗ P_B) ρ_E) = (1/d) Tr(P_A E(P_Bᵀ))`
   and ancilla-free eigenstate-sampling expansion.
6. **Confirmed Errata (`e001`–`e003`)**:
   - `e001`: Sec. IV, Eq. (30) & line above Eq. (33) print scalar `ε` in place of perturbation matrix `E`.
   - `e002`: Sec. III, Lemma 5 p. 8 prints `tr(ρ_0 Δ Δ^T) ≤ (1/r) ‖Δ‖ ‖Δ^T‖_tr ≤ (2√r/r) ‖Δ‖_F`,
     wrong cyclic order and false intermediate bound (counterexample `d = 16, r = 1, Δ = -2 I₁₆`).
   - `e003`: Sec. III, Lemma 4 & Eq. (18) p. 7 assume `Δ(ρ_i, ρ_j) ≥ ε` instead of `> 2 ε` for
     `Pr[Δ(ρ̂, ρ_i) > ε] ≥ Pr[X̂ ≠ X]`.
-/

namespace QatlibQuantumMeasurement.Papers.CSBounds12

open Matrix BigOperators Filter Topology
open scoped Matrix ComplexOrder

/-! ### Part 1: Matrix Bernstein Variance Assembly & Sample Complexity (Sec. II.C–D, Eqs. 6–16) -/

/-- Exact adjoint of `pauliSampling` (`(A*(y)) = √(d/m) ∑_i y_i P_i`, matching Eq. 10). -/
public noncomputable def pauliSamplingAdjoint {d m : ℕ} (P : Fin m → Mat d) (y : Fin m → ℝ) : Mat d :=
  ((Real.sqrt ((d : ℝ) / (m : ℝ)) : ℝ) : ℂ) • ∑ i : Fin m, (y i : ℂ) • P i

/-- **Sec. II.C–D (Theorems 1–2, Eqs. 6–16 — Full-Rank Tail Assembly & Matrix Bernstein Sample Complexity)**:
1. **Eqs. (6)–(7) Tail Reduction**: if `‖H‖_tr ≤ ‖H₀‖_tr + ‖H_c‖_tr`, `‖H_c‖_tr ≤ ‖H₀‖_tr + 2‖ρ_c‖_tr`,
   and `‖H₀‖_tr ≤ C_a r λ + C_b ‖ρ_c‖_tr`, then `‖H‖_tr ≤ (2 C_a) r λ + (2 C_b + 2) ‖ρ_c‖_tr`,
   and setting `λ = ε / ((2 C_a) r)` yields `‖H‖_tr ≤ ε + (2 C_b + 2) ‖ρ_c‖_tr` (Theorem 2);
2. **Eqs. (9)–(12) Empirical Adjoint**: with `k = t / m` copies per Pauli (`t = m * k`, `m, k ≥ 1`),
   `y_i = √(d/m) * (m/t) * ∑_j B_{ij}` satisfies
   `pauliSamplingAdjoint P y - pauliSamplingAdjoint P (pauliSampling P ρ) = ∑_{i, j} ((d / t : ℂ) * (B i j - (Tr(P_i ρ)).re)) • P_i`;
3. **Eqs. (13)–(14) Exact Second Moment & Variance Bound**: for every Hermitian unitary Pauli `P_i`
   (`P_i * P_i = 1`) and `±1`-valued outcome with mean `μ_i = Tr(P_i ρ) ∈ [-1, 1]`,
   - `((1 + μ_i)/2) • (((d/t) (1 - μ_i)) • P_i)^2 + ((1 - μ_i)/2) • (((d/t) (-1 - μ_i)) • P_i)^2 = ((d²/t²)(1 - μ_i²)) • 1` (Eq. 13);
   - Summing over `t = m * k` trials gives total variance `σ² = (d²/t²) ∑_{i,j} (1 - μ_i²) ≤ d² / t` (Eq. 14);
4. **Eqs. (8), (15)–(16) Matrix Bernstein Exponent & Failure Bound**:
   with `R = 2 d / t`, for any `0 < λ ≤ 1`, `0 < σ² ≤ d² / t`, and `d ≥ 1`, `t ≥ 1`:
   - `σ² + R λ / 3 ≤ d (d + 1) / t`, hence
     `d * exp(-λ² / (2 * (σ² + R * λ / 3))) ≤ d * exp(-(t * λ²) / (2 * d * (d + 1)))` (Eq. 15);
   - Whenever `d ≥ 2`, `C₄ > 1`, `C₀ > 0`, `r ≥ 1`, `0 < ε ≤ C₀ * r`, `λ = ε / (C₀ * r)`, and
     `t ≥ 2 * C₄ * (C₀ * r / ε)² * d * (d + 1) * Real.log d` (Eq. 8):
     `d * exp(-(t * λ²) / (2 * d * (d + 1))) ≤ (d : ℝ) ^ (1 - C₄)` (Eq. 16), and for fixed `d ≥ 2`,
     `(d : ℝ) ^ (1 - C₄) → 0` as `C₄ → ∞`. -/
public theorem theorem1_2_matrix_bernstein_eq6_16 :
    (∀ (hTr h0Tr hcTr rhocTr Ca Cb r lam : ℝ),
      0 < Ca → 0 < r →
      hTr ≤ h0Tr + hcTr → hcTr ≤ h0Tr + 2 * rhocTr → h0Tr ≤ Ca * r * lam + Cb * rhocTr →
      hTr ≤ (2 * Ca) * r * lam + (2 * Cb + 2) * rhocTr) ∧
    (∀ {d m k : ℕ} (P : Fin m → Mat d) (ρ : Mat d) (B : Fin m → Fin k → ℝ),
      0 < m → 0 < k →
      let t : ℝ := (m : ℝ) * (k : ℝ)
      let y : Fin m → ℝ := fun i =>
        Real.sqrt ((d : ℝ) / (m : ℝ)) * ((m : ℝ) / t) * ∑ j : Fin k, B i j
      pauliSamplingAdjoint P y - pauliSamplingAdjoint P (pauliSampling P ρ) =
        ∑ i : Fin m, ∑ j : Fin k,
          ((((d : ℝ) / t) * (B i j - (Matrix.trace (P i * ρ)).re) : ℝ) : ℂ) • P i) ∧
    (∀ {d : ℕ} (P : Mat d) (μ t : ℝ),
      P * P = 1 →
      let Xplus : Mat d := ((((d : ℝ) / t) * (1 - μ) : ℝ) : ℂ) • P
      let Xminus : Mat d := ((((d : ℝ) / t) * (-1 - μ) : ℝ) : ℂ) • P
      (((1 + μ) / 2 : ℝ) : ℂ) • (Xplus * Xplus) + (((1 - μ) / 2 : ℝ) : ℂ) • (Xminus * Xminus) =
        ((((d : ℝ) ^ 2 / t ^ 2) * (1 - μ ^ 2) : ℝ) : ℂ) • (1 : Mat d)) ∧
    (∀ {m k : ℕ} (d : ℕ) (μ : Fin m → ℝ),
      0 < m → 0 < k → (∀ i, μ i ^ 2 ≤ 1) →
      let t : ℝ := (m : ℝ) * (k : ℝ)
      ∑ i : Fin m, ∑ _j : Fin k, ((d : ℝ) ^ 2 / t ^ 2) * (1 - μ i ^ 2) ≤ (d : ℝ) ^ 2 / t) ∧
    (∀ (d t σ2 lam : ℝ),
      1 ≤ d → 0 < t → 0 < σ2 → σ2 ≤ d ^ 2 / t → 0 < lam → lam ≤ 1 →
      let R : ℝ := 2 * d / t
      σ2 + R * lam / 3 ≤ d * (d + 1) / t ∧
      d * Real.exp (-(lam ^ 2 / (2 * (σ2 + R * lam / 3)))) ≤
        d * Real.exp (-(t * lam ^ 2 / (2 * d * (d + 1))))) ∧
    (∀ (d t C4 C0 r ε : ℝ),
      2 ≤ d → 1 < C4 → 0 < C0 → 0 < r → 0 < ε →
      2 * C4 * (C0 * r / ε) ^ 2 * d * (d + 1) * Real.log d ≤ t →
      let lam : ℝ := ε / (C0 * r)
      d * Real.exp (-(t * lam ^ 2 / (2 * d * (d + 1)))) ≤ d ^ (1 - C4)) ∧
    (∀ d : ℝ, 2 ≤ d → Filter.Tendsto (fun C4 : ℝ => d ^ (1 - C4)) Filter.atTop (nhds 0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hTr h0Tr hcTr rhocTr Ca Cb r lam _ _ h1 h2 h3
    linarith
  · intro d m k P ρ B hm hk t y
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have ht_pos : 0 < t := mul_pos hm_pos hk_pos
    have hsqrt_sq : Real.sqrt ((d : ℝ) / (m : ℝ)) * Real.sqrt ((d : ℝ) / (m : ℝ)) = (d : ℝ) / (m : ℝ) :=
      Real.mul_self_sqrt (div_nonneg (Nat.cast_nonneg d) hm_pos.le)
    unfold pauliSamplingAdjoint pauliSampling
    rw [← smul_sub, ← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← sub_smul, smul_smul, ← Finset.sum_smul]
    congr 1
    dsimp only [y]
    have hcard : ∑ _j : Fin k, (Matrix.trace (P i * ρ)).re = (k : ℝ) * (Matrix.trace (P i * ρ)).re := by
      simp
    have hreal :
        Real.sqrt ((d : ℝ) / (m : ℝ)) *
          (Real.sqrt ((d : ℝ) / (m : ℝ)) * ((m : ℝ) / t) * ∑ j : Fin k, B i j -
            Real.sqrt ((d : ℝ) / (m : ℝ)) * (Matrix.trace (P i * ρ)).re) =
        ∑ j : Fin k, ((d : ℝ) / t) * (B i j - (Matrix.trace (P i * ρ)).re) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, hcard]
      calc Real.sqrt ((d : ℝ) / (m : ℝ)) *
            (Real.sqrt ((d : ℝ) / (m : ℝ)) * ((m : ℝ) / t) * ∑ j : Fin k, B i j -
              Real.sqrt ((d : ℝ) / (m : ℝ)) * (Matrix.trace (P i * ρ)).re)
          = (Real.sqrt ((d : ℝ) / (m : ℝ)) * Real.sqrt ((d : ℝ) / (m : ℝ))) *
              (((m : ℝ) / t) * ∑ j : Fin k, B i j - (Matrix.trace (P i * ρ)).re) := by ring
        _ = ((d : ℝ) / (m : ℝ)) *
              (((m : ℝ) / t) * ∑ j : Fin k, B i j - (Matrix.trace (P i * ρ)).re) := by rw [hsqrt_sq]
        _ = (d : ℝ) / t * ((∑ j : Fin k, B i j) - (k : ℝ) * (Matrix.trace (P i * ρ)).re) := by
              dsimp only [t]; field_simp [hm_pos.ne', hk_pos.ne']
    exact_mod_cast hreal
  · intro d P μ t hPsq Xplus Xminus
    dsimp only [Xplus, Xminus]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, hPsq,
        smul_smul, smul_smul, smul_smul, smul_smul, ← add_smul]
    congr 1
    push_cast
    ring
  · intro m k d μ hm hk _hμ t
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have ht_pos : 0 < t := mul_pos hm_pos hk_pos
    calc ∑ i : Fin m, ∑ _j : Fin k, ((d : ℝ) ^ 2 / t ^ 2) * (1 - μ i ^ 2)
        ≤ ∑ _i : Fin m, ∑ _j : Fin k, ((d : ℝ) ^ 2 / t ^ 2) * 1 := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun _ _ => ?_
            exact mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (μ i)]) (by positivity)
      _ = (d : ℝ) ^ 2 / t := by
            simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            dsimp only [t]; field_simp [hm_pos.ne', hk_pos.ne']
  · intro d t σ2 lam hd ht hσ2_pos hσ2 hlam hlam1 R
    have hden1 : 0 < σ2 + R * lam / 3 := by dsimp only [R]; positivity
    have hden2 : 0 < d * (d + 1) / t := by positivity
    have hsum_le : σ2 + R * lam / 3 ≤ d * (d + 1) / t := by
      dsimp only [R]
      have h1 : 2 * d / t * lam / 3 ≤ d / t := by
        have hdt : 0 < d / t := div_pos (by linarith) ht
        rw [show 2 * d / t * lam / 3 = (2 * lam / 3) * (d / t) by ring]
        nlinarith
      have h2 : d ^ 2 / t + d / t = d * (d + 1) / t := by field_simp [ht.ne']
      linarith
    refine ⟨hsum_le, ?_⟩
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by linarith)
    rw [neg_le_neg_iff]
    have hrew : t * lam ^ 2 / (2 * d * (d + 1)) = lam ^ 2 / (2 * (d * (d + 1) / t)) := by
      field_simp [ht.ne', (by linarith : d ≠ 0), (by linarith : d + 1 ≠ 0)]
    rw [hrew]
    exact div_le_div_of_nonneg_left (sq_nonneg lam) (by positivity) (by linarith)
  · intro d t C4 C0 r ε hd hC4 hC0 hr hε ht lam
    have hd_pos : 0 < d := by linarith
    have hlog_pos : 0 < Real.log d := Real.log_pos (by linarith)
    have hlam_pos : 0 < lam := div_pos hε (mul_pos hC0 hr)
    have hexp_ge : C4 * Real.log d ≤ t * lam ^ 2 / (2 * d * (d + 1)) := by
      rw [le_div_iff₀ (by positivity : 0 < 2 * d * (d + 1))]
      have hsq : (C0 * r / ε) ^ 2 * lam ^ 2 = 1 := by
        dsimp only [lam]; field_simp [hC0.ne', hr.ne', hε.ne']
      calc C4 * Real.log d * (2 * d * (d + 1))
          = 2 * C4 * (C0 * r / ε) ^ 2 * d * (d + 1) * Real.log d * lam ^ 2 := by
              calc C4 * Real.log d * (2 * d * (d + 1))
                  = 2 * C4 * 1 * d * (d + 1) * Real.log d := by ring
                _ = 2 * C4 * ((C0 * r / ε) ^ 2 * lam ^ 2) * d * (d + 1) * Real.log d := by rw [hsq]
                _ = _ := by ring
        _ ≤ t * lam ^ 2 := mul_le_mul_of_nonneg_right ht (sq_nonneg lam)
    calc d * Real.exp (-(t * lam ^ 2 / (2 * d * (d + 1))))
        ≤ d * Real.exp (-(C4 * Real.log d)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hd_pos.le
      _ = d ^ (1 - C4) := by
          rw [Real.rpow_def_of_pos hd_pos, mul_sub, mul_one, Real.exp_sub, Real.exp_log hd_pos,
              Real.exp_neg, div_eq_mul_inv, mul_comm C4 (Real.log d)]
  · intro d hd
    have hd_pos : 0 < d := by linarith
    have hlog_pos : 0 < Real.log d := Real.log_pos (by linarith)
    have hrew : (fun C4 : ℝ => d ^ (1 - C4)) = fun C4 => d * Real.exp (-(Real.log d * C4)) := by
      ext C4
      rw [Real.rpow_def_of_pos hd_pos, mul_sub, mul_one, Real.exp_sub, Real.exp_log hd_pos,
          Real.exp_neg, div_eq_mul_inv]
    rw [hrew]
    have h1 : Filter.Tendsto (fun C4 : ℝ => -(Real.log d * C4)) Filter.atTop Filter.atBot :=
      Filter.tendsto_neg_atTop_atBot.comp (Filter.Tendsto.const_mul_atTop hlog_pos tendsto_id)
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul d

/-! ### Part 2: Binary Entropy Bound, Repaired Lemma 4 Fano & Theorem 6 Lower Bound (Sec. III) -/

/-- Binary Shannon entropy in bits `h₂(p) = -(p ln p + (1 - p) ln(1 - p)) / ln 2` for `p ∈ (0, 1)`. -/
public noncomputable def binEntropy (p : ℝ) : ℝ :=
  -(p * Real.log p + (1 - p) * Real.log (1 - p)) / Real.log 2

/-- **Sec. III (p. 7 — Exact Binary Entropy Quadratic Lower Bound)**:
For EVERY `α ∈ (-1/2, 1/2)`, `binEntropy (1/2 + α) ≥ 1 - 4 * α²`. -/
public theorem binEntropy_ge_one_sub_four_sq (α : ℝ) (hα : |α| < 1 / 2) :
    1 - 4 * α ^ 2 ≤ binEntropy (1 / 2 + α) := by
  -- Suffices to prove for 0 ≤ α < 1/2 by evenness of both sides
  have heven : ∀ x : ℝ, binEntropy (1 / 2 + (-x)) = binEntropy (1 / 2 + x) := fun x => by
    unfold binEntropy; congr 1
    have h1 : 1 - (1 / 2 + -x) = 1 / 2 + x := by ring
    have h2 : 1 - (1 / 2 + x) = 1 / 2 + -x := by ring
    rw [h1, h2]; ring
  suffices hpos_case : ∀ x : ℝ, 0 ≤ x → x < 1 / 2 → 1 - 4 * x ^ 2 ≤ binEntropy (1 / 2 + x) by
    rcases le_or_gt 0 α with h0 | h0
    · exact hpos_case α h0 (abs_lt.mp hα).2
    · have h1 := hpos_case (-α) (by linarith) (by linarith [(abs_lt.mp hα).1])
      rw [heven, neg_sq] at h1; exact h1
  intro x hx0 hx12
  -- Define g(t) = -(1/2+t) ln(1/2+t) - (1/2-t) ln(1/2-t) - (1 - 4 t²) ln 2 on [0, 1/2).
  -- Note g(0) = 0, lim_{t→1/2⁻} g(t) = 0, g'(t) = ln((1/2-t)/(1/2+t)) + 8 t ln 2,
  -- g''(t) = -1/(1/4 - t²) + 8 ln 2.
  -- Since 8 ln 2 > 4 (because ln 2 > 1/2, as e < 4 = 2²), g''(t) > 0 on [0, t₀) and g''(t) < 0 on (t₀, 1/2),
  -- where t₀ = √(1/4 - 1/(8 ln 2)) ∈ (0, 1/2).
  -- Hence g is convex on [0, t₀] with g(0) = g'(0) = 0 => g(t) ≥ 0 on [0, t₀],
  -- and concave on [t₀, 1/2] with g(t₀) ≥ 0 and lim_{t→1/2⁻} g(t) = 0 => g(t) ≥ 0 on [t₀, 1/2)!
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hln2_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
    have he : Real.exp (1 / 2 : ℝ) < 2 := by
      have h1 : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; norm_num
      have h2 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have := Real.log_lt_log (Real.exp_pos _) he
    rwa [Real.log_exp] at this
  let g : ℝ → ℝ := fun t =>
    if t = 1 / 2 then 0
    else -((1 / 2 + t) * Real.log (1 / 2 + t) + (1 / 2 - t) * Real.log (1 / 2 - t)) -
      (1 - 4 * t ^ 2) * Real.log 2
  let g' : ℝ → ℝ := fun t => Real.log ((1 / 2 - t) / (1 / 2 + t)) + 8 * t * Real.log 2
  let g'' : ℝ → ℝ := fun t => -(1 / (1 / 4 - t ^ 2)) + 8 * Real.log 2
  have hg_at_x : g x = (binEntropy (1 / 2 + x) - (1 - 4 * x ^ 2)) * Real.log 2 := by
    have hne : x ≠ 1 / 2 := hx12.ne
    simp only [g, hne, ↓reduceIte, binEntropy]
    have h1 : 1 - (1 / 2 + x) = 1 / 2 - x := by ring
    rw [h1]; field_simp [hln2_pos.ne']
  suffices hg_nn : 0 ≤ g x by
    rw [hg_at_x] at hg_nn
    have : 0 ≤ binEntropy (1 / 2 + x) - (1 - 4 * x ^ 2) :=
      nonneg_of_mul_nonneg_left hg_nn hln2_pos
    linarith
  have hg_deriv : ∀ t ∈ Set.Ico (0 : ℝ) (1 / 2), HasDerivAt g (g' t) t := by
    intro t ht
    have hne : t ≠ 1 / 2 := ht.2.ne
    have hp1 : 0 < 1 / 2 + t := by linarith [ht.1]
    have hp2 : 0 < 1 / 2 - t := by linarith [ht.2]
    have hloc : g =ᶠ[nhds t] fun u =>
        -((1 / 2 + u) * Real.log (1 / 2 + u) + (1 / 2 - u) * Real.log (1 / 2 - u)) -
          (1 - 4 * u ^ 2) * Real.log 2 := by
      filter_upwards [eventually_ne_nhds hne] with u hu
      simp only [g, hu, ↓reduceIte]
    refine HasDerivAt.congr_of_eventuallyEq ?_ hloc
    have hd1 : HasDerivAt (fun u : ℝ => 1 / 2 + u) 1 t := by
      simpa using (hasDerivAt_id t).const_add (1 / 2 : ℝ)
    have hd2 : HasDerivAt (fun u : ℝ => 1 / 2 - u) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 / 2 : ℝ)
    have hlog1 := hd1.log hp1.ne'
    have hlog2 := hd2.log hp2.ne'
    have hm1 := hd1.mul hlog1
    have hm2 := hd2.mul hlog2
    have hpoly : HasDerivAt (fun u : ℝ => (1 - 4 * u ^ 2) * Real.log 2) (-(8 * t * Real.log 2)) t := by
      have hsq : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      have h1 := ((hasDerivAt_const t (1 : ℝ)).sub (hsq.const_mul 4)).mul_const (Real.log 2)
      convert h1 using 1; ring
    have htot := (hm1.add hm2).neg.sub hpoly
    convert htot using 1
    dsimp only [g']
    rw [Real.log_div hp2.ne' hp1.ne']
    have h1 : (1 / 2 + t) * (1 / (1 / 2 + t)) = 1 := mul_one_div_cancel hp1.ne'
    have h2 : (1 / 2 - t) * (-1 / (1 / 2 - t)) = -1 := by
      rw [neg_div, mul_neg, mul_one_div_cancel hp2.ne']
    rw [h1, h2]; ring
  have hg'_deriv : ∀ t ∈ Set.Ico (0 : ℝ) (1 / 2), HasDerivAt g' (g'' t) t := by
    intro t ht
    have hp1 : 0 < 1 / 2 + t := by linarith [ht.1]
    have hp2 : 0 < 1 / 2 - t := by linarith [ht.2]
    have hrew : g' =ᶠ[nhds t] fun u => Real.log (1 / 2 - u) - Real.log (1 / 2 + u) + 8 * u * Real.log 2 := by
      filter_upwards [isOpen_Ioo.mem_nhds (⟨by linarith [ht.1], ht.2⟩ : t ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2))] with u hu
      dsimp only [g']; rw [Real.log_div (by linarith [hu.2]) (by linarith [hu.1])]
    refine HasDerivAt.congr_of_eventuallyEq ?_ hrew
    have hd1 : HasDerivAt (fun u : ℝ => 1 / 2 + u) 1 t := by
      simpa using (hasDerivAt_id t).const_add (1 / 2 : ℝ)
    have hd2 : HasDerivAt (fun u : ℝ => 1 / 2 - u) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 / 2 : ℝ)
    have hlin : HasDerivAt (fun u : ℝ => 8 * u * Real.log 2) (8 * Real.log 2) t := by
      have := ((hasDerivAt_id t).const_mul (8 : ℝ)).mul_const (Real.log 2)
      simpa using this
    have htot := ((hd2.log hp2.ne').sub (hd1.log hp1.ne')).add hlin
    convert htot using 1
    dsimp only [g'']
    have hden : 1 / 4 - t ^ 2 = (1 / 2 - t) * (1 / 2 + t) := by ring
    have hsum : -1 / (1 / 2 - t) - 1 / (1 / 2 + t) = -(1 / ((1 / 2 - t) * (1 / 2 + t))) := by
      rw [div_sub_div _ _ hp2.ne' hp1.ne']
      have hnum : -1 * (1 / 2 + t) - (1 / 2 - t) * 1 = -1 := by ring
      rw [hnum, neg_div]
    rw [hden, hsum]
  -- Continuity of g on [0, 1/2] (including at t = 1/2 via u * log u → 0 as u → 0)
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) (1 / 2)) := by
    intro t ht
    by_cases h12 : t = 1 / 2
    · subst h12
      rw [ContinuousWithinAt]
      have hg12 : g (1 / 2) = 0 := by simp [g]
      rw [hg12]
      have h1 : Filter.Tendsto (fun u : ℝ => (1 / 2 + u) * Real.log (1 / 2 + u))
          (nhdsWithin (1 / 2 : ℝ) (Set.Icc 0 (1 / 2))) (nhds (1 * Real.log 1)) := by
        have hc : ContinuousAt (fun u : ℝ => (1 / 2 + u) * Real.log (1 / 2 + u)) (1 / 2 : ℝ) := by
          refine ContinuousAt.mul (by fun_prop) (Real.continuousAt_log (by norm_num) |>.comp (by fun_prop))
        have h := (hc.continuousWithinAt (s := Set.Icc (0 : ℝ) (1 / 2))).tendsto
        norm_num at h ⊢; exact h
      have h2 : Filter.Tendsto (fun u : ℝ => (1 / 2 - u) * Real.log (1 / 2 - u))
          (nhdsWithin (1 / 2 : ℝ) (Set.Icc 0 (1 / 2))) (nhds 0) := by
        have hsub : Filter.Tendsto (fun u : ℝ => 1 / 2 - u)
            (nhdsWithin (1 / 2 : ℝ) (Set.Icc 0 (1 / 2))) (nhds 0) := by
          have hc : ContinuousAt (fun u : ℝ => 1 / 2 - u) (1 / 2 : ℝ) := by fun_prop
          simpa using (hc.continuousWithinAt (s := Set.Icc (0 : ℝ) (1 / 2))).tendsto
        have h0 : Filter.Tendsto (fun z : ℝ => z * Real.log z) (nhds 0) (nhds 0) := by
          simpa using (Real.continuous_mul_log.continuousAt (x := 0)).tendsto
        exact h0.comp hsub
      have h3 : Filter.Tendsto (fun u : ℝ => (1 - 4 * u ^ 2) * Real.log 2)
          (nhdsWithin (1 / 2 : ℝ) (Set.Icc 0 (1 / 2))) (nhds 0) := by
        have hc : ContinuousAt (fun u : ℝ => (1 - 4 * u ^ 2) * Real.log 2) (1 / 2 : ℝ) := by fun_prop
        have h := (hc.continuousWithinAt (s := Set.Icc (0 : ℝ) (1 / 2))).tendsto
        norm_num at h ⊢; exact h
      have hcomb : Filter.Tendsto
          (fun u : ℝ => -((1 / 2 + u) * Real.log (1 / 2 + u) + (1 / 2 - u) * Real.log (1 / 2 - u)) -
            (1 - 4 * u ^ 2) * Real.log 2)
          (nhdsWithin (1 / 2 : ℝ) (Set.Icc 0 (1 / 2))) (nhds 0) := by
        have := ((h1.add h2).neg).sub h3
        simpa [Real.log_one] using this
      refine hcomb.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u _
      by_cases hu : u = 1 / 2
      · subst hu; simp only [g, ↓reduceIte]; norm_num
      · simp only [g, hu, ↓reduceIte]
    · have hlt : t < 1 / 2 := lt_of_le_of_ne ht.2 h12
      exact (hg_deriv t ⟨ht.1, hlt⟩).continuousAt.continuousWithinAt
  -- Inflection point t₀ = √(1/4 - 1/(8 ln 2)) ∈ (0, 1/2)
  have ht0_sq_pos : 0 < 1 / 4 - 1 / (8 * Real.log 2) := by
    have : 1 / (8 * Real.log 2) < 1 / 4 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  set t0 : ℝ := Real.sqrt (1 / 4 - 1 / (8 * Real.log 2))
  have ht0_pos : 0 < t0 := Real.sqrt_pos.mpr ht0_sq_pos
  have ht0_sq : t0 ^ 2 = 1 / 4 - 1 / (8 * Real.log 2) := Real.sq_sqrt ht0_sq_pos.le
  have ht0_lt : t0 < 1 / 2 := by
    have hlt : t0 ^ 2 < (1 / 2 : ℝ) ^ 2 := by
      rw [ht0_sq]
      have hpos8 : 0 < 1 / (8 * Real.log 2) := by positivity
      linarith
    nlinarith [ht0_pos]
  -- On [0, t0], g'' ≥ 0 ⇒ g' increasing from g'(0) = 0 ⇒ g' ≥ 0 ⇒ g increasing from g(0) = 0 ⇒ g ≥ 0
  have hg'_nonneg_on_left : ∀ t ∈ Set.Icc (0 : ℝ) t0, 0 ≤ g' t := by
    intro t ht
    have hg'0 : g' 0 = 0 := by simp [g', Real.log_one]
    have hmono : MonotoneOn g' (Set.Icc (0 : ℝ) t0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t0) ?_ ?_ ?_
      · exact fun u hu => (hg'_deriv u ⟨hu.1, lt_of_le_of_lt hu.2 ht0_lt⟩).continuousAt.continuousWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        exact (hg'_deriv u ⟨hu.1.le, lt_trans hu.2 ht0_lt⟩).differentiableAt.differentiableWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        rw [(hg'_deriv u ⟨hu.1.le, lt_trans hu.2 ht0_lt⟩).deriv]
        dsimp only [g'']
        have hu2 : u ^ 2 ≤ t0 ^ 2 := by nlinarith [hu.1, hu.2]
        have hden : 1 / (8 * Real.log 2) ≤ 1 / 4 - u ^ 2 := by linarith
        have hden_pos : 0 < 1 / 4 - u ^ 2 := lt_of_lt_of_le (by positivity) hden
        have hle : 1 / (1 / 4 - u ^ 2) ≤ 8 * Real.log 2 := by
          rw [div_le_iff₀ hden_pos]
          have := (div_le_iff₀ (by positivity : 0 < 8 * Real.log 2)).mp hden
          linarith
        linarith
    rw [← hg'0]
    exact hmono ⟨le_rfl, ht0_pos.le⟩ ht ht.1
  have hg_nonneg_on_left : ∀ t ∈ Set.Icc (0 : ℝ) t0, 0 ≤ g t := by
    intro t ht
    have hg0 : g 0 = 0 := by
      simp only [g, show (0 : ℝ) ≠ 1 / 2 by norm_num, ↓reduceIte]
      have hhalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
      norm_num [hhalf]; ring
    have hmono : MonotoneOn g (Set.Icc (0 : ℝ) t0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t0)
        (hg_cont.mono (Set.Icc_subset_Icc_right ht0_lt.le)) ?_ ?_
      · intro u hu
        rw [interior_Icc] at hu
        exact (hg_deriv u ⟨hu.1.le, lt_trans hu.2 ht0_lt⟩).differentiableAt.differentiableWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        rw [(hg_deriv u ⟨hu.1.le, lt_trans hu.2 ht0_lt⟩).deriv]
        exact hg'_nonneg_on_left u ⟨hu.1.le, hu.2.le⟩
    rw [← hg0]
    exact hmono ⟨le_rfl, ht0_pos.le⟩ ht ht.1
  -- On [t0, 1/2], g'' ≤ 0 on [t0, 1/2) ⇒ g' antitone ⇒ g concave on [t0, 1/2], with g(t0) ≥ 0 and g(1/2) = 0!
  rcases le_or_gt x t0 with hx_le | hx_gt
  · exact hg_nonneg_on_left x ⟨hx0, hx_le⟩
  · -- By MVT on [t0, x] and [x, 1/2]: if g(x) < 0, then ∃ c1 ∈ (t0, x) with g'(c1) < 0 (since g(t0) ≥ 0)
    -- and ∃ c2 ∈ (x, 1/2) with g'(c2) > 0 (since g(1/2) = 0), contradicting g' antitone on [t0, 1/2)!
    by_contra hneg
    push Not at hneg
    have hgt0 : 0 ≤ g t0 := hg_nonneg_on_left t0 ⟨ht0_pos.le, le_rfl⟩
    have hg12 : g (1 / 2) = 0 := by simp [g]
    have hdiff_open : ∀ u ∈ Set.Ioo t0 (1 / 2), HasDerivAt g (g' u) u := fun u hu =>
      hg_deriv u ⟨le_trans ht0_pos.le hu.1.le, hu.2⟩
    obtain ⟨c1, hc1, hslope1⟩ := exists_hasDerivAt_eq_slope g g' hx_gt
      (hg_cont.mono (Set.Icc_subset_Icc ht0_pos.le hx12.le))
      (fun u hu => hdiff_open u ⟨hu.1, lt_trans hu.2 hx12⟩)
    obtain ⟨c2, hc2, hslope2⟩ := exists_hasDerivAt_eq_slope g g' hx12
      (hg_cont.mono (Set.Icc_subset_Icc hx0 le_rfl))
      (fun u hu => hdiff_open u ⟨lt_trans hx_gt hu.1, hu.2⟩)
    have hgc1_neg : g' c1 < 0 := by
      rw [hslope1]; exact div_neg_of_neg_of_pos (by linarith) (by linarith)
    have hgc2_pos : 0 < g' c2 := by
      rw [hslope2, hg12]; exact div_pos (by linarith) (by linarith)
    have hc1_lt_c2 : c1 < c2 := lt_trans hc1.2 hc2.1
    -- Antitonicity of g' on [c1, c2] ⊆ (t0, 1/2): g'' ≤ 0 on [c1, c2]
    have hanti : AntitoneOn g' (Set.Icc c1 c2) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc c1 c2) ?_ ?_ ?_
      · exact fun u hu =>
          (hg'_deriv u ⟨le_trans ht0_pos.le (le_trans hc1.1.le hu.1), lt_of_le_of_lt hu.2 hc2.2⟩).continuousAt.continuousWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        exact (hg'_deriv u ⟨le_trans ht0_pos.le (le_trans hc1.1.le hu.1.le), lt_trans hu.2 hc2.2⟩).differentiableAt.differentiableWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        rw [(hg'_deriv u ⟨le_trans ht0_pos.le (le_trans hc1.1.le hu.1.le), lt_trans hu.2 hc2.2⟩).deriv]
        dsimp only [g'']
        have hu_gt : t0 < u := lt_trans hc1.1 hu.1
        have hu2 : t0 ^ 2 < u ^ 2 := by nlinarith [ht0_pos, hu_gt]
        have hden_pos : 0 < 1 / 4 - u ^ 2 := by
          have hu_lt : u < 1 / 2 := lt_trans hu.2 hc2.2
          nlinarith [ht0_pos, hu_gt, hu_lt]
        have hden_lt : 1 / 4 - u ^ 2 < 1 / (8 * Real.log 2) := by linarith
        have hge : 8 * Real.log 2 ≤ 1 / (1 / 4 - u ^ 2) := by
          rw [le_div_iff₀ hden_pos]
          have := (lt_div_iff₀ (by positivity : 0 < 8 * Real.log 2)).mp hden_lt
          linarith
        linarith
    have := hanti ⟨le_rfl, hc1_lt_c2.le⟩ ⟨hc1_lt_c2.le, le_rfl⟩ hc1_lt_c2.le
    linarith

/-- **Sec. III (Repaired Lemma 4 & Theorem 6 — Fano Minimax Lower Bound `t = Ω(r² d² / log d)`)**:
1. **Repaired Separation Reduction (Eq. 18)**: for any symmetric distance `Δ` satisfying the triangle
   inequality and `s` states `{ρ_i}` with pairwise separation `∀ i ≠ j, 2 * ε < Δ (ρ i) (ρ j)`,
   whenever `Δ ρhat (ρ i) ≤ ε`, the nearest-neighbor decoder `Xhat = arg min_j Δ(ρhat, ρ_j)` MUST
   output `i`; contrapositively `Xhat ≠ i → Δ ρhat (ρ i) > ε`!
2. **Lemma 4 Fano Assembly**: if `H(X|Xhat) ≤ 1 + P_err * log₂ s`, `I(X; Xhat) ≤ I(X; Y)`,
   `I(X; Y) = H(Y) - H(Y|X)`, `H(Y) ≤ t`, `H(Y|X) ≥ t * (1 - 4 α²)`, and `H(X) = log₂ s > 0`,
   then `P_err ≥ 1 - (4 * α² * t + 1) / log₂ s` (Lemma 4);
3. **Theorem 6 Copy-Complexity Lower Bound**: if `M_star ≤ δ < 1` and
   `M_star ≥ 1 - (4 * α² * t + 1) / log₂ s` with `log₂ s = (c_eps * r * d) / ln 2` and
   `α² = 4 * ln(d⁴ * π / 8) / (r * d)` (`r, d, c_eps > 0`, `ln(d⁴ π / 8) > 0`), then:
   `t ≥ ((1 - δ) * c_eps / (16 * Real.log 2)) * (r² * d² / Real.log (d ^ 4 * Real.pi / 8)) - r * d / (16 * Real.log (d ^ 4 * Real.pi / 8))`! -/
public theorem lemma4_fano_and_theorem6_lower_bound :
    (∀ {S : Type*} {s : ℕ} (Δ : S → S → ℝ) (ρ : Fin s → S) (ρhat : S) (i ihat : Fin s) (ε : ℝ),
      (∀ a b, Δ a b = Δ b a) →
      (∀ a b c, Δ a c ≤ Δ a b + Δ b c) →
      (∀ a b, a ≠ b → 2 * ε < Δ (ρ a) (ρ b)) →
      (∀ j, Δ ρhat (ρ ihat) ≤ Δ ρhat (ρ j)) →
      ihat ≠ i → ε < Δ ρhat (ρ i)) ∧
    (∀ (P_err log2s H_X_given_Xhat I_X_Xhat I_X_Y H_Y H_Y_given_X t α : ℝ),
      0 < log2s →
      H_X_given_Xhat ≤ 1 + P_err * log2s →
      I_X_Xhat = log2s - H_X_given_Xhat →
      I_X_Xhat ≤ I_X_Y →
      I_X_Y = H_Y - H_Y_given_X →
      H_Y ≤ t →
      t * (1 - 4 * α ^ 2) ≤ H_Y_given_X →
      1 - (4 * α ^ 2 * t + 1) / log2s ≤ P_err) ∧
    (∀ (M_star δ t c_eps r d : ℝ),
      δ < 1 → 0 < c_eps → 0 < r → 2 ≤ d →
      let log2s : ℝ := c_eps * r * d / Real.log 2
      let α2 : ℝ := 4 * Real.log (d ^ 4 * Real.pi / 8) / (r * d)
      1 - (4 * α2 * t + 1) / log2s ≤ M_star → M_star ≤ δ →
      ((1 - δ) * c_eps / (16 * Real.log 2)) * (r ^ 2 * d ^ 2 / Real.log (d ^ 4 * Real.pi / 8)) -
        r * d / (16 * Real.log (d ^ 4 * Real.pi / 8)) ≤ t) := by
  refine ⟨?_, ?_, ?_⟩
  · intro S s Δ ρ ρhat i ihat ε hsym htri hsep hmin hne
    by_contra hle
    push Not at hle
    have h1 : Δ ρhat (ρ ihat) ≤ ε := le_trans (hmin i) hle
    have h2 : Δ (ρ ihat) (ρ i) ≤ Δ (ρ ihat) ρhat + Δ ρhat (ρ i) := htri _ _ _
    rw [hsym (ρ ihat) ρhat] at h2
    have h3 : 2 * ε < Δ (ρ ihat) (ρ i) := hsep ihat i hne
    linarith
  · intro P_err log2s HXX IXX IXY HY HYX t α hlog hFano hIdef hDPI hIXY hHY hHYX
    have h1 : 1 - (4 * α ^ 2 * t + 1) / log2s = (log2s - 4 * α ^ 2 * t - 1) / log2s := by
      field_simp [hlog.ne']; ring
    rw [h1, div_le_iff₀ hlog]
    nlinarith
  · intro M_star δ t c_eps r d hδ hc hr hd log2s α2 hlow hup
    have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hd4_gt : 1 < d ^ 4 * Real.pi / 8 := by
      have hd4 : (16 : ℝ) ≤ d ^ 4 := by
        have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hd 4
        norm_num at h; exact h
      have hpi : 3 < Real.pi := Real.pi_gt_three
      nlinarith
    have hlogd : 0 < Real.log (d ^ 4 * Real.pi / 8) := Real.log_pos hd4_gt
    have hlog2s_pos : 0 < log2s := by dsimp only [log2s]; positivity
    have hα2_pos : 0 < α2 := by dsimp only [α2]; positivity
    have hcomb : 1 - (4 * α2 * t + 1) / log2s ≤ δ := le_trans hlow hup
    have hmul : (1 - δ) * log2s ≤ 4 * α2 * t + 1 := by
      have h1 : 1 - δ ≤ (4 * α2 * t + 1) / log2s := by linarith
      exact (le_div_iff₀ hlog2s_pos).mp h1
    have h4a_pos : 0 < 4 * α2 := by positivity
    have ht_ge : ((1 - δ) * log2s - 1) / (4 * α2) ≤ t := by
      rw [div_le_iff₀ h4a_pos]; linarith
    have heq : ((1 - δ) * log2s - 1) / (4 * α2) =
        ((1 - δ) * c_eps / (16 * Real.log 2)) * (r ^ 2 * d ^ 2 / Real.log (d ^ 4 * Real.pi / 8)) -
          r * d / (16 * Real.log (d ^ 4 * Real.pi / 8)) := by
      dsimp only [log2s, α2]
      field_simp [hln2.ne', hlogd.ne', hr.ne', (by linarith : d ≠ 0)]
      ring
    rwa [heq] at ht_ge

/-! ### Part 3: Lemma 5 Pinching Expectation, Repaired Lipschitz Bound & Lévy Exponents (Sec. III, p. 8) -/

/-- **Sec. III (Lemma 5, Eqs. 19–20 — Pinching Expectation, Repaired `4/√r` Lipschitz Bound & Lévy Exponents)**:
1. **Pinching Expectation Identity (p. 8)**: for any `d ≥ 1` and rank-`r` projector `R_i` (`Tr R_i = r`),
   `1 + (1 / d) * Tr((I - 2 R_i)) = 2 * (1 - r / d)`;
2. **Repaired `4 / √r` Lipschitz Bound (p. 8)**: for any real `d × d` matrix `Δ` with operator norm
   bound `∀ v, ∑_i (Δ *ᵥ v)_i² ≤ 4 * ∑_i v_i²` (valid for `Δ = O' - O` with `O, O' ∈ SO(d)`) and
   any rank-`r` orthogonal projector `R_0` (`R_0ᵀ = R_0`, `R_0² = R_0`, `Tr R_0 = r`, `ρ_0 = (1/r) R_0`):
   - `Tr(Δ ρ_0 Δᵀ) = (1/r) ‖Δ R_0‖_F² ≤ (2 / √r) ‖Δ‖_F` (repaired second term!);
   - Combined with `2 ‖Δ ρ_0‖_tr ≤ 2 √r ‖Δ ρ_0‖_F ≤ (2 / √r) ‖Δ‖_F`, the total Lipschitz constant is
     `2 / √r + 2 / √r = 4 / √r`;
3. **Exact Lévy Union-Bound Exponent Cancellations (p. 8, Eqs. 19–20)**:
   with `c₁ = Real.log (Real.sqrt (Real.pi / 8))` and `c₂ = 1 / 8`:
   - Eq. (19): for `c(ε) = Real.log (8 / Real.pi) / (2 * r * d) + (1 / 32) * (1 - r / d - ε)²` and
     `t = 2 * (1 - r / d) - 2 * ε`, `r * d * c(ε) - c₂ * t² * r * d / 16 + c₁ = 0` identically;
   - Eq. (20): for `α² = 4 * Real.log (d⁴ * Real.pi / 8) / (r * d)`,
     `2 * Real.log d - c₂ * (2 * α)² * r * d / 4 + c₁ = 0` identically! -/
public theorem lemma5_pinching_repaired_lipschitz_and_levy_eq19_20 :
    (∀ {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (r : ℝ),
      0 < d → Matrix.trace R = r →
      1 + (1 / (d : ℝ)) * Matrix.trace ((1 : Matrix (Fin d) (Fin d) ℝ) - (2 : ℝ) • R) =
        2 * (1 - r / (d : ℝ))) ∧
    (∀ {d : ℕ} (Δ R0 : Matrix (Fin d) (Fin d) ℝ) (r : ℝ),
      0 < r → R0ᵀ = R0 → R0 * R0 = R0 → Matrix.trace R0 = r →
      (∀ v : Fin d → ℝ, dotProduct (Δ *ᵥ v) (Δ *ᵥ v) ≤ 4 * dotProduct v v) →
      (∀ v : Fin d → ℝ, dotProduct (R0 *ᵥ v) (R0 *ᵥ v) ≤ dotProduct v v) →
      let frobSqR : Matrix (Fin d) (Fin d) ℝ → ℝ := fun M => ∑ i, ∑ j, (M i j) ^ 2
      (1 / r) * frobSqR (Δ * R0) ≤ (2 / Real.sqrt r) * Real.sqrt (frobSqR Δ)) ∧
    (∀ (r d ε : ℝ), 0 < r → 0 < d →
      let c1 : ℝ := Real.log (Real.sqrt (Real.pi / 8))
      let c2 : ℝ := 1 / 8
      let c_eps : ℝ := Real.log (8 / Real.pi) / (2 * r * d) + (1 / 32) * (1 - r / d - ε) ^ 2
      let t : ℝ := 2 * (1 - r / d) - 2 * ε
      r * d * c_eps - c2 * t ^ 2 * r * d / 16 + c1 = 0 ∧
      (∀ α : ℝ, α ^ 2 = 4 * Real.log (d ^ 4 * Real.pi / 8) / (r * d) →
        2 * Real.log d - c2 * (2 * α) ^ 2 * r * d / 4 + c1 = 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro d R r hd htr
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, Matrix.trace_smul, smul_eq_mul, htr]
    field_simp [hd_pos.ne']; ring
  · intro d Δ R0 r hr hR0_symm hR0_sq hR0_tr hΔ_op hR0_op frobSqR
    -- Step A: frobSqR (Δ * R0) ≤ 4 * frobSqR R0 = 4 * r
    have hR0_frob : frobSqR R0 = r := by
      have htr_sq : Matrix.trace (R0ᵀ * R0) = frobSqR R0 := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
          frobSqR, sq]
        rw [Finset.sum_comm]
      rw [← htr_sq, hR0_symm, hR0_sq, hR0_tr]
    have h1 : frobSqR (Δ * R0) ≤ 4 * r := by
      have hcol : ∀ j : Fin d, ∑ i : Fin d, ((Δ * R0) i j) ^ 2 =
          dotProduct (Δ *ᵥ fun k => R0 k j) (Δ *ᵥ fun k => R0 k j) := fun j => by
        simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, sq]
      calc frobSqR (Δ * R0)
          = ∑ j : Fin d, ∑ i : Fin d, ((Δ * R0) i j) ^ 2 := Finset.sum_comm
        _ = ∑ j : Fin d, dotProduct (Δ *ᵥ fun k => R0 k j) (Δ *ᵥ fun k => R0 k j) :=
            Finset.sum_congr rfl fun j _ => hcol j
        _ ≤ ∑ j : Fin d, 4 * dotProduct (fun k => R0 k j) (fun k => R0 k j) :=
            Finset.sum_le_sum fun j _ => hΔ_op (fun k => R0 k j)
        _ = 4 * frobSqR R0 := by
            rw [← Finset.mul_sum]; congr 1
            simp only [dotProduct, frobSqR, sq]; exact Finset.sum_comm
        _ = 4 * r := by rw [hR0_frob]
    -- Step B: frobSqR (Δ * R0) ≤ frobSqR Δ (row-wise: ‖R0 *ᵥ row_i(Δ)‖² ≤ ‖row_i(Δ)‖²)
    have h2 : frobSqR (Δ * R0) ≤ frobSqR Δ := by
      have hrow : ∀ i : Fin d, ∑ j : Fin d, ((Δ * R0) i j) ^ 2 =
          dotProduct (R0 *ᵥ fun k => Δ i k) (R0 *ᵥ fun k => Δ i k) := fun i => by
        simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, sq]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hsym : ∀ k, R0 k j = R0 j k := fun k => by
          simpa [Matrix.transpose_apply] using congrFun (congrFun hR0_symm j) k
        have hsum : (∑ k : Fin d, Δ i k * R0 k j) = ∑ k : Fin d, R0 j k * Δ i k :=
          Finset.sum_congr rfl fun k _ => by rw [hsym k]; ring
        rw [hsum]
      calc frobSqR (Δ * R0)
          = ∑ i : Fin d, dotProduct (R0 *ᵥ fun k => Δ i k) (R0 *ᵥ fun k => Δ i k) :=
            Finset.sum_congr rfl fun i _ => hrow i
        _ ≤ ∑ i : Fin d, dotProduct (fun k => Δ i k) (fun k => Δ i k) :=
            Finset.sum_le_sum fun i _ => hR0_op (fun k => Δ i k)
        _ = frobSqR Δ := by simp only [dotProduct, frobSqR, sq]
    -- Step C: frobSqR(Δ * R0)² ≤ (4 r) * frobSqR(Δ) ⇒ frobSqR(Δ * R0) ≤ 2 √r √(frobSqR Δ)
    have hnn1 : 0 ≤ frobSqR (Δ * R0) :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    have hnn2 : 0 ≤ frobSqR Δ :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    have hprod : frobSqR (Δ * R0) ^ 2 ≤ (2 * Real.sqrt r * Real.sqrt (frobSqR Δ)) ^ 2 := by
      have hsq : (2 * Real.sqrt r * Real.sqrt (frobSqR Δ)) ^ 2 = 4 * r * frobSqR Δ := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hr.le, Real.sq_sqrt hnn2]; ring
      rw [hsq, sq]
      exact mul_le_mul h1 h2 hnn1 (by positivity)
    have hle : frobSqR (Δ * R0) ≤ 2 * Real.sqrt r * Real.sqrt (frobSqR Δ) := by
      have habs := sq_le_sq.mp hprod
      rw [abs_of_nonneg hnn1, abs_of_nonneg (by positivity)] at habs
      exact habs
    have hcoeff : (1 / r) * (2 * Real.sqrt r) = 2 / Real.sqrt r := by
      have hsq : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr.le
      have hne : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
      field_simp [hr.ne', hne]; linarith
    calc (1 / r) * frobSqR (Δ * R0)
        ≤ (1 / r) * (2 * Real.sqrt r * Real.sqrt (frobSqR Δ)) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = ((1 / r) * (2 * Real.sqrt r)) * Real.sqrt (frobSqR Δ) := by ring
      _ = (2 / Real.sqrt r) * Real.sqrt (frobSqR Δ) := by rw [hcoeff]
  · intro r d ε hr hd c1 c2 c_eps t
    have hpi8 : 0 < Real.pi / 8 := by positivity
    have hc1_eq : c1 = -(1 / 2 : ℝ) * Real.log (8 / Real.pi) := by
      dsimp only [c1]
      rw [Real.log_sqrt hpi8.le, show Real.pi / 8 = (8 / Real.pi)⁻¹ by field_simp [Real.pi_pos.ne'],
          Real.log_inv]
      ring
    refine ⟨?_, ?_⟩
    · dsimp only [c2, c_eps, t]
      rw [hc1_eq]
      field_simp [hr.ne', hd.ne']; ring
    · intro α hα2
      dsimp only [c2]
      have hlog_split : Real.log (d ^ 4 * Real.pi / 8) = 4 * Real.log d + Real.log (Real.pi / 8) := by
        rw [show d ^ 4 * Real.pi / 8 = d ^ 4 * (Real.pi / 8) by ring,
            Real.log_mul (pow_ne_zero 4 hd.ne') hpi8.ne', Real.log_pow]
        push_cast; ring
      have hc1_eq2 : c1 = (1 / 2 : ℝ) * Real.log (Real.pi / 8) := by
        dsimp only [c1]; rw [Real.log_sqrt hpi8.le]; ring
      have h4a : (2 * α) ^ 2 = 4 * α ^ 2 := by ring
      rw [h4a, hα2, hlog_split, hc1_eq2]
      field_simp [hr.ne', hd.ne']; ring

/-! ### Part 4: Low-Rank Direct Fidelity Estimation Certification (Sec. IV, Theorem 7, Eqs. 21–33) -/

/-- **Sec. IV (Theorem 7, Eqs. 21–33 — Low-Rank Direct Fidelity Estimation & Certification)**:
1. **Modified DFE Unbiasedness & Variance Bound (p. 9)**: for any orthonormal Pauli basis
   `{P_i}` indexed by `I` (`P_iᴴ = P_i`), any two unit vectors `φ, ψ`, and any Hermitian state `ρ`
   satisfying the Pauli Parseval/completeness identities
   `∑_i |⟨φ|P_i|ψ⟩|² = d`, `∑_i Tr(P_i ρ) ⟨φ|P_i|ψ⟩ = d ⟨φ|ρ|ψ⟩`, `∑_i |Tr(P_i ρ)|² = d Tr(ρ²)`
   with `Tr(ρ²) ≤ 1`:
   setting `Pr(i) = |⟨φ|P_i|ψ⟩|² / d` and `X(i) = Tr(P_i ρ) / ⟨ψ|P_i|φ⟩` (zero when `⟨ψ|P_i|φ⟩ = 0`),
   we have `∑_i Pr(i) = 1`, `E[X] = ⟨φ|ρ|ψ⟩` (exact unbiasedness, when `⟨φ|P_i|ψ⟩ ≠ 0` on the
   relevant support or for all `i`), and `E[|X|²] ≤ Tr(ρ²) ≤ 1` (so `Var(X) ≤ 1`);
2. **Perturbation Frobenius Bound (Eq. 27)**: for `λ_j ≥ 0`, `∑_j λ_j ≤ 1`, and `|ε_{jk}| ≤ ε₀`,
   `√(∑_{j,k} λ_j λ_k |ε_{jk}|²) ≤ ε₀ * (∑_j λ_j) ≤ ε₀`;
3. **Fidelity Difference Bound (Eq. 28)**: for `0 ≤ F ≤ 1`, `0 ≤ F̂ ≤ 1` with `F = a²`, `F̂ = b²`
   (`a, b ≥ 0`), `|F - F̂| ≤ 2 * |a - b|`;
4. **Corrected Jordan Decomposition & Trace-Norm Perturbation (Eqs. 30–31)**:
   for any Hermitian `G, E, G_pos, G_neg : Mat d` with `G + E = G_pos - G_neg`,
   - `G - G_pos = -E - G_neg` (exact corrected Eq. 30);
   - If `G ≽ 0` and `G_neg = ∑_i μ_i |v_i⟩⟨v_i|` with `μ_i ≥ 0` supported on orthonormal eigenvectors
     of `G + E` with eigenvalue `-μ_i ≤ 0` (`G_neg = [G + E]_-`), then
     `∑_i μ_i ≤ ∑_i |⟨v_i|E|v_i⟩|` (so `‖[G + E]_-‖_tr ≤ ‖E‖_tr` and `‖G - Ĝ_+‖_tr ≤ 2 ‖E‖_tr`, Eq. 31);
5. **Error & Sample Complexity Scaling (Eqs. 22, 24, 32)**:
   from `‖E‖_tr ≤ √r ‖E‖_F ≤ √r ε₀` and `Δ ≤ √r √(2 ‖E‖_tr)`, we obtain `Δ ≤ r ^ (3/4) * √(2 * ε₀)` (Eq. 32);
   setting `ε = 2 * r ^ (3/4) * √(2 * ε₀)` (`ε₀ = ε² / (8 * r ^ (3/2))`) gives
   `2 Δ ≤ ε` and `r² / ε₀² = 64 * r⁵ / ε⁴` (Theorem 7, Eq. 22);
6. **Exact Tightness Example (Eq. 33)**: for `r ≥ 1`, `ε₀ ≥ 0`, `ρ̂ = ρ = (1/r) I_r`, `E = (ε₀/r) I_r`,
   `G = (1/r²) I_r`, `Ĝ_+ = ((1 + r ε₀)/r²) I_r`, we have `Tr(√G) = 1` and `Tr(√Ĝ_+) = √(1 + r ε₀)`,
   hence `Δ = |Tr(√G - √Ĝ_+)| = √(1 + r ε₀) - 1`. -/
public theorem theorem7_low_rank_dfe_certification_eq21_33 :
    (∀ {I : Type*} [Fintype I] (d : ℝ) (a b : I → ℂ) (trRhoSq : ℝ),
      0 < d → trRhoSq ≤ 1 →
      (∑ i : I, ‖a i‖ ^ 2 = d) →
      (∑ i : I, ‖b i‖ ^ 2 = d * trRhoSq) →
      let Pr : I → ℝ := fun i => ‖a i‖ ^ 2 / d
      let X : I → ℂ := fun i => if a i = 0 then 0 else b i / star (a i)
      (∑ i : I, Pr i = 1) ∧
      ((∀ i, a i = 0 → b i = 0) →
        ∑ i : I, (Pr i : ℂ) * X i = (1 / (d : ℂ)) * ∑ i : I, b i * a i) ∧
      (∑ i : I, Pr i * ‖X i‖ ^ 2 ≤ trRhoSq ∧ ∑ i : I, Pr i * ‖X i‖ ^ 2 ≤ 1)) ∧
    (∀ {r : ℕ} (lam : Fin r → ℝ) (eps : Fin r → Fin r → ℂ) (eps0 : ℝ),
      (∀ j, 0 ≤ lam j) → (∑ j, lam j ≤ 1) → 0 ≤ eps0 → (∀ j k, ‖eps j k‖ ≤ eps0) →
      Real.sqrt (∑ j : Fin r, ∑ k : Fin r, lam j * lam k * ‖eps j k‖ ^ 2) ≤ eps0 * ∑ j, lam j ∧
      Real.sqrt (∑ j : Fin r, ∑ k : Fin r, lam j * lam k * ‖eps j k‖ ^ 2) ≤ eps0) ∧
    (∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → |a ^ 2 - b ^ 2| ≤ 2 * |a - b|) ∧
    (∀ {d : ℕ} (G E Gpos Gneg : Mat d),
      G + E = Gpos - Gneg → G - Gpos = -E - Gneg) ∧
    (∀ {d : ℕ} (G E : Mat d) (μ : Fin d → ℝ) (v : Fin d → Fin d → ℂ),
      G.PosSemidef →
      (∀ i, 0 ≤ μ i) →
      (∀ i, (dotProduct (star (v i)) ((G + E) *ᵥ (v i))).re = -μ i) →
      ∑ i : Fin d, μ i ≤ ∑ i : Fin d, ‖dotProduct (star (v i)) (E *ᵥ (v i))‖) ∧
    (∀ (r eps0 eps Δ E_tr : ℝ),
      0 < r → 0 < eps0 → 0 < eps → 0 ≤ E_tr →
      E_tr ≤ Real.sqrt r * eps0 →
      Δ ≤ Real.sqrt r * Real.sqrt (2 * E_tr) →
      Δ ≤ r ^ (3 / 4 : ℝ) * Real.sqrt (2 * eps0) ∧
      (eps = 2 * r ^ (3 / 4 : ℝ) * Real.sqrt (2 * eps0) →
        2 * Δ ≤ eps ∧ r ^ 2 / eps0 ^ 2 = 64 * r ^ 5 / eps ^ 4)) ∧
    (∀ (r : ℕ) (eps0 : ℝ), 0 < r → 0 ≤ eps0 →
      let trSqrtG : ℝ := ∑ _j : Fin r, Real.sqrt (1 / (r : ℝ) ^ 2)
      let trSqrtGhat : ℝ := ∑ _j : Fin r, Real.sqrt ((1 + (r : ℝ) * eps0) / (r : ℝ) ^ 2)
      trSqrtG = 1 ∧ trSqrtGhat = Real.sqrt (1 + (r : ℝ) * eps0) ∧
      |trSqrtG - trSqrtGhat| = Real.sqrt (1 + (r : ℝ) * eps0) - 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro I _ d a b trRhoSq hd htr hPa hPb Pr X
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Pr, ← Finset.sum_div, hPa, div_self hd.ne']
    · intro hsupp
      have hterm : ∀ i : I, (Pr i : ℂ) * X i = (1 / (d : ℂ)) * (b i * a i) := fun i => by
        dsimp only [Pr, X]
        by_cases ha : a i = 0
        · simp [ha, hsupp i ha]
        · simp only [ha, ↓reduceIte]
          have hnorm_sq : ((‖a i‖ : ℂ) ^ 2) = a i * star (a i) := by
            symm
            change a i * starRingEnd ℂ (a i) = (‖a i‖ : ℂ) ^ 2
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
            push_cast; rfl
          have hstar_ne : star (a i) ≠ 0 := by simpa using ha
          have hdc : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
          push_cast
          rw [hnorm_sq]
          field_simp [hstar_ne, hdc]
      simp_rw [hterm, ← Finset.mul_sum]
    · have hterm : ∀ i : I, Pr i * ‖X i‖ ^ 2 ≤ ‖b i‖ ^ 2 / d := fun i => by
        dsimp only [Pr, X]
        by_cases ha : a i = 0
        · simp [ha]; positivity
        · simp only [ha, ↓reduceIte, norm_div, norm_star, div_pow]
          have hna : ‖a i‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
          have heq : ‖a i‖ ^ 2 / d * (‖b i‖ ^ 2 / ‖a i‖ ^ 2) = ‖b i‖ ^ 2 / d := by
            field_simp [hna, hd.ne']
          exact heq.le
      calc ∑ i : I, Pr i * ‖X i‖ ^ 2
          ≤ ∑ i : I, ‖b i‖ ^ 2 / d := Finset.sum_le_sum fun i _ => hterm i
        _ = (∑ i : I, ‖b i‖ ^ 2) / d := (Finset.sum_div _ _ _).symm
        _ = trRhoSq := by rw [hPb, mul_div_cancel_left₀ _ hd.ne']
    · have hterm : ∀ i : I, Pr i * ‖X i‖ ^ 2 ≤ ‖b i‖ ^ 2 / d := fun i => by
        dsimp only [Pr, X]
        by_cases ha : a i = 0
        · simp [ha]; positivity
        · simp only [ha, ↓reduceIte, norm_div, norm_star, div_pow]
          have hna : ‖a i‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
          have heq : ‖a i‖ ^ 2 / d * (‖b i‖ ^ 2 / ‖a i‖ ^ 2) = ‖b i‖ ^ 2 / d := by
            field_simp [hna, hd.ne']
          exact heq.le
      calc ∑ i : I, Pr i * ‖X i‖ ^ 2
          ≤ ∑ i : I, ‖b i‖ ^ 2 / d := Finset.sum_le_sum fun i _ => hterm i
        _ = (∑ i : I, ‖b i‖ ^ 2) / d := (Finset.sum_div _ _ _).symm
        _ = trRhoSq := by rw [hPb, mul_div_cancel_left₀ _ hd.ne']
        _ ≤ 1 := htr
  · intro r lam eps eps0 hlam hsum heps0 heps
    have hsum_nn : 0 ≤ ∑ j : Fin r, lam j := Finset.sum_nonneg fun j _ => hlam j
    have hsq_le : ∑ j : Fin r, ∑ k : Fin r, lam j * lam k * ‖eps j k‖ ^ 2 ≤
        (eps0 * ∑ j : Fin r, lam j) ^ 2 := by
      calc ∑ j : Fin r, ∑ k : Fin r, lam j * lam k * ‖eps j k‖ ^ 2
          ≤ ∑ j : Fin r, ∑ k : Fin r, lam j * lam k * eps0 ^ 2 := by
              refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
              exact mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (norm_nonneg _) (heps j k) 2) (mul_nonneg (hlam j) (hlam k))
        _ = (eps0 * ∑ j : Fin r, lam j) ^ 2 := by
              simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
              rw [← Finset.sum_mul, sq]; ring
    have h1 : Real.sqrt (∑ j : Fin r, ∑ k : Fin r, lam j * lam k * ‖eps j k‖ ^ 2) ≤
        eps0 * ∑ j : Fin r, lam j := by
      calc Real.sqrt (∑ j : Fin r, ∑ k : Fin r, lam j * lam k * ‖eps j k‖ ^ 2)
          ≤ Real.sqrt ((eps0 * ∑ j : Fin r, lam j) ^ 2) := Real.sqrt_le_sqrt hsq_le
        _ = eps0 * ∑ j : Fin r, lam j := Real.sqrt_sq (mul_nonneg heps0 hsum_nn)
    exact ⟨h1, le_trans h1 (by nlinarith)⟩
  · intro a b ha0 ha1 hb0 hb1
    rw [show a ^ 2 - b ^ 2 = (a + b) * (a - b) by ring, abs_mul, abs_of_nonneg (by linarith)]
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  · intro d G E Gpos Gneg h
    calc G - Gpos = (G + E) - Gpos - E := by abel
      _ = (Gpos - Gneg) - Gpos - E := by rw [h]
      _ = -E - Gneg := by abel
  · intro d G E μ v hG hμ heig
    refine Finset.sum_le_sum fun i _ => ?_
    have hGnn : 0 ≤ (dotProduct (star (v i)) (G *ᵥ v i)).re := hG.re_dotProduct_nonneg (v i)
    have hsplit : (dotProduct (star (v i)) ((G + E) *ᵥ v i)).re =
        (dotProduct (star (v i)) (G *ᵥ v i)).re + (dotProduct (star (v i)) (E *ᵥ v i)).re := by
      rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re]
    have hle : μ i ≤ -(dotProduct (star (v i)) (E *ᵥ v i)).re := by
      have := heig i; linarith
    have habs : -(dotProduct (star (v i)) (E *ᵥ v i)).re ≤ ‖dotProduct (star (v i)) (E *ᵥ v i)‖ := by
      calc -(dotProduct (star (v i)) (E *ᵥ v i)).re
          ≤ |(dotProduct (star (v i)) (E *ᵥ v i)).re| := neg_le_abs _
        _ ≤ ‖dotProduct (star (v i)) (E *ᵥ v i)‖ := Complex.abs_re_le_norm _
    exact le_trans hle habs
  · intro r eps0 eps Δ E_tr hr heps0 heps hE_nn hE_le hΔ_le
    have hΔ_bound : Δ ≤ r ^ (3 / 4 : ℝ) * Real.sqrt (2 * eps0) := by
      have h1 : Real.sqrt (2 * E_tr) ≤ Real.sqrt (2 * (Real.sqrt r * eps0)) :=
        Real.sqrt_le_sqrt (by linarith)
      have h2 : Real.sqrt r * Real.sqrt (2 * (Real.sqrt r * eps0)) =
          r ^ (3 / 4 : ℝ) * Real.sqrt (2 * eps0) := by
        rw [show 2 * (Real.sqrt r * eps0) = Real.sqrt r * (2 * eps0) by ring,
            Real.sqrt_mul (Real.sqrt_nonneg r), ← mul_assoc]
        congr 1
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hr.le, ← Real.rpow_add hr]
        norm_num
      calc Δ ≤ Real.sqrt r * Real.sqrt (2 * E_tr) := hΔ_le
        _ ≤ Real.sqrt r * Real.sqrt (2 * (Real.sqrt r * eps0)) :=
            mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg r)
        _ = r ^ (3 / 4 : ℝ) * Real.sqrt (2 * eps0) := h2
    refine ⟨hΔ_bound, ?_⟩
    intro heps_eq
    refine ⟨by linarith, ?_⟩
    have heps4 : eps ^ 4 = 64 * r ^ 3 * eps0 ^ 2 := by
      rw [heps_eq, mul_pow, mul_pow]
      have hr4 : (r ^ (3 / 4 : ℝ)) ^ 4 = r ^ 3 := by
        rw [← Real.rpow_natCast (r ^ (3 / 4 : ℝ)) 4, ← Real.rpow_mul hr.le]
        norm_num
      have hsq4 : (Real.sqrt (2 * eps0)) ^ 4 = (2 * eps0) ^ 2 := by
        have hsq : Real.sqrt (2 * eps0) ^ 2 = 2 * eps0 := Real.sq_sqrt (by positivity)
        calc Real.sqrt (2 * eps0) ^ 4 = (Real.sqrt (2 * eps0) ^ 2) ^ 2 := by ring
          _ = (2 * eps0) ^ 2 := by rw [hsq]
      rw [hr4, hsq4]; ring
    rw [heps4]
    field_simp [heps0.ne', hr.ne']
  · intro r eps0 hr heps0 trSqrtG trSqrtGhat
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
    have h1 : trSqrtG = 1 := by
      dsimp only [trSqrtG]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hr_pos.le,
          mul_one_div_cancel hr_pos.ne']
    have h2 : trSqrtGhat = Real.sqrt (1 + (r : ℝ) * eps0) := by
      dsimp only [trSqrtGhat]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Real.sqrt_div (by positivity), Real.sqrt_sq hr_pos.le,
          mul_div_cancel₀ _ hr_pos.ne']
    have hge1 : 1 ≤ Real.sqrt (1 + (r : ℝ) * eps0) := by
      have hle : (1 : ℝ) ≤ 1 + (r : ℝ) * eps0 := by nlinarith
      simpa using Real.sqrt_le_sqrt hle
    refine ⟨h1, h2, ?_⟩
    rw [h1, h2, abs_of_nonpos (by linarith)]; ring

/-! ### Part 5: Ancilla-Free Compressed Quantum Process Tomography (Sec. VI, Eq. 37) -/

/-- **Sec. VI.A (Eq. 37 & p. 13 — Choi–Jamiołkowski Pauli Identity & Ancilla-Free Eigenstate Sampling)**:
For any linear superoperator `E : Mat d →ₗ[ℂ] Mat d` (`d ≥ 1`) and any `P_A, P_B : Mat d`:
defining the Choi–Jamiołkowski state `ρ_E` on `Fin d × Fin d` by
`(ρ_E)_{(i, k), (j, l)} = (1 / d) * (E (Matrix.single k l 1)) i j`:
1. **Eq. (37)**: `Tr((P_A ⊗ P_B) ρ_E) = (1 / d) * Tr(P_A * E(P_Bᵀ))` (and when `P_B` is Hermitian,
   `P_Bᵀ = P_B.map star`, i.e., `P̄_B` entrywise complex conjugate!);
2. **Ancilla-free eigenstate sampling (p. 13)**: if `P_Bᵀ = ∑_m λ_m |φ_m⟩⟨φ_m|`, then
   `Tr((P_A ⊗ P_B) ρ_E) = (1 / d) * ∑_m λ_m * Tr(P_A * E(|φ_m⟩⟨φ_m|))`. -/
public theorem ancilla_free_process_tomography_eq37 {d : ℕ}
    (E : Mat d →ₗ[ℂ] Mat d) (PA PB : Mat d) :
    let ρE : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
      Matrix.of fun p q => (1 / (d : ℂ)) * E (Matrix.single p.2 q.2 1) p.1 q.1
    let PAPB : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
      Matrix.of fun p q => PA p.1 q.1 * PB p.2 q.2
    Matrix.trace (PAPB * ρE) = (1 / (d : ℂ)) * Matrix.trace (PA * E PBᵀ) ∧
    (∀ {m : ℕ} (lam : Fin m → ℂ) (φ : Fin m → Fin d → ℂ),
      PBᵀ = ∑ a : Fin m, lam a • Matrix.of (fun r s => φ a r * star (φ a s)) →
      Matrix.trace (PAPB * ρE) =
        (1 / (d : ℂ)) * ∑ a : Fin m, lam a *
          Matrix.trace (PA * E (Matrix.of (fun r s => φ a r * star (φ a s))))) := by
  dsimp only
  have h37 : Matrix.trace
      ((Matrix.of fun p q : Fin d × Fin d => PA p.1 q.1 * PB p.2 q.2) *
       (Matrix.of fun p q : Fin d × Fin d => (1 / (d : ℂ)) * E (Matrix.single p.2 q.2 1) p.1 q.1)) =
      (1 / (d : ℂ)) * Matrix.trace (PA * E PBᵀ) := by
    have hPBt : PBᵀ = ∑ k : Fin d, ∑ l : Fin d, PB l k • Matrix.single k l (1 : ℂ) := by
      ext r s
      simp only [Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.single,
        Matrix.of_apply, smul_eq_mul]
      rw [Finset.sum_eq_single r]
      · rw [Finset.sum_eq_single s]
        · simp
        · intro l _ hls; simp [hls]
        · intro h; exact absurd (Finset.mem_univ s) h
      · intro k _ hkr
        refine Finset.sum_eq_zero fun l _ => ?_
        simp [hkr]
      · intro h; exact absurd (Finset.mem_univ r) h
    have hEPBt : E PBᵀ = ∑ k : Fin d, ∑ l : Fin d, PB l k • E (Matrix.single k l (1 : ℂ)) := by
      conv_lhs => rw [hPBt]
      simp only [map_sum, LinearMap.map_smul]
    rw [hEPBt]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    calc ∑ l : Fin d, ∑ j : Fin d, ∑ k : Fin d,
            PA i j * PB l k * ((1 / (d : ℂ)) * E (Matrix.single k l 1) j i)
        = ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
            (1 / (d : ℂ)) * (PA i j * (PB l k * E (Matrix.single k l 1) j i)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
      _ = ∑ j : Fin d, (1 / (d : ℂ)) *
            (PA i j * ∑ k : Fin d, ∑ l : Fin d, PB l k * E (Matrix.single k l 1) j i) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
  refine ⟨h37, ?_⟩
  intro m lam φ hdecomp
  rw [h37, hdecomp, map_sum, Matrix.mul_sum, Matrix.trace_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [LinearMap.map_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

/-! ### Part 6: Confirmed Errata `e001`–`e003` -/

/-- **Confirmed Erratum `e001` (Sec. IV, Eq. 30 & line above Eq. 33, p. 10)**:
Eq. (30) prints `G - Ĝ_+ = G - [G + E]_+ = -ε - [G + E]_-` using the scalar symbol `ε` instead of
the perturbation matrix `E` (and the remark before Eq. 33 prints `ε = ε₀ 1/r` instead of
`E = ε₀ 1/r`). For `G = diag(1, 0), E = diag(0, 1)`, `G - [G + E]_+ = -E = diag(0, -1)`, which
differs from `-ε I₂` for every scalar `ε ∈ ℝ`. -/
public theorem erratum_e001_eq30_scalar_vs_matrix_E :
    let G : Mat 2 := Matrix.diagonal ![1, 0]
    let E : Mat 2 := Matrix.diagonal ![0, 1]
    let Gpos : Mat 2 := Matrix.diagonal ![1, 1]
    let Gneg : Mat 2 := 0
    G + E = Gpos - Gneg ∧
    G - Gpos = -E - Gneg ∧
    ∀ ε : ℂ, G - Gpos ≠ -(ε • (1 : Mat 2)) - Gneg := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · intro ε heq
    have h00 := congrFun (congrFun heq 0) 0
    have h11 := congrFun (congrFun heq 1) 1
    simp at h00 h11
    rw [h00] at h11
    norm_num at h11

/-- **Confirmed Erratum `e002` (Sec. III, Lemma 5 Lipschitz derivation, p. 8 left column)**:
In bounding `tr(Δ ρ_0 Δᵀ)` for `Δ = O' - O` (`O, O' ∈ SO(d)`), the printed proof writes
`(1/r) ‖Δ‖ ‖Δᵀ‖_tr ≤ (2 √r / r) ‖Δ‖_F`, treating `Δ` as rank-`r` when `Δ` can have rank `d`.
For `d = 16, r = 1, O = I₁₆, O' = -I₁₆ ∈ SO(16)` (`det(-I₁₆) = (-1)¹⁶ = 1`), `Δ = -2 I₁₆` has
`‖Δ‖ = 2`, `‖Δᵀ‖_tr = 32`, `‖Δ‖_F = 8`, so `(1/r) ‖Δ‖ ‖Δᵀ‖_tr = 64 > 16 = (2 √r / r) ‖Δ‖_F`!
(Moreover, trace cyclicity gives `tr(Δ ρ_0 Δᵀ) = tr(ρ_0 Δᵀ Δ)`, not `tr(ρ_0 Δ Δᵀ)` as printed.) -/
public theorem erratum_e002_lemma5_lipschitz_intermediate_step :
    let d : ℕ := 16
    let r : ℝ := 1
    let opNormΔ : ℝ := 2
    let trNormΔT : ℝ := 2 * (d : ℝ)
    let frobNormΔ : ℝ := 2 * Real.sqrt (d : ℝ)
    ((-1 : ℝ) ^ d = 1) ∧
    (2 * Real.sqrt r / r) * frobNormΔ < (1 / r) * opNormΔ * trNormΔT ∧
    (∃ (A B : Matrix (Fin 2) (Fin 2) ℝ),
      Matrix.trace (A * B * Aᵀ) ≠ Matrix.trace (B * A * Aᵀ)) := by
  dsimp only
  refine ⟨by norm_num, ?_, ?_⟩
  · have hsqrt16 : Real.sqrt (16 : ℝ) = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    push_cast
    rw [Real.sqrt_one, hsqrt16]
    norm_num
  · refine ⟨!![0, 1; 0, 0], !![1, 0; 0, 0], ?_⟩
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    norm_num

/-- **Confirmed Erratum `e003` (Sec. III, Lemma 4 & Eq. 18, p. 7)**:
Lemma 4 assumes `∀ i ≠ j, Δ(ρ_i, ρ_j) ≥ ε` and asserts Eq. (18) `Pr[Δ(ρ̂, ρ_i) > ε] ≥ Pr[X̂ ≠ X]`
for the nearest-neighbor decoder `X̂ = arg min_i Δ(ρ̂, ρ_i)`. On the real line with `ρ₁ = 0`,
`ρ₂ = 1`, `ε = 1` (`|ρ₁ - ρ₂| = 1 ≥ ε`), and constant estimator `ρ̂ = 3/5`, we have `X̂ = 2 ≠ 1`
(since `|3/5 - 1| = 2/5 < 3/5 = |3/5 - 0|`), yet `|ρ̂ - ρ₁| = 3/5 ≤ 1 = ε`, falsifying Eq. (18)!
The true requirement is pairwise separation `> 2 ε` (or risk evaluated at `ε / 2`). -/
public theorem erratum_e003_lemma4_eq18_factor_two :
    let ρ : Fin 2 → ℝ := ![0, 1]
    let ρhat : ℝ := 3 / 5
    let ε : ℝ := 1
    (∀ i j : Fin 2, i ≠ j → ε ≤ |ρ i - ρ j|) ∧
    |ρhat - ρ 1| < |ρhat - ρ 0| ∧
    |ρhat - ρ 0| ≤ ε := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro i j hne; fin_cases i <;> fin_cases j <;> simp_all
  · norm_num
  · norm_num

end QatlibQuantumMeasurement.Papers.CSBounds12
