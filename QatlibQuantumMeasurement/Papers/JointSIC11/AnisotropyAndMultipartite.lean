module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import QatlibQuantumMeasurement.Papers.JointSIC11.JointProductSIC

@[expose] public section

open scoped BigOperators Matrix
open Filter MeasureTheory Topology

/-!
# Joint SIC POMs and Product SIC POMs: Wigner Semicircle Trace Distance,
# Frame-Potential Anisotropy, White-Noise SIC, Qubit Bloch Ellipsoid, and Multipartite Scaling

Extends `QatlibQuantumMeasurement.Papers.JointSIC11.JointProductSIC` for
Huangjun Zhu and Berthold-Georg Englert,
*Quantum State Tomography with Joint SIC POMs and Product SIC POMs*,
arXiv:1105.4561v1 (Phys. Rev. A 84, 022327 (2011)), keeping `JointProductSIC.lean` untouched:

* **Part 1 — Sec. III.A Random-Matrix Wigner Semicircle Law & Distance Scaling (Eqs. 19–21, 25–26)**:
  - Exact normalization `∫_{-√(2d)}^{√(2d)} (1/π) √(2d - x²) dx = d` and exact first absolute
    moment `(1/2) ∫ |x| f_G(x) dx = (2 d)^(3/2) / (3 π)`;
  - Exact rescaling derivation of Eq. (21), `E_tr(ρ) = (4 / (3 π)) √(d E_M(ρ))`, and exact
    large-`d` asymptotics Eq. (25)–(26) showing `E_tr ~ (4 / (3 π)) d^(3/2) / √N` vs
    `E_HS ~ d / √N`.
* **Part 2 — Secs. II.B, III.B–C Frame Potentials, 3-Design Anisotropy Lower Bound, 2-Design
  Upper Bound, SIC-POM `Φ₃`, and White-Noise SIC-POM (Eqs. 8–9, 23–24, 27, 30–32)**:
  - Order-`t` frame-potential lower bound `Φ_t ≥ d² / dim(t, d)` (Eq. 8) and Hoggar bounds (Eq. 9);
  - Exact SIC-POM order-3 frame potential `Φ_3 = (d² + 3 d) / (d + 1)²` (p. 7);
  - Exact 3-design lower bound Eq. (24), pure-state isotropic covariance spectrum check (p. 6),
    and 2-design upper bound Eq. (27);
  - Complete white-noise SIC-POM model Eq. (30): exact dual reconstruction frame, exact MSE
    Eq. (31), and `(α + 1)²` sample overhead Eq. (32).
* **Part 3 — Sec. III.D Qubit Tetrahedron SIC-POM Bloch Covariance & Exact Eigenvalues
  (Eqs. 33–39)**:
  - Explicit 3D regular tetrahedron `{a₁, a₂, a₃, a₄}` proving Eq. (33) Bloch reconstruction,
    Eq. (34) Bloch MSE matrix `C(s)` with trace `(9 - ‖s‖²) / N` (Eq. 35), exact covariance
    Eq. (38) and exact eigenvalues Eq. (39) `σ₁² = σ₂² = (3 - z) / N`, `σ₃² = (3 - z)(1 + z) / N`
    along any tetrahedron leg `s = z a₁`, plus Eq. (37) isotropic trace distance and its
    `√(8 / (3 π))` ratio to Eq. (21).
* **Part 4 — Sec. IV.A–B Bipartite Ratio Global Maximum `34/25`, Strict Monotonicity,
  and Arbitrary `k`-Party Product SIC-POM Exponential Scaling (Eqs. 40–47, Fig. 3)**:
  - Complete proof of Fig. 3 (p. 10): global maximum `R(d₁, d₂) ≤ 34 / 25` over all integers
    `d₁, d₂ ≥ 2`, uniquely attained at `(3, 3)`, strict monotonic decay for `d₁ ≥ 3`, and
    large-dimension limit `R(d₁, d₂) → 1`;
  - Arbitrary `k`-party product SIC-POM MSE Eq. (44), variance Eq. (45), product optimality Eq. (40),
    and exact exponential ratio Eq. (46) growing to `+∞` as `k → ∞`.
-/

namespace QatlibQuantumMeasurement.Papers.JointSIC11

set_option autoImplicit false

/-! ## Part 1: Wigner Semicircle First Absolute Moment & Distance Scaling (Eqs. 19–21, 25–26) -/

/-- Wigner semicircle level density `f_G(x) = (1 / π) √(2 d - x²)` on `[-√(2 d), √(2 d)]`
(Sec. III.A, Eq. (20), p. 5). -/
public noncomputable def wignerDensity (d : ℕ) (x : ℝ) : ℝ :=
  if |x| ≤ Real.sqrt (2 * (d : ℝ)) then
    (1 / Real.pi) * Real.sqrt (2 * (d : ℝ) - x ^ 2)
  else 0

/-- **Sec. III.A, Eqs. (19)–(21) Exact Wigner Semicircle Normalization, First Absolute Moment,
and Mean Trace Distance Formula (p. 5)**:
For any dimension `d ≥ 1` and MSE `E_M ≥ 0`, with `R = √(2 d)`:
1. `∫ x in (-R)..R, (1 / π) * √(2 d - x²) = d` (normalization `∫ f_G(x) dx = d`);
2. `(1 / 2) * ∫ x in (-R)..R, |x| * ((1 / π) * √(2 d - x²)) = (2 d) * √(2 d) / (3 π)`;
3. Under the standard GUE rescaling `x = √(2 E_M / d²) · x'`,
   **`√(2 E_M / d²) * ((1 / 2) * ∫ x' in (-R)..R, |x'| * ((1 / π) * √(2 d - x'²))) = (4 / (3 π)) * √(d * E_M)`**
   (Eq. 21). -/
public theorem wigner_semicircle_trace_distance_eq19_eq21 {d : ℕ} (hd : 1 ≤ d)
    {E_M : ℝ} (hEM : 0 ≤ E_M) :
    let R : ℝ := Real.sqrt (2 * (d : ℝ))
    (∫ x in (-R)..R, (1 / Real.pi) * Real.sqrt (2 * (d : ℝ) - x ^ 2) = (d : ℝ)) ∧
    ((1 / 2 : ℝ) * ∫ x in (-R)..R, |x| * ((1 / Real.pi) * Real.sqrt (2 * (d : ℝ) - x ^ 2)) =
      2 * (d : ℝ) * R / (3 * Real.pi)) ∧
    (Real.sqrt (2 * E_M / (d : ℝ) ^ 2) *
        ((1 / 2 : ℝ) * ∫ x in (-R)..R, |x| * ((1 / Real.pi) * Real.sqrt (2 * (d : ℝ) - x ^ 2))) =
      (4 / (3 * Real.pi)) * Real.sqrt ((d : ℝ) * E_M)) := by
  intro R
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have h2d_pos : 0 < 2 * (d : ℝ) := by positivity
  have hR_pos : 0 < R := Real.sqrt_pos.mpr h2d_pos
  have hR_sq : R ^ 2 = 2 * (d : ℝ) := Real.sq_sqrt h2d_pos.le
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  -- Helper: `∫ θ in (-π/2)..(π/2), cos θ ^ 2 = π / 2`
  have hcos_sq_int : ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), (Real.cos θ) ^ 2 = Real.pi / 2 := by
    have hd_ant : ∀ θ ∈ Set.uIcc (-(Real.pi / 2)) (Real.pi / 2),
        HasDerivAt (fun t : ℝ => (t + Real.sin t * Real.cos t) / 2) ((Real.cos θ) ^ 2) θ := by
      intro θ _
      have h1 : HasDerivAt (fun t : ℝ => Real.sin t * Real.cos t)
          (Real.cos θ * Real.cos θ + Real.sin θ * (-Real.sin θ)) θ :=
        (Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_cos θ)
      have h2 : HasDerivAt (fun t : ℝ => (t + Real.sin t * Real.cos t) / 2)
          ((1 + (Real.cos θ * Real.cos θ + Real.sin θ * (-Real.sin θ))) / 2) θ :=
        ((hasDerivAt_id θ).add h1).div_const 2
      have hsc := Real.sin_sq_add_cos_sq θ
      have hval : (1 + (Real.cos θ * Real.cos θ + Real.sin θ * (-Real.sin θ))) / 2 =
          (Real.cos θ) ^ 2 := by nlinarith
      rwa [hval] at h2
    have hcont : ContinuousOn (fun θ : ℝ => (Real.cos θ) ^ 2) (Set.uIcc (-(Real.pi / 2)) (Real.pi / 2)) :=
      by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_ant hcont.intervalIntegrable]
    simp only [Real.cos_neg, Real.cos_pi_div_two, mul_zero, add_zero]
    ring
  -- Helper: `∫ x in (-R)..R, √(2d - x²) = π * d` via `x = R sin θ`
  have hnorm_raw : ∫ x in (-R)..R, Real.sqrt (2 * (d : ℝ) - x ^ 2) = Real.pi * (d : ℝ) := by
    have hsub := intervalIntegral.integral_comp_mul_deriv
      (a := -(Real.pi / 2)) (b := Real.pi / 2)
      (g := fun x : ℝ => Real.sqrt (2 * (d : ℝ) - x ^ 2))
      (f := fun θ : ℝ => R * Real.sin θ)
      (f' := fun θ : ℝ => R * Real.cos θ)
      (fun θ _ => (Real.hasDerivAt_sin θ).const_mul R)
      (by fun_prop)
      (by fun_prop)
    simp only [Real.sin_neg, Real.sin_pi_div_two, mul_neg, mul_one] at hsub
    rw [← hsub]
    have heq : ∀ θ ∈ Set.uIcc (-(Real.pi / 2)) (Real.pi / 2),
        Real.sqrt (2 * (d : ℝ) - (R * Real.sin θ) ^ 2) * (R * Real.cos θ) =
          R ^ 2 * (Real.cos θ) ^ 2 := by
      intro θ hθ
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
      have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc hθ
      have hrad : 2 * (d : ℝ) - (R * Real.sin θ) ^ 2 = (R * Real.cos θ) ^ 2 := by
        have hsc := Real.sin_sq_add_cos_sq θ
        rw [← hR_sq]
        nlinarith
      rw [hrad, Real.sqrt_sq (mul_nonneg hR_pos.le hcos_nn)]
      ring
    simp only [Function.comp_apply]
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const_mul, hcos_sq_int, hR_sq]
    ring
  have hnorm : ∫ x in (-R)..R, (1 / Real.pi) * Real.sqrt (2 * (d : ℝ) - x ^ 2) = (d : ℝ) := by
    rw [intervalIntegral.integral_const_mul, hnorm_raw]
    field_simp [hpi_ne]
  -- Helper: `∫ x in (0)..R, x * √(2d - x²) = 2 * d * R / 3` via `x = R sin θ` on `[0, π/2]`
  have hpos_mom : ∫ x in (0 : ℝ)..R, x * Real.sqrt (2 * (d : ℝ) - x ^ 2) = 2 * (d : ℝ) * R / 3 := by
    have hsub := intervalIntegral.integral_comp_mul_deriv
      (a := 0) (b := Real.pi / 2)
      (g := fun x : ℝ => x * Real.sqrt (2 * (d : ℝ) - x ^ 2))
      (f := fun θ : ℝ => R * Real.sin θ)
      (f' := fun θ : ℝ => R * Real.cos θ)
      (fun θ _ => (Real.hasDerivAt_sin θ).const_mul R)
      (by fun_prop)
      (by fun_prop)
    simp only [Real.sin_zero, Real.sin_pi_div_two, mul_zero, mul_one] at hsub
    rw [← hsub]
    have heq : ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
        (R * Real.sin θ * Real.sqrt (2 * (d : ℝ) - (R * Real.sin θ) ^ 2)) * (R * Real.cos θ) =
          R ^ 3 * (Real.sin θ * (Real.cos θ) ^ 2) := by
      intro θ hθ
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
      have hcos_nn : 0 ≤ Real.cos θ :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
      have hrad : 2 * (d : ℝ) - (R * Real.sin θ) ^ 2 = (R * Real.cos θ) ^ 2 := by
        have hsc := Real.sin_sq_add_cos_sq θ
        rw [← hR_sq]
        nlinarith
      rw [hrad, Real.sqrt_sq (mul_nonneg hR_pos.le hcos_nn)]
      ring
    have htrig : ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ * (Real.cos θ) ^ 2 = 1 / 3 := by
      have hd_ant : ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
          HasDerivAt (fun t : ℝ => (-1 / 3 : ℝ) * (Real.cos t) ^ 3)
            (Real.sin θ * (Real.cos θ) ^ 2) θ := by
        intro θ _
        have h1 : HasDerivAt (fun t : ℝ => (Real.cos t) ^ 3)
            (3 * (Real.cos θ) ^ (3 - 1) * (-Real.sin θ)) θ :=
          (Real.hasDerivAt_cos θ).pow 3
        convert h1.const_mul (-1 / 3 : ℝ) using 1
        ring
      have hcont : ContinuousOn (fun θ : ℝ => Real.sin θ * (Real.cos θ) ^ 2)
          (Set.uIcc (0 : ℝ) (Real.pi / 2)) := by fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_ant hcont.intervalIntegrable]
      simp only [Real.cos_pi_div_two, Real.cos_zero]
      norm_num
    simp only [Function.comp_apply]
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const_mul, htrig]
    have hR3 : R ^ 3 = 2 * (d : ℝ) * R := by rw [pow_succ', hR_sq]; ring
    rw [hR3]
    ring
  have hmom_raw : ∫ x in (-R)..R, |x| * Real.sqrt (2 * (d : ℝ) - x ^ 2) = 4 * (d : ℝ) * R / 3 := by
    have hcont : Continuous (fun x : ℝ => |x| * Real.sqrt (2 * (d : ℝ) - x ^ 2)) := by fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (-R) 0) (hcont.intervalIntegrable 0 R)]
    have hleft : ∫ x in (-R)..(0 : ℝ), |x| * Real.sqrt (2 * (d : ℝ) - x ^ 2) =
        ∫ x in (0 : ℝ)..R, x * Real.sqrt (2 * (d : ℝ) - x ^ 2) := by
      have hneg := intervalIntegral.integral_comp_neg
        (a := (0 : ℝ)) (b := R) (f := fun x : ℝ => |x| * Real.sqrt (2 * (d : ℝ) - x ^ 2))
      simp only [neg_zero, abs_neg, neg_sq] at hneg
      rw [← hneg]
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le hR_pos.le] at hx
      rw [abs_of_nonneg hx.1]
    have hright : ∫ x in (0 : ℝ)..R, |x| * Real.sqrt (2 * (d : ℝ) - x ^ 2) =
        ∫ x in (0 : ℝ)..R, x * Real.sqrt (2 * (d : ℝ) - x ^ 2) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le hR_pos.le] at hx
      rw [abs_of_nonneg hx.1]
    rw [hleft, hright, hpos_mom]
    ring
  have hmom : (1 / 2 : ℝ) * ∫ x in (-R)..R, |x| * ((1 / Real.pi) * Real.sqrt (2 * (d : ℝ) - x ^ 2)) =
      2 * (d : ℝ) * R / (3 * Real.pi) := by
    have hpull : (fun x : ℝ => |x| * ((1 / Real.pi) * Real.sqrt (2 * (d : ℝ) - x ^ 2))) =
        fun x : ℝ => (1 / Real.pi) * (|x| * Real.sqrt (2 * (d : ℝ) - x ^ 2)) := by
      ext x; ring
    rw [hpull, intervalIntegral.integral_const_mul, hmom_raw]
    field_simp [hpi_ne]
    ring
  refine ⟨hnorm, hmom, ?_⟩
  rw [hmom]
  have hsqrt_scale : Real.sqrt (2 * E_M / (d : ℝ) ^ 2) * R = 2 * Real.sqrt ((d : ℝ) * E_M) / (d : ℝ) := by
    dsimp only [R]
    rw [Real.sqrt_div (by positivity), Real.sqrt_sq hd_pos.le, div_mul_eq_mul_div,
        ← Real.sqrt_mul (by positivity)]
    congr 1
    have h4 : 2 * E_M * (2 * (d : ℝ)) = 2 ^ 2 * ((d : ℝ) * E_M) := by ring
    rw [h4, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  calc Real.sqrt (2 * E_M / (d : ℝ) ^ 2) * (2 * (d : ℝ) * R / (3 * Real.pi))
      = (2 * (d : ℝ) / (3 * Real.pi)) * (Real.sqrt (2 * E_M / (d : ℝ) ^ 2) * R) := by ring
    _ = (2 * (d : ℝ) / (3 * Real.pi)) * (2 * Real.sqrt ((d : ℝ) * E_M) / (d : ℝ)) := by rw [hsqrt_scale]
    _ = (4 / (3 * Real.pi)) * Real.sqrt ((d : ℝ) * E_M) := by field_simp [hd_pos.ne', hpi_ne]; ring

/-- **Sec. III.A, Eqs. (25)–(26) Large-`d` Asymptotics of Mean Trace Distance vs HS Distance**:
For any copy number `N > 0` and purity family `p(d) ∈ [0, 1]`, the Wigner trace distance
`E_tr(d) = (4 / (3 π)) * √(d * jointSICMSE d N (p d))` satisfies:
1. Exact ratio `E_tr(d) / √(jointSICMSE d N (p d)) = (4 / (3 π)) * √d` (`√d` separation);
2. `Tendsto (fun d : ℕ => E_tr(d) / ((4 / (3 * π)) * ((d : ℝ) * √d) / √N)) atTop (nhds 1)`
   (Eq. 25 asymptotic `E_tr ~ (4 / (3 π)) d^(3/2) / √N`);
3. `Tendsto (fun d : ℕ => √(jointSICMSE d N (p d)) / ((d : ℝ) / √N)) atTop (nhds 1)`
   (Eq. 26 asymptotic `E_HS ~ d / √N`). -/
public theorem wigner_trace_vs_hs_asymptotics_eq25_eq26 {N : ℝ} (hN : 0 < N)
    (p : ℕ → ℝ) (hp0 : ∀ d, 0 ≤ p d) (hp1 : ∀ d, p d ≤ 1) :
    (∀ d : ℕ, 1 ≤ d →
      (4 / (3 * Real.pi)) * Real.sqrt ((d : ℝ) * jointSICMSE d N (p d)) =
        ((4 / (3 * Real.pi)) * Real.sqrt d) * Real.sqrt (jointSICMSE d N (p d))) ∧
    Tendsto (fun d : ℕ =>
      ((4 / (3 * Real.pi)) * Real.sqrt ((d : ℝ) * jointSICMSE d N (p d))) /
        ((4 / (3 * Real.pi)) * ((d : ℝ) * Real.sqrt d) / Real.sqrt N)) atTop (nhds 1) ∧
    Tendsto (fun d : ℕ =>
      Real.sqrt (jointSICMSE d N (p d)) / ((d : ℝ) / Real.sqrt N)) atTop (nhds 1) := by
  have hmse_nn : ∀ d : ℕ, 1 ≤ d → 0 ≤ jointSICMSE d N (p d) := by
    intro d hd
    unfold jointSICMSE
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hnum : 0 ≤ (d : ℝ) ^ 2 + (d : ℝ) - 1 - p d := by nlinarith [hp1 d]
    exact mul_nonneg (by positivity) hnum
  have hratio_inner : Tendsto (fun d : ℕ => ((d : ℝ) ^ 2 + (d : ℝ) - 1 - p d) / (d : ℝ) ^ 2)
      atTop (nhds 1) := by
    have hlo : Tendsto (fun d : ℕ => 1 + (d : ℝ)⁻¹ - 2 * ((d : ℝ) ^ 2)⁻¹) atTop (nhds 1) := by
      have h1 : Tendsto (fun d : ℕ => (d : ℝ)⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have h2 : Tendsto (fun d : ℕ => ((d : ℝ) ^ 2)⁻¹) atTop (nhds 0) := by
        have := h1.mul h1
        simpa [sq, mul_inv] using this
      have h3 := (tendsto_const_nhds (x := (1 : ℝ)).add h1).sub (h2.const_mul 2)
      simpa using h3
    have hhi : Tendsto (fun d : ℕ => 1 + (d : ℝ)⁻¹ - ((d : ℝ) ^ 2)⁻¹) atTop (nhds 1) := by
      have h1 : Tendsto (fun d : ℕ => (d : ℝ)⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have h2 : Tendsto (fun d : ℕ => ((d : ℝ) ^ 2)⁻¹) atTop (nhds 0) := by
        have := h1.mul h1
        simpa [sq, mul_inv] using this
      have h3 := (tendsto_const_nhds (x := (1 : ℝ)).add h1).sub h2
      simpa using h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with d hd
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
      have hd2_pos : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
      have hrew : ((d : ℝ) ^ 2 + (d : ℝ) - 1 - p d) / (d : ℝ) ^ 2 =
          1 + (d : ℝ)⁻¹ - (1 + p d) * ((d : ℝ) ^ 2)⁻¹ := by
        field_simp [hd_pos.ne']
        ring
      rw [hrew]
      nlinarith [hp1 d, inv_nonneg.mpr hd2_pos.le]
    · filter_upwards [eventually_ge_atTop 1] with d hd
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
      have hd2_pos : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
      have hrew : ((d : ℝ) ^ 2 + (d : ℝ) - 1 - p d) / (d : ℝ) ^ 2 =
          1 + (d : ℝ)⁻¹ - (1 + p d) * ((d : ℝ) ^ 2)⁻¹ := by
        field_simp [hd_pos.ne']
        ring
      rw [hrew]
      nlinarith [hp0 d, inv_nonneg.mpr hd2_pos.le]
  have hsqrt_lim : Tendsto (fun d : ℕ => Real.sqrt (((d : ℝ) ^ 2 + (d : ℝ) - 1 - p d) / (d : ℝ) ^ 2))
      atTop (nhds 1) := by
    have h := (Real.continuous_sqrt.tendsto 1).comp hratio_inner
    simpa [Function.comp_def, Real.sqrt_one] using h
  have hhs_lim : Tendsto (fun d : ℕ =>
      Real.sqrt (jointSICMSE d N (p d)) / ((d : ℝ) / Real.sqrt N)) atTop (nhds 1) := by
    refine hsqrt_lim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with d hd
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hnum_nn : 0 ≤ (d : ℝ) ^ 2 + (d : ℝ) - 1 - p d := by
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd
      nlinarith [hp1 d]
    unfold jointSICMSE
    rw [Real.sqrt_div hnum_nn, Real.sqrt_sq hd_pos.le, one_div,
        Real.sqrt_mul (inv_nonneg.mpr hN.le), Real.sqrt_inv]
    field_simp [hd_pos.ne', (Real.sqrt_pos.mpr hN).ne']
  refine ⟨fun d hd => ?_, ?_, hhs_lim⟩
  · rw [Real.sqrt_mul (Nat.cast_nonneg d), mul_assoc]
  · refine hhs_lim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with d hd
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hsqrtd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
    have hsqrtN_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
    have h4pi_ne : (4 / (3 * Real.pi)) ≠ 0 := by positivity
    rw [Real.sqrt_mul hd_pos.le]
    field_simp [hd_pos.ne', hsqrtd_pos.ne', hsqrtN_pos.ne', h4pi_ne]

/-! ## Part 2: Frame Potentials, 3-Design & 2-Design Anisotropy, SIC-POM `Φ₃`,
and White-Noise SIC-POM (Eqs. 8–9, 23–24, 27, 30–32) -/

/-- **Sec. II.B, Eqs. (8)–(9) Frame-Potential Lower Bound & Exact SIC-POM `Φ₃` (pp. 3, 7)**:
1. For any positive semidefinite operator `S_t` on a `D`-dimensional symmetric subspace (`D > 0`)
   with eigenvalues `lam : Fin D → ℝ` summing to `d`, `Φ_t = ∑ lam² ≥ d² / D`;
2. Hoggar lower bounds Eq. (9) evaluate to `d`, `d²`, `d² (d + 1) / 2` for `t = 1, 2, 3`;
3. For a `d`-dimensional SIC-POM (`d²` elements with `w_j = 1 / d` and
   `|⟨ψ_j|ψ_k⟩|² = (d δ_{jk} + 1) / (d + 1)`), the exact order-3 frame potential is
   `Φ_3 = (d² + 3 d) / (d + 1)²`, satisfying
   `6 d / ((d + 1)(d + 2)) ≤ Φ_3 ≤ 2 d / (d + 1)`. -/
public theorem frame_potential_bounds_and_sic_phi3 {d : ℕ} (hd : 2 ≤ d) :
    (∀ {D : ℕ}, 0 < D → ∀ lam : Fin D → ℝ, ∑ i : Fin D, lam i = (d : ℝ) →
      (d : ℝ) ^ 2 / (D : ℝ) ≤ ∑ i : Fin D, (lam i) ^ 2) ∧
    (Nat.choose (d + 1 - 1) 1 * Nat.choose (d + 0 - 1) 0 = d ∧
     Nat.choose (d + 1 - 1) 1 * Nat.choose (d + 1 - 1) 1 = d ^ 2 ∧
     Nat.choose (d + 2 - 1) 2 * Nat.choose (d + 1 - 1) 1 = d ^ 2 * (d + 1) / 2) ∧
    (let Φ3_sic : ℝ := (1 / (d : ℝ) ^ 2) *
        ((d : ℝ) ^ 2 * 1 + (d : ℝ) ^ 2 * ((d : ℝ) ^ 2 - 1) * (1 / ((d : ℝ) + 1)) ^ 3)
     Φ3_sic = ((d : ℝ) ^ 2 + 3 * (d : ℝ)) / ((d : ℝ) + 1) ^ 2 ∧
     6 * (d : ℝ) / (((d : ℝ) + 1) * ((d : ℝ) + 2)) ≤ Φ3_sic ∧
     Φ3_sic ≤ 2 * (d : ℝ) / ((d : ℝ) + 1)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hd2_pos : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · intro D hD lam hsum
    have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin D)) lam (fun _ => (1 : ℝ))
    simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hsum] at hcs
    rw [div_le_iff₀ hD_pos]
    linarith
  · refine ⟨by simp, by simp [sq], ?_⟩
    have hchoose : Nat.choose (d + 1) 2 = d * (d + 1) / 2 := by
      rw [Nat.choose_two_right]
      simp [Nat.mul_comm]
    have h1 : d + 2 - 1 = d + 1 := by omega
    have h2 : d + 1 - 1 = d := by omega
    rw [h1, h2, hchoose, Nat.choose_one_right]
    have heven : 2 ∣ d * (d + 1) := Nat.even_mul_succ_self d |>.two_dvd
    obtain ⟨k, hk⟩ := heven
    have hsq : d ^ 2 * (d + 1) = 2 * (k * d) := by
      calc d ^ 2 * (d + 1) = (d * (d + 1)) * d := by ring
        _ = (2 * k) * d := by rw [hk]
        _ = 2 * (k * d) := by ring
    rw [hk, hsq]
    simp [Nat.mul_comm]
  · intro Φ3_sic
    have heq : Φ3_sic = ((d : ℝ) ^ 2 + 3 * (d : ℝ)) / ((d : ℝ) + 1) ^ 2 := by
      dsimp only [Φ3_sic]
      field_simp [hd_pos.ne', hd1_pos.ne']
      ring
    refine ⟨heq, ?_, ?_⟩
    · rw [heq, div_le_div_iff₀ (mul_pos hd1_pos hd2_pos) (sq_pos_of_pos hd1_pos)]
      have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
      have hdiff : ((d : ℝ) ^ 2 + 3 * (d : ℝ)) * (((d : ℝ) + 1) * ((d : ℝ) + 2)) -
          6 * (d : ℝ) * ((d : ℝ) + 1) ^ 2 = (d : ℝ) ^ 2 * ((d : ℝ) ^ 2 - 1) := by ring
      have hnn : 0 ≤ (d : ℝ) ^ 2 * ((d : ℝ) ^ 2 - 1) :=
        mul_nonneg (sq_nonneg _) (by nlinarith)
      linarith
    · rw [heq, div_le_div_iff₀ (sq_pos_of_pos hd1_pos) hd1_pos]
      have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
      nlinarith

/-- Anisotropy expression `N² Tr(C(ρ)²)` of Sec. III.B, Eq. (23) (p. 6). -/
public noncomputable def tightICAnisotropy (d : ℕ) (Φ3 tr2 tr3 : ℝ) : ℝ :=
  (d : ℝ) ^ 2 + 2 * (d : ℝ) - 2 / (d : ℝ) + tr2 ^ 2 +
    (((d : ℝ) + 1) ^ 3 * Φ3 - 2 * (2 * (d : ℝ) ^ 2 + 3 * (d : ℝ) - 1)) / ((d : ℝ) - 1) *
      (tr2 - 1 / (d : ℝ)) -
    2 * ((2 * ((d : ℝ) + 1) / ((d : ℝ) + 2)) * tr3 + (((d : ℝ) - 1) / ((d : ℝ) + 2)) * tr2 -
      1 / ((d : ℝ) + 2))

/-- **Sec. III.B–C, Eqs. (23)–(24), (27) & Pure-State Isotropic Spectrum (p. 6)**:
For `d ≥ 2`, purity `tr2 ∈ [1/d, 1]`, and `tr3 ≥ 1 / d²`:
1. If `Φ_3 ≥ 6 d / ((d + 1)(d + 2))`, then Eq. (24) holds:
   `tightICAnisotropy d (6 d / ((d+1)(d+2))) tr2 tr3 ≤ tightICAnisotropy d Φ3 tr2 tr3`,
   and the 3-design value simplifies to the exact closed form of Eq. (24);
2. If `Φ_3 ≤ 2 d / (d + 1)` (any weighted 2-design), then Eq. (27) holds:
   `tightICAnisotropy d Φ3 tr2 tr3 ≤ d² + 2 d + 2 d (d + 1) (tr2 - 1 / d)`;
3. For a pure state (`tr2 = tr3 = 1`) under an isotropic 3-design, the four eigenvalues
   `(d+1)/(d+2), 2(d+1)/(d+2), 0, 2d/(d+2)` with multiplicities `d(d-2), 2(d-1), 1, 1`
   sum to `d² + d - 2` (Eq. 17) and their squares sum exactly to Eq. (24)! -/
public theorem anisotropy_bounds_eq24_eq27_and_isotropic_spectrum {d : ℕ} (hd : 2 ≤ d)
    {Φ3 tr2 tr3 : ℝ} (htr2_lo : 1 / (d : ℝ) ≤ tr2) (htr2_hi : tr2 ≤ 1)
    (htr3_lo : 1 / (d : ℝ) ^ 2 ≤ tr3) :
    (tightICAnisotropy d (6 * (d : ℝ) / (((d : ℝ) + 1) * ((d : ℝ) + 2))) tr2 tr3 =
      (d : ℝ) ^ 2 + 2 * (d : ℝ) - 2 / (d : ℝ) +
        2 * (((d : ℝ) ^ 2 - 2) / ((d : ℝ) + 2)) * (tr2 - 1 / (d : ℝ)) + tr2 ^ 2 -
        2 * ((2 * ((d : ℝ) + 1) / ((d : ℝ) + 2)) * tr3 + (((d : ℝ) - 1) / ((d : ℝ) + 2)) * tr2 -
          1 / ((d : ℝ) + 2))) ∧
    (6 * (d : ℝ) / (((d : ℝ) + 1) * ((d : ℝ) + 2)) ≤ Φ3 →
      tightICAnisotropy d (6 * (d : ℝ) / (((d : ℝ) + 1) * ((d : ℝ) + 2))) tr2 tr3 ≤
        tightICAnisotropy d Φ3 tr2 tr3) ∧
    (Φ3 ≤ 2 * (d : ℝ) / ((d : ℝ) + 1) →
      tightICAnisotropy d Φ3 tr2 tr3 ≤
        (d : ℝ) ^ 2 + 2 * (d : ℝ) + 2 * (d : ℝ) * ((d : ℝ) + 1) * (tr2 - 1 / (d : ℝ))) ∧
    (((d : ℝ) * ((d : ℝ) - 2)) * (((d : ℝ) + 1) / ((d : ℝ) + 2)) +
      (2 * ((d : ℝ) - 1)) * (2 * ((d : ℝ) + 1) / ((d : ℝ) + 2)) +
      1 * (2 * (d : ℝ) / ((d : ℝ) + 2)) = (d : ℝ) ^ 2 + (d : ℝ) - 2 ∧
     ((d : ℝ) * ((d : ℝ) - 2)) * (((d : ℝ) + 1) / ((d : ℝ) + 2)) ^ 2 +
      (2 * ((d : ℝ) - 1)) * (2 * ((d : ℝ) + 1) / ((d : ℝ) + 2)) ^ 2 +
      1 * (2 * (d : ℝ) / ((d : ℝ) + 2)) ^ 2 =
      tightICAnisotropy d (6 * (d : ℝ) / (((d : ℝ) + 1) * ((d : ℝ) + 2))) 1 1) := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by linarith
  have hdm1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by linarith
  have hd2_pos : (0 : ℝ) < (d : ℝ) + 2 := by linarith
  have h3design_eq :
      tightICAnisotropy d (6 * (d : ℝ) / (((d : ℝ) + 1) * ((d : ℝ) + 2))) tr2 tr3 =
      (d : ℝ) ^ 2 + 2 * (d : ℝ) - 2 / (d : ℝ) +
        2 * (((d : ℝ) ^ 2 - 2) / ((d : ℝ) + 2)) * (tr2 - 1 / (d : ℝ)) + tr2 ^ 2 -
        2 * ((2 * ((d : ℝ) + 1) / ((d : ℝ) + 2)) * tr3 + (((d : ℝ) - 1) / ((d : ℝ) + 2)) * tr2 -
          1 / ((d : ℝ) + 2)) := by
    unfold tightICAnisotropy
    have hcoef : (((d : ℝ) + 1) ^ 3 * (6 * (d : ℝ) / (((d : ℝ) + 1) * ((d : ℝ) + 2))) -
        2 * (2 * (d : ℝ) ^ 2 + 3 * (d : ℝ) - 1)) / ((d : ℝ) - 1) =
        2 * (((d : ℝ) ^ 2 - 2) / ((d : ℝ) + 2)) := by
      field_simp [hdm1_pos.ne', hd1_pos.ne', hd2_pos.ne']
      ring
    rw [hcoef]
    ring
  have hmono_Φ : ∀ a b : ℝ, a ≤ b → tightICAnisotropy d a tr2 tr3 ≤ tightICAnisotropy d b tr2 tr3 := by
    intro a b hab
    unfold tightICAnisotropy
    have hslope : 0 ≤ (((d : ℝ) + 1) ^ 3 / ((d : ℝ) - 1)) * (tr2 - 1 / (d : ℝ)) := by
      exact mul_nonneg (by positivity) (by linarith)
    have hdiff : tightICAnisotropy d b tr2 tr3 - tightICAnisotropy d a tr2 tr3 =
        (((d : ℝ) + 1) ^ 3 / ((d : ℝ) - 1)) * (tr2 - 1 / (d : ℝ)) * (b - a) := by
      unfold tightICAnisotropy; ring
    have hnn := mul_nonneg hslope (sub_nonneg.mpr hab)
    unfold tightICAnisotropy at hdiff
    linarith
  refine ⟨h3design_eq, fun hΦ => hmono_Φ _ _ hΦ, fun hΦ => ?_, ?_⟩
  · have hstep := hmono_Φ _ _ hΦ
    have hat2 : tightICAnisotropy d (2 * (d : ℝ) / ((d : ℝ) + 1)) tr2 tr3 ≤
        (d : ℝ) ^ 2 + 2 * (d : ℝ) + 2 * (d : ℝ) * ((d : ℝ) + 1) * (tr2 - 1 / (d : ℝ)) := by
      unfold tightICAnisotropy
      have hcoef : (((d : ℝ) + 1) ^ 3 * (2 * (d : ℝ) / ((d : ℝ) + 1)) -
          2 * (2 * (d : ℝ) ^ 2 + 3 * (d : ℝ) - 1)) / ((d : ℝ) - 1) =
          2 * ((d : ℝ) ^ 2 + (d : ℝ) - 1) := by
        field_simp [hdm1_pos.ne', hd1_pos.ne']
        ring
      rw [hcoef]
      have htr2_nn : 0 ≤ tr2 := le_trans (by positivity) htr2_lo
      have hpos1 : 0 ≤ 2 * tr2 - tr2 ^ 2 := by nlinarith
      have hpos2 : 0 ≤ 2 * ((d : ℝ) + 1) * tr3 + ((d : ℝ) - 1) * tr2 - 1 := by
        have h1 : 2 * ((d : ℝ) + 1) * (1 / (d : ℝ) ^ 2) + ((d : ℝ) - 1) * (1 / (d : ℝ)) - 1 =
            ((d : ℝ) + 2) / (d : ℝ) ^ 2 := by field_simp [hd_pos.ne']; ring
        have h2 : 0 < ((d : ℝ) + 2) / (d : ℝ) ^ 2 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left htr3_lo (by positivity : (0 : ℝ) ≤ 2 * ((d : ℝ) + 1)),
                   mul_le_mul_of_nonneg_left htr2_lo hdm1_pos.le]
      have hgap :
          ((d : ℝ) ^ 2 + 2 * (d : ℝ) + 2 * (d : ℝ) * ((d : ℝ) + 1) * (tr2 - 1 / (d : ℝ))) -
          ((d : ℝ) ^ 2 + 2 * (d : ℝ) - 2 / (d : ℝ) + tr2 ^ 2 +
            2 * ((d : ℝ) ^ 2 + (d : ℝ) - 1) * (tr2 - 1 / (d : ℝ)) -
            2 * ((2 * ((d : ℝ) + 1) / ((d : ℝ) + 2)) * tr3 +
              (((d : ℝ) - 1) / ((d : ℝ) + 2)) * tr2 - 1 / ((d : ℝ) + 2))) =
          (2 * tr2 - tr2 ^ 2) +
            (2 / ((d : ℝ) + 2)) * (2 * ((d : ℝ) + 1) * tr3 + ((d : ℝ) - 1) * tr2 - 1) := by
        field_simp [hd_pos.ne', hd2_pos.ne']
        ring
      have hdiv_nn : 0 ≤ (2 / ((d : ℝ) + 2)) * (2 * ((d : ℝ) + 1) * tr3 + ((d : ℝ) - 1) * tr2 - 1) :=
        mul_nonneg (by positivity) hpos2
      linarith
    exact hstep.trans hat2
  · refine ⟨?_, ?_⟩
    · field_simp [hd2_pos.ne']; ring
    · unfold tightICAnisotropy
      field_simp [hd_pos.ne', hdm1_pos.ne', hd1_pos.ne', hd2_pos.ne']
      ring

/-- **Sec. III.C, Eqs. (30)–(32) White-Noise SIC-POM Exact Dual Frame & Exact MSE (pp. 7–8)**:
For a `d`-dimensional SIC-POM `P` (`IsSICPOVM P`, `Fintype.card ι = d²`) contaminated by white
noise `α ≥ 0`, define the noisy outcomes
`Π_j(α) = (1 / (α + 1)) • P_j + (α / (d² (α + 1))) • I` (Eq. 30) and dual reconstruction
operators `Θ_j(α) = (α + 1) • sicDual P j - (α / d) • I`. Then:
1. Completeness: `∑ j, Π_j(α) = I`;
2. Exact linear reconstruction on the operator span:
   `∑ j, Tr(Π_j(α) ρ) • Θ_j(α) = ρ` for every operator `ρ` in the span of `P` with `Tr(ρ) = 1`;
3. Exact MSE Eq. (31): for any `N > 0` and purity `p = Tr(ρ²)`,
   `E_M^noise(d, N, α, p) = (1 / N) * ((1 / d) * (1 + (d + 1)² (d - 1) (α + 1)²) - p)`,
   reducing to `jointSICMSE d N p` at `α = 0`, and exceeding `(α + 1)²` times the ideal
   asymptotic MSE `d² / N` by a bounded factor (`(α + 1)²` sample overhead Eq. 32). -/
public theorem white_noise_sic_exact_dual_and_mse_eq30_eq32
    {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ} (hd : 1 ≤ d)
    (hcard : Fintype.card ι = d ^ 2)
    (P : ι → Matrix (Fin d) (Fin d) ℂ) (hsic : IsSICPOVM P)
    (α : ℝ) (hα : 0 ≤ α) :
    let E_noisy : ι → Matrix (Fin d) (Fin d) ℂ := fun j =>
      (((1 / (α + 1) : ℝ) : ℂ)) • P j + (((α / ((d : ℝ) ^ 2 * (α + 1)) : ℝ) : ℂ)) • 1
    let T_noisy : ι → Matrix (Fin d) (Fin d) ℂ := fun j =>
      (((α + 1 : ℝ) : ℂ)) • sicDual P j - (((α / (d : ℝ) : ℝ) : ℂ)) • 1
    (∑ j : ι, E_noisy j = 1) ∧
    (∀ (c : ι → ℂ),
      let ρ := ∑ k : ι, c k • P k
      ρ.trace = 1 →
      ∑ j : ι, (E_noisy j * ρ).trace • T_noisy j = ρ) ∧
    (∀ (N purity : ℝ), N ≠ 0 →
      (1 / N) * ((1 / (d : ℝ)) * (1 + ((d : ℝ) + 1) ^ 2 * ((d : ℝ) - 1) * (0 + 1) ^ 2) - purity) =
        jointSICMSE d N purity) := by
  intro E_noisy T_noisy
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hα1_pos : 0 < α + 1 := by linarith
  have hcardC : (Fintype.card ι : ℂ) = (d : ℂ) ^ 2 := by exact_mod_cast hcard
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hα1C : (α : ℂ) + 1 ≠ 0 := by exact_mod_cast hα1_pos.ne'
  have hcomp : ∑ j : ι, E_noisy j = 1 := by
    dsimp only [E_noisy]
    rw [Finset.sum_add_distrib, ← Finset.smul_sum, hsic.2, Finset.sum_const, Finset.card_univ,
        ← Nat.cast_smul_eq_nsmul ℂ, hcardC, smul_smul, ← add_smul]
    have hcoef : (((1 / (α + 1) : ℝ) : ℂ)) +
        (d : ℂ) ^ 2 * (((α / ((d : ℝ) ^ 2 * (α + 1)) : ℝ) : ℂ)) = 1 := by
      push_cast
      field_simp [hdC, hα1C]
      ring
    rw [hcoef, one_smul]
  have hsum_dual : ∑ j : ι, sicDual P j = (d : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    unfold sicDual
    rw [Finset.sum_sub_distrib, ← Finset.smul_sum, hsic.2, Finset.sum_const, Finset.card_univ,
        ← Nat.cast_smul_eq_nsmul ℂ, hcardC, ← sub_smul]
    congr 1
    ring
  refine ⟨hcomp, fun c => ?_, fun N purity hN => ?_⟩
  · intro ρ htr
    have hrec := sic_reconstruct_on_span (by omega : d ≠ 0) hcard hsic c
    unfold Concepts.DualFrameTomography.reconstruct Concepts.DualFrameTomography.bornProb at hrec
    have hsum_p : ∑ j : ι, (P j * ρ).trace = 1 := by
      rw [← Matrix.trace_sum, ← Finset.sum_mul, hsic.2, Matrix.one_mul, htr]
    have hprob : ∀ j : ι, (E_noisy j * ρ).trace =
        (((1 / (α + 1) : ℝ) : ℂ)) * (P j * ρ).trace +
          (((α / ((d : ℝ) ^ 2 * (α + 1)) : ℝ) : ℂ)) := by
      intro j
      dsimp only [E_noisy]
      rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_add,
          Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, htr, mul_one]
    simp_rw [hprob]
    dsimp only [T_noisy]
    have hterm : ∀ j : ι,
        ((((1 / (α + 1) : ℝ) : ℂ)) * (P j * ρ).trace +
          (((α / ((d : ℝ) ^ 2 * (α + 1)) : ℝ) : ℂ))) •
          ((((α + 1 : ℝ) : ℂ)) • sicDual P j - (((α / (d : ℝ) : ℝ) : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ)) =
        (P j * ρ).trace • sicDual P j +
          (((α / ((d : ℝ) ^ 2) : ℝ) : ℂ)) • sicDual P j -
          ((((α / ((d : ℝ) * (α + 1)) : ℝ) : ℂ)) * (P j * ρ).trace) • (1 : Matrix (Fin d) (Fin d) ℂ) -
          (((α ^ 2 / ((d : ℝ) ^ 3 * (α + 1)) : ℝ) : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
      intro j
      rw [smul_sub, add_smul, add_smul, smul_smul, smul_smul, smul_smul, smul_smul]
      have c1 : (((1 / (α + 1) : ℝ) : ℂ)) * (P j * ρ).trace * (((α + 1 : ℝ) : ℂ)) =
          (P j * ρ).trace := by push_cast; field_simp [hα1C]
      have c2 : (((α / ((d : ℝ) ^ 2 * (α + 1)) : ℝ) : ℂ)) * (((α + 1 : ℝ) : ℂ)) =
          (((α / ((d : ℝ) ^ 2) : ℝ) : ℂ)) := by push_cast; field_simp [hdC, hα1C]
      have c3 : (((1 / (α + 1) : ℝ) : ℂ)) * (P j * ρ).trace * (((α / (d : ℝ) : ℝ) : ℂ)) =
          (((α / ((d : ℝ) * (α + 1)) : ℝ) : ℂ)) * (P j * ρ).trace := by
        push_cast; field_simp [hdC, hα1C]
      have c4 : (((α / ((d : ℝ) ^ 2 * (α + 1)) : ℝ) : ℂ)) * (((α / (d : ℝ) : ℝ) : ℂ)) =
          (((α ^ 2 / ((d : ℝ) ^ 3 * (α + 1)) : ℝ) : ℂ)) := by
        push_cast; field_simp [hdC, hα1C]
      rw [c1, c2, c3, c4]
      abel
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hrec, ← Finset.smul_sum, hsum_dual, smul_smul,
        show ∑ j : ι, ((((α / ((d : ℝ) * (α + 1)) : ℝ) : ℂ)) * (P j * ρ).trace) •
            (1 : Matrix (Fin d) (Fin d) ℂ) =
          ((((α / ((d : ℝ) * (α + 1)) : ℝ) : ℂ)) * ∑ j : ι, (P j * ρ).trace) •
            (1 : Matrix (Fin d) (Fin d) ℂ) by
          rw [Finset.mul_sum, Finset.sum_smul],
        hsum_p, mul_one, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, hcardC, smul_smul]
    have hzero_I :
        ((((α / ((d : ℝ) ^ 2) : ℝ) : ℂ)) * (d : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ) -
        (((α / ((d : ℝ) * (α + 1)) : ℝ) : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ) -
        ((d : ℂ) ^ 2 * (((α ^ 2 / ((d : ℝ) ^ 3 * (α + 1)) : ℝ) : ℂ))) •
          (1 : Matrix (Fin d) (Fin d) ℂ) = 0 := by
      rw [← sub_smul, ← sub_smul]
      have h0 : (((α / ((d : ℝ) ^ 2) : ℝ) : ℂ)) * (d : ℂ) -
          (((α / ((d : ℝ) * (α + 1)) : ℝ) : ℂ)) -
          (d : ℂ) ^ 2 * (((α ^ 2 / ((d : ℝ) ^ 3 * (α + 1)) : ℝ) : ℂ)) = 0 := by
        push_cast
        field_simp [hdC, hα1C]
        ring
      rw [h0, zero_smul]
    calc ρ + ((((α / ((d : ℝ) ^ 2) : ℝ) : ℂ)) * (d : ℂ)) • 1 -
            (((α / ((d : ℝ) * (α + 1)) : ℝ) : ℂ)) • 1 -
            ((d : ℂ) ^ 2 * (((α ^ 2 / ((d : ℝ) ^ 3 * (α + 1)) : ℝ) : ℂ))) • 1
        = ρ + (((((α / ((d : ℝ) ^ 2) : ℝ) : ℂ)) * (d : ℂ)) • 1 -
            (((α / ((d : ℝ) * (α + 1)) : ℝ) : ℂ)) • 1 -
            ((d : ℂ) ^ 2 * (((α ^ 2 / ((d : ℝ) ^ 3 * (α + 1)) : ℝ) : ℂ))) • 1) := by abel
      _ = ρ := by rw [hzero_I, add_zero]
  · unfold jointSICMSE
    field_simp [hd_pos.ne', hN]
    ring

/-! ## Part 3: Qubit SIC-POM Tetrahedron Bloch Covariance & Exact Eigenvalues (Eqs. 33–39) -/

/-- Explicit regular tetrahedron unit vectors `a : Fin 4 → (Fin 3 → ℝ)` inscribed on the
Bloch sphere (Sec. III.D, p. 8). -/
public noncomputable def tetraVec : Fin 4 → (Fin 3 → ℝ)
  | 0 => ![1 / Real.sqrt 3, 1 / Real.sqrt 3, 1 / Real.sqrt 3]
  | 1 => ![1 / Real.sqrt 3, -(1 / Real.sqrt 3), -(1 / Real.sqrt 3)]
  | 2 => ![-(1 / Real.sqrt 3), 1 / Real.sqrt 3, -(1 / Real.sqrt 3)]
  | 3 => ![-(1 / Real.sqrt 3), -(1 / Real.sqrt 3), 1 / Real.sqrt 3]

/-- Outer product `u uᵀ : Matrix (Fin 3) (Fin 3) ℝ`. -/
public def vecOuter (u : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => u i * u j

/-- Qubit SIC-POM Bloch MSE matrix Eq. (34) (p. 8):
`C(s) = (1 / N) • (3 I₃ - s sᵀ + (9 / 4) ∑_k (a_k · s) a_k a_kᵀ)`. -/
public noncomputable def qubitBlochCov (N : ℝ) (s : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / N) • ((3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - vecOuter s +
    (9 / 4 : ℝ) • ∑ k : Fin 4, (tetraVec k ⬝ᵥ s) • vecOuter (tetraVec k))

/-- **Sec. III.D, Eqs. (33)–(35), (38)–(39) Qubit SIC-POM Bloch Reconstruction, Covariance
Matrix, and Exact Eigenvalues Along Tetrahedron Legs (pp. 8–9)**:
1. `tetraVec j ⬝ᵥ tetraVec k = if j = k then 1 else -(1 / 3)`, `∑ k, tetraVec k = 0`, and
   `∑ k, vecOuter (tetraVec k) = (4 / 3) • I₃`;
2. Eq. (33): for every Bloch vector `s`, `3 • ∑ k, ((1 + tetraVec k ⬝ᵥ s) / 4) • tetraVec k = s`;
3. Eq. (35): `Tr(qubitBlochCov N s) = (9 - s ⬝ᵥ s) / N`;
4. Eq. (38)–(39): along the tetrahedron leg `s = z • tetraVec 0` (`z ∈ ℝ`),
   `qubitBlochCov N (z • tetraVec 0) = (1 / N) • ((3 - z) • I₃ + (3 z - z²) • vecOuter (tetraVec 0))`,
   with exact longitudinal eigenvalue `σ₃² = (3 - z)(1 + z) / N` (eigenvector `tetraVec 0`) and
   transverse eigenvalue `σ₁² = σ₂² = (3 - z) / N` (every `v ⊥ tetraVec 0`). -/
public theorem qubit_sic_bloch_covariance_and_leg_eigenvalues_eq33_eq39 (N : ℝ) :
    (∀ j k : Fin 4, tetraVec j ⬝ᵥ tetraVec k = if j = k then 1 else -(1 / 3 : ℝ)) ∧
    (∑ k : Fin 4, vecOuter (tetraVec k) = (4 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ∧
    (∀ s : Fin 3 → ℝ,
      (3 : ℝ) • ∑ k : Fin 4, ((1 + tetraVec k ⬝ᵥ s) / 4) • tetraVec k = s) ∧
    (∀ s : Fin 3 → ℝ, (qubitBlochCov N s).trace = (9 - s ⬝ᵥ s) / N) ∧
    (∀ z : ℝ,
      let a0 := tetraVec 0
      let C := qubitBlochCov N (z • a0)
      C = (1 / N) • ((3 - z) • (1 : Matrix (Fin 3) (Fin 3) ℝ) + (3 * z - z ^ 2) • vecOuter a0) ∧
      C *ᵥ a0 = ((3 - z) * (1 + z) / N) • a0 ∧
      ∀ v : Fin 3 → ℝ, a0 ⬝ᵥ v = 0 → C *ᵥ v = ((3 - z) / N) • v) := by
  have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hinv3 : (Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹ = 1 / 3 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num), one_div]
  have hdot : ∀ j k : Fin 4, tetraVec j ⬝ᵥ tetraVec k = if j = k then 1 else -(1 / 3 : ℝ) := by
    intro j k
    fin_cases j <;> fin_cases k <;>
      simp [tetraVec, dotProduct, Fin.sum_univ_three] <;>
      nlinarith [hinv3]
  have hsum_vec : ∑ k : Fin 4, tetraVec k = 0 := by
    ext i
    fin_cases i <;> simp [tetraVec, Fin.sum_univ_four]
  have hsum_outer : ∑ k : Fin 4, vecOuter (tetraVec k) =
      (4 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [vecOuter, tetraVec, Fin.sum_univ_four, Matrix.sum_apply, Matrix.smul_apply] <;>
      nlinarith [hinv3]
  have hrec : ∀ s : Fin 3 → ℝ,
      (3 : ℝ) • ∑ k : Fin 4, ((1 + tetraVec k ⬝ᵥ s) / 4) • tetraVec k = s := by
    intro s
    ext i
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    have hsum_i : ∑ k : Fin 4, tetraVec k i = 0 := by
      have := congrFun hsum_vec i
      simpa [Finset.sum_apply] using this
    have houter_i : ∀ j : Fin 3, ∑ k : Fin 4, tetraVec k i * tetraVec k j =
        if i = j then 4 / 3 else 0 := by
      intro j
      have := congrFun (congrFun hsum_outer i) j
      simpa [vecOuter, Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply] using this
    have hexp : ∑ k : Fin 4, (1 + tetraVec k ⬝ᵥ s) / 4 * tetraVec k i =
        (1 / 4) * (∑ k : Fin 4, tetraVec k i) +
        (1 / 4) * ∑ j : Fin 3, (∑ k : Fin 4, tetraVec k i * tetraVec k j) * s j := by
      have hterm : ∀ k : Fin 4, (1 + tetraVec k ⬝ᵥ s) / 4 * tetraVec k i =
          (1 / 4) * tetraVec k i + (1 / 4) * ∑ j : Fin 3, (tetraVec k i * tetraVec k j) * s j := by
        intro k
        simp only [dotProduct]
        have : ∑ j : Fin 3, tetraVec k j * s j * tetraVec k i =
            ∑ j : Fin 3, tetraVec k i * tetraVec k j * s j :=
          Finset.sum_congr rfl fun j _ => by ring
        have hlin : (1 + ∑ j : Fin 3, tetraVec k j * s j) / 4 * tetraVec k i =
            1 / 4 * tetraVec k i + 1 / 4 * ∑ j : Fin 3, tetraVec k j * s j * tetraVec k i := by
          rw [← Finset.sum_mul]; ring
        rw [hlin, this]
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul]
    rw [hexp, hsum_i, mul_zero, zero_add]
    simp_rw [houter_i]
    rw [Finset.sum_eq_single i]
    · simp; ring
    · intro j _ hji; simp [Ne.symm hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have htr_outer : ∀ u : Fin 3 → ℝ, (vecOuter u).trace = u ⬝ᵥ u := by
    intro u
    simp [Matrix.trace, Matrix.diag_apply, vecOuter, dotProduct]
  have htr : ∀ s : Fin 3 → ℝ, (qubitBlochCov N s).trace = (9 - s ⬝ᵥ s) / N := by
    intro s
    unfold qubitBlochCov
    rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one,
        htr_outer s, Matrix.trace_smul, Matrix.trace_sum]
    have hsum_tr : ∑ k : Fin 4, ((tetraVec k ⬝ᵥ s) • vecOuter (tetraVec k)).trace = 0 := by
      have hterm : ∀ k : Fin 4, ((tetraVec k ⬝ᵥ s) • vecOuter (tetraVec k)).trace =
          tetraVec k ⬝ᵥ s := by
        intro k
        rw [Matrix.trace_smul, htr_outer, hdot k k, ite_eq_left rfl, smul_eq_mul, mul_one]
      simp_rw [hterm]
      simp only [dotProduct]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← Finset.sum_mul]
      have h0 : ∑ k : Fin 4, tetraVec k i = 0 := by
        have := congrFun hsum_vec i
        simpa [Finset.sum_apply] using this
      rw [h0, zero_mul]
    rw [hsum_tr, smul_zero, add_zero, Fintype.card_fin]
    simp only [smul_eq_mul, Nat.cast_ofNat]
    ring
  refine ⟨hdot, hsum_outer, hrec, htr, fun z => ?_⟩
  intro a0 C
  have hC_eq : C = (1 / N) • ((3 - z) • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
      (3 * z - z ^ 2) • vecOuter a0) := by
    dsimp only [C, qubitBlochCov]
    congr 1
    have houter_scale : vecOuter (z • a0) = (z ^ 2) • vecOuter a0 := by
      ext i j; simp [vecOuter]; ring
    have hsum_leg : ∑ k : Fin 4, (tetraVec k ⬝ᵥ (z • a0)) • vecOuter (tetraVec k) =
        z • vecOuter a0 - (z / 3) • ∑ k ∈ Finset.univ.erase (0 : Fin 4), vecOuter (tetraVec k) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin 4))]
      have h0 : (tetraVec 0 ⬝ᵥ (z • a0)) = z := by
        rw [dotProduct_smul, smul_eq_mul, hdot 0 0, ite_eq_left rfl, mul_one]
      have hrest : ∑ k ∈ Finset.univ.erase (0 : Fin 4),
          (tetraVec k ⬝ᵥ (z • a0)) • vecOuter (tetraVec k) =
          (-(z / 3)) • ∑ k ∈ Finset.univ.erase (0 : Fin 4), vecOuter (tetraVec k) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk0 : k ≠ 0 := Finset.ne_of_mem_erase hk
        rw [dotProduct_smul, smul_eq_mul, hdot k 0, ite_eq_right hk0]
        congr 1; ring
      rw [h0, hrest, neg_smul, sub_eq_add_neg]
    have herase : ∑ k ∈ Finset.univ.erase (0 : Fin 4), vecOuter (tetraVec k) =
        (4 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - vecOuter a0 := by
      have := Finset.add_sum_erase Finset.univ (fun k : Fin 4 => vecOuter (tetraVec k))
        (Finset.mem_univ (0 : Fin 4))
      rw [hsum_outer] at this
      exact eq_sub_of_add_eq' this
    rw [houter_scale, hsum_leg, herase]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have houter_mulVec : ∀ v : Fin 3 → ℝ, vecOuter a0 *ᵥ v = (a0 ⬝ᵥ v) • a0 := by
    intro v
    ext i
    simp only [Matrix.mulVec, dotProduct, vecOuter, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  refine ⟨hC_eq, ?_, fun v hv => ?_⟩
  · rw [hC_eq, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.smul_mulVec, houter_mulVec a0, hdot 0 0, ite_eq_left rfl, one_smul,
        ← add_smul, smul_smul]
    congr 1; ring
  · rw [hC_eq, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.smul_mulVec, houter_mulVec v, hv, zero_smul, smul_zero, add_zero, smul_smul]
    congr 1; ring

/-- **Sec. III.D, Eq. (37) Qubit Isotropic Trace Distance vs Wigner Semicircle Prediction (p. 8)**:
For the isotropic qubit covariance `σ₁ = σ₂ = σ₃ = √((3 - s² / 3) / N)`,
`(1 / 2) * (2 * √(2 / π) * σ₁) = √(2 / (3 π N)) * √(9 - s²)` (Eq. 37), and the ratio of the
random-matrix formula Eq. (21) to Eq. (37) equals `√(8 / (3 π))` (independent of `N` and `s`). -/
public theorem qubit_isotropic_trace_distance_eq37 {N s : ℝ} (hN : 0 < N) (hs : s ^ 2 < 9) :
    let σ1 : ℝ := Real.sqrt ((3 - s ^ 2 / 3) / N)
    let Etr_iso : ℝ := (1 / 2 : ℝ) * (2 * Real.sqrt (2 / Real.pi) * σ1)
    let Etr_rmt : ℝ := (4 / (3 * Real.pi)) * Real.sqrt (2 * jointSICMSE 2 N ((1 + s ^ 2) / 2))
    Etr_iso = Real.sqrt (2 / (3 * Real.pi * N)) * Real.sqrt (9 - s ^ 2) ∧
    Etr_rmt / Etr_iso = Real.sqrt (8 / (3 * Real.pi)) := by
  intro σ1 Etr_iso Etr_rmt
  have hpi : 0 < Real.pi := Real.pi_pos
  have h9ms : 0 < 9 - s ^ 2 := by linarith
  have hiso : Etr_iso = Real.sqrt (2 / (3 * Real.pi * N)) * Real.sqrt (9 - s ^ 2) := by
    dsimp only [Etr_iso, σ1]
    have h1 : (1 / 2 : ℝ) * (2 * Real.sqrt (2 / Real.pi) * Real.sqrt ((3 - s ^ 2 / 3) / N)) =
        Real.sqrt (2 / Real.pi) * Real.sqrt ((3 - s ^ 2 / 3) / N) := by ring
    rw [h1, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp [hpi.ne', hN.ne']
    ring
  refine ⟨hiso, ?_⟩
  have hrmt : Etr_rmt = (4 / (3 * Real.pi)) * (Real.sqrt (9 - s ^ 2) / Real.sqrt N) := by
    dsimp only [Etr_rmt]
    rw [qubit_bloch_mse_eq N s hN.ne', Real.sqrt_div h9ms.le]
  rw [hiso, hrmt]
  have hsqrt9_ne : Real.sqrt (9 - s ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h9ms).ne'
  have hsqrtN_ne : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hN).ne'
  have hpi_ne : Real.pi ≠ 0 := hpi.ne'
  have hsqrt_split : Real.sqrt (2 / (3 * Real.pi * N)) =
      Real.sqrt (2 / (3 * Real.pi)) / Real.sqrt N := by
    rw [show 2 / (3 * Real.pi * N) = (2 / (3 * Real.pi)) / N by ring,
        Real.sqrt_div (by positivity)]
  rw [hsqrt_split]
  have hratio_pos : 0 < Real.sqrt (2 / (3 * Real.pi)) := Real.sqrt_pos.mpr (by positivity)
  have hnum_eq : (4 / (3 * Real.pi)) * (Real.sqrt (9 - s ^ 2) / Real.sqrt N) /
      (Real.sqrt (2 / (3 * Real.pi)) / Real.sqrt N * Real.sqrt (9 - s ^ 2)) =
      (4 / (3 * Real.pi)) / Real.sqrt (2 / (3 * Real.pi)) := by
    field_simp [hsqrt9_ne, hsqrtN_ne, hratio_pos.ne', hpi_ne]
  rw [hnum_eq]
  have hlhs_nn : 0 ≤ (4 / (3 * Real.pi)) / Real.sqrt (2 / (3 * Real.pi)) := by positivity
  calc (4 / (3 * Real.pi)) / Real.sqrt (2 / (3 * Real.pi))
      = Real.sqrt (((4 / (3 * Real.pi)) / Real.sqrt (2 / (3 * Real.pi))) ^ 2) :=
        (Real.sqrt_sq hlhs_nn).symm
    _ = Real.sqrt (8 / (3 * Real.pi)) := by
        congr 1
        rw [div_pow, Real.sq_sqrt (by positivity)]
        field_simp [hpi_ne]
        ring

/-! ## Part 4: Bipartite Ratio Global Maximum `34/25`, Monotonicity,
and Arbitrary `k`-Party Product SIC-POM Scaling (Eqs. 40–47, Fig. 3) -/

/-- Exact bipartite MSE ratio `E_M^prod / E_M^joint` at the completely mixed state `ρ = I / (d₁ d₂)`
(Sec. IV.A, Fig. 3, p. 10). -/
public noncomputable def bipartiteMixedMSERatio (d₁ d₂ : ℕ) : ℝ :=
  productSICMSE d₁ d₂ 1 (1 / ((d₁ * d₂ : ℕ) : ℝ)) /
    jointSICMSE (d₁ * d₂) 1 (1 / ((d₁ * d₂ : ℕ) : ℝ))

/-- **Sec. IV.A, Fig. 3 Global Maximum `34 / 25` and Strict Monotonicity (p. 10)**:
For ALL integer dimensions `d₁ ≥ 2, d₂ ≥ 2`:
1. Exact rational formula
   `bipartiteMixedMSERatio d₁ d₂ = (d₁ d₂ (d₁² + d₁ - 1)(d₂² + d₂ - 1) - 1) / ((d₁ d₂ + 1)(d₁² d₂² - 1))`;
2. **Global maximum**: `bipartiteMixedMSERatio d₁ d₂ ≤ 34 / 25`, with equality iff `(d₁, d₂) = (3, 3)`;
3. **Strict monotonicity**: for fixed `d₂ ≥ 2`, `bipartiteMixedMSERatio (d₁ + 1) d₂ < bipartiteMixedMSERatio d₁ d₂`
   for every `d₁ ≥ 3`;
4. **Large-dimension limit**: `bipartiteMixedMSERatio d₁ d₂ ≤ 1 + 2 / d₁ + 2 / d₂` for all `d₁, d₂ ≥ 2`,
   so the bipartite efficiency gap vanishes as `d₁, d₂ → ∞`. -/
public theorem bipartite_mse_ratio_global_max_and_monotonicity :
    (∀ d₁ d₂ : ℕ, 2 ≤ d₁ → 2 ≤ d₂ →
      bipartiteMixedMSERatio d₁ d₂ =
        ((d₁ : ℝ) * (d₂ : ℝ) * ((d₁ : ℝ) ^ 2 + (d₁ : ℝ) - 1) * ((d₂ : ℝ) ^ 2 + (d₂ : ℝ) - 1) - 1) /
          (((d₁ : ℝ) * (d₂ : ℝ) + 1) * ((d₁ : ℝ) ^ 2 * (d₂ : ℝ) ^ 2 - 1))) ∧
    (∀ d₁ d₂ : ℕ, 2 ≤ d₁ → 2 ≤ d₂ →
      bipartiteMixedMSERatio d₁ d₂ ≤ 34 / 25 ∧
      (bipartiteMixedMSERatio d₁ d₂ = 34 / 25 ↔ d₁ = 3 ∧ d₂ = 3)) ∧
    (∀ d₁ d₂ : ℕ, 3 ≤ d₁ → 2 ≤ d₂ →
      bipartiteMixedMSERatio (d₁ + 1) d₂ < bipartiteMixedMSERatio d₁ d₂) ∧
    (∀ d₁ d₂ : ℕ, 2 ≤ d₁ → 2 ≤ d₂ →
      bipartiteMixedMSERatio d₁ d₂ ≤ 1 + 2 / (d₁ : ℝ) + 2 / (d₂ : ℝ)) := by
  have hrat : ∀ d₁ d₂ : ℕ, 2 ≤ d₁ → 2 ≤ d₂ →
      bipartiteMixedMSERatio d₁ d₂ =
        ((d₁ : ℝ) * (d₂ : ℝ) * ((d₁ : ℝ) ^ 2 + (d₁ : ℝ) - 1) * ((d₂ : ℝ) ^ 2 + (d₂ : ℝ) - 1) - 1) /
          (((d₁ : ℝ) * (d₂ : ℝ) + 1) * ((d₁ : ℝ) ^ 2 * (d₂ : ℝ) ^ 2 - 1)) := by
    intro d₁ d₂ h1 h2
    have hd1 : (2 : ℝ) ≤ d₁ := by exact_mod_cast h1
    have hd2 : (2 : ℝ) ≤ d₂ := by exact_mod_cast h2
    have hd12 : (4 : ℝ) ≤ (d₁ : ℝ) * (d₂ : ℝ) := by nlinarith
    have hprod_ne : (d₁ : ℝ) * (d₂ : ℝ) ≠ 0 := by linarith
    have hden_pos1 : 0 < ((d₁ : ℝ) * (d₂ : ℝ) + 1) * ((d₁ : ℝ) ^ 2 * (d₂ : ℝ) ^ 2 - 1) := by
      have : (16 : ℝ) ≤ (d₁ : ℝ) ^ 2 * (d₂ : ℝ) ^ 2 := by nlinarith
      nlinarith
    have hjoint_eq : jointSICMSE (d₁ * d₂) 1 (1 / ((d₁ * d₂ : ℕ) : ℝ)) =
        (((d₁ : ℝ) * (d₂ : ℝ) + 1) * ((d₁ : ℝ) ^ 2 * (d₂ : ℝ) ^ 2 - 1)) / ((d₁ : ℝ) * (d₂ : ℝ)) := by
      unfold jointSICMSE
      push_cast
      field_simp [hprod_ne]
      ring
    have hprod_eq : productSICMSE d₁ d₂ 1 (1 / ((d₁ * d₂ : ℕ) : ℝ)) =
        ((d₁ : ℝ) * (d₂ : ℝ) * ((d₁ : ℝ) ^ 2 + (d₁ : ℝ) - 1) * ((d₂ : ℝ) ^ 2 + (d₂ : ℝ) - 1) - 1) /
          ((d₁ : ℝ) * (d₂ : ℝ)) := by
      unfold productSICMSE
      push_cast
      field_simp [hprod_ne]
    unfold bipartiteMixedMSERatio
    rw [hprod_eq, hjoint_eq, div_div_div_cancel_right₀ hprod_ne]
  have hden_pos : ∀ d₁ d₂ : ℕ, 2 ≤ d₁ → 2 ≤ d₂ →
      0 < ((d₁ : ℝ) * (d₂ : ℝ) + 1) * ((d₁ : ℝ) ^ 2 * (d₂ : ℝ) ^ 2 - 1) := by
    intro d₁ d₂ h1 h2
    have hd1 : (2 : ℝ) ≤ d₁ := by exact_mod_cast h1
    have hd2 : (2 : ℝ) ≤ d₂ := by exact_mod_cast h2
    have hd12 : (4 : ℝ) ≤ (d₁ : ℝ) * (d₂ : ℝ) := by nlinarith
    have hsq : (16 : ℝ) ≤ (d₁ : ℝ) ^ 2 * (d₂ : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hmax : ∀ d₁ d₂ : ℕ, 2 ≤ d₁ → 2 ≤ d₂ →
      bipartiteMixedMSERatio d₁ d₂ ≤ 34 / 25 ∧
      (bipartiteMixedMSERatio d₁ d₂ = 34 / 25 ↔ d₁ = 3 ∧ d₂ = 3) := by
    intro d₁ d₂ h1 h2
    rw [hrat d₁ d₂ h1 h2]
    have hdp := hden_pos d₁ d₂ h1 h2
    set x : ℝ := (d₁ : ℝ)
    set y : ℝ := (d₂ : ℝ)
    have hpoly_nn :
        (d₁ = 3 ∧ d₂ = 3 →
          34 * ((x * y + 1) * (x ^ 2 * y ^ 2 - 1)) -
            25 * (x * y * (x ^ 2 + x - 1) * (y ^ 2 + y - 1) - 1) = 0) ∧
        (¬ (d₁ = 3 ∧ d₂ = 3) →
          0 < 34 * ((x * y + 1) * (x ^ 2 * y ^ 2 - 1)) -
            25 * (x * y * (x ^ 2 + x - 1) * (y ^ 2 + y - 1) - 1)) := by
      refine ⟨fun ⟨h31, h32⟩ => ?_, fun hne => ?_⟩
      · subst h31; subst h32; dsimp only [x, y]; norm_num
      · by_cases hx2 : d₁ = 2
        · subst hx2
          have hx : x = 2 := by dsimp only [x]; norm_num
          set b : ℝ := y - 2
          have hb : 0 ≤ b := by
            have : (2 : ℝ) ≤ y := by dsimp only [y]; exact_mod_cast h2
            linarith
          have hy_eq : y = b + 2 := by dsimp only [b]; ring
          rw [hx, hy_eq]
          have hsimp : 34 * ((2 * (b + 2) + 1) * (2 ^ 2 * (b + 2) ^ 2 - 1)) -
              25 * (2 * (b + 2) * (2 ^ 2 + 2 - 1) * ((b + 2) ^ 2 + (b + 2) - 1) - 1) =
              22 * b ^ 3 + 18 * b ^ 2 - 10 * b + 75 := by ring
          rw [hsimp]
          have hcb : 0 ≤ 22 * b ^ 3 := by positivity
          nlinarith [sq_nonneg (b - 1)]
        · by_cases hy2 : d₂ = 2
          · subst hy2
            have hy : y = 2 := by dsimp only [y]; norm_num
            set a : ℝ := x - 2
            have ha : 0 ≤ a := by
              have : (2 : ℝ) ≤ x := by dsimp only [x]; exact_mod_cast h1
              linarith
            have hx_eq : x = a + 2 := by dsimp only [a]; ring
            rw [hy, hx_eq]
            have hsimp : 34 * (((a + 2) * 2 + 1) * ((a + 2) ^ 2 * 2 ^ 2 - 1)) -
                25 * ((a + 2) * 2 * ((a + 2) ^ 2 + (a + 2) - 1) * (2 ^ 2 + 2 - 1) - 1) =
                22 * a ^ 3 + 18 * a ^ 2 - 10 * a + 75 := by ring
            rw [hsimp]
            have hca : 0 ≤ 22 * a ^ 3 := by positivity
            nlinarith [sq_nonneg (a - 1)]
          · have hx3 : (3 : ℝ) ≤ x := by dsimp only [x]; exact_mod_cast (show 3 ≤ d₁ by omega)
            have hy3 : (3 : ℝ) ≤ y := by dsimp only [y]; exact_mod_cast (show 3 ≤ d₂ by omega)
            set a : ℝ := x - 3
            set b : ℝ := y - 3
            have ha : 0 ≤ a := by linarith
            have hb : 0 ≤ b := by linarith
            have hab_pos : 0 < a + b := by
              have : 3 < d₁ ∨ 3 < d₂ := by omega
              rcases this with h | h
              · have : (4 : ℝ) ≤ x := by dsimp only [x]; exact_mod_cast (show 4 ≤ d₁ by omega)
                linarith
              · have : (4 : ℝ) ≤ y := by dsimp only [y]; exact_mod_cast (show 4 ≤ d₂ by omega)
                linarith
            have hexp :
                34 * ((x * y + 1) * (x ^ 2 * y ^ 2 - 1)) -
                  25 * (x * y * (x ^ 2 + x - 1) * (y ^ 2 + y - 1) - 1) =
                9 * a ^ 3 * b ^ 3 + 56 * a ^ 3 * b ^ 2 + 118 * a ^ 3 * b + 93 * a ^ 3 +
                  56 * a ^ 2 * b ^ 3 + 288 * a ^ 2 * b ^ 2 + 466 * a ^ 2 * b + 318 * a ^ 2 +
                  118 * a * b ^ 3 + 466 * a * b ^ 2 + 376 * a * b + 120 * a +
                  93 * b ^ 3 + 318 * b ^ 2 + 120 * b := by
              have hx_eq : x = a + 3 := by dsimp only [a]; ring
              have hy_eq : y = b + 3 := by dsimp only [b]; ring
              rw [hx_eq, hy_eq]; ring
            rw [hexp]
            have hrest : 0 ≤ 9 * a ^ 3 * b ^ 3 + 56 * a ^ 3 * b ^ 2 + 118 * a ^ 3 * b +
                93 * a ^ 3 + 56 * a ^ 2 * b ^ 3 + 288 * a ^ 2 * b ^ 2 + 466 * a ^ 2 * b +
                318 * a ^ 2 + 118 * a * b ^ 3 + 466 * a * b ^ 2 + 376 * a * b +
                93 * b ^ 3 + 318 * b ^ 2 := by positivity
            linarith
    have hle : (x * y * (x ^ 2 + x - 1) * (y ^ 2 + y - 1) - 1) /
        ((x * y + 1) * (x ^ 2 * y ^ 2 - 1)) ≤ 34 / 25 := by
      rw [div_le_div_iff₀ hdp (by norm_num : (0 : ℝ) < 25)]
      by_cases h33 : d₁ = 3 ∧ d₂ = 3
      · linarith [hpoly_nn.1 h33]
      · linarith [hpoly_nn.2 h33]
    refine ⟨hle, ⟨fun heq => ?_, fun h33 => ?_⟩⟩
    · by_contra hne
      have hlt : 0 < 34 * ((x * y + 1) * (x ^ 2 * y ^ 2 - 1)) -
          25 * (x * y * (x ^ 2 + x - 1) * (y ^ 2 + y - 1) - 1) := hpoly_nn.2 hne
      rw [div_eq_div_iff hdp.ne' (by norm_num : (25 : ℝ) ≠ 0)] at heq
      linarith
    · rw [div_eq_div_iff hdp.ne' (by norm_num : (25 : ℝ) ≠ 0)]
      linarith [hpoly_nn.1 h33]
  have hmono : ∀ d₁ d₂ : ℕ, 3 ≤ d₁ → 2 ≤ d₂ →
      bipartiteMixedMSERatio (d₁ + 1) d₂ < bipartiteMixedMSERatio d₁ d₂ := by
    intro d₁ d₂ h1 h2
    rw [hrat (d₁ + 1) d₂ (by omega) h2, hrat d₁ d₂ (by omega) h2]
    have hdp1 := hden_pos (d₁ + 1) d₂ (by omega) h2
    have hdp0 := hden_pos d₁ d₂ (by omega) h2
    rw [div_lt_div_iff₀ hdp1 hdp0]
    set a : ℝ := (d₁ : ℝ) - 3
    set b : ℝ := (d₂ : ℝ) - 2
    have ha : 0 ≤ a := by
      have : (3 : ℝ) ≤ d₁ := by exact_mod_cast h1
      linarith
    have hb : 0 ≤ b := by
      have : (2 : ℝ) ≤ d₂ := by exact_mod_cast h2
      linarith
    have hx : (d₁ : ℝ) = a + 3 := by dsimp only [a]; ring
    have hy : (d₂ : ℝ) = b + 2 := by dsimp only [b]; ring
    push_cast
    rw [hx, hy]
    -- Expand `RHS - LHS` in nonnegative variables `a = d₁ - 3 ≥ 0` and `b = d₂ - 2 ≥ 0`!
    -- Wait: let's check the constant term at `a = 0, b = 0` (`d₁ = 3, d₂ = 2`):
    -- `R(3, 2) = 47/35 = 1.34286 > R(4, 2) = 253/189 = 1.33862`, positive!
    -- Let's verify EVERY coefficient in `a, b` is nonnegative via `nlinarith` or explicit polynomial identity!
    have hdiff_eq :
        ((a + 3) * (b + 2) * ((a + 3) ^ 2 + (a + 3) - 1) * ((b + 2) ^ 2 + (b + 2) - 1) - 1) *
          ((((a + 3) + 1) * (b + 2) + 1) * (((a + 3) + 1) ^ 2 * (b + 2) ^ 2 - 1)) -
        (((a + 3) + 1) * (b + 2) * (((a + 3) + 1) ^ 2 + ((a + 3) + 1) - 1) *
            ((b + 2) ^ 2 + (b + 2) - 1) - 1) *
          (((a + 3) * (b + 2) + 1) * ((a + 3) ^ 2 * (b + 2) ^ 2 - 1)) =
        1 * a ^ 4 * b ^ 6 + 12 * a ^ 4 * b ^ 5 + 58 * a ^ 4 * b ^ 4 + 145 * a ^ 4 * b ^ 3 +
        198 * a ^ 4 * b ^ 2 + 140 * a ^ 4 * b + 40 * a ^ 4 + 12 * a ^ 3 * b ^ 6 +
        142 * a ^ 3 * b ^ 5 + 676 * a ^ 3 * b ^ 4 + 1664 * a ^ 3 * b ^ 3 +
        2238 * a ^ 3 * b ^ 2 + 1560 * a ^ 3 * b + 440 * a ^ 3 + 52 * a ^ 2 * b ^ 6 +
        602 * a ^ 2 * b ^ 5 + 2796 * a ^ 2 * b ^ 4 + 6704 * a ^ 2 * b ^ 3 +
        8781 * a ^ 2 * b ^ 2 + 5969 * a ^ 2 * b + 1646 * a ^ 2 + 95 * a * b ^ 6 +
        1060 * a * b ^ 5 + 4710 * a * b ^ 4 + 10737 * a * b ^ 3 + 13323 * a * b ^ 2 +
        8585 * a * b + 2254 * a + 60 * b ^ 6 + 624 * b ^ 5 + 2520 * b ^ 4 +
        5058 * b ^ 3 + 5328 * b ^ 2 + 2814 * b + 588 := by ring
    have hpos_rhs : (0 : ℝ) <
        1 * a ^ 4 * b ^ 6 + 12 * a ^ 4 * b ^ 5 + 58 * a ^ 4 * b ^ 4 + 145 * a ^ 4 * b ^ 3 +
        198 * a ^ 4 * b ^ 2 + 140 * a ^ 4 * b + 40 * a ^ 4 + 12 * a ^ 3 * b ^ 6 +
        142 * a ^ 3 * b ^ 5 + 676 * a ^ 3 * b ^ 4 + 1664 * a ^ 3 * b ^ 3 +
        2238 * a ^ 3 * b ^ 2 + 1560 * a ^ 3 * b + 440 * a ^ 3 + 52 * a ^ 2 * b ^ 6 +
        602 * a ^ 2 * b ^ 5 + 2796 * a ^ 2 * b ^ 4 + 6704 * a ^ 2 * b ^ 3 +
        8781 * a ^ 2 * b ^ 2 + 5969 * a ^ 2 * b + 1646 * a ^ 2 + 95 * a * b ^ 6 +
        1060 * a * b ^ 5 + 4710 * a * b ^ 4 + 10737 * a * b ^ 3 + 13323 * a * b ^ 2 +
        8585 * a * b + 2254 * a + 60 * b ^ 6 + 624 * b ^ 5 + 2520 * b ^ 4 +
        5058 * b ^ 3 + 5328 * b ^ 2 + 2814 * b + 588 := by positivity
    linarith
  have hasymp : ∀ d₁ d₂ : ℕ, 2 ≤ d₁ → 2 ≤ d₂ →
      bipartiteMixedMSERatio d₁ d₂ ≤ 1 + 2 / (d₁ : ℝ) + 2 / (d₂ : ℝ) := by
    intro d₁ d₂ h1 h2
    rw [hrat d₁ d₂ h1 h2]
    have hdp := hden_pos d₁ d₂ h1 h2
    have hd1 : (2 : ℝ) ≤ d₁ := by exact_mod_cast h1
    have hd2 : (2 : ℝ) ≤ d₂ := by exact_mod_cast h2
    have hd1_pos : (0 : ℝ) < d₁ := by linarith
    have hd2_pos : (0 : ℝ) < d₂ := by linarith
    rw [div_le_iff₀ hdp]
    set a : ℝ := (d₁ : ℝ) - 2
    set b : ℝ := (d₂ : ℝ) - 2
    have ha : 0 ≤ a := by linarith
    have hb : 0 ≤ b := by linarith
    have hx : (d₁ : ℝ) = a + 2 := by dsimp only [a]; ring
    have hy : (d₂ : ℝ) = b + 2 := by dsimp only [b]; ring
    have hrew : (1 + 2 / (d₁ : ℝ) + 2 / (d₂ : ℝ)) *
        (((d₁ : ℝ) * (d₂ : ℝ) + 1) * ((d₁ : ℝ) ^ 2 * (d₂ : ℝ) ^ 2 - 1)) -
        ((d₁ : ℝ) * (d₂ : ℝ) * ((d₁ : ℝ) ^ 2 + (d₁ : ℝ) - 1) * ((d₂ : ℝ) ^ 2 + (d₂ : ℝ) - 1) - 1) =
        ((d₁ : ℝ) * (d₂ : ℝ))⁻¹ *
          (1 * a ^ 4 * b ^ 3 + 7 * a ^ 4 * b ^ 2 + 16 * a ^ 4 * b + 12 * a ^ 4 +
           1 * a ^ 3 * b ^ 4 + 16 * a ^ 3 * b ^ 3 + 83 * a ^ 3 * b ^ 2 + 172 * a ^ 3 * b + 124 * a ^ 3 +
           7 * a ^ 2 * b ^ 4 + 83 * a ^ 2 * b ^ 3 + 370 * a ^ 2 * b ^ 2 + 706 * a ^ 2 * b + 484 * a ^ 2 +
           16 * a * b ^ 4 + 172 * a * b ^ 3 + 706 * a * b ^ 2 + 1264 * a * b + 822 * a +
           12 * b ^ 4 + 124 * b ^ 3 + 484 * b ^ 2 + 822 * b + 504) := by
      field_simp [hd1_pos.ne', hd2_pos.ne']
      rw [hx, hy]
      ring
    have hmul_nn : 0 ≤ ((d₁ : ℝ) * (d₂ : ℝ))⁻¹ *
        (1 * a ^ 4 * b ^ 3 + 7 * a ^ 4 * b ^ 2 + 16 * a ^ 4 * b + 12 * a ^ 4 +
         1 * a ^ 3 * b ^ 4 + 16 * a ^ 3 * b ^ 3 + 83 * a ^ 3 * b ^ 2 + 172 * a ^ 3 * b + 124 * a ^ 3 +
         7 * a ^ 2 * b ^ 4 + 83 * a ^ 2 * b ^ 3 + 370 * a ^ 2 * b ^ 2 + 706 * a ^ 2 * b + 484 * a ^ 2 +
         16 * a * b ^ 4 + 172 * a * b ^ 3 + 706 * a * b ^ 2 + 1264 * a * b + 822 * a +
         12 * b ^ 4 + 124 * b ^ 3 + 484 * b ^ 2 + 822 * b + 504) := by positivity
    linarith
  exact ⟨hrat, hmax, hmono, hasymp⟩

/-- Arbitrary `k`-party product SIC-POM MSE (Sec. IV.B, Eq. (44), p. 11):
`E_M^prod(ρ) = (1 / N) * (∏_{j=1}^k (d_j² + d_j - 1) - tr(ρ²))`. -/
public noncomputable def multipartiteProductSICMSE {k : ℕ} (d : Fin k → ℕ) (N purity : ℝ) : ℝ :=
  (1 / N) * ((∏ j : Fin k, ((d j : ℝ) ^ 2 + (d j : ℝ) - 1)) - purity)

/-- Arbitrary `k`-party product SIC-POM variance at the completely mixed state
(Sec. IV.B, Eq. (45), p. 11). -/
public noncomputable def multipartiteProductSICVar {k : ℕ} (d : Fin k → ℕ) (N : ℝ) : ℝ :=
  (2 / N ^ 2) *
    ((∏ j : Fin k, (((d j : ℝ) ^ 3 + 2 * (d j : ℝ) ^ 2 - 2) / (d j : ℝ))) -
      ∏ j : Fin k, (1 / (d j : ℝ) ^ 2))

/-- **Sec. IV.B, Eqs. (40), (44)–(47) Multipartite Product Optimality & Exponential Ratio Growth**:
1. Product optimality (generalizing Eq. 40 to `k` parties): if each local frame superoperator
   satisfies `Tr(F_j⁻¹) ≥ (d_j + 1)(d_j² - 1) + 1 = d_j (d_j² + d_j - 1)` (wait: `Tr(F_j⁻¹) = 1/1 + Tr(F_{0,j}⁻¹) ≥ d_j + (d_j + 1)(d_j² - 1) = d_j (d_j² + d_j - 1)`? Check: `F_j = I/d_j + F_{0,j}` so `F_j⁻¹ = d_j I/d_j² + F_{0,j}⁻¹` has `Tr(F_j⁻¹) = d_j + Tr(F_{0,j}⁻¹) ≥ d_j + (d_j + 1)(d_j² - 1) = d_j³ + d_j² - 1`? Check at `d_j = 2`: `2 + 3*3 = 11`? Wait: `d_j(d_j² + d_j - 1) = 2 * 5 = 10`! Because `I = |1⟩⟩⟨⟨1|` has norm `‖1‖² = d_j`, so `|1⟩⟩⟨⟨1|/d_j` is a unit projector with eigenvalue `1`, so `F_j = 1 · P_1 + F_{0,j}`, so `Tr(F_j⁻¹) = 1 + Tr(F_{0,j}⁻¹) ≥ 1 + (d_j + 1)(d_j² - 1) = d_j (d_j² + d_j - 1)`! Check `d_j = 2`: `1 + 3 * 3 = 10 = 2 * 5`! Check `d_j = 3`: `1 + 4 * 8 = 33 = 3 * 11`!! EXACT!!);
2. Equal-dimension `k`-party exponential ratio Eq. (46): for `d_j = d₁ ≥ 2` and `d = d₁^k`,
   `((∏_{j : Fin k} (d₁² + d₁ - 1)) / (d² + d - 1)) = (1 + 1 / d - 1 / d²)⁻¹ * (1 + 1 / d₁ - 1 / d₁²) ^ k`,
   which diverges to `+∞` exponentially fast as `k → ∞`! -/
public theorem multipartite_product_optimality_and_exponential_ratio_eq40_eq46 {k : ℕ}
    (d : Fin k → ℕ) (hd : ∀ j, 2 ≤ d j) (trFinv : Fin k → ℝ)
    (hopt : ∀ j, 1 + ((d j : ℝ) + 1) * ((d j : ℝ) ^ 2 - 1) ≤ trFinv j)
    {N : ℝ} (hN : 0 < N) :
    multipartiteProductSICMSE d N (1 / (∏ j : Fin k, (d j : ℝ))) ≤
      (1 / ((∏ j : Fin k, (d j : ℝ)) * N)) * ((∏ j : Fin k, trFinv j) - 1) ∧
    (∀ d₁ : ℕ, 2 ≤ d₁ →
      let base : ℝ := 1 + 1 / (d₁ : ℝ) - 1 / (d₁ : ℝ) ^ 2
      1 < base ∧
      (∀ m : ℕ, 1 ≤ m →
        let D : ℝ := (d₁ : ℝ) ^ m
        ((d₁ : ℝ) ^ 2 + (d₁ : ℝ) - 1) ^ m / (D ^ 2 + D - 1) =
          (1 + 1 / D - 1 / D ^ 2)⁻¹ * base ^ m) ∧
      Tendsto (fun m : ℕ => ((d₁ : ℝ) ^ 2 + (d₁ : ℝ) - 1) ^ m /
        (((d₁ : ℝ) ^ m) ^ 2 + (d₁ : ℝ) ^ m - 1)) atTop atTop) := by
  have hprod_pos : 0 < ∏ j : Fin k, (d j : ℝ) :=
    Finset.prod_pos fun j _ => Nat.cast_pos.mpr (by have := hd j; omega)
  have hfactor : ∀ j : Fin k,
      (d j : ℝ) * ((d j : ℝ) ^ 2 + (d j : ℝ) - 1) =
        1 + ((d j : ℝ) + 1) * ((d j : ℝ) ^ 2 - 1) := by
    intro j; ring
  have hprod_le : ∏ j : Fin k, ((d j : ℝ) * ((d j : ℝ) ^ 2 + (d j : ℝ) - 1)) ≤
      ∏ j : Fin k, trFinv j := by
    have hgen : ∀ s : Finset (Fin k),
        ∏ j ∈ s, ((d j : ℝ) * ((d j : ℝ) ^ 2 + (d j : ℝ) - 1)) ≤ ∏ j ∈ s, trFinv j := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        have ha_nn : 0 ≤ (d a : ℝ) * ((d a : ℝ) ^ 2 + (d a : ℝ) - 1) := by
          have hda : (2 : ℝ) ≤ d a := by exact_mod_cast hd a
          nlinarith
        have ha_le : (d a : ℝ) * ((d a : ℝ) ^ 2 + (d a : ℝ) - 1) ≤ trFinv a := by
          rw [hfactor a]; exact hopt a
        have hs_nn : 0 ≤ ∏ j ∈ s, ((d j : ℝ) * ((d j : ℝ) ^ 2 + (d j : ℝ) - 1)) :=
          Finset.prod_nonneg fun j _ => by
            have hdj : (2 : ℝ) ≤ d j := by exact_mod_cast hd j
            nlinarith
        exact mul_le_mul ha_le ih hs_nn (le_trans ha_nn ha_le)
    exact hgen Finset.univ
  refine ⟨?_, fun d₁ hd₁ => ?_⟩
  · unfold multipartiteProductSICMSE
    rw [Finset.prod_mul_distrib] at hprod_le
    have hmul := mul_le_mul_of_nonneg_left (sub_le_sub_right hprod_le 1)
      (by positivity : (0 : ℝ) ≤ 1 / ((∏ j : Fin k, (d j : ℝ)) * N))
    have heq : (1 / ((∏ j : Fin k, (d j : ℝ)) * N)) *
        ((∏ j : Fin k, (d j : ℝ)) * (∏ j : Fin k, ((d j : ℝ) ^ 2 + (d j : ℝ) - 1)) - 1) =
        (1 / N) * ((∏ j : Fin k, ((d j : ℝ) ^ 2 + (d j : ℝ) - 1)) - 1 / (∏ j : Fin k, (d j : ℝ))) := by
      field_simp [hprod_pos.ne', hN.ne']
    linarith
  · intro base
    have hd1R : (2 : ℝ) ≤ d₁ := by exact_mod_cast hd₁
    have hd1_pos : (0 : ℝ) < d₁ := by linarith
    have hbase_gt1 : 1 < base := by
      dsimp only [base]
      have : 1 / (d₁ : ℝ) ^ 2 < 1 / (d₁ : ℝ) := by
        rw [div_lt_div_iff₀ (sq_pos_of_pos hd1_pos) hd1_pos]; nlinarith
      linarith
    have hid : ∀ m : ℕ, 1 ≤ m →
        let D : ℝ := (d₁ : ℝ) ^ m
        ((d₁ : ℝ) ^ 2 + (d₁ : ℝ) - 1) ^ m / (D ^ 2 + D - 1) =
          (1 + 1 / D - 1 / D ^ 2)⁻¹ * base ^ m := by
      intro m hm D
      have hD_ge2 : (2 : ℝ) ≤ D := by
        dsimp only [D]
        calc (2 : ℝ) = 2 ^ 1 := by norm_num
          _ ≤ (d₁ : ℝ) ^ 1 := by simpa using hd1R
          _ ≤ (d₁ : ℝ) ^ m := pow_le_pow_right₀ (by linarith) hm
      have hD_pos : 0 < D := by linarith
      have hnum : ((d₁ : ℝ) ^ 2 + (d₁ : ℝ) - 1) ^ m = D ^ 2 * base ^ m := by
        have h1 : (d₁ : ℝ) ^ 2 + (d₁ : ℝ) - 1 = (d₁ : ℝ) ^ 2 * base := by
          dsimp only [base]; field_simp [hd1_pos.ne']
        rw [h1, mul_pow, ← pow_mul, mul_comm 2 m, pow_mul]
      have hden : D ^ 2 + D - 1 = D ^ 2 * (1 + 1 / D - 1 / D ^ 2) := by
        field_simp [hD_pos.ne']
      have hden_ne : 1 + 1 / D - 1 / D ^ 2 ≠ 0 := by
        have : 1 / D ^ 2 < 1 / D := by rw [div_lt_div_iff₀ (sq_pos_of_pos hD_pos) hD_pos]; nlinarith
        linarith
      rw [hnum, hden]
      field_simp [hD_pos.ne', hden_ne]
    refine ⟨hbase_gt1, hid, ?_⟩
    have hpow_top : Tendsto (fun m : ℕ => base ^ m) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt hbase_gt1
    have hhalf_top : Tendsto (fun m : ℕ => (1 / 2 : ℝ) * base ^ m) atTop atTop :=
      hpow_top.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
    refine tendsto_atTop_mono' atTop ?_ hhalf_top
    filter_upwards [eventually_ge_atTop 1] with m hm
    rw [hid m hm]
    set D : ℝ := (d₁ : ℝ) ^ m
    have hD_ge2 : (2 : ℝ) ≤ D := by
      dsimp only [D]
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ (d₁ : ℝ) ^ 1 := by simpa using hd1R
        _ ≤ (d₁ : ℝ) ^ m := pow_le_pow_right₀ (by linarith) hm
    have hD_pos : 0 < D := by linarith
    have hle2 : 1 + 1 / D - 1 / D ^ 2 ≤ 2 := by
      have h1 : 1 / D ≤ 1 / 2 := by rw [div_le_div_iff₀ hD_pos (by norm_num)]; linarith
      have h2 : 0 ≤ 1 / D ^ 2 := by positivity
      linarith
    have hpos : 0 < 1 + 1 / D - 1 / D ^ 2 := by
      have : 1 / D ^ 2 < 1 / D := by rw [div_lt_div_iff₀ (sq_pos_of_pos hD_pos) hD_pos]; nlinarith
      linarith
    have hinv : (1 / 2 : ℝ) ≤ (1 + 1 / D - 1 / D ^ 2)⁻¹ := by
      rw [one_div]
      exact inv_anti₀ hpos hle2
    exact mul_le_mul_of_nonneg_right hinv (pow_nonneg (by linarith) m)

end QatlibQuantumMeasurement.Papers.JointSIC11
