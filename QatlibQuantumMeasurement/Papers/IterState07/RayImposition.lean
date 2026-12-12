module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import QatlibQuantumMeasurement.Papers.IterState07.IterativeStateDet

@[expose] public section

/-!
# Ray metric, Physical & Phase Imposition Operators, and Spin-1 Pauli Partners

Formalization of Sections II–IV (Eqs. (1)–(19)) of D. M. Goyeneche and A. C. de la Torre,
*State determination: an iterative algorithm*, fixed edition `0712.4018v1`:

1. **Sec. II (Eqs. 1–5) — Ray metric on pure states**:
   - Hilbert distance `δ(Ψ, Φ) = √(2 (1 - Re ⟨Ψ, Φ⟩))` for unit vectors (Eq. 1).
   - Ray distance `d(R_Ψ, R_Φ) = √(2 (1 - |⟨Ψ, Φ⟩|)) = min_{α,β} ‖e^{iα} Ψ - e^{iβ} Φ‖` (Eqs. 3–4).
   - Full metric axioms on rays (nonnegativity, boundedness by `√2`, symmetry, global-phase
     invariance, ray-definiteness `d(Ψ, Φ) = 0 ↔ ∃ θ, Φ = e^{iθ} Ψ`, triangle inequality),
     comparison `d(Ψ, Φ) ≤ ‖Ψ - Φ‖`, and Hausdorff-distance equality (Eq. 5).
   - Explicit counterexamples confirming that `1 - |⟨Ψ, Φ⟩|` and `1 - |⟨Ψ, Φ⟩|²` violate the
     triangle inequality (p. 4).

2. **Sec. III (Eqs. 6–10) — Physical Imposition Operator `T_A^Φ`**:
   - Definition (Eq. 6) in an arbitrary orthonormal eigenbasis `{ϕ_k}` with the paper's zero-phase
     convention (`⟨ϕ_k, Ψ⟩ = 0 ↦ phase 1`).
   - Imposed distribution `|⟨ϕ_k, T_A^Φ Ψ⟩| = |⟨ϕ_k, Φ⟩|`, norm preservation `‖T_A^Φ Ψ‖ = ‖Φ‖`,
     idempotence `T² = T`, phase/scaling equivariance on full-support states, and exact fixed-point
     characterization `T_A^Φ Ψ = Ψ ↔ ∀ k, |⟨ϕ_k, Ψ⟩| = |⟨ϕ_k, Φ⟩|`.
   - Inner-product inequality (Eq. 7) and no-overshoot theorem (Eq. 8): `d(T_A^Φ Ψ, Ψ) ≤ d(Ψ, Φ)`.
   - Mirror-image identity (Eq. 9): `d(T_A^Φ Ψ, ϕ_k) = d(Φ, ϕ_k)`.
   - Peaked-distribution bound (Eq. 10): `d(T_A^Φ Ψ, Φ) ≤ 2 √(2 (1 - max_k √ρ(a_k)))`, which is
     strictly less than `√2` whenever `max_k ρ(a_k) > 9 / 16` (p. 6).

3. **Sec. III (Eqs. 11–12) — Phase Imposition Operator `P_A^Φ`**:
   - Definition (Eq. 11), norm preservation `‖P_A^Φ Ψ‖ = ‖Ψ‖`, idempotence, inner-product
     inequality (Eq. 12), and monotonic approach `d(P_A^Φ Ψ, Φ) ≤ d(Ψ, Φ)`.

4. **Sec. IV (Eqs. 13–19) — Analytical spin-1 (`J_x, J_y, J_z`) Pauli partners**:
   - Exact polynomial factorization of `|a' + c'|² - |a + c|²` for Eq. (19) yielding all four
     factors of Eqs. (14)–(17).
   - Proof that Eqs. (14)–(16) and the `b = 0` / `a* + c = 0` edge cases (p. 10) yield identical
     `J_x, J_y, J_z` probability distributions.
   - Erratum witness for Eq. (17) (`Im(a c) = 0`): Eq. (19) satisfies `a' = a` and `c' = c`
     identically whenever `Im(a c) = 0`, so Eq. (17) yields `φ' = φ` rather than a distinct
     Pauli partner.
-/

namespace QatlibQuantumMeasurement.Papers.IterState07

open scoped InnerProductSpace
open Finset

/-! ### Part 1: Ray metric on pure states (Sec. II, Eqs. 1–5) -/

section RayMetric

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Unit-modulus phase factor `z / |z|` with the paper's zero-phase convention `0 ↦ 1`
(Sec. III, p. 5: "If `⟨ϕ_k, Ψ⟩ = 0` we assume zero phase"). -/
public noncomputable def unitPhase (z : ℂ) : ℂ :=
  if z = 0 then 1 else z / (‖z‖ : ℂ)

public theorem norm_unitPhase (z : ℂ) : ‖unitPhase z‖ = 1 := by
  unfold unitPhase
  split_ifs with hz
  · simp
  · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg z),
      div_self (norm_ne_zero_iff.mpr hz)]

public theorem star_unitPhase_mul (z : ℂ) : star (unitPhase z) * z = (‖z‖ : ℂ) := by
  unfold unitPhase
  split_ifs with hz
  · simp [hz]
  · have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
    rw [Complex.star_def, map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div]
    have hmul : (starRingEnd ℂ) z * z = ((‖z‖ : ℂ) ^ 2) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; rfl
    rw [hmul, sq, mul_div_cancel_right₀ _ hn]

public theorem ofReal_norm_mul_unitPhase (z : ℂ) : (‖z‖ : ℂ) * unitPhase z = z := by
  unfold unitPhase
  split_ifs with hz
  · simp [hz]
  · have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
    exact mul_div_cancel₀ z hn

public theorem unitPhase_ofReal_mul {r : ℝ} (hr : 0 < r) (u : ℂ) (hu : u ≠ 0) :
    unitPhase ((r : ℂ) * u) = unitPhase u := by
  have hru : (r : ℂ) * u ≠ 0 := mul_ne_zero (by exact_mod_cast hr.ne') hu
  unfold unitPhase
  simp only [hru, hu, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  push_cast
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  field_simp [hrC]

public theorem unitPhase_mul {c z : ℂ} (hc : c ≠ 0) (hz : z ≠ 0) :
    unitPhase (c * z) = unitPhase c * unitPhase z := by
  have hcz : c * z ≠ 0 := mul_ne_zero hc hz
  unfold unitPhase
  simp only [hcz, hc, hz, ↓reduceIte, norm_mul]
  push_cast
  ring

private lemma norm_exp_ofReal_mul_I_eq_one (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 := by
  simp

private lemma conj_exp_ofReal_mul_I (θ : ℝ) :
    (starRingEnd ℂ) (Complex.exp ((θ : ℂ) * Complex.I)) = Complex.exp ((-(θ : ℂ)) * Complex.I) := by
  rw [← Complex.exp_conj]
  simp [Complex.conj_I]

/-- The ray metric `d(R_Ψ, R_Φ) = √(2 (1 - |⟨Ψ, Φ⟩|))` on unit vectors (Sec. II, Eq. (4)). -/
public noncomputable def rayDist (Ψ Φ : H) : ℝ :=
  Real.sqrt (2 * (1 - ‖⟪Ψ, Φ⟫_ℂ‖))

/-- Helper: for unit vectors, `|⟨Ψ, Φ⟩| ≤ 1`. -/
public theorem norm_inner_le_one_of_unit {Ψ Φ : H} (hΨ : ‖Ψ‖ = 1) (hΦ : ‖Φ‖ = 1) :
    ‖⟪Ψ, Φ⟫_ℂ‖ ≤ 1 := by
  calc ‖⟪Ψ, Φ⟫_ℂ‖ ≤ ‖Ψ‖ * ‖Φ‖ := norm_inner_le_norm Ψ Φ
    _ = 1 := by rw [hΨ, hΦ, mul_one]

/-- **Eq. (1) of `0712.4018v1`** (p. 4): for unit vectors,
`‖Ψ - Φ‖ = √(2 (1 - Re ⟨Ψ, Φ⟩))`. -/
public theorem norm_sub_eq_sqrt_two_sub_re {Ψ Φ : H} (hΨ : ‖Ψ‖ = 1) (hΦ : ‖Φ‖ = 1) :
    ‖Ψ - Φ‖ = Real.sqrt (2 * (1 - (⟪Ψ, Φ⟫_ℂ).re)) := by
  have hsq : ‖Ψ - Φ‖ ^ 2 = 2 * (1 - (⟪Ψ, Φ⟫_ℂ).re) := by
    rw [@norm_sub_sq ℂ H _ _ _ Ψ Φ, hΨ, hΦ]
    change 1 ^ 2 - 2 * (⟪Ψ, Φ⟫_ℂ).re + 1 ^ 2 = 2 * (1 - (⟪Ψ, Φ⟫_ℂ).re)
    ring
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- Phase-shifted Hilbert distance formula:
`‖e^{iα} Ψ - e^{iβ} Φ‖ = √(2 (1 - Re (e^{i(β - α)} ⟨Ψ, Φ⟩)))`. -/
public theorem norm_phase_sub_eq {Ψ Φ : H} (hΨ : ‖Ψ‖ = 1) (hΦ : ‖Φ‖ = 1) (α β : ℝ) :
    ‖Complex.exp ((α : ℂ) * Complex.I) • Ψ - Complex.exp ((β : ℂ) * Complex.I) • Φ‖ =
      Real.sqrt (2 * (1 - (Complex.exp (((β - α : ℝ) : ℂ) * Complex.I) * ⟪Ψ, Φ⟫_ℂ).re)) := by
  have h1 : ‖Complex.exp ((α : ℂ) * Complex.I) • Ψ‖ = 1 := by
    rw [norm_smul, norm_exp_ofReal_mul_I_eq_one, hΨ, mul_one]
  have h2 : ‖Complex.exp ((β : ℂ) * Complex.I) • Φ‖ = 1 := by
    rw [norm_smul, norm_exp_ofReal_mul_I_eq_one, hΦ, mul_one]
  rw [norm_sub_eq_sqrt_two_sub_re h1 h2]
  have hinner : ⟪Complex.exp ((α : ℂ) * Complex.I) • Ψ,
      Complex.exp ((β : ℂ) * Complex.I) • Φ⟫_ℂ =
      Complex.exp (((β - α : ℝ) : ℂ) * Complex.I) * ⟪Ψ, Φ⟫_ℂ := by
    rw [inner_smul_left, inner_smul_right, conj_exp_ofReal_mul_I, ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hinner]

/-- **Lower bound for Eq. (3) of `0712.4018v1`** (p. 4):
for unit vectors and all phases `α, β`, `d(Ψ, Φ) ≤ ‖e^{iα} Ψ - e^{iβ} Φ‖`. -/
public theorem rayDist_le_norm_phase_sub {Ψ Φ : H} (hΨ : ‖Ψ‖ = 1) (hΦ : ‖Φ‖ = 1) (α β : ℝ) :
    rayDist Ψ Φ ≤
      ‖Complex.exp ((α : ℂ) * Complex.I) • Ψ - Complex.exp ((β : ℂ) * Complex.I) • Φ‖ := by
  rw [rayDist, norm_phase_sub_eq hΨ hΦ α β]
  refine Real.sqrt_le_sqrt ?_
  have hre : (Complex.exp (((β - α : ℝ) : ℂ) * Complex.I) * ⟪Ψ, Φ⟫_ℂ).re ≤ ‖⟪Ψ, Φ⟫_ℂ‖ := by
    calc (Complex.exp (((β - α : ℝ) : ℂ) * Complex.I) * ⟪Ψ, Φ⟫_ℂ).re
        ≤ ‖Complex.exp (((β - α : ℝ) : ℂ) * Complex.I) * ⟪Ψ, Φ⟫_ℂ‖ := Complex.re_le_norm _
      _ = ‖Complex.exp (((β - α : ℝ) : ℂ) * Complex.I)‖ * ‖⟪Ψ, Φ⟫_ℂ‖ := norm_mul _ _
      _ = ‖⟪Ψ, Φ⟫_ℂ‖ := by rw [norm_exp_ofReal_mul_I_eq_one, one_mul]
  linarith

/-- Attainment of the ray distance for any fixed phase `α` on `Ψ`. -/
public theorem exists_phase_right_eq_rayDist {Ψ Φ : H} (hΨ : ‖Ψ‖ = 1) (hΦ : ‖Φ‖ = 1) (α : ℝ) :
    ∃ β : ℝ, ‖Complex.exp ((α : ℂ) * Complex.I) • Ψ - Complex.exp ((β : ℂ) * Complex.I) • Φ‖ =
      rayDist Ψ Φ := by
  refine ⟨α - Complex.arg ⟪Ψ, Φ⟫_ℂ, ?_⟩
  rw [norm_phase_sub_eq hΨ hΦ, rayDist]
  congr 3
  have hexp : Complex.exp ((((α - Complex.arg ⟪Ψ, Φ⟫_ℂ) - α : ℝ) : ℂ) * Complex.I) * ⟪Ψ, Φ⟫_ℂ =
      (‖⟪Ψ, Φ⟫_ℂ‖ : ℂ) := by
    have hpolar := Complex.norm_mul_exp_arg_mul_I ⟪Ψ, Φ⟫_ℂ
    conv_lhs => arg 2; rw [← hpolar]
    have hmul : Complex.exp ((((α - Complex.arg ⟪Ψ, Φ⟫_ℂ) - α : ℝ) : ℂ) * Complex.I) *
        ((‖⟪Ψ, Φ⟫_ℂ‖ : ℂ) * Complex.exp ((Complex.arg ⟪Ψ, Φ⟫_ℂ : ℂ) * Complex.I)) =
        (‖⟪Ψ, Φ⟫_ℂ‖ : ℂ) * (Complex.exp ((((α - Complex.arg ⟪Ψ, Φ⟫_ℂ) - α : ℝ) : ℂ) * Complex.I) *
          Complex.exp ((Complex.arg ⟪Ψ, Φ⟫_ℂ : ℂ) * Complex.I)) := by ring
    rw [hmul, ← Complex.exp_add]
    have hzero : ((((α - Complex.arg ⟪Ψ, Φ⟫_ℂ) - α : ℝ) : ℂ) * Complex.I) +
        (Complex.arg ⟪Ψ, Φ⟫_ℂ : ℂ) * Complex.I = 0 := by
      push_cast; ring
    rw [hzero, Complex.exp_zero, mul_one]
  rw [hexp, Complex.ofReal_re]

/-- Attainment of the ray distance for any fixed phase `β` on `Φ`. -/
public theorem exists_phase_left_eq_rayDist {Ψ Φ : H} (hΨ : ‖Ψ‖ = 1) (hΦ : ‖Φ‖ = 1) (β : ℝ) :
    ∃ α : ℝ, ‖Complex.exp ((α : ℂ) * Complex.I) • Ψ - Complex.exp ((β : ℂ) * Complex.I) • Φ‖ =
      rayDist Ψ Φ := by
  refine ⟨β + Complex.arg ⟪Ψ, Φ⟫_ℂ, ?_⟩
  rw [norm_phase_sub_eq hΨ hΦ, rayDist]
  congr 3
  have hexp : Complex.exp (((β - (β + Complex.arg ⟪Ψ, Φ⟫_ℂ) : ℝ) : ℂ) * Complex.I) * ⟪Ψ, Φ⟫_ℂ =
      (‖⟪Ψ, Φ⟫_ℂ‖ : ℂ) := by
    have hpolar := Complex.norm_mul_exp_arg_mul_I ⟪Ψ, Φ⟫_ℂ
    conv_lhs => arg 2; rw [← hpolar]
    have hmul : Complex.exp (((β - (β + Complex.arg ⟪Ψ, Φ⟫_ℂ) : ℝ) : ℂ) * Complex.I) *
        ((‖⟪Ψ, Φ⟫_ℂ‖ : ℂ) * Complex.exp ((Complex.arg ⟪Ψ, Φ⟫_ℂ : ℂ) * Complex.I)) =
        (‖⟪Ψ, Φ⟫_ℂ‖ : ℂ) * (Complex.exp (((β - (β + Complex.arg ⟪Ψ, Φ⟫_ℂ) : ℝ) : ℂ) * Complex.I) *
          Complex.exp ((Complex.arg ⟪Ψ, Φ⟫_ℂ : ℂ) * Complex.I)) := by ring
    rw [hmul, ← Complex.exp_add]
    have hzero : (((β - (β + Complex.arg ⟪Ψ, Φ⟫_ℂ) : ℝ) : ℂ) * Complex.I) +
        (Complex.arg ⟪Ψ, Φ⟫_ℂ : ℂ) * Complex.I = 0 := by
      push_cast; ring
    rw [hzero, Complex.exp_zero, mul_one]
  rw [hexp, Complex.ofReal_re]

/-- **Eqs. (3)–(4) of `0712.4018v1`** (p. 4):
`d(R_Ψ, R_Φ) = √(2 (1 - |⟨Ψ, Φ⟩|))` is the exact minimum of `‖e^{iα} Ψ - e^{iβ} Φ‖` over all
phases `α, β ∈ ℝ`. -/
public theorem rayDist_isLeast {Ψ Φ : H} (hΨ : ‖Ψ‖ = 1) (hΦ : ‖Φ‖ = 1) :
    IsLeast {x : ℝ | ∃ α β : ℝ,
      ‖Complex.exp ((α : ℂ) * Complex.I) • Ψ - Complex.exp ((β : ℂ) * Complex.I) • Φ‖ = x}
      (rayDist Ψ Φ) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨β, hβ⟩ := exists_phase_right_eq_rayDist hΨ hΦ 0
    exact ⟨0, β, hβ⟩
  · rintro _ ⟨α, β, rfl⟩
    exact rayDist_le_norm_phase_sub hΨ hΦ α β

/-- Comparison with the induced Hilbert-space metric (p. 4): `d(Ψ, Φ) ≤ ‖Ψ - Φ‖`. -/
public theorem rayDist_le_norm_sub {Ψ Φ : H} (hΨ : ‖Ψ‖ = 1) (hΦ : ‖Φ‖ = 1) :
    rayDist Ψ Φ ≤ ‖Ψ - Φ‖ := by
  simpa using rayDist_le_norm_phase_sub hΨ hΦ 0 0

public theorem rayDist_nonneg (Ψ Φ : H) : 0 ≤ rayDist Ψ Φ :=
  Real.sqrt_nonneg _

/-- Absolute upper bound `d(Ψ, Φ) ≤ √2` (p. 6). -/
public theorem rayDist_le_sqrt_two (Ψ Φ : H) : rayDist Ψ Φ ≤ Real.sqrt 2 := by
  unfold rayDist
  refine Real.sqrt_le_sqrt ?_
  linarith [norm_nonneg ⟪Ψ, Φ⟫_ℂ]

/-- Symmetry of the ray metric (p. 4): `d(Ψ, Φ) = d(Φ, Ψ)`. -/
public theorem rayDist_symm (Ψ Φ : H) : rayDist Ψ Φ = rayDist Φ Ψ := by
  unfold rayDist
  rw [norm_inner_symm]

/-- Global-phase invariance of the ray metric: `d(e^{iα} Ψ, e^{iβ} Φ) = d(Ψ, Φ)`. -/
public theorem rayDist_phase_invariant (Ψ Φ : H) (α β : ℝ) :
    rayDist (Complex.exp ((α : ℂ) * Complex.I) • Ψ) (Complex.exp ((β : ℂ) * Complex.I) • Φ) =
      rayDist Ψ Φ := by
  unfold rayDist
  rw [inner_smul_left, inner_smul_right, norm_mul, norm_mul, Complex.norm_conj,
    norm_exp_ofReal_mul_I_eq_one, norm_exp_ofReal_mul_I_eq_one, one_mul, one_mul]

/-- Positivity / definiteness on rays (p. 4): for unit vectors,
`d(Ψ, Φ) = 0 ↔ ∃ θ : ℝ, Φ = e^{iθ} Ψ`. -/
public theorem rayDist_eq_zero_iff {Ψ Φ : H} (hΨ : ‖Ψ‖ = 1) (hΦ : ‖Φ‖ = 1) :
    rayDist Ψ Φ = 0 ↔ ∃ θ : ℝ, Φ = Complex.exp ((θ : ℂ) * Complex.I) • Ψ := by
  constructor
  · intro h0
    obtain ⟨α, hα⟩ := exists_phase_left_eq_rayDist hΨ hΦ 0
    rw [h0, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul, norm_eq_zero,
      sub_eq_zero] at hα
    exact ⟨α, hα.symm⟩
  · rintro ⟨θ, rfl⟩
    have h1 := rayDist_phase_invariant Ψ Ψ 0 θ
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul] at h1
    rw [h1, rayDist, inner_self_eq_norm_sq_to_K, hΨ]
    norm_num

/-- **Triangle inequality for the ray metric** (Sec. II, p. 4):
for unit vectors `Ψ, Φ, Χ`, `d(Ψ, Χ) ≤ d(Ψ, Φ) + d(Φ, Χ)`. -/
public theorem rayDist_triangle {Ψ Φ Χ : H} (hΨ : ‖Ψ‖ = 1) (hΦ : ‖Φ‖ = 1) (hΧ : ‖Χ‖ = 1) :
    rayDist Ψ Χ ≤ rayDist Ψ Φ + rayDist Φ Χ := by
  obtain ⟨α, hα⟩ := exists_phase_left_eq_rayDist hΨ hΦ 0
  obtain ⟨β, hβ⟩ := exists_phase_right_eq_rayDist hΦ hΧ 0
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul] at hα hβ
  calc rayDist Ψ Χ
      ≤ ‖Complex.exp ((α : ℂ) * Complex.I) • Ψ - Complex.exp ((β : ℂ) * Complex.I) • Χ‖ :=
        rayDist_le_norm_phase_sub hΨ hΧ α β
    _ = ‖(Complex.exp ((α : ℂ) * Complex.I) • Ψ - Φ) +
          (Φ - Complex.exp ((β : ℂ) * Complex.I) • Χ)‖ := by
        congr 1; abel
    _ ≤ ‖Complex.exp ((α : ℂ) * Complex.I) • Ψ - Φ‖ +
          ‖Φ - Complex.exp ((β : ℂ) * Complex.I) • Χ‖ := norm_add_le _ _
    _ = rayDist Ψ Φ + rayDist Φ Χ := by rw [hα, hβ]

/-- **Hausdorff distance equality, Eq. (5) of `0712.4018v1`** (p. 4):
the distance from every point `e^{iα} Ψ ∈ R_Ψ` to the ray `R_Φ` is constant and equal to
`d(R_Ψ, R_Φ)`, so the Hausdorff distance `d_H(R_Ψ, R_Φ)` equals `d(R_Ψ, R_Φ)`. -/
public theorem rayDist_eq_hausdorff {Ψ Φ : H} (hΨ : ‖Ψ‖ = 1) (hΦ : ‖Φ‖ = 1) :
    max (⨆ α : ℝ, ⨅ β : ℝ,
          ‖Complex.exp ((α : ℂ) * Complex.I) • Ψ - Complex.exp ((β : ℂ) * Complex.I) • Φ‖)
        (⨆ β : ℝ, ⨅ α : ℝ,
          ‖Complex.exp ((α : ℂ) * Complex.I) • Ψ - Complex.exp ((β : ℂ) * Complex.I) • Φ‖) =
      rayDist Ψ Φ := by
  have h1 : ∀ α : ℝ, (⨅ β : ℝ,
      ‖Complex.exp ((α : ℂ) * Complex.I) • Ψ - Complex.exp ((β : ℂ) * Complex.I) • Φ‖) =
      rayDist Ψ Φ := by
    intro α
    apply le_antisymm
    · obtain ⟨β₀, hβ₀⟩ := exists_phase_right_eq_rayDist hΨ hΦ α
      exact (ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ => norm_nonneg _⟩ β₀).trans_eq hβ₀
    · exact le_ciInf fun β => rayDist_le_norm_phase_sub hΨ hΦ α β
  have h2 : ∀ β : ℝ, (⨅ α : ℝ,
      ‖Complex.exp ((α : ℂ) * Complex.I) • Ψ - Complex.exp ((β : ℂ) * Complex.I) • Φ‖) =
      rayDist Ψ Φ := by
    intro β
    apply le_antisymm
    · obtain ⟨α₀, hα₀⟩ := exists_phase_left_eq_rayDist hΨ hΦ β
      exact (ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ => norm_nonneg _⟩ α₀).trans_eq hα₀
    · exact le_ciInf fun α => rayDist_le_norm_phase_sub hΨ hΦ α β
  simp [h1, h2]

/-- Comment at end of Sec. II (p. 4): neither `1 - |⟨Ψ, Φ⟩|` nor `1 - |⟨Ψ, Φ⟩|²` satisfies
the triangle inequality on unit vectors (demonstrated explicitly in `ℂ²`). -/
public theorem one_sub_overlap_and_sq_not_metrics :
    ∃ Ψ Φ Χ : EuclideanSpace ℂ (Fin 2),
      ‖Ψ‖ = 1 ∧ ‖Φ‖ = 1 ∧ ‖Χ‖ = 1 ∧
      (1 - ‖⟪Ψ, Φ⟫_ℂ‖) + (1 - ‖⟪Φ, Χ⟫_ℂ‖) < 1 - ‖⟪Ψ, Χ⟫_ℂ‖ ∧
      (1 - ‖⟪Ψ, Φ⟫_ℂ‖ ^ 2) + (1 - ‖⟪Φ, Χ⟫_ℂ‖ ^ 2) < 1 - ‖⟪Ψ, Χ⟫_ℂ‖ ^ 2 := by
  let Ψ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let Φ : EuclideanSpace ℂ (Fin 2) :=
    WithLp.toLp 2 ![(((Real.sqrt 3 / 2 : ℝ) : ℂ)), ((1 / 2 : ℝ) : ℂ)]
  let Χ : EuclideanSpace ℂ (Fin 2) :=
    WithLp.toLp 2 ![((1 / 2 : ℝ) : ℂ), (((Real.sqrt 3 / 2 : ℝ) : ℂ))]
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hΨ : ‖Ψ‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [Ψ, Fin.sum_univ_two]
  have hΦ : ‖Φ‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp only [Φ, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hsum : (Real.sqrt 3 / 2) ^ 2 + (1 / 2 : ℝ) ^ 2 = 1 := by nlinarith [h3sq]
    rw [hsum, Real.sqrt_one]
  have hΧ : ‖Χ‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp only [Χ, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hsum : (1 / 2 : ℝ) ^ 2 + (Real.sqrt 3 / 2) ^ 2 = 1 := by nlinarith [h3sq]
    rw [hsum, Real.sqrt_one]
  have hΨΦ : ‖⟪Ψ, Φ⟫_ℂ‖ = Real.sqrt 3 / 2 := by
    have hin : ⟪Ψ, Φ⟫_ℂ = (((Real.sqrt 3 / 2 : ℝ) : ℂ)) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [Ψ, Φ, dotProduct, Fin.sum_univ_two]
    rw [hin, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hΦΧ : ‖⟪Φ, Χ⟫_ℂ‖ = Real.sqrt 3 / 2 := by
    have hin : ⟪Φ, Χ⟫_ℂ = (((Real.sqrt 3 / 2 : ℝ) : ℂ)) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [Φ, Χ, dotProduct, Fin.sum_univ_two, map_ofNat]
      ring
    rw [hin, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hΨΧ : ‖⟪Ψ, Χ⟫_ℂ‖ = 1 / 2 := by
    have hin : ⟪Ψ, Χ⟫_ℂ = ((1 / 2 : ℝ) : ℂ) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [Ψ, Χ, dotProduct, Fin.sum_univ_two]
    rw [hin, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
  have hsqrt3_gt : (3 / 2 : ℝ) < Real.sqrt 3 := by
    have h1 : (3 / 2 : ℝ) ^ 2 < Real.sqrt 3 ^ 2 := by nlinarith [h3sq]
    nlinarith [Real.sqrt_nonneg 3]
  refine ⟨Ψ, Φ, Χ, hΨ, hΦ, hΧ, ?_, ?_⟩
  · rw [hΨΦ, hΦΧ, hΨΧ]; linarith
  · rw [hΨΦ, hΦΧ, hΨΧ]; nlinarith [h3sq]

end RayMetric

/-! ### Part 2: Physical and Phase Imposition Operators (Sec. III, Eqs. 6–12) -/

section ImpositionOperators

variable {ι : Type*} [Fintype ι]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **Physical Imposition Operator `T_A^Φ`** (Sec. III, Eq. (6)):
imposes the moduli `|⟨ϕ_k, Φ⟩|` of `Φ` onto `Ψ` while retaining the phases of `⟨ϕ_k, Ψ⟩`
(with phase `1` whenever `⟨ϕ_k, Ψ⟩ = 0`). -/
public noncomputable def physImpose (b : OrthonormalBasis ι ℂ H) (Φ Ψ : H) : H :=
  ∑ k : ι, ((‖⟪b k, Φ⟫_ℂ‖ : ℂ) * unitPhase ⟪b k, Ψ⟫_ℂ) • b k

/-- **Phase Imposition Operator `P_A^Φ`** (Sec. III, Eq. (11)):
retains the moduli `|⟨ϕ_k, Ψ⟩|` of `Ψ` while imposing the phases of `⟨ϕ_k, Φ⟩`. -/
public noncomputable def phaseImpose (b : OrthonormalBasis ι ℂ H) (Φ Ψ : H) : H :=
  ∑ k : ι, ((‖⟪b k, Ψ⟫_ℂ‖ : ℂ) * unitPhase ⟪b k, Φ⟫_ℂ) • b k

/-- Coordinates of `T_A^Φ Ψ` in the eigenbasis `{ϕ_k}` (Eq. (6)). -/
public theorem inner_basis_physImpose (b : OrthonormalBasis ι ℂ H) (Φ Ψ : H) (k : ι) :
    ⟪b k, physImpose b Φ Ψ⟫_ℂ = (‖⟪b k, Φ⟫_ℂ‖ : ℂ) * unitPhase ⟪b k, Ψ⟫_ℂ := by
  classical
  unfold physImpose
  rw [inner_sum]
  simp only [inner_smul_right, orthonormal_iff_ite.mp b.orthonormal, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Coordinates of `P_A^Φ Ψ` in the eigenbasis `{ϕ_k}` (Eq. (11)). -/
public theorem inner_basis_phaseImpose (b : OrthonormalBasis ι ℂ H) (Φ Ψ : H) (k : ι) :
    ⟪b k, phaseImpose b Φ Ψ⟫_ℂ = (‖⟪b k, Ψ⟫_ℂ‖ : ℂ) * unitPhase ⟪b k, Φ⟫_ℂ := by
  classical
  unfold phaseImpose
  rw [inner_sum]
  simp only [inner_smul_right, orthonormal_iff_ite.mp b.orthonormal, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- `T_A^Φ Ψ` has the exact same eigenvalue distribution as `Φ`: `|⟨ϕ_k, T_A^Φ Ψ⟩| = |⟨ϕ_k, Φ⟩|`. -/
public theorem norm_inner_basis_physImpose (b : OrthonormalBasis ι ℂ H) (Φ Ψ : H) (k : ι) :
    ‖⟪b k, physImpose b Φ Ψ⟫_ℂ‖ = ‖⟪b k, Φ⟫_ℂ‖ := by
  rw [inner_basis_physImpose, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _), norm_unitPhase, mul_one]

/-- `P_A^Φ Ψ` preserves the moduli of `Ψ`: `|⟨ϕ_k, P_A^Φ Ψ⟩| = |⟨ϕ_k, Ψ⟩|`. -/
public theorem norm_inner_basis_phaseImpose (b : OrthonormalBasis ι ℂ H) (Φ Ψ : H) (k : ι) :
    ‖⟪b k, phaseImpose b Φ Ψ⟫_ℂ‖ = ‖⟪b k, Ψ⟫_ℂ‖ := by
  rw [inner_basis_phaseImpose, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _), norm_unitPhase, mul_one]

private lemma norm_sq_eq_sum_inner_sq (b : OrthonormalBasis ι ℂ H) (x : H) :
    ‖x‖ ^ 2 = ∑ k : ι, ‖⟪b k, x⟫_ℂ‖ ^ 2 :=
  (b.sum_sq_norm_inner_right x).symm

/-- Norm preservation (Sec. III, p. 5): `‖T_A^Φ Ψ‖ = ‖Φ‖`. -/
public theorem norm_physImpose (b : OrthonormalBasis ι ℂ H) (Φ Ψ : H) :
    ‖physImpose b Φ Ψ‖ = ‖Φ‖ := by
  have hsq : ‖physImpose b Φ Ψ‖ ^ 2 = ‖Φ‖ ^ 2 := by
    rw [norm_sq_eq_sum_inner_sq b, norm_sq_eq_sum_inner_sq b]
    exact Finset.sum_congr rfl fun k _ => by rw [norm_inner_basis_physImpose]
  nlinarith [norm_nonneg (physImpose b Φ Ψ), norm_nonneg Φ]

/-- Norm preservation for `P_A^Φ`: `‖P_A^Φ Ψ‖ = ‖Ψ‖`. -/
public theorem norm_phaseImpose (b : OrthonormalBasis ι ℂ H) (Φ Ψ : H) :
    ‖phaseImpose b Φ Ψ‖ = ‖Ψ‖ := by
  have hsq : ‖phaseImpose b Φ Ψ‖ ^ 2 = ‖Ψ‖ ^ 2 := by
    rw [norm_sq_eq_sum_inner_sq b, norm_sq_eq_sum_inner_sq b]
    exact Finset.sum_congr rfl fun k _ => by rw [norm_inner_basis_phaseImpose]
  nlinarith [norm_nonneg (phaseImpose b Φ Ψ), norm_nonneg Ψ]

/-- **Idempotence of `T_A^Φ`** (Sec. III, p. 5): `T_A^Φ (T_A^Φ Ψ) = T_A^Φ Ψ`. -/
public theorem physImpose_idem (b : OrthonormalBasis ι ℂ H) (Φ Ψ : H) :
    physImpose b Φ (physImpose b Φ Ψ) = physImpose b Φ Ψ := by
  set Ψ' : H := physImpose b Φ Ψ
  change ∑ k : ι, ((‖⟪b k, Φ⟫_ℂ‖ : ℂ) * unitPhase ⟪b k, Ψ'⟫_ℂ) • b k =
    ∑ k : ι, ((‖⟪b k, Φ⟫_ℂ‖ : ℂ) * unitPhase ⟪b k, Ψ⟫_ℂ) • b k
  refine Finset.sum_congr rfl fun k _ => ?_
  have hcoord : ⟪b k, Ψ'⟫_ℂ = (‖⟪b k, Φ⟫_ℂ‖ : ℂ) * unitPhase ⟪b k, Ψ⟫_ℂ :=
    inner_basis_physImpose b Φ Ψ k
  rw [hcoord]
  by_cases hΦk : ⟪b k, Φ⟫_ℂ = 0
  · simp [hΦk]
  · have hpos : 0 < ‖⟪b k, Φ⟫_ℂ‖ := norm_pos_iff.mpr hΦk
    have hu_ne : unitPhase ⟪b k, Ψ⟫_ℂ ≠ 0 := by
      intro h0
      have h1 := norm_unitPhase ⟪b k, Ψ⟫_ℂ
      rw [h0, norm_zero] at h1
      norm_num at h1
    have hup : unitPhase ((‖⟪b k, Φ⟫_ℂ‖ : ℂ) * unitPhase ⟪b k, Ψ⟫_ℂ) =
        unitPhase (unitPhase ⟪b k, Ψ⟫_ℂ) :=
      unitPhase_ofReal_mul hpos _ hu_ne
    have hup2 : unitPhase (unitPhase ⟪b k, Ψ⟫_ℂ) = unitPhase ⟪b k, Ψ⟫_ℂ := by
      rw [unitPhase, ite_eq_right_iff.mpr (fun h => absurd h hu_ne), norm_unitPhase,
        Complex.ofReal_one, div_one]
    rw [hup, hup2]

/-- Idempotence of `P_A^Φ`: `P_A^Φ (P_A^Φ Ψ) = P_A^Φ Ψ`. -/
public theorem phaseImpose_idem (b : OrthonormalBasis ι ℂ H) (Φ Ψ : H) :
    phaseImpose b Φ (phaseImpose b Φ Ψ) = phaseImpose b Φ Ψ := by
  set Ψ' : H := phaseImpose b Φ Ψ
  change ∑ k : ι, ((‖⟪b k, Ψ'⟫_ℂ‖ : ℂ) * unitPhase ⟪b k, Φ⟫_ℂ) • b k =
    ∑ k : ι, ((‖⟪b k, Ψ⟫_ℂ‖ : ℂ) * unitPhase ⟪b k, Φ⟫_ℂ) • b k
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [norm_inner_basis_phaseImpose]

/-- Phase/scaling equivariance `T_A^Φ (c Ψ) = (c / |c|) T_A^Φ Ψ` (Sec. III, p. 5),
holding whenever `Ψ` has no zero component on the support of `Φ`. -/
public theorem physImpose_smul (b : OrthonormalBasis ι ℂ H) (Φ Ψ : H)
    {c : ℂ} (hc : c ≠ 0) (hsupp : ∀ k, ⟪b k, Ψ⟫_ℂ = 0 → ⟪b k, Φ⟫_ℂ = 0) :
    physImpose b Φ (c • Ψ) = (c / (‖c‖ : ℂ)) • physImpose b Φ Ψ := by
  unfold physImpose
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [inner_smul_right, smul_smul]
  by_cases hΨk : ⟪b k, Ψ⟫_ℂ = 0
  · simp [hΨk, hsupp k hΨk]
  · rw [unitPhase_mul hc hΨk]
    have huc : unitPhase c = c / (‖c‖ : ℂ) := by simp [unitPhase, hc]
    rw [huc]
    congr 1
    ring

/-- **Fixed points of `T_A^Φ`** (Sec. III, p. 5):
`T_A^Φ Ψ = Ψ` if and only if `Ψ` has the same distribution for `A` as `Φ`. -/
public theorem physImpose_eq_self_iff (b : OrthonormalBasis ι ℂ H) (Φ Ψ : H) :
    physImpose b Φ Ψ = Ψ ↔ ∀ k : ι, ‖⟪b k, Ψ⟫_ℂ‖ = ‖⟪b k, Φ⟫_ℂ‖ := by
  constructor
  · intro h k
    have h1 := congrArg (fun v => ‖⟪b k, v⟫_ℂ‖) h
    simpa [norm_inner_basis_physImpose] using h1.symm
  · intro h
    have hrepr : Ψ = ∑ k : ι, ⟪b k, Ψ⟫_ℂ • b k := (b.sum_repr' Ψ).symm
    conv_rhs => rw [hrepr]
    unfold physImpose
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← h k, ofReal_norm_mul_unitPhase]

/-- **Eq. (7) of `0712.4018v1`** (p. 5):
`⟨T_A^Φ Ψ, Ψ⟩ = ∑_k |⟨ϕ_k, Φ⟩| |⟨ϕ_k, Ψ⟩| ≥ |⟨Φ, Ψ⟩|`. -/
public theorem inner_physImpose_eq_sum (b : OrthonormalBasis ι ℂ H) (Φ Ψ : H) :
    ⟪physImpose b Φ Ψ, Ψ⟫_ℂ = (∑ k : ι, ‖⟪b k, Φ⟫_ℂ‖ * ‖⟪b k, Ψ⟫_ℂ‖ : ℝ) := by
  unfold physImpose
  rw [sum_inner]
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [inner_smul_left]
  simp only [map_mul, Complex.conj_ofReal]
  rw [mul_assoc]
  have hsu : (starRingEnd ℂ) (unitPhase ⟪b k, Ψ⟫_ℂ) * ⟪b k, Ψ⟫_ℂ = (‖⟪b k, Ψ⟫_ℂ‖ : ℂ) :=
    star_unitPhase_mul ⟪b k, Ψ⟫_ℂ
  rw [hsu]

public theorem norm_inner_le_norm_inner_physImpose (b : OrthonormalBasis ι ℂ H) (Φ Ψ : H) :
    ‖⟪Φ, Ψ⟫_ℂ‖ ≤ ‖⟪physImpose b Φ Ψ, Ψ⟫_ℂ‖ := by
  have hparse : ⟪Φ, Ψ⟫_ℂ = ∑ k : ι, ⟪Φ, b k⟫_ℂ * ⟪b k, Ψ⟫_ℂ := by
    have h1 := b.sum_inner_mul_inner Φ Ψ
    simpa [mul_comm] using h1.symm
  rw [inner_physImpose_eq_sum, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Finset.sum_nonneg fun k _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)),
    hparse]
  calc ‖∑ k : ι, ⟪Φ, b k⟫_ℂ * ⟪b k, Ψ⟫_ℂ‖
      ≤ ∑ k : ι, ‖⟪Φ, b k⟫_ℂ * ⟪b k, Ψ⟫_ℂ‖ := norm_sum_le _ _
    _ = ∑ k : ι, ‖⟪b k, Φ⟫_ℂ‖ * ‖⟪b k, Ψ⟫_ℂ‖ := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [norm_mul, norm_inner_symm]

/-- **Eq. (8) of `0712.4018v1` (No-overshoot theorem)** (p. 5):
`d(T_A^Φ Ψ, Ψ) ≤ d(Ψ, Φ)` for all states `Φ, Ψ`. -/
public theorem rayDist_physImpose_le (b : OrthonormalBasis ι ℂ H) (Φ Ψ : H) :
    rayDist (physImpose b Φ Ψ) Ψ ≤ rayDist Ψ Φ := by
  rw [rayDist_symm Ψ Φ, rayDist, rayDist]
  refine Real.sqrt_le_sqrt ?_
  linarith [norm_inner_le_norm_inner_physImpose b Φ Ψ]

/-- **Eq. (9) of `0712.4018v1` (Mirror-image identity)** (p. 6):
`d(T_A^Φ Ψ, ϕ_k) = d(Φ, ϕ_k)` for every eigenvector `ϕ_k` of `A`. -/
public theorem rayDist_physImpose_basis (b : OrthonormalBasis ι ℂ H) (Φ Ψ : H) (k : ι) :
    rayDist (physImpose b Φ Ψ) (b k) = rayDist Φ (b k) := by
  unfold rayDist
  rw [norm_inner_symm (physImpose b Φ Ψ) (b k), norm_inner_symm Φ (b k),
    norm_inner_basis_physImpose]

/-- **Eq. (10) of `0712.4018v1` (Peaked-distribution upper bound)** (p. 6):
for any unit target state `Φ` and nonempty finite eigenbasis `{ϕ_k}`,
`d(T_A^Φ Ψ, Φ) ≤ 2 √(2 (1 - max_k √ρ(a_k)))`, where `ρ(a_k) = |⟨ϕ_k, Φ⟩|²`. -/
public theorem rayDist_physImpose_target_le [Nonempty ι]
    (b : OrthonormalBasis ι ℂ H) {Φ : H} (hΦ : ‖Φ‖ = 1) (Ψ : H) :
    rayDist (physImpose b Φ Ψ) Φ ≤
      2 * Real.sqrt (2 * (1 - Finset.univ.sup' Finset.univ_nonempty
        (fun k => Real.sqrt (‖⟪b k, Φ⟫_ℂ‖ ^ 2)))) := by
  obtain ⟨k₀, -, hk₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun k => Real.sqrt (‖⟪b k, Φ⟫_ℂ‖ ^ 2))
  have hT : ‖physImpose b Φ Ψ‖ = 1 := by rw [norm_physImpose, hΦ]
  have hbk : ‖b k₀‖ = 1 := b.orthonormal.1 k₀
  have htri : rayDist (physImpose b Φ Ψ) Φ ≤
      rayDist (physImpose b Φ Ψ) (b k₀) + rayDist (b k₀) Φ :=
    rayDist_triangle hT hbk hΦ
  rw [rayDist_physImpose_basis, rayDist_symm (b k₀) Φ] at htri
  have hval : rayDist Φ (b k₀) =
      Real.sqrt (2 * (1 - Finset.univ.sup' Finset.univ_nonempty
        (fun k => Real.sqrt (‖⟪b k, Φ⟫_ℂ‖ ^ 2)))) := by
    rw [rayDist, norm_inner_symm, hk₀, Real.sqrt_sq (norm_nonneg _)]
  linarith

/-- Sharpness threshold from p. 6 of `0712.4018v1`: if `max_k ρ(a_k) > 9 / 16`, then
the peaked-distribution bound `2 √(2 (1 - max_k √ρ(a_k)))` is strictly smaller than the
absolute diameter `√2`. -/
public theorem peaked_bound_lt_sqrt_two {m : ℝ} (hm : 9 / 16 < m) :
    2 * Real.sqrt (2 * (1 - Real.sqrt m)) < Real.sqrt 2 := by
  have hm_pos : 0 < m := by linarith
  have hsqrt_gt : (3 / 4 : ℝ) < Real.sqrt m := by
    have hsq : (3 / 4 : ℝ) ^ 2 < Real.sqrt m ^ 2 := by
      rw [Real.sq_sqrt hm_pos.le]; norm_num; linarith
    nlinarith [Real.sqrt_nonneg m]
  have hrad : 4 * (2 * (1 - Real.sqrt m)) < 2 := by linarith
  have hsq_lt : (2 * Real.sqrt (2 * (1 - Real.sqrt m))) ^ 2 < (Real.sqrt 2) ^ 2 := by
    by_cases h1 : 0 ≤ 1 - Real.sqrt m
    · rw [mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by norm_num)]
      linarith
    · push Not at h1
      rw [Real.sqrt_eq_zero_of_nonpos (by linarith), mul_zero, zero_pow two_ne_zero,
        Real.sq_sqrt (by norm_num)]
      norm_num
  nlinarith [Real.sqrt_nonneg (2 * (1 - Real.sqrt m)), Real.sqrt_nonneg 2]

/-- **Eq. (12) of `0712.4018v1`** (pp. 6–7):
`⟨P_A^Φ Ψ, Φ⟩ = ∑_k |⟨ϕ_k, Ψ⟩| |⟨ϕ_k, Φ⟩| ≥ |⟨Ψ, Φ⟩|`. -/
public theorem inner_phaseImpose_eq_sum (b : OrthonormalBasis ι ℂ H) (Φ Ψ : H) :
    ⟪phaseImpose b Φ Ψ, Φ⟫_ℂ = (∑ k : ι, ‖⟪b k, Ψ⟫_ℂ‖ * ‖⟪b k, Φ⟫_ℂ‖ : ℝ) := by
  unfold phaseImpose
  rw [sum_inner]
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [inner_smul_left]
  simp only [map_mul, Complex.conj_ofReal]
  rw [mul_assoc]
  have hsu : (starRingEnd ℂ) (unitPhase ⟪b k, Φ⟫_ℂ) * ⟪b k, Φ⟫_ℂ = (‖⟪b k, Φ⟫_ℂ‖ : ℂ) :=
    star_unitPhase_mul ⟪b k, Φ⟫_ℂ
  rw [hsu]

public theorem norm_inner_le_norm_inner_phaseImpose (b : OrthonormalBasis ι ℂ H) (Φ Ψ : H) :
    ‖⟪Ψ, Φ⟫_ℂ‖ ≤ ‖⟪phaseImpose b Φ Ψ, Φ⟫_ℂ‖ := by
  have hparse : ⟪Ψ, Φ⟫_ℂ = ∑ k : ι, ⟪Ψ, b k⟫_ℂ * ⟪b k, Φ⟫_ℂ := by
    have h1 := b.sum_inner_mul_inner Ψ Φ
    simpa [mul_comm] using h1.symm
  rw [inner_phaseImpose_eq_sum, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Finset.sum_nonneg fun k _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)),
    hparse]
  calc ‖∑ k : ι, ⟪Ψ, b k⟫_ℂ * ⟪b k, Φ⟫_ℂ‖
      ≤ ∑ k : ι, ‖⟪Ψ, b k⟫_ℂ * ⟪b k, Φ⟫_ℂ‖ := norm_sum_le _ _
    _ = ∑ k : ι, ‖⟪b k, Ψ⟫_ℂ‖ * ‖⟪b k, Φ⟫_ℂ‖ := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [norm_mul, norm_inner_symm]

/-- **Monotonic approach of the Phase Imposition Operator `P_A^Φ`** (Sec. III, pp. 6–7):
`d(P_A^Φ Ψ, Φ) ≤ d(Ψ, Φ)` for all states `Φ, Ψ`. -/
public theorem rayDist_phaseImpose_le (b : OrthonormalBasis ι ℂ H) (Φ Ψ : H) :
    rayDist (phaseImpose b Φ Ψ) Φ ≤ rayDist Ψ Φ := by
  rw [rayDist, rayDist]
  refine Real.sqrt_le_sqrt ?_
  linarith [norm_inner_le_norm_inner_phaseImpose b Φ Ψ]

end ImpositionOperators

/-! ### Part 3: Spin-1 (`J_x, J_y, J_z`) analytical Pauli partners (Sec. IV, Eqs. 13–19) -/

section SpinOnePauliPartners

/-- `J_x` eigenvalue probabilities for the spin-1 state `(a, b, c)` (`b ∈ ℝ`, Eq. (13)). -/
public noncomputable def spin1JxProbs (a c : ℂ) (b : ℝ) : Fin 3 → ℝ :=
  ![‖(a + c) / 2 + ((b / Real.sqrt 2 : ℝ) : ℂ)‖ ^ 2,
    (1 / 2 : ℝ) * ‖a - c‖ ^ 2,
    ‖(a + c) / 2 - ((b / Real.sqrt 2 : ℝ) : ℂ)‖ ^ 2]

/-- `J_y` eigenvalue probabilities for the spin-1 state `(a, b, c)` (`b ∈ ℝ`). -/
public noncomputable def spin1JyProbs (a c : ℂ) (b : ℝ) : Fin 3 → ℝ :=
  ![‖(a - c) / 2 - (((b / Real.sqrt 2 : ℝ) : ℂ) * Complex.I)‖ ^ 2,
    (1 / 2 : ℝ) * ‖a + c‖ ^ 2,
    ‖(a - c) / 2 + (((b / Real.sqrt 2 : ℝ) : ℂ) * Complex.I)‖ ^ 2]

/-- `J_z` eigenvalue probabilities for the spin-1 state `(a, b, c)` (`b ∈ ℝ`). -/
public noncomputable def spin1JzProbs (a c : ℂ) (b : ℝ) : Fin 3 → ℝ :=
  ![‖a‖ ^ 2, b ^ 2, ‖c‖ ^ 2]

/-- The partner coefficients `(a', c')` defined by Eq. (19) of `0712.4018v1` (p. 10). -/
public noncomputable def pauliPartnerA (a c : ℂ) : ℂ :=
  (starRingEnd ℂ) a * (a + (starRingEnd ℂ) c) / ((starRingEnd ℂ) a + c)

public noncomputable def pauliPartnerC (a c : ℂ) : ℂ :=
  (starRingEnd ℂ) c * ((starRingEnd ℂ) a + c) / (a + (starRingEnd ℂ) c)

/-- Exact difference formulas for Eq. (19):
`a' - a = -2 i Im(a c) / (a* + c)` and `c' - c = -2 i Im(a c) / (a + c*)`. -/
public theorem pauliPartnerA_sub {a c : ℂ} (hz : (starRingEnd ℂ) a + c ≠ 0) :
    pauliPartnerA a c - a = (-2 * Complex.I * ((a * c).im : ℂ)) / ((starRingEnd ℂ) a + c) := by
  unfold pauliPartnerA
  field_simp [hz]
  apply Complex.ext <;> simp <;> ring

public theorem pauliPartnerC_sub {a c : ℂ} (hz : (starRingEnd ℂ) a + c ≠ 0) :
    pauliPartnerC a c - c = (-2 * Complex.I * ((a * c).im : ℂ)) / (a + (starRingEnd ℂ) c) := by
  have hz' : a + (starRingEnd ℂ) c ≠ 0 := by
    intro h0
    apply hz
    have := congrArg (starRingEnd ℂ) h0
    simpa [map_add] using this
  unfold pauliPartnerC
  field_simp [hz']
  apply Complex.ext <;> simp <;> ring

/-- **Erratum witness for Eq. (17) of `0712.4018v1`** (pp. 9–10):
whenever `Im(a c) = 0` (Eq. 17) and `a* + c ≠ 0`, the partner formula Eq. (19) collapses to the
original state itself (`a' = a` and `c' = c`), rather than producing a distinct Pauli partner. -/
public theorem pauliPartner_eq_self_iff_im_mul_eq_zero {a c : ℂ} (hz : (starRingEnd ℂ) a + c ≠ 0) :
    (pauliPartnerA a c = a ∧ pauliPartnerC a c = c) ↔ (a * c).im = 0 := by
  constructor
  · rintro ⟨ha, -⟩
    have hsub := pauliPartnerA_sub hz
    rw [ha, sub_self] at hsub
    have hnum : -2 * Complex.I * ((a * c).im : ℂ) = 0 :=
      (div_eq_zero_iff.mp hsub.symm).resolve_right hz
    have hne : (-2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
    have himC : ((a * c).im : ℂ) = 0 := (mul_eq_zero.mp hnum).resolve_left hne
    exact_mod_cast himC
  · intro him
    have ha := pauliPartnerA_sub hz
    have hc := pauliPartnerC_sub hz
    rw [him] at ha hc
    simp only [Complex.ofReal_zero, mul_zero, zero_div, sub_eq_zero] at ha hc
    exact ⟨ha, hc⟩

public theorem pauliPartner_norm_eq {a c : ℂ} (hz : (starRingEnd ℂ) a + c ≠ 0) :
    ‖pauliPartnerA a c‖ = ‖a‖ ∧ ‖pauliPartnerC a c‖ = ‖c‖ := by
  have hnorm_eq : ‖a + (starRingEnd ℂ) c‖ = ‖(starRingEnd ℂ) a + c‖ := by
    have hconj : (starRingEnd ℂ) ((starRingEnd ℂ) a + c) = a + (starRingEnd ℂ) c := by simp
    rw [← hconj, Complex.norm_conj]
  have hpos : ‖(starRingEnd ℂ) a + c‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  constructor
  · unfold pauliPartnerA
    rw [norm_div, norm_mul, Complex.norm_conj, hnorm_eq, mul_div_cancel_right₀ _ hpos]
  · unfold pauliPartnerC
    rw [norm_div, norm_mul, Complex.norm_conj, hnorm_eq, mul_div_cancel_right₀ _ hpos]

private lemma pauliPartner_sum_diff_identities {a c : ℂ} (hz : (starRingEnd ℂ) a + c ≠ 0) :
    (pauliPartnerA a c + pauliPartnerC a c) - (a + c) =
      (((-4 * (a * c).im * ((starRingEnd ℂ) a + c).re / ‖(starRingEnd ℂ) a + c‖ ^ 2) : ℝ) : ℂ) *
        Complex.I ∧
    (pauliPartnerA a c - pauliPartnerC a c) - (a - c) =
      (((-4 * (a * c).im * ((starRingEnd ℂ) a + c).im / ‖(starRingEnd ℂ) a + c‖ ^ 2) : ℝ) : ℂ) := by
  set z : ℂ := (starRingEnd ℂ) a + c
  have hzc : a + (starRingEnd ℂ) c = (starRingEnd ℂ) z := by simp [z]
  have hzc_ne : (starRingEnd ℂ) z ≠ 0 := fun h0 =>
    hz (by simpa using congrArg (starRingEnd ℂ) h0)
  have hzz : z * (starRingEnd ℂ) z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hdiv_z : ∀ w : ℂ, w / z = w * (starRingEnd ℂ) z / ((‖z‖ ^ 2 : ℝ) : ℂ) := fun w => by
    rw [← hzz, mul_div_mul_right _ _ hzc_ne]
  have hdiv_zc : ∀ w : ℂ, w / (starRingEnd ℂ) z = w * z / ((‖z‖ ^ 2 : ℝ) : ℂ) := fun w => by
    rw [← hzz, mul_comm z ((starRingEnd ℂ) z), mul_div_mul_right _ _ hz]
  constructor
  · have h1 : (pauliPartnerA a c + pauliPartnerC a c) - (a + c) =
        (pauliPartnerA a c - a) + (pauliPartnerC a c - c) := by ring
    rw [h1, pauliPartnerA_sub hz, pauliPartnerC_sub hz, hzc, hdiv_z, hdiv_zc, ← add_div]
    have hnum : (-2 * Complex.I * ((a * c).im : ℂ)) * (starRingEnd ℂ) z +
        (-2 * Complex.I * ((a * c).im : ℂ)) * z =
        ((-4 * (a * c).im * z.re : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [z] <;> ring
    rw [hnum]
    push_cast
    ring
  · have h1 : (pauliPartnerA a c - pauliPartnerC a c) - (a - c) =
        (pauliPartnerA a c - a) - (pauliPartnerC a c - c) := by ring
    rw [h1, pauliPartnerA_sub hz, pauliPartnerC_sub hz, hzc, hdiv_z, hdiv_zc, ← sub_div]
    have hnum : (-2 * Complex.I * ((a * c).im : ℂ)) * (starRingEnd ℂ) z -
        (-2 * Complex.I * ((a * c).im : ℂ)) * z =
        ((-4 * (a * c).im * z.im : ℝ) : ℂ) := by
      apply Complex.ext
      · simp [z]; ring
      · simp [z]
    rw [hnum]
    push_cast
    ring

public theorem pauliPartner_re_im_invariants {a c : ℂ} (hz : (starRingEnd ℂ) a + c ≠ 0) :
    (pauliPartnerA a c + pauliPartnerC a c).re = (a + c).re ∧
    (pauliPartnerA a c - pauliPartnerC a c).im = (a - c).im := by
  obtain ⟨hsum, hdiff⟩ := pauliPartner_sum_diff_identities hz
  constructor
  · have hre := congrArg Complex.re hsum
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_self] at hre
    linarith
  · have him := congrArg Complex.im hdiff
    simp only [Complex.sub_im, Complex.ofReal_im] at him
    rw [Complex.sub_im, Complex.sub_im]
    linarith

/-- Exact polynomial factorization of `|a' + c'|² - |a + c|²` for Eq. (19), revealing all four
factors of Eqs. (14)–(17). -/
public theorem pauliPartner_sum_norm_sq_sub {a c : ℂ} (hz : (starRingEnd ℂ) a + c ≠ 0) :
    ‖pauliPartnerA a c + pauliPartnerC a c‖ ^ 2 - ‖a + c‖ ^ 2 =
      -8 * (a * c).im * (a.re + c.re) * (a.im - c.im) * (‖a‖ ^ 2 - ‖c‖ ^ 2) /
        ‖(starRingEnd ℂ) a + c‖ ^ 4 := by
  set z : ℂ := (starRingEnd ℂ) a + c
  have hinv := pauliPartner_re_im_invariants hz
  obtain ⟨hsum, -⟩ := pauliPartner_sum_diff_identities hz
  have him_diff : (pauliPartnerA a c + pauliPartnerC a c).im - (a + c).im =
      -4 * (a * c).im * z.re / (‖z‖ ^ 2) := by
    have h := congrArg Complex.im hsum
    rw [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero] at h
    exact h
  have hnorm_sq : ∀ w : ℂ, ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := fun w => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hz_sq : ‖z‖ ^ 2 = (a.re + c.re) ^ 2 + (c.im - a.im) ^ 2 := by
    rw [hnorm_sq z]; simp [z]; ring
  have hz_pow4 : ‖z‖ ^ 4 = ((a.re + c.re) ^ 2 + (c.im - a.im) ^ 2) ^ 2 := by
    rw [show ‖z‖ ^ 4 = (‖z‖ ^ 2) ^ 2 by ring, hz_sq]
  have hz_re : z.re = a.re + c.re := by simp [z]
  have ha_sq : ‖a‖ ^ 2 = a.re ^ 2 + a.im ^ 2 := hnorm_sq a
  have hc_sq : ‖c‖ ^ 2 = c.re ^ 2 + c.im ^ 2 := hnorm_sq c
  have hac_im : (a * c).im = a.re * c.im + a.im * c.re := by simp
  have him_eq : (pauliPartnerA a c + pauliPartnerC a c).im =
      (a + c).im + (-4 * (a * c).im * z.re / (‖z‖ ^ 2)) := by linarith
  rw [hnorm_sq (pauliPartnerA a c + pauliPartnerC a c), hnorm_sq (a + c), hinv.1, him_eq]
  have hne : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  field_simp [hne]
  rw [hz_sq, hz_pow4, hz_re, ha_sq, hc_sq, hac_im, Complex.add_im]
  ring

private lemma spin1_norm_add_real_eq {u v : ℂ} (hsq : ‖u‖ ^ 2 = ‖v‖ ^ 2) (hre : u.re = v.re)
    (t : ℝ) : ‖u / 2 + (t : ℂ)‖ ^ 2 = ‖v / 2 + (t : ℂ)‖ ^ 2 := by
  have hnorm_sq : ∀ w : ℂ, ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := fun w => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hu := hnorm_sq u
  have hv := hnorm_sq v
  rw [hnorm_sq, hnorm_sq]
  simp only [Complex.add_re, Complex.add_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
    Complex.ofReal_re, Complex.ofReal_im, add_zero]
  rw [hre] at hu ⊢
  nlinarith

private lemma spin1_norm_sub_real_eq {u v : ℂ} (hsq : ‖u‖ ^ 2 = ‖v‖ ^ 2) (hre : u.re = v.re)
    (t : ℝ) : ‖u / 2 - (t : ℂ)‖ ^ 2 = ‖v / 2 - (t : ℂ)‖ ^ 2 := by
  simpa [sub_eq_add_neg] using spin1_norm_add_real_eq hsq hre (-t)

private lemma spin1_norm_add_imag_eq {u v : ℂ} (hsq : ‖u‖ ^ 2 = ‖v‖ ^ 2) (him : u.im = v.im)
    (t : ℝ) : ‖u / 2 + (t : ℂ) * Complex.I‖ ^ 2 = ‖v / 2 + (t : ℂ) * Complex.I‖ ^ 2 := by
  have hnorm_sq : ∀ w : ℂ, ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := fun w => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hu := hnorm_sq u
  have hv := hnorm_sq v
  rw [hnorm_sq, hnorm_sq]
  simp only [Complex.add_re, Complex.add_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
  rw [him] at hu ⊢
  nlinarith

private lemma spin1_norm_sub_imag_eq {u v : ℂ} (hsq : ‖u‖ ^ 2 = ‖v‖ ^ 2) (him : u.im = v.im)
    (t : ℝ) : ‖u / 2 - (t : ℂ) * Complex.I‖ ^ 2 = ‖v / 2 - (t : ℂ) * Complex.I‖ ^ 2 := by
  have h := spin1_norm_add_imag_eq hsq him (-t)
  simpa [sub_eq_add_neg, neg_mul] using h

/-- **Analytical Spin-1 Pauli-Partner Theorem (Sec. IV, Eqs. (13)–(19) of `0712.4018v1`)**:
for any state `φ = (a, b, c)` (`b ∈ ℝ`, `a* + c ≠ 0`) satisfying any of Eqs. (14)–(16)
(`Re(a) = -Re(c)`, `Im(a) = Im(c)`, or `|a| = |c|`), the partner `φ' = (a', b, c')` of Eq. (19)
generates the exact same probability distributions for all three angular momentum observables
`J_x`, `J_y`, and `J_z`. -/
public theorem spin1_pauli_partner_same_distributions {a c : ℂ} (b : ℝ)
    (hz : (starRingEnd ℂ) a + c ≠ 0)
    (hcond : a.re = -c.re ∨ a.im = c.im ∨ ‖a‖ = ‖c‖) :
    spin1JxProbs (pauliPartnerA a c) (pauliPartnerC a c) b = spin1JxProbs a c b ∧
    spin1JyProbs (pauliPartnerA a c) (pauliPartnerC a c) b = spin1JyProbs a c b ∧
    spin1JzProbs (pauliPartnerA a c) (pauliPartnerC a c) b = spin1JzProbs a c b := by
  have hnorms := pauliPartner_norm_eq hz
  have hreim := pauliPartner_re_im_invariants hz
  have hsum_sq : ‖pauliPartnerA a c + pauliPartnerC a c‖ ^ 2 = ‖a + c‖ ^ 2 := by
    have hfac := pauliPartner_sum_norm_sq_sub hz
    have hzero : (a.re + c.re) * (a.im - c.im) * (‖a‖ ^ 2 - ‖c‖ ^ 2) = 0 := by
      rcases hcond with h1 | h2 | h3
      · rw [show a.re + c.re = 0 by linarith]; ring
      · rw [show a.im - c.im = 0 by linarith]; ring
      · rw [h3, sub_self]; ring
    have hnum : -8 * (a * c).im * (a.re + c.re) * (a.im - c.im) * (‖a‖ ^ 2 - ‖c‖ ^ 2) = 0 := by
      calc -8 * (a * c).im * (a.re + c.re) * (a.im - c.im) * (‖a‖ ^ 2 - ‖c‖ ^ 2)
          = -8 * (a * c).im * ((a.re + c.re) * (a.im - c.im) * (‖a‖ ^ 2 - ‖c‖ ^ 2)) := by ring
        _ = 0 := by rw [hzero, mul_zero]
    rw [hnum, zero_div] at hfac
    linarith
  have hdiff_sq : ‖pauliPartnerA a c - pauliPartnerC a c‖ ^ 2 = ‖a - c‖ ^ 2 := by
    have hpar1 : ‖pauliPartnerA a c + pauliPartnerC a c‖ ^ 2 +
        ‖pauliPartnerA a c - pauliPartnerC a c‖ ^ 2 =
        2 * (‖pauliPartnerA a c‖ ^ 2 + ‖pauliPartnerC a c‖ ^ 2) := by
      have hp := parallelogram_law_with_norm ℂ (pauliPartnerA a c) (pauliPartnerC a c)
      nlinarith
    have hpar2 : ‖a + c‖ ^ 2 + ‖a - c‖ ^ 2 = 2 * (‖a‖ ^ 2 + ‖c‖ ^ 2) := by
      have hp := parallelogram_law_with_norm ℂ a c
      nlinarith
    rw [hnorms.1, hnorms.2] at hpar1
    linarith
  refine ⟨?_, ?_, ?_⟩
  · ext i
    fin_cases i
    · exact spin1_norm_add_real_eq hsum_sq hreim.1 (b / Real.sqrt 2)
    · dsimp [spin1JxProbs]; rw [hdiff_sq]
    · exact spin1_norm_sub_real_eq hsum_sq hreim.1 (b / Real.sqrt 2)
  · ext i
    fin_cases i
    · exact spin1_norm_sub_imag_eq hdiff_sq hreim.2 (b / Real.sqrt 2)
    · dsimp [spin1JyProbs]; rw [hsum_sq]
    · exact spin1_norm_add_imag_eq hdiff_sq hreim.2 (b / Real.sqrt 2)
  · ext i
    fin_cases i <;> simp [spin1JzProbs, hnorms.1, hnorms.2]

/-- Edge case `b = 0` on p. 10 of `0712.4018v1`: when `b = 0` and `a` is real,
`(a, 0, c*)` has the exact same `J_x, J_y, J_z` probability distributions as `(a, 0, c)`. -/
public theorem spin1_pauli_partner_b_zero (a : ℝ) (c : ℂ) :
    spin1JxProbs (a : ℂ) ((starRingEnd ℂ) c) 0 = spin1JxProbs (a : ℂ) c 0 ∧
    spin1JyProbs (a : ℂ) ((starRingEnd ℂ) c) 0 = spin1JyProbs (a : ℂ) c 0 ∧
    spin1JzProbs (a : ℂ) ((starRingEnd ℂ) c) 0 = spin1JzProbs (a : ℂ) c 0 := by
  have hsum : ‖(a : ℂ) + (starRingEnd ℂ) c‖ = ‖(a : ℂ) + c‖ := by
    have hc : (starRingEnd ℂ) ((a : ℂ) + c) = (a : ℂ) + (starRingEnd ℂ) c := by simp
    rw [← hc, Complex.norm_conj]
  have hdiff : ‖(a : ℂ) - (starRingEnd ℂ) c‖ = ‖(a : ℂ) - c‖ := by
    have hc : (starRingEnd ℂ) ((a : ℂ) - c) = (a : ℂ) - (starRingEnd ℂ) c := by simp
    rw [← hc, Complex.norm_conj]
  refine ⟨?_, ?_, ?_⟩
  · ext i
    fin_cases i <;> simp [spin1JxProbs, hsum, hdiff]
  · ext i
    fin_cases i <;> simp [spin1JyProbs, hsum, hdiff]
  · ext i
    fin_cases i <;> simp [spin1JzProbs]

/-- Edge case `a* + c = 0` on p. 10 of `0712.4018v1`: when `c = -a*`, the partner
`a' = -a, c' = -a'* = a*` ALWAYS generates the exact same `J_x, J_y, J_z` distributions. -/
public theorem spin1_pauli_partner_zero_denom_neg (a : ℂ) (b : ℝ) :
    spin1JxProbs (-a) (-(starRingEnd ℂ) (-a)) b = spin1JxProbs a (-(starRingEnd ℂ) a) b ∧
    spin1JyProbs (-a) (-(starRingEnd ℂ) (-a)) b = spin1JyProbs a (-(starRingEnd ℂ) a) b ∧
    spin1JzProbs (-a) (-(starRingEnd ℂ) (-a)) b = spin1JzProbs a (-(starRingEnd ℂ) a) b := by
  have hnorm_sq : ∀ w : ℂ, ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := fun w => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hre : (-a + -(starRingEnd ℂ) (-a)).re = (a + -(starRingEnd ℂ) a).re := by simp
  have him : (-a - -(starRingEnd ℂ) (-a)).im = (a - -(starRingEnd ℂ) a).im := by simp
  have hsum : ‖-a + -(starRingEnd ℂ) (-a)‖ ^ 2 = ‖a + -(starRingEnd ℂ) a‖ ^ 2 := by
    rw [hnorm_sq, hnorm_sq]; simp; ring
  have hdiff : ‖-a - -(starRingEnd ℂ) (-a)‖ ^ 2 = ‖a - -(starRingEnd ℂ) a‖ ^ 2 := by
    rw [hnorm_sq, hnorm_sq]; simp; ring
  refine ⟨?_, ?_, ?_⟩
  · ext i
    fin_cases i
    · exact spin1_norm_add_real_eq hsum hre (b / Real.sqrt 2)
    · dsimp [spin1JxProbs]; rw [hdiff]
    · exact spin1_norm_sub_real_eq hsum hre (b / Real.sqrt 2)
  · ext i
    fin_cases i
    · exact spin1_norm_sub_imag_eq hdiff him (b / Real.sqrt 2)
    · dsimp [spin1JyProbs]; rw [hsum]
    · exact spin1_norm_add_imag_eq hdiff him (b / Real.sqrt 2)
  · ext i
    fin_cases i <;> simp [spin1JzProbs]

/-- **Erratum characterization for `a* + c = 0` on p. 10 of `0712.4018v1`**:
the additional claimed choices `a' = ± i a*` (with `c' = -a'*`) swap `|a + c|² = 4 (Im a)²`
and `|a - c|² = 4 (Re a)²`, so they yield the same `J_x, J_y, J_z` distributions if and only if
`(Re a)² = (Im a)²`. In particular, for `a = 1, b = 0, c = -1`, `a' = i` fails to match
`P(J_x = 0)` and `P(J_y = 0)`. -/
public theorem spin1_pauli_partner_zero_denom_imag_iff (a : ℂ) (b : ℝ) (s : ℝ)
    (hs : s = 1 ∨ s = -1) :
    let a' : ℂ := (s : ℂ) * Complex.I * (starRingEnd ℂ) a
    (spin1JxProbs a' (-(starRingEnd ℂ) a') b = spin1JxProbs a (-(starRingEnd ℂ) a) b ∧
     spin1JyProbs a' (-(starRingEnd ℂ) a') b = spin1JyProbs a (-(starRingEnd ℂ) a) b ∧
     spin1JzProbs a' (-(starRingEnd ℂ) a') b = spin1JzProbs a (-(starRingEnd ℂ) a) b) ↔
      a.re ^ 2 = a.im ^ 2 := by
  intro a'
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hnorm_sq : ∀ w : ℂ, ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := fun w => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hsum_a : ‖a + -(starRingEnd ℂ) a‖ ^ 2 = 4 * a.im ^ 2 := by
    rw [hnorm_sq]; simp; ring
  have hdiff_a : ‖a - -(starRingEnd ℂ) a‖ ^ 2 = 4 * a.re ^ 2 := by
    rw [hnorm_sq]; simp; ring
  have hsum_a' : ‖a' + -(starRingEnd ℂ) a'‖ ^ 2 = 4 * a.re ^ 2 := by
    rw [hnorm_sq]; simp [a']; nlinarith [hs2]
  have hdiff_a' : ‖a' - -(starRingEnd ℂ) a'‖ ^ 2 = 4 * a.im ^ 2 := by
    rw [hnorm_sq]; simp [a']; nlinarith [hs2]
  constructor
  · rintro ⟨hx, -, -⟩
    have h1 := congrFun hx 1
    dsimp [spin1JxProbs] at h1
    rw [hdiff_a', hdiff_a] at h1
    linarith
  · intro heq
    have hsum : ‖a' + -(starRingEnd ℂ) a'‖ ^ 2 = ‖a + -(starRingEnd ℂ) a‖ ^ 2 := by
      rw [hsum_a', hsum_a, heq]
    have hdiff : ‖a' - -(starRingEnd ℂ) a'‖ ^ 2 = ‖a - -(starRingEnd ℂ) a‖ ^ 2 := by
      rw [hdiff_a', hdiff_a, heq]
    have hre : (a' + -(starRingEnd ℂ) a').re = (a + -(starRingEnd ℂ) a).re := by simp
    have him : (a' - -(starRingEnd ℂ) a').im = (a - -(starRingEnd ℂ) a).im := by simp
    have hnorm_a' : ‖a'‖ = ‖a‖ := by
      dsimp only [a']
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
        Complex.norm_conj]
      have habs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
      rw [habs]; ring
    refine ⟨?_, ?_, ?_⟩
    · ext i
      fin_cases i
      · exact spin1_norm_add_real_eq hsum hre (b / Real.sqrt 2)
      · dsimp [spin1JxProbs]; rw [hdiff]
      · exact spin1_norm_sub_real_eq hsum hre (b / Real.sqrt 2)
    · ext i
      fin_cases i
      · exact spin1_norm_sub_imag_eq hdiff him (b / Real.sqrt 2)
      · dsimp [spin1JyProbs]; rw [hsum]
      · exact spin1_norm_add_imag_eq hdiff him (b / Real.sqrt 2)
    · ext i
      fin_cases i <;> simp [spin1JzProbs, hnorm_a']

end SpinOnePauliPartners

end QatlibQuantumMeasurement.Papers.IterState07

end