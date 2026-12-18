module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.FerrieKueng15


/-- Every entry of a nonnegative real vector summing to one is at most one.
This is the elementary bound used to compare `p i ^ 2` with `p i`. -/
theorem le_one_of_sum_eq_one {d : ℕ} (p : Fin d → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) (i : Fin d) : p i ≤ 1 := by
  have h := Finset.single_le_sum (s := Finset.univ) (f := p) (fun j _ => hp j)
    (Finset.mem_univ i)
  rwa [hsum] at h

/-- Equation (63): a nonnegative real vector summing to one has squared sum at
most one.  In the notation of (61)--(62) this is the coordinate form of the
inclusion of the standard simplex in the ellipsoid relaxation. -/
theorem sum_sq_le_one {d : ℕ} (p : Fin d → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) : ∑ i, (p i) ^ 2 ≤ 1 := by
  calc
    ∑ i, (p i) ^ 2 ≤ ∑ i, p i := by
      refine Finset.sum_le_sum (fun i _ => ?_)
      have h1 := le_one_of_sum_eq_one p hp hsum i
      have h2 : 0 ≤ p i * (1 - p i) := mul_nonneg (hp i) (sub_nonneg.mpr h1)
      nlinarith
    _ = 1 := hsum

/-- Exact converse of (63) in dimension two: if two reals sum to one and their
squared sum is at most one, then both are nonnegative.  Consequently, for
`d = 2` the ellipsoid relaxation (62) contains no points outside the simplex
(61); the inclusion is an equality there. -/
theorem converse_two (a b : ℝ) (hsum : a + b = 1) (hsq : a ^ 2 + b ^ 2 ≤ 1) :
    0 ≤ a ∧ 0 ≤ b := by
  have hsq' : (a + b) ^ 2 = a ^ 2 + 2 * (a * b) + b ^ 2 := by ring
  have hone : (a + b) ^ 2 = 1 := by rw [hsum]; norm_num
  have hprod : 0 ≤ a * b := by nlinarith
  have hpos : 0 < a + b := by linarith
  rcases mul_nonneg_iff.mp hprod with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact ⟨ha, hb⟩
  · exfalso
    linarith

/-- The `d = 2` converse in vector form, matching the notation of (61)--(63):
a vector summing to one with squared sum at most one is a probability vector. -/
theorem converse_two_fin (p : Fin 2 → ℝ) (hsum : ∑ i, p i = 1)
    (hsq : ∑ i, (p i) ^ 2 ≤ 1) : ∀ i, 0 ≤ p i := by
  rw [Fin.sum_univ_two] at hsum hsq
  have h := converse_two (p 0) (p 1) hsum hsq
  intro i
  fin_cases i
  · exact h.1
  · exact h.2

/-! ## Average-Fidelity Upper Bounds, Tightness, and Minimum-Volume Ellipsoid (c002) -/

/-- The analytical super-fidelity upper bound of Theorem 3 (Eq. (14)):
`(1 / d) * (1 + √(d - 1) * √(d * (p_ρ² + purity_mean) - 1))`. -/
noncomputable def thm3UpperBound (d : ℕ) (pρ purityMean : ℝ) : ℝ :=
  (d : ℝ)⁻¹ * (1 + Real.sqrt ((d : ℝ) - 1) * Real.sqrt ((d : ℝ) * (pρ ^ 2 + purityMean) - 1))

/-- The critical vector `s^♯` of Eq. (13) / Eq. (28) achieving the Theorem 3 bound:
`s^♯_i = 1/d + √((d - 1) / (d (p_ρ² + ∑ r̂_j²) - 1)) * (r̂_i - 1/d)`. -/
noncomputable def criticalVector {d : ℕ} (rhat : Fin d → ℝ) (pρ : ℝ) (i : Fin d) : ℝ :=
  (d : ℝ)⁻¹ +
    Real.sqrt (((d : ℝ) - 1) / ((d : ℝ) * (pρ ^ 2 + ∑ j, (rhat j) ^ 2) - 1)) *
      (rhat i - (d : ℝ)⁻¹)

/-- Helper: Cauchy–Schwarz on `Fin d → ℝ`:
`(∑ i, u i * v i)² ≤ (∑ i, (u i)²) * (∑ i, (v i)²)`. -/
private lemma fin_cauchy_schwarz {d : ℕ} (u v : Fin d → ℝ) :
    (∑ i, u i * v i) ^ 2 ≤ (∑ i, (u i) ^ 2) * (∑ i, (v i) ^ 2) := by
  by_cases hv : ∑ i, (v i) ^ 2 = 0
  · have hv0 : ∀ i, v i = 0 := fun i => by
      have hle : (v i) ^ 2 ≤ ∑ j, (v j) ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp (le_antisymm (hv ▸ hle) (sq_nonneg _))
    simp [hv0]
  · have hv_pos : 0 < ∑ i, (v i) ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun j _ => sq_nonneg _) (Ne.symm hv)
    set t : ℝ := (∑ i, u i * v i) / (∑ i, (v i) ^ 2)
    have hnn : 0 ≤ ∑ i, (u i - t * v i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hexp : ∑ i, (u i - t * v i) ^ 2 =
        (∑ i, (u i) ^ 2) - 2 * t * (∑ i, u i * v i) + t ^ 2 * (∑ i, (v i) ^ 2) := by
      have h1 : ∀ i, (u i - t * v i) ^ 2 = (u i) ^ 2 - 2 * t * (u i * v i) + t ^ 2 * (v i) ^ 2 :=
        fun i => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hexp] at hnn
    have hval : (∑ i, (u i) ^ 2) - 2 * t * (∑ i, u i * v i) + t ^ 2 * (∑ i, (v i) ^ 2) =
        ((∑ i, (u i) ^ 2) * (∑ i, (v i) ^ 2) - (∑ i, u i * v i) ^ 2) / (∑ i, (v i) ^ 2) := by
      dsimp [t]; field_simp [hv_pos.ne']; ring
    rw [hval, div_nonneg_iff] at hnn
    rcases hnn with ⟨h1, _⟩ | ⟨_, h2⟩
    · linarith
    · linarith

/-- Helper: centered squared-norm identity on the hyperplane `∑ x_i = 1`:
`∑ (x_i - 1/d)² = ∑ x_i² - 1/d` for `d ≥ 1`. -/
private lemma sum_centered_sq {d : ℕ} (hd : 0 < d) (x : Fin d → ℝ) (hx : ∑ i, x i = 1) :
    ∑ i, (x i - (d : ℝ)⁻¹) ^ 2 = (∑ i, (x i) ^ 2) - (d : ℝ)⁻¹ := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have h1 : ∀ i : Fin d, (x i - (d : ℝ)⁻¹) ^ 2 =
      (x i) ^ 2 - 2 * (d : ℝ)⁻¹ * x i + ((d : ℝ)⁻¹) ^ 2 := fun i => by ring
  simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hx,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hd0]
  ring

/-- Helper: centered inner-product identity on `∑ x_i = ∑ y_i = 1`:
`∑ (x_i - 1/d)(y_i - 1/d) = ∑ x_i y_i - 1/d` for `d ≥ 1`. -/
private lemma sum_centered_mul {d : ℕ} (hd : 0 < d) (x y : Fin d → ℝ)
    (hx : ∑ i, x i = 1) (hy : ∑ i, y i = 1) :
    ∑ i, (x i - (d : ℝ)⁻¹) * (y i - (d : ℝ)⁻¹) = (∑ i, x i * y i) - (d : ℝ)⁻¹ := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have h1 : ∀ i : Fin d, (x i - (d : ℝ)⁻¹) * (y i - (d : ℝ)⁻¹) =
      x i * y i - (d : ℝ)⁻¹ * x i - (d : ℝ)⁻¹ * y i + ((d : ℝ)⁻¹) ^ 2 := fun i => by ring
  simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hx, hy,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hd0]
  ring

/-- **Claim c002a (Theorem 1 pure-state optimality, Theorem 3 Eq. (14) analytical
super-fidelity upper bound + exact attainment at `s^♯`, and Corollary 1 single-qubit
reduction Eq. (46))**:
1. Theorem 1: for any probability vector `s` (`s_i ≥ 0, ∑ s_i = 1`) and `r_i ≤ r_max`,
   `∑ r_i s_i ≤ r_max`, achieved at any basis vector attaining `r_max`.
2. Theorem 3 (Eq. (14)): for EVERY `d ≥ 2`, `p_ρ ≥ 0`, mean eigenvalues `r̂` (`∑ r̂_i = 1`),
   and EVERY `s ∈ E_{Δ_{d-1}}` (`∑ s_i = 1, ∑ s_i² ≤ 1`),
   `∑ r̂_i s_i + p_ρ √(1 - ∑ s_i²) ≤ thm3UpperBound d p_ρ (∑ r̂_i²)`.
3. Attainment (Eqs. (13), (28), (33), (34)): whenever `p_ρ > 0`, the critical vector `s^♯`
   satisfies `∑ s^♯_i = 1`, `∑ (s^♯_i)² < 1`, and attains `thm3UpperBound d p_ρ (∑ r̂_i²)`
   with exact equality.
4. Corollary 1 (`d = 2` reduction Eq. (46)): `thm3UpperBound 2 p_ρ purity = ½ (1 + √(2 (p_ρ² + purity) - 1))`. -/
theorem theorem1_pure_and_theorem3_superfidelity_bound :
    (∀ {d : ℕ} (r s : Fin d → ℝ) (rmax : ℝ),
      (∀ i, 0 ≤ s i) → ∑ i, s i = 1 → (∀ i, r i ≤ rmax) → ∑ i, r i * s i ≤ rmax) ∧
    (∀ {d : ℕ} (rhat s : Fin d → ℝ) (pρ : ℝ),
      2 ≤ d → 0 ≤ pρ → ∑ i, rhat i = 1 → ∑ i, s i = 1 → ∑ i, (s i) ^ 2 ≤ 1 →
      ∑ i, rhat i * s i + pρ * Real.sqrt (1 - ∑ i, (s i) ^ 2) ≤
        thm3UpperBound d pρ (∑ i, (rhat i) ^ 2)) ∧
    (∀ {d : ℕ} (rhat : Fin d → ℝ) (pρ : ℝ),
      2 ≤ d → 0 < pρ → ∑ i, rhat i = 1 →
      let s := criticalVector rhat pρ
      ∑ i, s i = 1 ∧ ∑ i, (s i) ^ 2 < 1 ∧
      ∑ i, rhat i * s i + pρ * Real.sqrt (1 - ∑ i, (s i) ^ 2) =
        thm3UpperBound d pρ (∑ i, (rhat i) ^ 2)) ∧
    (∀ pρ purity : ℝ,
      thm3UpperBound 2 pρ purity = (1 / 2 : ℝ) * (1 + Real.sqrt (2 * (pρ ^ 2 + purity) - 1))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d r s rmax hs hsum hle
    calc ∑ i, r i * s i ≤ ∑ i, rmax * s i :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hle i) (hs i)
      _ = rmax * ∑ i, s i := (Finset.mul_sum _ _ _).symm
      _ = rmax := by rw [hsum, mul_one]
  · intro d rhat s pρ hd hp hr hs hss
    have hd_pos : 0 < d := by omega
    have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hdR_pos : (0 : ℝ) < (d : ℝ) := by linarith
    have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
    set u : Fin d → ℝ := fun i => s i - (d : ℝ)⁻¹
    set v : Fin d → ℝ := fun i => rhat i - (d : ℝ)⁻¹
    have hu2 : ∑ i, (u i) ^ 2 = (∑ i, (s i) ^ 2) - (d : ℝ)⁻¹ := sum_centered_sq hd_pos s hs
    have hv2 : ∑ i, (v i) ^ 2 = (∑ i, (rhat i) ^ 2) - (d : ℝ)⁻¹ := sum_centered_sq hd_pos rhat hr
    have huv : ∑ i, v i * u i = (∑ i, rhat i * s i) - (d : ℝ)⁻¹ := sum_centered_mul hd_pos rhat s hr hs
    have hu2_nn : 0 ≤ ∑ i, (u i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hv2_nn : 0 ≤ ∑ i, (v i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have h1ms_nn : 0 ≤ 1 - ∑ i, (s i) ^ 2 := by linarith
    have hcs1 : ∑ i, v i * u i ≤ Real.sqrt (∑ i, (v i) ^ 2) * Real.sqrt (∑ i, (u i) ^ 2) := by
      have hsq := fin_cauchy_schwarz v u
      calc ∑ i, v i * u i ≤ Real.sqrt ((∑ i, v i * u i) ^ 2) := Real.le_sqrt_of_sq_le le_rfl
        _ ≤ Real.sqrt ((∑ i, (v i) ^ 2) * (∑ i, (u i) ^ 2)) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt (∑ i, (v i) ^ 2) * Real.sqrt (∑ i, (u i) ^ 2) := Real.sqrt_mul hv2_nn _
    have hcs2 : Real.sqrt (∑ i, (v i) ^ 2) * Real.sqrt (∑ i, (u i) ^ 2) +
          pρ * Real.sqrt (1 - ∑ i, (s i) ^ 2) ≤
        Real.sqrt ((∑ i, (v i) ^ 2) + pρ ^ 2) *
          Real.sqrt ((∑ i, (u i) ^ 2) + (1 - ∑ i, (s i) ^ 2)) := by
      set a := Real.sqrt (∑ i, (v i) ^ 2)
      set b := Real.sqrt (∑ i, (u i) ^ 2)
      set c := Real.sqrt (1 - ∑ i, (s i) ^ 2)
      have ha : a ^ 2 = ∑ i, (v i) ^ 2 := Real.sq_sqrt hv2_nn
      have hb : b ^ 2 = ∑ i, (u i) ^ 2 := Real.sq_sqrt hu2_nn
      have hc : c ^ 2 = 1 - ∑ i, (s i) ^ 2 := Real.sq_sqrt h1ms_nn
      have h2d : (a * b + pρ * c) ^ 2 ≤ (a ^ 2 + pρ ^ 2) * (b ^ 2 + c ^ 2) := by
        nlinarith [sq_nonneg (a * c - pρ * b)]
      rw [ha, hb, hc] at h2d
      calc a * b + pρ * c ≤ Real.sqrt ((a * b + pρ * c) ^ 2) := Real.le_sqrt_of_sq_le le_rfl
        _ ≤ Real.sqrt (((∑ i, (v i) ^ 2) + pρ ^ 2) * ((∑ i, (u i) ^ 2) + (1 - ∑ i, (s i) ^ 2))) :=
          Real.sqrt_le_sqrt h2d
        _ = Real.sqrt ((∑ i, (v i) ^ 2) + pρ ^ 2) *
            Real.sqrt ((∑ i, (u i) ^ 2) + (1 - ∑ i, (s i) ^ 2)) :=
          Real.sqrt_mul (by positivity) _
    have hrhs_eq : (d : ℝ)⁻¹ + Real.sqrt ((∑ i, (v i) ^ 2) + pρ ^ 2) *
          Real.sqrt ((∑ i, (u i) ^ 2) + (1 - ∑ i, (s i) ^ 2)) =
        thm3UpperBound d pρ (∑ i, (rhat i) ^ 2) := by
      unfold thm3UpperBound
      have hsum_u : (∑ i, (u i) ^ 2) + (1 - ∑ i, (s i) ^ 2) = ((d : ℝ) - 1) / (d : ℝ) := by
        rw [hu2]; field_simp [hdR_pos.ne']; ring
      have hsum_v : (∑ i, (v i) ^ 2) + pρ ^ 2 =
          ((d : ℝ) * (pρ ^ 2 + ∑ i, (rhat i) ^ 2) - 1) / (d : ℝ) := by
        rw [hv2]; field_simp [hdR_pos.ne']; ring
      have hnum_nn : 0 ≤ (d : ℝ) * (pρ ^ 2 + ∑ i, (rhat i) ^ 2) - 1 := by
        have hdiv_nn : 0 ≤ ((d : ℝ) * (pρ ^ 2 + ∑ i, (rhat i) ^ 2) - 1) / (d : ℝ) := by
          rw [← hsum_v]; positivity
        have := mul_nonneg hdiv_nn hdR_pos.le
        rwa [div_mul_cancel₀ _ hdR_pos.ne'] at this
      rw [hsum_u, hsum_v,
        Real.sqrt_div hnum_nn,
        Real.sqrt_div (by linarith)]
      have hsqd : (Real.sqrt (d : ℝ)) ^ 2 = (d : ℝ) := Real.sq_sqrt hdR_pos.le
      have hrt_ne : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hdR_pos).ne'
      field_simp [hdR_pos.ne', hrt_ne]
      rw [hsqd]
      ring
    linarith
  · intro d rhat pρ hd hp hr
    dsimp only
    have hd_pos : 0 < d := by omega
    have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hdR_pos : (0 : ℝ) < (d : ℝ) := by linarith
    have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
    set v : Fin d → ℝ := fun i => rhat i - (d : ℝ)⁻¹
    have hv2 : ∑ i, (v i) ^ 2 = (∑ i, (rhat i) ^ 2) - (d : ℝ)⁻¹ := sum_centered_sq hd_pos rhat hr
    have hv2_nn : 0 ≤ ∑ i, (v i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    set D : ℝ := (d : ℝ) * (pρ ^ 2 + ∑ i, (rhat i) ^ 2) - 1
    have hD_eq : D = (d : ℝ) * (pρ ^ 2 + ∑ i, (v i) ^ 2) := by
      dsimp [D]; rw [hv2]; field_simp [hdR_pos.ne']; ring
    have hD_pos : 0 < D := by rw [hD_eq]; positivity
    have hd1 : 0 < (d : ℝ) - 1 := by linarith
    set c : ℝ := Real.sqrt (((d : ℝ) - 1) / D)
    have hc_nn : 0 ≤ c := Real.sqrt_nonneg _
    have hc_sq : c ^ 2 = ((d : ℝ) - 1) / D := Real.sq_sqrt (by positivity)
    have hsum_v0 : ∑ i, v i = 0 := by
      dsimp [v]
      rw [Finset.sum_sub_distrib, hr, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_inv_cancel₀ hdR_pos.ne', sub_self]
    have hsum_s : ∑ i, criticalVector rhat pρ i = 1 := by
      unfold criticalVector
      have : ∑ i : Fin d, ((d : ℝ)⁻¹ + c * v i) =
          (∑ _i : Fin d, (d : ℝ)⁻¹) + c * ∑ i : Fin d, v i := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      change ∑ i : Fin d, ((d : ℝ)⁻¹ + c * v i) = 1
      rw [this, hsum_v0, mul_zero, add_zero, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hdR_pos.ne']
    have hss_eq : ∑ i, (criticalVector rhat pρ i) ^ 2 =
        1 - (d : ℝ) * ((d : ℝ) - 1) * pρ ^ 2 / ((d : ℝ) * D) := by
      have hcent := sum_centered_sq hd_pos (criticalVector rhat pρ) hsum_s
      have hsc : ∀ i, criticalVector rhat pρ i - (d : ℝ)⁻¹ = c * v i := fun i => by
        unfold criticalVector; dsimp [c, D, v]; ring
      simp_rw [hsc, mul_pow, ← Finset.mul_sum] at hcent
      rw [hc_sq] at hcent
      have hsum_v2 : ∑ i, (v i) ^ 2 = D / (d : ℝ) - pρ ^ 2 := by
        rw [hD_eq]; field_simp [hdR_pos.ne']; ring
      rw [hsum_v2] at hcent
      have halg : (∑ i, (criticalVector rhat pρ i) ^ 2) - (d : ℝ)⁻¹ =
          ((d : ℝ) - 1) / D * (D / (d : ℝ) - pρ ^ 2) := hcent.symm
      field_simp [hdR_pos.ne', hD_pos.ne'] at halg ⊢
      nlinarith [hdR_pos]
    have h1ms : 1 - ∑ i, (criticalVector rhat pρ i) ^ 2 =
        (((d : ℝ) - 1) / D) * pρ ^ 2 := by
      rw [hss_eq]; field_simp [hdR_pos.ne', hD_pos.ne']; ring
    have hss_lt1 : ∑ i, (criticalVector rhat pρ i) ^ 2 < 1 := by
      have hpos : 0 < (((d : ℝ) - 1) / D) * pρ ^ 2 := by positivity
      linarith
    refine ⟨hsum_s, hss_lt1, ?_⟩
    have hdot := sum_centered_mul hd_pos rhat (criticalVector rhat pρ) hr hsum_s
    have hsc : ∀ i, criticalVector rhat pρ i - (d : ℝ)⁻¹ = c * v i := fun i => by
      unfold criticalVector; dsimp [c, D, v]; ring
    have hdot' : ∑ i, rhat i * criticalVector rhat pρ i = (d : ℝ)⁻¹ + c * ∑ i, (v i) ^ 2 := by
      have h1 : ∑ i, (rhat i - (d : ℝ)⁻¹) * (criticalVector rhat pρ i - (d : ℝ)⁻¹) =
          c * ∑ i, (v i) ^ 2 := by
        simp_rw [hsc]
        have : ∀ i, (rhat i - (d : ℝ)⁻¹) * (c * v i) = c * (v i) ^ 2 := fun i => by
          dsimp [v]; ring
        simp_rw [this, ← Finset.mul_sum]
      linarith
    rw [hdot', h1ms, Real.sqrt_mul (by positivity), Real.sqrt_sq hp.le]
    have hc_eq : Real.sqrt (((d : ℝ) - 1) / D) = c := rfl
    rw [hc_eq]
    have hcomb : c * ∑ i, (v i) ^ 2 + pρ * (c * pρ) = c * (pρ ^ 2 + ∑ i, (v i) ^ 2) := by ring
    rw [add_assoc, hcomb]
    have hsum_eq : pρ ^ 2 + ∑ i, (v i) ^ 2 = D / (d : ℝ) := by
      rw [hD_eq]; field_simp [hdR_pos.ne']
    rw [hsum_eq]
    unfold thm3UpperBound
    change (d : ℝ)⁻¹ + Real.sqrt (((d : ℝ) - 1) / D) * (D / (d : ℝ)) =
      (d : ℝ)⁻¹ * (1 + Real.sqrt ((d : ℝ) - 1) * Real.sqrt D)
    rw [Real.sqrt_div (by linarith)]
    have hsqD : Real.sqrt D * Real.sqrt D = D := Real.mul_self_sqrt hD_pos.le
    have hrtD : Real.sqrt D ≠ 0 := (Real.sqrt_pos.mpr hD_pos).ne'
    field_simp [hdR_pos.ne', hrtD]
    calc Real.sqrt D + Real.sqrt ((d : ℝ) - 1) * D
        = Real.sqrt D + Real.sqrt ((d : ℝ) - 1) * (Real.sqrt D * Real.sqrt D) := by rw [hsqD]
      _ = Real.sqrt D * (1 + Real.sqrt ((d : ℝ) - 1) * Real.sqrt D) := by ring
  · intro pρ purity
    unfold thm3UpperBound
    norm_num

/-- **Claim c002b (Theorem 4 Fuchs–van de Graaf variance bound, repaired Corollary 2 strict
majorization, and Propositions 1–2 minimum-volume covering ellipsoid / John decomposition)**:
1. Theorem 4 (Eqs. (51)–(54)): mean squared Frobenius error decomposes as
   `E_pur - 2 ⟨ρ̂, σ⟩ + ‖σ‖₂² = (E_pur - ‖ρ̂‖₂²) + ‖σ - ρ̂‖₂² ≥ E_pur - ‖ρ̂‖₂²`, with equality iff `σ = ρ̂`.
2. Repaired Corollary 2: for EVERY `d ≥ 2` and EVERY `s_ρ` with `0 < s_ρ ≤ (d - 1)/d`,
   `1/d + (√(d - 1)/d) √(d - 1 - d s_ρ) < 1/d + ((d - 1)/d) √(1 - s_ρ) ≤ 1 - ((d - 1)/(2 d)) s_ρ ≤ 1 - (1/4) s_ρ`.
3. Propositions 1–2 (Sec. D): centered at `c = (1/d) 1 ∈ H_{1,1}`, `E_{Δ_{d-1}}` is the exact
   `(d - 1)`-ball `{s ∈ H_{1,1} : ∑ (s_i - 1/d)² ≤ (d - 1)/d}`, every standard basis vertex `e_k`
   lies on its boundary (`∑ (e_k - c)_i² = (d - 1)/d`), `∑_k (e_k - c) = 0` (Eq. (65)), and
   John's isotropic identity `∑_k (e_k - c)_i (e_k - c)_j = δ_{ij} - 1/d` holds identically. -/
theorem theorem4_fvdg_repaired_cor2_and_loewner_john_ellipsoid :
    (∀ {d : ℕ} (rhat s : Fin d → ℝ) (Epur : ℝ),
      Epur - 2 * (∑ i, rhat i * s i) + ∑ i, (s i) ^ 2 =
        (Epur - ∑ i, (rhat i) ^ 2) + ∑ i, (s i - rhat i) ^ 2 ∧
      Epur - ∑ i, (rhat i) ^ 2 ≤ Epur - 2 * (∑ i, rhat i * s i) + ∑ i, (s i) ^ 2) ∧
    (∀ (d : ℕ) (sρ : ℝ), 2 ≤ d → 0 < sρ → sρ ≤ ((d : ℝ) - 1) / (d : ℝ) →
      let lhs := (d : ℝ)⁻¹ + Real.sqrt ((d : ℝ) - 1) / (d : ℝ) *
        Real.sqrt ((d : ℝ) - 1 - (d : ℝ) * sρ)
      let mid := (d : ℝ)⁻¹ + ((d : ℝ) - 1) / (d : ℝ) * Real.sqrt (1 - sρ)
      let lin := 1 - ((d : ℝ) - 1) / (2 * (d : ℝ)) * sρ
      lhs < mid ∧ mid ≤ lin ∧ lin ≤ 1 - (1 / 4 : ℝ) * sρ) ∧
    (∀ (d : ℕ), 0 < d →
      (∑ _i : Fin d, (d : ℝ)⁻¹ = 1) ∧
      (∀ s : Fin d → ℝ, ∑ i, s i = 1 →
        (∑ i, (s i) ^ 2 ≤ 1 ↔ ∑ i, (s i - (d : ℝ)⁻¹) ^ 2 ≤ ((d : ℝ) - 1) / (d : ℝ))) ∧
      (∀ k : Fin d, ∑ i : Fin d, ((if i = k then (1 : ℝ) else 0) - (d : ℝ)⁻¹) ^ 2 =
        ((d : ℝ) - 1) / (d : ℝ)) ∧
      (∀ i : Fin d, ∑ k : Fin d, ((if i = k then (1 : ℝ) else 0) - (d : ℝ)⁻¹) = 0) ∧
      (∀ i j : Fin d,
        ∑ k : Fin d, ((if i = k then (1 : ℝ) else 0) - (d : ℝ)⁻¹) *
          ((if j = k then (1 : ℝ) else 0) - (d : ℝ)⁻¹) =
        (if i = j then (1 : ℝ) else 0) - (d : ℝ)⁻¹)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro d rhat s Epur
    have hid : Epur - 2 * (∑ i, rhat i * s i) + ∑ i, (s i) ^ 2 =
        (Epur - ∑ i, (rhat i) ^ 2) + ∑ i, (s i - rhat i) ^ 2 := by
      have h1 : ∀ i : Fin d, (s i - rhat i) ^ 2 =
          (s i) ^ 2 - 2 * (rhat i * s i) + (rhat i) ^ 2 := fun i => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      ring
    exact ⟨hid, by linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (s i - rhat i)]⟩
  · intro d sρ hd hs0 hs1
    dsimp only
    have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hdR_pos : (0 : ℝ) < (d : ℝ) := by linarith
    have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
    have hs_lt1 : sρ < 1 := by
      have : ((d : ℝ) - 1) / (d : ℝ) < 1 := by
        rw [div_lt_one hdR_pos]; linarith
      linarith
    have hrad_nn : 0 ≤ (d : ℝ) - 1 - (d : ℝ) * sρ := by
      have : (d : ℝ) * sρ ≤ (d : ℝ) - 1 := by
        rwa [le_div_iff₀ hdR_pos, mul_comm] at hs1
      linarith
    refine ⟨?_, ?_, ?_⟩
    · have hlt : Real.sqrt ((d : ℝ) - 1 - (d : ℝ) * sρ) <
          Real.sqrt (((d : ℝ) - 1) * (1 - sρ)) := by
        apply Real.sqrt_lt_sqrt hrad_nn
        nlinarith
      have hmul : Real.sqrt ((d : ℝ) - 1) / (d : ℝ) * Real.sqrt ((d : ℝ) - 1 - (d : ℝ) * sρ) <
          Real.sqrt ((d : ℝ) - 1) / (d : ℝ) * Real.sqrt (((d : ℝ) - 1) * (1 - sρ)) :=
        mul_lt_mul_of_pos_left hlt (by positivity)
      have hsimp : Real.sqrt ((d : ℝ) - 1) / (d : ℝ) * Real.sqrt (((d : ℝ) - 1) * (1 - sρ)) =
          ((d : ℝ) - 1) / (d : ℝ) * Real.sqrt (1 - sρ) := by
        rw [Real.sqrt_mul (by linarith)]
        have hsq : Real.sqrt ((d : ℝ) - 1) * Real.sqrt ((d : ℝ) - 1) = (d : ℝ) - 1 :=
          Real.mul_self_sqrt (by linarith)
        calc Real.sqrt ((d : ℝ) - 1) / (d : ℝ) * (Real.sqrt ((d : ℝ) - 1) * Real.sqrt (1 - sρ))
            = (Real.sqrt ((d : ℝ) - 1) * Real.sqrt ((d : ℝ) - 1)) / (d : ℝ) * Real.sqrt (1 - sρ) := by
                ring
          _ = ((d : ℝ) - 1) / (d : ℝ) * Real.sqrt (1 - sρ) := by rw [hsq]
      linarith
    · have hrt_le : Real.sqrt (1 - sρ) ≤ 1 - sρ / 2 := by
        have hsq : (Real.sqrt (1 - sρ)) ^ 2 ≤ (1 - sρ / 2) ^ 2 := by
          rw [Real.sq_sqrt (by linarith)]
          nlinarith [sq_nonneg sρ]
        have hnn : 0 ≤ 1 - sρ / 2 := by linarith
        nlinarith [sq_nonneg (1 - sρ / 2 - Real.sqrt (1 - sρ)), Real.sqrt_nonneg (1 - sρ)]
      have hmul : ((d : ℝ) - 1) / (d : ℝ) * Real.sqrt (1 - sρ) ≤
          ((d : ℝ) - 1) / (d : ℝ) * (1 - sρ / 2) :=
        mul_le_mul_of_nonneg_left hrt_le (by positivity)
      have heq : (d : ℝ)⁻¹ + ((d : ℝ) - 1) / (d : ℝ) * (1 - sρ / 2) =
          1 - ((d : ℝ) - 1) / (2 * (d : ℝ)) * sρ := by
        field_simp [hdR_pos.ne']; ring
      linarith
    · have hcoeff : (1 / 4 : ℝ) ≤ ((d : ℝ) - 1) / (2 * (d : ℝ)) := by
        rw [div_le_div_iff₀ (by norm_num) (by linarith)]
        linarith
      nlinarith
  · intro d hd
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have hsum1 : ∑ _i : Fin d, (d : ℝ)⁻¹ = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hd0]
    refine ⟨hsum1, ?_, ?_, ?_, ?_⟩
    · intro s hs
      rw [sum_centered_sq hd s hs]
      have hid : ((d : ℝ) - 1) / (d : ℝ) = 1 - (d : ℝ)⁻¹ := by field_simp [hd0]
      rw [hid]
      constructor <;> intro h <;> linarith
    · intro k
      have he_sum : ∑ i : Fin d, (if i = k then (1 : ℝ) else 0) = 1 := by simp
      rw [sum_centered_sq hd _ he_sum]
      have he_sq : ∑ i : Fin d, (if i = k then (1 : ℝ) else 0) ^ 2 = 1 := by
        have : ∀ i : Fin d, (if i = k then (1 : ℝ) else 0) ^ 2 = if i = k then 1 else 0 :=
          fun i => by split_ifs <;> norm_num
        simp_rw [this]; simp
      rw [he_sq]
      field_simp [hd0]
    · intro i
      rw [Finset.sum_sub_distrib, hsum1]
      simp
    · intro i j
      have h1 : ∀ k : Fin d,
          ((if i = k then (1 : ℝ) else 0) - (d : ℝ)⁻¹) *
            ((if j = k then (1 : ℝ) else 0) - (d : ℝ)⁻¹) =
          (if i = k then (1 : ℝ) else 0) * (if j = k then (1 : ℝ) else 0) -
          (d : ℝ)⁻¹ * (if i = k then (1 : ℝ) else 0) -
          (d : ℝ)⁻¹ * (if j = k then (1 : ℝ) else 0) + ((d : ℝ)⁻¹) ^ 2 := fun k => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hprod : ∑ k : Fin d, (if i = k then (1 : ℝ) else 0) * (if j = k then (1 : ℝ) else 0) =
          if i = j then 1 else 0 := by
        rw [Finset.sum_eq_single i]
        · simp [eq_comm]
        · intro k _ hki
          simp [Ne.symm hki]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      have hi1 : ∑ k : Fin d, (if i = k then (1 : ℝ) else 0) = 1 := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hki; simp [Ne.symm hki]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      have hj1 : ∑ k : Fin d, (if j = k then (1 : ℝ) else 0) = 1 := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hkj; simp [Ne.symm hkj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      rw [hprod, hi1, hj1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hd0]
      ring

/-! ## Visually Verified Errata Counterexamples (`e001`–`e003`) -/

/-- **Erratum e001 (PDF p. 6, Appendix A Eq. (15) & prose above Eq. (27))**:
1. Eq. (15) prints the normalization constraint as `g(s) = ⟨1, s⟩ = 0` instead of `⟨1, s⟩ = 1`
   (or `⟨1, s⟩ - 1 = 0`), which excludes every probability vector (`∑ s_i = 1 ≠ 0`).
2. Prose above Eq. (27) asserts `λ_- < 1/d` implies `1 + d λ_- < 0`, omitting the minus sign
   in `λ_- < -1/d` (at `d = 2, λ = 0 < 1/2`, `1 + d λ = 1 > 0`). -/
theorem erratum_e001_p6_eq15_constraint_and_lambda_minus :
    (∀ {d : ℕ} (s : Fin d → ℝ), ∑ i, s i = 1 → ∑ i, s i ≠ 0) ∧
    ((0 : ℝ) < (2 : ℝ)⁻¹ ∧ 0 < 1 + (2 : ℝ) * 0) := by
  exact ⟨fun _ hs => by linarith, by norm_num⟩

/-- **Erratum e002 (PDF p. 9, Proof of Corollary 2, Eqs. (58)–(60) and prose below Eq. (60))**:
1. Eq. (58) rewrites `d - 1 - d s_ρ` as `(d - 1)(1 - s_ρ) + s_ρ` (sign error: should be `- s_ρ`),
   making Eq. (58) strictly GREATER than Eq. (59) for every `s_ρ > 0` (reversing the claimed `<`).
   At `d = 2, s_ρ = 1/2`: Eq. (58) `= 1 > 1/2 + (1/2) √(1/2)` = Eq. (59).
2. Eq. (60) omits `/2`, claiming `1/d + ((d - 1)/d) √(1 - s_ρ) ≤ 1 - ((d - 1)/d) s_ρ`,
   refuted at `d = 2, s_ρ = 1/2` (`1/2 + (1/2) √(1/2) > 3/4 = 1 - (1/2)(1/2)`).
3. Prose below Eq. (60) claims `(d - 1)/d ≤ 1/2` for all `d ≥ 2`, refuted for every `d ≥ 3`
   (at `d = 3`: `2/3 > 1/2`). -/
theorem erratum_e002_p9_cor2_eq58_eq60_sign_factor_and_reversed_bound :
    ((2 : ℝ) - 1 - 2 * (1 / 2) ≠ (2 - 1) * (1 - 1 / 2) + 1 / 2 ∧
      (1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.sqrt (1 - 1 / 2) <
        (1 / 2 : ℝ) + Real.sqrt (2 - 1) / 2 * Real.sqrt ((2 - 1) * (1 - 1 / 2) + 1 / 2)) ∧
    (1 - ((2 : ℝ) - 1) / 2 * (1 / 2) < (1 / 2 : ℝ) + ((2 : ℝ) - 1) / 2 * Real.sqrt (1 - 1 / 2)) ∧
    (∀ d : ℕ, 3 ≤ d → (1 / 2 : ℝ) < ((d : ℝ) - 1) / (d : ℝ)) := by
  have hrt2_gt1 : (1 : ℝ) < Real.sqrt 2 := by
    calc (1 : ℝ) = Real.sqrt (1 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < Real.sqrt 2 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hrt2_lt2 : Real.sqrt 2 < 2 := by
    calc Real.sqrt 2 < Real.sqrt (2 ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 2 := Real.sqrt_sq (by norm_num)
  have hinv_gt : (1 / 2 : ℝ) < (Real.sqrt 2)⁻¹ := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
    exact inv_strictAnti₀ (Real.sqrt_pos.mpr (by norm_num)) hrt2_lt2
  have hinv_lt1 : (Real.sqrt 2)⁻¹ < 1 := by
    rw [← inv_one]
    exact inv_strictAnti₀ zero_lt_one hrt2_gt1
  refine ⟨⟨by norm_num, ?_⟩, ?_, ?_⟩
  · norm_num
    linarith
  · norm_num
    linarith
  · intro d hd
    have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
    linarith

/-- **Erratum e003 (PDF p. 9, Proposition 1 statement)**:
Proposition 1 states that the covering ball `E_{Δ_{d-1}} ⊆ H_{1,1}` has center `(1 / √d) 1`
(instead of `(1 / d) 1` used in the proof on p. 10). For every `d ≥ 2`,
`∑_{i=1}^d (1 / √d) = √d > 1`, so `(1 / √d) 1` does not even lie in the hyperplane `H_{1,1}`. -/
theorem erratum_e003_p9_prop1_center_inv_sqrt_d (d : ℕ) (hd : 2 ≤ d) :
    1 < ∑ _i : Fin d, (Real.sqrt (d : ℝ))⁻¹ := by
  have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hEq : (d : ℝ) * (Real.sqrt (d : ℝ))⁻¹ = Real.sqrt (d : ℝ) := by
    have hsq : (Real.sqrt (d : ℝ)) ^ 2 = (d : ℝ) := Real.sq_sqrt hd_pos.le
    have hne : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
    field_simp [hne]
    exact hsq.symm
  rw [hEq]
  calc (1 : ℝ) = Real.sqrt (1 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    _ < Real.sqrt (d : ℝ) := Real.sqrt_lt_sqrt (by norm_num) (by linarith)

end QatlibQuantumMeasurement.Papers.FerrieKueng15
