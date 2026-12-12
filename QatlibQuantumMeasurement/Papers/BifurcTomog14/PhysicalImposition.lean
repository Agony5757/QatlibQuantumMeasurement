module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Relative Bures bound for physical imposition

This verifies Proposition IV.1(1) and (4) of arXiv:1401.1481v1 for Eq. (19).
The distance in Eq. (8) is the minimum distance between unit-vector
representatives after aligning their relative phase. -/

@[expose] public section

open scoped InnerProductSpace

namespace QatlibQuantumMeasurement.Papers.BifurcTomog14

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype ι]

/-- The phase convention in Eq. (19), including phase (1) at a zero coefficient. -/
public noncomputable def impositionPhase (z : ℂ) : ℂ :=
  if z = 0 then 1 else z / (‖z‖ : ℂ)

private theorem norm_phase (z : ℂ) : ‖impositionPhase z‖ = 1 := by
  by_cases hz : z = 0
  · simp [impositionPhase, hz]
  · simp [impositionPhase, hz, Complex.norm_real, norm_ne_zero_iff.mpr hz]

private theorem phase_times_norm (z : ℂ) : impositionPhase z * (‖z‖ : ℂ) = z := by
  by_cases hz : z = 0
  · simp [hz]
  · have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
    simp [impositionPhase, hz, div_mul_cancel₀ _ hn]

private theorem conj_phase_times (z : ℂ) : star (impositionPhase z) * z = (‖z‖ : ℂ) := by
  have hunit : star (impositionPhase z) * impositionPhase z = 1 := by
    change starRingEnd ℂ (impositionPhase z) * impositionPhase z = _
    rw [← Complex.normSq_eq_conj_mul_self, ← Complex.sq_norm, norm_phase, one_pow, Complex.ofReal_one]
  calc
    _ = star (impositionPhase z) * (impositionPhase z * (‖z‖ : ℂ)) := by
      rw [phase_times_norm]
    _ = _ := by rw [← mul_assoc, hunit, one_mul]

/-- The Bures distance of Eq. (8), evaluated on representatives of unit rays. -/
public noncomputable def buresDistance (x y : H) : ℝ :=
  Real.sqrt (2 - 2 * ‖⟪x, y⟫_ℂ‖)

private theorem bures_le_norm (x y : H) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    buresDistance x y ≤ ‖x - y‖ := by
  calc
    _ ≤ Real.sqrt (‖x - y‖ ^ 2) := by
      unfold buresDistance
      apply Real.sqrt_le_sqrt
      rw [norm_sub_sq (𝕜 := ℂ), hx, hy]
      change 2 - 2 * ‖⟪x, y⟫_ℂ‖ ≤ 1 ^ 2 - 2 * (⟪x, y⟫_ℂ).re + 1 ^ 2
      have h := Complex.re_le_norm ⟪x, y⟫_ℂ
      linarith
    _ = _ := Real.sqrt_sq (norm_nonneg _)

private theorem bures_smul_right (x y : H) (c : ℂ) (hc : ‖c‖ = 1) :
    buresDistance x (c • y) = buresDistance x y := by
  rw [buresDistance, buresDistance, inner_smul_right, norm_mul, hc, one_mul]

private theorem bures_aligned (x y : H) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    buresDistance x y = ‖x - star (impositionPhase ⟪x, y⟫_ℂ) • y‖ := by
  have hs : ‖x - star (impositionPhase ⟪x, y⟫_ℂ) • y‖ ^ 2 =
      2 - 2 * ‖⟪x, y⟫_ℂ‖ := by
    rw [norm_sub_sq (𝕜 := ℂ), hx, norm_smul, norm_star, norm_phase, hy,
      inner_smul_right, conj_phase_times]
    change (1 : ℝ) ^ 2 - 2 * ‖⟪x, y⟫_ℂ‖ + (1 * 1) ^ 2 = _
    ring
  rw [buresDistance, ← hs, Real.sqrt_sq (norm_nonneg _)]

/-- Eq. (19) in an orthonormal eigenbasis. Each generator modulus replaces
the corresponding input modulus, while the input phase is retained. -/
public noncomputable def physicalImposition (b : OrthonormalBasis ι ℂ H) (Φ Ψ : H) : H :=
  b.repr.symm (WithLp.toLp 2 fun i =>
    impositionPhase (b.repr Ψ i) * (‖b.repr Φ i‖ : ℂ))

/-- The coordinates of the imposed state are exactly the coefficients in Eq. (19). -/
public theorem imposition_coordinate (b : OrthonormalBasis ι ℂ H) (Φ Ψ : H) (i : ι) :
    ⟪b i, physicalImposition b Φ Ψ⟫_ℂ =
      impositionPhase ⟪b i, Ψ⟫_ℂ * (‖⟪b i, Φ⟫_ℂ‖ : ℂ) := by
  simp only [← b.repr_apply_apply, physicalImposition, b.repr.apply_symm_apply]

private theorem coord_norm_imposition (b : OrthonormalBasis ι ℂ H) (Φ Ψ : H) (i : ι) :
    ‖b.repr (physicalImposition b Φ Ψ) i‖ = ‖b.repr Φ i‖ := by
  simp only [b.repr_apply_apply, imposition_coordinate, norm_mul, norm_phase,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), one_mul]

/-- Eq. (20): each measurement-basis Born weight is that of the generator. -/
public theorem imposition_born_weight (b : OrthonormalBasis ι ℂ H) (Φ Ψ : H) (i : ι) :
    ‖⟪b i, physicalImposition b Φ Ψ⟫_ℂ‖ ^ 2 = ‖⟪b i, Φ⟫_ℂ‖ ^ 2 := by
  rw [← b.repr_apply_apply, ← b.repr_apply_apply, coord_norm_imposition]

/-- A unit generator gives a unit imposed state, for every input phase pattern. -/
public theorem norm_imposition (b : OrthonormalBasis ι ℂ H) (Φ Ψ : H) :
    ‖physicalImposition b Φ Ψ‖ = ‖Φ‖ := by
  rw [← b.repr.norm_map (physicalImposition b Φ Ψ), ← b.repr.norm_map Φ]
  simp only [EuclideanSpace.norm_eq, coord_norm_imposition]

private theorem coord_displacement (z : ℂ) (r : ℝ) :
    ‖impositionPhase z * (r : ℂ) - z‖ = |r - ‖z‖| := by
  calc
    _ = ‖impositionPhase z * ((r : ℂ) - (‖z‖ : ℂ))‖ := by
      rw [mul_sub, phase_times_norm]
    _ = _ := by
      rw [norm_mul, norm_phase, one_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

private theorem norm_imposition_move_le (b : OrthonormalBasis ι ℂ H) (Φ Ψ : H) :
    ‖physicalImposition b Φ Ψ - Ψ‖ ≤ ‖Φ - Ψ‖ := by
  rw [← b.repr.norm_map (physicalImposition b Φ Ψ - Ψ), ← b.repr.norm_map (Φ - Ψ), map_sub, map_sub,
    EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro i _
  change ‖b.repr (physicalImposition b Φ Ψ) i - b.repr Ψ i‖ ^ 2 ≤
    ‖b.repr Φ i - b.repr Ψ i‖ ^ 2
  rw [b.repr_apply_apply (physicalImposition b Φ Ψ), imposition_coordinate, ← b.repr_apply_apply,
    ← b.repr_apply_apply, coord_displacement, sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)]
  exact abs_norm_sub_norm_le _ _

private theorem impose_generator_phase (b : OrthonormalBasis ι ℂ H) (Φ Ψ : H) (c : ℂ)
    (hc : ‖c‖ = 1) : physicalImposition b (c • Φ) Ψ = physicalImposition b Φ Ψ := by
  simp [physicalImposition, map_smul, PiLp.smul_apply, hc]

/-- Proposition IV.1(1): the displacement of one imposition step is bounded
by the Bures distance from the input to the generator. -/
public theorem imposition_bures_displacement (b : OrthonormalBasis ι ℂ H) (Φ Ψ : H)
    (hΦ : ‖Φ‖ = 1) (hΨ : ‖Ψ‖ = 1) :
    buresDistance (physicalImposition b Φ Ψ) Ψ ≤ buresDistance Ψ Φ := by
  let c := star (impositionPhase ⟪Ψ, Φ⟫_ℂ)
  have hc : ‖c‖ = 1 := (norm_star _).trans (norm_phase _)
  calc
    _ ≤ ‖physicalImposition b Φ Ψ - Ψ‖ :=
      bures_le_norm _ _ ((norm_imposition b Φ Ψ).trans hΦ) hΨ
    _ = ‖physicalImposition b (c • Φ) Ψ - Ψ‖ := by
      rw [impose_generator_phase b Φ Ψ c hc]
    _ ≤ ‖c • Φ - Ψ‖ := norm_imposition_move_le b (c • Φ) Ψ
    _ = _ := (norm_sub_rev _ _).trans (bures_aligned Ψ Φ hΨ hΦ).symm

/-- Proposition IV.1(4), Eqs. (A15)–(A16): one imposition step expands
the Bures distance from the generator by at most a factor of two. -/
public theorem imposition_bures_bound (b : OrthonormalBasis ι ℂ H) (Φ Ψ : H)
    (hΦ : ‖Φ‖ = 1) (hΨ : ‖Ψ‖ = 1) :
    buresDistance (physicalImposition b Φ Ψ) Φ ≤ 2 * buresDistance Ψ Φ := by
  let c := star (impositionPhase ⟪Ψ, Φ⟫_ℂ)
  have hc : ‖c‖ = 1 := (norm_star _).trans (norm_phase _)
  have hΦc : ‖c • Φ‖ = 1 := by rw [norm_smul, hc, hΦ, mul_one]
  have hmove : ‖physicalImposition b Φ Ψ - Ψ‖ ≤ ‖Ψ - c • Φ‖ := by
    rw [← impose_generator_phase b Φ Ψ c hc, norm_sub_rev Ψ]
    exact norm_imposition_move_le b (c • Φ) Ψ
  calc
    _ = buresDistance (physicalImposition b Φ Ψ) (c • Φ) :=
      (bures_smul_right _ _ c hc).symm
    _ ≤ ‖physicalImposition b Φ Ψ - c • Φ‖ :=
      bures_le_norm _ _ ((norm_imposition b Φ Ψ).trans hΦ) hΦc
    _ ≤ ‖physicalImposition b Φ Ψ - Ψ‖ + ‖Ψ - c • Φ‖ := by
      simpa only [dist_eq_norm] using dist_triangle (physicalImposition b Φ Ψ) Ψ (c • Φ)
    _ ≤ 2 * ‖Ψ - c • Φ‖ := by linarith
    _ = _ := by rw [← bures_aligned Ψ Φ hΨ hΦ]

end QatlibQuantumMeasurement.Papers.BifurcTomog14
