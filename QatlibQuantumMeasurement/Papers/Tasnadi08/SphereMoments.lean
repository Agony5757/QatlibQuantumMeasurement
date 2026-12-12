module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import QatlibQuantumMeasurement.Papers.Tasnadi08.SphereMean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bloch-Sphere Area Measure, Spherical Moments, and Exact Estimator Variance

Exact measure-theoretic formalization of Section III.C, Eqs. (58)–(62) (PDF pp. 8–9) of

  T. Tasnádi, *Maximal qubit tomography*, arXiv:0803.1946v1.

We construct the normalized area probability measure `dω(ϑ, φ) = (sin ϑ / 4π) dϑ dφ` on the Bloch
sphere parameterized by `(ϑ, φ) ∈ (0, π] × (0, 2π]`, prove its exact first and second moments
`∫ n dω(n) = 0` and `∫ nᵢ nⱼ dω(n) = (1/3) δᵢⱼ` (Eq. (58)), deduce the unconditional coordinate
expectation Eq. (59) via `Tasnadi08.integral_outcome_coordinate`, and build the `N`-fold product
probability measure of `N` independent outcomes under the Born density `1 + r₀ · n` to prove the
two-copy correlation integral Eq. (60), the expected squared norm Eq. (61), and the exact
Hilbert–Schmidt variance `V_# = (9 - ‖r₀‖²) / (2 N)` of Eq. (62).
-/

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.Tasnadi08

open MeasureTheory Real

/-! ## Bloch-sphere parameterization and normalized area measure -/

/-- Unit Bloch vector `n(ϑ, φ) = (sin ϑ cos φ, sin ϑ sin φ, cos ϑ)` in spherical polar
coordinates `(ϑ, φ) ∈ ℝ × ℝ` (PDF p. 8, Sec. III.C). -/
noncomputable def sphereVec (p : ℝ × ℝ) : Fin 3 → ℝ :=
  ![Real.sin p.1 * Real.cos p.2, Real.sin p.1 * Real.sin p.2, Real.cos p.1]

/-- Every spherical coordinate pair maps to a unit vector on the Bloch sphere: `∑ j, n_j² = 1`. -/
theorem sphereVec_normSq (p : ℝ × ℝ) : ∑ j : Fin 3, sphereVec p j ^ 2 = 1 := by
  rw [Fin.sum_univ_three]
  simp only [sphereVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have h1 : Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2 = 1 := Real.cos_sq_add_sin_sq p.2
  have h2 : Real.sin p.1 ^ 2 + Real.cos p.1 ^ 2 = 1 := Real.sin_sq_add_cos_sq p.1
  calc
    (Real.sin p.1 * Real.cos p.2) ^ 2 + (Real.sin p.1 * Real.sin p.2) ^ 2 + Real.cos p.1 ^ 2
        = Real.sin p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) + Real.cos p.1 ^ 2 := by ring
    _ = Real.sin p.1 ^ 2 * 1 + Real.cos p.1 ^ 2 := by rw [h1]
    _ = 1 := by linarith

/-- Polar-angle factor measure `(sin ϑ / 2) dϑ` on `(0, π]`. -/
noncomputable def thetaMeasure : Measure ℝ :=
  (volume.restrict (Set.Ioc 0 Real.pi)).withDensity fun θ => ENNReal.ofReal (Real.sin θ / 2)

/-- Azimuthal-angle factor measure `(1 / (2π)) dφ` on `(0, 2π]`. -/
noncomputable def phiMeasure : Measure ℝ :=
  (volume.restrict (Set.Ioc 0 (2 * Real.pi))).withDensity fun _ => ENNReal.ofReal (1 / (2 * Real.pi))

/-- Normalized area measure `dω(ϑ, φ) = (sin ϑ / (4π)) dϑ dφ` on `(0, π] × (0, 2π]`
(PDF p. 8, Sec. III.C, Eq. (58)). -/
noncomputable def sphereAreaMeasure : Measure (ℝ × ℝ) :=
  thetaMeasure.prod phiMeasure

private lemma measurable_thetaDensity :
    Measurable fun θ : ℝ => ENNReal.ofReal (Real.sin θ / 2) :=
  ENNReal.measurable_ofReal.comp (Real.continuous_sin.measurable.div_const 2)

private lemma lintegral_theta_univ :
    ∫⁻ θ, ENNReal.ofReal (Real.sin θ / 2) ∂(volume.restrict (Set.Ioc 0 Real.pi)) = 1 := by
  have hnonneg : ∀ θ ∈ Set.Ioc 0 Real.pi, 0 ≤ Real.sin θ / 2 := fun θ hθ =>
    div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2) (by norm_num)
  have hint : IntegrableOn (fun θ => Real.sin θ / 2) (Set.Ioc 0 Real.pi) volume :=
    (Real.continuous_sin.div_const 2).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall hnonneg))]
  rw [← intervalIntegral.integral_of_le Real.pi_pos.le]
  rw [intervalIntegral.integral_div, integral_sin]
  norm_num

private lemma lintegral_phi_univ :
    ∫⁻ _φ, ENNReal.ofReal (1 / (2 * Real.pi)) ∂(volume.restrict (Set.Ioc 0 (2 * Real.pi))) = 1 := by
  rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
  rw [← ENNReal.ofReal_mul (by positivity)]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [one_div_mul_cancel hpi, ENNReal.ofReal_one]

/-- `thetaMeasure` is a probability measure on `ℝ`. -/
instance isProbabilityMeasure_thetaMeasure : IsProbabilityMeasure thetaMeasure where
  measure_univ := by
    rw [thetaMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact lintegral_theta_univ

/-- `phiMeasure` is a probability measure on `ℝ`. -/
instance isProbabilityMeasure_phiMeasure : IsProbabilityMeasure phiMeasure where
  measure_univ := by
    rw [phiMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact lintegral_phi_univ

/-- The normalized Bloch-sphere area measure `dω` is a probability measure (Eq. (58)). -/
instance isProbabilityMeasure_sphereAreaMeasure : IsProbabilityMeasure sphereAreaMeasure := by
  unfold sphereAreaMeasure
  infer_instance

/-- Explicit theorem form of `IsProbabilityMeasure sphereAreaMeasure`. -/
theorem sphereAreaMeasure_univ : sphereAreaMeasure Set.univ = 1 :=
  measure_univ

private lemma integral_theta_eq (f : ℝ → ℝ) :
    ∫ θ, f θ ∂thetaMeasure = (∫ θ in (0 : ℝ)..Real.pi, f θ * Real.sin θ) / 2 := by
  have hnonneg : ∀ θ ∈ Set.Ioc 0 Real.pi, 0 ≤ Real.sin θ / 2 := fun θ hθ =>
    div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2) (by norm_num)
  rw [thetaMeasure, integral_withDensity_eq_integral_toReal_smul measurable_thetaDensity
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hcongr :
      (fun θ => (ENNReal.ofReal (Real.sin θ / 2)).toReal • f θ) =ᵐ[volume.restrict (Set.Ioc 0 Real.pi)]
        fun θ => (f θ * Real.sin θ) / 2 := by
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun θ hθ => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hnonneg θ hθ), smul_eq_mul]
    ring
  rw [integral_congr_ae hcongr, ← intervalIntegral.integral_of_le Real.pi_pos.le,
    intervalIntegral.integral_div]

private lemma integral_phi_eq (g : ℝ → ℝ) :
    ∫ φ, g φ ∂phiMeasure = (∫ φ in (0 : ℝ)..(2 * Real.pi), g φ) / (2 * Real.pi) := by
  rw [phiMeasure, integral_withDensity_eq_integral_toReal_smul measurable_const
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hpos : (0 : ℝ) ≤ 1 / (2 * Real.pi) := by positivity
  simp_rw [ENNReal.toReal_ofReal hpos, smul_eq_mul, one_div]
  rw [integral_const_mul, ← intervalIntegral.integral_of_le (by positivity), div_eq_inv_mul]

private lemma integrable_sphereArea_of_continuous {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    Integrable f sphereAreaMeasure := by
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc.prod isCompact_Icc (s := Set.Icc (0 : ℝ) Real.pi)
      (t := Set.Icc (0 : ℝ) (2 * Real.pi))).exists_bound_of_continuousOn hf.continuousOn
  refine Integrable.of_bound hf.aestronglyMeasurable (max C 0) ?_
  have h1 : ∀ᵐ θ ∂thetaMeasure, θ ∈ Set.Icc (0 : ℝ) Real.pi := by
    rw [ae_iff]
    change thetaMeasure (Set.Icc (0 : ℝ) Real.pi)ᶜ = 0
    rw [thetaMeasure, withDensity_apply _ measurableSet_Icc.compl]
    have hsub : Set.Ioc (0 : ℝ) Real.pi ∩ (Set.Icc 0 Real.pi)ᶜ = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_compl_iff, Set.mem_Icc,
        Set.mem_empty_iff_false, iff_false, not_and]
      intro h hnot; exact hnot h.1.le h.2
    rw [Measure.restrict_restrict measurableSet_Icc.compl, Set.inter_comm, hsub,
      Measure.restrict_empty, lintegral_zero_measure]
  have h2 : ∀ᵐ φ ∂phiMeasure, φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
    rw [ae_iff]
    change phiMeasure (Set.Icc (0 : ℝ) (2 * Real.pi))ᶜ = 0
    rw [phiMeasure, withDensity_apply _ measurableSet_Icc.compl]
    have hsub : Set.Ioc (0 : ℝ) (2 * Real.pi) ∩ (Set.Icc 0 (2 * Real.pi))ᶜ = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_compl_iff, Set.mem_Icc,
        Set.mem_empty_iff_false, iff_false, not_and]
      intro h hnot; exact hnot h.1.le h.2
    rw [Measure.restrict_restrict measurableSet_Icc.compl, Set.inter_comm, hsub,
      Measure.restrict_empty, lintegral_zero_measure]
  have hprod : ∀ᵐ p : ℝ × ℝ ∂sphereAreaMeasure,
      p ∈ Set.Icc (0 : ℝ) Real.pi ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi) := by
    change ∀ᵐ p : ℝ × ℝ ∂thetaMeasure.prod phiMeasure,
      (Set.Icc (0 : ℝ) Real.pi ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) p
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_Icc.prod measurableSet_Icc)]
    filter_upwards [h1] with θ hθ
    filter_upwards [h2] with φ hφ
    exact ⟨hθ, hφ⟩
  filter_upwards [hprod] with p hp
  exact le_trans (hC p hp) (le_max_left _ _)

/-! ## Elementary trigonometric integrals for Eq. (58) -/

private lemma int_cos_zero_two_pi : ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos φ = 0 := by
  rw [integral_cos]
  simp [Real.sin_two_pi]

private lemma int_sin_zero_two_pi : ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sin φ = 0 := by
  rw [integral_sin]
  simp [Real.cos_two_pi]

private lemma int_cos_sq_zero_two_pi :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos φ ^ 2 = Real.pi := by
  rw [integral_cos_sq]
  simp [Real.sin_two_pi]

private lemma int_sin_sq_zero_two_pi :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sin φ ^ 2 = Real.pi := by
  rw [integral_sin_sq]
  simp [Real.sin_two_pi]

private lemma int_cos_mul_sin_zero_two_pi :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos φ * Real.sin φ = 0 := by
  have h : (fun φ => Real.cos φ * Real.sin φ) = fun φ => Real.sin φ * Real.cos φ := by
    ext φ; ring
  rw [h, integral_sin_mul_cos₁]
  simp [Real.sin_two_pi]

private lemma int_cos_mul_sin_zero_pi :
    ∫ θ in (0 : ℝ)..Real.pi, Real.cos θ * Real.sin θ = 0 := by
  have h : (fun θ => Real.cos θ * Real.sin θ) = fun θ => Real.sin θ * Real.cos θ := by
    ext θ; ring
  rw [h, integral_sin_mul_cos₁]
  simp [Real.sin_pi]

private lemma int_sin_cube_zero_pi :
    ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 3 = 4 / 3 := by
  rw [integral_sin_pow_three]
  norm_num [Real.cos_pi]

private lemma int_cos_sq_mul_sin_zero_pi :
    ∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ 2 * Real.sin θ = 2 / 3 := by
  have h : (fun θ => Real.cos θ ^ 2 * Real.sin θ) = fun θ => Real.sin θ * Real.cos θ ^ 2 := by
    ext θ; ring
  rw [h, integral_sin_mul_cos_sq]
  norm_num [Real.cos_pi]

/-! ## Spherical moments (Eq. (58)) and unconditional Eq. (59) -/

private lemma continuous_sphereVec (i : Fin 3) : Continuous fun p : ℝ × ℝ => sphereVec p i := by
  fin_cases i
  · exact (Real.continuous_sin.comp continuous_fst).mul (Real.continuous_cos.comp continuous_snd)
  · exact (Real.continuous_sin.comp continuous_fst).mul (Real.continuous_sin.comp continuous_snd)
  · exact Real.continuous_cos.comp continuous_fst

/-- Each coordinate of `sphereVec` is integrable under `sphereAreaMeasure`. -/
theorem integrable_sphereVec (i : Fin 3) :
    Integrable (fun p => sphereVec p i) sphereAreaMeasure :=
  integrable_sphereArea_of_continuous (continuous_sphereVec i)

/-- Every product of two coordinates of `sphereVec` is integrable under `sphereAreaMeasure`. -/
theorem integrable_sphereVec_mul (i j : Fin 3) :
    Integrable (fun p => sphereVec p i * sphereVec p j) sphereAreaMeasure :=
  integrable_sphereArea_of_continuous ((continuous_sphereVec i).mul (continuous_sphereVec j))

private lemma integral_sphereArea_mul (f g : ℝ → ℝ) :
    ∫ p, f p.1 * g p.2 ∂sphereAreaMeasure =
      (∫ θ, f θ ∂thetaMeasure) * (∫ φ, g φ ∂phiMeasure) :=
  integral_prod_mul f g

/-- Eq. (58) first moment of arXiv:0803.1946v1: `∫ n dω(n) = 0`. -/
theorem sphereAreaMeasure_first_moment (i : Fin 3) :
    ∫ p, sphereVec p i ∂sphereAreaMeasure = 0 := by
  fin_cases i
  · have h : (fun p : ℝ × ℝ => sphereVec p 0) = fun p => Real.sin p.1 * Real.cos p.2 := rfl
    change ∫ p, sphereVec p 0 ∂sphereAreaMeasure = 0
    rw [h, integral_sphereArea_mul, integral_phi_eq, int_cos_zero_two_pi]
    simp
  · have h : (fun p : ℝ × ℝ => sphereVec p 1) = fun p => Real.sin p.1 * Real.sin p.2 := rfl
    change ∫ p, sphereVec p 1 ∂sphereAreaMeasure = 0
    rw [h, integral_sphereArea_mul, integral_phi_eq, int_sin_zero_two_pi]
    simp
  · have h : (fun p : ℝ × ℝ => sphereVec p 2) = fun p => Real.cos p.1 * (1 : ℝ) := by
      ext p; simp [sphereVec]
    change ∫ p, sphereVec p 2 ∂sphereAreaMeasure = 0
    rw [h, integral_sphereArea_mul (fun θ => Real.cos θ) (fun _ => (1 : ℝ)),
      integral_theta_eq, int_cos_mul_sin_zero_pi]
    simp

/-- Eq. (58) second moment matrix of arXiv:0803.1946v1: `∫ nᵢ nⱼ dω(n) = (1/3) δᵢⱼ`. -/
theorem sphereAreaMeasure_second_moment (i j : Fin 3) :
    ∫ p, sphereVec p i * sphereVec p j ∂sphereAreaMeasure = if j = i then 1 / 3 else 0 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  fin_cases i <;> fin_cases j <;> simp only [Fin.mk.injEq, OfNat.zero_ne_ofNat,
    OfNat.one_ne_ofNat, Nat.reduceEqDiff, ↓reduceIte]
  · -- (0, 0): sin²θ cos²φ
    have hfun : (fun p : ℝ × ℝ => sphereVec p ⟨0, by omega⟩ * sphereVec p ⟨0, by omega⟩) =
        fun p => (Real.sin p.1 ^ 2) * (Real.cos p.2 ^ 2) := by
      ext p; simp [sphereVec]; ring
    rw [hfun, integral_sphereArea_mul (fun θ => Real.sin θ ^ 2) (fun φ => Real.cos φ ^ 2),
      integral_theta_eq, integral_phi_eq]
    have hpow : (fun θ : ℝ => Real.sin θ ^ 2 * Real.sin θ) = fun θ => Real.sin θ ^ 3 := by
      ext θ; ring
    rw [hpow, int_sin_cube_zero_pi, int_cos_sq_zero_two_pi]
    field_simp
    norm_num
  · -- (0, 1): sin²θ cos φ sin φ
    have hfun : (fun p : ℝ × ℝ => sphereVec p ⟨0, by omega⟩ * sphereVec p ⟨1, by omega⟩) =
        fun p => (Real.sin p.1 ^ 2) * (Real.cos p.2 * Real.sin p.2) := by
      ext p; simp [sphereVec]; ring
    rw [hfun, integral_sphereArea_mul (fun θ => Real.sin θ ^ 2) (fun φ => Real.cos φ * Real.sin φ),
      integral_phi_eq, int_cos_mul_sin_zero_two_pi]
    simp
  · -- (0, 2): sin θ cos θ cos φ
    have hfun : (fun p : ℝ × ℝ => sphereVec p ⟨0, by omega⟩ * sphereVec p ⟨2, by omega⟩) =
        fun p => (Real.sin p.1 * Real.cos p.1) * Real.cos p.2 := by
      ext p; simp [sphereVec]; ring
    rw [hfun, integral_sphereArea_mul (fun θ => Real.sin θ * Real.cos θ) (fun φ => Real.cos φ),
      integral_phi_eq, int_cos_zero_two_pi]
    simp
  · -- (1, 0)
    have hfun : (fun p : ℝ × ℝ => sphereVec p ⟨1, by omega⟩ * sphereVec p ⟨0, by omega⟩) =
        fun p => (Real.sin p.1 ^ 2) * (Real.cos p.2 * Real.sin p.2) := by
      ext p; simp [sphereVec]; ring
    rw [hfun, integral_sphereArea_mul (fun θ => Real.sin θ ^ 2) (fun φ => Real.cos φ * Real.sin φ),
      integral_phi_eq, int_cos_mul_sin_zero_two_pi]
    simp
  · -- (1, 1): sin²θ sin²φ
    have hfun : (fun p : ℝ × ℝ => sphereVec p ⟨1, by omega⟩ * sphereVec p ⟨1, by omega⟩) =
        fun p => (Real.sin p.1 ^ 2) * (Real.sin p.2 ^ 2) := by
      ext p; simp [sphereVec]; ring
    rw [hfun, integral_sphereArea_mul (fun θ => Real.sin θ ^ 2) (fun φ => Real.sin φ ^ 2),
      integral_theta_eq, integral_phi_eq]
    have hpow : (fun θ : ℝ => Real.sin θ ^ 2 * Real.sin θ) = fun θ => Real.sin θ ^ 3 := by
      ext θ; ring
    rw [hpow, int_sin_cube_zero_pi, int_sin_sq_zero_two_pi]
    field_simp
    norm_num
  · -- (1, 2): sin θ cos θ sin φ
    have hfun : (fun p : ℝ × ℝ => sphereVec p ⟨1, by omega⟩ * sphereVec p ⟨2, by omega⟩) =
        fun p => (Real.sin p.1 * Real.cos p.1) * Real.sin p.2 := by
      ext p; simp [sphereVec]; ring
    rw [hfun, integral_sphereArea_mul (fun θ => Real.sin θ * Real.cos θ) (fun φ => Real.sin φ),
      integral_phi_eq, int_sin_zero_two_pi]
    simp
  · -- (2, 0)
    have hfun : (fun p : ℝ × ℝ => sphereVec p ⟨2, by omega⟩ * sphereVec p ⟨0, by omega⟩) =
        fun p => (Real.sin p.1 * Real.cos p.1) * Real.cos p.2 := by
      ext p; simp [sphereVec]; ring
    rw [hfun, integral_sphereArea_mul (fun θ => Real.sin θ * Real.cos θ) (fun φ => Real.cos φ),
      integral_phi_eq, int_cos_zero_two_pi]
    simp
  · -- (2, 1)
    have hfun : (fun p : ℝ × ℝ => sphereVec p ⟨2, by omega⟩ * sphereVec p ⟨1, by omega⟩) =
        fun p => (Real.sin p.1 * Real.cos p.1) * Real.sin p.2 := by
      ext p; simp [sphereVec]; ring
    rw [hfun, integral_sphereArea_mul (fun θ => Real.sin θ * Real.cos θ) (fun φ => Real.sin φ),
      integral_phi_eq, int_sin_zero_two_pi]
    simp
  · -- (2, 2): cos²θ
    have hfun : (fun p : ℝ × ℝ => sphereVec p ⟨2, by omega⟩ * sphereVec p ⟨2, by omega⟩) =
        fun p => (Real.cos p.1 ^ 2) * (1 : ℝ) := by
      ext p; simp [sphereVec]; ring
    rw [hfun, integral_sphereArea_mul (fun θ => Real.cos θ ^ 2) (fun _ => (1 : ℝ)),
      integral_theta_eq, integral_phi_eq, int_cos_sq_mul_sin_zero_pi]
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
    field_simp

/-- Unconditional single-copy coordinate expectation Eq. (59) under the normalized Bloch-sphere
area measure, closing the moment hypotheses of `integral_outcome_coordinate`. -/
theorem sphereAreaMeasure_outcome_coordinate (r : Fin 3 → ℝ) (i : Fin 3) :
    ∫ p, sphereVec p i * sphereDensity r (sphereVec p) ∂sphereAreaMeasure = r i / 3 :=
  integral_outcome_coordinate sphereAreaMeasure sphereVec r i
    (integrable_sphereVec i) (integrable_sphereVec_mul i)
    (sphereAreaMeasure_first_moment i) (sphereAreaMeasure_second_moment i)

/-! ## Single-copy and N-copy independent outcome probability measures (Eqs. (51), (59)–(62)) -/

/-- For any physical Bloch vector `‖r‖₂² ≤ 1`, the Born density `1 + r · n` is nonnegative
everywhere on the Bloch sphere. -/
theorem sphereDensity_nonneg {r : Fin 3 → ℝ} (hr : ∑ j : Fin 3, r j ^ 2 ≤ 1) (p : ℝ × ℝ) :
    0 ≤ sphereDensity r (sphereVec p) := by
  unfold sphereDensity
  have hcs : (∑ j : Fin 3, r j * sphereVec p j) ^ 2 ≤
      (∑ j : Fin 3, r j ^ 2) * (∑ j : Fin 3, sphereVec p j ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ r (sphereVec p)
  rw [sphereVec_normSq, mul_one] at hcs
  have hsq : (∑ j : Fin 3, r j * sphereVec p j) ^ 2 ≤ 1 := hcs.trans hr
  nlinarith [sq_nonneg (1 + ∑ j : Fin 3, r j * sphereVec p j)]

private lemma continuous_sphereDensity (r : Fin 3 → ℝ) :
    Continuous fun p : ℝ × ℝ => sphereDensity r (sphereVec p) := by
  unfold sphereDensity
  exact continuous_const.add (continuous_finsetSum Finset.univ fun j _ =>
    continuous_const.mul (continuous_sphereVec j))

/-- Single-copy Born probability measure `L₁(r)(p) dω(p) = (1 + r · n(p)) dω(p)` on the Bloch
sphere (Eq. (51)). -/
noncomputable def outcomeMeasure (r : Fin 3 → ℝ) : Measure (ℝ × ℝ) :=
  sphereAreaMeasure.withDensity fun p => ENNReal.ofReal (sphereDensity r (sphereVec p))

/-- Normalization of the Born density: `∫ (1 + r · n) dω(n) = 1`. -/
theorem integral_sphereDensity (r : Fin 3 → ℝ) :
    ∫ p, sphereDensity r (sphereVec p) ∂sphereAreaMeasure = 1 := by
  unfold sphereDensity
  have hsum : ∀ j : Fin 3, Integrable (fun p => r j * sphereVec p j) sphereAreaMeasure :=
    fun j => (integrable_sphereVec j).const_mul (r j)
  rw [integral_add (integrable_const (1 : ℝ)) (integrable_finsetSum Finset.univ fun j _ => hsum j),
    integral_finsetSum Finset.univ (fun j _ => hsum j)]
  simp_rw [integral_const_mul, sphereAreaMeasure_first_moment, mul_zero, Finset.sum_const_zero,
    add_zero]
  simp [Measure.real, measure_univ]

/-- For any physical Bloch vector `‖r‖₂² ≤ 1`, `outcomeMeasure r` is a probability measure. -/
theorem isProbabilityMeasure_outcomeMeasure {r : Fin 3 → ℝ} (hr : ∑ j : Fin 3, r j ^ 2 ≤ 1) :
    IsProbabilityMeasure (outcomeMeasure r) where
  measure_univ := by
    rw [outcomeMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hint : Integrable (fun p => sphereDensity r (sphereVec p)) sphereAreaMeasure :=
      integrable_sphereArea_of_continuous (continuous_sphereDensity r)
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall (sphereDensity_nonneg hr)),
      integral_sphereDensity, ENNReal.ofReal_one]

private lemma integral_outcomeMeasure_of_continuous {r : Fin 3 → ℝ}
    (hr : ∑ j : Fin 3, r j ^ 2 ≤ 1) {f : ℝ × ℝ → ℝ} :
    ∫ p, f p ∂(outcomeMeasure r) =
      ∫ p, sphereDensity r (sphereVec p) * f p ∂sphereAreaMeasure := by
  have hmeas : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (sphereDensity r (sphereVec p)) :=
    ENNReal.measurable_ofReal.comp (continuous_sphereDensity r).measurable
  rw [outcomeMeasure, integral_withDensity_eq_integral_toReal_smul hmeas
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (sphereDensity_nonneg hr p), smul_eq_mul]

private lemma integrable_outcomeMeasure_of_continuous {r : Fin 3 → ℝ}
    {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    Integrable f (outcomeMeasure r) := by
  have hmeas : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (sphereDensity r (sphereVec p)) :=
    ENNReal.measurable_ofReal.comp (continuous_sphereDensity r).measurable
  rw [outcomeMeasure, integrable_withDensity_iff hmeas
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hcont : Continuous fun p : ℝ × ℝ =>
      f p * (ENNReal.ofReal (sphereDensity r (sphereVec p))).toReal := by
    simp_rw [ENNReal.toReal_ofReal']
    exact hf.mul ((continuous_sphereDensity r).max continuous_const)
  exact integrable_sphereArea_of_continuous hcont

/-- Single-copy coordinate expectation under `outcomeMeasure r` (Eq. (59)):
`E[nᵢ] = rᵢ / 3`. -/
theorem outcomeMeasure_coord_mean {r : Fin 3 → ℝ} (hr : ∑ j : Fin 3, r j ^ 2 ≤ 1) (i : Fin 3) :
    ∫ p, sphereVec p i ∂(outcomeMeasure r) = r i / 3 := by
  rw [integral_outcomeMeasure_of_continuous hr]
  have hcomm : (fun p => sphereDensity r (sphereVec p) * sphereVec p i) =
      fun p => sphereVec p i * sphereDensity r (sphereVec p) := by
    ext p; ring
  rw [hcomm]
  exact sphereAreaMeasure_outcome_coordinate r i

/-- Eq. (60) of arXiv:0803.1946v1: for two independent sphere outcomes `(n, m)` under the Born
density `(1 + r₀ · n)(1 + r₀ · m) dω(n) dω(m)`, the expected dot product is `‖r₀‖² / 9`. -/
theorem eq60_pair_dot_expectation {r : Fin 3 → ℝ} (hr : ∑ j : Fin 3, r j ^ 2 ≤ 1) :
    ∫ pq : (ℝ × ℝ) × (ℝ × ℝ), (∑ i : Fin 3, sphereVec pq.1 i * sphereVec pq.2 i)
        ∂((outcomeMeasure r).prod (outcomeMeasure r)) =
      (∑ i : Fin 3, r i ^ 2) / 9 := by
  have : IsProbabilityMeasure (outcomeMeasure r) := isProbabilityMeasure_outcomeMeasure hr
  have hterm : ∀ i : Fin 3,
      Integrable (fun pq : (ℝ × ℝ) × (ℝ × ℝ) => sphereVec pq.1 i * sphereVec pq.2 i)
        ((outcomeMeasure r).prod (outcomeMeasure r)) := fun i =>
    (integrable_outcomeMeasure_of_continuous (continuous_sphereVec i)).mul_prod
      (integrable_outcomeMeasure_of_continuous (continuous_sphereVec i))
  rw [integral_finsetSum Finset.univ fun i _ => hterm i]
  have hpart : ∀ i : Fin 3,
      ∫ pq : (ℝ × ℝ) × (ℝ × ℝ), sphereVec pq.1 i * sphereVec pq.2 i
          ∂((outcomeMeasure r).prod (outcomeMeasure r)) = r i ^ 2 / 9 := fun i => by
    rw [integral_prod_mul (f := fun p : ℝ × ℝ => sphereVec p i) (g := fun q : ℝ × ℝ => sphereVec q i),
      outcomeMeasure_coord_mean hr i]
    ring
  simp_rw [hpart, ← Finset.sum_div]

/-- `N`-fold product probability measure of `N` independent maximal-tomography outcomes on `S²`. -/
noncomputable def sampleMeasure (N : ℕ) (r : Fin 3 → ℝ) : Measure (Fin N → ℝ × ℝ) :=
  Measure.pi fun _ : Fin N => outcomeMeasure r

/-- The unrestricted Bloch-vector estimator `r' = (3 / N) ∑_{k=1}^N n_k` of Eq. (57). -/
noncomputable def estimator (N : ℕ) (x : Fin N → ℝ × ℝ) (i : Fin 3) : ℝ :=
  (3 / (N : ℝ)) * ∑ k : Fin N, sphereVec (x k) i

private lemma isProbabilityMeasure_sampleMeasure (N : ℕ) {r : Fin 3 → ℝ}
    (hr : ∑ j : Fin 3, r j ^ 2 ≤ 1) :
    IsProbabilityMeasure (sampleMeasure N r) := by
  have : IsProbabilityMeasure (outcomeMeasure r) := isProbabilityMeasure_outcomeMeasure hr
  unfold sampleMeasure
  infer_instance

private lemma eval_measurePreserving {N : ℕ} {r : Fin 3 → ℝ} (hr : ∑ j : Fin 3, r j ^ 2 ≤ 1)
    (k : Fin N) :
    MeasurePreserving (fun x : Fin N → ℝ × ℝ => x k) (sampleMeasure N r) (outcomeMeasure r) := by
  have : IsProbabilityMeasure (outcomeMeasure r) := isProbabilityMeasure_outcomeMeasure hr
  exact measurePreserving_eval (fun _ : Fin N => outcomeMeasure r) k

private lemma pair_eval_measurePreserving {N : ℕ} {r : Fin 3 → ℝ} (hr : ∑ j : Fin 3, r j ^ 2 ≤ 1)
    {k l : Fin N} (hkl : k ≠ l) :
    MeasurePreserving (fun x : Fin N → ℝ × ℝ => (x k, x l))
      (sampleMeasure N r) ((outcomeMeasure r).prod (outcomeMeasure r)) := by
  have : IsProbabilityMeasure (outcomeMeasure r) := isProbabilityMeasure_outcomeMeasure hr
  let μ : Fin N → Measure (ℝ × ℝ) := fun _ => outcomeMeasure r
  let p : Fin N → Prop := fun j => j = k ∨ j = l
  have h1 := measurePreserving_piEquivPiSubtypeProd μ p
  have hfst : MeasurePreserving Prod.fst
      ((Measure.pi fun j : {j : Fin N // p j} => μ j.1).prod
        (Measure.pi fun j : {j : Fin N // ¬p j} => μ j.1))
      (Measure.pi fun j : {j : Fin N // p j} => μ j.1) :=
    measurePreserving_fst
  let e : {j : Fin N // p j} ≃ Fin 2 :=
    { toFun := fun b => if b.1 = k then 0 else 1
      invFun := fun a => if a = 0 then ⟨k, Or.inl rfl⟩ else ⟨l, Or.inr rfl⟩
      left_inv := fun ⟨j, hj⟩ => by
        rcases hj with rfl | rfl
        · simp
        · simp [hkl.symm]
      right_inv := fun a => by fin_cases a <;> simp [hkl.symm] }
  have h3 : MeasurePreserving
      (Equiv.piCongrLeft (fun _ : Fin 2 => ℝ × ℝ) e)
      (Measure.pi fun j : {j : Fin N // p j} => μ j.1)
      (Measure.pi fun _ : Fin 2 => outcomeMeasure r) :=
    measurePreserving_piCongrLeft (fun _ : Fin 2 => outcomeMeasure r) e
  have h4 : MeasurePreserving (fun g : Fin 2 → ℝ × ℝ => (g 0, g 1))
      (Measure.pi fun _ : Fin 2 => outcomeMeasure r)
      ((outcomeMeasure r).prod (outcomeMeasure r)) :=
    measurePreserving_piFinTwo (fun _ : Fin 2 => outcomeMeasure r)
  have hcomp := ((h4.comp h3).comp hfst).comp h1
  have hfun : ((((fun g : Fin 2 → ℝ × ℝ => (g 0, g 1)) ∘
      Equiv.piCongrLeft (fun _ : Fin 2 => ℝ × ℝ) e) ∘
      Prod.fst) ∘ MeasurableEquiv.piEquivPiSubtypeProd (fun _ => ℝ × ℝ) p) =
      fun x : Fin N → ℝ × ℝ => (x k, x l) := by
    funext x
    simp [Equiv.piCongrLeft, e, MeasurableEquiv.piEquivPiSubtypeProd]
  rw [hfun] at hcomp
  exact hcomp

private lemma integrable_coord_sample {N : ℕ} {r : Fin 3 → ℝ} (hr : ∑ j : Fin 3, r j ^ 2 ≤ 1)
    (k : Fin N) (i : Fin 3) :
    Integrable (fun x : Fin N → ℝ × ℝ => sphereVec (x k) i) (sampleMeasure N r) :=
  (eval_measurePreserving hr k).integrable_comp_of_integrable
    (integrable_outcomeMeasure_of_continuous (continuous_sphereVec i))

private lemma integrable_dot_sample {N : ℕ} {r : Fin 3 → ℝ} (hr : ∑ j : Fin 3, r j ^ 2 ≤ 1)
    (k l : Fin N) :
    Integrable (fun x : Fin N → ℝ × ℝ => ∑ i : Fin 3, sphereVec (x k) i * sphereVec (x l) i)
      (sampleMeasure N r) := by
  have : IsProbabilityMeasure (outcomeMeasure r) := isProbabilityMeasure_outcomeMeasure hr
  have : IsProbabilityMeasure (sampleMeasure N r) := isProbabilityMeasure_sampleMeasure N hr
  by_cases hkl : k = l
  · subst hkl
    have hconst : (fun x : Fin N → ℝ × ℝ => ∑ i : Fin 3, sphereVec (x k) i * sphereVec (x k) i) =
        fun _ => (1 : ℝ) := by
      ext x
      simpa [sq] using sphereVec_normSq (x k)
    rw [hconst]
    exact integrable_const (1 : ℝ)
  · refine integrable_finsetSum Finset.univ fun i _ => ?_
    have hprod : Integrable (fun pq : (ℝ × ℝ) × (ℝ × ℝ) => sphereVec pq.1 i * sphereVec pq.2 i)
        ((outcomeMeasure r).prod (outcomeMeasure r)) :=
      (integrable_outcomeMeasure_of_continuous (continuous_sphereVec i)).mul_prod
        (integrable_outcomeMeasure_of_continuous (continuous_sphereVec i))
    exact (pair_eval_measurePreserving hr hkl).integrable_comp_of_integrable hprod

/-- Full `N`-sample unbiasedness Eq. (59) on the product measure `sampleMeasure N r`:
`E[r'ᵢ] = rᵢ` for every `N > 0` and physical Bloch vector `‖r‖₂² ≤ 1`. -/
theorem sampleMeasure_estimator_mean (N : ℕ) (hN : 0 < N) {r : Fin 3 → ℝ}
    (hr : ∑ j : Fin 3, r j ^ 2 ≤ 1) (i : Fin 3) :
    ∫ x, estimator N x i ∂(sampleMeasure N r) = r i := by
  refine integral_rescaled_mean (sampleMeasure N r) N hN
    (fun k x => sphereVec (x k) i) (r i)
    (fun k => integrable_coord_sample hr k i) (fun k => ?_)
  have hmp := eval_measurePreserving hr k
  have hpush : ∫ p, sphereVec p i ∂(outcomeMeasure r) =
      ∫ x, sphereVec (x k) i ∂(sampleMeasure N r) := by
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
      (continuous_sphereVec i).aestronglyMeasurable]
  rw [← hpush]
  exact outcomeMeasure_coord_mean hr i

/-- Eq. (61) of arXiv:0803.1946v1: for `N > 0` independent sphere outcomes of a state with Bloch
vector `r` (`‖r‖₂² ≤ 1`), `E[‖r'‖²] = (9 + (N - 1) ‖r‖²) / N`. -/
theorem sampleMeasure_estimator_normSq (N : ℕ) (hN : 0 < N) {r : Fin 3 → ℝ}
    (hr : ∑ j : Fin 3, r j ^ 2 ≤ 1) :
    ∫ x, (∑ i : Fin 3, estimator N x i ^ 2) ∂(sampleMeasure N r) =
      (9 + ((N : ℝ) - 1) * ∑ i : Fin 3, r i ^ 2) / (N : ℝ) := by
  have : IsProbabilityMeasure (outcomeMeasure r) := isProbabilityMeasure_outcomeMeasure hr
  have : IsProbabilityMeasure (sampleMeasure N r) := isProbabilityMeasure_sampleMeasure N hr
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hexpand : ∀ x : Fin N → ℝ × ℝ,
      ∑ i : Fin 3, estimator N x i ^ 2 =
        (9 / (N : ℝ) ^ 2) * ∑ k : Fin N, ∑ l : Fin N,
          ∑ i : Fin 3, sphereVec (x k) i * sphereVec (x l) i := by
    intro x
    simp only [estimator, mul_pow, ← Finset.mul_sum]
    have hcoeff : (3 / (N : ℝ)) ^ 2 = 9 / (N : ℝ) ^ 2 := by ring
    rw [hcoeff]
    congr 1
    simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
  simp_rw [hexpand]
  rw [integral_const_mul,
    integral_finsetSum Finset.univ fun k _ =>
      integrable_finsetSum Finset.univ fun l _ => integrable_dot_sample hr k l]
  have hinner : ∀ k : Fin N,
      ∫ x, (∑ l : Fin N, ∑ i : Fin 3, sphereVec (x k) i * sphereVec (x l) i)
          ∂(sampleMeasure N r) =
        1 + ((N : ℝ) - 1) * ((∑ i : Fin 3, r i ^ 2) / 9) := by
    intro k
    rw [integral_finsetSum Finset.univ fun l _ => integrable_dot_sample hr k l]
    have hpair : ∀ l : Fin N,
        ∫ x, (∑ i : Fin 3, sphereVec (x k) i * sphereVec (x l) i) ∂(sampleMeasure N r) =
          if l = k then 1 else (∑ i : Fin 3, r i ^ 2) / 9 := by
      intro l
      by_cases hlk : l = k
      · subst hlk
        simp only [↓reduceIte]
        have hone : (fun x : Fin N → ℝ × ℝ =>
            ∑ i : Fin 3, sphereVec (x l) i * sphereVec (x l) i) = fun _ => (1 : ℝ) := by
          ext x; simpa [sq] using sphereVec_normSq (x l)
        rw [hone, integral_const, smul_eq_mul, mul_one]
        simp [Measure.real, measure_univ]
      · simp only [hlk, ↓reduceIte]
        have hmp := pair_eval_measurePreserving hr (Ne.symm hlk)
        have hcont : Continuous fun pq : (ℝ × ℝ) × (ℝ × ℝ) =>
            ∑ i : Fin 3, sphereVec pq.1 i * sphereVec pq.2 i :=
          continuous_finsetSum Finset.univ fun i _ =>
            ((continuous_sphereVec i).comp continuous_fst).mul
              ((continuous_sphereVec i).comp continuous_snd)
        have hpush :
            ∫ pq : (ℝ × ℝ) × (ℝ × ℝ), (∑ i : Fin 3, sphereVec pq.1 i * sphereVec pq.2 i)
                ∂((outcomeMeasure r).prod (outcomeMeasure r)) =
              ∫ x, (∑ i : Fin 3, sphereVec (x k) i * sphereVec (x l) i)
                ∂(sampleMeasure N r) := by
          rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hcont.aestronglyMeasurable]
        rw [← hpush]
        exact eq60_pair_dot_expectation hr
    simp_rw [hpair]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
    have hcard_eq : (Finset.univ.filter (fun l : Fin N => l = k)).card = 1 := by
      have hset : Finset.univ.filter (fun l : Fin N => l = k) = {k} := by
        ext l; simp
      rw [hset, Finset.card_singleton]
    have hcard_ne : (Finset.univ.filter (fun l : Fin N => l ≠ k)).card = N - 1 := by
      have hset : Finset.univ.filter (fun l : Fin N => l ≠ k) = Finset.univ.erase k := by
        ext l; simp [Finset.mem_erase]
      rw [hset, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
    rw [hcard_eq, hcard_ne, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_one, one_mul,
      Nat.cast_sub (Nat.succ_le_of_lt hN), Nat.cast_one]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- Eq. (62) of arXiv:0803.1946v1: the density-matrix-metric variance
`V_# = (E[‖r'‖²] - ‖E[r']‖²) / 2` of the unrestricted maximal-tomography estimator equals
`(9 - ‖r₀‖²) / (2 N)` for every `N > 0` and physical Bloch vector `‖r₀‖₂² ≤ 1`. -/
theorem sampleMeasure_estimator_variance (N : ℕ) (hN : 0 < N) {r : Fin 3 → ℝ}
    (hr : ∑ j : Fin 3, r j ^ 2 ≤ 1) :
    ((∫ x, (∑ i : Fin 3, estimator N x i ^ 2) ∂(sampleMeasure N r)) -
        ∑ i : Fin 3, (∫ x, estimator N x i ∂(sampleMeasure N r)) ^ 2) / 2 =
      (9 - ∑ i : Fin 3, r i ^ 2) / (2 * (N : ℝ)) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [sampleMeasure_estimator_normSq N hN hr]
  have hmean : ∀ i : Fin 3, (∫ x, estimator N x i ∂(sampleMeasure N r)) ^ 2 = r i ^ 2 := fun i =>
    congrArg (· ^ 2) (sampleMeasure_estimator_mean N hN hr i)
  simp_rw [hmean]
  field_simp
  ring

/-- Equivalent expected squared Hilbert–Schmidt error form of Eq. (62):
`E[‖r' - r₀‖² / 2] = (9 - ‖r₀‖²) / (2 N)`. -/
theorem sampleMeasure_estimator_mse (N : ℕ) (hN : 0 < N) {r : Fin 3 → ℝ}
    (hr : ∑ j : Fin 3, r j ^ 2 ≤ 1) :
    ∫ x, (∑ i : Fin 3, (estimator N x i - r i) ^ 2) / 2 ∂(sampleMeasure N r) =
      (9 - ∑ i : Fin 3, r i ^ 2) / (2 * (N : ℝ)) := by
  have : IsProbabilityMeasure (outcomeMeasure r) := isProbabilityMeasure_outcomeMeasure hr
  have : IsProbabilityMeasure (sampleMeasure N r) := isProbabilityMeasure_sampleMeasure N hr
  have hint_est : ∀ i : Fin 3, Integrable (fun x => estimator N x i) (sampleMeasure N r) := fun i =>
    (integrable_finsetSum Finset.univ fun k _ => integrable_coord_sample hr k i).const_mul _
  have hint_normSq : Integrable (fun x => ∑ i : Fin 3, estimator N x i ^ 2) (sampleMeasure N r) := by
    have hexpand : (fun x : Fin N → ℝ × ℝ => ∑ i : Fin 3, estimator N x i ^ 2) =
        fun x => (9 / (N : ℝ) ^ 2) * ∑ k : Fin N, ∑ l : Fin N,
          ∑ i : Fin 3, sphereVec (x k) i * sphereVec (x l) i := by
      ext x
      simp only [estimator, mul_pow, ← Finset.mul_sum]
      have hcoeff : (3 / (N : ℝ)) ^ 2 = 9 / (N : ℝ) ^ 2 := by ring
      rw [hcoeff]; congr 1
      simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
    rw [hexpand]
    exact (integrable_finsetSum Finset.univ fun k _ =>
      integrable_finsetSum Finset.univ fun l _ => integrable_dot_sample hr k l).const_mul _
  have hint_cross : Integrable (fun x => 2 * ∑ i : Fin 3, r i * estimator N x i)
      (sampleMeasure N r) :=
    (integrable_finsetSum Finset.univ fun i _ => (hint_est i).const_mul (r i)).const_mul 2
  have hint_diff : Integrable
      (fun x => (∑ i : Fin 3, estimator N x i ^ 2) - 2 * ∑ i : Fin 3, r i * estimator N x i)
      (sampleMeasure N r) :=
    hint_normSq.sub hint_cross
  have hpoint : ∀ x : Fin N → ℝ × ℝ,
      (∑ i : Fin 3, (estimator N x i - r i) ^ 2) / 2 =
        (((∑ i : Fin 3, estimator N x i ^ 2) -
          2 * ∑ i : Fin 3, r i * estimator N x i) + ∑ i : Fin 3, r i ^ 2) / 2 := by
    intro x
    congr 1
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1; congr 1
    refine Finset.sum_congr rfl fun i _ => by ring
  simp_rw [hpoint]
  rw [integral_div]
  rw [integral_add hint_diff (integrable_const _),
    integral_sub hint_normSq hint_cross, integral_const_mul,
    integral_finsetSum Finset.univ fun i _ => (hint_est i).const_mul (r i)]
  simp_rw [integral_const_mul, sampleMeasure_estimator_mean N hN hr]
  rw [integral_const, smul_eq_mul]
  have huniv : (sampleMeasure N r).real Set.univ = 1 := by
    simp [Measure.real, measure_univ]
  rw [huniv, one_mul, sampleMeasure_estimator_normSq N hN hr]
  have hsq : ∑ i : Fin 3, r i * r i = ∑ i : Fin 3, r i ^ 2 :=
    Finset.sum_congr rfl fun i _ => (sq (r i)).symm
  rw [hsq]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  field_simp
  ring

end QatlibQuantumMeasurement.Papers.Tasnadi08
