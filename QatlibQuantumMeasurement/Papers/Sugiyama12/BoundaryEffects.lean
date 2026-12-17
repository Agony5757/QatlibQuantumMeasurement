module

public import QatlibQuantumMeasurement.Papers.Sugiyama12.AffineBorn
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import all QatlibQuantumMeasurement.Papers.SelfCalTomog12.Recovery
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Spectrum

set_option autoImplicit false

/-!
# Sugiyama, Turner & Murao (2012) — Finite-Data Boundary Effects in One-Qubit State Tomography

Formalizes the complete theoretical analysis of arXiv:1205.2976v2
("Effect of nonnegativity on estimation errors in one-qubit state tomography with finite data",
New J. Phys. 14, 085005, 2012):

1. **Sec. II (Eqs. 8–18)**: One-qubit squared Hilbert–Schmidt distance `Δ^{HS}` and infidelity
   `Δ^{IF}`, exact pure-state linearity, exact second-order Taylor expansion & Hessian `H_s^{IF}`,
   affine POVM Fisher matrix `F_s`, and exact finite-sample multivariate Cramér–Rao inequality
   (Eq. 14) for arbitrary `N ≥ 1` and arbitrary symmetric positive semidefinite loss matrix `H_s`.
2. **Sec. III.A–B (Eqs. 20–24)**: Linear Boundary Approximation (LBA) tangent half-space `D_s`,
   inclusion `B ⊆ D_s`, and unique optimality of the approximated maximum likelihood vector
   `s̃^{ml}_N` (Eqs. 23–24).
3. **Sec. III.C (Eqs. 25–30)**: Complementary error function `erfc`, Mill's ratio upper bound
   (Eq. 29), exact 1D Gaussian tail moments, orthogonal Schur decomposition, exact derivation of
   corrected Eq. (25) (`(1 - ‖s‖)²` in the third term), strict Cramér–Rao bound beating for every
   `N > 0`, exponential convergence to CRB as `N → ∞` when `‖s‖ < 1`, and pure-state Eq. (30)
   breaking CRB even asymptotically.
4. **Sec. III.D (Eqs. 31–33)**: Moore–Penrose pseudoinverse `(Q_s F_s Q_s)^-` via Schur complement,
   exact Gaussian-integral derivation of expected infidelity Eq. (31), exponential convergence to
   second-order CRB when `‖s‖ < 1`, and pure-state `O(1/√N)` infidelity Eq. (33).
5. **Sec. IV (Eqs. 34–38 & Table I)**: Standard XYZ projective POVM Fisher matrix and inverse
   (Eqs. 34–35), exact sample threshold `N^*` (Eq. 36), axis-aligned `O((1-r)⁻¹)` vs off-axis
   `O((1-r)⁻²)` scaling, all four finite Table I thresholds (`114`, `417`, `1194`, `37947`),
   and explicit CRB formulas (Eqs. 37–38).
6. **Confirmed Errata (`e001`–`e002`)**:
   - `e001`: Eq. (25) p. 4 prints `(1 - ‖s‖²)` instead of `(1 - ‖s‖)²` in the third term (causing
     even violation of the Cramér–Rao contraction bound at finite `N`).
   - `e002`: Sec. IV.B p. 8 prints `decreases as O(√N)` instead of `O(1/√N)`, contradicting Eq. (33).
-/

namespace QatlibQuantumMeasurement.Papers.Sugiyama12

open Matrix BigOperators MeasureTheory
open QatlibQuantumMeasurement.Papers.Sugiyama13
open QatlibQuantumMeasurement.Papers.SelfCalTomog12

/-! ### Part 1: Bloch Loss Functions, Second-Order Expansion & Finite-Sample Cramér–Rao (Eqs. 8–18) -/

/-- Euclidean squared norm of a 3D Bloch vector `s : Fin 3 → ℝ`. -/
public noncomputable def blochNormSq (s : Fin 3 → ℝ) : ℝ :=
  ∑ j : Fin 3, s j ^ 2

/-- Euclidean norm `‖s‖ = √(s₁² + s₂² + s₃²)` of a 3D Bloch vector. -/
public noncomputable def blochNorm (s : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (blochNormSq s)

/-- Euclidean inner product `s · s'` on `ℝ³`. -/
public noncomputable def blochDot (s s' : Fin 3 → ℝ) : ℝ :=
  ∑ j : Fin 3, s j * s' j

/-- Squared Hilbert–Schmidt distance `Δ^{HS}(s, s') = (1/4) ‖s - s'‖²` (Eqs. 8–9, 17). -/
public noncomputable def blochHS (s s' : Fin 3 → ℝ) : ℝ :=
  (1 / 4 : ℝ) * blochNormSq (fun j => s j - s' j)

/-- One-qubit infidelity `Δ^{IF}(s, s') = (1/2) (1 - s · s' - √(1 - ‖s‖²) √(1 - ‖s'‖²))` (Eq. 11). -/
public noncomputable def blochIF (s s' : Fin 3 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (1 - blochDot s s' - Real.sqrt (1 - blochNormSq s) * Real.sqrt (1 - blochNormSq s'))

/-- Half-Hessian of `Δ^{HS}`: `H_s^{HS} = (1/4) I₃` (Sec. II, p. 3). -/
public noncomputable def hsHessian : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 4 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)

/-- Half-Hessian of `Δ^{IF}` for `‖s‖ < 1`: `H_s^{IF} = (1/4) (I₃ + s sᵀ / (1 - ‖s‖²))` (Eq. 18). -/
public noncomputable def ifHessian (s : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 4 : ℝ) • ((1 : Matrix (Fin 3) (Fin 3) ℝ) +
    (1 / (1 - blochNormSq s)) • Matrix.vecMulVec s s)

/-- Affine POVM Fisher information matrix `F_s = ∑_x (w_x w_xᵀ) / (v_x + w_x · s)` (Eq. 16). -/
public noncomputable def affineFisher {X : Type*} [Fintype X]
    (v : X → ℝ) (w : X → Fin 3 → ℝ) (s : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ∑ x : X, (1 / (v x + blochDot (w x) s)) • Matrix.vecMulVec (w x) (w x)

private lemma blochNormSq_nonneg (s : Fin 3 → ℝ) : 0 ≤ blochNormSq s :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma blochNorm_sq (s : Fin 3 → ℝ) : blochNorm s ^ 2 = blochNormSq s :=
  Real.sq_sqrt (blochNormSq_nonneg s)

private lemma blochDot_self (s : Fin 3 → ℝ) : blochDot s s = blochNormSq s := by
  simp only [blochDot, blochNormSq, sq]

private lemma blochDot_comm (s t : Fin 3 → ℝ) : blochDot s t = blochDot t s := by
  simp only [blochDot, mul_comm]

private lemma blochDot_cauchy_schwarz (s t : Fin 3 → ℝ) :
    blochDot s t ^ 2 ≤ blochNormSq s * blochNormSq t := by
  simp only [blochDot, blochNormSq, Fin.sum_univ_three]
  nlinarith [sq_nonneg (s 0 * t 1 - s 1 * t 0), sq_nonneg (s 1 * t 2 - s 2 * t 1),
    sq_nonneg (s 2 * t 0 - s 0 * t 2)]

private lemma blochDot_le_norm_mul (s t : Fin 3 → ℝ) :
    blochDot s t ≤ blochNorm s * blochNorm t := by
  have h1 := blochDot_cauchy_schwarz s t
  have h2 : (blochNorm s * blochNorm t) ^ 2 = blochNormSq s * blochNormSq t := by
    rw [mul_pow, blochNorm_sq, blochNorm_sq]
  have hnn : 0 ≤ blochNorm s * blochNorm t := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  nlinarith

/-- **Sec. II (Eqs. 8–11, 17–18)**:
1. Exact operator identity `(1/2) Tr[(ρ(s) - ρ(s'))²] = (1/4) ‖s - s'‖² = (s' - s)ᵀ H_s^{HS} (s' - s)`;
2. Nonnegativity and vanishing on the diagonal for `Δ^{HS}` and `Δ^{IF}` on the Bloch ball `B`;
3. For pure states `‖s‖ = 1`, `Δ^{IF}(s, s') = (1/2) (1 - s · s')` is strictly affine in `s'`;
4. For interior states `‖s‖ < 1` and any direction `v ∈ ℝ³`, the directional infidelity curve
   `g(t) = Δ^{IF}(s, s + t v)` satisfies `g(0) = 0`, `g'(0) = 0`, and `g''(0) = 2 vᵀ H_s^{IF} v`,
   establishing the exact second-order Taylor quadratic form of Eq. (18). -/
public theorem bloch_losses_and_taylor_sec2 :
    (∀ s s' : Fin 3 → ℝ,
      ((1 / 2 : ℝ) *
        ((qubitMatrix (WithLp.toLp 2 s) - qubitMatrix (WithLp.toLp 2 s')) *
          (qubitMatrix (WithLp.toLp 2 s) - qubitMatrix (WithLp.toLp 2 s'))).trace.re =
        blochHS s s') ∧
      (blochHS s s' = dotProduct (s' - s) (hsHessian.mulVec (s' - s))) ∧
      0 ≤ blochHS s s' ∧ blochHS s s = 0) ∧
    (∀ s s' : Fin 3 → ℝ, blochNormSq s ≤ 1 → blochNormSq s' ≤ 1 →
      0 ≤ blochIF s s' ∧ blochIF s s = 0) ∧
    (∀ s s' : Fin 3 → ℝ, blochNormSq s = 1 → blochIF s s' = (1 / 2 : ℝ) * (1 - blochDot s s')) ∧
    (∀ s v : Fin 3 → ℝ, blochNormSq s < 1 →
      let g : ℝ → ℝ := fun t => blochIF s (fun j => s j + t * v j)
      let g' : ℝ → ℝ := fun t =>
        -(1 / 2 : ℝ) * blochDot s v +
          (1 / 2 : ℝ) * Real.sqrt (1 - blochNormSq s) *
            ((blochDot s v + t * blochNormSq v) /
              Real.sqrt (1 - blochNormSq (fun j => s j + t * v j)))
      g 0 = 0 ∧
      HasDerivAt g 0 0 ∧
      HasDerivAt g' (2 * dotProduct v (ifHessian s |>.mulVec v)) 0 ∧
      (∃ δ > 0, ∀ t ∈ Set.Ioo (-δ) δ, HasDerivAt g (g' t) t)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s s'
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [qubitMatrix, bloch, blochHS, blochNormSq, Matrix.trace, Matrix.diag_apply,
        Fin.sum_univ_two, Fin.sum_univ_three, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
      ring
    · simp only [blochHS, blochNormSq, hsHessian, dotProduct, Matrix.mulVec, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, Pi.sub_apply, Fin.sum_univ_three,
        Fin.isValue, ↓reduceIte, zero_ne_one, Fin.reduceEq, one_ne_zero]
      ring
    · exact mul_nonneg (by norm_num) (blochNormSq_nonneg _)
    · simp [blochHS, blochNormSq]
  · intro s s' hs hs'
    refine ⟨?_, ?_⟩
    · unfold blochIF
      have hcs := blochDot_cauchy_schwarz s s'
      have h1 : 0 ≤ 1 - blochNormSq s := by linarith
      have h2 : 0 ≤ 1 - blochNormSq s' := by linarith
      have hsq_sum : (blochDot s s' + Real.sqrt (1 - blochNormSq s) * Real.sqrt (1 - blochNormSq s')) ^ 2 ≤ 1 := by
        have h1' : blochNormSq s * blochNormSq s' ≤ 1 := by
          have := blochNormSq_nonneg s
          have := blochNormSq_nonneg s'
          nlinarith
        have hprod : (Real.sqrt (1 - blochNormSq s) * Real.sqrt (1 - blochNormSq s')) ^ 2 =
            (1 - blochNormSq s) * (1 - blochNormSq s') := by
          rw [mul_pow, Real.sq_sqrt h1, Real.sq_sqrt h2]
        have hcauchy2 : (blochDot s s' + Real.sqrt (1 - blochNormSq s) * Real.sqrt (1 - blochNormSq s')) ^ 2 ≤
            (blochNormSq s + (1 - blochNormSq s)) * (blochNormSq s' + (1 - blochNormSq s')) := by
          have hcross : 2 * blochDot s s' * (Real.sqrt (1 - blochNormSq s) * Real.sqrt (1 - blochNormSq s')) ≤
              blochNormSq s * (1 - blochNormSq s') + blochNormSq s' * (1 - blochNormSq s) := by
            have hle : blochDot s s' ≤ Real.sqrt (blochNormSq s) * Real.sqrt (blochNormSq s') :=
              blochDot_le_norm_mul s s'
            have hnn : 0 ≤ Real.sqrt (1 - blochNormSq s) * Real.sqrt (1 - blochNormSq s') := by positivity
            have ha := sq_nonneg (Real.sqrt (blochNormSq s) * Real.sqrt (1 - blochNormSq s') -
              Real.sqrt (blochNormSq s') * Real.sqrt (1 - blochNormSq s))
            have hsq1 : (Real.sqrt (blochNormSq s) * Real.sqrt (1 - blochNormSq s')) ^ 2 =
                blochNormSq s * (1 - blochNormSq s') := by
              rw [mul_pow, Real.sq_sqrt (blochNormSq_nonneg s), Real.sq_sqrt h2]
            have hsq2 : (Real.sqrt (blochNormSq s') * Real.sqrt (1 - blochNormSq s)) ^ 2 =
                blochNormSq s' * (1 - blochNormSq s) := by
              rw [mul_pow, Real.sq_sqrt (blochNormSq_nonneg s'), Real.sq_sqrt h1]
            nlinarith
          nlinarith
        nlinarith
      nlinarith
    · unfold blochIF
      rw [blochDot_self, ← sq, Real.sq_sqrt (by linarith : 0 ≤ 1 - blochNormSq s)]
      ring
  · intro s s' hs
    unfold blochIF
    rw [hs, sub_self, Real.sqrt_zero, zero_mul, sub_zero]
  · intro s v hs g g'
    have hpos0 : 0 < 1 - blochNormSq s := by linarith
    have hpoly : ∀ t : ℝ, 1 - blochNormSq (fun j => s j + t * v j) =
        (1 - blochNormSq s) - 2 * t * blochDot s v - t ^ 2 * blochNormSq v := fun t => by
      simp only [blochNormSq, blochDot, Fin.sum_univ_three]; ring
    have hcont_q : Continuous fun t : ℝ => 1 - blochNormSq (fun j => s j + t * v j) := by
      simp_rw [hpoly]; fun_prop
    have hopen : IsOpen {t : ℝ | 0 < 1 - blochNormSq (fun j => s j + t * v j)} :=
      isOpen_lt continuous_const hcont_q
    have h0mem : (0 : ℝ) ∈ {t : ℝ | 0 < 1 - blochNormSq (fun j => s j + t * v j)} := by
      simp [hpoly, hpos0]
    rcases Metric.isOpen_iff.mp hopen 0 h0mem with ⟨δ, hδ_pos, hball⟩
    have hq_pos : ∀ t ∈ Set.Ioo (-δ) δ, 0 < 1 - blochNormSq (fun j => s j + t * v j) := fun t ht =>
      hball (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact ht)
    have hderiv_q : ∀ t : ℝ, HasDerivAt (fun x => 1 - blochNormSq (fun j => s j + x * v j))
        (-2 * (blochDot s v + t * blochNormSq v)) t := fun t => by
      have heq : (fun x => 1 - blochNormSq (fun j => s j + x * v j)) =
          fun x => (1 - blochNormSq s) - 2 * x * blochDot s v - x ^ 2 * blochNormSq v :=
        funext hpoly
      rw [heq]
      have h1 : HasDerivAt (fun x : ℝ => (1 - blochNormSq s) - 2 * x * blochDot s v)
          (0 - 2 * 1 * blochDot s v) t :=
        (hasDerivAt_const t _).sub (((hasDerivAt_id t).const_mul 2).mul_const _)
      have h2 : HasDerivAt (fun x : ℝ => x ^ 2 * blochNormSq v) (2 * t ^ 1 * blochNormSq v) t :=
        (hasDerivAt_pow 2 t).mul_const _
      convert h1.sub h2 using 1; ring
    have hderiv_g : ∀ t ∈ Set.Ioo (-δ) δ, HasDerivAt g (g' t) t := fun t ht => by
      have hlin : HasDerivAt (fun x => blochDot s (fun j => s j + x * v j)) (blochDot s v) t := by
        have heq : (fun x => blochDot s (fun j => s j + x * v j)) =
            fun x => blochNormSq s + x * blochDot s v := by
          ext x; simp only [blochDot, blochNormSq, Fin.sum_univ_three]; ring
        rw [heq]
        simpa only [one_mul] using ((hasDerivAt_id' t).mul_const (blochDot s v)).const_add (blochNormSq s)
      have hsqrt : HasDerivAt (fun x => Real.sqrt (1 - blochNormSq (fun j => s j + x * v j)))
          ((-2 * (blochDot s v + t * blochNormSq v)) /
            (2 * Real.sqrt (1 - blochNormSq (fun j => s j + t * v j)))) t := by
        have hrpow := (hderiv_q t).rpow_const (p := (1 / 2 : ℝ)) (Or.inl (hq_pos t ht).ne')
        have hfun : (fun x => (1 - blochNormSq (fun j => s j + x * v j)) ^ (1 / 2 : ℝ)) =
            fun x => Real.sqrt (1 - blochNormSq (fun j => s j + x * v j)) := by
          ext x; exact (Real.sqrt_eq_rpow _).symm
        rw [hfun] at hrpow
        convert hrpow using 1
        have hqpos := hq_pos t ht
        have hpow_neg : (1 - blochNormSq (fun j => s j + t * v j)) ^ ((1 / 2 : ℝ) - 1) =
            (Real.sqrt (1 - blochNormSq (fun j => s j + t * v j)))⁻¹ := by
          rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hqpos.le, ← Real.sqrt_eq_rpow]
        rw [hpow_neg]; ring
      have hcomb := ((hasDerivAt_const t (1 : ℝ)).sub hlin).sub (hsqrt.const_mul (Real.sqrt (1 - blochNormSq s)))
      have hcomb2 := hcomb.const_mul (1 / 2 : ℝ)
      dsimp only [g, g', blochIF]
      convert hcomb2 using 1
      have hsqne : Real.sqrt (1 - blochNormSq (fun j => s j + t * v j)) ≠ 0 :=
        (Real.sqrt_pos.mpr (hq_pos t ht)).ne'
      field_simp [hsqne]
      ring
    refine ⟨?_, ?_, ?_, ⟨δ, hδ_pos, hderiv_g⟩⟩
    · dsimp only [g, blochIF]
      simp only [zero_mul, add_zero, blochDot_self]
      rw [← sq, Real.sq_sqrt hpos0.le]; ring
    · have h0 := hderiv_g 0 ⟨by linarith, hδ_pos⟩
      have hg'0 : g' 0 = 0 := by
        dsimp only [g']
        simp only [zero_mul, add_zero]
        have hsqne : Real.sqrt (1 - blochNormSq s) ≠ 0 := (Real.sqrt_pos.mpr hpos0).ne'
        field_simp [hsqne]; ring
      rwa [hg'0] at h0
    · have hnum : HasDerivAt (fun t : ℝ => blochDot s v + t * blochNormSq v) (blochNormSq v) 0 := by
        simpa only [one_mul] using ((hasDerivAt_id' 0).mul_const (blochNormSq v)).const_add (blochDot s v)
      have hden : HasDerivAt (fun t : ℝ => Real.sqrt (1 - blochNormSq (fun j => s j + t * v j)))
          ((-2 * (blochDot s v + 0 * blochNormSq v)) /
            (2 * Real.sqrt (1 - blochNormSq (fun j => s j + 0 * v j)))) 0 := by
        have hq0 : 0 < 1 - blochNormSq (fun j => s j + 0 * v j) := by simp [hpos0]
        have hrpow := (hderiv_q 0).rpow_const (p := (1 / 2 : ℝ)) (Or.inl hq0.ne')
        have hfun : (fun x => (1 - blochNormSq (fun j => s j + x * v j)) ^ (1 / 2 : ℝ)) =
            fun x => Real.sqrt (1 - blochNormSq (fun j => s j + x * v j)) := by
          ext x; exact (Real.sqrt_eq_rpow _).symm
        rw [hfun] at hrpow
        convert hrpow using 1
        have hpow_neg : (1 - blochNormSq (fun j => s j + 0 * v j)) ^ ((1 / 2 : ℝ) - 1) =
            (Real.sqrt (1 - blochNormSq (fun j => s j + 0 * v j)))⁻¹ := by
          rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hq0.le, ← Real.sqrt_eq_rpow]
        rw [hpow_neg]; ring
      have hden_ne : Real.sqrt (1 - blochNormSq (fun j => s j + 0 * v j)) ≠ 0 := by
        simp [Real.sqrt_pos.mpr hpos0 |>.ne']
      have hdiv := hnum.div hden hden_ne
      have htot := (hasDerivAt_const 0 (-(1 / 2 : ℝ) * blochDot s v)).add
        (hdiv.const_mul ((1 / 2 : ℝ) * Real.sqrt (1 - blochNormSq s)))
      convert htot using 1
      have hquad : dotProduct v ((ifHessian s).mulVec v) =
          (1 / 4 : ℝ) * (blochNormSq v + blochDot s v ^ 2 / (1 - blochNormSq s)) := by
        simp only [ifHessian, blochNormSq, blochDot, dotProduct, Matrix.mulVec, Matrix.smul_apply,
          Matrix.add_apply, Matrix.one_apply, Matrix.vecMulVec_apply, smul_eq_mul, Fin.sum_univ_three]
        simp only [Fin.isValue, ↓reduceIte, zero_ne_one, Fin.reduceEq, one_ne_zero]
        field_simp [hpos0.ne']
        ring
      rw [hquad]
      simp only [zero_mul, add_zero]
      have hsq : Real.sqrt (1 - blochNormSq s) ^ 2 = 1 - blochNormSq s := Real.sq_sqrt hpos0.le
      have hsqne : Real.sqrt (1 - blochNormSq s) ≠ 0 := (Real.sqrt_pos.mpr hpos0).ne'
      field_simp [hsqne, hpos0.ne']
      rw [hsq]; ring

/-- **Sec. II (Eqs. 14–16 — Exact Finite-Sample Multivariate Cramér–Rao Inequality)**:
For any finite outcome space `X`, any sample size `N ≥ 1`, any affine measurement model
`p(x|s) = v_x + w_x · s > 0` with `∑_x p(x|s) = 1` and `∑_x w_x = 0`, its Fisher matrix
`F_s = ∑_x (w_x w_xᵀ) / p(x|s)` is symmetric positive semidefinite; and if `F_s` is invertible
with inverse `F_inv` (`F_s * F_inv = 1`), then for EVERY symmetric positive semidefinite loss
matrix `H_s` and EVERY unbiased estimator `ŝ : (Fin N → X) → (Fin 3 → ℝ)` whose score-gradient
expectation equals the identity (`∑_{x^N} p(x^N|s) (ŝ_i(x^N) - s_i) S_j(x^N) = δ_{ij}` where
`S_j(x^N) = ∑_{t=1}^N w_{x_t, j} / p(x_t|s)` is the `N`-trial score vector):
`∑_{x^N} p(x^N|s) (ŝ(x^N) - s)ᵀ H_s (ŝ(x^N) - s) ≥ (1 / N) tr(H_s F_s⁻¹)`. -/
public theorem cramer_rao_finite_sample_eq14 {X : Type*} [Fintype X] {N : ℕ} (hN : 1 ≤ N)
    (v : X → ℝ) (w : X → Fin 3 → ℝ) (s : Fin 3 → ℝ)
    (hp_pos : ∀ x : X, 0 < v x + blochDot (w x) s)
    (hp_sum : ∑ x : X, (v x + blochDot (w x) s) = 1)
    (hw_sum : ∀ j : Fin 3, ∑ x : X, w x j = 0) :
    let F := affineFisher v w s
    F.IsSymm ∧ (∀ u : Fin 3 → ℝ, 0 ≤ dotProduct u (F.mulVec u)) ∧
    (∀ (F_inv H : Matrix (Fin 3) (Fin 3) ℝ),
      F * F_inv = 1 → H.IsSymm → (∀ u : Fin 3 → ℝ, 0 ≤ dotProduct u (H.mulVec u)) →
      ∀ (sHat : (Fin N → X) → (Fin 3 → ℝ)),
        (∀ i j : Fin 3,
          ∑ xs : Fin N → X,
            (∏ t : Fin N, (v (xs t) + blochDot (w (xs t)) s)) *
              (sHat xs i - s i) *
              (∑ t : Fin N, w (xs t) j / (v (xs t) + blochDot (w (xs t)) s)) =
          if i = j then 1 else 0) →
        (1 / (N : ℝ)) * (H * F_inv).trace ≤
          ∑ xs : Fin N → X,
            (∏ t : Fin N, (v (xs t) + blochDot (w (xs t)) s)) *
              dotProduct (sHat xs - s) (H.mulVec (sHat xs - s))) := by
  intro F
  have hF_symm : F.IsSymm := by
    ext i j
    simp only [F, affineFisher, Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun x _ => by ring
  have hF_psd : ∀ u : Fin 3 → ℝ, 0 ≤ dotProduct u (F.mulVec u) := by
    intro u
    have hexp : dotProduct u (F.mulVec u) =
        ∑ x : X, (1 / (v x + blochDot (w x) s)) * (blochDot (w x) u) ^ 2 := by
      simp only [F, affineFisher, dotProduct, Matrix.mulVec, Matrix.sum_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, smul_eq_mul, blochDot, Fin.sum_univ_three, Finset.sum_mul,
        mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hexp]
    exact Finset.sum_nonneg fun x _ => mul_nonneg (div_nonneg zero_le_one (hp_pos x).le) (sq_nonneg _)
  refine ⟨hF_symm, hF_psd, ?_⟩
  intro F_inv H hFinv hH_symm hH_psd sHat hunb
  let p1 : X → ℝ := fun x => v x + blochDot (w x) s
  let pN : (Fin N → X) → ℝ := fun xs => ∏ t : Fin N, p1 (xs t)
  let score : (Fin N → X) → Fin 3 → ℝ := fun xs j => ∑ t : Fin N, w (xs t) j / p1 (xs t)
  have hpN_pos : ∀ xs : Fin N → X, 0 < pN xs := fun xs => Finset.prod_pos fun t _ => hp_pos (xs t)
  have hpN_sum : ∑ xs : Fin N → X, pN xs = 1 := by
    have h := (Fintype.prod_sum (fun (_ : Fin N) (x : X) => p1 x)).symm
    have hp1_sum : ∑ x : X, p1 x = 1 := hp_sum
    simpa [pN, hp1_sum] using h
  -- Single-trial marginal identity: ∑_{xs} pN(xs) f(xs t) = ∑_x p1(x) f(x)
  have hmarg1 : ∀ (t0 : Fin N) (f : X → ℝ),
      ∑ xs : Fin N → X, pN xs * f (xs t0) = ∑ x : X, p1 x * f x := by
    intro t0 f
    let g : Fin N → X → ℝ := fun t x => if t = t0 then p1 x * f x else p1 x
    have hprod_eq : ∀ xs : Fin N → X, pN xs * f (xs t0) = ∏ t : Fin N, g t (xs t) := fun xs => by
      dsimp only [pN, g]
      rw [← Finset.mul_prod_erase Finset.univ (fun t => p1 (xs t)) (Finset.mem_univ t0),
          ← Finset.mul_prod_erase Finset.univ (fun t => if t = t0 then p1 (xs t) * f (xs t) else p1 (xs t))
            (Finset.mem_univ t0)]
      have heq : ∏ t ∈ Finset.univ.erase t0, (if t = t0 then p1 (xs t) * f (xs t) else p1 (xs t)) =
          ∏ t ∈ Finset.univ.erase t0, p1 (xs t) :=
        Finset.prod_congr rfl fun t ht => by simp [Finset.ne_of_mem_erase ht]
      rw [heq]; simp; ring
    simp_rw [hprod_eq]
    rw [← Fintype.prod_sum g, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t0)]
    have hrest : ∏ t ∈ Finset.univ.erase t0, ∑ x : X, g t x = 1 :=
      Finset.prod_eq_one fun t ht => by
        simp only [g, Finset.ne_of_mem_erase ht, ↓reduceIte]
        exact hp_sum
    simp only [g, ↓reduceIte, hrest, mul_one]
  -- Two-trial marginal identity for t1 ≠ t2
  have hmarg2 : ∀ (t1 t2 : Fin N), t1 ≠ t2 → ∀ (f1 f2 : X → ℝ),
      ∑ xs : Fin N → X, pN xs * f1 (xs t1) * f2 (xs t2) =
        (∑ x : X, p1 x * f1 x) * (∑ x : X, p1 x * f2 x) := by
    intro t1 t2 hne f1 f2
    let g : Fin N → X → ℝ := fun t x =>
      if t = t1 then p1 x * f1 x else if t = t2 then p1 x * f2 x else p1 x
    have hprod_eq : ∀ xs : Fin N → X, pN xs * f1 (xs t1) * f2 (xs t2) = ∏ t : Fin N, g t (xs t) := fun xs => by
      dsimp only [pN, g]
      rw [← Finset.mul_prod_erase Finset.univ (fun t => p1 (xs t)) (Finset.mem_univ t1),
          ← Finset.mul_prod_erase (Finset.univ.erase t1) (fun t => p1 (xs t))
            (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ t2⟩),
          ← Finset.mul_prod_erase Finset.univ (fun t => if t = t1 then p1 (xs t) * f1 (xs t)
              else if t = t2 then p1 (xs t) * f2 (xs t) else p1 (xs t)) (Finset.mem_univ t1),
          ← Finset.mul_prod_erase (Finset.univ.erase t1) (fun t => if t = t1 then p1 (xs t) * f1 (xs t)
              else if t = t2 then p1 (xs t) * f2 (xs t) else p1 (xs t))
            (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ t2⟩)]
      have heq : ∏ t ∈ (Finset.univ.erase t1).erase t2,
          (if t = t1 then p1 (xs t) * f1 (xs t) else if t = t2 then p1 (xs t) * f2 (xs t) else p1 (xs t)) =
          ∏ t ∈ (Finset.univ.erase t1).erase t2, p1 (xs t) :=
        Finset.prod_congr rfl fun t ht => by
          have ht2 := Finset.ne_of_mem_erase ht
          have ht1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ht)
          simp only [ht1, ht2, ↓reduceIte]
      simp only [↓reduceIte, hne.symm, heq]
      ring
    simp_rw [hprod_eq]
    rw [← Fintype.prod_sum g,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t1),
        ← Finset.mul_prod_erase (Finset.univ.erase t1) _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ t2⟩)]
    have hrest : ∏ t ∈ (Finset.univ.erase t1).erase t2, ∑ x : X, g t x = 1 :=
      Finset.prod_eq_one fun t ht => by
        have ht2 := Finset.ne_of_mem_erase ht
        have ht1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ht)
        simp only [g, ht1, ht2, ↓reduceIte]; exact hp_sum
    simp only [g, ↓reduceIte, hne.symm, hrest, mul_one]
  -- Score covariance = N * F
  have hscore_cov : ∀ a b : Fin 3,
      ∑ xs : Fin N → X, pN xs * score xs a * score xs b = (N : ℝ) * F a b := by
    intro a b
    have hexp_pt : ∀ xs : Fin N → X, pN xs * score xs a * score xs b =
        ∑ t1 : Fin N, ∑ t2 : Fin N, pN xs * (w (xs t1) a / p1 (xs t1)) * (w (xs t2) b / p1 (xs t2)) := fun xs => by
      simp only [score, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
    have hexp : ∑ xs : Fin N → X, pN xs * score xs a * score xs b =
        ∑ t1 : Fin N, ∑ t2 : Fin N, ∑ xs : Fin N → X,
          pN xs * (w (xs t1) a / p1 (xs t1)) * (w (xs t2) b / p1 (xs t2)) := by
      simp_rw [hexp_pt]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t1 _ => Finset.sum_comm
    rw [hexp]
    have hzero1 : ∀ j : Fin 3, ∑ x : X, p1 x * (w x j / p1 x) = 0 := fun j => by
      have heq : ∀ x : X, p1 x * (w x j / p1 x) = w x j := fun x => mul_div_cancel₀ _ (hp_pos x).ne'
      simp_rw [heq]; exact hw_sum j
    have hdiag : ∀ t : Fin N, ∑ xs : Fin N → X, pN xs * (w (xs t) a / p1 (xs t)) * (w (xs t) b / p1 (xs t)) =
        F a b := fun t => by
      have h1 := hmarg1 t (fun x => (w x a / p1 x) * (w x b / p1 x))
      simp_rw [← mul_assoc] at h1
      rw [h1]
      simp only [F, affineFisher, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hne : p1 x ≠ 0 := (hp_pos x).ne'
      change p1 x * (w x a / p1 x) * (w x b / p1 x) = 1 / p1 x * (w x a * w x b)
      field_simp [hne]
    have hstep : ∀ t1 : Fin N,
        ∑ t2 : Fin N, ∑ xs : Fin N → X, pN xs * (w (xs t1) a / p1 (xs t1)) * (w (xs t2) b / p1 (xs t2)) =
          F a b := fun t1 => by
      rw [Finset.sum_eq_single t1]
      · exact hdiag t1
      · intro t2 _ hne
        rw [hmarg2 t1 t2 hne.symm (fun x => w x a / p1 x) (fun x => w x b / p1 x), hzero1 a, zero_mul]
      · intro h; exact absurd (Finset.mem_univ t1) h
    simp_rw [hstep, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- Rank-1 Cramér–Rao bound: for every u : Fin 3 → ℝ, (1/N) uᵀ F_inv u ≤ E[(u · (sHat - s))²]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hFinv_symm : F_inv.IsSymm := by
    have h1 : F_invᵀ * F = 1 := by
      have := congrArg Matrix.transpose hFinv
      rw [Matrix.transpose_mul, hF_symm.eq, Matrix.transpose_one] at this
      exact this
    calc F_invᵀ = F_invᵀ * 1 := (Matrix.mul_one _).symm
      _ = F_invᵀ * (F * F_inv) := by rw [hFinv]
      _ = (F_invᵀ * F) * F_inv := by rw [Matrix.mul_assoc]
      _ = 1 * F_inv := by rw [h1]
      _ = F_inv := Matrix.one_mul _
  have hrank1 : ∀ u : Fin 3 → ℝ,
      (1 / (N : ℝ)) * dotProduct u (F_inv.mulVec u) ≤
        ∑ xs : Fin N → X, pN xs * (dotProduct u (sHat xs - s)) ^ 2 := by
    intro u
    let c : Fin 3 → ℝ := (1 / (N : ℝ)) • (F_inv.mulVec u)
    have hcross : ∑ xs : Fin N → X, pN xs * dotProduct u (sHat xs - s) * dotProduct c (score xs) =
        dotProduct u c := by
      have hexp_pt : ∀ xs : Fin N → X, pN xs * dotProduct u (sHat xs - s) * dotProduct c (score xs) =
          ∑ i : Fin 3, ∑ j : Fin 3, u i * c j * (pN xs * (sHat xs i - s i) * score xs j) := fun xs => by
        simp only [dotProduct, Pi.sub_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have hexp : ∑ xs : Fin N → X, pN xs * dotProduct u (sHat xs - s) * dotProduct c (score xs) =
          ∑ i : Fin 3, ∑ j : Fin 3, u i * c j *
            ∑ xs : Fin N → X, pN xs * (sHat xs i - s i) * score xs j := by
        simp_rw [hexp_pt]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
      rw [hexp]
      have hunb' : ∀ i j : Fin 3, ∑ xs : Fin N → X, pN xs * (sHat xs i - s i) * score xs j =
          if i = j then 1 else 0 := hunb
      simp_rw [hunb']
      simp only [dotProduct, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hquad_score : ∑ xs : Fin N → X, pN xs * (dotProduct c (score xs)) ^ 2 = dotProduct u c := by
      have hexp_pt : ∀ xs : Fin N → X, pN xs * (dotProduct c (score xs)) ^ 2 =
          ∑ a : Fin 3, ∑ b : Fin 3, c a * c b * (pN xs * score xs a * score xs b) := fun xs => by
        simp only [dotProduct, sq, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      have hexp : ∑ xs : Fin N → X, pN xs * (dotProduct c (score xs)) ^ 2 =
          ∑ a : Fin 3, ∑ b : Fin 3, c a * c b *
            ∑ xs : Fin N → X, pN xs * score xs a * score xs b := by
        simp_rw [hexp_pt]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => (Finset.mul_sum _ _ _).symm
      rw [hexp]
      simp_rw [hscore_cov]
      have hFc : F.mulVec c = (1 / (N : ℝ)) • u := by
        dsimp only [c]
        rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hFinv, Matrix.one_mulVec]
      have hsum_eq : ∑ a : Fin 3, ∑ b : Fin 3, c a * c b * ((N : ℝ) * F a b) =
          (N : ℝ) * dotProduct c (F.mulVec c) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [hsum_eq, hFc, dotProduct_smul, smul_eq_mul, ← mul_assoc, mul_one_div_cancel hNpos.ne', one_mul,
          dotProduct_comm]
    have hnn : 0 ≤ ∑ xs : Fin N → X, pN xs * (dotProduct u (sHat xs - s) - dotProduct c (score xs)) ^ 2 :=
      Finset.sum_nonneg fun xs _ => mul_nonneg (hpN_pos xs).le (sq_nonneg _)
    have hexp_nn : ∑ xs : Fin N → X, pN xs * (dotProduct u (sHat xs - s) - dotProduct c (score xs)) ^ 2 =
        (∑ xs : Fin N → X, pN xs * (dotProduct u (sHat xs - s)) ^ 2) -
        2 * (∑ xs : Fin N → X, pN xs * dotProduct u (sHat xs - s) * dotProduct c (score xs)) +
        (∑ xs : Fin N → X, pN xs * (dotProduct c (score xs)) ^ 2) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun xs _ => by ring
    rw [hexp_nn, hcross, hquad_score] at hnn
    have huc : dotProduct u c = (1 / (N : ℝ)) * dotProduct u (F_inv.mulVec u) := by
      dsimp only [c]; rw [dotProduct_smul, smul_eq_mul]
    linarith
  -- Spectral decomposition of symmetric PSD H = ∑_k λ_k v_k v_kᵀ with λ_k ≥ 0
  have hH_herm : H.IsHermitian := hH_symm
  let lam := hH_herm.eigenvalues
  let U : Matrix (Fin 3) (Fin 3) ℝ := (hH_herm.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ)
  have hlam_nn : ∀ k : Fin 3, 0 ≤ lam k := fun k => by
    let vk : Fin 3 → ℝ := fun i => U i k
    have heig : H.mulVec vk = lam k • vk := by
      simpa [vk, U, lam] using hH_herm.mulVec_eigenvectorBasis k
    have hnorm1 : dotProduct vk vk = 1 := by
      have hU : Uᵀ * U = 1 := by
        simpa [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
          (Matrix.mem_unitaryGroup_iff'.mp hH_herm.eigenvectorUnitary.prop)
      have hk := congrFun (congrFun hU k) k
      simpa [vk, Matrix.mul_apply, dotProduct] using hk
    have h0 := hH_psd vk
    rw [heig, dotProduct_smul, hnorm1, smul_eq_mul, mul_one] at h0
    exact h0
  have hH_spec : H = ∑ k : Fin 3, lam k • Matrix.vecMulVec (fun i => U i k) (fun i => U i k) := by
    have hspec := hH_herm.spectral_theorem
    ext i j
    have hij := congrFun (congrFun hspec i) j
    simpa [U, lam, Matrix.mul_apply, Matrix.diagonal_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using hij
  have htr_eq : (H * F_inv).trace =
      ∑ k : Fin 3, lam k * dotProduct (fun i => U i k) (F_inv.mulVec (fun i => U i k)) := by
    rw [hH_spec, Finset.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    congr 1
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
      dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hrisk_eq : ∑ xs : Fin N → X, pN xs * dotProduct (sHat xs - s) (H.mulVec (sHat xs - s)) =
      ∑ k : Fin 3, lam k * ∑ xs : Fin N → X, pN xs * (dotProduct (fun i => U i k) (sHat xs - s)) ^ 2 := by
    have hpt : ∀ xs : Fin N → X,
        dotProduct (sHat xs - s) (H.mulVec (sHat xs - s)) =
          ∑ k : Fin 3, lam k * (dotProduct (fun i => U i k) (sHat xs - s)) ^ 2 := fun xs => by
      rw [hH_spec]
      simp only [dotProduct, Matrix.mulVec, Matrix.sum_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, smul_eq_mul, sq, Fin.sum_univ_three]
      ring
    simp_rw [hpt, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine Finset.sum_congr rfl fun xs _ => by ring
  rw [htr_eq, hrisk_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  calc (1 / (N : ℝ)) * (lam k * dotProduct (fun i => U i k) (F_inv.mulVec (fun i => U i k)))
      = lam k * ((1 / (N : ℝ)) * dotProduct (fun i => U i k) (F_inv.mulVec (fun i => U i k))) := by ring
    _ ≤ lam k * ∑ xs : Fin N → X, pN xs * (dotProduct (fun i => U i k) (sHat xs - s)) ^ 2 :=
        mul_le_mul_of_nonneg_left (hrank1 (fun i => U i k)) (hlam_nn k)

/-! ### Part 2: Linear Boundary Approximation (LBA) & Approximated MLE (Eqs. 20–24) -/

/-- Unit direction vector `e_s = s / ‖s‖` of a nonzero Bloch vector `s` (Sec. III.A, p. 4). -/
public noncomputable def blochDir (s : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (1 / blochNorm s) • s

/-- Linearized tangent half-space `D_s = {s' ∈ ℝ³ | e_s · s' ≤ 1}` (Eq. 22). -/
public def tangentHalfSpace (s : Fin 3 → ℝ) : Set (Fin 3 → ℝ) :=
  {s' | blochDot (blochDir s) s' ≤ 1}

/-- Approximated maximum likelihood vector `s̃^{ml}` under LBA (Eq. 24). -/
public noncomputable def approxMLE (s : Fin 3 → ℝ) (F_inv : Matrix (Fin 3) (Fin 3) ℝ)
    (sli : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let es := blochDir s
  if blochDot es sli ≤ 1 then sli
  else sli - ((blochDot es sli - 1) / dotProduct es (F_inv.mulVec es)) • F_inv.mulVec es

/-- **Sec. III.A–B (Eqs. 20–24 — Tangent Half-Space Inclusion & Unique LBA-MLE Optimality)**:
For any nonzero Bloch vector `s ≠ 0` and any symmetric positive definite Fisher matrix `F` with
inverse `F_inv` (`F * F_inv = 1`):
1. `e_s` is a unit vector (`‖e_s‖ = 1`), and the entire Bloch ball `B = {‖s'‖ ≤ 1}` is contained in
   the tangent half-space `D_s` (Eqs. 20–22);
2. `s̃^{ml}(s^{li}) ∈ D_s` for every `s^{li} ∈ ℝ³`;
3. `s̃^{ml}(s^{li})` is the UNIQUE minimizer of the Mahalanobis objective
   `(s^{li} - s')ᵀ F (s^{li} - s')` over `s' ∈ D_s` (Eqs. 23–24), with strict inequality for every
   `s' ∈ D_s` with `s' ≠ s̃^{ml}(s^{li})`. -/
public theorem approxMLE_unique_minimizer_eq23_24 {s : Fin 3 → ℝ} (hs : blochNormSq s ≠ 0)
    {F F_inv : Matrix (Fin 3) (Fin 3) ℝ} (hF_symm : F.IsSymm)
    (hF_pd : ∀ u : Fin 3 → ℝ, u ≠ 0 → 0 < dotProduct u (F.mulVec u))
    (hFinv : F * F_inv = 1) :
    let es := blochDir s
    blochNormSq es = 1 ∧
    (∀ s' : Fin 3 → ℝ, blochNormSq s' ≤ 1 → s' ∈ tangentHalfSpace s) ∧
    (∀ sli : Fin 3 → ℝ, approxMLE s F_inv sli ∈ tangentHalfSpace s) ∧
    (∀ sli s' : Fin 3 → ℝ, s' ∈ tangentHalfSpace s →
      dotProduct (sli - approxMLE s F_inv sli) (F.mulVec (sli - approxMLE s F_inv sli)) ≤
        dotProduct (sli - s') (F.mulVec (sli - s')) ∧
      (s' ≠ approxMLE s F_inv sli →
        dotProduct (sli - approxMLE s F_inv sli) (F.mulVec (sli - approxMLE s F_inv sli)) <
          dotProduct (sli - s') (F.mulVec (sli - s')))) := by
  intro es
  have hnorm_pos : 0 < blochNorm s := Real.sqrt_pos.mpr (lt_of_le_of_ne (blochNormSq_nonneg s) (Ne.symm hs))
  have hes_norm : blochNormSq es = 1 := by
    dsimp only [es, blochDir, blochNormSq]
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    have hsq : blochNorm s ^ 2 = ∑ j : Fin 3, s j ^ 2 := blochNorm_sq s
    rw [one_div, inv_pow, ← hsq, inv_mul_cancel₀ (pow_ne_zero 2 hnorm_pos.ne')]
  have hes_ne : es ≠ 0 := fun h => by
    have : blochNormSq es = 0 := by simp [h, blochNormSq]
    linarith
  have hFinv_es_ne : F_inv.mulVec es ≠ 0 := fun h => hes_ne <| by
    have := congrArg (F.mulVec) h
    rw [Matrix.mulVec_mulVec, hFinv, Matrix.one_mulVec, Matrix.mulVec_zero] at this
    exact this
  have hden_pos : 0 < dotProduct es (F_inv.mulVec es) := by
    have h1 := hF_pd (F_inv.mulVec es) hFinv_es_ne
    rw [Matrix.mulVec_mulVec, hFinv, Matrix.one_mulVec, dotProduct_comm] at h1
    exact h1
  have hball : ∀ s' : Fin 3 → ℝ, blochNormSq s' ≤ 1 → s' ∈ tangentHalfSpace s := fun s' hs' => by
    change blochDot es s' ≤ 1
    have hle := blochDot_le_norm_mul es s'
    have hes1 : blochNorm es = 1 := by unfold blochNorm; rw [hes_norm, Real.sqrt_one]
    have hs'1 : blochNorm s' ≤ 1 := by
      unfold blochNorm
      calc Real.sqrt (blochNormSq s') ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hs'
        _ = 1 := Real.sqrt_one
    rw [hes1, one_mul] at hle
    exact hle.trans hs'1
  have hmem : ∀ sli : Fin 3 → ℝ, approxMLE s F_inv sli ∈ tangentHalfSpace s := fun sli => by
    change blochDot es (approxMLE s F_inv sli) ≤ 1
    unfold approxMLE
    dsimp only
    split_ifs with h
    · exact h
    · have hsub : blochDot es (sli - ((blochDot es sli - 1) / dotProduct es (F_inv.mulVec es)) • F_inv.mulVec es) =
          blochDot es sli - ((blochDot es sli - 1) / dotProduct es (F_inv.mulVec es)) *
            dotProduct es (F_inv.mulVec es) := by
        simp only [blochDot, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
        ring
      rw [hsub, div_mul_cancel₀ _ hden_pos.ne']
      linarith
  have hopt : ∀ sli s' : Fin 3 → ℝ, s' ∈ tangentHalfSpace s →
      dotProduct (sli - approxMLE s F_inv sli) (F.mulVec (sli - approxMLE s F_inv sli)) ≤
        dotProduct (sli - s') (F.mulVec (sli - s')) ∧
      (s' ≠ approxMLE s F_inv sli →
        dotProduct (sli - approxMLE s F_inv sli) (F.mulVec (sli - approxMLE s F_inv sli)) <
          dotProduct (sli - s') (F.mulVec (sli - s'))) := by
    intro sli s' hs'
    let st := approxMLE s F_inv sli
    let d := st - s'
    have hsym_bilin : ∀ a b : Fin 3 → ℝ, dotProduct a (F.mulVec b) = dotProduct b (F.mulVec a) := fun a b => by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have := congrFun (congrFun hF_symm.eq i) j
      simp only [Matrix.transpose_apply] at this
      rw [this]; ring
    have hexpand : dotProduct (sli - s') (F.mulVec (sli - s')) =
        dotProduct (sli - st) (F.mulVec (sli - st)) +
        2 * dotProduct (sli - st) (F.mulVec d) +
        dotProduct d (F.mulVec d) := by
      have hsplit : sli - s' = (sli - st) + d := by ext j; simp [d]
      rw [hsplit, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hsym_bilin d (sli - st)]
      ring
    have hcross_nn : 0 ≤ dotProduct (sli - st) (F.mulVec d) := by
      dsimp only [st, approxMLE]
      split_ifs with h
      · simp
      · have hdiff : sli - (sli - ((blochDot es sli - 1) / dotProduct es (F_inv.mulVec es)) • F_inv.mulVec es) =
            ((blochDot es sli - 1) / dotProduct es (F_inv.mulVec es)) • F_inv.mulVec es := by
          ext j; simp
        rw [hdiff, hsym_bilin, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hFinv, Matrix.one_mulVec,
            dotProduct_smul, smul_eq_mul]
        have hdot_d : dotProduct d es = 1 - blochDot es s' := by
          have hst_bd : blochDot es st = 1 := by
            dsimp only [st, approxMLE]; simp only [h, ↓reduceIte]
            have hsub : blochDot es (sli - ((blochDot es sli - 1) / dotProduct es (F_inv.mulVec es)) • F_inv.mulVec es) =
                blochDot es sli - ((blochDot es sli - 1) / dotProduct es (F_inv.mulVec es)) *
                  dotProduct es (F_inv.mulVec es) := by
              simp only [blochDot, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
              ring
            rw [hsub, div_mul_cancel₀ _ hden_pos.ne']; ring
          have h1 : dotProduct d es = blochDot es st - blochDot es s' := by
            simp only [d, dotProduct, blochDot, Pi.sub_apply, Fin.sum_univ_three]; ring
          rw [h1, hst_bd]
        rw [hdot_d]
        have h1 : 0 < blochDot es sli - 1 := by linarith
        have h2 : 0 ≤ 1 - blochDot es s' := by change blochDot es s' ≤ 1 at hs'; linarith
        exact mul_nonneg (div_nonneg h1.le hden_pos.le) h2
    have hd_nn : 0 ≤ dotProduct d (F.mulVec d) := by
      by_cases hd0 : d = 0
      · simp [hd0]
      · exact (hF_pd d hd0).le
    refine ⟨by linarith, fun hne => ?_⟩
    have hd_ne : d ≠ 0 := fun h => hne (sub_eq_zero.mp h).symm
    have hd_pos := hF_pd d hd_ne
    linarith
  exact ⟨hes_norm, hball, hmem, hopt⟩

/-! ### Part 3: Complementary Error Function, Gaussian Tail Moments & Schur Pseudoinverse -/

/-- Complementary error function `erfc(a) = (2 / √π) ∫_a^∞ exp(-t²) dt` (Eq. 26). -/
public noncomputable def erfc (a : ℝ) : ℝ :=
  (2 / Real.sqrt Real.pi) * ∫ t in Set.Ioi a, Real.exp (-(t ^ 2))

/-- Characteristic sample threshold `N^* = 2 (e_s · F_s⁻¹ e_s) / (1 - ‖s‖)²` (Eq. 27). -/
public noncomputable def nStar (s : Fin 3 → ℝ) (F_inv : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  2 * dotProduct (blochDir s) (F_inv.mulVec (blochDir s)) / (1 - blochNorm s) ^ 2

/-- Orthogonal projection `Q_s = I₃ - e_s e_sᵀ` onto the subspace orthogonal to `s` (Eq. 32). -/
public noncomputable def orthoProj (s : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 : Matrix (Fin 3) (Fin 3) ℝ) - Matrix.vecMulVec (blochDir s) (blochDir s)

/-- Schur complement matrix `P_s = F_s⁻¹ - (F_s⁻¹ e_s)(F_s⁻¹ e_s)ᵀ / (e_s · F_s⁻¹ e_s)`,
which equals the Moore–Penrose generalized inverse `(Q_s F_s Q_s)⁻` appearing in Eq. (31). -/
public noncomputable def schurPseudoinv (s : Fin 3 → ℝ) (F_inv : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  let es := blochDir s
  let w := F_inv.mulVec es
  F_inv - (1 / dotProduct es w) • Matrix.vecMulVec w w

/-- **Sec. III.C–D (`erfc` properties, Mill's ratio Eq. 29, and exact 1D Gaussian tail moments)**:
1. `erfc 0 = 1`;
2. `0 < erfc a` for every `a : ℝ`;
3. Mill's ratio upper bound (leading term of Eq. 29): `erfc a ≤ exp(-a²) / (√π a)` for all `a > 0`;
4. For every `σ > 0` and `a ≥ 0`, letting `φ_σ(u) = (1 / √(2π σ²)) exp(-u² / (2σ²))`:
   - `∫_{u > a} φ_σ(u) du = (1/2) erfc(a / (√2 σ))`,
   - `∫_{u > a} u φ_σ(u) du = (σ / √(2π)) exp(-a² / (2σ²))`,
   - `∫_{u > a} u² φ_σ(u) du = (σ a / √(2π)) exp(-a² / (2σ²)) + (σ² / 2) erfc(a / (√2 σ))`. -/
public theorem erfc_and_gaussian_tail_moments :
    erfc 0 = 1 ∧
    (∀ a : ℝ, 0 < erfc a) ∧
    (∀ a : ℝ, 0 < a → erfc a ≤ Real.exp (-(a ^ 2)) / (Real.sqrt Real.pi * a)) ∧
    (∀ (σ : ℝ), 0 < σ → ∀ a : ℝ,
      (∫ u in Set.Ioi a, (1 / Real.sqrt (2 * Real.pi * σ ^ 2)) * Real.exp (-(u ^ 2 / (2 * σ ^ 2))) =
        (1 / 2 : ℝ) * erfc (a / (Real.sqrt 2 * σ))) ∧
      (∫ u in Set.Ioi a, u * ((1 / Real.sqrt (2 * Real.pi * σ ^ 2)) * Real.exp (-(u ^ 2 / (2 * σ ^ 2)))) =
        (σ / Real.sqrt (2 * Real.pi)) * Real.exp (-(a ^ 2 / (2 * σ ^ 2)))) ∧
      (∫ u in Set.Ioi a, u ^ 2 * ((1 / Real.sqrt (2 * Real.pi * σ ^ 2)) * Real.exp (-(u ^ 2 / (2 * σ ^ 2)))) =
        (σ * a / Real.sqrt (2 * Real.pi)) * Real.exp (-(a ^ 2 / (2 * σ ^ 2))) +
        (σ ^ 2 / 2) * erfc (a / (Real.sqrt 2 * σ)))) := by
  have hint_gauss : Integrable (fun t : ℝ => Real.exp (-(t ^ 2))) volume := by
    simpa [neg_one_mul] using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
  have herfc0 : erfc 0 = 1 := by
    unfold erfc
    have heven : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(t ^ 2)) = Real.sqrt Real.pi / 2 := by
      simpa using integral_gaussian_Ioi (1 : ℝ)
    rw [heven]
    have hne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [hne]
  have herfc_pos : ∀ a : ℝ, 0 < erfc a := fun a => by
    unfold erfc
    refine mul_pos (div_pos two_pos (Real.sqrt_pos.mpr Real.pi_pos)) ?_
    have hint : IntegrableOn (fun t : ℝ => Real.exp (-(t ^ 2))) (Set.Ioi a) volume := hint_gauss.integrableOn
    have hlow : ∀ t ∈ Set.Icc (a + 1) (a + 2), Real.exp (-((max |a + 1| |a + 2|) ^ 2)) ≤ Real.exp (-(t ^ 2)) := by
      intro t ht
      apply Real.exp_le_exp.mpr
      have habs : |t| ≤ max |a + 1| |a + 2| := by
        rw [abs_le]
        have h1 := le_max_left |a + 1| |a + 2|
        have h2 := le_max_right |a + 1| |a + 2|
        constructor <;> linarith [ht.1, ht.2, le_abs_self (a + 1), neg_le_abs (a + 1),
          le_abs_self (a + 2), neg_le_abs (a + 2)]
      have hsq : t ^ 2 ≤ (max |a + 1| |a + 2|) ^ 2 := by
        rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg t) habs 2
      linarith
    have hsub : Set.Icc (a + 1) (a + 2) ⊆ Set.Ioi a := fun t ht => by
      change a < t; linarith [ht.1]
    have h1 : ∫ _ in Set.Icc (a + 1) (a + 2), Real.exp (-((max |a + 1| |a + 2|) ^ 2)) ≤
        ∫ t in Set.Icc (a + 1) (a + 2), Real.exp (-(t ^ 2)) :=
      setIntegral_mono_on continuousOn_const.integrableOn_Icc
        (hint.mono_set hsub) measurableSet_Icc hlow
    have h2 : ∫ t in Set.Icc (a + 1) (a + 2), Real.exp (-(t ^ 2)) ≤
        ∫ t in Set.Ioi a, Real.exp (-(t ^ 2)) :=
      setIntegral_mono_set hint (Filter.Eventually.of_forall fun t => (Real.exp_pos _).le)
        (Filter.Eventually.of_forall hsub)
    have hconst : ∫ _ in Set.Icc (a + 1) (a + 2), Real.exp (-((max |a + 1| |a + 2|) ^ 2)) =
        Real.exp (-((max |a + 1| |a + 2|) ^ 2)) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
      ring
    linarith [Real.exp_pos (-((max |a + 1| |a + 2|) ^ 2))]
  have hmills : ∀ a : ℝ, 0 < a → erfc a ≤ Real.exp (-(a ^ 2)) / (Real.sqrt Real.pi * a) := by
    intro a ha
    unfold erfc
    have hdom : ∀ t ∈ Set.Ioi a, Real.exp (-(t ^ 2)) ≤ (t / a) * Real.exp (-(t ^ 2)) := fun t ht => by
      have h1 : 1 ≤ t / a := (one_le_div ha).mpr ht.le
      nlinarith [Real.exp_pos (-(t ^ 2))]
    have hF_deriv : ∀ t ∈ Set.Ici a,
        HasDerivAt (fun x : ℝ => -(1 / (2 * a)) * Real.exp (-(x ^ 2))) ((t / a) * Real.exp (-(t ^ 2))) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => -(x ^ 2)) (-(2 * t ^ 1)) t := (hasDerivAt_pow 2 t).neg
      have h2 : HasDerivAt (fun x : ℝ => Real.exp (-(x ^ 2))) (Real.exp (-(t ^ 2)) * -(2 * t ^ 1)) t :=
        (Real.hasDerivAt_exp _).comp t h1
      convert h2.const_mul (-(1 / (2 * a))) using 1
      field_simp [ha.ne']
    have hF_lim : Filter.Tendsto (fun x : ℝ => -(1 / (2 * a)) * Real.exp (-(x ^ 2))) Filter.atTop (nhds 0) := by
      have hsq : Filter.Tendsto (fun x : ℝ => x ^ 2) Filter.atTop Filter.atTop :=
        Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)
      have hexp : Filter.Tendsto (fun x : ℝ => Real.exp (-(x ^ 2))) Filter.atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp hsq)
      simpa using hexp.const_mul (-(1 / (2 * a)))
    have hftc : ∫ t in Set.Ioi a, (t / a) * Real.exp (-(t ^ 2)) =
        0 - (-(1 / (2 * a)) * Real.exp (-(a ^ 2))) :=
      integral_Ioi_of_hasDerivAt_of_nonneg' hF_deriv
        (fun t ht => mul_nonneg (div_nonneg (by linarith [ht.out]) ha.le) (Real.exp_pos _).le) hF_lim
    have hint_rhs : IntegrableOn (fun t : ℝ => (t / a) * Real.exp (-(t ^ 2))) (Set.Ioi a) volume :=
      integrableOn_Ioi_deriv_of_nonneg' hF_deriv
        (fun t ht => mul_nonneg (div_nonneg (by linarith [ht.out]) ha.le) (Real.exp_pos _).le) hF_lim
    have hle := setIntegral_mono_on hint_gauss.integrableOn hint_rhs measurableSet_Ioi hdom
    rw [hftc] at hle
    have hpos_pre : 0 < 2 / Real.sqrt Real.pi := div_pos two_pos (Real.sqrt_pos.mpr Real.pi_pos)
    calc (2 / Real.sqrt Real.pi) * ∫ t in Set.Ioi a, Real.exp (-(t ^ 2))
        ≤ (2 / Real.sqrt Real.pi) * (0 - -(1 / (2 * a)) * Real.exp (-(a ^ 2))) :=
          mul_le_mul_of_nonneg_left hle hpos_pre.le
      _ = Real.exp (-(a ^ 2)) / (Real.sqrt Real.pi * a) := by
          field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', ha.ne']; ring
  have hmoments : ∀ (σ : ℝ), 0 < σ → ∀ a : ℝ,
      (∫ u in Set.Ioi a, (1 / Real.sqrt (2 * Real.pi * σ ^ 2)) * Real.exp (-(u ^ 2 / (2 * σ ^ 2))) =
        (1 / 2 : ℝ) * erfc (a / (Real.sqrt 2 * σ))) ∧
      (∫ u in Set.Ioi a, u * ((1 / Real.sqrt (2 * Real.pi * σ ^ 2)) * Real.exp (-(u ^ 2 / (2 * σ ^ 2)))) =
        (σ / Real.sqrt (2 * Real.pi)) * Real.exp (-(a ^ 2 / (2 * σ ^ 2)))) ∧
      (∫ u in Set.Ioi a, u ^ 2 * ((1 / Real.sqrt (2 * Real.pi * σ ^ 2)) * Real.exp (-(u ^ 2 / (2 * σ ^ 2)))) =
        (σ * a / Real.sqrt (2 * Real.pi)) * Real.exp (-(a ^ 2 / (2 * σ ^ 2))) +
        (σ ^ 2 / 2) * erfc (a / (Real.sqrt 2 * σ))) := by
    intro σ hσ a
    set s2 : ℝ := Real.sqrt 2 * σ
    have hs2_pos : 0 < s2 := mul_pos (Real.sqrt_pos.mpr two_pos) hσ
    have hs2_sq : s2 ^ 2 = 2 * σ ^ 2 := by
      dsimp only [s2]; rw [mul_pow, Real.sq_sqrt (by norm_num)]
    have hsqrt_prod : Real.sqrt (2 * Real.pi * σ ^ 2) = Real.sqrt (2 * Real.pi) * σ := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
    have hsqrt2pi : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
      Real.sqrt_mul (by norm_num) Real.pi
    have hneg_quad_tendsto : Filter.Tendsto (fun u : ℝ => -(u ^ 2 / (2 * σ ^ 2))) Filter.atTop Filter.atBot := by
      have hsq : Filter.Tendsto (fun u : ℝ => u ^ 2) Filter.atTop Filter.atTop :=
        Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)
      have hdiv : Filter.Tendsto (fun u : ℝ => (1 / (2 * σ ^ 2)) * u ^ 2) Filter.atTop Filter.atTop :=
        Filter.Tendsto.const_mul_atTop (by positivity) hsq
      exact (Filter.tendsto_neg_atTop_atBot.comp hdiv).congr fun u => by
        dsimp only [Function.comp_def]; field_simp [hσ.ne']
    -- Moment 0: change of variables u = s2 * t
    have hm0 : ∫ u in Set.Ioi a, Real.exp (-(u ^ 2 / (2 * σ ^ 2))) =
        s2 * ∫ t in Set.Ioi (a / s2), Real.exp (-(t ^ 2)) := by
      have hmul_a : s2 * (a / s2) = a := mul_div_cancel₀ _ hs2_pos.ne'
      have h2 : (fun x : ℝ => Real.exp (-((s2 * x) ^ 2 / (2 * σ ^ 2)))) = fun x => Real.exp (-(x ^ 2)) := by
        ext x; congr 2; rw [mul_pow, hs2_sq]; field_simp [hσ.ne']
      have hcov3 := integral_comp_mul_left_Ioi (fun y : ℝ => Real.exp (-(y ^ 2 / (2 * σ ^ 2)))) (a / s2) hs2_pos
      rw [hmul_a] at hcov3
      simp_rw [h2] at hcov3
      have h3 := congrArg (fun z => s2 * z) hcov3
      simp only [smul_eq_mul] at h3
      rw [← mul_assoc, mul_inv_cancel₀ hs2_pos.ne', one_mul] at h3
      exact h3.symm
    have hpart0 : ∫ u in Set.Ioi a, (1 / Real.sqrt (2 * Real.pi * σ ^ 2)) * Real.exp (-(u ^ 2 / (2 * σ ^ 2))) =
        (1 / 2 : ℝ) * erfc (a / (Real.sqrt 2 * σ)) := by
      rw [integral_const_mul, hm0]
      unfold erfc
      rw [hsqrt_prod, hsqrt2pi]
      dsimp only [s2]
      have hne2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
      have hnepi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      field_simp [hne2, hnepi, hσ.ne']
    -- Moment 1: FTC on F₁(u) = -σ² exp(-u²/(2σ²))
    have hF1_deriv : ∀ u : ℝ,
        HasDerivAt (fun x : ℝ => -(σ ^ 2) * Real.exp (-(x ^ 2 / (2 * σ ^ 2))))
          (u * Real.exp (-(u ^ 2 / (2 * σ ^ 2)))) u := fun u => by
      have h1 : HasDerivAt (fun x : ℝ => -(x ^ 2 / (2 * σ ^ 2))) (-(2 * u ^ 1 / (2 * σ ^ 2))) u :=
        ((hasDerivAt_pow 2 u).div_const (2 * σ ^ 2)).neg
      have h2 : HasDerivAt (fun x : ℝ => Real.exp (-(x ^ 2 / (2 * σ ^ 2))))
          (Real.exp (-(u ^ 2 / (2 * σ ^ 2))) * -(2 * u ^ 1 / (2 * σ ^ 2))) u :=
        (Real.hasDerivAt_exp _).comp u h1
      convert h2.const_mul (-(σ ^ 2)) using 1
      field_simp [hσ.ne']
    have hF1_lim : Filter.Tendsto (fun x : ℝ => -(σ ^ 2) * Real.exp (-(x ^ 2 / (2 * σ ^ 2))))
        Filter.atTop (nhds 0) := by
      simpa using (Real.tendsto_exp_atBot.comp hneg_quad_tendsto).const_mul (-(σ ^ 2))
    -- Clean integrability for u^k * exp(-u^2/(2σ^2)) via domination by C * exp(-(1/(4σ^2)) u^2)
    have hint_m1' : Integrable (fun u : ℝ => u * Real.exp (-(u ^ 2 / (2 * σ ^ 2)))) volume := by
      refine ((integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (4 * σ ^ 2))).const_mul (2 * σ)).mono'
        (by fun_prop) (Filter.Eventually.of_forall fun u => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have h1 : |u| / (2 * σ) ≤ Real.exp (u ^ 2 / (4 * σ ^ 2)) := by
        have hsq : (|u| / (2 * σ)) ^ 2 = u ^ 2 / (4 * σ ^ 2) := by rw [div_pow, sq_abs]; ring
        have h2 : |u| / (2 * σ) ≤ 1 + u ^ 2 / (4 * σ ^ 2) := by
          nlinarith [sq_nonneg (|u| / (2 * σ) - 1)]
        exact h2.trans (by linarith [Real.add_one_le_exp (u ^ 2 / (4 * σ ^ 2))])
      have h3 : |u| ≤ (2 * σ) * Real.exp (u ^ 2 / (4 * σ ^ 2)) := by
        have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * σ)
        rwa [mul_div_cancel₀ _ (by positivity : (2 * σ : ℝ) ≠ 0)] at hmul
      calc |u| * Real.exp (-(u ^ 2 / (2 * σ ^ 2)))
          ≤ (2 * σ) * Real.exp (u ^ 2 / (4 * σ ^ 2)) * Real.exp (-(u ^ 2 / (2 * σ ^ 2))) :=
            mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
        _ = (2 * σ) * Real.exp (-(1 / (4 * σ ^ 2)) * u ^ 2) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have hm1 : ∫ u in Set.Ioi a, u * Real.exp (-(u ^ 2 / (2 * σ ^ 2))) =
        σ ^ 2 * Real.exp (-(a ^ 2 / (2 * σ ^ 2))) := by
      have h := integral_Ioi_of_hasDerivAt_of_tendsto (a := a)
        (by fun_prop : Continuous fun x : ℝ => -(σ ^ 2) * Real.exp (-(x ^ 2 / (2 * σ ^ 2)))).continuousWithinAt
        (fun u _ => hF1_deriv u) hint_m1'.integrableOn hF1_lim
      linarith
    have hpart1 : ∫ u in Set.Ioi a, u * ((1 / Real.sqrt (2 * Real.pi * σ ^ 2)) * Real.exp (-(u ^ 2 / (2 * σ ^ 2)))) =
        (σ / Real.sqrt (2 * Real.pi)) * Real.exp (-(a ^ 2 / (2 * σ ^ 2))) := by
      have hrew : (fun u : ℝ => u * ((1 / Real.sqrt (2 * Real.pi * σ ^ 2)) * Real.exp (-(u ^ 2 / (2 * σ ^ 2))))) =
          fun u => (1 / Real.sqrt (2 * Real.pi * σ ^ 2)) * (u * Real.exp (-(u ^ 2 / (2 * σ ^ 2)))) := by
        ext u; ring
      rw [hrew, integral_const_mul, hm1, hsqrt_prod]
      have hne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hne, hσ.ne']
    -- Moment 2: FTC on F₂(u) = -σ² u exp(-u²/(2σ²)), derivative = (u² - σ²) exp(-u²/(2σ²))
    have hF2_deriv : ∀ u : ℝ,
        HasDerivAt (fun x : ℝ => -(σ ^ 2) * x * Real.exp (-(x ^ 2 / (2 * σ ^ 2))))
          ((u ^ 2 - σ ^ 2) * Real.exp (-(u ^ 2 / (2 * σ ^ 2)))) u := fun u => by
      have h1 : HasDerivAt (fun x : ℝ => -(σ ^ 2) * x) (-(σ ^ 2) * 1) u := (hasDerivAt_id u).const_mul (-(σ ^ 2))
      have h2 : HasDerivAt (fun x : ℝ => Real.exp (-(x ^ 2 / (2 * σ ^ 2))))
          (Real.exp (-(u ^ 2 / (2 * σ ^ 2))) * -(2 * u ^ 1 / (2 * σ ^ 2))) u :=
        (Real.hasDerivAt_exp _).comp u (((hasDerivAt_pow 2 u).div_const (2 * σ ^ 2)).neg)
      convert h1.mul h2 using 1
      field_simp [hσ.ne']; ring
    have hF2_lim : Filter.Tendsto (fun x : ℝ => -(σ ^ 2) * x * Real.exp (-(x ^ 2 / (2 * σ ^ 2))))
        Filter.atTop (nhds 0) := by
      have hdom : Filter.Tendsto (fun x : ℝ => (2 * σ ^ 3) * Real.exp (-(1 / (4 * σ ^ 2)) * x ^ 2))
          Filter.atTop (nhds 0) := by
        have hsq : Filter.Tendsto (fun u : ℝ => u ^ 2) Filter.atTop Filter.atTop :=
          Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)
        have hdiv : Filter.Tendsto (fun u : ℝ => (1 / (4 * σ ^ 2)) * u ^ 2) Filter.atTop Filter.atTop :=
          Filter.Tendsto.const_mul_atTop (by positivity) hsq
        have hbot : Filter.Tendsto (fun u : ℝ => -(1 / (4 * σ ^ 2)) * u ^ 2) Filter.atTop Filter.atBot :=
          (Filter.tendsto_neg_atTop_atBot.comp hdiv).congr fun u => by dsimp only [Function.comp_def]; ring
        simpa using (Real.tendsto_exp_atBot.comp hbot).const_mul (2 * σ ^ 3)
      refine squeeze_zero_norm' ?_ hdom
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x hx
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos (sq_pos_of_pos hσ),
          abs_of_nonneg hx, abs_of_pos (Real.exp_pos _)]
      have h1 : x / (2 * σ) ≤ Real.exp (x ^ 2 / (4 * σ ^ 2)) := by
        have hsq : (x / (2 * σ)) ^ 2 = x ^ 2 / (4 * σ ^ 2) := by rw [div_pow]; ring
        have h2 : x / (2 * σ) ≤ 1 + x ^ 2 / (4 * σ ^ 2) := by
          nlinarith [sq_nonneg (x / (2 * σ) - 1)]
        exact h2.trans (by linarith [Real.add_one_le_exp (x ^ 2 / (4 * σ ^ 2))])
      have h3 : x ≤ (2 * σ) * Real.exp (x ^ 2 / (4 * σ ^ 2)) := by
        have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * σ)
        rwa [mul_div_cancel₀ _ (by positivity : (2 * σ : ℝ) ≠ 0)] at hmul
      calc σ ^ 2 * x * Real.exp (-(x ^ 2 / (2 * σ ^ 2)))
          ≤ σ ^ 2 * ((2 * σ) * Real.exp (x ^ 2 / (4 * σ ^ 2))) * Real.exp (-(x ^ 2 / (2 * σ ^ 2))) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (sq_nonneg σ)) (Real.exp_pos _).le
        _ = 2 * σ ^ 3 * Real.exp (-(1 / (4 * σ ^ 2)) * x ^ 2) := by
            rw [show σ ^ 2 * (2 * σ * Real.exp (x ^ 2 / (4 * σ ^ 2))) * Real.exp (-(x ^ 2 / (2 * σ ^ 2))) =
              2 * σ ^ 3 * (Real.exp (x ^ 2 / (4 * σ ^ 2)) * Real.exp (-(x ^ 2 / (2 * σ ^ 2)))) by ring,
              ← Real.exp_add]; congr 2; field_simp [hσ.ne']; ring
    have hint_m0 : Integrable (fun u : ℝ => Real.exp (-(u ^ 2 / (2 * σ ^ 2)))) volume := by
      have h := integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (2 * σ ^ 2))
      exact h.congr (Filter.Eventually.of_forall fun u => by dsimp only; congr 1; ring)
    have hint_m2 : Integrable (fun u : ℝ => u ^ 2 * Real.exp (-(u ^ 2 / (2 * σ ^ 2)))) volume := by
      refine ((integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (4 * σ ^ 2))).const_mul (4 * σ ^ 2)).mono'
        (by fun_prop) (Filter.Eventually.of_forall fun u => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg u), abs_of_pos (Real.exp_pos _)]
      have h1 : u ^ 2 / (4 * σ ^ 2) ≤ Real.exp (u ^ 2 / (4 * σ ^ 2)) := by
        linarith [Real.add_one_le_exp (u ^ 2 / (4 * σ ^ 2))]
      have h2 : u ^ 2 ≤ (4 * σ ^ 2) * Real.exp (u ^ 2 / (4 * σ ^ 2)) := by
        have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 4 * σ ^ 2)
        rwa [mul_div_cancel₀ _ (by positivity : (4 * σ ^ 2 : ℝ) ≠ 0)] at hmul
      calc u ^ 2 * Real.exp (-(u ^ 2 / (2 * σ ^ 2)))
          ≤ (4 * σ ^ 2) * Real.exp (u ^ 2 / (4 * σ ^ 2)) * Real.exp (-(u ^ 2 / (2 * σ ^ 2))) :=
            mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
        _ = (4 * σ ^ 2) * Real.exp (-(1 / (4 * σ ^ 2)) * u ^ 2) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have hint_diff : IntegrableOn (fun u : ℝ => (u ^ 2 - σ ^ 2) * Real.exp (-(u ^ 2 / (2 * σ ^ 2))))
        (Set.Ioi a) volume := by
      have hrew : (fun u : ℝ => (u ^ 2 - σ ^ 2) * Real.exp (-(u ^ 2 / (2 * σ ^ 2)))) =
          fun u => u ^ 2 * Real.exp (-(u ^ 2 / (2 * σ ^ 2))) - σ ^ 2 * Real.exp (-(u ^ 2 / (2 * σ ^ 2))) := by
        ext u; ring
      rw [hrew]
      exact (hint_m2.sub (hint_m0.const_mul (σ ^ 2))).integrableOn
    have hftc2 := integral_Ioi_of_hasDerivAt_of_tendsto
      (by fun_prop : Continuous fun x : ℝ => -(σ ^ 2) * x * Real.exp (-(x ^ 2 / (2 * σ ^ 2)))).continuousWithinAt
      (fun u _ => hF2_deriv u) hint_diff hF2_lim
    have hsplit2 : ∫ u in Set.Ioi a, (u ^ 2 - σ ^ 2) * Real.exp (-(u ^ 2 / (2 * σ ^ 2))) =
        (∫ u in Set.Ioi a, u ^ 2 * Real.exp (-(u ^ 2 / (2 * σ ^ 2)))) -
        σ ^ 2 * ∫ u in Set.Ioi a, Real.exp (-(u ^ 2 / (2 * σ ^ 2))) := by
      have hrew : (fun u : ℝ => (u ^ 2 - σ ^ 2) * Real.exp (-(u ^ 2 / (2 * σ ^ 2)))) =
          fun u => u ^ 2 * Real.exp (-(u ^ 2 / (2 * σ ^ 2))) - σ ^ 2 * Real.exp (-(u ^ 2 / (2 * σ ^ 2))) := by
        ext u; ring
      rw [hrew, integral_sub hint_m2.integrableOn (hint_m0.const_mul (σ ^ 2)).integrableOn, integral_const_mul]
    have hm2 : ∫ u in Set.Ioi a, u ^ 2 * Real.exp (-(u ^ 2 / (2 * σ ^ 2))) =
        σ ^ 2 * a * Real.exp (-(a ^ 2 / (2 * σ ^ 2))) +
        σ ^ 2 * ∫ u in Set.Ioi a, Real.exp (-(u ^ 2 / (2 * σ ^ 2))) := by
      linarith
    have hpart2 : ∫ u in Set.Ioi a, u ^ 2 * ((1 / Real.sqrt (2 * Real.pi * σ ^ 2)) * Real.exp (-(u ^ 2 / (2 * σ ^ 2)))) =
        (σ * a / Real.sqrt (2 * Real.pi)) * Real.exp (-(a ^ 2 / (2 * σ ^ 2))) +
        (σ ^ 2 / 2) * erfc (a / (Real.sqrt 2 * σ)) := by
      have hrew : (fun u : ℝ => u ^ 2 * ((1 / Real.sqrt (2 * Real.pi * σ ^ 2)) * Real.exp (-(u ^ 2 / (2 * σ ^ 2))))) =
          fun u => (1 / Real.sqrt (2 * Real.pi * σ ^ 2)) * (u ^ 2 * Real.exp (-(u ^ 2 / (2 * σ ^ 2)))) := by
        ext u; ring
      rw [hrew, integral_const_mul, hm2, mul_add]
      have hterm1 : (1 / Real.sqrt (2 * Real.pi * σ ^ 2)) * (σ ^ 2 * a * Real.exp (-(a ^ 2 / (2 * σ ^ 2)))) =
          (σ * a / Real.sqrt (2 * Real.pi)) * Real.exp (-(a ^ 2 / (2 * σ ^ 2))) := by
        rw [hsqrt_prod]
        have hne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        field_simp [hne, hσ.ne']
      have hterm2 : (1 / Real.sqrt (2 * Real.pi * σ ^ 2)) *
            (σ ^ 2 * ∫ u in Set.Ioi a, Real.exp (-(u ^ 2 / (2 * σ ^ 2)))) =
          (σ ^ 2 / 2) * erfc (a / (Real.sqrt 2 * σ)) := by
        have h0' : (1 / Real.sqrt (2 * Real.pi * σ ^ 2)) *
            ∫ u in Set.Ioi a, Real.exp (-(u ^ 2 / (2 * σ ^ 2))) =
            (1 / 2 : ℝ) * erfc (a / (Real.sqrt 2 * σ)) := by
          simpa [integral_const_mul] using hpart0
        calc (1 / Real.sqrt (2 * Real.pi * σ ^ 2)) *
              (σ ^ 2 * ∫ u in Set.Ioi a, Real.exp (-(u ^ 2 / (2 * σ ^ 2))))
            = σ ^ 2 * ((1 / Real.sqrt (2 * Real.pi * σ ^ 2)) *
                ∫ u in Set.Ioi a, Real.exp (-(u ^ 2 / (2 * σ ^ 2)))) := by ring
          _ = σ ^ 2 * ((1 / 2 : ℝ) * erfc (a / (Real.sqrt 2 * σ))) := by rw [h0']
          _ = (σ ^ 2 / 2) * erfc (a / (Real.sqrt 2 * σ)) := by ring
      rw [hterm1, hterm2]
    exact ⟨hpart0, hpart1, hpart2⟩
  exact ⟨herfc0, herfc_pos, hmills, hmoments⟩

/-- **Sec. III.D (Eq. 32 — Moore–Penrose Generalized Inverse & Trace Identity for `(Q_s F_s Q_s)⁻`)**:
For any nonzero Bloch vector `s ≠ 0` and symmetric positive definite `F` with inverse `F_inv`:
1. `Q_s` is an orthogonal projection (`Q_sᵀ = Q_s`, `Q_s * Q_s = Q_s`, `Q_s e_s = 0`);
2. `P := schurPseudoinv s F_inv` satisfies ALL FOUR Moore–Penrose generalized inverse axioms for
   `A := Q_s * F * Q_s`: `A P A = A`, `P A P = P`, `(A P)ᵀ = A P`, `(P A)ᵀ = P A`, with `A P = P A = Q_s`;
3. Exact trace identity connecting Eq. (25) and Eq. (31):
   `tr(F_s⁻¹) - tr(P) = (e_s · F_s⁻² e_s) / (e_s · F_s⁻¹ e_s)`. -/
public theorem schur_moore_penrose_eq32 {s : Fin 3 → ℝ} (hs : blochNormSq s ≠ 0)
    {F F_inv : Matrix (Fin 3) (Fin 3) ℝ} (hF_symm : F.IsSymm)
    (hF_pd : ∀ u : Fin 3 → ℝ, u ≠ 0 → 0 < dotProduct u (F.mulVec u))
    (hFinv : F * F_inv = 1) :
    let Q := orthoProj s
    let A := Q * F * Q
    let P := schurPseudoinv s F_inv
    let es := blochDir s
    Q.IsSymm ∧ Q * Q = Q ∧ Q.mulVec es = 0 ∧
    A * P = Q ∧ P * A = Q ∧
    A * P * A = A ∧ P * A * P = P ∧ (A * P).IsSymm ∧ (P * A).IsSymm ∧
    F_inv.trace - P.trace =
      dotProduct (F_inv.mulVec es) (F_inv.mulVec es) / dotProduct es (F_inv.mulVec es) := by
  intro Q A P es
  have hes_norm : blochNormSq es = 1 := (approxMLE_unique_minimizer_eq23_24 hs hF_symm hF_pd hFinv).1
  have hes_dot : dotProduct es es = 1 := by simpa [dotProduct, blochNormSq, sq] using hes_norm
  have hes_ne : es ≠ 0 := fun h => by
    have : blochNormSq es = 0 := by simp [h, blochNormSq]
    linarith
  have hFinv_es_ne : F_inv.mulVec es ≠ 0 := fun h => hes_ne <| by
    have := congrArg F.mulVec h
    rw [Matrix.mulVec_mulVec, hFinv, Matrix.one_mulVec, Matrix.mulVec_zero] at this
    exact this
  have hden_pos : 0 < dotProduct es (F_inv.mulVec es) := by
    have h1 := hF_pd (F_inv.mulVec es) hFinv_es_ne
    rw [Matrix.mulVec_mulVec, hFinv, Matrix.one_mulVec, dotProduct_comm] at h1
    exact h1
  have hFinv_symm : F_inv.IsSymm := by
    have h1 : F_invᵀ * F = 1 := by
      have := congrArg Matrix.transpose hFinv
      rw [Matrix.transpose_mul, hF_symm.eq, Matrix.transpose_one] at this; exact this
    calc F_invᵀ = F_invᵀ * (F * F_inv) := by rw [hFinv, Matrix.mul_one]
      _ = (F_invᵀ * F) * F_inv := by rw [Matrix.mul_assoc]
      _ = F_inv := by rw [h1, Matrix.one_mul]
  have hQ_symm : Q.IsSymm := by
    ext i j
    simp [Q, orthoProj, Matrix.transpose_apply, Matrix.one_apply, Matrix.vecMulVec_apply, eq_comm, mul_comm]
  have hQ_idem : Q * Q = Q := by
    ext i j
    simp only [Q, orthoProj, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.vecMulVec_apply]
    have h1 : ∑ k : Fin 3, ((if i = k then (1 : ℝ) else 0) - es i * es k) *
        ((if k = j then (1 : ℝ) else 0) - es k * es j) =
        (if i = j then (1 : ℝ) else 0) - 2 * es i * es j + es i * es j * (∑ k : Fin 3, es k * es k) := by
      fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three] <;> ring
    rw [h1]
    have hsum : ∑ k : Fin 3, es k * es k = 1 := hes_dot
    rw [hsum]; ring
  have hQ_es : Q.mulVec es = 0 := by
    ext i
    simp only [Q, orthoProj, Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply,
      Matrix.vecMulVec_apply, Pi.zero_apply]
    have h1 : ∑ k : Fin 3, ((if i = k then (1 : ℝ) else 0) - es i * es k) * es k =
        es i - es i * ∑ k : Fin 3, es k * es k := by
      simp only [sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, mul_assoc, ← Finset.mul_sum]
    have hsum : ∑ k : Fin 3, es k * es k = 1 := hes_dot
    rw [h1, hsum, mul_one, sub_self]
  have hP_symm : P.IsSymm := by
    ext i j
    simp only [P, schurPseudoinv, Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, smul_eq_mul]
    have hFij : F_inv j i = F_inv i j := by
      have := congrFun (congrFun hFinv_symm.eq i) j; simpa using this
    rw [hFij]; ring
  have hP_es : P.mulVec es = 0 := by
    ext i
    change ∑ k : Fin 3, (F_inv i k - 1 / dotProduct es (F_inv.mulVec es) *
      ((F_inv.mulVec es) i * (F_inv.mulVec es) k)) * es k = 0
    have hrew : ∑ k : Fin 3, (F_inv i k - 1 / dotProduct es (F_inv.mulVec es) *
          ((F_inv.mulVec es) i * (F_inv.mulVec es) k)) * es k =
        (F_inv.mulVec es) i - (F_inv.mulVec es) i *
          (dotProduct es (F_inv.mulVec es) / dotProduct es (F_inv.mulVec es)) := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
    rw [hrew, div_self hden_pos.ne', mul_one, sub_self]
  have hPQ : P * Q = P := by
    ext i j
    have h1 : (P * Q) i j = P i j - (P.mulVec es) i * es j := by
      simp only [Q, orthoProj, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply,
        Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct]
      fin_cases j <;> simp [Fin.sum_univ_three] <;> ring
    rw [h1, hP_es, Pi.zero_apply, zero_mul, sub_zero]
  have hQP : Q * P = P := by
    have := congrArg Matrix.transpose hPQ
    rw [Matrix.transpose_mul, hQ_symm.eq, hP_symm.eq] at this
    exact this
  have hPFQ : P * F * Q = Q := by
    have hPF : P * F = 1 - (1 / dotProduct es (F_inv.mulVec es)) • Matrix.vecMulVec (F_inv.mulVec es) es := by
      have hFinvF : F_inv * F = 1 := by
        have h1 : F_invᵀ * F = 1 := by
          have := congrArg Matrix.transpose hFinv
          rw [Matrix.transpose_mul, hF_symm.eq, Matrix.transpose_one] at this; exact this
        rwa [hFinv_symm.eq] at h1
      ext i j
      have hwF : (F.mulVec (F_inv.mulVec es)) j = es j := by
        rw [Matrix.mulVec_mulVec, hFinv, Matrix.one_mulVec]
      have hsum : ∑ k : Fin 3, (F_inv.mulVec es) k * F k j = es j := by
        have hFkj : ∀ k : Fin 3, F k j = F j k := fun k => by
          have := congrFun (congrFun hF_symm.eq j) k; simpa using this
        simp_rw [hFkj]; simpa [Matrix.mulVec, dotProduct, mul_comm] using hwF
      simp only [P, schurPseudoinv, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, smul_eq_mul]
      have h1 : ∑ k : Fin 3, (F_inv i k - 1 / dotProduct es (F_inv.mulVec es) *
            ((F_inv.mulVec es) i * (F_inv.mulVec es) k)) * F k j =
          (F_inv * F) i j - 1 / dotProduct es (F_inv.mulVec es) * ((F_inv.mulVec es) i *
            ∑ k : Fin 3, (F_inv.mulVec es) k * F k j) := by
        simp only [Matrix.mul_apply, Fin.sum_univ_three]; ring
      rw [h1, hFinvF, hsum]
    rw [hPF]
    ext i j
    have heQ : ∑ k : Fin 3, es k * Q k j = 0 := by
      have hQkj : ∀ k : Fin 3, Q k j = Q j k := fun k => by
        have := congrFun (congrFun hQ_symm.eq j) k; simpa using this
      simp_rw [hQkj]
      have := congrFun hQ_es j
      simpa [Matrix.mulVec, dotProduct, mul_comm] using this
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      Matrix.one_apply, smul_eq_mul]
    have h1 : ∑ k : Fin 3, ((if i = k then (1 : ℝ) else 0) - 1 / dotProduct es (F_inv.mulVec es) *
          ((F_inv.mulVec es) i * es k)) * Q k j =
        Q i j - 1 / dotProduct es (F_inv.mulVec es) * ((F_inv.mulVec es) i * ∑ k : Fin 3, es k * Q k j) := by
      fin_cases i <;> simp [Fin.sum_univ_three] <;> ring
    rw [h1, heQ, mul_zero, mul_zero, sub_zero]
  have hPA : P * A = Q := by
    dsimp only [A]
    calc P * (Q * F * Q) = (P * Q) * F * Q := by simp only [Matrix.mul_assoc]
      _ = P * F * Q := by rw [hPQ]
      _ = Q := hPFQ
  have hAP : A * P = Q := by
    have hA_symm : A.IsSymm := by
      dsimp only [A]; rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hQ_symm.eq, hF_symm.eq,
        Matrix.mul_assoc]
    have := congrArg Matrix.transpose hPA
    rw [Matrix.transpose_mul, hA_symm.eq, hP_symm.eq, hQ_symm.eq] at this
    exact this
  have hAPA : A * P * A = A := by
    calc A * P * A = Q * (Q * F * Q) := by rw [hAP]
      _ = (Q * Q) * F * Q := by simp only [Matrix.mul_assoc]
      _ = A := by rw [hQ_idem]
  have hPAP : P * A * P = P := by
    rw [hPA, hQP]
  have htr : F_inv.trace - P.trace =
      dotProduct (F_inv.mulVec es) (F_inv.mulVec es) / dotProduct es (F_inv.mulVec es) := by
    dsimp only [P, schurPseudoinv]
    rw [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
    have htr_vv : (Matrix.vecMulVec (F_inv.mulVec es) (F_inv.mulVec es)).trace =
        dotProduct (F_inv.mulVec es) (F_inv.mulVec es) := by
      simp [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, dotProduct]
    rw [htr_vv]; ring
  exact ⟨hQ_symm, hQ_idem, hQ_es, hAP, hPA, hAPA, hPAP, hAP.symm ▸ hQ_symm, hPA.symm ▸ hQ_symm, htr⟩

/-! ### Part 4: Expected HS Distance (Corrected Eq. 25, Eq. 30) & Infidelity (Eqs. 31, 33) -/

/-- Corrected expected squared Hilbert–Schmidt distance under GDA + LBA (Eq. 25 with the true
Gaussian-integral third term `(1 - ‖s‖)²` replacing printed `(1 - ‖s‖²)`). -/
public noncomputable def approxExpectedHS (s : Fin 3 → ℝ) (F_inv : Matrix (Fin 3) (Fin 3) ℝ) (N : ℝ) : ℝ :=
  let es := blochDir s
  let w := F_inv.mulVec es
  let v1 := dotProduct es w
  let v2 := dotProduct w w
  let a := 1 - blochNorm s
  let Ns := nStar s F_inv
  (1 / (4 * N)) * (F_inv.trace - (1 / 2 : ℝ) * (v2 / v1) * erfc (Real.sqrt (N / Ns))) -
    (1 / 4 : ℝ) * (a / Real.sqrt (2 * Real.pi * v1)) * (v2 / v1) * (Real.exp (-(N / Ns)) / Real.sqrt N) +
    (1 / 8 : ℝ) * a ^ 2 * (v2 / v1 ^ 2) * erfc (Real.sqrt (N / Ns))

/-- Pure-state (`‖s‖ = 1`) expected squared Hilbert–Schmidt distance under GDA + LBA (Eq. 30). -/
public noncomputable def approxExpectedHSPure (s : Fin 3 → ℝ) (F_inv : Matrix (Fin 3) (Fin 3) ℝ) (N : ℝ) : ℝ :=
  let es := blochDir s
  let w := F_inv.mulVec es
  (1 / (4 * N)) * (F_inv.trace - (1 / 2 : ℝ) * (dotProduct w w / dotProduct es w))

/-- Mixed-state (`‖s‖ < 1`) approximate expected infidelity under GDA + LBA (Eq. 31). -/
public noncomputable def approxExpectedIF (s : Fin 3 → ℝ) (F_inv : Matrix (Fin 3) (Fin 3) ℝ) (N : ℝ) : ℝ :=
  let es := blochDir s
  let v1 := dotProduct es (F_inv.mulVec es)
  let sFs := dotProduct s (F_inv.mulVec s)
  let P := schurPseudoinv s F_inv
  let a := 1 - blochNorm s
  let Ns := nStar s F_inv
  (1 / 4 : ℝ) * (F_inv.trace + sFs / (1 - blochNormSq s)) * (1 / N) *
      (1 - (1 / 2 : ℝ) * erfc (Real.sqrt (N / Ns))) -
    (1 / 4 : ℝ) * (a / Real.sqrt (2 * Real.pi * v1)) *
      (F_inv.trace - P.trace + sFs / (1 - blochNormSq s)) * (Real.exp (-(N / Ns)) / Real.sqrt N) +
    (1 / 4 : ℝ) * a * erfc (Real.sqrt (N / Ns))

/-- Pure-state (`‖s‖ = 1`) approximate expected infidelity under GDA + LBA (Eq. 33). -/
public noncomputable def approxExpectedIFPure (s : Fin 3 → ℝ) (F_inv : Matrix (Fin 3) (Fin 3) ℝ) (N : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.sqrt (dotProduct (blochDir s) (F_inv.mulVec (blochDir s)) / (2 * Real.pi)) *
    (1 / Real.sqrt N)

/-- **Sec. III.C (Corrected Eq. 25, Eq. 30 & Asymptotic Convergence to Cramér–Rao)**:
For any nonzero Bloch vector `s` (`0 < ‖s‖ ≤ 1`), symmetric positive definite `F` with inverse
`F_inv`, and `N > 0`, letting `σ = √((e_s · F_s⁻¹ e_s) / N)` and `a = 1 - ‖s‖`:
1. **Exact Gaussian-integral derivation of corrected Eq. (25)** (`‖s‖ < 1`):
   the unconstrained CRB plus the LBA boundary-projection shift
   `(1/4) (‖F_s⁻¹ e_s‖² / (e_s · F_s⁻¹ e_s)²) ∫_{u > a} (a² - u²) φ_σ(u) du` equals
   `approxExpectedHS s F_inv N` identically;
2. **Strict Cramér–Rao bound beating for every finite `N > 0`** (`‖s‖ < 1`):
   `approxExpectedHS s F_inv N < (1 / (4N)) tr(F_s⁻¹)`;
3. **Asymptotic convergence to CRB (`‖s‖ < 1`)**:
   `N * (approxExpectedHS s F_inv N - (1 / (4N)) tr(F_s⁻¹)) → 0` as `N → ∞` (with explicit
   exponential decay factor `exp(-N / N^*)`);
4. **Pure-state Eq. (30) (`‖s‖ = 1`, `a = 0`)**:
   the Gaussian integral evaluates identically to `approxExpectedHSPure s F_inv N`, which is
   strictly below `(1 / (4N)) tr(F_s⁻¹)` for EVERY `N > 0` by a constant relative fraction
   `(1/2) (e_s · F_s⁻² e_s) / ((e_s · F_s⁻¹ e_s) tr(F_s⁻¹)) > 0`, breaking the Cramér–Rao bound
   even in the asymptotic limit `N → ∞`. -/
public theorem expectedHS_gaussian_derivation_and_pure_eq30 {s : Fin 3 → ℝ} (hs : blochNormSq s ≠ 0)
    {F F_inv : Matrix (Fin 3) (Fin 3) ℝ} (hF_symm : F.IsSymm)
    (hF_pd : ∀ u : Fin 3 → ℝ, u ≠ 0 → 0 < dotProduct u (F.mulVec u))
    (hFinv : F * F_inv = 1) :
    let es := blochDir s
    let w := F_inv.mulVec es
    let v1 := dotProduct es w
    let v2 := dotProduct w w
    let a := 1 - blochNorm s
    (blochNorm s < 1 →
      (∀ N : ℝ, 0 < N →
        let σ := Real.sqrt (v1 / N)
        (1 / (4 * N)) * F_inv.trace +
          (1 / 4 : ℝ) * (v2 / v1 ^ 2) *
            ∫ u in Set.Ioi a, (a ^ 2 - u ^ 2) *
              ((1 / Real.sqrt (2 * Real.pi * σ ^ 2)) * Real.exp (-(u ^ 2 / (2 * σ ^ 2)))) =
          approxExpectedHS s F_inv N) ∧
      (∀ N : ℝ, 0 < N → approxExpectedHS s F_inv N < (1 / (4 * N)) * F_inv.trace) ∧
      Filter.Tendsto (fun N : ℝ => N * (approxExpectedHS s F_inv N - (1 / (4 * N)) * F_inv.trace))
        Filter.atTop (nhds 0)) ∧
    (blochNorm s = 1 →
      ∀ N : ℝ, 0 < N →
        let σ := Real.sqrt (v1 / N)
        (1 / (4 * N)) * F_inv.trace +
          (1 / 4 : ℝ) * (v2 / v1 ^ 2) *
            ∫ u in Set.Ioi (0 : ℝ), (0 ^ 2 - u ^ 2) *
              ((1 / Real.sqrt (2 * Real.pi * σ ^ 2)) * Real.exp (-(u ^ 2 / (2 * σ ^ 2)))) =
          approxExpectedHSPure s F_inv N ∧
        approxExpectedHSPure s F_inv N < (1 / (4 * N)) * F_inv.trace) := by
  intro es w v1 v2 a
  have hes_norm : blochNormSq es = 1 := (approxMLE_unique_minimizer_eq23_24 hs hF_symm hF_pd hFinv).1
  have hes_ne : es ≠ 0 := fun h => by
    have : blochNormSq es = 0 := by simp [h, blochNormSq]
    linarith
  have hw_ne : w ≠ 0 := fun h => hes_ne <| by
    have := congrArg F.mulVec h
    rw [Matrix.mulVec_mulVec, hFinv, Matrix.one_mulVec, Matrix.mulVec_zero] at this
    exact this
  have hv1_pos : 0 < v1 := by
    have h1 := hF_pd w hw_ne
    rw [Matrix.mulVec_mulVec, hFinv, Matrix.one_mulVec, dotProduct_comm] at h1
    exact h1
  have hv2_pos : 0 < v2 := by
    have hnn : 0 ≤ v2 := Finset.sum_nonneg fun i _ => mul_self_nonneg (w i)
    refine lt_of_le_of_ne hnn fun h0 => hw_ne ?_
    ext i
    have hsq0 : w i ^ 2 = 0 := by
      have hsum : ∑ j : Fin 3, w j ^ 2 = 0 := by simpa [v2, dotProduct, sq] using h0.symm
      exact le_antisymm (by
        have := Finset.single_le_sum (fun j _ => sq_nonneg (w j)) (Finset.mem_univ i)
        linarith) (sq_nonneg _)
    exact eq_zero_of_pow_eq_zero hsq0
  have hgauss := erfc_and_gaussian_tail_moments
  -- Shared 1D Gaussian tail identity for any a0 : ℝ and N > 0
  have htail_id : ∀ (a0 N : ℝ), 0 < N →
      let σ := Real.sqrt (v1 / N)
      ∫ u in Set.Ioi a0, (a0 ^ 2 - u ^ 2) *
          ((1 / Real.sqrt (2 * Real.pi * σ ^ 2)) * Real.exp (-(u ^ 2 / (2 * σ ^ 2)))) =
        (a0 ^ 2 / 2 - σ ^ 2 / 2) * erfc (a0 / (Real.sqrt 2 * σ)) -
        (σ * a0 / Real.sqrt (2 * Real.pi)) * Real.exp (-(a0 ^ 2 / (2 * σ ^ 2))) := by
    intro a0 N hN σ
    have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (div_pos hv1_pos hN)
    have hm := hgauss.2.2.2 σ hσ_pos a0
    have hint0 : IntegrableOn (fun u : ℝ => (1 / Real.sqrt (2 * Real.pi * σ ^ 2)) *
        Real.exp (-(u ^ 2 / (2 * σ ^ 2)))) (Set.Ioi a0) volume := by
      have h := (integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (2 * σ ^ 2))).const_mul
        (1 / Real.sqrt (2 * Real.pi * σ ^ 2))
      exact (h.congr (Filter.Eventually.of_forall fun u => by dsimp only; congr 2; ring)).integrableOn
    have hint2 : IntegrableOn (fun u : ℝ => u ^ 2 * ((1 / Real.sqrt (2 * Real.pi * σ ^ 2)) *
        Real.exp (-(u ^ 2 / (2 * σ ^ 2))))) (Set.Ioi a0) volume := by
      have hdom : Integrable (fun u : ℝ => (1 / Real.sqrt (2 * Real.pi * σ ^ 2)) *
          ((4 * σ ^ 2) * Real.exp (-(1 / (4 * σ ^ 2)) * u ^ 2))) volume :=
        ((integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (4 * σ ^ 2))).const_mul (4 * σ ^ 2)).const_mul _
      refine (hdom.mono' (by fun_prop) (Filter.Eventually.of_forall fun u => ?_)).integrableOn
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg u),
          abs_of_pos (div_pos one_pos (Real.sqrt_pos.mpr (by positivity))), abs_of_pos (Real.exp_pos _)]
      have h1 : u ^ 2 / (4 * σ ^ 2) ≤ Real.exp (u ^ 2 / (4 * σ ^ 2)) := by
        linarith [Real.add_one_le_exp (u ^ 2 / (4 * σ ^ 2))]
      have h2 : u ^ 2 ≤ (4 * σ ^ 2) * Real.exp (u ^ 2 / (4 * σ ^ 2)) := by
        have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 4 * σ ^ 2)
        rwa [mul_div_cancel₀ _ (by positivity : (4 * σ ^ 2 : ℝ) ≠ 0)] at hmul
      calc u ^ 2 * (1 / Real.sqrt (2 * Real.pi * σ ^ 2) * Real.exp (-(u ^ 2 / (2 * σ ^ 2))))
          = 1 / Real.sqrt (2 * Real.pi * σ ^ 2) * (u ^ 2 * Real.exp (-(u ^ 2 / (2 * σ ^ 2)))) := by ring
        _ ≤ 1 / Real.sqrt (2 * Real.pi * σ ^ 2) *
            ((4 * σ ^ 2) * Real.exp (u ^ 2 / (4 * σ ^ 2)) * Real.exp (-(u ^ 2 / (2 * σ ^ 2)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le) (by positivity)
        _ = 1 / Real.sqrt (2 * Real.pi * σ ^ 2) * (4 * σ ^ 2 * Real.exp (-(1 / (4 * σ ^ 2)) * u ^ 2)) := by
            congr 1; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have hsplit : (fun u : ℝ => (a0 ^ 2 - u ^ 2) *
          ((1 / Real.sqrt (2 * Real.pi * σ ^ 2)) * Real.exp (-(u ^ 2 / (2 * σ ^ 2))))) =
        fun u => a0 ^ 2 * ((1 / Real.sqrt (2 * Real.pi * σ ^ 2)) * Real.exp (-(u ^ 2 / (2 * σ ^ 2)))) -
          u ^ 2 * ((1 / Real.sqrt (2 * Real.pi * σ ^ 2)) * Real.exp (-(u ^ 2 / (2 * σ ^ 2)))) := by
      ext u; ring
    rw [hsplit, integral_sub (hint0.const_mul (a0 ^ 2)) hint2, integral_const_mul, hm.1, hm.2.2]
    ring
  refine ⟨?_, ?_⟩
  · intro hs_lt
    have ha_pos : 0 < a := by dsimp only [a]; linarith
    have hNs_pos : 0 < nStar s F_inv := div_pos (mul_pos two_pos hv1_pos) (pow_pos ha_pos 2)
    have heq_all : ∀ N : ℝ, 0 < N →
        let σ := Real.sqrt (v1 / N)
        (1 / (4 * N)) * F_inv.trace +
          (1 / 4 : ℝ) * (v2 / v1 ^ 2) *
            ∫ u in Set.Ioi a, (a ^ 2 - u ^ 2) *
              ((1 / Real.sqrt (2 * Real.pi * σ ^ 2)) * Real.exp (-(u ^ 2 / (2 * σ ^ 2)))) =
          approxExpectedHS s F_inv N := by
      intro N hN σ
      rw [htail_id a N hN]
      have hσ_sq : σ ^ 2 = v1 / N := Real.sq_sqrt (div_nonneg hv1_pos.le hN.le)
      have harg_sq : a ^ 2 / (2 * σ ^ 2) = N / nStar s F_inv := by
        rw [hσ_sq]; unfold nStar
        change a ^ 2 / (2 * (v1 / N)) = N / (2 * v1 / a ^ 2)
        field_simp [hv1_pos.ne', hN.ne', ha_pos.ne']
      have harg : a / (Real.sqrt 2 * σ) = Real.sqrt (N / nStar s F_inv) := by
        rw [← harg_sq]
        have hpos : 0 < Real.sqrt 2 * σ := mul_pos (Real.sqrt_pos.mpr two_pos) (Real.sqrt_pos.mpr (div_pos hv1_pos hN))
        rw [show a ^ 2 / (2 * σ ^ 2) = (a / (Real.sqrt 2 * σ)) ^ 2 by
              rw [div_pow, mul_pow, Real.sq_sqrt (x := 2) (by norm_num)],
            Real.sqrt_sq (div_pos ha_pos hpos).le]
      have hsqrt_v1 : Real.sqrt (2 * Real.pi * v1) = Real.sqrt (2 * Real.pi) * Real.sqrt v1 :=
        Real.sqrt_mul (by positivity) v1
      rw [harg_sq, harg, hσ_sq]
      change (1 / (4 * N)) * F_inv.trace +
          (1 / 4 : ℝ) * (v2 / v1 ^ 2) *
            ((a ^ 2 / 2 - v1 / N / 2) * erfc (Real.sqrt (N / nStar s F_inv)) -
              Real.sqrt (v1 / N) * a / Real.sqrt (2 * Real.pi) * Real.exp (-(N / nStar s F_inv))) =
        (1 / (4 * N)) * (F_inv.trace - (1 / 2 : ℝ) * (v2 / v1) * erfc (Real.sqrt (N / nStar s F_inv))) -
          (1 / 4 : ℝ) * (a / Real.sqrt (2 * Real.pi * v1)) * (v2 / v1) *
            (Real.exp (-(N / nStar s F_inv)) / Real.sqrt N) +
          (1 / 8 : ℝ) * a ^ 2 * (v2 / v1 ^ 2) * erfc (Real.sqrt (N / nStar s F_inv))
      rw [Real.sqrt_div hv1_pos.le N, hsqrt_v1]
      have hne1 : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hne2 : Real.sqrt v1 ≠ 0 := (Real.sqrt_pos.mpr hv1_pos).ne'
      have hne3 : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hN).ne'
      have hsq_v1 : Real.sqrt v1 * Real.sqrt v1 = v1 := Real.mul_self_sqrt hv1_pos.le
      field_simp [hv1_pos.ne', hN.ne', hne1, hne2, hne3]
      linear_combination -(2 * a * N * Real.exp (-(N / nStar s F_inv)) * v2 * 8 * hsq_v1)
    refine ⟨heq_all, ?_, ?_⟩
    · intro N hN
      rw [← heq_all N hN]
      set σ := Real.sqrt (v1 / N)
      have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (div_pos hv1_pos hN)
      -- Since u > a > 0, a² - u² < 0 everywhere on (a, ∞), so the shift integral is strictly negative!
      have hneg_int : ∫ u in Set.Ioi a, (a ^ 2 - u ^ 2) *
          ((1 / Real.sqrt (2 * Real.pi * σ ^ 2)) * Real.exp (-(u ^ 2 / (2 * σ ^ 2)))) < 0 := by
        rw [htail_id a N hN]
        set t : ℝ := a / (Real.sqrt 2 * σ)
        have ht_pos : 0 < t := div_pos ha_pos (mul_pos (Real.sqrt_pos.mpr two_pos) hσ_pos)
        -- Use tighter bound: ∫_{t}^∞ (t² - x²) exp(-x²) dx < 0 directly via htail_id or Mill's ratio?
        -- Actually erfc(t) ≤ exp(-t²)/(√π t) only gives a²/2 * erfc ≤ a σ / √(2π) * exp(-t²),
        -- which ALREADY gives (a²/2 - σ²/2) erfc - (σ a / √(2π)) exp(-t²) ≤ -(σ²/2) erfc(t) < 0!!
        have hm := hgauss.2.2.1 t ht_pos
        have hpos_erfc := hgauss.2.1 t
        have htsq : t ^ 2 = a ^ 2 / (2 * σ ^ 2) := by
          dsimp only [t]; rw [div_pow, mul_pow, Real.sq_sqrt (x := 2) (by norm_num)]
        have hcancel : (a ^ 2 / 2) * (Real.exp (-(t ^ 2)) / (Real.sqrt Real.pi * t)) =
            (σ * a / Real.sqrt (2 * Real.pi)) * Real.exp (-(a ^ 2 / (2 * σ ^ 2))) := by
          rw [htsq, Real.sqrt_mul (by norm_num) Real.pi]
          dsimp only [t]
          have hne2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
          have hnepi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
          field_simp [hne2, hnepi, ha_pos.ne', hσ_pos.ne']
          exact Real.sq_sqrt (by norm_num)
        have h1 : (a ^ 2 / 2) * erfc t ≤ (σ * a / Real.sqrt (2 * Real.pi)) * Real.exp (-(a ^ 2 / (2 * σ ^ 2))) := by
          calc (a ^ 2 / 2) * erfc t ≤ (a ^ 2 / 2) * (Real.exp (-(t ^ 2)) / (Real.sqrt Real.pi * t)) :=
                mul_le_mul_of_nonneg_left hm (by positivity)
            _ = (σ * a / Real.sqrt (2 * Real.pi)) * Real.exp (-(a ^ 2 / (2 * σ ^ 2))) := hcancel
        have h2 : 0 < (σ ^ 2 / 2) * erfc t := mul_pos (by positivity) hpos_erfc
        linarith
      have hpre_pos : 0 < (1 / 4 : ℝ) * (v2 / v1 ^ 2) := by positivity
      nlinarith
    · -- Exponential decay of N * (approxExpectedHS - CRB) to 0 as N → ∞
      set Ns : ℝ := nStar s F_inv
      have hzero_exp : ∀ k : ℕ, Filter.Tendsto (fun N : ℝ => N ^ k * Real.exp (-(N / Ns))) Filter.atTop (nhds 0) := by
        intro k
        have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k
        have hdiv : Filter.Tendsto (fun N : ℝ => N / Ns) Filter.atTop Filter.atTop :=
          (Filter.Tendsto.const_mul_atTop (inv_pos.mpr hNs_pos) Filter.tendsto_id).congr fun N => by
            dsimp only [id_eq]; ring
        have hcomp := (h1.comp hdiv).const_mul (Ns ^ k)
        simp only [mul_zero] at hcomp
        refine hcomp.congr fun N => ?_
        dsimp only [Function.comp_def]
        rw [div_pow]; field_simp [hNs_pos.ne']
      -- Bound |N * (approxExpectedHS - CRB)| by C * (N + 1) * exp(-N / Ns) for N ≥ Ns
      set C : ℝ := (1 / 8 : ℝ) * (v2 / v1) / Real.sqrt Real.pi +
        (1 / 4 : ℝ) * (a / Real.sqrt (2 * Real.pi * v1)) * (v2 / v1) +
        (1 / 8 : ℝ) * a ^ 2 * (v2 / v1 ^ 2) / Real.sqrt Real.pi
      have hdom : Filter.Tendsto (fun N : ℝ => C * (N * Real.exp (-(N / Ns)) + Real.exp (-(N / Ns))))
          Filter.atTop (nhds 0) := by
        have h0 := hzero_exp 0
        have h1 := hzero_exp 1
        simp only [pow_zero, one_mul, pow_one] at h0 h1
        simpa using (h1.add h0).const_mul C
      refine squeeze_zero_norm' ?_ hdom
      filter_upwards [Filter.eventually_ge_atTop (max Ns 1)] with N hN_ge
      have hN_Ns : Ns ≤ N := (le_max_left _ _).trans hN_ge
      have hN_1 : 1 ≤ N := (le_max_right _ _).trans hN_ge
      have hN_pos : 0 < N := by linarith
      have hsqrt_ge1 : 1 ≤ Real.sqrt (N / Ns) := by
        rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
        exact Real.sqrt_le_sqrt ((one_le_div hNs_pos).mpr hN_Ns)
      have herfc_le : erfc (Real.sqrt (N / Ns)) ≤ Real.exp (-(N / Ns)) / Real.sqrt Real.pi := by
        have hm := hgauss.2.2.1 (Real.sqrt (N / Ns)) (by linarith)
        rw [Real.sq_sqrt (div_nonneg hN_pos.le hNs_pos.le)] at hm
        calc erfc (Real.sqrt (N / Ns))
            ≤ Real.exp (-(N / Ns)) / (Real.sqrt Real.pi * Real.sqrt (N / Ns)) := hm
          _ ≤ Real.exp (-(N / Ns)) / Real.sqrt Real.pi := by
              rw [div_le_div_iff₀ (mul_pos (Real.sqrt_pos.mpr Real.pi_pos) (by linarith))
                (Real.sqrt_pos.mpr Real.pi_pos)]
              have h1 : Real.sqrt Real.pi ≤ Real.sqrt Real.pi * Real.sqrt (N / Ns) :=
                le_mul_of_one_le_right (Real.sqrt_nonneg _) hsqrt_ge1
              exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      have hsqrtN_le : Real.sqrt N ≤ N := by
        have h1 : Real.sqrt N ≤ Real.sqrt (N ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        rwa [Real.sqrt_sq hN_pos.le] at h1
      have hdiff : N * (approxExpectedHS s F_inv N - (1 / (4 * N)) * F_inv.trace) =
          -(1 / 8 : ℝ) * (v2 / v1) * erfc (Real.sqrt (N / Ns)) -
          (1 / 4 : ℝ) * (a / Real.sqrt (2 * Real.pi * v1)) * (v2 / v1) * (Real.sqrt N * Real.exp (-(N / Ns))) +
          (1 / 8 : ℝ) * a ^ 2 * (v2 / v1 ^ 2) * (N * erfc (Real.sqrt (N / Ns))) := by
        unfold approxExpectedHS
        dsimp only
        have hN_div_sqrt : N * (Real.exp (-(N / Ns)) / Real.sqrt N) = Real.sqrt N * Real.exp (-(N / Ns)) := by
          have h1 : N / Real.sqrt N = Real.sqrt N := by
            rw [div_eq_iff (Real.sqrt_pos.mpr hN_pos).ne', Real.mul_self_sqrt hN_pos.le]
          calc N * (Real.exp (-(N / Ns)) / Real.sqrt N)
              = (N / Real.sqrt N) * Real.exp (-(N / Ns)) := by ring
            _ = Real.sqrt N * Real.exp (-(N / Ns)) := by rw [h1]
        have hN_cancel : N * (1 / (4 * N)) = 1 / 4 := by field_simp [hN_pos.ne']
        calc N * ((1 / (4 * N)) * (F_inv.trace - (1 / 2 : ℝ) * (v2 / v1) * erfc (Real.sqrt (N / Ns))) -
              (1 / 4 : ℝ) * (a / Real.sqrt (2 * Real.pi * v1)) * (v2 / v1) * (Real.exp (-(N / Ns)) / Real.sqrt N) +
              (1 / 8 : ℝ) * a ^ 2 * (v2 / v1 ^ 2) * erfc (Real.sqrt (N / Ns)) -
              (1 / (4 * N)) * F_inv.trace)
            = (N * (1 / (4 * N))) * (-(1 / 2 : ℝ) * (v2 / v1) * erfc (Real.sqrt (N / Ns))) -
              (1 / 4 : ℝ) * (a / Real.sqrt (2 * Real.pi * v1)) * (v2 / v1) * (N * (Real.exp (-(N / Ns)) / Real.sqrt N)) +
              (1 / 8 : ℝ) * a ^ 2 * (v2 / v1 ^ 2) * (N * erfc (Real.sqrt (N / Ns))) := by ring
          _ = _ := by rw [hN_cancel, hN_div_sqrt]; ring
      rw [Real.norm_eq_abs, hdiff]
      have htri : |-(1 / 8 : ℝ) * (v2 / v1) * erfc (Real.sqrt (N / Ns)) -
          (1 / 4 : ℝ) * (a / Real.sqrt (2 * Real.pi * v1)) * (v2 / v1) * (Real.sqrt N * Real.exp (-(N / Ns))) +
          (1 / 8 : ℝ) * a ^ 2 * (v2 / v1 ^ 2) * (N * erfc (Real.sqrt (N / Ns)))| ≤
          |-(1 / 8 : ℝ) * (v2 / v1) * erfc (Real.sqrt (N / Ns))| +
          |(1 / 4 : ℝ) * (a / Real.sqrt (2 * Real.pi * v1)) * (v2 / v1) * (Real.sqrt N * Real.exp (-(N / Ns)))| +
          |(1 / 8 : ℝ) * a ^ 2 * (v2 / v1 ^ 2) * (N * erfc (Real.sqrt (N / Ns)))| :=
        (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      have habs1 : |-(1 / 8 : ℝ) * (v2 / v1) * erfc (Real.sqrt (N / Ns))| ≤
          ((1 / 8 : ℝ) * (v2 / v1) / Real.sqrt Real.pi) * Real.exp (-(N / Ns)) := by
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8),
            abs_of_pos (div_pos hv2_pos hv1_pos), abs_of_pos (hgauss.2.1 _)]
        calc (1 / 8 : ℝ) * (v2 / v1) * erfc (Real.sqrt (N / Ns))
            ≤ (1 / 8 : ℝ) * (v2 / v1) * (Real.exp (-(N / Ns)) / Real.sqrt Real.pi) :=
              mul_le_mul_of_nonneg_left herfc_le (by positivity)
          _ = ((1 / 8 : ℝ) * (v2 / v1) / Real.sqrt Real.pi) * Real.exp (-(N / Ns)) := by ring
      have habs2 : |(1 / 4 : ℝ) * (a / Real.sqrt (2 * Real.pi * v1)) * (v2 / v1) *
            (Real.sqrt N * Real.exp (-(N / Ns)))| ≤
          ((1 / 4 : ℝ) * (a / Real.sqrt (2 * Real.pi * v1)) * (v2 / v1)) * (N * Real.exp (-(N / Ns))) := by
        rw [abs_of_pos (by positivity)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsqrtN_le (Real.exp_pos _).le) (by positivity)
      have habs3 : |(1 / 8 : ℝ) * a ^ 2 * (v2 / v1 ^ 2) * (N * erfc (Real.sqrt (N / Ns)))| ≤
          ((1 / 8 : ℝ) * a ^ 2 * (v2 / v1 ^ 2) / Real.sqrt Real.pi) * (N * Real.exp (-(N / Ns))) := by
        rw [abs_of_pos (mul_pos (by positivity) (mul_pos hN_pos (hgauss.2.1 _)))]
        calc (1 / 8 : ℝ) * a ^ 2 * (v2 / v1 ^ 2) * (N * erfc (Real.sqrt (N / Ns)))
            ≤ (1 / 8 : ℝ) * a ^ 2 * (v2 / v1 ^ 2) * (N * (Real.exp (-(N / Ns)) / Real.sqrt Real.pi)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left herfc_le hN_pos.le) (by positivity)
          _ = ((1 / 8 : ℝ) * a ^ 2 * (v2 / v1 ^ 2) / Real.sqrt Real.pi) * (N * Real.exp (-(N / Ns))) := by ring
      have h1_nn : 0 ≤ ((1 / 8 : ℝ) * (v2 / v1) / Real.sqrt Real.pi) * (N * Real.exp (-(N / Ns))) := by positivity
      have h2_nn : 0 ≤ ((1 / 4 : ℝ) * (a / Real.sqrt (2 * Real.pi * v1)) * (v2 / v1)) * Real.exp (-(N / Ns)) := by positivity
      have h3_nn : 0 ≤ ((1 / 8 : ℝ) * a ^ 2 * (v2 / v1 ^ 2) / Real.sqrt Real.pi) * Real.exp (-(N / Ns)) := by positivity
      dsimp only [C]
      linarith
  · intro hs_pure N hN σ
    dsimp only [σ]
    rw [htail_id 0 N hN]
    have hσ_sq : Real.sqrt (v1 / N) ^ 2 = v1 / N := Real.sq_sqrt (div_nonneg hv1_pos.le hN.le)
    simp only [zero_pow two_ne_zero, zero_div, zero_sub, mul_zero, zero_mul, hgauss.1, mul_one, hσ_sq]
    change (1 / (4 * N) * F_inv.trace + 1 / 4 * (v2 / v1 ^ 2) * (-(v1 / N / 2) - 0) =
        (1 / (4 * N)) * (F_inv.trace - (1 / 2 : ℝ) * (v2 / v1))) ∧
      (1 / (4 * N)) * (F_inv.trace - (1 / 2 : ℝ) * (v2 / v1)) < (1 / (4 * N)) * F_inv.trace
    refine ⟨?_, ?_⟩
    · field_simp [hv1_pos.ne', hN.ne']; ring
    · have hgap : 0 < (1 / (8 * N)) * (v2 / v1) := by positivity
      have heq : (1 / (4 * N)) * F_inv.trace - (1 / (4 * N)) * (F_inv.trace - (1 / 2 : ℝ) * (v2 / v1)) =
          (1 / (8 * N)) * (v2 / v1) := by ring
      linarith

/-- **Sec. III.D (Eqs. 31–33 — Expected Infidelity Derivation, Convergence to CRB & Pure `O(1/√N)`)**:
For any nonzero Bloch vector `s` (`0 < ‖s‖ ≤ 1`), symmetric positive definite `F` with inverse
`F_inv`, and `N > 0`, letting `σ = √((e_s · F_s⁻¹ e_s) / N)` and `a = 1 - ‖s‖`:
1. **Exact Gaussian-integral derivation of Eq. (31)** (`‖s‖ < 1`):
   using the orthogonal decomposition `δ = u (F_s⁻¹ e_s / (e_s · F_s⁻¹ e_s)) + δ_⊥` with
   `E[‖δ_⊥‖²] = (1/N) tr((Q_s F_s Q_s)⁻)` and boundary linear loss `(1/2)(1 - ‖s‖)` on `u > a`,
   the total expected infidelity equals `approxExpectedIF s F_inv N` identically;
2. **Asymptotic convergence to second-order CRB (`‖s‖ < 1`)**:
   `N * (approxExpectedIF s F_inv N - (1 / (4N)) (tr(F_s⁻¹) + sᵀ F_s⁻¹ s / (1 - ‖s‖²))) → 0`
   as `N → ∞`;
3. **Pure-state Eq. (33) (`‖s‖ = 1`)**:
   the exact Gaussian integral `(1/2) ∫_{u > 0} u φ_σ(u) du` equals
   `approxExpectedIFPure s F_inv N = (1/2) √((e_s · F_s⁻¹ e_s) / (2π)) / √N`, scaling as `O(1/√N)`. -/
public theorem expectedIF_gaussian_derivation_eq31_33 {s : Fin 3 → ℝ} (hs : blochNormSq s ≠ 0)
    {F F_inv : Matrix (Fin 3) (Fin 3) ℝ} (hF_symm : F.IsSymm)
    (hF_pd : ∀ u : Fin 3 → ℝ, u ≠ 0 → 0 < dotProduct u (F.mulVec u))
    (hFinv : F * F_inv = 1) :
    let es := blochDir s
    let w := F_inv.mulVec es
    let v1 := dotProduct es w
    let P := schurPseudoinv s F_inv
    let a := 1 - blochNorm s
    (blochNorm s < 1 →
      (∀ N : ℝ, 0 < N →
        let σ := Real.sqrt (v1 / N)
        let prob_in := 1 - ∫ u in Set.Ioi a, (1 / Real.sqrt (2 * Real.pi * σ ^ 2)) * Real.exp (-(u ^ 2 / (2 * σ ^ 2)))
        let u2_in := σ ^ 2 - ∫ u in Set.Ioi a, u ^ 2 * ((1 / Real.sqrt (2 * Real.pi * σ ^ 2)) * Real.exp (-(u ^ 2 / (2 * σ ^ 2))))
        let prob_out := ∫ u in Set.Ioi a, (1 / Real.sqrt (2 * Real.pi * σ ^ 2)) * Real.exp (-(u ^ 2 / (2 * σ ^ 2)))
        (1 / 4 : ℝ) * (prob_in * (P.trace / N) +
          u2_in * (dotProduct w w / v1 ^ 2 + blochNormSq s / (1 - blochNormSq s))) +
        (1 / 2 : ℝ) * a * prob_out = approxExpectedIF s F_inv N) ∧
      Filter.Tendsto
        (fun N : ℝ => N * (approxExpectedIF s F_inv N -
          (1 / 4 : ℝ) * (F_inv.trace + dotProduct s (F_inv.mulVec s) / (1 - blochNormSq s)) * (1 / N)))
        Filter.atTop (nhds 0)) ∧
    (blochNorm s = 1 →
      ∀ N : ℝ, 0 < N →
        let σ := Real.sqrt (v1 / N)
        (1 / 2 : ℝ) * ∫ u in Set.Ioi (0 : ℝ), u *
            ((1 / Real.sqrt (2 * Real.pi * σ ^ 2)) * Real.exp (-(u ^ 2 / (2 * σ ^ 2)))) =
          approxExpectedIFPure s F_inv N) := by
  intro es w v1 P a
  have hnorm_pos : 0 < blochNorm s := Real.sqrt_pos.mpr (lt_of_le_of_ne (blochNormSq_nonneg s) (Ne.symm hs))
  have hes_norm : blochNormSq es = 1 := (approxMLE_unique_minimizer_eq23_24 hs hF_symm hF_pd hFinv).1
  have hes_ne : es ≠ 0 := fun h => by
    have : blochNormSq es = 0 := by simp [h, blochNormSq]
    linarith
  have hw_ne : w ≠ 0 := fun h => hes_ne <| by
    have := congrArg F.mulVec h
    rw [Matrix.mulVec_mulVec, hFinv, Matrix.one_mulVec, Matrix.mulVec_zero] at this
    exact this
  have hv1_pos : 0 < v1 := by
    have h1 := hF_pd w hw_ne
    rw [Matrix.mulVec_mulVec, hFinv, Matrix.one_mulVec, dotProduct_comm] at h1
    exact h1
  have htr_id : F_inv.trace - P.trace = dotProduct w w / v1 :=
    (schur_moore_penrose_eq32 hs hF_symm hF_pd hFinv).2.2.2.2.2.2.2.2.2
  have hsFs_id : dotProduct s (F_inv.mulVec s) = blochNormSq s * v1 := by
    have hs_eq : s = blochNorm s • es := by
      ext j; simp [es, blochDir, mul_inv_cancel_left₀ hnorm_pos.ne']
    conv_lhs => rw [hs_eq]
    rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
        ← sq, blochNorm_sq]
  have hgauss := erfc_and_gaussian_tail_moments
  refine ⟨?_, ?_⟩
  · intro hs_lt
    have ha_pos : 0 < a := by dsimp only [a]; linarith
    have h1ms_pos : 0 < 1 - blochNormSq s := by
      have : blochNorm s ^ 2 < 1 := by nlinarith [blochNorm s]
      rw [blochNorm_sq] at this; linarith
    have hNs_pos : 0 < nStar s F_inv := div_pos (mul_pos two_pos hv1_pos) (pow_pos ha_pos 2)
    refine ⟨?_, ?_⟩
    · intro N hN σ prob_in u2_in prob_out
      have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (div_pos hv1_pos hN)
      have hm := hgauss.2.2.2 σ hσ_pos a
      have hσ_sq : σ ^ 2 = v1 / N := Real.sq_sqrt (div_nonneg hv1_pos.le hN.le)
      have harg_sq : a ^ 2 / (2 * σ ^ 2) = N / nStar s F_inv := by
        rw [hσ_sq]; unfold nStar
        change a ^ 2 / (2 * (v1 / N)) = N / (2 * v1 / a ^ 2)
        field_simp [hv1_pos.ne', hN.ne', ha_pos.ne']
      have harg : a / (Real.sqrt 2 * σ) = Real.sqrt (N / nStar s F_inv) := by
        rw [← harg_sq]
        have hpos : 0 < Real.sqrt 2 * σ := mul_pos (Real.sqrt_pos.mpr two_pos) hσ_pos
        rw [show a ^ 2 / (2 * σ ^ 2) = (a / (Real.sqrt 2 * σ)) ^ 2 by
              rw [div_pow, mul_pow, Real.sq_sqrt (x := 2) (by norm_num)],
            Real.sqrt_sq (div_pos ha_pos hpos).le]
      have hsqrt_v1 : Real.sqrt (2 * Real.pi * v1) = Real.sqrt (2 * Real.pi) * Real.sqrt v1 :=
        Real.sqrt_mul (by positivity) v1
      dsimp only [prob_in, u2_in, prob_out]
      rw [hm.1, hm.2.2, harg_sq, harg, hσ_sq]
      dsimp only [σ]
      have hP_tr : P.trace = F_inv.trace - dotProduct w w / v1 := by linarith [htr_id]
      change (1 / 4 : ℝ) * ((1 - (1 / 2 : ℝ) * erfc (Real.sqrt (N / nStar s F_inv))) * (P.trace / N) +
            (v1 / N - (Real.sqrt (v1 / N) * a / Real.sqrt (2 * Real.pi) * Real.exp (-(N / nStar s F_inv)) +
              v1 / N / 2 * erfc (Real.sqrt (N / nStar s F_inv)))) *
              (dotProduct w w / v1 ^ 2 + blochNormSq s / (1 - blochNormSq s))) +
          (1 / 2 : ℝ) * a * ((1 / 2 : ℝ) * erfc (Real.sqrt (N / nStar s F_inv))) =
        (1 / 4 : ℝ) * (F_inv.trace + dotProduct s (F_inv.mulVec s) / (1 - blochNormSq s)) * (1 / N) *
            (1 - (1 / 2 : ℝ) * erfc (Real.sqrt (N / nStar s F_inv))) -
          (1 / 4 : ℝ) * (a / Real.sqrt (2 * Real.pi * v1)) *
            (F_inv.trace - P.trace + dotProduct s (F_inv.mulVec s) / (1 - blochNormSq s)) *
            (Real.exp (-(N / nStar s F_inv)) / Real.sqrt N) +
          (1 / 4 : ℝ) * a * erfc (Real.sqrt (N / nStar s F_inv))
      rw [hsFs_id, htr_id, hP_tr, Real.sqrt_div hv1_pos.le N, hsqrt_v1]
      have hne1 : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hne2 : Real.sqrt v1 ≠ 0 := (Real.sqrt_pos.mpr hv1_pos).ne'
      have hne3 : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hN).ne'
      have hsq_v1 : Real.sqrt v1 * Real.sqrt v1 = v1 := Real.mul_self_sqrt hv1_pos.le
      have hmid_eq : Real.sqrt v1 / Real.sqrt N * a / Real.sqrt (2 * Real.pi) *
            (dotProduct w w / v1 ^ 2 + blochNormSq s / (1 - blochNormSq s)) =
          a / (Real.sqrt (2 * Real.pi) * Real.sqrt v1) *
            (dotProduct w w / v1 + blochNormSq s * v1 / (1 - blochNormSq s)) * (1 / Real.sqrt N) := by
        field_simp [hv1_pos.ne', h1ms_pos.ne', hne1, hne2, hne3]
        rw [Real.sq_sqrt hv1_pos.le]
      -- Rearrange and substitute hmid_eq so no square roots remain!
      have hlhs : (1 / 4 : ℝ) * ((1 - (1 / 2 : ℝ) * erfc (Real.sqrt (N / nStar s F_inv))) *
            ((F_inv.trace - dotProduct w w / v1) / N) +
            (v1 / N - (Real.sqrt v1 / Real.sqrt N * a / Real.sqrt (2 * Real.pi) * Real.exp (-(N / nStar s F_inv)) +
              v1 / N / 2 * erfc (Real.sqrt (N / nStar s F_inv)))) *
              (dotProduct w w / v1 ^ 2 + blochNormSq s / (1 - blochNormSq s))) +
          (1 / 2 : ℝ) * a * ((1 / 2 : ℝ) * erfc (Real.sqrt (N / nStar s F_inv))) =
        (1 / 4 : ℝ) * ((1 - (1 / 2 : ℝ) * erfc (Real.sqrt (N / nStar s F_inv))) *
            ((F_inv.trace - dotProduct w w / v1) / N +
              (v1 / N) * (dotProduct w w / v1 ^ 2 + blochNormSq s / (1 - blochNormSq s)))) -
          (1 / 4 : ℝ) * (Real.sqrt v1 / Real.sqrt N * a / Real.sqrt (2 * Real.pi) *
            (dotProduct w w / v1 ^ 2 + blochNormSq s / (1 - blochNormSq s))) *
            Real.exp (-(N / nStar s F_inv)) +
          (1 / 4 : ℝ) * a * erfc (Real.sqrt (N / nStar s F_inv)) := by ring
      rw [hlhs, hmid_eq]
      field_simp [hv1_pos.ne', hN.ne', h1ms_pos.ne', hne1, hne2, hne3]
      ring
    · -- Exponential decay of N * (approxExpectedIF - CRB_IF) to 0 as N → ∞
      set Ns : ℝ := nStar s F_inv
      have hzero_exp : ∀ k : ℕ, Filter.Tendsto (fun N : ℝ => N ^ k * Real.exp (-(N / Ns))) Filter.atTop (nhds 0) := by
        intro k
        have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k
        have hdiv : Filter.Tendsto (fun N : ℝ => N / Ns) Filter.atTop Filter.atTop :=
          (Filter.Tendsto.const_mul_atTop (inv_pos.mpr hNs_pos) Filter.tendsto_id).congr fun N => by
            dsimp only [id_eq]; ring
        have hcomp := (h1.comp hdiv).const_mul (Ns ^ k)
        simp only [mul_zero] at hcomp
        refine hcomp.congr fun N => ?_
        dsimp only [Function.comp_def]; rw [div_pow]; field_simp [hNs_pos.ne']
      set A1 : ℝ := |(1 / 8 : ℝ) * (F_inv.trace + dotProduct s (F_inv.mulVec s) / (1 - blochNormSq s))| /
        Real.sqrt Real.pi
      set A2 : ℝ := |(1 / 4 : ℝ) * (a / Real.sqrt (2 * Real.pi * v1)) *
        (F_inv.trace - P.trace + dotProduct s (F_inv.mulVec s) / (1 - blochNormSq s))|
      set A3 : ℝ := (1 / 4 : ℝ) * a / Real.sqrt Real.pi
      set C : ℝ := A1 + A2 + A3
      have hdom : Filter.Tendsto (fun N : ℝ => C * (N * Real.exp (-(N / Ns)) + Real.exp (-(N / Ns))))
          Filter.atTop (nhds 0) := by
        have h0 := hzero_exp 0
        have h1 := hzero_exp 1
        simp only [pow_zero, one_mul, pow_one] at h0 h1
        simpa using (h1.add h0).const_mul C
      refine squeeze_zero_norm' ?_ hdom
      filter_upwards [Filter.eventually_ge_atTop (max Ns 1)] with N hN_ge
      have hN_Ns : Ns ≤ N := (le_max_left _ _).trans hN_ge
      have hN_1 : 1 ≤ N := (le_max_right _ _).trans hN_ge
      have hN_pos : 0 < N := by linarith
      have hsqrt_ge1 : 1 ≤ Real.sqrt (N / Ns) := by
        rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
        exact Real.sqrt_le_sqrt ((one_le_div hNs_pos).mpr hN_Ns)
      have herfc_le : erfc (Real.sqrt (N / Ns)) ≤ Real.exp (-(N / Ns)) / Real.sqrt Real.pi := by
        have hm := hgauss.2.2.1 (Real.sqrt (N / Ns)) (by linarith)
        rw [Real.sq_sqrt (div_nonneg hN_pos.le hNs_pos.le)] at hm
        calc erfc (Real.sqrt (N / Ns))
            ≤ Real.exp (-(N / Ns)) / (Real.sqrt Real.pi * Real.sqrt (N / Ns)) := hm
          _ ≤ Real.exp (-(N / Ns)) / Real.sqrt Real.pi := by
              rw [div_le_div_iff₀ (mul_pos (Real.sqrt_pos.mpr Real.pi_pos) (by linarith))
                (Real.sqrt_pos.mpr Real.pi_pos)]
              exact mul_le_mul_of_nonneg_left
                (le_mul_of_one_le_right (Real.sqrt_nonneg _) hsqrt_ge1) (Real.exp_pos _).le
      have hsqrtN_le : Real.sqrt N ≤ N := by
        have h1 : Real.sqrt N ≤ Real.sqrt (N ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        rwa [Real.sqrt_sq hN_pos.le] at h1
      have hdiff : N * (approxExpectedIF s F_inv N -
          (1 / 4 : ℝ) * (F_inv.trace + dotProduct s (F_inv.mulVec s) / (1 - blochNormSq s)) * (1 / N)) =
          -((1 / 8 : ℝ) * (F_inv.trace + dotProduct s (F_inv.mulVec s) / (1 - blochNormSq s))) *
            erfc (Real.sqrt (N / Ns)) -
          ((1 / 4 : ℝ) * (a / Real.sqrt (2 * Real.pi * v1)) *
            (F_inv.trace - P.trace + dotProduct s (F_inv.mulVec s) / (1 - blochNormSq s))) *
            (Real.sqrt N * Real.exp (-(N / Ns))) +
          ((1 / 4 : ℝ) * a) * (N * erfc (Real.sqrt (N / Ns))) := by
        unfold approxExpectedIF
        dsimp only
        have hN_div_sqrt : N * (Real.exp (-(N / Ns)) / Real.sqrt N) = Real.sqrt N * Real.exp (-(N / Ns)) := by
          have h1 : N / Real.sqrt N = Real.sqrt N := by
            rw [div_eq_iff (Real.sqrt_pos.mpr hN_pos).ne', Real.mul_self_sqrt hN_pos.le]
          calc N * (Real.exp (-(N / Ns)) / Real.sqrt N)
              = (N / Real.sqrt N) * Real.exp (-(N / Ns)) := by ring
            _ = Real.sqrt N * Real.exp (-(N / Ns)) := by rw [h1]
        have hN_inv : N * (1 / N) = 1 := mul_one_div_cancel hN_pos.ne'
        set T1 := F_inv.trace + dotProduct s (F_inv.mulVec s) / (1 - blochNormSq s)
        set T2 := (1 / 4 : ℝ) * (a / Real.sqrt (2 * Real.pi * v1)) *
          (F_inv.trace - P.trace + dotProduct s (F_inv.mulVec s) / (1 - blochNormSq s))
        calc N * ((1 / 4 : ℝ) * T1 * (1 / N) * (1 - (1 / 2 : ℝ) * erfc (Real.sqrt (N / Ns))) -
              T2 * (Real.exp (-(N / Ns)) / Real.sqrt N) + (1 / 4 : ℝ) * a * erfc (Real.sqrt (N / Ns)) -
              (1 / 4 : ℝ) * T1 * (1 / N))
            = -((1 / 8 : ℝ) * T1) * (N * (1 / N)) * erfc (Real.sqrt (N / Ns)) -
              T2 * (N * (Real.exp (-(N / Ns)) / Real.sqrt N)) +
              ((1 / 4 : ℝ) * a) * (N * erfc (Real.sqrt (N / Ns))) := by ring
          _ = -((1 / 8 : ℝ) * T1) * erfc (Real.sqrt (N / Ns)) -
              T2 * (Real.sqrt N * Real.exp (-(N / Ns))) +
              ((1 / 4 : ℝ) * a) * (N * erfc (Real.sqrt (N / Ns))) := by rw [hN_inv, mul_one, hN_div_sqrt]
      rw [Real.norm_eq_abs, hdiff]
      have htri : |-((1 / 8 : ℝ) * (F_inv.trace + dotProduct s (F_inv.mulVec s) / (1 - blochNormSq s))) *
            erfc (Real.sqrt (N / Ns)) -
          ((1 / 4 : ℝ) * (a / Real.sqrt (2 * Real.pi * v1)) *
            (F_inv.trace - P.trace + dotProduct s (F_inv.mulVec s) / (1 - blochNormSq s))) *
            (Real.sqrt N * Real.exp (-(N / Ns))) +
          ((1 / 4 : ℝ) * a) * (N * erfc (Real.sqrt (N / Ns)))| ≤
          |-((1 / 8 : ℝ) * (F_inv.trace + dotProduct s (F_inv.mulVec s) / (1 - blochNormSq s))) *
            erfc (Real.sqrt (N / Ns))| +
          |((1 / 4 : ℝ) * (a / Real.sqrt (2 * Real.pi * v1)) *
            (F_inv.trace - P.trace + dotProduct s (F_inv.mulVec s) / (1 - blochNormSq s))) *
            (Real.sqrt N * Real.exp (-(N / Ns)))| +
          |((1 / 4 : ℝ) * a) * (N * erfc (Real.sqrt (N / Ns)))| :=
        (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      have habs1 : |-((1 / 8 : ℝ) * (F_inv.trace + dotProduct s (F_inv.mulVec s) / (1 - blochNormSq s))) *
            erfc (Real.sqrt (N / Ns))| ≤ A1 * Real.exp (-(N / Ns)) := by
        rw [abs_mul, abs_neg, abs_of_pos (hgauss.2.1 _)]
        dsimp only [A1]
        calc |(1 / 8 : ℝ) * (F_inv.trace + dotProduct s (F_inv.mulVec s) / (1 - blochNormSq s))| *
              erfc (Real.sqrt (N / Ns))
            ≤ |(1 / 8 : ℝ) * (F_inv.trace + dotProduct s (F_inv.mulVec s) / (1 - blochNormSq s))| *
              (Real.exp (-(N / Ns)) / Real.sqrt Real.pi) :=
              mul_le_mul_of_nonneg_left herfc_le (abs_nonneg _)
          _ = |(1 / 8 : ℝ) * (F_inv.trace + dotProduct s (F_inv.mulVec s) / (1 - blochNormSq s))| /
              Real.sqrt Real.pi * Real.exp (-(N / Ns)) := by ring
      have habs2 : |((1 / 4 : ℝ) * (a / Real.sqrt (2 * Real.pi * v1)) *
            (F_inv.trace - P.trace + dotProduct s (F_inv.mulVec s) / (1 - blochNormSq s))) *
            (Real.sqrt N * Real.exp (-(N / Ns)))| ≤ A2 * (N * Real.exp (-(N / Ns))) := by
        rw [abs_mul, abs_of_pos (mul_pos (Real.sqrt_pos.mpr hN_pos) (Real.exp_pos _))]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsqrtN_le (Real.exp_pos _).le) (abs_nonneg _)
      have habs3 : |((1 / 4 : ℝ) * a) * (N * erfc (Real.sqrt (N / Ns)))| ≤ A3 * (N * Real.exp (-(N / Ns))) := by
        rw [abs_of_pos (mul_pos (by positivity) (mul_pos hN_pos (hgauss.2.1 _)))]
        dsimp only [A3]
        calc (1 / 4 : ℝ) * a * (N * erfc (Real.sqrt (N / Ns)))
            ≤ (1 / 4 : ℝ) * a * (N * (Real.exp (-(N / Ns)) / Real.sqrt Real.pi)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left herfc_le hN_pos.le) (by positivity)
          _ = (1 / 4 : ℝ) * a / Real.sqrt Real.pi * (N * Real.exp (-(N / Ns))) := by ring
      have hA1_nn : 0 ≤ A1 := div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
      have hA2_nn : 0 ≤ A2 := abs_nonneg _
      have hA3_nn : 0 ≤ A3 := by positivity
      have hA1_extra : 0 ≤ A1 * (N * Real.exp (-(N / Ns))) := mul_nonneg hA1_nn (by positivity)
      have hA2_extra : 0 ≤ A2 * Real.exp (-(N / Ns)) := mul_nonneg hA2_nn (Real.exp_pos _).le
      have hA3_extra : 0 ≤ A3 * Real.exp (-(N / Ns)) := mul_nonneg hA3_nn (Real.exp_pos _).le
      dsimp only [C]
      linarith
  · intro _hs_pure N hN σ
    have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (div_pos hv1_pos hN)
    rw [(hgauss.2.2.2 σ hσ_pos 0).2.1]
    simp only [zero_pow two_ne_zero, zero_div, neg_zero, Real.exp_zero, mul_one]
    unfold approxExpectedIFPure
    dsimp only [σ]
    rw [Real.sqrt_div hv1_pos.le N, Real.sqrt_div hv1_pos.le (2 * Real.pi)]
    ring

/-! ### Part 5: XYZ Projective POVM, Explicit `N^*`, Table I & CRB Formulas (Eqs. 34–38) -/

/-- Outcome index `Fin 3 × Bool` for the 6-outcome XYZ projective POVM (Eq. 34). -/
public noncomputable def xyzV : Fin 3 × Bool → ℝ := fun _ => 1 / 6

/-- Bloch vector `w_{α, ±} = ±(1/6) e_α` of the XYZ projective POVM (Eq. 34). -/
public noncomputable def xyzW : Fin 3 × Bool → Fin 3 → ℝ := fun ⟨α, b⟩ j =>
  if j = α then (if b then (1 / 6 : ℝ) else -(1 / 6 : ℝ)) else 0

/-- Explicit XYZ Fisher matrix `F_s = (1/3) diag(1/(1-s₁²), 1/(1-s₂²), 1/(1-s₃²))` (Eq. 35). -/
public noncomputable def xyzFisher (s : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal fun j => (1 / 3 : ℝ) * (1 / (1 - s j ^ 2))

/-- Explicit inverse XYZ Fisher matrix `F_s⁻¹ = 3 diag(1-s₁², 1-s₂², 1-s₃²)` (Eq. 35). -/
public noncomputable def xyzFisherInv (s : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal fun j => 3 * (1 - s j ^ 2)

/-- **Sec. IV (Eqs. 34–38 & Table I — XYZ Projective Tomography)**:
For any Bloch vector `s` with `|s_j| < 1` (`j = 0, 1, 2`):
1. **Eq. (34)–(35)**: `affineFisher xyzV xyzW s = xyzFisher s` and `xyzFisher s * xyzFisherInv s = 1`;
2. **Eq. (36)**: for `0 < ‖s‖ < 1`,
   `nStar s (xyzFisherInv s) = 6 * ((1 + ‖s‖) / (1 - ‖s‖) + 2 * ((s 0 * s 1)² + (s 1 * s 2)² + (s 2 * s 0)²) / (‖s‖² * (1 - ‖s‖)²))`;
3. **Axis-aligned vs off-axis scaling & Table I**:
   - Along an axis `s = ![r, 0, 0]` (`0 < r < 1`): `N^* = 6 * (1 + r) / (1 - r)` (`(1 - r) * N^* → 12`),
     giving `N^*(0.9) = 114` and `N^*(0.99) = 1194` (Table I panels EIF-1, EIF-3);
   - Off-axis `s = ![r / 2, r / 2, r / √2]` (`(r, π/4, π/4)`):
     `N^* = 6 * ((1 + r) / (1 - r) + (5 / 8) * r² / (1 - r)²)` (`(1 - r)² * N^* → 15/4`),
     giving `N^*(0.9) = 1671 / 4 = 417.75` (`⌊N^*⌋ = 417`) and
     `N^*(0.99) = 151791 / 4 = 37947.75` (`⌊N^*⌋ = 37947`) (Table I panels EIF-2, EHS-1, EIF-4);
4. **Eq. (37)**: `(1/N) tr(H_s^{HS} F_s⁻¹) = (3/4) (3 - ‖s‖²) / N`;
5. **Eq. (38)**: for `‖s‖ < 1`,
   `(1/N) tr(H_s^{IF} F_s⁻¹) = (3/4) (3 + 2 * ((s 0 * s 1)² + (s 1 * s 2)² + (s 2 * s 0)²) / (1 - ‖s‖²)) / N`. -/
public theorem xyz_fisher_nStar_tableI_and_crb_eq34_38 :
    (∀ s : Fin 3 → ℝ, (∀ j : Fin 3, 1 - s j ^ 2 ≠ 0) →
      affineFisher xyzV xyzW s = xyzFisher s ∧
      xyzFisher s * xyzFisherInv s = 1) ∧
    (∀ s : Fin 3 → ℝ, blochNormSq s ≠ 0 → blochNorm s < 1 →
      nStar s (xyzFisherInv s) =
        6 * ((1 + blochNorm s) / (1 - blochNorm s) +
          2 * ((s 0 * s 1) ^ 2 + (s 1 * s 2) ^ 2 + (s 2 * s 0) ^ 2) /
            (blochNormSq s * (1 - blochNorm s) ^ 2))) ∧
    (∀ r : ℝ, 0 < r → r < 1 →
      nStar ![r, 0, 0] (xyzFisherInv ![r, 0, 0]) = 6 * ((1 + r) / (1 - r)) ∧
      nStar ![r / 2, r / 2, r / Real.sqrt 2] (xyzFisherInv ![r / 2, r / 2, r / Real.sqrt 2]) =
        6 * ((1 + r) / (1 - r) + (5 / 8 : ℝ) * r ^ 2 / (1 - r) ^ 2)) ∧
    (nStar ![9 / 10, 0, 0] (xyzFisherInv ![9 / 10, 0, 0]) = 114 ∧
     nStar ![99 / 100, 0, 0] (xyzFisherInv ![99 / 100, 0, 0]) = 1194 ∧
     nStar ![(9 / 10 : ℝ) / 2, (9 / 10 : ℝ) / 2, (9 / 10 : ℝ) / Real.sqrt 2]
       (xyzFisherInv ![(9 / 10 : ℝ) / 2, (9 / 10 : ℝ) / 2, (9 / 10 : ℝ) / Real.sqrt 2]) = 1671 / 4 ∧
     nStar ![(99 / 100 : ℝ) / 2, (99 / 100 : ℝ) / 2, (99 / 100 : ℝ) / Real.sqrt 2]
       (xyzFisherInv ![(99 / 100 : ℝ) / 2, (99 / 100 : ℝ) / 2, (99 / 100 : ℝ) / Real.sqrt 2]) = 151791 / 4) ∧
    (∀ s : Fin 3 → ℝ, ∀ N : ℝ,
      (hsHessian * xyzFisherInv s).trace / N = (3 / 4 : ℝ) * (3 - blochNormSq s) * (1 / N)) ∧
    (∀ s : Fin 3 → ℝ, blochNormSq s ≠ 1 → ∀ N : ℝ,
      (ifHessian s * xyzFisherInv s).trace / N =
        (3 / 4 : ℝ) * (3 + 2 * ((s 0 * s 1) ^ 2 + (s 1 * s 2) ^ 2 + (s 2 * s 0) ^ 2) /
          (1 - blochNormSq s)) * (1 / N)) := by
  have hxyz_eq35 : ∀ s : Fin 3 → ℝ, (∀ j : Fin 3, 1 - s j ^ 2 ≠ 0) →
      affineFisher xyzV xyzW s = xyzFisher s ∧ xyzFisher s * xyzFisherInv s = 1 := by
    intro s hsj
    refine ⟨?_, ?_⟩
    · ext i j
      simp only [affineFisher, xyzV, xyzW, xyzFisher, blochDot, Matrix.sum_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, Matrix.diagonal_apply, smul_eq_mul, Fintype.sum_prod_type,
        Fin.sum_univ_three, Fintype.sum_bool]
      have h0 : 1 - s 0 ^ 2 ≠ 0 := hsj 0
      have h1 : 1 - s 1 ^ 2 ≠ 0 := hsj 1
      have h2 : 1 - s 2 ^ 2 ≠ 0 := hsj 2
      have h1d : ∀ x : ℝ, 1 - x ^ 2 ≠ 0 →
          1 / (1 / 6 + 1 / 6 * x) * (1 / 6 * (1 / 6)) +
          1 / (1 / 6 + -(1 / 6) * x) * (-(1 / 6) * -(1 / 6)) =
          1 / 3 * (1 / (1 - x ^ 2)) := by
        intro x hx
        have hp : (1 / 6 : ℝ) + 1 / 6 * x = (1 + x) / 6 := by ring
        have hm : (1 / 6 : ℝ) + -(1 / 6) * x = (1 - x) / 6 := by ring
        have hxp : 1 + x ≠ 0 := fun h => hx (by nlinarith)
        have hxm : 1 - x ≠ 0 := fun h => hx (by nlinarith)
        rw [hp, hm]
        field_simp [hx, hxp, hxm]
        ring
      fin_cases i <;> fin_cases j
      · simpa +decide [Fin.isValue] using h1d (s 0) h0
      · simp +decide [Fin.isValue]
      · simp +decide [Fin.isValue]
      · simp +decide [Fin.isValue]
      · simpa +decide [Fin.isValue] using h1d (s 1) h1
      · simp +decide [Fin.isValue]
      · simp +decide [Fin.isValue]
      · simp +decide [Fin.isValue]
      · simpa +decide [Fin.isValue] using h1d (s 2) h2
    · rw [xyzFisher, xyzFisherInv, Matrix.diagonal_mul_diagonal]
      ext i j
      simp only [Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs with h
      · subst h; have hi := hsj i; field_simp [hi]
      · rfl
  have hxyz_nStar : ∀ s : Fin 3 → ℝ, blochNormSq s ≠ 0 → blochNorm s < 1 →
      nStar s (xyzFisherInv s) =
        6 * ((1 + blochNorm s) / (1 - blochNorm s) +
          2 * ((s 0 * s 1) ^ 2 + (s 1 * s 2) ^ 2 + (s 2 * s 0) ^ 2) /
            (blochNormSq s * (1 - blochNorm s) ^ 2)) := by
    intro s hs0 hslt
    have h1mr : 1 - blochNorm s ≠ 0 := by linarith
    have hsq : blochNorm s ^ 2 = blochNormSq s := blochNorm_sq s
    have hnsq_def : blochNormSq s = s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2 := by
      simp [blochNormSq, Fin.sum_univ_three]
    have hdot : dotProduct (blochDir s) ((xyzFisherInv s).mulVec (blochDir s)) =
        3 * (1 - blochNormSq s + 2 * ((s 0 * s 1) ^ 2 + (s 1 * s 2) ^ 2 + (s 2 * s 0) ^ 2) / blochNormSq s) := by
      simp only [blochDir, xyzFisherInv, dotProduct, Matrix.mulVec_diagonal, Pi.smul_apply,
        smul_eq_mul, Fin.sum_univ_three]
      have hnorm_ne : blochNorm s ≠ 0 := by
        intro h; have := blochNorm_sq s; rw [h, zero_pow two_ne_zero] at this; exact hs0 this.symm
      field_simp [hnorm_ne, hs0]
      rw [hsq, hnsq_def]
      ring
    unfold nStar
    rw [hdot]
    field_simp [h1mr, hs0]
    rw [← hsq]
    ring
  have hscale : ∀ r : ℝ, 0 < r → r < 1 →
      nStar ![r, 0, 0] (xyzFisherInv ![r, 0, 0]) = 6 * ((1 + r) / (1 - r)) ∧
      nStar ![r / 2, r / 2, r / Real.sqrt 2] (xyzFisherInv ![r / 2, r / 2, r / Real.sqrt 2]) =
        6 * ((1 + r) / (1 - r) + (5 / 8 : ℝ) * r ^ 2 / (1 - r) ^ 2) := by
    intro r hr0 hr1
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    refine ⟨?_, ?_⟩
    · have hnsq : blochNormSq ![r, 0, 0] = r ^ 2 := by
        simp [blochNormSq, Fin.sum_univ_three]
      have hn : blochNorm ![r, 0, 0] = r := by
        unfold blochNorm; rw [hnsq, Real.sqrt_sq hr0.le]
      rw [hxyz_nStar ![r, 0, 0] (by rw [hnsq]; positivity) (by rw [hn]; exact hr1), hn, hnsq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, mul_zero, zero_mul, zero_pow two_ne_zero, add_zero, zero_div, add_zero]
    · set s := ![r / 2, r / 2, r / Real.sqrt 2]
      have hnsq : blochNormSq s = r ^ 2 := by
        simp only [s, blochNormSq, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, div_pow, hsq2]
        ring
      have hn : blochNorm s = r := by
        unfold blochNorm; rw [hnsq, Real.sqrt_sq hr0.le]
      rw [hxyz_nStar s (by rw [hnsq]; positivity) (by rw [hn]; exact hr1), hn, hnsq]
      simp only [s, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      have hcross' : (r / 2 * (r / 2)) ^ 2 + (r / 2 * (r / Real.sqrt 2)) ^ 2 +
          (r / Real.sqrt 2 * (r / 2)) ^ 2 = (5 / 16 : ℝ) * r ^ 4 := by
        rw [mul_pow, mul_pow, mul_pow, div_pow, div_pow, hsq2]; ring
      rw [hcross']
      field_simp [hr0.ne', (by linarith : 1 - r ≠ 0)]
      ring
  refine ⟨hxyz_eq35, hxyz_nStar, hscale, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [(hscale (9 / 10) (by norm_num) (by norm_num)).1]; norm_num
    · rw [(hscale (99 / 100) (by norm_num) (by norm_num)).1]; norm_num
    · rw [(hscale (9 / 10) (by norm_num) (by norm_num)).2]; norm_num
    · rw [(hscale (99 / 100) (by norm_num) (by norm_num)).2]; norm_num
  · intro s N
    simp only [hsHessian, xyzFisherInv, blochNormSq, Matrix.trace, Matrix.diag_apply,
      Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul,
      Fin.sum_univ_three, ↓reduceIte]
    ring
  · intro s hs1 N
    have h1ms : 1 - blochNormSq s ≠ 0 := sub_ne_zero.mpr hs1.symm
    simp only [ifHessian, xyzFisherInv, blochNormSq, Matrix.trace, Matrix.diag_apply,
      Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.mul_diagonal, Matrix.smul_apply,
      Matrix.add_apply, Matrix.diagonal_apply, Matrix.vecMulVec_apply, smul_eq_mul,
      Fin.sum_univ_three, ↓reduceIte]
    simp only [blochNormSq, Fin.sum_univ_three] at h1ms ⊢
    field_simp [h1ms]
    ring

/-! ### Part 6: Confirmed Errata `e001`–`e002` -/

/-- **Confirmed Erratum `e001` (Sec. III.C, Eq. 25, p. 4)**:
The third term of Eq. (25) prints `+(1/8)(1 - ‖s‖²) (e_s · F_s⁻² e_s / (e_s · F_s⁻¹ e_s)²) erfc(√(N/N^*))`,
with `(1 - ‖s‖²)` in place of the true Gaussian-integral factor `(1 - ‖s‖)²` (verified directly by
PDF bounding-box coordinates showing superscript `2` inside the closing parenthesis).
1. For every `0 < ‖s‖ < 1`, symmetric PD `F`, and `N > 0`, the printed third term strictly exceeds
   the true third term by factor `(1 + ‖s‖) / (1 - ‖s‖) > 1`;
2. At `s = ![9/10, 0, 0]`, `F = I₃`, `N = 200` (where `N = N^*`), the printed Eq. (25) formula
   evaluates strictly ABOVE the unconstrained Cramér–Rao bound `(1/4N) tr(F⁻¹) = 3/800`, violating
   the non-expansiveness of the LBA projection `s̃^{ml}`. -/
public theorem erratum_e001_eq25_third_term :
    let printedEq25 : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ → ℝ → ℝ := fun s F_inv N =>
      let es := blochDir s
      let w := F_inv.mulVec es
      let v1 := dotProduct es w
      let v2 := dotProduct w w
      let a := 1 - blochNorm s
      let Ns := nStar s F_inv
      (1 / (4 * N)) * (F_inv.trace - (1 / 2 : ℝ) * (v2 / v1) * erfc (Real.sqrt (N / Ns))) -
        (1 / 4 : ℝ) * (a / Real.sqrt (2 * Real.pi * v1)) * (v2 / v1) * (Real.exp (-(N / Ns)) / Real.sqrt N) +
        (1 / 8 : ℝ) * (1 - blochNormSq s) * (v2 / v1 ^ 2) * erfc (Real.sqrt (N / Ns))
    (∀ s : Fin 3 → ℝ, 0 < blochNorm s → blochNorm s < 1 →
      ∀ (F F_inv : Matrix (Fin 3) (Fin 3) ℝ), F.IsSymm →
        (∀ u, u ≠ 0 → 0 < dotProduct u (F.mulVec u)) → F * F_inv = 1 →
        ∀ N : ℝ, 0 < N →
          approxExpectedHS s F_inv N < printedEq25 s F_inv N) ∧
    ((1 / (4 * 200 : ℝ)) * (1 : Matrix (Fin 3) (Fin 3) ℝ).trace <
      printedEq25 ![9 / 10, 0, 0] (1 : Matrix (Fin 3) (Fin 3) ℝ) 200) := by
  intro printedEq25
  have hgauss := erfc_and_gaussian_tail_moments
  refine ⟨?_, ?_⟩
  · intro s hs0 hs1 F F_inv hF_symm hF_pd hFinv N hN
    have hs_ne : blochNormSq s ≠ 0 := by
      rw [← blochNorm_sq]; positivity
    have hes_norm := (approxMLE_unique_minimizer_eq23_24 hs_ne hF_symm hF_pd hFinv).1
    have hes_ne : blochDir s ≠ 0 := fun h => by
      have : blochNormSq (blochDir s) = 0 := by simp [h, blochNormSq]
      linarith
    have hw_ne : F_inv.mulVec (blochDir s) ≠ 0 := fun h => hes_ne <| by
      have := congrArg F.mulVec h
      rw [Matrix.mulVec_mulVec, hFinv, Matrix.one_mulVec, Matrix.mulVec_zero] at this; exact this
    have hv1_pos : 0 < dotProduct (blochDir s) (F_inv.mulVec (blochDir s)) := by
      have h1 := hF_pd (F_inv.mulVec (blochDir s)) hw_ne
      rw [Matrix.mulVec_mulVec, hFinv, Matrix.one_mulVec, dotProduct_comm] at h1; exact h1
    have hv2_pos : 0 < dotProduct (F_inv.mulVec (blochDir s)) (F_inv.mulVec (blochDir s)) := by
      have hnn : 0 ≤ dotProduct (F_inv.mulVec (blochDir s)) (F_inv.mulVec (blochDir s)) :=
        Finset.sum_nonneg fun i _ => mul_self_nonneg _
      refine lt_of_le_of_ne hnn fun h0 => hw_ne ?_
      ext i
      have hsum : ∑ j : Fin 3, (F_inv.mulVec (blochDir s) j) ^ 2 = 0 := by
        simpa [dotProduct, sq] using h0.symm
      exact eq_zero_of_pow_eq_zero (le_antisymm (by
        have := Finset.single_le_sum (fun j _ => sq_nonneg (F_inv.mulVec (blochDir s) j)) (Finset.mem_univ i)
        linarith) (sq_nonneg _))
    have hdiff_fac : (1 - blochNorm s) ^ 2 < 1 - blochNormSq s := by
      rw [← blochNorm_sq]; nlinarith
    dsimp only [approxExpectedHS, printedEq25]
    have hpos_rest : 0 < (1 / 8 : ℝ) *
        (dotProduct (F_inv.mulVec (blochDir s)) (F_inv.mulVec (blochDir s)) /
          dotProduct (blochDir s) (F_inv.mulVec (blochDir s)) ^ 2) *
        erfc (Real.sqrt (N / nStar s F_inv)) :=
      mul_pos (mul_pos (by norm_num) (div_pos hv2_pos (pow_pos hv1_pos 2))) (hgauss.2.1 _)
    nlinarith
  · -- Concrete counterexample: s = ![9/10, 0, 0], F_inv = I₃, N = 200 (= N*)
    set s0 : Fin 3 → ℝ := ![9 / 10, 0, 0]
    have hnsq : blochNormSq s0 = 81 / 100 := by
      simp [s0, blochNormSq, Fin.sum_univ_three]; norm_num
    have hn : blochNorm s0 = 9 / 10 := by
      unfold blochNorm; rw [hnsq, show (81 / 100 : ℝ) = (9 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hes : blochDir s0 = ![1, 0, 0] := by
      ext j; fin_cases j <;> simp [blochDir, s0, hn]
    have hv1 : dotProduct (blochDir s0) ((1 : Matrix (Fin 3) (Fin 3) ℝ).mulVec (blochDir s0)) = 1 := by
      rw [Matrix.one_mulVec, hes]; simp [dotProduct, Fin.sum_univ_three]
    have hNs : nStar s0 (1 : Matrix (Fin 3) (Fin 3) ℝ) = 200 := by
      unfold nStar; rw [hv1, hn]; norm_num
    have herfc1_low : (2 / Real.sqrt Real.pi) * Real.exp (-4) ≤ erfc 1 := by
      unfold erfc
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hint : IntegrableOn (fun t : ℝ => Real.exp (-(t ^ 2))) (Set.Ioi (1 : ℝ)) volume := by
        have h : Integrable (fun t : ℝ => Real.exp (-(t ^ 2))) volume := by
          simpa [neg_one_mul] using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
        exact h.integrableOn
      have hsub_ioc : Set.Ioc (1 : ℝ) 2 ⊆ Set.Ioi (1 : ℝ) := fun t ht => ht.1
      have h1 : ∫ _ in Set.Ioc (1 : ℝ) 2, Real.exp (-4) ≤ ∫ t in Set.Ioc (1 : ℝ) 2, Real.exp (-(t ^ 2)) :=
        setIntegral_mono_on (continuousOn_const.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
          (hint.mono_set hsub_ioc) measurableSet_Ioc fun t ht =>
          Real.exp_le_exp.mpr (by nlinarith [ht.1, ht.2])
      have h2 : ∫ t in Set.Ioc (1 : ℝ) 2, Real.exp (-(t ^ 2)) ≤ ∫ t in Set.Ioi (1 : ℝ), Real.exp (-(t ^ 2)) :=
        setIntegral_mono_set hint (Filter.Eventually.of_forall fun t => (Real.exp_pos _).le)
          (Filter.Eventually.of_forall hsub_ioc)
      have hconst : ∫ _ in Set.Ioc (1 : ℝ) 2, Real.exp (-4) = Real.exp (-4) := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
            ENNReal.toReal_ofReal (by norm_num)]; norm_num
      linarith
    have hexp3_lt : Real.exp 3 < 36 := by
      have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [h3]
      calc Real.exp 1 ^ 3 < 3 ^ 3 := pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)
        _ < 36 := by norm_num
    have hkey : Real.exp (-1) < 36 * Real.exp (-4) := by
      have hmul : Real.exp (-1) = Real.exp 3 * Real.exp (-4) := by rw [← Real.exp_add]; norm_num
      rw [hmul]; exact mul_lt_mul_of_pos_right hexp3_lt (Real.exp_pos _)
    dsimp only [printedEq25]
    have hv1' : dotProduct (blochDir s0) (blochDir s0) = 1 := by simpa [Matrix.one_mulVec] using hv1
    rw [Matrix.one_mulVec, hv1', hn, hnsq, hNs]
    have hsqrt200 : Real.sqrt (2 * Real.pi * 1) * Real.sqrt 200 = 20 * Real.sqrt Real.pi := by
      rw [mul_one, ← Real.sqrt_mul (by positivity),
          show 2 * Real.pi * 200 = (20 : ℝ) ^ 2 * Real.pi by ring,
          Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have hdiv_sqrt : (1 / Real.sqrt (2 * Real.pi * 1)) * (Real.exp (-(200 / 200 : ℝ)) / Real.sqrt 200) =
        Real.exp (-1) / (20 * Real.sqrt Real.pi) := by
      rw [show -(200 / 200 : ℝ) = -1 by norm_num]
      calc (1 / Real.sqrt (2 * Real.pi * 1)) * (Real.exp (-1) / Real.sqrt 200)
          = Real.exp (-1) / (Real.sqrt (2 * Real.pi * 1) * Real.sqrt 200) := by ring
        _ = Real.exp (-1) / (20 * Real.sqrt Real.pi) := by rw [hsqrt200]
    have h200 : (200 / 200 : ℝ) = 1 := by norm_num
    rw [h200, Real.sqrt_one]
    have hsimp : (1 / (4 * 200 : ℝ)) * ((1 : Matrix (Fin 3) (Fin 3) ℝ).trace - (1 / 2 : ℝ) * (1 / 1) * erfc 1) -
        (1 / 4 : ℝ) * ((1 - 9 / 10 : ℝ) / Real.sqrt (2 * Real.pi * 1)) * (1 / 1) * (Real.exp (-1) / Real.sqrt 200) +
        (1 / 8 : ℝ) * (1 - 81 / 100 : ℝ) * (1 / 1 ^ 2) * erfc 1 -
        (1 / (4 * 200 : ℝ)) * (1 : Matrix (Fin 3) (Fin 3) ℝ).trace =
        (37 / 1600 : ℝ) * erfc 1 - Real.exp (-1) / (800 * Real.sqrt Real.pi) := by
      have hterm : (1 / 4 : ℝ) * ((1 - 9 / 10 : ℝ) / Real.sqrt (2 * Real.pi * 1)) * (1 / 1) *
          (Real.exp (-1) / Real.sqrt 200) = Real.exp (-1) / (800 * Real.sqrt Real.pi) := by
        have h1 : (1 / 4 : ℝ) * ((1 - 9 / 10 : ℝ) / Real.sqrt (2 * Real.pi * 1)) * (1 / 1) *
            (Real.exp (-1) / Real.sqrt 200) =
            (1 / 40 : ℝ) * ((1 / Real.sqrt (2 * Real.pi * 1)) * (Real.exp (-(200 / 200 : ℝ)) / Real.sqrt 200)) := by
          rw [h200]; ring
        rw [h1, hdiv_sqrt]; ring
      rw [hterm]; ring
    have hpos_gap : 0 < (37 / 1600 : ℝ) * erfc 1 - Real.exp (-1) / (800 * Real.sqrt Real.pi) := by
      have h1 : (37 / 1600 : ℝ) * ((2 / Real.sqrt Real.pi) * Real.exp (-4)) ≤ (37 / 1600 : ℝ) * erfc 1 :=
        mul_le_mul_of_nonneg_left herfc1_low (by norm_num)
      have h2 : (37 / 1600 : ℝ) * ((2 / Real.sqrt Real.pi) * Real.exp (-4)) =
          (37 * Real.exp (-4)) / (800 * Real.sqrt Real.pi) := by ring
      have h3 : Real.exp (-1) / (800 * Real.sqrt Real.pi) < (36 * Real.exp (-4)) / (800 * Real.sqrt Real.pi) :=
        div_lt_div_of_pos_right hkey (by positivity)
      have h4 : (36 * Real.exp (-4)) / (800 * Real.sqrt Real.pi) < (37 * Real.exp (-4)) / (800 * Real.sqrt Real.pi) :=
        div_lt_div_of_pos_right (by linarith [Real.exp_pos (-4)]) (by positivity)
      linarith
    linarith

/-- **Confirmed Erratum `e002` (Sec. IV.B, p. 8)**:
Page 8 states: *"For pure true states, the expected infidelity decreases as `O(√N)`"*, omitting the
reciprocal `1/` from Eq. (33) (`O(1/√N)`). While `√N → +∞` as `N → ∞`, the actual pure-state
expected infidelity `approxExpectedIFPure s F_inv N` of Eq. (33) converges to `0` as `N → ∞` and
satisfies `√N * approxExpectedIFPure s F_inv N = const > 0`. -/
public theorem erratum_e002_p8_pure_infidelity_scaling {s : Fin 3 → ℝ} (hs : blochNormSq s ≠ 0)
    {F F_inv : Matrix (Fin 3) (Fin 3) ℝ} (hF_symm : F.IsSymm)
    (hF_pd : ∀ u : Fin 3 → ℝ, u ≠ 0 → 0 < dotProduct u (F.mulVec u))
    (hFinv : F * F_inv = 1) :
    let c := (1 / 2 : ℝ) * Real.sqrt (dotProduct (blochDir s) (F_inv.mulVec (blochDir s)) / (2 * Real.pi))
    0 < c ∧
    Filter.Tendsto (fun N : ℝ => Real.sqrt N) Filter.atTop Filter.atTop ∧
    Filter.Tendsto (fun N : ℝ => approxExpectedIFPure s F_inv N) Filter.atTop (nhds 0) ∧
    (∀ N : ℝ, 0 < N → Real.sqrt N * approxExpectedIFPure s F_inv N = c) := by
  intro c
  have hes_norm := (approxMLE_unique_minimizer_eq23_24 hs hF_symm hF_pd hFinv).1
  have hes_ne : blochDir s ≠ 0 := fun h => by
    have : blochNormSq (blochDir s) = 0 := by simp [h, blochNormSq]
    linarith
  have hw_ne : F_inv.mulVec (blochDir s) ≠ 0 := fun h => hes_ne <| by
    have := congrArg F.mulVec h
    rw [Matrix.mulVec_mulVec, hFinv, Matrix.one_mulVec, Matrix.mulVec_zero] at this; exact this
  have hv1_pos : 0 < dotProduct (blochDir s) (F_inv.mulVec (blochDir s)) := by
    have h1 := hF_pd (F_inv.mulVec (blochDir s)) hw_ne
    rw [Matrix.mulVec_mulVec, hFinv, Matrix.one_mulVec, dotProduct_comm] at h1; exact h1
  have hc_pos : 0 < c := mul_pos (by norm_num) (Real.sqrt_pos.mpr (div_pos hv1_pos (by positivity)))
  have hsqrt_top : Filter.Tendsto Real.sqrt Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨max b 0 ^ 2, fun x hx => ?_⟩
    calc b ≤ max b 0 := le_max_left _ _
      _ = Real.sqrt (max b 0 ^ 2) := (Real.sqrt_sq (le_max_right _ _)).symm
      _ ≤ Real.sqrt x := Real.sqrt_le_sqrt hx
  have hlim0 : Filter.Tendsto (fun N : ℝ => approxExpectedIFPure s F_inv N) Filter.atTop (nhds 0) := by
    have hinv : Filter.Tendsto (fun N : ℝ => 1 / Real.sqrt N) Filter.atTop (nhds 0) := by
      simpa [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hsqrt_top
    simpa [approxExpectedIFPure, c] using hinv.const_mul c
  refine ⟨hc_pos, hsqrt_top, hlim0, fun N hN => ?_⟩
  unfold approxExpectedIFPure
  have hne : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hN).ne'
  dsimp only [c]
  field_simp [hne]

end QatlibQuantumMeasurement.Papers.Sugiyama12
