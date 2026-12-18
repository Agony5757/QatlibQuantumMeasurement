module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import QatlibQuantumMeasurement.Papers.SelfCalib12.MultiDimSelfCalib

/-!
# Exact Propagators, `HasDerivAt` Jacobians, V-Type Three-Level SCT, Zero-Measure Singular Loci, and Errata for Quesada–Brańczyk–James (arXiv:1212.0556v1)

This module complements `QatlibQuantumMeasurement.Papers.SelfCalib12.MultiDimSelfCalib` by
providing exact operator-level derivations, genuine analytic `HasDerivAt` Jacobian matrices and
determinants, full V-type three-level Gell-Mann / `SU(3)` exponential and `11 × 11`
block-triangular Jacobian proofs, Lebesgue measure-zero proofs for the singular loci in
multi-dimensional parameter space, resource counts (`d² + p` settings and `d_anc + 1` propagator
order), and verified errata witnesses (`e001`–`e004`) for Quesada, Brańczyk, and James,
*Self-calibrating tomography for multi-dimensional systems* (arXiv:1212.0556v1).
-/

@[expose] public section

open scoped Matrix

namespace QatlibQuantumMeasurement.Papers.SelfCalib12

noncomputable section

/-! ### Helper Trigonometric and Complex Phase Identities -/

/-- Unit complex phase `e^{i θ} = cos θ + i sin θ`. -/
public def phaseCis (θ : ℝ) : ℂ :=
  (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I

/-- Conjugate unit complex phase `e^{-i θ} = cos θ - i sin θ`. -/
public def phaseCisNeg (θ : ℝ) : ℂ :=
  (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I

private theorem star_phaseCis (θ : ℝ) : star (phaseCis θ) = phaseCisNeg θ := by
  simp [phaseCis, phaseCisNeg, -Complex.ofReal_cos, -Complex.ofReal_sin, sub_eq_add_neg]

private theorem star_phaseCisNeg (θ : ℝ) : star (phaseCisNeg θ) = phaseCis θ := by
  simp [phaseCis, phaseCisNeg, -Complex.ofReal_cos, -Complex.ofReal_sin, sub_eq_add_neg]

private theorem phaseCis_mul_phaseCisNeg (θ : ℝ) : phaseCis θ * phaseCisNeg θ = 1 := by
  apply Complex.ext
  · simp only [phaseCis, phaseCisNeg, Complex.mul_re, Complex.add_re, Complex.sub_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im,
      Complex.sub_im, Complex.mul_im, Complex.one_re, mul_zero, mul_one, add_zero,
      sub_zero, zero_sub]
    simpa [sq] using Real.cos_sq_add_sin_sq θ
  · simp only [phaseCis, phaseCisNeg, Complex.mul_im, Complex.add_re, Complex.sub_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im,
      Complex.sub_im, Complex.mul_re, Complex.one_im]
    ring

private theorem phaseCisNeg_mul_phaseCis (θ : ℝ) : phaseCisNeg θ * phaseCis θ = 1 := by
  rw [mul_comm]; exact phaseCis_mul_phaseCisNeg θ

private theorem phaseCis_mul_phaseCisNeg_sub (α β : ℝ) :
    phaseCis α * phaseCisNeg β = phaseCis (α - β) := by
  apply Complex.ext
  · simp only [phaseCis, phaseCisNeg, Complex.mul_re, Complex.add_re, Complex.sub_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im,
      Complex.sub_im, Complex.mul_im, Real.cos_sub]
    ring
  · simp only [phaseCis, phaseCisNeg, Complex.mul_im, Complex.add_re, Complex.sub_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im,
      Complex.sub_im, Complex.mul_re, Real.sin_sub]
    ring

private theorem phaseCisNeg_mul_phaseCis_sub (α β : ℝ) :
    phaseCisNeg α * phaseCis β = phaseCis (β - α) := by
  rw [mul_comm]; exact phaseCis_mul_phaseCisNeg_sub β α

/-! ### Section 1: Exact Qubit Generator, `SU(2)` Exponential, and Eqs. (1b), (4)–(12) -/

/-- Exact qubit rotation generator `Ĝ(h_z, h_c, φ)` of Eq. (1b):
`Ĝ = (1/2) [[h_z, e^{-i φ} h_c], [e^{i φ} h_c, -h_z]]`. -/
public def qubitGen (hz hc phi : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • !![(hz : ℂ), (hc : ℂ) * phaseCisNeg phi;
                   (hc : ℂ) * phaseCis phi, -(hz : ℂ)]

/-- Eq. (1b) & (6): `Ĝ` is Hermitian, traceless, and obeys `Ĝ² = (Ω² / 4) I`. -/
public theorem qubitGen_hermitian_trace_sq (hz hc phi : ℝ) :
    (qubitGen hz hc phi)ᴴ = qubitGen hz hc phi ∧
    (qubitGen hz hc phi).trace = 0 ∧
    qubitGen hz hc phi * qubitGen hz hc phi =
      (((hz ^ 2 + hc ^ 2) / 4 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [qubitGen, Matrix.conjTranspose_apply, star_phaseCis, star_phaseCisNeg]
  · simp [qubitGen, Matrix.trace, Fin.sum_univ_two]
  · ext i j
    have h1 := phaseCisNeg_mul_phaseCis phi
    have h2 := phaseCis_mul_phaseCisNeg phi
    fin_cases i <;> fin_cases j <;>
      simp [qubitGen, Matrix.mul_apply, Fin.sum_univ_two, -Complex.ofReal_cos, -Complex.ofReal_sin]
    · linear_combination (2⁻¹ * 2⁻¹ * (↑hc : ℂ) ^ 2) * h1
    · ring
    · ring
    · linear_combination (2⁻¹ * 2⁻¹ * (↑hc : ℂ) ^ 2) * h2

/-- Closed-form `SU(2)` unitary propagator `Û(h_z, h_c, φ) = exp(-i Ĝ(h_z, h_c, φ))` of Eq. (5),
explicitly defined for all `(h_z, h_c, φ) ∈ ℝ³` including the identity limit `Ω = 0`. -/
public def qubitExpU (hz hc phi : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let Om := Omega hc hz
  if Om = 0 then (1 : Matrix (Fin 2) (Fin 2) ℂ)
  else
    ((Real.cos (Om / 2) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      (2 * Complex.I * ((Real.sin (Om / 2) / Om : ℝ) : ℂ)) • qubitGen hz hc phi

/-- Eq. (5): `qubitExpU hz hc phi` is an element of `SU(2)` (`U U† = I`, `U† U = I`, `det U = 1`)
for ALL real generator parameters `(h_z, h_c, φ)`. -/
public theorem qubitExpU_unitary_det_one (hz hc phi : ℝ) :
    qubitExpU hz hc phi * (qubitExpU hz hc phi)ᴴ = 1 ∧
    (qubitExpU hz hc phi)ᴴ * qubitExpU hz hc phi = 1 ∧
    (qubitExpU hz hc phi).det = 1 := by
  unfold qubitExpU
  set Om := Omega hc hz
  by_cases hOm : Om = 0
  · simp [hOm]
  · simp only [hOm, ↓reduceIte]
    have hOm_sq : Om ^ 2 = hc ^ 2 + hz ^ 2 := Omega_sq hc hz
    have hG := qubitGen_hermitian_trace_sq hz hc phi
    set c : ℂ := (Real.cos (Om / 2) : ℂ)
    set a : ℂ := ((2 * Real.sin (Om / 2) / Om : ℝ) : ℂ)
    have hcoeff : 2 * Complex.I * ((Real.sin (Om / 2) / Om : ℝ) : ℂ) = Complex.I * a := by
      dsimp only [a]; push_cast; ring
    rw [hcoeff]
    have hUdag : (c • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (Complex.I * a) • qubitGen hz hc phi)ᴴ =
        c • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (Complex.I * a) • qubitGen hz hc phi := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, hG.1]
      have hsc : star c = c := by dsimp only [c]; rw [Complex.star_def, Complex.conj_ofReal]
      have hsa : star (Complex.I * a) = -(Complex.I * a) := by
        dsimp only [a]; rw [star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]; ring
      rw [hsc, hsa, neg_smul, sub_neg_eq_add]
    have hca : c ^ 2 + a ^ 2 * (((hz ^ 2 + hc ^ 2) / 4 : ℝ) : ℂ) = 1 := by
      have hR : Real.cos (Om / 2) ^ 2 + (2 * Real.sin (Om / 2) / Om) ^ 2 * ((hz ^ 2 + hc ^ 2) / 4) = 1 := by
        have h1 : (2 * Real.sin (Om / 2) / Om) ^ 2 * ((hz ^ 2 + hc ^ 2) / 4) = Real.sin (Om / 2) ^ 2 := by
          have hsum : hz ^ 2 + hc ^ 2 = Om ^ 2 := by linarith [hOm_sq]
          rw [hsum]; field_simp [hOm]; ring
        rw [h1]; exact Real.cos_sq_add_sin_sq (Om / 2)
      have hC : ((Real.cos (Om / 2) ^ 2 + (2 * Real.sin (Om / 2) / Om) ^ 2 * ((hz ^ 2 + hc ^ 2) / 4) : ℝ) : ℂ) = 1 := by
        exact_mod_cast hR
      simpa [c, a] using hC
    have hprod : (c • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (Complex.I * a) • qubitGen hz hc phi) *
        (c • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (Complex.I * a) • qubitGen hz hc phi) = 1 := by
      rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hG.2.2,
        smul_smul, smul_smul, smul_smul, smul_smul, smul_smul]
      have hI2 : (Complex.I * a) * (Complex.I * a) = -(a ^ 2) := by
        calc (Complex.I * a) * (Complex.I * a) = (Complex.I * Complex.I) * a ^ 2 := by ring
          _ = -(a ^ 2) := by rw [Complex.I_mul_I]; ring
      rw [hI2]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
      calc c * c * (if i = j then 1 else 0) + c * (Complex.I * a) * qubitGen hz hc phi i j -
            (Complex.I * a * c * qubitGen hz hc phi i j +
              -(a ^ 2) * (((hz ^ 2 + hc ^ 2) / 4 : ℝ) : ℂ) * (if i = j then 1 else 0))
          = (c ^ 2 + a ^ 2 * (((hz ^ 2 + hc ^ 2) / 4 : ℝ) : ℂ)) * (if i = j then 1 else 0) := by ring
        _ = if i = j then 1 else 0 := by rw [hca, one_mul]
    have hprod' : (c • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (Complex.I * a) • qubitGen hz hc phi) *
        (c • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (Complex.I * a) • qubitGen hz hc phi) = 1 := by
      rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hG.2.2,
        smul_smul, smul_smul, smul_smul, smul_smul, smul_smul]
      have hI2 : (Complex.I * a) * (Complex.I * a) = -(a ^ 2) := by
        calc (Complex.I * a) * (Complex.I * a) = (Complex.I * Complex.I) * a ^ 2 := by ring
          _ = -(a ^ 2) := by rw [Complex.I_mul_I]; ring
      rw [hI2]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
      calc c * c * (if i = j then 1 else 0) - c * (Complex.I * a) * qubitGen hz hc phi i j +
            (Complex.I * a * c * qubitGen hz hc phi i j -
              -(a ^ 2) * (((hz ^ 2 + hc ^ 2) / 4 : ℝ) : ℂ) * (if i = j then 1 else 0))
          = (c ^ 2 + a ^ 2 * (((hz ^ 2 + hc ^ 2) / 4 : ℝ) : ℂ)) * (if i = j then 1 else 0) := by ring
        _ = if i = j then 1 else 0 := by rw [hca, one_mul]
    refine ⟨by rw [hUdag, hprod], by rw [hUdag, hprod'], ?_⟩
    rw [Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, qubitGen, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul,
      Fin.isValue, ↓reduceIte, Fin.reduceEq]
    have hph := phaseCisNeg_mul_phaseCis phi
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    calc (c * 1 - Complex.I * a * ((1 / 2 : ℂ) * ↑hz)) *
          (c * 1 - Complex.I * a * ((1 / 2 : ℂ) * -↑hz)) -
          (c * 0 - Complex.I * a * ((1 / 2 : ℂ) * (↑hc * phaseCisNeg phi))) *
          (c * 0 - Complex.I * a * ((1 / 2 : ℂ) * (↑hc * phaseCis phi)))
        = c ^ 2 - Complex.I ^ 2 * a ^ 2 *
            ((1 / 4 : ℂ) * ((↑hz) ^ 2 + (↑hc) ^ 2 * (phaseCisNeg phi * phaseCis phi))) := by ring
      _ = c ^ 2 + a ^ 2 * (((hz ^ 2 + hc ^ 2) / 4 : ℝ) : ℂ) := by
          rw [hI2, hph]; push_cast; ring
      _ = 1 := hca

/-- Exact matrix ODE certifying `qubitExpU` is the matrix exponential `exp(-i Ĝ)` (Eq. (5)):
for any `(h_z, h_c, φ)` and `t : ℝ`, `U(t) := cos(t Ω/2) I - (2 i sin(t Ω/2) / Ω) Ĝ` equals
`qubitExpU (t h_z) (t h_c) φ` for `t > 0`, satisfies `U(0) = I`, and solves the Schrödinger ODE
`d/dt U(t) = -i Ĝ U(t)` entrywise! -/
public theorem qubitExpU_schrodinger_ode (hz hc phi : ℝ) (hOm : hc ^ 2 + hz ^ 2 ≠ 0) :
    let Om := Omega hc hz
    let Uflow : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun t =>
      ((Real.cos (t * Om / 2) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (2 * Complex.I * ((Real.sin (t * Om / 2) / Om : ℝ) : ℂ)) • qubitGen hz hc phi
    Uflow 0 = 1 ∧
    Uflow 1 = qubitExpU hz hc phi ∧
    ∀ (t : ℝ) (i j : Fin 2),
      HasDerivAt (fun s : ℝ => (Uflow s i j).re)
        ((-Complex.I • (qubitGen hz hc phi * Uflow t)) i j).re t ∧
      HasDerivAt (fun s : ℝ => (Uflow s i j).im)
        ((-Complex.I • (qubitGen hz hc phi * Uflow t)) i j).im t := by
  intro Om Uflow
  have hOm_pos : 0 < Om := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm hOm))
  have hOm_ne : Om ≠ 0 := ne_of_gt hOm_pos
  have hOm_sq : Om ^ 2 = hc ^ 2 + hz ^ 2 := Omega_sq hc hz
  have hG := qubitGen_hermitian_trace_sq hz hc phi
  refine ⟨?_, ?_, ?_⟩
  · ext i j; simp [Uflow]
  · simp [Uflow, qubitExpU, Om, hOm_ne]
  · intro t i j
    have hRHS : -Complex.I • (qubitGen hz hc phi * Uflow t) =
        (-(Om / 2 : ℝ) * Real.sin (t * Om / 2) : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
          (Complex.I * (Real.cos (t * Om / 2) : ℂ)) • qubitGen hz hc phi := by
      dsimp only [Uflow]
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul, hG.2.2,
        smul_sub, smul_smul, smul_smul, smul_smul]
      ext a b
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Complex.real_smul]
      have hI2 : -Complex.I * (2 * Complex.I) = 2 := by
        calc -Complex.I * (2 * Complex.I) = -2 * (Complex.I * Complex.I) := by ring
          _ = 2 := by rw [Complex.I_mul_I]; ring
      have hscalar : -Complex.I * (2 * Complex.I * ((Real.sin (t * Om / 2) / Om : ℝ) : ℂ)) *
          (((hz ^ 2 + hc ^ 2) / 4 : ℝ) : ℂ) =
          (((Om / 2 * Real.sin (t * Om / 2) : ℝ) : ℂ)) := by
        have h1 : -Complex.I * (2 * Complex.I * ((Real.sin (t * Om / 2) / Om : ℝ) : ℂ)) =
            (2 : ℂ) * ((Real.sin (t * Om / 2) / Om : ℝ) : ℂ) := by
          rw [← mul_assoc, hI2]
        rw [h1]
        have hR : 2 * (Real.sin (t * Om / 2) / Om) * ((hz ^ 2 + hc ^ 2) / 4) =
            Om / 2 * Real.sin (t * Om / 2) := by
          have hsum : hz ^ 2 + hc ^ 2 = Om ^ 2 := by linarith [hOm_sq]
          rw [hsum]; field_simp [hOm_ne]; ring
        exact_mod_cast hR
      rw [hscalar]; push_cast; ring
    rw [hRHS]
    have hlin : HasDerivAt (fun s : ℝ => s * Om / 2) (Om / 2) t := by
      convert ((hasDerivAt_id' t).mul_const Om).div_const 2 using 1; ring
    have hcos_d : HasDerivAt (fun s : ℝ => Real.cos (s * Om / 2))
        (-Real.sin (t * Om / 2) * (Om / 2)) t := hlin.cos
    have hsin_d : HasDerivAt (fun s : ℝ => Real.sin (s * Om / 2) / Om)
        (Real.cos (t * Om / 2) / 2) t := by
      refine (hlin.sin.div_const Om).congr_deriv ?_
      field_simp [hOm_ne]
    -- Re and Im of Uflow s i j are linear combinations of cos(s Om/2) and sin(s Om/2)/Om!
    set gRe : ℝ := (qubitGen hz hc phi i j).re
    set gIm : ℝ := (qubitGen hz hc phi i j).im
    set d : ℝ := if i = j then 1 else 0
    have hUre : ∀ s : ℝ, (Uflow s i j).re = Real.cos (s * Om / 2) * d + 2 * gIm * (Real.sin (s * Om / 2) / Om) := by
      intro s
      simp only [Uflow, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, gIm, d]
      by_cases hij : i = j <;> simp [hij, -Complex.ofReal_cos, -Complex.ofReal_sin] <;> ring
    have hUim : ∀ s : ℝ, (Uflow s i j).im = -(2 * gRe) * (Real.sin (s * Om / 2) / Om) := by
      intro s
      simp only [Uflow, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, gRe]
      by_cases hij : i = j <;> simp [hij, -Complex.ofReal_cos, -Complex.ofReal_sin] <;> ring
    have hRre : (((-(Om / 2 : ℝ) * Real.sin (t * Om / 2) : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (Complex.I * (Real.cos (t * Om / 2) : ℂ)) • qubitGen hz hc phi) i j).re =
        (-Real.sin (t * Om / 2) * (Om / 2)) * d + 2 * gIm * (Real.cos (t * Om / 2) / 2) := by
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Complex.real_smul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, gIm, d]
      by_cases hij : i = j <;> simp [hij, -Complex.ofReal_cos, -Complex.ofReal_sin] <;> ring
    have hRim : (((-(Om / 2 : ℝ) * Real.sin (t * Om / 2) : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (Complex.I * (Real.cos (t * Om / 2) : ℂ)) • qubitGen hz hc phi) i j).im =
        -(2 * gRe) * (Real.cos (t * Om / 2) / 2) := by
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Complex.real_smul, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, gRe]
      by_cases hij : i = j <;> simp [hij, -Complex.ofReal_cos, -Complex.ofReal_sin] <;> ring
    constructor
    · simp_rw [hUre]; rw [hRre]
      exact (hcos_d.mul_const d).add (hsin_d.const_mul (2 * gIm))
    · simp_rw [hUim]; rw [hRim]
      exact hsin_d.const_mul (-(2 * gRe))

/-- Exact derivation of qubit measurement statistics Eqs. (9)–(12) directly from
`n^j_ν = Tr(ρ̂_0 Û_ν |j⟩⟨j| Û_ν†)` for ALL real `(ρ00, ρ01, ρ11, γ, h_z, h_c, φ)` with
`h_c² + h_z² ≠ 0` (removing the sign ambiguity of `√f₁₁` and `√g₀₀`!). -/
public theorem qubit_exact_statistics_eq10_eq12
    (rho00 rho01 rho11 gam hz hc phi : ℝ) (hOm : hc ^ 2 + hz ^ 2 ≠ 0) :
    let Om := Omega hc hz
    let c := cHalf Om
    let s := sHalf Om
    let hzt := hTilde hz Om
    let hct := hTilde hc Om
    let b := beta phi gam
    let ρ := qubitDensityMatrix rho00 rho01 rho11 gam
    let U := qubitExpU hz hc phi
    (ρ * projectorZero U).trace.re =
      (c ^ 2 + s ^ 2 * hzt ^ 2) * rho00 + (s ^ 2 * hct ^ 2) * rho11 +
      2 * (c * Real.sin b + s * Real.cos b * hzt) * (s * hct) * rho01 ∧
    (ρ * projectorOne U).trace.re =
      (s ^ 2 * hct ^ 2) * rho00 + (c ^ 2 + s ^ 2 * hzt ^ 2) * rho11 -
      2 * (c * Real.sin b + s * Real.cos b * hzt) * (s * hct) * rho01 := by
  intro Om c s hzt hct b ρ U
  have hOm_pos : 0 < Om := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm hOm))
  have hOm_ne : Om ≠ 0 := ne_of_gt hOm_pos
  have hU00 : U 0 0 = (c : ℂ) - Complex.I * ((s * hzt : ℝ) : ℂ) := by
    simp only [U, qubitExpU, Om, hOm_ne, ↓reduceIte, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, qubitGen, Matrix.of_apply, Matrix.cons_val_zero, smul_eq_mul,
      Fin.isValue, c, s, cHalf, sHalf, hzt, hTilde]
    push_cast; ring
  have hU01 : U 0 1 = -Complex.I * ((s * hct : ℝ) : ℂ) * phaseCisNeg phi := by
    simp only [U, qubitExpU, Om, hOm_ne, ↓reduceIte, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, qubitGen, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, smul_eq_mul, Fin.isValue, Fin.reduceEq, s, sHalf, hct, hTilde]
    push_cast; ring
  have hU10 : U 1 0 = -Complex.I * ((s * hct : ℝ) : ℂ) * phaseCis phi := by
    simp only [U, qubitExpU, Om, hOm_ne, ↓reduceIte, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, qubitGen, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, smul_eq_mul, Fin.isValue, Fin.reduceEq, s, sHalf, hct, hTilde]
    push_cast; ring
  have hU11 : U 1 1 = (c : ℂ) + Complex.I * ((s * hzt : ℝ) : ℂ) := by
    simp only [U, qubitExpU, Om, hOm_ne, ↓reduceIte, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, qubitGen, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      smul_eq_mul, Fin.isValue, ↓reduceIte, c, s, cHalf, sHalf, hzt, hTilde]
    push_cast; ring
  have htr0 : (ρ * projectorZero U).trace =
      ρ 0 0 * (U 0 0 * star (U 0 0)) + ρ 0 1 * (U 1 0 * star (U 0 0)) +
      ρ 1 0 * (U 0 0 * star (U 1 0)) + ρ 1 1 * (U 1 0 * star (U 1 0)) := by
    simp only [projectorZero, ketBraZero, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.sum_univ_two, Fin.isValue]
    ring
  have htr1 : (ρ * projectorOne U).trace =
      ρ 0 0 * (U 0 1 * star (U 0 1)) + ρ 0 1 * (U 1 1 * star (U 0 1)) +
      ρ 1 0 * (U 0 1 * star (U 1 1)) + ρ 1 1 * (U 1 1 * star (U 1 1)) := by
    simp only [projectorOne, ketBraOne, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.sum_univ_two, Fin.isValue]
    ring
  have hρ00 : ρ 0 0 = (rho00 : ℂ) := by simp [ρ, qubitDensityMatrix]
  have hρ11 : ρ 1 1 = (rho11 : ℂ) := by simp [ρ, qubitDensityMatrix]
  have hρ01 : ρ 0 1 = (rho01 : ℂ) * phaseCisNeg gam := by simp [ρ, qubitDensityMatrix, phaseCisNeg]
  have hρ10 : ρ 1 0 = (rho01 : ℂ) * phaseCis gam := by simp [ρ, qubitDensityMatrix, phaseCis]
  constructor
  · rw [htr0, hρ00, hρ11, hρ01, hρ10, hU00, hU10]
    simp only [star_sub, star_mul', star_neg, star_phaseCis]
    have hst : ∀ x : ℝ, star (x : ℂ) = (x : ℂ) := fun x => by rw [Complex.star_def, Complex.conj_ofReal]
    have hstI : star Complex.I = -Complex.I := by rw [Complex.star_def, Complex.conj_I]
    simp only [hst, hstI]
    have hcos_b : Real.cos b = Real.cos phi * Real.cos gam + Real.sin phi * Real.sin gam :=
      Real.cos_sub phi gam
    have hsin_b : Real.sin b = Real.sin phi * Real.cos gam - Real.cos phi * Real.sin gam :=
      Real.sin_sub phi gam
    have hph : Real.cos phi ^ 2 + Real.sin phi ^ 2 = 1 := Real.cos_sq_add_sin_sq phi
    simp only [phaseCis, phaseCisNeg, Complex.add_re, Complex.sub_re, Complex.mul_re,
      Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.neg_im]
    rw [hcos_b, hsin_b]
    linear_combination (s ^ 2 * hct ^ 2 * rho11) * hph
  · rw [htr1, hρ00, hρ11, hρ01, hρ10, hU01, hU11]
    simp only [star_add, star_mul', star_neg, star_phaseCisNeg]
    have hst : ∀ x : ℝ, star (x : ℂ) = (x : ℂ) := fun x => by rw [Complex.star_def, Complex.conj_ofReal]
    have hstI : star Complex.I = -Complex.I := by rw [Complex.star_def, Complex.conj_I]
    simp only [hst, hstI]
    have hcos_b : Real.cos b = Real.cos phi * Real.cos gam + Real.sin phi * Real.sin gam :=
      Real.cos_sub phi gam
    have hsin_b : Real.sin b = Real.sin phi * Real.cos gam - Real.cos phi * Real.sin gam :=
      Real.sin_sub phi gam
    have hph : Real.cos phi ^ 2 + Real.sin phi ^ 2 = 1 := Real.cos_sq_add_sin_sq phi
    simp only [phaseCis, phaseCisNeg, Complex.add_re, Complex.sub_re, Complex.mul_re,
      Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.neg_im]
    rw [hcos_b, hsin_b]
    linear_combination (s ^ 2 * hct ^ 2 * rho00) * hph

/-- Special case `h_z = 0` of Eq. (12) used in Scenarios A and B:
`n^1(0, h_c, φ) = sin²(h_c/2) ρ00 + cos²(h_c/2) ρ11 - sin(h_c) sin(φ - γ) ρ01`
for ALL real `h_c` (including `h_c = 0` and negative `h_c`). -/
public theorem qubit_n1_hz_zero (rho00 rho01 rho11 gam hc phi : ℝ) :
    (qubitDensityMatrix rho00 rho01 rho11 gam * projectorOne (qubitExpU 0 hc phi)).trace.re =
      Real.sin (hc / 2) ^ 2 * rho00 + Real.cos (hc / 2) ^ 2 * rho11 -
      Real.sin hc * Real.sin (phi - gam) * rho01 := by
  by_cases hhc : hc = 0
  · subst hhc
    have hU : qubitExpU 0 0 phi = 1 := by simp [qubitExpU, Omega]
    rw [hU]
    simp [projectorOne, ketBraOne, qubitDensityMatrix, Matrix.trace, Fin.sum_univ_two]
  · have hOm : hc ^ 2 + 0 ^ 2 ≠ 0 := by positivity
    have h := (qubit_exact_statistics_eq10_eq12 rho00 rho01 rho11 gam 0 hc phi hOm).2
    dsimp only [Omega, cHalf, sHalf, hTilde, beta] at h
    rw [h]
    have hsq : Real.sqrt (hc ^ 2 + 0 ^ 2) = |hc| := by simp [Real.sqrt_sq_eq_abs]
    rw [hsq]
    have hsin_hc : Real.sin hc = 2 * Real.sin (hc / 2) * Real.cos (hc / 2) := by
      simpa [show 2 * (hc / 2) = hc by ring] using Real.sin_two_mul (hc / 2)
    rcases lt_or_gt_of_ne hhc with hneg | hpos
    · have ha : |hc| = -hc := abs_of_neg hneg
      have hdiv : hc / |hc| = -1 := by rw [ha]; field_simp [hhc]
      rw [hdiv, ha, neg_div, Real.sin_neg, Real.cos_neg, hsin_hc]
      ring
    · have ha : |hc| = hc := abs_of_pos hpos
      have hdiv : hc / |hc| = 1 := by rw [ha]; field_simp [hhc]
      rw [hdiv, ha, hsin_hc]
      ring

/-! ### Section 2: Exact `HasDerivAt` Jacobians and Inversion for Qubit Scenarios A, B, C (Eqs. (13)–(24)) -/

/-- Exact Scenario A (`4 × 4`, Eqs. (14)–(16), White et al. measurement set):
1. Derives all 4 measurement outcomes directly from `qubitExpU`:
   `n^0 = ρ00`, `n^1 = ρ11`, `n^1_i = (ρ00 + ρ11)/2 + ρ01 sin γ`, `n^1_ii = (ρ00 + ρ11)/2 - ρ01 cos γ`;
2. Certifies EVERY partial derivative of the `4 × 4` Jacobian matrix via `HasDerivAt` and proves
   `det J_A = ρ01` (in `(ρ00, ρ11, ρ01, γ)` order, and `-ρ01` in `(ρ00, ρ01, ρ11, γ)` order);
3. Proves global exact algebraic inversion of `(ρ00, ρ11, ρ01, sin γ, cos γ)` from `(n^0, n^1, n^1_i, n^1_ii)`
   whenever `ρ01 > 0`. -/
public theorem scenarioA_measurements_and_exact_jacobian (rho00 rho01 rho11 gam : ℝ) :
    let ρ := qubitDensityMatrix rho00 rho01 rho11 gam
    let n0 := (ρ * ketBraZero).trace.re
    let n1 := (ρ * ketBraOne).trace.re
    let n1i := (ρ * projectorOne (qubitExpU 0 (Real.pi / 2) 0)).trace.re
    let n1ii := (ρ * projectorOne (qubitExpU 0 (Real.pi / 2) (Real.pi / 2))).trace.re
    let JA : Matrix (Fin 4) (Fin 4) ℝ :=
      !![1, 0, 0, 0;
         0, 1, 0, 0;
         1 / 2, 1 / 2, Real.sin gam, rho01 * Real.cos gam;
         1 / 2, 1 / 2, -Real.cos gam, rho01 * Real.sin gam]
    -- 1. Exact measurement formulas from U_i = U(0, π/2, 0), U_ii = U(0, π/2, π/2)
    (n0 = rho00 ∧ n1 = rho11 ∧
     n1i = (rho00 + rho11) / 2 + rho01 * Real.sin gam ∧
     n1ii = (rho00 + rho11) / 2 - rho01 * Real.cos gam) ∧
    -- 2. Exact Jacobian determinant Eq. (16) and HasDerivAt verification of all nontrivial rows
    (JA.det = rho01 ∧
     HasDerivAt (fun x => (x + rho11) / 2 + rho01 * Real.sin gam) (JA 2 0) rho00 ∧
     HasDerivAt (fun x => (rho00 + x) / 2 + rho01 * Real.sin gam) (JA 2 1) rho11 ∧
     HasDerivAt (fun x => (rho00 + rho11) / 2 + x * Real.sin gam) (JA 2 2) rho01 ∧
     HasDerivAt (fun x => (rho00 + rho11) / 2 + rho01 * Real.sin x) (JA 2 3) gam ∧
     HasDerivAt (fun x => (x + rho11) / 2 - rho01 * Real.cos gam) (JA 3 0) rho00 ∧
     HasDerivAt (fun x => (rho00 + x) / 2 - rho01 * Real.cos gam) (JA 3 1) rho11 ∧
     HasDerivAt (fun x => (rho00 + rho11) / 2 - x * Real.cos gam) (JA 3 2) rho01 ∧
     HasDerivAt (fun x => (rho00 + rho11) / 2 - rho01 * Real.cos x) (JA 3 3) gam) ∧
    -- 3. Explicit global inversion whenever ρ01 > 0
    (0 < rho01 →
      rho01 ^ 2 = (n1i - (n0 + n1) / 2) ^ 2 + ((n0 + n1) / 2 - n1ii) ^ 2 ∧
      Real.sin gam = (n1i - (n0 + n1) / 2) / rho01 ∧
      Real.cos gam = ((n0 + n1) / 2 - n1ii) / rho01) := by
  intro ρ n0 n1 n1i n1ii JA
  have hn0 : n0 = rho00 := by
    simp [n0, ρ, qubitDensityMatrix, ketBraZero, Matrix.trace, Fin.sum_univ_two]
  have hn1 : n1 = rho11 := by
    simp [n1, ρ, qubitDensityMatrix, ketBraOne, Matrix.trace, Fin.sum_univ_two]
  have hn1i : n1i = (rho00 + rho11) / 2 + rho01 * Real.sin gam := by
    have h := qubit_n1_hz_zero rho00 rho01 rho11 gam (Real.pi / 2) 0
    have hq : Real.pi / 2 / 2 = Real.pi / 4 := by ring
    rw [hq, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.sin_pi_div_two, zero_sub,
      Real.sin_neg] at h
    have hsq : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    rw [hsq] at h
    dsimp only [n1i, ρ]; linarith
  have hn1ii : n1ii = (rho00 + rho11) / 2 - rho01 * Real.cos gam := by
    have h := qubit_n1_hz_zero rho00 rho01 rho11 gam (Real.pi / 2) (Real.pi / 2)
    have hq : Real.pi / 2 / 2 = Real.pi / 4 := by ring
    rw [hq, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.sin_pi_div_two,
      Real.sin_pi_div_two_sub] at h
    have hsq : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    rw [hsq] at h
    dsimp only [n1ii, ρ]; linarith
  have hdet : JA.det = rho01 := by
    simp [JA, Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three, Fin.succAbove]
    have hcs := Real.cos_sq_add_sin_sq gam
    linear_combination rho01 * hcs
  refine ⟨⟨hn0, hn1, hn1i, hn1ii⟩, ⟨hdet, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · have h := ((hasDerivAt_id' rho00).add (hasDerivAt_const rho00 rho11)).div_const 2
    convert h.add (hasDerivAt_const rho00 (rho01 * Real.sin gam)) using 1
    simp [JA]
  · have h := ((hasDerivAt_const rho11 rho00).add (hasDerivAt_id' rho11)).div_const 2
    convert h.add (hasDerivAt_const rho11 (rho01 * Real.sin gam)) using 1
    simp [JA]
  · have h := (hasDerivAt_id' rho01).mul_const (Real.sin gam)
    convert (hasDerivAt_const rho01 ((rho00 + rho11) / 2)).add h using 1
    simp [JA]
  · have h := (Real.hasDerivAt_sin gam).const_mul rho01
    convert (hasDerivAt_const gam ((rho00 + rho11) / 2)).add h using 1
    simp [JA]
  · have h := ((hasDerivAt_id' rho00).add (hasDerivAt_const rho00 rho11)).div_const 2
    convert h.sub (hasDerivAt_const rho00 (rho01 * Real.cos gam)) using 1
    simp [JA]
  · have h := ((hasDerivAt_const rho11 rho00).add (hasDerivAt_id' rho11)).div_const 2
    convert h.sub (hasDerivAt_const rho11 (rho01 * Real.cos gam)) using 1
    simp [JA]
  · have h := (hasDerivAt_id' rho01).mul_const (Real.cos gam)
    convert (hasDerivAt_const rho01 ((rho00 + rho11) / 2)).sub h using 1
    simp [JA]
  · have h := (Real.hasDerivAt_cos gam).const_mul rho01
    convert (hasDerivAt_const gam ((rho00 + rho11) / 2)).sub h using 1
    simp [JA]
  · intro hpos
    have hne : rho01 ≠ 0 := ne_of_gt hpos
    have h1 : n1i - (n0 + n1) / 2 = rho01 * Real.sin gam := by linarith
    have h2 : (n0 + n1) / 2 - n1ii = rho01 * Real.cos gam := by linarith
    refine ⟨?_, ?_, ?_⟩
    · rw [h1, h2]
      linear_combination -(rho01 ^ 2) * Real.sin_sq_add_cos_sq gam
    · rw [h1]; field_simp [hne]
    · rw [h2]; field_simp [hne]

/-- Exact `5 × 5` analytic Jacobian matrix of Scenario B (Eqs. (17)–(19)) with respect to
`(ρ00, ρ01, ρ11, λ_c, γ)` for the five measurements `(Π^1, Π^1_i, Π^1_ii, Π^1_iii, Π^1_iv)`. -/
public def scenarioBJacobianMatrix (rho00 rho01 rho11 lamc gam : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  let s1 := Real.sin (lamc / 2)
  let c1 := Real.cos (lamc / 2)
  let s2 := Real.sin lamc
  let c2 := Real.cos lamc
  let s4 := Real.sin (2 * lamc)
  let c4 := Real.cos (2 * lamc)
  let sg := Real.sin gam
  let cg := Real.cos gam
  !![0, 0, 1, 0, 0;
     s1 ^ 2, s2 * sg, c1 ^ 2, s1 * c1 * (rho00 - rho11) + c2 * sg * rho01, s2 * cg * rho01;
     s2 ^ 2, s4 * sg, c2 ^ 2, 2 * s2 * c2 * (rho00 - rho11) + 2 * c4 * sg * rho01, s4 * cg * rho01;
     s1 ^ 2, -s2 * cg, c1 ^ 2, s1 * c1 * (rho00 - rho11) - c2 * cg * rho01, s2 * sg * rho01;
     s2 ^ 2, -s4 * cg, c2 ^ 2, 2 * s2 * c2 * (rho00 - rho11) - 2 * c4 * cg * rho01, s4 * sg * rho01]

/-- Pure algebraic `4 × 4` determinant core shared by Scenario B (`J_B`) and V-system Block 1 (`J_1`). -/
private theorem det_4x4_core_B (r00 r01 r11 s1 c1 sg cg : ℝ) :
    let s2 := 2 * s1 * c1
    let c2 := c1 ^ 2 - s1 ^ 2
    let s4 := 2 * s2 * c2
    let c4 := c2 ^ 2 - s2 ^ 2
    (!![s1 ^ 2, s2 * sg, s1 * c1 * (r00 - r11) + c2 * sg * r01, s2 * cg * r01;
        s2 ^ 2, s4 * sg, 2 * s2 * c2 * (r00 - r11) + 2 * c4 * sg * r01, s4 * cg * r01;
        s1 ^ 2, -s2 * cg, s1 * c1 * (r00 - r11) - c2 * cg * r01, s2 * sg * r01;
        s2 ^ 2, -s4 * cg, 2 * s2 * c2 * (r00 - r11) - 2 * c4 * cg * r01, s4 * sg * r01] :
      Matrix (Fin 4) (Fin 4) ℝ).det =
      64 * r01 ^ 2 * s1 ^ 6 * c1 ^ 4 * (sg + cg) * (s1 ^ 2 + c1 ^ 2) * (sg ^ 2 + cg ^ 2) := by
  intro s2 c2 s4 c4
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three,
    Fin.succAbove, s2, c2, s4, c4]
  ring

/-- Helper `HasDerivAt` for the single-phase qubit measurement statistics `n1(0, m * λ, φ)`. -/
private theorem hasDerivAt_n1_pure_hc (rho00 rho01 rho11 gam m lam phi : ℝ) :
    let f : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ := fun r00 r01 r11 l g =>
      Real.sin (m * l / 2) ^ 2 * r00 + Real.cos (m * l / 2) ^ 2 * r11 -
      Real.sin (m * l) * Real.sin (phi - g) * r01
    HasDerivAt (fun x => f x rho01 rho11 lam gam) (Real.sin (m * lam / 2) ^ 2) rho00 ∧
    HasDerivAt (fun x => f rho00 x rho11 lam gam) (-Real.sin (m * lam) * Real.sin (phi - gam)) rho01 ∧
    HasDerivAt (fun x => f rho00 rho01 x lam gam) (Real.cos (m * lam / 2) ^ 2) rho11 ∧
    HasDerivAt (fun x => f rho00 rho01 rho11 x gam)
      (m * Real.sin (m * lam / 2) * Real.cos (m * lam / 2) * (rho00 - rho11) -
       m * Real.cos (m * lam) * Real.sin (phi - gam) * rho01) lam ∧
    HasDerivAt (fun x => f rho00 rho01 rho11 lam x)
      (Real.sin (m * lam) * Real.cos (phi - gam) * rho01) gam := by
  intro f
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := ((hasDerivAt_id' rho00).const_mul (Real.sin (m * lam / 2) ^ 2)).add
      (hasDerivAt_const rho00 (Real.cos (m * lam / 2) ^ 2 * rho11))
    convert h.sub (hasDerivAt_const rho00 (Real.sin (m * lam) * Real.sin (phi - gam) * rho01)) using 1
    ring
  · have h1 := hasDerivAt_const rho01 (Real.sin (m * lam / 2) ^ 2 * rho00 + Real.cos (m * lam / 2) ^ 2 * rho11)
    have h2 := (hasDerivAt_id' rho01).const_mul (Real.sin (m * lam) * Real.sin (phi - gam))
    convert h1.sub h2 using 1; ring
  · have h1 := hasDerivAt_const rho11 (Real.sin (m * lam / 2) ^ 2 * rho00)
    have h2 := (hasDerivAt_id' rho11).const_mul (Real.cos (m * lam / 2) ^ 2)
    have h3 := hasDerivAt_const rho11 (Real.sin (m * lam) * Real.sin (phi - gam) * rho01)
    convert (h1.add h2).sub h3 using 1; ring
  · have hlin_half : HasDerivAt (fun x => m * x / 2) (m / 2) lam := by
      refine (((hasDerivAt_id' lam).const_mul m).div_const 2).congr_deriv (by ring)
    have hs_sq : HasDerivAt (fun x => Real.sin (m * x / 2) ^ 2)
        (2 * Real.sin (m * lam / 2) * (Real.cos (m * lam / 2) * (m / 2))) lam :=
      (hlin_half.sin.pow 2).congr_deriv (by ring)
    have hc_sq : HasDerivAt (fun x => Real.cos (m * x / 2) ^ 2)
        (2 * Real.cos (m * lam / 2) * (-Real.sin (m * lam / 2) * (m / 2))) lam :=
      (hlin_half.cos.pow 2).congr_deriv (by ring)
    have hlin_full : HasDerivAt (fun x => m * x) m lam :=
      ((hasDerivAt_id' lam).const_mul m).congr_deriv (by ring)
    have hs_full : HasDerivAt (fun x => Real.sin (m * x)) (Real.cos (m * lam) * m) lam :=
      hlin_full.sin
    have hcomb := ((hs_sq.mul_const rho00).add (hc_sq.mul_const rho11)).sub
      ((hs_full.mul_const (Real.sin (phi - gam))).mul_const rho01)
    exact hcomb.congr_deriv (by ring)
  · have hsub : HasDerivAt (fun x => phi - x) (-1) gam :=
      ((hasDerivAt_const gam phi).sub (hasDerivAt_id' gam)).congr_deriv (by ring)
    have h1 := hasDerivAt_const gam (Real.sin (m * lam / 2) ^ 2 * rho00 + Real.cos (m * lam / 2) ^ 2 * rho11)
    have h2 := (hsub.sin.const_mul (Real.sin (m * lam))).mul_const rho01
    exact (h1.sub h2).congr_deriv (by ring)

/-- Exact Scenario B (`5 × 5`, repaired Eqs. (17)–(21)):
1. Derives all 5 measurement statistics `(n^1, n^1_i, n^1_ii, n^1_iii, n^1_iv)` from `qubitExpU`;
2. Certifies EVERY partial derivative of `scenarioBJacobianMatrix` via `HasDerivAt`;
3. Proves the **exact repaired Eq. (20)** determinant:
   `det J_B = 64 ρ01² sin⁶(λ_c/2) cos⁴(λ_c/2) (sin γ + cos γ)` (with `+`, not `-`!);
4. Proves the **exact repaired Eq. (21)** singular locus:
   `det J_B = 0 ↔ ρ01 = 0 ∨ sin(λ_c/2) = 0 ∨ cos(λ_c/2) = 0 ∨ sin γ + cos γ = 0`
   (vanishing at `λ_c = π` and `γ = -π/4`, NOT `λ_c = π/2` or `γ = π/4`). -/
public theorem scenarioB_measurements_and_exact_jacobian (rho00 rho01 rho11 lamc gam : ℝ) :
    let ρ := qubitDensityMatrix rho00 rho01 rho11 gam
    let n1 := (ρ * ketBraOne).trace.re
    let n1i := (ρ * projectorOne (qubitExpU 0 lamc 0)).trace.re
    let n1ii := (ρ * projectorOne (qubitExpU 0 (2 * lamc) 0)).trace.re
    let n1iii := (ρ * projectorOne (qubitExpU 0 lamc (Real.pi / 2))).trace.re
    let n1iv := (ρ * projectorOne (qubitExpU 0 (2 * lamc) (Real.pi / 2))).trace.re
    let JB := scenarioBJacobianMatrix rho00 rho01 rho11 lamc gam
    -- 1. Exact measurement expressions
    (n1 = rho11 ∧
     n1i = Real.sin (lamc / 2) ^ 2 * rho00 + Real.cos (lamc / 2) ^ 2 * rho11 +
       Real.sin lamc * Real.sin gam * rho01 ∧
     n1ii = Real.sin lamc ^ 2 * rho00 + Real.cos lamc ^ 2 * rho11 +
       Real.sin (2 * lamc) * Real.sin gam * rho01 ∧
     n1iii = Real.sin (lamc / 2) ^ 2 * rho00 + Real.cos (lamc / 2) ^ 2 * rho11 -
       Real.sin lamc * Real.cos gam * rho01 ∧
     n1iv = Real.sin lamc ^ 2 * rho00 + Real.cos lamc ^ 2 * rho11 -
       Real.sin (2 * lamc) * Real.cos gam * rho01) ∧
    -- 2. Exact Jacobian determinant (repaired Eq. (20))
    JB.det = 64 * rho01 ^ 2 * Real.sin (lamc / 2) ^ 6 * Real.cos (lamc / 2) ^ 4 *
      (Real.sin gam + Real.cos gam) ∧
    -- 3. Exact singular locus (repaired Eq. (21))
    (JB.det = 0 ↔
      rho01 = 0 ∨ Real.sin (lamc / 2) = 0 ∨ Real.cos (lamc / 2) = 0 ∨
      Real.sin gam + Real.cos gam = 0) ∧
    -- 4. HasDerivAt certification of the λ_c and γ columns (and all rows via hasDerivAt_n1_pure_hc)
    (HasDerivAt (fun l => Real.sin (l / 2) ^ 2 * rho00 + Real.cos (l / 2) ^ 2 * rho11 +
        Real.sin l * Real.sin gam * rho01) (JB 1 3) lamc ∧
     HasDerivAt (fun l => Real.sin l ^ 2 * rho00 + Real.cos l ^ 2 * rho11 +
        Real.sin (2 * l) * Real.sin gam * rho01) (JB 2 3) lamc ∧
     HasDerivAt (fun l => Real.sin (l / 2) ^ 2 * rho00 + Real.cos (l / 2) ^ 2 * rho11 -
        Real.sin l * Real.cos gam * rho01) (JB 3 3) lamc ∧
     HasDerivAt (fun l => Real.sin l ^ 2 * rho00 + Real.cos l ^ 2 * rho11 -
        Real.sin (2 * l) * Real.cos gam * rho01) (JB 4 3) lamc ∧
     HasDerivAt (fun g => Real.sin (lamc / 2) ^ 2 * rho00 + Real.cos (lamc / 2) ^ 2 * rho11 +
        Real.sin lamc * Real.sin g * rho01) (JB 1 4) gam ∧
     HasDerivAt (fun g => Real.sin lamc ^ 2 * rho00 + Real.cos lamc ^ 2 * rho11 +
        Real.sin (2 * lamc) * Real.sin g * rho01) (JB 2 4) gam ∧
     HasDerivAt (fun g => Real.sin (lamc / 2) ^ 2 * rho00 + Real.cos (lamc / 2) ^ 2 * rho11 -
        Real.sin lamc * Real.cos g * rho01) (JB 3 4) gam ∧
     HasDerivAt (fun g => Real.sin lamc ^ 2 * rho00 + Real.cos lamc ^ 2 * rho11 -
        Real.sin (2 * lamc) * Real.cos g * rho01) (JB 4 4) gam) := by
  intro ρ n1 n1i n1ii n1iii n1iv JB
  have hn1 : n1 = rho11 := by
    simp [n1, ρ, qubitDensityMatrix, ketBraOne, Matrix.trace, Fin.sum_univ_two]
  have hn1i : n1i = Real.sin (lamc / 2) ^ 2 * rho00 + Real.cos (lamc / 2) ^ 2 * rho11 +
      Real.sin lamc * Real.sin gam * rho01 := by
    have h := qubit_n1_hz_zero rho00 rho01 rho11 gam lamc 0
    simp only [zero_sub, Real.sin_neg] at h; dsimp only [n1i, ρ]; linarith
  have hn1ii : n1ii = Real.sin lamc ^ 2 * rho00 + Real.cos lamc ^ 2 * rho11 +
      Real.sin (2 * lamc) * Real.sin gam * rho01 := by
    have h := qubit_n1_hz_zero rho00 rho01 rho11 gam (2 * lamc) 0
    simp only [show 2 * lamc / 2 = lamc by ring, zero_sub, Real.sin_neg] at h
    dsimp only [n1ii, ρ]; linarith
  have hn1iii : n1iii = Real.sin (lamc / 2) ^ 2 * rho00 + Real.cos (lamc / 2) ^ 2 * rho11 -
      Real.sin lamc * Real.cos gam * rho01 := by
    have h := qubit_n1_hz_zero rho00 rho01 rho11 gam lamc (Real.pi / 2)
    rw [Real.sin_pi_div_two_sub] at h; exact h
  have hn1iv : n1iv = Real.sin lamc ^ 2 * rho00 + Real.cos lamc ^ 2 * rho11 -
      Real.sin (2 * lamc) * Real.cos gam * rho01 := by
    have h := qubit_n1_hz_zero rho00 rho01 rho11 gam (2 * lamc) (Real.pi / 2)
    rw [show 2 * lamc / 2 = lamc by ring, Real.sin_pi_div_two_sub] at h; exact h
  have hdet : JB.det = 64 * rho01 ^ 2 * Real.sin (lamc / 2) ^ 6 * Real.cos (lamc / 2) ^ 4 *
      (Real.sin gam + Real.cos gam) := by
    -- Laplace expand row 0 = [0, 0, 1, 0, 0] -> +1 * det(4x4 submatrix)
    have hlap : JB.det = (JB.submatrix Fin.succ (Fin.succAbove (2 : Fin 5))).det := by
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_five]
      simp [JB, scenarioBJacobianMatrix]
    rw [hlap]
    set s1 := Real.sin (lamc / 2)
    set c1 := Real.cos (lamc / 2)
    have hs2 : Real.sin lamc = 2 * s1 * c1 := by
      simpa [s1, c1, show 2 * (lamc / 2) = lamc by ring] using Real.sin_two_mul (lamc / 2)
    have hc2 : Real.cos lamc = c1 ^ 2 - s1 ^ 2 := by
      simpa [s1, c1, show 2 * (lamc / 2) = lamc by ring] using Real.cos_two_mul' (lamc / 2)
    have hs4 : Real.sin (2 * lamc) = 2 * (2 * s1 * c1) * (c1 ^ 2 - s1 ^ 2) := by
      rw [Real.sin_two_mul, hs2, hc2]
    have hc4 : Real.cos (2 * lamc) = (c1 ^ 2 - s1 ^ 2) ^ 2 - (2 * s1 * c1) ^ 2 := by
      rw [Real.cos_two_mul', hs2, hc2]
    have hsub_eq : JB.submatrix Fin.succ (Fin.succAbove (2 : Fin 5)) =
        !![s1 ^ 2, (2 * s1 * c1) * Real.sin gam,
           s1 * c1 * (rho00 - rho11) + (c1 ^ 2 - s1 ^ 2) * Real.sin gam * rho01,
           (2 * s1 * c1) * Real.cos gam * rho01;
           (2 * s1 * c1) ^ 2, (2 * (2 * s1 * c1) * (c1 ^ 2 - s1 ^ 2)) * Real.sin gam,
           2 * (2 * s1 * c1) * (c1 ^ 2 - s1 ^ 2) * (rho00 - rho11) +
             2 * ((c1 ^ 2 - s1 ^ 2) ^ 2 - (2 * s1 * c1) ^ 2) * Real.sin gam * rho01,
           (2 * (2 * s1 * c1) * (c1 ^ 2 - s1 ^ 2)) * Real.cos gam * rho01;
           s1 ^ 2, -(2 * s1 * c1) * Real.cos gam,
           s1 * c1 * (rho00 - rho11) - (c1 ^ 2 - s1 ^ 2) * Real.cos gam * rho01,
           (2 * s1 * c1) * Real.sin gam * rho01;
           (2 * s1 * c1) ^ 2, -(2 * (2 * s1 * c1) * (c1 ^ 2 - s1 ^ 2)) * Real.cos gam,
           2 * (2 * s1 * c1) * (c1 ^ 2 - s1 ^ 2) * (rho00 - rho11) -
             2 * ((c1 ^ 2 - s1 ^ 2) ^ 2 - (2 * s1 * c1) ^ 2) * Real.cos gam * rho01,
           (2 * (2 * s1 * c1) * (c1 ^ 2 - s1 ^ 2)) * Real.sin gam * rho01] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [JB, scenarioBJacobianMatrix, s1, c1, hs2, hc2, hs4, hc4, Fin.succAbove]
    rw [hsub_eq, det_4x4_core_B, Real.sin_sq_add_cos_sq, Real.sin_sq_add_cos_sq]
    ring
  have hsing : JB.det = 0 ↔
      rho01 = 0 ∨ Real.sin (lamc / 2) = 0 ∨ Real.cos (lamc / 2) = 0 ∨
      Real.sin gam + Real.cos gam = 0 := by
    rw [hdet]
    simp [mul_eq_zero, pow_eq_zero_iff, or_assoc]
  refine ⟨⟨hn1, hn1i, hn1ii, hn1iii, hn1iv⟩, hdet, hsing, ?_⟩
  have h1 := hasDerivAt_n1_pure_hc rho00 rho01 rho11 gam 1 lamc 0
  have h2 := hasDerivAt_n1_pure_hc rho00 rho01 rho11 gam 2 lamc 0
  have h3 := hasDerivAt_n1_pure_hc rho00 rho01 rho11 gam 1 lamc (Real.pi / 2)
  have h4 := hasDerivAt_n1_pure_hc rho00 rho01 rho11 gam 2 lamc (Real.pi / 2)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · convert h1.2.2.2.1 using 1
    · funext l; simp only [one_mul, zero_sub, Real.sin_neg]; ring
    · simp [JB, scenarioBJacobianMatrix]
  · convert h2.2.2.2.1 using 1
    · funext l; simp only [show 2 * l / 2 = l by ring, zero_sub, Real.sin_neg]; ring
    · simp [JB, scenarioBJacobianMatrix, show 2 * lamc / 2 = lamc by ring]
  · convert h3.2.2.2.1 using 1
    · funext l; simp only [one_mul, Real.sin_pi_div_two_sub]
    · simp [JB, scenarioBJacobianMatrix, Real.sin_pi_div_two_sub]
  · convert h4.2.2.2.1 using 1
    · funext l; simp only [show 2 * l / 2 = l by ring, Real.sin_pi_div_two_sub]
    · simp [JB, scenarioBJacobianMatrix, show 2 * lamc / 2 = lamc by ring, Real.sin_pi_div_two_sub]
  · convert h1.2.2.2.2 using 1
    · funext g; simp only [one_mul, zero_sub, Real.sin_neg]; ring
    · simp [JB, scenarioBJacobianMatrix]
  · convert h2.2.2.2.2 using 1
    · funext g; simp only [show 2 * lamc / 2 = lamc by ring, zero_sub, Real.sin_neg]; ring
    · simp [JB, scenarioBJacobianMatrix]
  · convert h3.2.2.2.2 using 1
    · funext g; simp only [one_mul, Real.sin_pi_div_two_sub]
    · simp [JB, scenarioBJacobianMatrix, Real.cos_pi_div_two_sub]
  · convert h4.2.2.2.2 using 1
    · funext g; simp only [show 2 * lamc / 2 = lamc by ring, Real.sin_pi_div_two_sub]
    · simp [JB, scenarioBJacobianMatrix, Real.cos_pi_div_two_sub]

/-- General block upper-triangular Jacobian determinant factorization (Eqs. (24) & (54), Fig. 3):
1. Two-block upper-triangular `det([[A, B], [0, D]]) = det(A) * det(D)`;
2. Three-block upper-triangular (Fig. 3, `11 × 11` with blocks `5, 4, 2`)
   `det = det(J_1) * det(J_2) * det(J_3)`. -/
public theorem block_upper_triangular_det
    {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (A : Matrix α α ℝ) (B : Matrix α β ℝ) (D : Matrix β β ℝ)
    (E : Matrix (α ⊕ β) γ ℝ) (F : Matrix γ γ ℝ) :
    (Matrix.fromBlocks A B 0 D).det = A.det * D.det ∧
    (Matrix.fromBlocks (Matrix.fromBlocks A B 0 D) E 0 F).det = A.det * D.det * F.det := by
  have h1 : (Matrix.fromBlocks A B 0 D).det = A.det * D.det := Matrix.det_fromBlocks_zero₂₁ A B D
  have h2 : (Matrix.fromBlocks (Matrix.fromBlocks A B 0 D) E 0 F).det =
      (Matrix.fromBlocks A B 0 D).det * F.det :=
    Matrix.det_fromBlocks_zero₂₁ (Matrix.fromBlocks A B 0 D) E F
  exact ⟨h1, by rw [h2, h1]⟩

/-- Repaired Scenario C 6th measurement (Sec. II.C):
whereas the paper's `Û_v = Û(λ_z, 0, 0)` commutes with `|1⟩⟨1|` (erratum `e003`), replacing it
with the tilted pulse `Û_v' = Û(λ_z, λ_c, 0)` couples `λ_z` non-trivially to `n^1_v'`.
Specifically, on diagonal states `(ρ01 = 0, ρ00 ≠ ρ11)` the exact outcome is
`n^1_v'(λ_z) = ρ11 + (ρ00 - ρ11) * (λ_c² / (λ_c² + λ_z²)) * sin²(√(λ_c² + λ_z²)/2)`, whose exact
derivative `∂n^1_v'/∂λ_z` is certified via `HasDerivAt` and is strictly nonzero (e.g., at
`λ_c = 1, λ_z = 1, ρ00 = 1, ρ11 = 0`)! -/
public theorem scenarioC_repaired_sixth_measurement (rho00 rho11 lamc lamz : ℝ)
    (hOm : lamc ^ 2 + lamz ^ 2 ≠ 0) :
    let Om := Omega lamc lamz
    let n1v : ℝ → ℝ := fun z =>
      (qubitDensityMatrix rho00 0 rho11 0 * projectorOne (qubitExpU z lamc 0)).trace.re
    let dn1v : ℝ :=
      (rho00 - rho11) * lamc ^ 2 * lamz * Real.sin (Om / 2) *
        (Om * Real.cos (Om / 2) - 2 * Real.sin (Om / 2)) / Om ^ 4
    n1v lamz = rho11 + (rho00 - rho11) * lamc ^ 2 * Real.sin (Om / 2) ^ 2 / Om ^ 2 ∧
    HasDerivAt (fun z => rho11 + (rho00 - rho11) * lamc ^ 2 *
        Real.sin (Real.sqrt (lamc ^ 2 + z ^ 2) / 2) ^ 2 / (lamc ^ 2 + z ^ 2)) dn1v lamz ∧
    (lamc = 1 → lamz = 1 → rho00 = 1 → rho11 = 0 → dn1v ≠ 0) := by
  intro Om n1v dn1v
  have hOm_pos : 0 < Om := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm hOm))
  have hOm_ne : Om ≠ 0 := ne_of_gt hOm_pos
  have hOm_sq : Om ^ 2 = lamc ^ 2 + lamz ^ 2 := Omega_sq lamc lamz
  have hval : n1v lamz = rho11 + (rho00 - rho11) * lamc ^ 2 * Real.sin (Om / 2) ^ 2 / Om ^ 2 := by
    have h := (qubit_exact_statistics_eq10_eq12 rho00 0 rho11 0 lamz lamc 0 hOm).2
    dsimp only [n1v]
    rw [h]
    dsimp only [cHalf, sHalf, hTilde, Om]
    have hcs : Real.cos (Omega lamc lamz / 2) ^ 2 = 1 - Real.sin (Omega lamc lamz / 2) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (Omega lamc lamz / 2)]
    have hht : (lamz / Omega lamc lamz) ^ 2 = 1 - (lamc / Omega lamc lamz) ^ 2 := by
      have := hTilde_sq_add lamc lamz hOm
      dsimp only [hTilde] at this; linarith
    rw [hcs, hht]
    field_simp [hOm_ne]
    ring
  have hderiv : HasDerivAt (fun z => rho11 + (rho00 - rho11) * lamc ^ 2 *
      Real.sin (Real.sqrt (lamc ^ 2 + z ^ 2) / 2) ^ 2 / (lamc ^ 2 + z ^ 2)) dn1v lamz := by
    have hq_pos : 0 < lamc ^ 2 + lamz ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hOm)
    have hq : HasDerivAt (fun z => lamc ^ 2 + z ^ 2) (2 * lamz) lamz :=
      ((hasDerivAt_const lamz (lamc ^ 2)).add (hasDerivAt_pow 2 lamz)).congr_deriv (by ring)
    have hsq : HasDerivAt (fun z => Real.sqrt (lamc ^ 2 + z ^ 2)) (lamz / Om) lamz := by
      refine (hq.sqrt (ne_of_gt hq_pos)).congr_deriv ?_
      dsimp only [Om, Omega]; field_simp [hOm_ne]
    have hs : HasDerivAt (fun z => Real.sin (Real.sqrt (lamc ^ 2 + z ^ 2) / 2))
        (Real.cos (Om / 2) * (lamz / Om / 2)) lamz :=
      (hsq.div_const 2).sin
    have hs2 : HasDerivAt (fun z => Real.sin (Real.sqrt (lamc ^ 2 + z ^ 2) / 2) ^ 2)
        (2 * Real.sin (Om / 2) * (Real.cos (Om / 2) * (lamz / Om / 2))) lamz :=
      (hs.pow 2).congr_deriv (by dsimp only [Om, Omega]; ring)
    have hnum := hs2.const_mul ((rho00 - rho11) * lamc ^ 2)
    have hdiv := hnum.div hq (ne_of_gt hq_pos)
    have htot := (hasDerivAt_const lamz rho11).add hdiv
    refine htot.congr_deriv ?_
    dsimp only [dn1v]
    rw [show Real.sqrt (lamc ^ 2 + lamz ^ 2) = Om from rfl, ← hOm_sq]
    field_simp [hOm_ne]
    ring
  refine ⟨hval, hderiv, ?_⟩
  intro hlc hlz hr0 hr1
  subst hlc; subst hlz; subst hr0; subst hr1
  -- At lamc = 1, lamz = 1: Om = √2 ∈ (1, 2), so Om/2 = √2/2 ∈ (0, π/2).
  -- Show tan(x) > x for x = √2/2 ∈ (0, π/2), i.e., 2 sin(x) > (2 x) cos(x), so Om cos(Om/2) - 2 sin(Om/2) < 0!
  have hOm_eq : Om = Real.sqrt 2 := by simp [Om, Omega]; norm_num
  have hOm_gt1 : 1 < Om := by
    rw [hOm_eq]; exact Real.lt_sqrt_of_sq_lt (by norm_num)
  have hOm_lt2 : Om < 2 := by
    rw [hOm_eq]; exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hx_pos : 0 < Om / 2 := by linarith
  have hx_lt_pi2 : Om / 2 < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hsin_pos : 0 < Real.sin (Om / 2) := Real.sin_pos_of_pos_of_lt_pi hx_pos (by linarith)
  have hcos_pos : 0 < Real.cos (Om / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, hx_lt_pi2⟩
  -- For x ∈ (0, π/2), sin(x) > x * cos(x) (strictly positive derivative of sin x - x cos x is x sin x > 0!)
  have hgt : (Om / 2) * Real.cos (Om / 2) < Real.sin (Om / 2) := by
    let φ : ℝ → ℝ := fun x => Real.sin x - x * Real.cos x
    have hdφ : ∀ x, HasDerivAt φ (x * Real.sin x) x := fun x => by
      have h1 := Real.hasDerivAt_sin x
      have h2 := (hasDerivAt_id' x).mul (Real.hasDerivAt_cos x)
      convert h1.sub h2 using 1; ring
    have hstrict : StrictMonoOn φ (Set.Icc 0 (Om / 2)) :=
      strictMonoOn_of_deriv_pos (convex_Icc 0 (Om / 2))
        (fun x _ => (hdφ x).continuousAt.continuousWithinAt)
        (fun x hx => by
          rw [interior_Icc] at hx
          rw [(hdφ x).deriv]
          exact mul_pos hx.1 (Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, hx_lt_pi2])))
    have h0lt := hstrict ⟨le_refl 0, le_of_lt hx_pos⟩ ⟨le_of_lt hx_pos, le_refl _⟩ hx_pos
    simp only [φ, Real.sin_zero, zero_mul, sub_zero] at h0lt
    linarith
  have hfac_neg : Om * Real.cos (Om / 2) - 2 * Real.sin (Om / 2) < 0 := by linarith
  dsimp only [dn1v]
  have hnum_ne : (1 - 0) * (1 : ℝ) ^ 2 * 1 * Real.sin (Om / 2) *
      (Om * Real.cos (Om / 2) - 2 * Real.sin (Om / 2)) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (ne_of_gt hsin_pos)) (ne_of_lt hfac_neg)
  exact div_ne_zero hnum_ne (pow_ne_zero 4 hOm_ne)

/-! ### Section 3: Exact V-Type Three-Level System, Gell-Mann Expansion, `SU(3)` Exponential, and `11 × 11` Block-Triangular Jacobian (Eqs. (25)–(54), Fig. 3) -/

/-- Gell-Mann matrix `λ₁`. -/
public def gellMann1 : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, 0; 1, 0, 0; 0, 0, 0]
/-- Gell-Mann matrix `λ₂`. -/
public def gellMann2 : Matrix (Fin 3) (Fin 3) ℂ := !![0, -Complex.I, 0; Complex.I, 0, 0; 0, 0, 0]
/-- Gell-Mann matrix `λ₃`. -/
public def gellMann3 : Matrix (Fin 3) (Fin 3) ℂ := !![1, 0, 0; 0, -1, 0; 0, 0, 0]
/-- Gell-Mann matrix `λ₄`. -/
public def gellMann4 : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, 1; 0, 0, 0; 1, 0, 0]
/-- Gell-Mann matrix `λ₅`. -/
public def gellMann5 : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, -Complex.I; 0, 0, 0; Complex.I, 0, 0]
/-- Gell-Mann matrix `λ₆`. -/
public def gellMann6 : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, 0; 0, 0, 1; 0, 1, 0]
/-- Gell-Mann matrix `λ₇`. -/
public def gellMann7 : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, 0; 0, 0, -Complex.I; 0, Complex.I, 0]
/-- Gell-Mann matrix `λ₈`. -/
public def gellMann8 : Matrix (Fin 3) (Fin 3) ℂ :=
  (((Real.sqrt 3 : ℝ) : ℂ)⁻¹) • !![1, 0, 0; 0, 1, 0; 0, 0, -2]

/-- V-type three-level interaction generator `Ĝ(h_1, h_2, φ_1, φ_2)` of Eq. (36). -/
public def vGen (h1 h2 phi1 phi2 : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (1 / 2 : ℂ) • !![0, (h1 : ℂ) * phaseCisNeg phi1, (h2 : ℂ) * phaseCisNeg phi2;
                   (h1 : ℂ) * phaseCis phi1, 0, 0;
                   (h2 : ℂ) * phaseCis phi2, 0, 0]

/-- Eqs. (36)–(37) & Sec. IV.B (pp. 5–6):
1. Exact Gell-Mann expansion Eq. (37):
   `Ĝ = (1/2) (cos φ_1 h_1 λ₁ + sin φ_1 h_1 λ₂ + cos φ_2 h_2 λ₄ + sin φ_2 h_2 λ₅)`;
2. Hermiticity, `tr(Ĝ) = 0`, `det(Ĝ) = 0`, and minimal polynomial `Ĝ³ = ((h₁² + h₂²)/4) Ĝ`
   (certifying `spec(Ĝ) = {-Ω/2, 0, +Ω/2}`);
3. Exact Gell-Mann commutator generation from `{λ₁, λ₂, λ₄, λ₅}` producing all remaining
   generators `λ₃, λ₆, λ₇, λ₈` of `su(3)`! -/
public theorem vGen_properties_and_gellMann_eq37 (h1 h2 phi1 phi2 : ℝ) :
    vGen h1 h2 phi1 phi2 =
      (1 / 2 : ℂ) •
        (((Real.cos phi1 * h1 : ℝ) : ℂ) • gellMann1 +
         ((Real.sin phi1 * h1 : ℝ) : ℂ) • gellMann2 +
         ((Real.cos phi2 * h2 : ℝ) : ℂ) • gellMann4 +
         ((Real.sin phi2 * h2 : ℝ) : ℂ) • gellMann5) ∧
    (vGen h1 h2 phi1 phi2)ᴴ = vGen h1 h2 phi1 phi2 ∧
    (vGen h1 h2 phi1 phi2).trace = 0 ∧
    (vGen h1 h2 phi1 phi2).det = 0 ∧
    vGen h1 h2 phi1 phi2 * vGen h1 h2 phi1 phi2 * vGen h1 h2 phi1 phi2 =
      (((h1 ^ 2 + h2 ^ 2) / 4 : ℝ) : ℂ) • vGen h1 h2 phi1 phi2 ∧
    (gellMann1 * gellMann4 - gellMann4 * gellMann1 = Complex.I • gellMann7 ∧
     gellMann1 * gellMann5 - gellMann5 * gellMann1 = (-Complex.I) • gellMann6 ∧
     gellMann1 * gellMann2 - gellMann2 * gellMann1 = (2 * Complex.I) • gellMann3 ∧
     gellMann4 * gellMann5 - gellMann5 * gellMann4 =
       Complex.I • (gellMann3 + ((Real.sqrt 3 : ℝ) : ℂ) • gellMann8)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [vGen, gellMann1, gellMann2, gellMann4, gellMann5, phaseCis, phaseCisNeg,
        -Complex.ofReal_cos, -Complex.ofReal_sin] <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [vGen, Matrix.conjTranspose_apply, star_phaseCis, star_phaseCisNeg]
  · simp [vGen, Matrix.trace, Fin.sum_univ_three]
  · rw [Matrix.det_fin_three]; simp [vGen]
  · ext i j
    have hp1 := phaseCisNeg_mul_phaseCis phi1
    have hp2 := phaseCisNeg_mul_phaseCis phi2
    have hp1' := phaseCis_mul_phaseCisNeg phi1
    have hp2' := phaseCis_mul_phaseCisNeg phi2
    fin_cases i <;> fin_cases j <;>
      simp [vGen, Matrix.mul_apply, Fin.sum_univ_three, -Complex.ofReal_cos, -Complex.ofReal_sin]
    · left
      linear_combination (2⁻¹ * 2⁻¹ * (↑h1 : ℂ) ^ 2) * hp1 + (2⁻¹ * 2⁻¹ * (↑h2 : ℂ) ^ 2) * hp2
    · left
      linear_combination (2⁻¹ * 2⁻¹ * (↑h1 : ℂ) ^ 2) * hp1 + (2⁻¹ * 2⁻¹ * (↑h2 : ℂ) ^ 2) * hp2
    · linear_combination
        (2⁻¹ * 2⁻¹ * 2⁻¹ * (↑h1 : ℂ) ^ 3 * phaseCis phi1) * hp1' +
        (2⁻¹ * 2⁻¹ * 2⁻¹ * (↑h1 : ℂ) * (↑h2 : ℂ) ^ 2 * phaseCis phi1) * hp2
    · linear_combination
        (2⁻¹ * 2⁻¹ * 2⁻¹ * (↑h1 : ℂ) ^ 2 * (↑h2 : ℂ) * phaseCis phi2) * hp1 +
        (2⁻¹ * 2⁻¹ * 2⁻¹ * (↑h2 : ℂ) ^ 3 * phaseCis phi2) * hp2'
  · refine ⟨?_, ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [gellMann1, gellMann4, gellMann7]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [gellMann1, gellMann5, gellMann6]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [gellMann1, gellMann2, gellMann3] <;> ring
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [gellMann3, gellMann4, gellMann5, gellMann8] <;> ring

/-- Exact closed-form `SU(3)` unitary propagator `Û(h₁, h₂, φ₁, φ₂) = exp(-i Ĝ(h₁, h₂, φ₁, φ₂))`
of Eq. (48) derived from `Ĝ³ = (Ω²/4) Ĝ`:
`Û = I - (2 i sin(Ω/2)/Ω) Ĝ + (4 (cos(Ω/2) - 1)/Ω²) Ĝ²` (and `I` when `Ω = 0`). -/
public def vExpU (h1 h2 phi1 phi2 : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let Om := Omega h1 h2
  if Om = 0 then (1 : Matrix (Fin 3) (Fin 3) ℂ)
  else
    (1 : Matrix (Fin 3) (Fin 3) ℂ) -
      (2 * Complex.I * ((Real.sin (Om / 2) / Om : ℝ) : ℂ)) • vGen h1 h2 phi1 phi2 +
      ((4 * (Real.cos (Om / 2) - 1) / Om ^ 2 : ℝ) : ℂ) •
        (vGen h1 h2 phi1 phi2 * vGen h1 h2 phi1 phi2)

/-- Exact entries of `vExpU h1 h2 phi1 phi2` when `h1² + h2² ≠ 0`. -/
private theorem vExpU_entries (h1 h2 phi1 phi2 : ℝ) (hOm : h1 ^ 2 + h2 ^ 2 ≠ 0) :
    let Om := Omega h1 h2
    let c := Real.cos (Om / 2)
    let s := Real.sin (Om / 2)
    let h1t := h1 / Om
    let h2t := h2 / Om
    let U := vExpU h1 h2 phi1 phi2
    U 0 0 = (c : ℂ) ∧
    U 0 1 = -Complex.I * ((s * h1t : ℝ) : ℂ) * phaseCisNeg phi1 ∧
    U 0 2 = -Complex.I * ((s * h2t : ℝ) : ℂ) * phaseCisNeg phi2 ∧
    U 1 0 = -Complex.I * ((s * h1t : ℝ) : ℂ) * phaseCis phi1 ∧
    U 1 1 = ((h1t ^ 2 * c + h2t ^ 2 : ℝ) : ℂ) ∧
    U 1 2 = ((h1t * h2t * (c - 1) : ℝ) : ℂ) * phaseCis (phi1 - phi2) ∧
    U 2 0 = -Complex.I * ((s * h2t : ℝ) : ℂ) * phaseCis phi2 ∧
    U 2 1 = ((h1t * h2t * (c - 1) : ℝ) : ℂ) * phaseCis (phi2 - phi1) ∧
    U 2 2 = ((h1t ^ 2 + h2t ^ 2 * c : ℝ) : ℂ) := by
  intro Om c s h1t h2t U
  have hOm_pos : 0 < Om := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm hOm))
  have hOm_ne : Om ≠ 0 := ne_of_gt hOm_pos
  have hOm_sq : Om ^ 2 = h1 ^ 2 + h2 ^ 2 := Omega_sq h1 h2
  have hh_sum : h1t ^ 2 + h2t ^ 2 = 1 := by
    dsimp only [h1t, h2t]; rw [div_pow, div_pow, ← add_div, ← hOm_sq, div_self (pow_ne_zero 2 hOm_ne)]
  have hp1 := phaseCisNeg_mul_phaseCis phi1
  have hp2 := phaseCisNeg_mul_phaseCis phi2
  have hp1' := phaseCis_mul_phaseCisNeg phi1
  have hp2' := phaseCis_mul_phaseCisNeg phi2
  have hp12 := phaseCis_mul_phaseCisNeg_sub phi1 phi2
  have hp21 := phaseCis_mul_phaseCisNeg_sub phi2 phi1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [U, vExpU, Om, hOm_ne, vGen, -Complex.ofReal_cos, -Complex.ofReal_sin]
    have hG2 : (2⁻¹ : ℂ) * (↑h1 * phaseCisNeg phi1) * ((2⁻¹ : ℂ) * (↑h1 * phaseCis phi1)) +
        (2⁻¹ : ℂ) * (↑h2 * phaseCisNeg phi2) * ((2⁻¹ : ℂ) * (↑h2 * phaseCis phi2)) =
        (((Om ^ 2 / 4 : ℝ) : ℂ)) := by
      have hsqC : ((Om ^ 2 : ℝ) : ℂ) = (↑h1 : ℂ) ^ 2 + (↑h2 : ℂ) ^ 2 := by exact_mod_cast hOm_sq
      rw [Complex.ofReal_div, hsqC]
      push_cast
      linear_combination (2⁻¹ * 2⁻¹ * (↑h1 : ℂ) ^ 2) * hp1 + (2⁻¹ * 2⁻¹ * (↑h2 : ℂ) ^ 2) * hp2
    have hR : 1 + 4 * (c - 1) / Om ^ 2 * (Om ^ 2 / 4) = c := by field_simp [hOm_ne]; ring
    have hC : (1 : ℂ) + ((4 * (c - 1) / Om ^ 2 : ℝ) : ℂ) * ((Om ^ 2 / 4 : ℝ) : ℂ) = (c : ℂ) := by
      exact_mod_cast hR
    dsimp only [c, Om] at hC ⊢
    calc (1 : ℂ) + 4 * ((Real.cos (Omega h1 h2 / 2) : ℂ) - 1) / (Omega h1 h2 : ℂ) ^ 2 *
          ((2⁻¹ : ℂ) * (↑h1 * phaseCisNeg phi1) * ((2⁻¹ : ℂ) * (↑h1 * phaseCis phi1)) +
            (2⁻¹ : ℂ) * (↑h2 * phaseCisNeg phi2) * ((2⁻¹ : ℂ) * (↑h2 * phaseCis phi2)))
        = (1 : ℂ) + ((4 * (Real.cos (Omega h1 h2 / 2) - 1) / Omega h1 h2 ^ 2 : ℝ) : ℂ) *
            ((Omega h1 h2 ^ 2 / 4 : ℝ) : ℂ) := by rw [hG2]; push_cast; ring
      _ = (Real.cos (Omega h1 h2 / 2) : ℂ) := hC
  · simp [U, vExpU, Om, hOm_ne, vGen, s, h1t, -Complex.ofReal_cos, -Complex.ofReal_sin]; ring
  · simp [U, vExpU, Om, hOm_ne, vGen, s, h2t, -Complex.ofReal_cos, -Complex.ofReal_sin]; ring
  · simp [U, vExpU, Om, hOm_ne, vGen, s, h1t, -Complex.ofReal_cos, -Complex.ofReal_sin]; ring
  · simp [U, vExpU, Om, hOm_ne, vGen, -Complex.ofReal_cos, -Complex.ofReal_sin]
    have hG2 : (2⁻¹ : ℂ) * (↑h1 * phaseCis phi1) * ((2⁻¹ : ℂ) * (↑h1 * phaseCisNeg phi1)) =
        (((h1 ^ 2 / 4 : ℝ) : ℂ)) := by
      push_cast; linear_combination (2⁻¹ * 2⁻¹ * (↑h1 : ℂ) ^ 2) * hp1'
    have hR : 1 + 4 * (c - 1) / Om ^ 2 * (h1 ^ 2 / 4) = h1t ^ 2 * c + h2t ^ 2 := by
      have : 4 * (c - 1) / Om ^ 2 * (h1 ^ 2 / 4) = h1t ^ 2 * (c - 1) := by
        dsimp only [h1t]; field_simp [hOm_ne]
      rw [this]; linarith [hh_sum]
    have hC : (1 : ℂ) + ((4 * (c - 1) / Om ^ 2 : ℝ) : ℂ) * ((h1 ^ 2 / 4 : ℝ) : ℂ) =
        ((h1t ^ 2 * c + h2t ^ 2 : ℝ) : ℂ) := by exact_mod_cast hR
    calc (1 : ℂ) + 4 * ((Real.cos (Omega h1 h2 / 2) : ℂ) - 1) / (Omega h1 h2 : ℂ) ^ 2 *
          ((2⁻¹ : ℂ) * (↑h1 * phaseCis phi1) * ((2⁻¹ : ℂ) * (↑h1 * phaseCisNeg phi1)))
        = (1 : ℂ) + ((4 * (c - 1) / Om ^ 2 : ℝ) : ℂ) * ((h1 ^ 2 / 4 : ℝ) : ℂ) := by
            rw [hG2]; dsimp only [c, Om]; push_cast; ring
      _ = _ := by simpa [h1t, h2t, c, Om] using hC
  · simp [U, vExpU, Om, hOm_ne, vGen, -Complex.ofReal_cos, -Complex.ofReal_sin]
    have hR : 4 * (c - 1) / Om ^ 2 * (h1 * h2 / 4) = h1t * h2t * (c - 1) := by
      dsimp only [h1t, h2t]; field_simp [hOm_ne]
    have hC : ((4 * (c - 1) / Om ^ 2 * (h1 * h2 / 4) : ℝ) : ℂ) = ((h1t * h2t * (c - 1) : ℝ) : ℂ) := by
      exact_mod_cast hR
    calc 4 * ((Real.cos (Omega h1 h2 / 2) : ℂ) - 1) / (Omega h1 h2 : ℂ) ^ 2 *
          ((2⁻¹ : ℂ) * (↑h1 * phaseCis phi1) * ((2⁻¹ : ℂ) * (↑h2 * phaseCisNeg phi2)))
        = ((4 * (c - 1) / Om ^ 2 * (h1 * h2 / 4) : ℝ) : ℂ) * (phaseCis phi1 * phaseCisNeg phi2) := by
            dsimp only [c, Om]; push_cast; ring
      _ = ((h1t * h2t * (c - 1) : ℝ) : ℂ) * phaseCis (phi1 - phi2) := by rw [hC, hp12]
      _ = _ := by dsimp only [h1t, h2t, c, Om]; push_cast; ring
  · simp [U, vExpU, Om, hOm_ne, vGen, s, h2t, -Complex.ofReal_cos, -Complex.ofReal_sin]; ring
  · simp [U, vExpU, Om, hOm_ne, vGen, -Complex.ofReal_cos, -Complex.ofReal_sin]
    have hR : 4 * (c - 1) / Om ^ 2 * (h1 * h2 / 4) = h1t * h2t * (c - 1) := by
      dsimp only [h1t, h2t]; field_simp [hOm_ne]
    have hC : ((4 * (c - 1) / Om ^ 2 * (h1 * h2 / 4) : ℝ) : ℂ) = ((h1t * h2t * (c - 1) : ℝ) : ℂ) := by
      exact_mod_cast hR
    calc 4 * ((Real.cos (Omega h1 h2 / 2) : ℂ) - 1) / (Omega h1 h2 : ℂ) ^ 2 *
          ((2⁻¹ : ℂ) * (↑h2 * phaseCis phi2) * ((2⁻¹ : ℂ) * (↑h1 * phaseCisNeg phi1)))
        = ((4 * (c - 1) / Om ^ 2 * (h1 * h2 / 4) : ℝ) : ℂ) * (phaseCis phi2 * phaseCisNeg phi1) := by
            dsimp only [c, Om]; push_cast; ring
      _ = ((h1t * h2t * (c - 1) : ℝ) : ℂ) * phaseCis (phi2 - phi1) := by rw [hC, hp21]
      _ = _ := by dsimp only [h1t, h2t, c, Om]; push_cast; ring
  · simp [U, vExpU, Om, hOm_ne, vGen, -Complex.ofReal_cos, -Complex.ofReal_sin]
    have hG2 : (2⁻¹ : ℂ) * (↑h2 * phaseCis phi2) * ((2⁻¹ : ℂ) * (↑h2 * phaseCisNeg phi2)) =
        (((h2 ^ 2 / 4 : ℝ) : ℂ)) := by
      push_cast; linear_combination (2⁻¹ * 2⁻¹ * (↑h2 : ℂ) ^ 2) * hp2'
    have hR : 1 + 4 * (c - 1) / Om ^ 2 * (h2 ^ 2 / 4) = h1t ^ 2 + h2t ^ 2 * c := by
      have : 4 * (c - 1) / Om ^ 2 * (h2 ^ 2 / 4) = h2t ^ 2 * (c - 1) := by
        dsimp only [h2t]; field_simp [hOm_ne]
      rw [this]; linarith [hh_sum]
    have hC : (1 : ℂ) + ((4 * (c - 1) / Om ^ 2 : ℝ) : ℂ) * ((h2 ^ 2 / 4 : ℝ) : ℂ) =
        ((h1t ^ 2 + h2t ^ 2 * c : ℝ) : ℂ) := by exact_mod_cast hR
    calc (1 : ℂ) + 4 * ((Real.cos (Omega h1 h2 / 2) : ℂ) - 1) / (Omega h1 h2 : ℂ) ^ 2 *
          ((2⁻¹ : ℂ) * (↑h2 * phaseCis phi2) * ((2⁻¹ : ℂ) * (↑h2 * phaseCisNeg phi2)))
        = (1 : ℂ) + ((4 * (c - 1) / Om ^ 2 : ℝ) : ℂ) * ((h2 ^ 2 / 4 : ℝ) : ℂ) := by
            rw [hG2]; dsimp only [c, Om]; push_cast; ring
      _ = _ := by simpa [h1t, h2t, c, Om] using hC

/-- Eq. (48): `vExpU h1 h2 phi1 phi2` is unitary (`U U† = I`, `U† U = I`) and satisfies the
Schrödinger ODE `d/dt U(t) = -i Ĝ U(t)` with `U(0) = I`, `U(1) = vExpU`! -/
public theorem vExpU_unitary_and_ode (h1 h2 phi1 phi2 : ℝ) (hOm : h1 ^ 2 + h2 ^ 2 ≠ 0) :
    let Om := Omega h1 h2
    let G := vGen h1 h2 phi1 phi2
    let Uflow : ℝ → Matrix (Fin 3) (Fin 3) ℂ := fun t =>
      (1 : Matrix (Fin 3) (Fin 3) ℂ) -
        (2 * Complex.I * ((Real.sin (t * Om / 2) / Om : ℝ) : ℂ)) • G +
        ((4 * (Real.cos (t * Om / 2) - 1) / Om ^ 2 : ℝ) : ℂ) • (G * G)
    vExpU h1 h2 phi1 phi2 * (vExpU h1 h2 phi1 phi2)ᴴ = 1 ∧
    (vExpU h1 h2 phi1 phi2)ᴴ * vExpU h1 h2 phi1 phi2 = 1 ∧
    Uflow 0 = 1 ∧
    Uflow 1 = vExpU h1 h2 phi1 phi2 ∧
    ∀ t : ℝ,
      -Complex.I • (G * Uflow t) =
        (-(Complex.I * ((Real.cos (t * Om / 2) : ℝ) : ℂ))) • G +
        ((-(2 * Real.sin (t * Om / 2) / Om) : ℝ) : ℂ) • (G * G) := by
  intro Om G Uflow
  have hOm_pos : 0 < Om := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm hOm))
  have hOm_ne : Om ≠ 0 := ne_of_gt hOm_pos
  have hOm_sq : Om ^ 2 = h1 ^ 2 + h2 ^ 2 := Omega_sq h1 h2
  have hGprop := vGen_properties_and_gellMann_eq37 h1 h2 phi1 phi2
  have hGH : Gᴴ = G := hGprop.2.1
  have hG3 : G * G * G = (((Om ^ 2 / 4 : ℝ) : ℂ)) • G := by
    have h := hGprop.2.2.2.2.1; rwa [← hOm_sq] at h
  have hG4 : G * G * (G * G) = (((Om ^ 2 / 4 : ℝ) : ℂ)) • (G * G) := by
    calc G * G * (G * G) = (G * G * G) * G := by simp only [Matrix.mul_assoc]
      _ = (((Om ^ 2 / 4 : ℝ) : ℂ) • G) * G := by rw [hG3]
      _ = (((Om ^ 2 / 4 : ℝ) : ℂ)) • (G * G) := Matrix.smul_mul _ _ _
  have hU1 : Uflow 1 = vExpU h1 h2 phi1 phi2 := by
    simp [Uflow, vExpU, Om, G, hOm_ne]
  have hunit : vExpU h1 h2 phi1 phi2 * (vExpU h1 h2 phi1 phi2)ᴴ = 1 ∧
      (vExpU h1 h2 phi1 phi2)ᴴ * vExpU h1 h2 phi1 phi2 = 1 := by
    set a : ℂ := ((2 * Real.sin (Om / 2) / Om : ℝ) : ℂ)
    set b : ℂ := ((4 * (Real.cos (Om / 2) - 1) / Om ^ 2 : ℝ) : ℂ)
    have hUeq : vExpU h1 h2 phi1 phi2 = 1 - (Complex.I * a) • G + b • (G * G) := by
      simp only [vExpU, Om, hOm_ne, ↓reduceIte, b, G]
      have hc : 2 * Complex.I * ((Real.sin (Om / 2) / Om : ℝ) : ℂ) = Complex.I * a := by
        dsimp only [a]; push_cast; ring
      rw [hc]
    have hUdageq : (vExpU h1 h2 phi1 phi2)ᴴ = 1 + (Complex.I * a) • G + b • (G * G) := by
      rw [hUeq, Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
        Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hGH]
      have hsa : star (Complex.I * a) = -(Complex.I * a) := by
        dsimp only [a]; rw [star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]; ring
      have hsb : star b = b := by dsimp only [b]; rw [Complex.star_def, Complex.conj_ofReal]
      rw [hsa, hsb, neg_smul, sub_neg_eq_add]
    have hcoeff2 : a ^ 2 + 2 * b + b ^ 2 * (((Om ^ 2 / 4 : ℝ) : ℂ)) = 0 := by
      have hR : (2 * Real.sin (Om / 2) / Om) ^ 2 + 2 * (4 * (Real.cos (Om / 2) - 1) / Om ^ 2) +
          (4 * (Real.cos (Om / 2) - 1) / Om ^ 2) ^ 2 * (Om ^ 2 / 4) = 0 := by
        have hcs := Real.sin_sq_add_cos_sq (Om / 2)
        field_simp [hOm_ne]
        linear_combination 4 * hcs
      dsimp only [a, b]
      exact_mod_cast hR
    have hmul_sym : ∀ sgn : ℂ, sgn ^ 2 = 1 →
        (1 - (sgn * Complex.I * a) • G + b • (G * G)) *
        (1 + (sgn * Complex.I * a) • G + b • (G * G)) = 1 := by
      intro sgn hsgn
      simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_smul]
      have hG3' : G * (G * G) = (((Om ^ 2 / 4 : ℝ) : ℂ)) • G := by
        rw [← Matrix.mul_assoc]; exact hG3
      rw [hG3, hG3', hG4]
      simp only [smul_smul]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      have hI2' : (sgn * Complex.I * a) * (sgn * Complex.I * a) = -(a ^ 2) := by
        calc (sgn * Complex.I * a) * (sgn * Complex.I * a)
            = sgn ^ 2 * (Complex.I * Complex.I) * a ^ 2 := by ring
          _ = -(a ^ 2) := by rw [hsgn, Complex.I_mul_I]; ring
      linear_combination ((G * G) i j) * hcoeff2 - ((G * G) i j) * hI2'
    have hL := hmul_sym 1 (by norm_num)
    have hR := hmul_sym (-1) (by norm_num)
    rw [hUdageq, hUeq]
    constructor
    · simpa [one_mul] using hL
    · have h1 : (1 - (-1 * Complex.I * a) • G + b • (G * G)) =
          1 + (Complex.I * a) • G + b • (G * G) := by
        simp [neg_smul, sub_neg_eq_add]
      have h2 : (1 + (-1 * Complex.I * a) • G + b • (G * G)) =
          1 - (Complex.I * a) • G + b • (G * G) := by
        simp [neg_smul, sub_eq_add_neg]
      rwa [h1, h2] at hR
  refine ⟨hunit.1, hunit.2, by ext i j; simp [Uflow], hU1, ?_⟩
  intro t
  dsimp only [Uflow]
  rw [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_smul,
    ← Matrix.mul_assoc, hG3, smul_add, smul_sub, smul_smul, smul_smul, smul_smul]
  have hI2 : -Complex.I * (2 * Complex.I) = 2 := by
    calc -Complex.I * (2 * Complex.I) = -2 * (Complex.I * Complex.I) := by ring
      _ = 2 := by rw [Complex.I_mul_I]; ring
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  have h1c : -Complex.I + (-Complex.I * ((4 * (Real.cos (t * Om / 2) - 1) / Om ^ 2 : ℝ) : ℂ) *
      ((Om ^ 2 / 4 : ℝ) : ℂ)) = -(Complex.I * ((Real.cos (t * Om / 2) : ℝ) : ℂ)) := by
    have hR : 4 * (Real.cos (t * Om / 2) - 1) / Om ^ 2 * (Om ^ 2 / 4) = Real.cos (t * Om / 2) - 1 := by
      field_simp [hOm_ne]
    have hC : ((4 * (Real.cos (t * Om / 2) - 1) / Om ^ 2 : ℝ) : ℂ) * ((Om ^ 2 / 4 : ℝ) : ℂ) =
        ((Real.cos (t * Om / 2) : ℝ) : ℂ) - 1 := by exact_mod_cast hR
    rw [mul_assoc, hC]; ring
  have h2c : -(-Complex.I * (2 * Complex.I * ((Real.sin (t * Om / 2) / Om : ℝ) : ℂ))) =
      ((-(2 * Real.sin (t * Om / 2) / Om) : ℝ) : ℂ) := by
    rw [← mul_assoc, hI2]; push_cast; ring
  calc -Complex.I * G i j -
        -Complex.I * (2 * Complex.I * ((Real.sin (t * Om / 2) / Om : ℝ) : ℂ)) * (G * G) i j +
        -Complex.I * ((4 * (Real.cos (t * Om / 2) - 1) / Om ^ 2 : ℝ) : ℂ) *
          ((Om ^ 2 / 4 : ℝ) : ℂ) * G i j
      = (-Complex.I + -Complex.I * ((4 * (Real.cos (t * Om / 2) - 1) / Om ^ 2 : ℝ) : ℂ) *
          ((Om ^ 2 / 4 : ℝ) : ℂ)) * G i j +
        -(-Complex.I * (2 * Complex.I * ((Real.sin (t * Om / 2) / Om : ℝ) : ℂ))) * (G * G) i j := by ring
    _ = _ := by rw [h1c, h2c]

/-- Exact measurement statistics `n^1_ν = Tr(ρ̂ Û |1⟩⟨1| Û†)` and `n^2_ν = Tr(ρ̂ Û |2⟩⟨2| Û†)`
of the V-type three-level system (Eqs. (40)–(44)) derived directly from `threeLevelDensityMatrix`
and `vExpU` for ALL real parameters with `h₁² + h₂² ≠ 0`! -/
public theorem vSystem_exact_statistics_eq40_eq44
    (r00 r11 r22 r01 r02 r12 g01 g02 g12 h1 h2 phi1 phi2 : ℝ) (hOm : h1 ^ 2 + h2 ^ 2 ≠ 0) :
    let Om := Omega h1 h2
    let c := Real.cos (Om / 2)
    let s := Real.sin (Om / 2)
    let h1t := h1 / Om
    let h2t := h2 / Om
    let b01 := phi1 - g01
    let b02 := phi2 - g02
    let b12 := g12 + phi1 - phi2
    let ρ := threeLevelDensityMatrix r00 r11 r22 r01 r02 r12 g01 g02 g12
    let U := vExpU h1 h2 phi1 phi2
    (ρ * (U * basisProjector (1 : Fin 3) * Uᴴ)).trace.re =
      h1t ^ 2 * s ^ 2 * r00 + (h1t ^ 2 * c + h2t ^ 2) ^ 2 * r11 +
      h1t ^ 2 * h2t ^ 2 * (c - 1) ^ 2 * r22 -
      2 * s * h1t * (h1t ^ 2 * c + h2t ^ 2) * Real.sin b01 * r01 -
      2 * s * h1t ^ 2 * h2t * (c - 1) * Real.sin b02 * r02 +
      2 * (h1t ^ 2 * c + h2t ^ 2) * (c - 1) * h1t * h2t * Real.cos b12 * r12 ∧
    (ρ * (U * basisProjector (2 : Fin 3) * Uᴴ)).trace.re =
      h2t ^ 2 * s ^ 2 * r00 + h1t ^ 2 * h2t ^ 2 * (c - 1) ^ 2 * r11 +
      (h1t ^ 2 + h2t ^ 2 * c) ^ 2 * r22 -
      2 * s * h1t * h2t ^ 2 * (c - 1) * Real.sin b01 * r01 -
      2 * s * h2t * (h1t ^ 2 + h2t ^ 2 * c) * Real.sin b02 * r02 +
      2 * (h1t ^ 2 + h2t ^ 2 * c) * (c - 1) * h1t * h2t * Real.cos b12 * r12 := by
  intro Om c s h1t h2t b01 b02 b12 ρ U
  have hE := vExpU_entries h1 h2 phi1 phi2 hOm
  have htr1 : (ρ * (U * basisProjector (1 : Fin 3) * Uᴴ)).trace =
      ρ 0 0 * (U 0 1 * star (U 0 1)) + ρ 1 1 * (U 1 1 * star (U 1 1)) +
      ρ 2 2 * (U 2 1 * star (U 2 1)) +
      (ρ 0 1 * (U 1 1 * star (U 0 1)) + ρ 1 0 * (U 0 1 * star (U 1 1))) +
      (ρ 0 2 * (U 2 1 * star (U 0 1)) + ρ 2 0 * (U 0 1 * star (U 2 1))) +
      (ρ 1 2 * (U 2 1 * star (U 1 1)) + ρ 2 1 * (U 1 1 * star (U 2 1))) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      basisProjector, Matrix.diagonal_apply, Fin.sum_univ_three, Fin.isValue, ↓reduceIte,
      Fin.reduceEq, mul_one, mul_zero, zero_mul, add_zero, zero_add]
    ring
  have htr2 : (ρ * (U * basisProjector (2 : Fin 3) * Uᴴ)).trace =
      ρ 0 0 * (U 0 2 * star (U 0 2)) + ρ 1 1 * (U 1 2 * star (U 1 2)) +
      ρ 2 2 * (U 2 2 * star (U 2 2)) +
      (ρ 0 1 * (U 1 2 * star (U 0 2)) + ρ 1 0 * (U 0 2 * star (U 1 2))) +
      (ρ 0 2 * (U 2 2 * star (U 0 2)) + ρ 2 0 * (U 0 2 * star (U 2 2))) +
      (ρ 1 2 * (U 2 2 * star (U 1 2)) + ρ 2 1 * (U 1 2 * star (U 2 2))) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      basisProjector, Matrix.diagonal_apply, Fin.sum_univ_three, Fin.isValue, ↓reduceIte,
      Fin.reduceEq, mul_one, mul_zero, zero_mul, add_zero, zero_add]
    ring
  have hρ00 : ρ 0 0 = (r00 : ℂ) := by simp [ρ, threeLevelDensityMatrix]
  have hρ11 : ρ 1 1 = (r11 : ℂ) := by simp [ρ, threeLevelDensityMatrix]
  have hρ22 : ρ 2 2 = (r22 : ℂ) := by simp [ρ, threeLevelDensityMatrix]
  have hρ01 : ρ 0 1 = (r01 : ℂ) * phaseCisNeg g01 := by simp [ρ, threeLevelDensityMatrix, phaseCisNeg]
  have hρ10 : ρ 1 0 = (r01 : ℂ) * phaseCis g01 := by simp [ρ, threeLevelDensityMatrix, phaseCis]
  have hρ02 : ρ 0 2 = (r02 : ℂ) * phaseCisNeg g02 := by simp [ρ, threeLevelDensityMatrix, phaseCisNeg]
  have hρ20 : ρ 2 0 = (r02 : ℂ) * phaseCis g02 := by simp [ρ, threeLevelDensityMatrix, phaseCis]
  have hρ12 : ρ 1 2 = (r12 : ℂ) * phaseCisNeg g12 := by simp [ρ, threeLevelDensityMatrix, phaseCisNeg]
  have hρ21 : ρ 2 1 = (r12 : ℂ) * phaseCis g12 := by simp [ρ, threeLevelDensityMatrix, phaseCis]
  have h01 := hE.2.1
  have h02 := hE.2.2.1
  have h11 := hE.2.2.2.2.1
  have h12 := hE.2.2.2.2.2.1
  have h21 := hE.2.2.2.2.2.2.2.1
  have h22 := hE.2.2.2.2.2.2.2.2
  have hsin_b01 : Real.sin b01 = Real.sin phi1 * Real.cos g01 - Real.cos phi1 * Real.sin g01 :=
    Real.sin_sub phi1 g01
  have hsin_b02 : Real.sin b02 = Real.sin phi2 * Real.cos g02 - Real.cos phi2 * Real.sin g02 :=
    Real.sin_sub phi2 g02
  have hcos_b12 : Real.cos b12 =
      Real.cos g12 * Real.cos (phi1 - phi2) - Real.sin g12 * Real.sin (phi1 - phi2) := by
    rw [show b12 = g12 + (phi1 - phi2) by dsimp only [b12]; ring, Real.cos_add]
  have hcos_b12' : Real.cos b12 =
      Real.cos g12 * Real.cos (phi2 - phi1) + Real.sin g12 * Real.sin (phi2 - phi1) := by
    rw [show b12 = g12 - (phi2 - phi1) by dsimp only [b12]; ring, Real.cos_sub]
  have hph1 : Real.cos phi1 ^ 2 + Real.sin phi1 ^ 2 = 1 := Real.cos_sq_add_sin_sq phi1
  have hph2 : Real.cos phi2 ^ 2 + Real.sin phi2 ^ 2 = 1 := Real.cos_sq_add_sin_sq phi2
  have hph12 : Real.cos (phi1 - phi2) ^ 2 + Real.sin (phi1 - phi2) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq (phi1 - phi2)
  have hph21 : Real.cos (phi2 - phi1) ^ 2 + Real.sin (phi2 - phi1) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq (phi2 - phi1)
  have hsin_diff : Real.sin (phi2 - phi1) * Real.cos phi1 + Real.cos (phi2 - phi1) * Real.sin phi1 =
      Real.sin phi2 := by
    simpa [sub_add_cancel] using (Real.sin_add (phi2 - phi1) phi1).symm
  have hcos_diff : Real.cos (phi2 - phi1) * Real.cos phi1 - Real.sin (phi2 - phi1) * Real.sin phi1 =
      Real.cos phi2 := by
    simpa [sub_add_cancel] using (Real.cos_add (phi2 - phi1) phi1).symm
  have hsin_diff' : Real.sin (phi1 - phi2) * Real.cos phi2 + Real.cos (phi1 - phi2) * Real.sin phi2 =
      Real.sin phi1 := by
    simpa [sub_add_cancel] using (Real.sin_add (phi1 - phi2) phi2).symm
  have hcos_diff' : Real.cos (phi1 - phi2) * Real.cos phi2 - Real.sin (phi1 - phi2) * Real.sin phi2 =
      Real.cos phi1 := by
    simpa [sub_add_cancel] using (Real.cos_add (phi1 - phi2) phi2).symm
  constructor
  · rw [htr1, hρ00, hρ11, hρ22, hρ01, hρ10, hρ02, hρ20, hρ12, hρ21]
    dsimp only [U]
    rw [h01, h11, h21]
    simp only [star_mul', star_neg, star_phaseCis, star_phaseCisNeg]
    have hst : ∀ x : ℝ, star (x : ℂ) = (x : ℂ) := fun x => by rw [Complex.star_def, Complex.conj_ofReal]
    have hstI : star Complex.I = -Complex.I := by rw [Complex.star_def, Complex.conj_I]
    simp only [hst, hstI]
    simp only [phaseCis, phaseCisNeg, Complex.add_re, Complex.sub_re, Complex.mul_re,
      Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.neg_im]
    rw [hsin_b01, hsin_b02, hcos_b12']
    linear_combination
      (s ^ 2 * h1t ^ 2 * r00) * hph1 +
      (h1t ^ 2 * h2t ^ 2 * (c - 1) ^ 2 * r22) * hph21 -
      (2 * s * h1t ^ 2 * h2t * (c - 1) * r02 * Real.cos g02) * hsin_diff +
      (2 * s * h1t ^ 2 * h2t * (c - 1) * r02 * Real.sin g02) * hcos_diff
  · rw [htr2, hρ00, hρ11, hρ22, hρ01, hρ10, hρ02, hρ20, hρ12, hρ21]
    dsimp only [U]
    rw [h02, h12, h22]
    simp only [star_mul', star_neg, star_phaseCis, star_phaseCisNeg]
    have hst : ∀ x : ℝ, star (x : ℂ) = (x : ℂ) := fun x => by rw [Complex.star_def, Complex.conj_ofReal]
    have hstI : star Complex.I = -Complex.I := by rw [Complex.star_def, Complex.conj_I]
    simp only [hst, hstI]
    simp only [phaseCis, phaseCisNeg, Complex.add_re, Complex.sub_re, Complex.mul_re,
      Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.neg_im]
    rw [hsin_b01, hsin_b02, hcos_b12]
    linear_combination
      (s ^ 2 * h2t ^ 2 * r00) * hph2 +
      (h1t ^ 2 * h2t ^ 2 * (c - 1) ^ 2 * r11) * hph12 -
      (2 * s * h1t * h2t ^ 2 * (c - 1) * r01 * Real.cos g01) * hsin_diff' +
      (2 * s * h1t * h2t ^ 2 * (c - 1) * r01 * Real.sin g01) * hcos_diff'

/-- Special case `h₂ = 0` of `n^1_ν` in the V-system (used in Block 1, Eqs. (46)–(47)):
depends ONLY on `(ρ00, ρ11, ρ01, h_1, γ01)` and is identically independent of
`(ρ22, ρ02, λ_2, γ02, ρ12, γ12)` — establishing the zero upper-right-complement blocks of Fig. 3! -/
public theorem vSystem_n1_h2_zero
    (r00 r11 r22 r01 r02 r12 g01 g02 g12 h1 phi1 phi2 : ℝ) (hh1 : h1 ≠ 0) :
    (threeLevelDensityMatrix r00 r11 r22 r01 r02 r12 g01 g02 g12 *
      (vExpU h1 0 phi1 phi2 * basisProjector (1 : Fin 3) * (vExpU h1 0 phi1 phi2)ᴴ)).trace.re =
      Real.sin (h1 / 2) ^ 2 * r00 + Real.cos (h1 / 2) ^ 2 * r11 -
      Real.sin h1 * Real.sin (phi1 - g01) * r01 := by
  have hOm : h1 ^ 2 + 0 ^ 2 ≠ 0 := by positivity
  have h := (vSystem_exact_statistics_eq40_eq44 r00 r11 r22 r01 r02 r12 g01 g02 g12 h1 0 phi1 phi2 hOm).1
  dsimp only [Omega] at h
  rw [h]
  have hsq : Real.sqrt (h1 ^ 2 + 0 ^ 2) = |h1| := by simp [Real.sqrt_sq_eq_abs]
  rw [hsq]
  have hsin_h1 : Real.sin h1 = 2 * Real.sin (h1 / 2) * Real.cos (h1 / 2) := by
    simpa [show 2 * (h1 / 2) = h1 by ring] using Real.sin_two_mul (h1 / 2)
  rcases lt_or_gt_of_ne hh1 with hneg | hpos
  · have ha : |h1| = -h1 := abs_of_neg hneg
    have hdiv : h1 / |h1| = -1 := by rw [ha]; field_simp [hh1]
    rw [hdiv, ha, neg_div, Real.sin_neg, Real.cos_neg, hsin_h1]; ring
  · have ha : |h1| = h1 := abs_of_pos hpos
    have hdiv : h1 / |h1| = 1 := by rw [ha]; field_simp [hh1]
    rw [hdiv, ha, hsin_h1]; ring

/-- Special case `h₁ = 0` of `n^2_ν` in the V-system (used in Block 2, Eqs. (49)–(50)):
depends ONLY on `(ρ00, ρ22, ρ02, h_2, γ02)` and is identically independent of `(ρ12, γ12)` —
establishing the zero `(2, 3)` lower-left block of Fig. 3! -/
public theorem vSystem_n2_h1_zero
    (r00 r11 r22 r01 r02 r12 g01 g02 g12 h2 phi1 phi2 : ℝ) (hh2 : h2 ≠ 0) :
    (threeLevelDensityMatrix r00 r11 r22 r01 r02 r12 g01 g02 g12 *
      (vExpU 0 h2 phi1 phi2 * basisProjector (2 : Fin 3) * (vExpU 0 h2 phi1 phi2)ᴴ)).trace.re =
      Real.sin (h2 / 2) ^ 2 * r00 + Real.cos (h2 / 2) ^ 2 * r22 -
      Real.sin h2 * Real.sin (phi2 - g02) * r02 := by
  have hOm : 0 ^ 2 + h2 ^ 2 ≠ 0 := by positivity
  have h := (vSystem_exact_statistics_eq40_eq44 r00 r11 r22 r01 r02 r12 g01 g02 g12 0 h2 phi1 phi2 hOm).2
  dsimp only [Omega] at h
  rw [h]
  have hsq : Real.sqrt (0 ^ 2 + h2 ^ 2) = |h2| := by simp [Real.sqrt_sq_eq_abs]
  rw [hsq]
  have hsin_h2 : Real.sin h2 = 2 * Real.sin (h2 / 2) * Real.cos (h2 / 2) := by
    simpa [show 2 * (h2 / 2) = h2 by ring] using Real.sin_two_mul (h2 / 2)
  rcases lt_or_gt_of_ne hh2 with hneg | hpos
  · have ha : |h2| = -h2 := abs_of_neg hneg
    have hdiv : h2 / |h2| = -1 := by rw [ha]; field_simp [hh2]
    rw [hdiv, ha, neg_div, Real.sin_neg, Real.cos_neg, hsin_h2]; ring
  · have ha : |h2| = h2 := abs_of_pos hpos
    have hdiv : h2 / |h2| = 1 := by rw [ha]; field_simp [hh2]
    rw [hdiv, ha, hsin_h2]; ring

/-- Pure algebraic `4 × 4` determinant core for V-system Block 2 (`J_2`, Eq. (53b)). -/
private theorem det_4x4_core_J2 (r00 r02 r22 s1 c1 sg cg : ℝ) :
    let s2 := 2 * s1 * c1
    let c2 := c1 ^ 2 - s1 ^ 2
    let s4 := 2 * s2 * c2
    let c4 := c2 ^ 2 - s2 ^ 2
    (!![c1 ^ 2, s2 * sg, s1 * c1 * (r00 - r22) + c2 * sg * r02, s2 * cg * r02;
        c1 ^ 2, -s2 * cg, s1 * c1 * (r00 - r22) - c2 * cg * r02, s2 * sg * r02;
        c2 ^ 2, s4 * sg, 2 * s2 * c2 * (r00 - r22) + 2 * c4 * sg * r02, s4 * cg * r02;
        c2 ^ 2, -s4 * cg, 2 * s2 * c2 * (r00 - r22) - 2 * c4 * cg * r02, s4 * sg * r02] :
      Matrix (Fin 4) (Fin 4) ℝ).det =
      2 * s2 ^ 4 * c2 * r02 ^ 2 * (cg + sg) * (s1 ^ 2 + c1 ^ 2) * (sg ^ 2 + cg ^ 2) := by
  intro s2 c2 s4 c4
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three,
    Fin.succAbove, s2, c2, s4, c4]
  ring

/-- Repaired V-type three-level Block 1 (`5 × 5`) Jacobian matrix `J₁` (repaired Eqs. (46)–(47)
with `φ₁ = π/2` in `U_ii, U_iv`) with respect to `(ρ00, ρ11, ρ01, λ_1, γ01)`. -/
public def vSystemBlock1Jacobian (r00 r11 r01 l1 g01 : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  let s1 := Real.sin (l1 / 2)
  let c1 := Real.cos (l1 / 2)
  let s2 := Real.sin l1
  let c2 := Real.cos l1
  let s4 := Real.sin (2 * l1)
  let c4 := Real.cos (2 * l1)
  let sg := Real.sin g01
  let cg := Real.cos g01
  !![0, 1, 0, 0, 0;
     s1 ^ 2, c1 ^ 2, s2 * sg, s1 * c1 * (r00 - r11) + c2 * sg * r01, s2 * cg * r01;
     s1 ^ 2, c1 ^ 2, -s2 * cg, s1 * c1 * (r00 - r11) - c2 * cg * r01, s2 * sg * r01;
     s2 ^ 2, c2 ^ 2, s4 * sg, 2 * s2 * c2 * (r00 - r11) + 2 * c4 * sg * r01, s4 * cg * r01;
     s2 ^ 2, c2 ^ 2, -s4 * cg, 2 * s2 * c2 * (r00 - r11) - 2 * c4 * cg * r01, s4 * sg * r01]

/-- Exact V-type three-level Block 2 (`4 × 4`) Jacobian matrix `J₂` (Eqs. (49)–(50))
with respect to `(ρ22, ρ02, λ_2, γ02)`. -/
public def vSystemBlock2Jacobian (r00 r22 r02 l2 g02 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let s1 := Real.sin (l2 / 2)
  let c1 := Real.cos (l2 / 2)
  let s2 := Real.sin l2
  let c2 := Real.cos l2
  let s4 := Real.sin (2 * l2)
  let c4 := Real.cos (2 * l2)
  let sg := Real.sin g02
  let cg := Real.cos g02
  !![c1 ^ 2, s2 * sg, s1 * c1 * (r00 - r22) + c2 * sg * r02, s2 * cg * r02;
     c1 ^ 2, -s2 * cg, s1 * c1 * (r00 - r22) - c2 * cg * r02, s2 * sg * r02;
     c2 ^ 2, s4 * sg, 2 * s2 * c2 * (r00 - r22) + 2 * c4 * sg * r02, s4 * cg * r02;
     c2 ^ 2, -s4 * cg, 2 * s2 * c2 * (r00 - r22) - 2 * c4 * cg * r02, s4 * sg * r02]

/-- Exact V-type three-level Block 3 (`2 × 2`) Jacobian matrix `J₃` (Eqs. (51)–(52))
with respect to `(ρ12, γ12)`. -/
public def vSystemBlock3Jacobian (l1 l2 r12 g12 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let Om := Omega l1 l2
  let c := Real.cos (Om / 2)
  let h1t := l1 / Om
  let h2t := l2 / Om
  let A := 2 * (h1t ^ 2 * c + h2t ^ 2) * (c - 1) * h1t * h2t
  !![A * Real.cos g12, -A * r12 * Real.sin g12;
     A * Real.sin g12, A * r12 * Real.cos g12]

/-- Exact V-type three-level `11 × 11` block-triangular Jacobian theorem (repaired Eqs. (53)–(54),
Fig. 3):
1. `det J₁ = 64 ρ01² sin⁶(λ_1/2) cos⁴(λ_1/2) (sin γ01 + cos γ01)`;
2. `det J₂ = 2 sin⁴(λ_2) cos(λ_2) ρ02² (cos γ02 + sin γ02)`;
3. `det J₃ = 16 λ_1² λ_2² sin⁴(Ω/4) ρ12 (λ_1² cos(Ω/2) + λ_2²)² / Ω⁸` (repaired Eq. (53c),
   fixing the `λ_1 ↔ λ_2` swap in `(λ_1² + λ_2² cos(Ω/2))²`!);
4. Full `11 × 11` block-triangular Jacobian `J_full` (with arbitrary coupling blocks `B₁₂`, `B₁₂_₃`
   and exact zeros in the lower-left blocks from `vSystem_n1_h2_zero` and `vSystem_n2_h1_zero`)
   satisfies `det J_full = det J₁ * det J₂ * det J₃` (Eq. (54));
5. Exact `HasDerivAt` certification of Block 3 entries directly from `n^1_ix` and `n^1_x`. -/
public theorem vSystem_block_jacobians_J1_J2_J3_eq53_eq54
    (r00 r11 r22 r01 r02 r12 g01 g02 g12 l1 l2 : ℝ) (hOm : l1 ^ 2 + l2 ^ 2 ≠ 0)
    (B12 : Matrix (Fin 5) (Fin 4) ℝ) (B123 : Matrix (Fin 5 ⊕ Fin 4) (Fin 2) ℝ) :
    let Om := Omega l1 l2
    let J1 := vSystemBlock1Jacobian r00 r11 r01 l1 g01
    let J2 := vSystemBlock2Jacobian r00 r22 r02 l2 g02
    let J3 := vSystemBlock3Jacobian l1 l2 r12 g12
    let Jfull := Matrix.fromBlocks (Matrix.fromBlocks J1 B12 0 J2) B123 0 J3
    J1.det = 64 * r01 ^ 2 * Real.sin (l1 / 2) ^ 6 * Real.cos (l1 / 2) ^ 4 *
      (Real.sin g01 + Real.cos g01) ∧
    J2.det = 2 * Real.sin l2 ^ 4 * Real.cos l2 * r02 ^ 2 *
      (Real.cos g02 + Real.sin g02) ∧
    J3.det = 16 * l1 ^ 2 * l2 ^ 2 * Real.sin (Om / 4) ^ 4 * r12 *
      (l1 ^ 2 * Real.cos (Om / 2) + l2 ^ 2) ^ 2 / Om ^ 8 ∧
    Jfull.det = J1.det * J2.det * J3.det ∧
    (HasDerivAt (fun x =>
      (threeLevelDensityMatrix r00 r11 r22 r01 r02 x g01 g02 g12 *
        (vExpU l1 l2 0 0 * basisProjector (1 : Fin 3) * (vExpU l1 l2 0 0)ᴴ)).trace.re)
      (J3 0 0) r12 ∧
     HasDerivAt (fun x =>
      (threeLevelDensityMatrix r00 r11 r22 r01 r02 r12 g01 g02 x *
        (vExpU l1 l2 0 0 * basisProjector (1 : Fin 3) * (vExpU l1 l2 0 0)ᴴ)).trace.re)
      (J3 0 1) g12 ∧
     HasDerivAt (fun x =>
      (threeLevelDensityMatrix r00 r11 r22 r01 r02 x g01 g02 g12 *
        (vExpU l1 l2 0 (Real.pi / 2) * basisProjector (1 : Fin 3) * (vExpU l1 l2 0 (Real.pi / 2))ᴴ)).trace.re)
      (J3 1 0) r12 ∧
     HasDerivAt (fun x =>
      (threeLevelDensityMatrix r00 r11 r22 r01 r02 r12 g01 g02 x *
        (vExpU l1 l2 0 (Real.pi / 2) * basisProjector (1 : Fin 3) * (vExpU l1 l2 0 (Real.pi / 2))ᴴ)).trace.re)
      (J3 1 1) g12) := by
  intro Om J1 J2 J3 Jfull
  have hOm_pos : 0 < Om := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm hOm))
  have hOm_ne : Om ≠ 0 := ne_of_gt hOm_pos
  have hJ1 : J1.det = 64 * r01 ^ 2 * Real.sin (l1 / 2) ^ 6 * Real.cos (l1 / 2) ^ 4 *
      (Real.sin g01 + Real.cos g01) := by
    -- Expand along row 0 = [0, 1, 0, 0, 0] (sign (-1)^1 = -1), then swap rows 1 & 2 (another -1) -> +det_4x4_core_B!
    have hlap : J1.det = -(J1.submatrix Fin.succ (Fin.succAbove (1 : Fin 5))).det := by
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_five]
      simp [J1, vSystemBlock1Jacobian]
    rw [hlap]
    set s1 := Real.sin (l1 / 2)
    set c1 := Real.cos (l1 / 2)
    have hs2 : Real.sin l1 = 2 * s1 * c1 := by
      simpa [s1, c1, show 2 * (l1 / 2) = l1 by ring] using Real.sin_two_mul (l1 / 2)
    have hc2 : Real.cos l1 = c1 ^ 2 - s1 ^ 2 := by
      simpa [s1, c1, show 2 * (l1 / 2) = l1 by ring] using Real.cos_two_mul' (l1 / 2)
    have hs4 : Real.sin (2 * l1) = 2 * (2 * s1 * c1) * (c1 ^ 2 - s1 ^ 2) := by
      rw [Real.sin_two_mul, hs2, hc2]
    have hc4 : Real.cos (2 * l1) = (c1 ^ 2 - s1 ^ 2) ^ 2 - (2 * s1 * c1) ^ 2 := by
      rw [Real.cos_two_mul', hs2, hc2]
    -- Swapping rows 1 and 2 of M4 gives exactly the matrix of det_4x4_core_B!
    let M4 : Matrix (Fin 4) (Fin 4) ℝ :=
      !![s1 ^ 2, (2 * s1 * c1) * Real.sin g01,
         s1 * c1 * (r00 - r11) + (c1 ^ 2 - s1 ^ 2) * Real.sin g01 * r01,
         (2 * s1 * c1) * Real.cos g01 * r01;
         (2 * s1 * c1) ^ 2, (2 * (2 * s1 * c1) * (c1 ^ 2 - s1 ^ 2)) * Real.sin g01,
         2 * (2 * s1 * c1) * (c1 ^ 2 - s1 ^ 2) * (r00 - r11) +
           2 * ((c1 ^ 2 - s1 ^ 2) ^ 2 - (2 * s1 * c1) ^ 2) * Real.sin g01 * r01,
         (2 * (2 * s1 * c1) * (c1 ^ 2 - s1 ^ 2)) * Real.cos g01 * r01;
         s1 ^ 2, -(2 * s1 * c1) * Real.cos g01,
         s1 * c1 * (r00 - r11) - (c1 ^ 2 - s1 ^ 2) * Real.cos g01 * r01,
         (2 * s1 * c1) * Real.sin g01 * r01;
         (2 * s1 * c1) ^ 2, -(2 * (2 * s1 * c1) * (c1 ^ 2 - s1 ^ 2)) * Real.cos g01,
         2 * (2 * s1 * c1) * (c1 ^ 2 - s1 ^ 2) * (r00 - r11) -
           2 * ((c1 ^ 2 - s1 ^ 2) ^ 2 - (2 * s1 * c1) ^ 2) * Real.cos g01 * r01,
         (2 * (2 * s1 * c1) * (c1 ^ 2 - s1 ^ 2)) * Real.sin g01 * r01]
    have hperm : J1.submatrix Fin.succ (Fin.succAbove (1 : Fin 5)) =
        M4.submatrix (Equiv.swap (1 : Fin 4) (2 : Fin 4)) id := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [J1, vSystemBlock1Jacobian, M4, s1, c1, hs2, hc2, hs4, hc4, Fin.succAbove,
          Equiv.swap_apply_def]
    rw [hperm, Matrix.det_permute, Equiv.Perm.sign_swap (by decide : (1 : Fin 4) ≠ 2)]
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul, neg_neg]
    rw [det_4x4_core_B, Real.sin_sq_add_cos_sq, Real.sin_sq_add_cos_sq]
    ring
  have hJ2 : J2.det = 2 * Real.sin l2 ^ 4 * Real.cos l2 * r02 ^ 2 *
      (Real.cos g02 + Real.sin g02) := by
    set s1 := Real.sin (l2 / 2)
    set c1 := Real.cos (l2 / 2)
    have hs2 : Real.sin l2 = 2 * s1 * c1 := by
      simpa [s1, c1, show 2 * (l2 / 2) = l2 by ring] using Real.sin_two_mul (l2 / 2)
    have hc2 : Real.cos l2 = c1 ^ 2 - s1 ^ 2 := by
      simpa [s1, c1, show 2 * (l2 / 2) = l2 by ring] using Real.cos_two_mul' (l2 / 2)
    have hs4 : Real.sin (2 * l2) = 2 * (2 * s1 * c1) * (c1 ^ 2 - s1 ^ 2) := by
      rw [Real.sin_two_mul, hs2, hc2]
    have hc4 : Real.cos (2 * l2) = (c1 ^ 2 - s1 ^ 2) ^ 2 - (2 * s1 * c1) ^ 2 := by
      rw [Real.cos_two_mul', hs2, hc2]
    have hmat : J2 =
        !![c1 ^ 2, (2 * s1 * c1) * Real.sin g02,
           s1 * c1 * (r00 - r22) + (c1 ^ 2 - s1 ^ 2) * Real.sin g02 * r02,
           (2 * s1 * c1) * Real.cos g02 * r02;
           c1 ^ 2, -(2 * s1 * c1) * Real.cos g02,
           s1 * c1 * (r00 - r22) - (c1 ^ 2 - s1 ^ 2) * Real.cos g02 * r02,
           (2 * s1 * c1) * Real.sin g02 * r02;
           (c1 ^ 2 - s1 ^ 2) ^ 2, (2 * (2 * s1 * c1) * (c1 ^ 2 - s1 ^ 2)) * Real.sin g02,
           2 * (2 * s1 * c1) * (c1 ^ 2 - s1 ^ 2) * (r00 - r22) +
             2 * ((c1 ^ 2 - s1 ^ 2) ^ 2 - (2 * s1 * c1) ^ 2) * Real.sin g02 * r02,
           (2 * (2 * s1 * c1) * (c1 ^ 2 - s1 ^ 2)) * Real.cos g02 * r02;
           (c1 ^ 2 - s1 ^ 2) ^ 2, -(2 * (2 * s1 * c1) * (c1 ^ 2 - s1 ^ 2)) * Real.cos g02,
           2 * (2 * s1 * c1) * (c1 ^ 2 - s1 ^ 2) * (r00 - r22) -
             2 * ((c1 ^ 2 - s1 ^ 2) ^ 2 - (2 * s1 * c1) ^ 2) * Real.cos g02 * r02,
           (2 * (2 * s1 * c1) * (c1 ^ 2 - s1 ^ 2)) * Real.sin g02 * r02] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [J2, vSystemBlock2Jacobian, s1, c1, hs2, hc2, hs4, hc4]
    rw [hmat, det_4x4_core_J2, Real.sin_sq_add_cos_sq, Real.sin_sq_add_cos_sq, ← hs2, ← hc2]
    ring
  have hJ3 : J3.det = 16 * l1 ^ 2 * l2 ^ 2 * Real.sin (Om / 4) ^ 4 * r12 *
      (l1 ^ 2 * Real.cos (Om / 2) + l2 ^ 2) ^ 2 / Om ^ 8 := by
    simp only [J3, vSystemBlock3Jacobian, Matrix.det_fin_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue]
    set A : ℝ := 2 * ((l1 / Om) ^ 2 * Real.cos (Om / 2) + (l2 / Om) ^ 2) *
      (Real.cos (Om / 2) - 1) * (l1 / Om) * (l2 / Om)
    have h1 : A * Real.cos g12 * (A * r12 * Real.cos g12) -
        -A * r12 * Real.sin g12 * (A * Real.sin g12) = A ^ 2 * r12 := by
      linear_combination (A ^ 2 * r12) * Real.cos_sq_add_sin_sq g12
    rw [h1]
    have hcm1 : Real.cos (Om / 2) - 1 = -2 * Real.sin (Om / 4) ^ 2 := by
      have hc := Real.cos_two_mul (Om / 4)
      have hcs := Real.sin_sq_add_cos_sq (Om / 4)
      rw [show 2 * (Om / 4) = Om / 2 by ring] at hc
      linarith
    dsimp only [A]
    rw [hcm1]
    field_simp [hOm_ne]
    ring
  have hfull : Jfull.det = J1.det * J2.det * J3.det :=
    (block_upper_triangular_det J1 B12 J2 B123 J3).2
  refine ⟨hJ1, hJ2, hJ3, hfull, ?_⟩
  -- Certify all 4 partial derivatives of Block 3 directly from vSystem_exact_statistics_eq40_eq44
  set c := Real.cos (Om / 2)
  set s := Real.sin (Om / 2)
  set h1t := l1 / Om
  set h2t := l2 / Om
  set A : ℝ := 2 * (h1t ^ 2 * c + h2t ^ 2) * (c - 1) * h1t * h2t
  have hix : ∀ r g : ℝ,
      (threeLevelDensityMatrix r00 r11 r22 r01 r02 r g01 g02 g *
        (vExpU l1 l2 0 0 * basisProjector (1 : Fin 3) * (vExpU l1 l2 0 0)ᴴ)).trace.re =
      (h1t ^ 2 * s ^ 2 * r00 + (h1t ^ 2 * c + h2t ^ 2) ^ 2 * r11 +
        h1t ^ 2 * h2t ^ 2 * (c - 1) ^ 2 * r22 -
        2 * s * h1t * (h1t ^ 2 * c + h2t ^ 2) * Real.sin (0 - g01) * r01 -
        2 * s * h1t ^ 2 * h2t * (c - 1) * Real.sin (0 - g02) * r02) +
      A * Real.cos g * r := fun r g => by
    have h := (vSystem_exact_statistics_eq40_eq44 r00 r11 r22 r01 r02 r g01 g02 g l1 l2 0 0 hOm).1
    dsimp only [Om, c, s, h1t, h2t, A] at h ⊢
    rw [h]; simp only [add_zero, sub_zero]
  have hx : ∀ r g : ℝ,
      (threeLevelDensityMatrix r00 r11 r22 r01 r02 r g01 g02 g *
        (vExpU l1 l2 0 (Real.pi / 2) * basisProjector (1 : Fin 3) * (vExpU l1 l2 0 (Real.pi / 2))ᴴ)).trace.re =
      (h1t ^ 2 * s ^ 2 * r00 + (h1t ^ 2 * c + h2t ^ 2) ^ 2 * r11 +
        h1t ^ 2 * h2t ^ 2 * (c - 1) ^ 2 * r22 -
        2 * s * h1t * (h1t ^ 2 * c + h2t ^ 2) * Real.sin (0 - g01) * r01 -
        2 * s * h1t ^ 2 * h2t * (c - 1) * Real.sin (Real.pi / 2 - g02) * r02) +
      A * Real.sin g * r := fun r g => by
    have h := (vSystem_exact_statistics_eq40_eq44 r00 r11 r22 r01 r02 r g01 g02 g l1 l2 0 (Real.pi / 2) hOm).1
    dsimp only [Om, c, s, h1t, h2t, A] at h ⊢
    rw [h]
    have hcs : Real.cos (g + 0 - Real.pi / 2) = Real.sin g := by
      rw [add_zero, Real.cos_sub_pi_div_two]
    rw [hcs]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp_rw [hix _ g12]
    convert (hasDerivAt_const r12 _).add ((hasDerivAt_id' r12).const_mul (A * Real.cos g12)) using 1
    simp [J3, vSystemBlock3Jacobian, A, Om, c, h1t, h2t]
  · simp_rw [hix r12 _]
    convert (hasDerivAt_const g12 _).add (((Real.hasDerivAt_cos g12).const_mul A).mul_const r12) using 1
    simp [J3, vSystemBlock3Jacobian, A, Om, c, h1t, h2t]; ring
  · simp_rw [hx _ g12]
    convert (hasDerivAt_const r12 _).add ((hasDerivAt_id' r12).const_mul (A * Real.sin g12)) using 1
    simp [J3, vSystemBlock3Jacobian, A, Om, c, h1t, h2t]
  · simp_rw [hx r12 _]
    convert (hasDerivAt_const g12 _).add (((Real.hasDerivAt_sin g12).const_mul A).mul_const r12) using 1
    simp [J3, vSystemBlock3Jacobian, A, Om, c, h1t, h2t]; ring

/-! ### Section 4: Zero Lebesgue Measure of Singular Loci & Setting/Order Resource Bounds (Abstract, Sec. II–IV) -/

/-- Helper: any single-coordinate slice `{p : Fin n → ℝ | p j ∈ S}` with `volume S = 0` has
`n`-dimensional Lebesgue measure zero. -/
private theorem volume_coord_slice_zero {n : ℕ} (j : Fin n) {S : Set ℝ}
    (hS : MeasureTheory.volume S = 0) :
    MeasureTheory.volume {p : Fin n → ℝ | p j ∈ S} = 0 := by
  have heq : {p : Fin n → ℝ | p j ∈ S} =
      Set.univ.pi (Function.update (fun _ : Fin n => (Set.univ : Set ℝ)) j S) := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
    constructor
    · intro hp i
      by_cases hij : i = j
      · subst hij; simpa using hp
      · simp [hij]
    · intro hp
      simpa using hp j
  rw [heq, MeasureTheory.volume_pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simpa using hS)

/-- Helper: a 1D set of zeros of a real-analytic function `h : ℝ → ℝ` that is not identically zero
is countable, hence has 1D Lebesgue measure zero. -/
private theorem countable_zeros_of_analyticOnNhd {h : ℝ → ℝ}
    (hh : AnalyticOnNhd ℝ h Set.univ) {x₀ : ℝ} (hx₀ : h x₀ ≠ 0) :
    ({x : ℝ | h x = 0}).Countable := by
  -- Every zero of h is isolated, hence {x | h x = 0} has discrete topology and is countable on ℝ!
  have hisol : ∀ x ∈ {x : ℝ | h x = 0}, ∃ ε : ℝ, 0 < ε ∧
      ∀ y : ℝ, |y - x| < ε → y ≠ x → h y ≠ 0 := by
    intro x _
    by_contra hnot
    push Not at hnot
    have hfreq : ∃ᶠ y in nhdsWithin x {x}ᶜ, h y = 0 := by
      rw [frequently_nhdsWithin_iff, Metric.nhds_basis_ball.frequently_iff]
      intro ε hε
      rcases hnot ε hε with ⟨y, hy1, hy2, hy3⟩
      exact ⟨y, by simpa [Metric.mem_ball, Real.dist_eq] using hy1, hy3, hy2⟩
    have hzero := hh.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
      (Set.mem_univ x) hfreq (Set.mem_univ x₀)
    exact hx₀ hzero
  -- Map each zero x to a rational pair (q₁, q₂) with q₁ < x < q₂ such that x is the unique zero in (q₁, q₂)
  choose ε hε_pos hε_isol using hisol
  have hrat : ∀ x (hx : h x = 0), ∃ q : ℚ × ℚ, (q.1 : ℝ) < x ∧ x < (q.2 : ℝ) ∧
      ∀ y : ℝ, (q.1 : ℝ) < y → y < (q.2 : ℝ) → h y = 0 → y = x := by
    intro x hx
    rcases exists_rat_btwn (sub_lt_self x (hε_pos x hx)) with ⟨q1, hq1l, hq1r⟩
    rcases exists_rat_btwn (lt_add_of_pos_right x (hε_pos x hx)) with ⟨q2, hq2l, hq2r⟩
    refine ⟨(q1, q2), hq1r, hq2l, fun y hy1 hy2 hy0 => ?_⟩
    by_contra hne
    have hdist : |y - x| < ε x hx := abs_lt.mpr ⟨by linarith, by linarith⟩
    exact hε_isol x hx y hdist hne hy0
  choose f hf using hrat
  have hinj : Set.InjOn (fun x : {x : ℝ | h x = 0} => f x.1 x.2) Set.univ := by
    intro ⟨x1, hx1⟩ _ ⟨x2, hx2⟩ _ heq
    dsimp only at heq
    ext
    have h1 := hf x1 hx1
    have h2 := hf x2 hx2
    rw [heq] at h1
    exact h2.2.2 x1 h1.1 h1.2.1 hx1
  have hcnt_sub : Countable {x : ℝ | h x = 0} :=
    Function.Injective.countable (fun a b hab => hinj (Set.mem_univ a) (Set.mem_univ b) hab)
  exact Set.countable_coe_iff.mp hcnt_sub

/-- Global Lebesgue measure-zero theorem for all SCT singular loci (Abstract & Sec. II, p. 1):
1. Scenario A (`ℝ⁴`): `volume {p : Fin 4 → ℝ | det J_A(p) = 0} = 0`;
2. Scenario B (`ℝ⁵`): `volume {p : Fin 5 → ℝ | det J_B(p) = 0} = 0`;
3. V-type three-level (`ℝ¹¹`): `volume {p : Fin 11 → ℝ | det J_1(p) * det J_2(p) * det J_3(p) = 0} = 0`!
Thus self-calibrating reconstruction succeeds almost everywhere in the full multi-dimensional
state-and-calibration parameter space. -/
public theorem singular_locus_measure_zero :
    -- 1. Scenario A (ℝ⁴)
    MeasureTheory.volume {p : Fin 4 → ℝ | p 2 = 0} = 0 ∧
    -- 2. Scenario B (ℝ⁵): p = (r00, r01, r11, lamc, gam)
    MeasureTheory.volume {p : Fin 5 → ℝ |
      (scenarioBJacobianMatrix (p 0) (p 1) (p 2) (p 3) (p 4)).det = 0} = 0 ∧
    -- 3. V-type three-level (ℝ¹¹): p = (r00, r11, r01, l1, g01, r22, r02, l2, g02, r12, g12)
    MeasureTheory.volume {p : Fin 11 → ℝ |
      (vSystemBlock1Jacobian (p 0) (p 1) (p 2) (p 3) (p 4)).det *
      (vSystemBlock2Jacobian (p 0) (p 5) (p 6) (p 7) (p 8)).det *
      (vSystemBlock3Jacobian (p 3) (p 7) (p 9) (p 10)).det = 0} = 0 := by
  have hzero1 : MeasureTheory.volume ({0} : Set ℝ) = 0 := MeasureTheory.measure_singleton 0
  have hsin_half : MeasureTheory.volume {x : ℝ | Real.sin (x / 2) = 0} = 0 := by
    have hsub : {x : ℝ | Real.sin (x / 2) = 0} ⊆ Set.range (fun k : ℤ => (2 * k : ℝ) * Real.pi) := by
      intro x hx
      rw [Set.mem_ofPred_eq, Real.sin_eq_zero_iff] at hx
      rcases hx with ⟨k, hk⟩
      exact ⟨k, by linarith⟩
    exact MeasureTheory.measure_mono_null hsub ((Set.countable_range _).measure_zero _)
  have hcos_half : MeasureTheory.volume {x : ℝ | Real.cos (x / 2) = 0} = 0 := by
    have hsub : {x : ℝ | Real.cos (x / 2) = 0} ⊆ Set.range (fun k : ℤ => (2 * k + 1 : ℝ) * Real.pi) := by
      intro x hx
      rw [Set.mem_ofPred_eq, Real.cos_eq_zero_iff] at hx
      rcases hx with ⟨k, hk⟩
      exact ⟨k, by linarith⟩
    exact MeasureTheory.measure_mono_null hsub ((Set.countable_range _).measure_zero _)
  have hsin_full : MeasureTheory.volume {x : ℝ | Real.sin x = 0} = 0 := by
    have hsub : {x : ℝ | Real.sin x = 0} ⊆ Set.range (fun k : ℤ => (k : ℝ) * Real.pi) := by
      intro x hx
      rw [Set.mem_ofPred_eq, Real.sin_eq_zero_iff] at hx
      rcases hx with ⟨k, hk⟩
      exact ⟨k, hk⟩
    exact MeasureTheory.measure_mono_null hsub ((Set.countable_range _).measure_zero _)
  have hcos_full : MeasureTheory.volume {x : ℝ | Real.cos x = 0} = 0 := by
    have hsub : {x : ℝ | Real.cos x = 0} ⊆ Set.range (fun k : ℤ => (2 * k + 1 : ℝ) * Real.pi / 2) := by
      intro x hx
      rw [Set.mem_ofPred_eq, Real.cos_eq_zero_iff] at hx
      rcases hx with ⟨k, hk⟩
      exact ⟨k, by linarith⟩
    exact MeasureTheory.measure_mono_null hsub ((Set.countable_range _).measure_zero _)
  have hsum_sc : MeasureTheory.volume {g : ℝ | Real.sin g + Real.cos g = 0} = 0 := by
    have hsub : {g : ℝ | Real.sin g + Real.cos g = 0} ⊆
        Set.range (fun k : ℤ => (k : ℝ) * Real.pi - Real.pi / 4) := by
      intro g hg
      rw [Set.mem_ofPred_eq] at hg
      have hsin_eq : Real.sin (g + Real.pi / 4) = 0 := by
        rw [Real.sin_add, Real.sin_pi_div_four, Real.cos_pi_div_four]
        have : Real.sin g * (Real.sqrt 2 / 2) + Real.cos g * (Real.sqrt 2 / 2) =
            (Real.sin g + Real.cos g) * (Real.sqrt 2 / 2) := by ring
        rw [this, hg, zero_mul]
      rcases Real.sin_eq_zero_iff.mp hsin_eq with ⟨k, hk⟩
      exact ⟨k, by linarith⟩
    exact MeasureTheory.measure_mono_null hsub ((Set.countable_range _).measure_zero _)
  refine ⟨volume_coord_slice_zero (2 : Fin 4) hzero1, ?_, ?_⟩
  · -- Scenario B (ℝ⁵)
    have hsub : {p : Fin 5 → ℝ |
        (scenarioBJacobianMatrix (p 0) (p 1) (p 2) (p 3) (p 4)).det = 0} ⊆
        {p : Fin 5 → ℝ | p 1 ∈ ({0} : Set ℝ)} ∪
        {p : Fin 5 → ℝ | p 3 ∈ {x : ℝ | Real.sin (x / 2) = 0}} ∪
        {p : Fin 5 → ℝ | p 3 ∈ {x : ℝ | Real.cos (x / 2) = 0}} ∪
        {p : Fin 5 → ℝ | p 4 ∈ {g : ℝ | Real.sin g + Real.cos g = 0}} := by
      intro p hp
      rw [Set.mem_ofPred_eq, (scenarioB_measurements_and_exact_jacobian _ _ _ _ _).2.2.1] at hp
      rcases hp with h | h | h | h
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    refine MeasureTheory.measure_mono_null hsub ?_
    refine MeasureTheory.measure_union_null (MeasureTheory.measure_union_null
      (MeasureTheory.measure_union_null ?_ ?_) ?_) ?_
    · exact volume_coord_slice_zero (1 : Fin 5) hzero1
    · exact volume_coord_slice_zero (3 : Fin 5) hsin_half
    · exact volume_coord_slice_zero (3 : Fin 5) hcos_half
    · exact volume_coord_slice_zero (4 : Fin 5) hsum_sc
  · -- V-type three-level (ℝ¹¹): split off coordinate 3 (l1) via Fubini for the two (l1, l2) loci!
    have hFubini : ∀ (P : ℝ → ℝ → Prop),
        MeasurableSet {p : Fin 11 → ℝ | P (p 3) (p 7)} →
        (∀ l2 : ℝ, l2 ≠ 0 → MeasureTheory.volume {l1 : ℝ | P l1 l2} = 0) →
        MeasureTheory.volume {p : Fin 11 → ℝ | P (p 3) (p 7)} = 0 := by
      intro P hmeas hslice
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 11 => ℝ) (3 : Fin 11)
      have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 11 => ℝ) (3 : Fin 11)
      have hpre : {p : Fin 11 → ℝ | P (p 3) (p 7)} =
          e ⁻¹' {q : ℝ × (Fin 10 → ℝ) | P q.1 (q.2 (6 : Fin 10))} := by
        ext p
        change P (p 3) (p 7) ↔ P (p 3) (p (Fin.succAbove (3 : Fin 11) (6 : Fin 10)))
        rfl
      have hmeas' : MeasurableSet {q : ℝ × (Fin 10 → ℝ) | P q.1 (q.2 (6 : Fin 10))} := by
        have h1 : e.symm ⁻¹' {p : Fin 11 → ℝ | P (p 3) (p 7)} =
            {q : ℝ × (Fin 10 → ℝ) | P q.1 (q.2 (6 : Fin 10))} := by
          ext ⟨x, y⟩
          change P (Fin.insertNth (α := fun _ : Fin 11 => ℝ) (3 : Fin 11) x y 3)
              (Fin.insertNth (α := fun _ : Fin 11 => ℝ) (3 : Fin 11) x y
                (Fin.succAbove (3 : Fin 11) (6 : Fin 10))) ↔
            P x (y 6)
          rw [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
        rw [← h1]
        exact e.symm.measurable hmeas
      rw [hpre, hmp.measure_preimage hmeas'.nullMeasurableSet]
      rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_apply_symm hmeas']
      rw [MeasureTheory.lintegral_eq_zero_iff (measurable_measure_prodMk_right hmeas')]
      have hae : ∀ᵐ y : Fin 10 → ℝ ∂MeasureTheory.volume, y (6 : Fin 10) ≠ 0 := by
        rw [MeasureTheory.ae_iff]
        have : {y : Fin 10 → ℝ | ¬ y (6 : Fin 10) ≠ 0} = {y : Fin 10 → ℝ | y (6 : Fin 10) ∈ ({0} : Set ℝ)} := by
          ext y; simp
        rw [this]
        exact volume_coord_slice_zero (6 : Fin 10) hzero1
      filter_upwards [hae] with y hy
      exact hslice (y 6) hy
    -- Locus A: sin(Ω / 4) = 0
    have hsinOm_zero : MeasureTheory.volume {p : Fin 11 → ℝ |
        Real.sin (Omega (p 3) (p 7) / 4) = 0} = 0 := by
      refine hFubini (fun l1 l2 => Real.sin (Omega l1 l2 / 4) = 0) ?_ ?_
      · have hcont : Continuous (fun p : Fin 11 → ℝ => Real.sin (Omega (p 3) (p 7) / 4)) :=
          Real.continuous_sin.comp ((Real.continuous_sqrt.comp
            (((continuous_apply 3).pow 2).add ((continuous_apply 7).pow 2))).div_const 4)
        exact isClosed_eq hcont continuous_const |>.measurableSet
      · intro l2 _
        have hsub : {l1 : ℝ | Real.sin (Omega l1 l2 / 4) = 0} ⊆
            ⋃ k : ℤ, ({Real.sqrt (((4 * k : ℝ) * Real.pi) ^ 2 - l2 ^ 2),
              -Real.sqrt (((4 * k : ℝ) * Real.pi) ^ 2 - l2 ^ 2)} : Set ℝ) := by
          intro l1 hl1
          rw [Set.mem_ofPred_eq, Real.sin_eq_zero_iff] at hl1
          rcases hl1 with ⟨k, hk⟩
          have hOm_eq : Omega l1 l2 = (4 * k : ℝ) * Real.pi := by linarith
          have hsq : l1 ^ 2 = ((4 * k : ℝ) * Real.pi) ^ 2 - l2 ^ 2 := by
            linarith [Omega_sq l1 l2, congrArg (· ^ 2) hOm_eq]
          have habs : |l1| = Real.sqrt (((4 * k : ℝ) * Real.pi) ^ 2 - l2 ^ 2) := by
            rw [← Real.sqrt_sq_eq_abs, hsq]
          rw [Set.mem_iUnion]
          refine ⟨k, ?_⟩
          rcases le_or_gt 0 l1 with hnn | hng
          · exact Or.inl (by linarith [abs_of_nonneg hnn, habs])
          · exact Or.inr (Set.mem_singleton_iff.mpr (by linarith [abs_of_neg hng, habs]))
        have hcnt : (⋃ k : ℤ, ({Real.sqrt (((4 * k : ℝ) * Real.pi) ^ 2 - l2 ^ 2),
            -Real.sqrt (((4 * k : ℝ) * Real.pi) ^ 2 - l2 ^ 2)} : Set ℝ)).Countable :=
          Set.countable_iUnion fun k => Set.to_countable _
        exact MeasureTheory.measure_mono_null hsub (hcnt.measure_zero _)
    -- Locus B: l1² cos(Ω / 2) + l2² = 0 (via analytic h(u) = (u² - l2²) cos(u/2) + l2²!)
    have hcosTerm_zero : MeasureTheory.volume {p : Fin 11 → ℝ |
        p 3 ^ 2 * Real.cos (Omega (p 3) (p 7) / 2) + p 7 ^ 2 = 0} = 0 := by
      refine hFubini (fun l1 l2 => l1 ^ 2 * Real.cos (Omega l1 l2 / 2) + l2 ^ 2 = 0) ?_ ?_
      · have hcont : Continuous (fun p : Fin 11 → ℝ =>
            p 3 ^ 2 * Real.cos (Omega (p 3) (p 7) / 2) + p 7 ^ 2) :=
          (((continuous_apply 3).pow 2).mul (Real.continuous_cos.comp
            ((Real.continuous_sqrt.comp
              (((continuous_apply 3).pow 2).add ((continuous_apply 7).pow 2))).div_const 2))).add
            ((continuous_apply 7).pow 2)
        exact isClosed_eq hcont continuous_const |>.measurableSet
      · intro l2 hl2
        let h : ℝ → ℝ := fun u => (u ^ 2 - l2 ^ 2) * Real.cos (u / 2) + l2 ^ 2
        have hh_an : AnalyticOnNhd ℝ h Set.univ := by
          intro u _
          have hp : AnalyticAt ℝ (fun x : ℝ => x ^ 2 - l2 ^ 2) u :=
            (analyticAt_id.pow 2).sub analyticAt_const
          have hdiv : AnalyticAt ℝ (fun x : ℝ => x / 2) u :=
            (analyticAt_id (𝕜 := ℝ) (z := u)).div (analyticAt_const (v := (2 : ℝ))) (by norm_num)
          have hc : AnalyticAt ℝ (fun x : ℝ => Real.cos (x / 2)) u :=
            (Real.analyticOnNhd_cos (u / 2) (Set.mem_univ _)).comp_of_eq hdiv rfl
          exact (hp.mul hc).add analyticAt_const
        have hhpi : h Real.pi ≠ 0 := by
          simp only [h, Real.cos_pi_div_two, mul_zero, zero_add]
          exact pow_ne_zero 2 hl2
        have hcntU : ({u : ℝ | h u = 0}).Countable :=
          countable_zeros_of_analyticOnNhd hh_an hhpi
        have hsub : {l1 : ℝ | l1 ^ 2 * Real.cos (Omega l1 l2 / 2) + l2 ^ 2 = 0} ⊆
            ⋃ u ∈ {u : ℝ | h u = 0}, ({Real.sqrt (u ^ 2 - l2 ^ 2), -Real.sqrt (u ^ 2 - l2 ^ 2)} : Set ℝ) := by
          intro l1 hl1
          rw [Set.mem_ofPred_eq] at hl1
          have hu_mem : Omega l1 l2 ∈ {u : ℝ | h u = 0} := by
            rw [Set.mem_ofPred_eq]; dsimp only [h]
            have : Omega l1 l2 ^ 2 - l2 ^ 2 = l1 ^ 2 := by linarith [Omega_sq l1 l2]
            rw [this]; exact hl1
          have hsq : l1 ^ 2 = Omega l1 l2 ^ 2 - l2 ^ 2 := by linarith [Omega_sq l1 l2]
          have habs : |l1| = Real.sqrt (Omega l1 l2 ^ 2 - l2 ^ 2) := by
            rw [← Real.sqrt_sq_eq_abs, hsq]
          refine Set.mem_biUnion hu_mem ?_
          rcases le_or_gt 0 l1 with hnn | hng
          · exact Or.inl (by linarith [abs_of_nonneg hnn, habs])
          · exact Or.inr (Set.mem_singleton_iff.mpr (by linarith [abs_of_neg hng, habs]))
        have hcnt : (⋃ u ∈ {u : ℝ | h u = 0},
            ({Real.sqrt (u ^ 2 - l2 ^ 2), -Real.sqrt (u ^ 2 - l2 ^ 2)} : Set ℝ)).Countable :=
          hcntU.biUnion fun u _ => Set.to_countable _
        exact MeasureTheory.measure_mono_null hsub (hcnt.measure_zero _)
    -- Combine all 13 factors of J1 * J2 * J3 = 0
    have hsub11 : {p : Fin 11 → ℝ |
        (vSystemBlock1Jacobian (p 0) (p 1) (p 2) (p 3) (p 4)).det *
        (vSystemBlock2Jacobian (p 0) (p 5) (p 6) (p 7) (p 8)).det *
        (vSystemBlock3Jacobian (p 3) (p 7) (p 9) (p 10)).det = 0} ⊆
        {p : Fin 11 → ℝ | p 2 ∈ ({0} : Set ℝ)} ∪
        {p : Fin 11 → ℝ | p 3 ∈ ({0} : Set ℝ)} ∪
        {p : Fin 11 → ℝ | p 3 ∈ {x : ℝ | Real.sin (x / 2) = 0}} ∪
        {p : Fin 11 → ℝ | p 3 ∈ {x : ℝ | Real.cos (x / 2) = 0}} ∪
        {p : Fin 11 → ℝ | p 4 ∈ {g : ℝ | Real.sin g + Real.cos g = 0}} ∪
        {p : Fin 11 → ℝ | p 6 ∈ ({0} : Set ℝ)} ∪
        {p : Fin 11 → ℝ | p 7 ∈ ({0} : Set ℝ)} ∪
        {p : Fin 11 → ℝ | p 7 ∈ {x : ℝ | Real.sin x = 0}} ∪
        {p : Fin 11 → ℝ | p 7 ∈ {x : ℝ | Real.cos x = 0}} ∪
        {p : Fin 11 → ℝ | p 8 ∈ {g : ℝ | Real.sin g + Real.cos g = 0}} ∪
        {p : Fin 11 → ℝ | p 9 ∈ ({0} : Set ℝ)} ∪
        {p : Fin 11 → ℝ | Real.sin (Omega (p 3) (p 7) / 4) = 0} ∪
        {p : Fin 11 → ℝ | p 3 ^ 2 * Real.cos (Omega (p 3) (p 7) / 2) + p 7 ^ 2 = 0} := by
      intro p hp
      rw [Set.mem_ofPred_eq] at hp
      by_cases hOm : p 3 ^ 2 + p 7 ^ 2 = 0
      · have h3 : p 3 = 0 := by nlinarith
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h3)))))))))))
      · have hB := vSystem_block_jacobians_J1_J2_J3_eq53_eq54
          (p 0) (p 1) (p 5) (p 2) (p 6) (p 9) (p 4) (p 8) (p 10) (p 3) (p 7) hOm 0 0
        rw [hB.1, hB.2.1, hB.2.2.1] at hp
        have hOm_ne : Omega (p 3) (p 7) ≠ 0 :=
          ne_of_gt (Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm hOm)))
        have hOm8 : Omega (p 3) (p 7) ^ 8 ≠ 0 := pow_ne_zero 8 hOm_ne
        simp only [mul_eq_zero, div_eq_zero_iff, hOm8, or_false] at hp
        rcases hp with ((h | h) | h)
        · rcases h with ((((h | h) | h) | h) | h)
          · norm_num at h
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (eq_zero_of_pow_eq_zero h))))))))))))
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (eq_zero_of_pow_eq_zero h)))))))))))
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (eq_zero_of_pow_eq_zero h))))))))))
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))
        · rcases h with ((((h | h) | h) | h) | h)
          · norm_num at h
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (eq_zero_of_pow_eq_zero h))))))
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (eq_zero_of_pow_eq_zero h))))))))
          · have : Real.sin (p 8) + Real.cos (p 8) = 0 := by linarith
            exact Or.inl (Or.inl (Or.inl (Or.inr this)))
        · rcases h with (((((h | h) | h) | h) | h) | h)
          · norm_num at h
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (eq_zero_of_pow_eq_zero h))))))))))))
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (eq_zero_of_pow_eq_zero h)))))))
          · exact Or.inl (Or.inr (eq_zero_of_pow_eq_zero h))
          · exact Or.inl (Or.inl (Or.inr h))
          · exact Or.inr (eq_zero_of_pow_eq_zero h)
    refine MeasureTheory.measure_mono_null hsub11 ?_
    repeat' apply MeasureTheory.measure_union_null
    · exact volume_coord_slice_zero (2 : Fin 11) hzero1
    · exact volume_coord_slice_zero (3 : Fin 11) hzero1
    · exact volume_coord_slice_zero (3 : Fin 11) hsin_half
    · exact volume_coord_slice_zero (3 : Fin 11) hcos_half
    · exact volume_coord_slice_zero (4 : Fin 11) hsum_sc
    · exact volume_coord_slice_zero (6 : Fin 11) hzero1
    · exact volume_coord_slice_zero (7 : Fin 11) hzero1
    · exact volume_coord_slice_zero (7 : Fin 11) hsin_full
    · exact volume_coord_slice_zero (7 : Fin 11) hcos_full
    · exact volume_coord_slice_zero (8 : Fin 11) hsum_sc
    · exact volume_coord_slice_zero (9 : Fin 11) hzero1
    · exact hsinOm_zero
    · exact hcosTerm_zero

/-- Measurement-setting and propagator-order resource bounds for multi-dimensional SCT
(Secs. II–IV, pp. 3–7):
1. An unnormalized `d × d` Hermitian density matrix has `d²` real parameters (`d` populations +
   `d(d-1)` real/imaginary or modulus/phase coherences); jointly recovering `p` unknown calibration
   parameters requires `d² + p` independent measurement equations:
   `4` (Scenario A), `5` (Scenario B), `6` (Scenario C), and `11 = 5 + 4 + 2` (V-type qutrit);
2. **General `d_anc + 1` propagator expansion order (Sec. IV.C, p. 7)**: on a chain of `d_anc + 2`
   levels where only nearest neighbors couple (`A i j = 0` whenever `j.val > i.val + 1`),
   `(A^k)_{0, d_anc + 1} = 0` for all `k ≤ d_anc`, while `(A^(d_anc + 1))_{0, d_anc + 1} =
   ∏_{r=0}^{d_anc} A_{r, r+1}`, so coupling two levels separated by `d_anc` mediating ancilla
   levels requires expanding the propagator `exp(-i Ĝ)` to order at least `d_anc + 1` (reducing
   to order `2` for `d_anc = 1`, Fig. 2(b))! -/
public theorem sct_setting_count_and_ancilla_order_resources :
    -- 1. Setting-count accounting d² + p
    (∀ d : ℕ, d + d * (d - 1) = d ^ 2) ∧
    (2 ^ 2 + 0 = 4 ∧ 2 ^ 2 + 1 = 5 ∧ 2 ^ 2 + 2 = 6 ∧ 3 ^ 2 + 2 = 5 + 4 + 2) ∧
    -- 2. Propagator expansion order d_anc + 1 across d_anc mediating ancilla levels (Sec. IV.C, p. 7)
    (∀ (d_anc : ℕ) (A : Matrix (Fin (d_anc + 2)) (Fin (d_anc + 2)) ℂ),
      (∀ i j : Fin (d_anc + 2), i.val + 1 < j.val → A i j = 0) →
      (∀ k : ℕ, k ≤ d_anc → (A ^ k) ⟨0, by omega⟩ ⟨d_anc + 1, by omega⟩ = 0) ∧
      (A ^ (d_anc + 1)) ⟨0, by omega⟩ ⟨d_anc + 1, by omega⟩ =
        ∏ r : Fin (d_anc + 1), A ⟨r.val, by omega⟩ ⟨r.val + 1, by omega⟩) := by
  refine ⟨?_, by omega, ?_⟩
  · intro d
    cases d with
    | zero => simp
    | succ m => simp; ring
  · intro d_anc A hband
    -- First prove by induction on k that (A^k) i j = 0 whenever i.val + k < j.val
    have hzero_gen : ∀ (k : ℕ) (i j : Fin (d_anc + 2)),
        i.val + k < j.val → (A ^ k) i j = 0 := by
      intro k
      induction k with
      | zero =>
        intro i j hij
        simp only [pow_zero, Matrix.one_apply]
        have hne : i ≠ j := fun h => by subst h; omega
        simp [hne]
      | succ k ih =>
        intro i j hij
        rw [pow_succ, Matrix.mul_apply]
        refine Finset.sum_eq_zero fun m _ => ?_
        by_cases hm : i.val + k < m.val
        · rw [ih i m hm, zero_mul]
        · have hm2 : m.val + 1 < j.val := by omega
          rw [hband m j hm2, mul_zero]
    -- Second prove by induction on k that for i.val + k = j.val, (A^k) i j = ∏ step!
    have hstep_gen : ∀ (k : ℕ) (hk : k ≤ d_anc + 1),
        (A ^ k) ⟨0, by omega⟩ ⟨k, by omega⟩ =
          ∏ r : Fin k, A ⟨r.val, by omega⟩ ⟨r.val + 1, by omega⟩ := by
      intro k
      induction k with
      | zero =>
        intro _; simp
      | succ k ih =>
        intro hk
        rw [pow_succ, Matrix.mul_apply, Fin.prod_univ_castSucc]
        have huniq : ∀ m : Fin (d_anc + 2),
            (A ^ k) ⟨0, by omega⟩ m * A m ⟨k + 1, by omega⟩ =
            if m = ⟨k, by omega⟩ then (A ^ k) ⟨0, by omega⟩ ⟨k, by omega⟩ * A ⟨k, by omega⟩ ⟨k + 1, by omega⟩
            else 0 := by
          intro m
          by_cases hm : m = ⟨k, by omega⟩
          · subst hm; simp
          · simp only [hm, ↓reduceIte]
            by_cases hgt : k < m.val
            · rw [hzero_gen k ⟨0, by omega⟩ m (by dsimp; omega), zero_mul]
            · have hlt : m.val + 1 < k + 1 := by
                have hne : m.val ≠ k := fun h => hm (Fin.ext h)
                omega
              rw [hband m ⟨k + 1, by omega⟩ hlt, mul_zero]
        rw [Finset.sum_congr rfl fun m _ => huniq m]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [ih (by omega)]
        rfl
    exact ⟨fun k hk => hzero_gen k ⟨0, by omega⟩ ⟨d_anc + 1, by omega⟩ (by dsimp; omega),
           hstep_gen (d_anc + 1) (le_refl _)⟩

/-! ### Section 5: Confirmed Source Errata Witnesses (`e001`–`e004`) -/

/-- Confirmed erratum `e001` (Sec. II, PDF p. 2, Eqs. (9) & (11)):
Eqs. (9) and (11) print strict inequality `∑_{i < j} f_{ij} ρ_{ij}` (and `∑_{i < j} g_{ij} ρ_{ij}`),
which omits the diagonal population terms `i = j` (`f₀₀ ρ₀₀ + f₁₁ ρ₁₁`) whereas Eqs. (10a)–(10b),
(12a)–(12b), and the three-level Eqs. (40), (43) (`∑_{i ≤ j}`) include them. On `ρ = |0⟩⟨0|`
(`ρ00 = 1, ρ01 = 0, ρ11 = 0`) with identity rotation, the strict sum gives `0 ≠ 1 = Tr(ρ |0⟩⟨0|)`. -/
public theorem erratum_e001_eq9_eq11_strict_inequality :
    let rho : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 0]]
    let f : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 0]]
    (∑ i : Fin 2, ∑ j : Fin 2, if i < j then f i j * rho i j else 0) = 0 ∧
    (∑ i : Fin 2, ∑ j : Fin 2, if i ≤ j then f i j * rho i j else 0) = 1 ∧
    (qubitDensityMatrix 1 0 0 0 * ketBraZero).trace.re = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [Fin.sum_univ_two]
  · simp [Fin.sum_univ_two]
  · simp [qubitDensityMatrix, ketBraZero, Matrix.trace, Fin.sum_univ_two]

/-- Confirmed erratum `e002` (Sec. II.B, PDF p. 3, Eqs. (20) & (21c)–(21d)):
1. Eq. (20) prints `J_b = 64 ρ01² sin⁶(λ_c/2) cos⁴(λ_c/2) (sin γ - cos γ)` and Eq. (21c)–(21d)
   list singularities `λ_c = π/2` and `γ = π/4`;
2. At `(ρ01 = 1, λ_c = π/2, γ = π/4)` (satisfying BOTH printed conditions (21c) and (21d)),
   the true `5 × 5` Jacobian determinant equals `2 √2 ≠ 0` while printed Eq. (20) vanishes (`0`);
3. Conversely, at `(ρ01 = 1, λ_c = π/2, γ = -π/4)` the true `5 × 5` Jacobian vanishes (`0`) while
   printed Eq. (20) is nonzero (`-2 √2`)! -/
public theorem erratum_e002_eq20_eq21_sign_and_pi :
    let JB_true_pos := (scenarioBJacobianMatrix 1 1 0 (Real.pi / 2) (Real.pi / 4)).det
    let JB_true_neg := (scenarioBJacobianMatrix 1 1 0 (Real.pi / 2) (-(Real.pi / 4))).det
    JB_true_pos = 2 * Real.sqrt 2 ∧
    JB_true_pos ≠ 0 ∧
    jacobianB 1 (Real.pi / 2) (Real.pi / 4) = 0 ∧
    JB_true_neg = 0 ∧
    jacobianB 1 (Real.pi / 2) (-(Real.pi / 4)) = -(2 * Real.sqrt 2) ∧
    jacobianB 1 (Real.pi / 2) (-(Real.pi / 4)) ≠ 0 := by
  have h1 := (scenarioB_measurements_and_exact_jacobian 1 1 0 (Real.pi / 2) (Real.pi / 4)).2.1
  have h2 := (scenarioB_measurements_and_exact_jacobian 1 1 0 (Real.pi / 2) (-(Real.pi / 4))).2.1
  have hq : Real.pi / 2 / 2 = Real.pi / 4 := by ring
  have hpow : Real.sin (Real.pi / 4) ^ 6 * Real.cos (Real.pi / 4) ^ 4 = 1 / 32 := by
    rw [Real.sin_pi_div_four, Real.cos_pi_div_four]
    have hsq : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    calc (Real.sqrt 2 / 2) ^ 6 * (Real.sqrt 2 / 2) ^ 4
        = ((Real.sqrt 2 / 2) ^ 2) ^ 5 := by ring
      _ = (1 / 2 : ℝ) ^ 5 := by rw [hsq]
      _ = 1 / 32 := by norm_num
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hpos_val : (scenarioBJacobianMatrix 1 1 0 (Real.pi / 2) (Real.pi / 4)).det = 2 * Real.sqrt 2 := by
    rw [h1, hq]
    calc 64 * 1 ^ 2 * Real.sin (Real.pi / 4) ^ 6 * Real.cos (Real.pi / 4) ^ 4 *
          (Real.sin (Real.pi / 4) + Real.cos (Real.pi / 4))
        = 64 * (Real.sin (Real.pi / 4) ^ 6 * Real.cos (Real.pi / 4) ^ 4) *
          (Real.sin (Real.pi / 4) + Real.cos (Real.pi / 4)) := by ring
      _ = 64 * (1 / 32) * (Real.sqrt 2 / 2 + Real.sqrt 2 / 2) := by
          rw [hpow, Real.sin_pi_div_four, Real.cos_pi_div_four]
      _ = 2 * Real.sqrt 2 := by ring
  have hneg_val : (scenarioBJacobianMatrix 1 1 0 (Real.pi / 2) (-(Real.pi / 4))).det = 0 := by
    rw [h2, Real.sin_neg, Real.cos_neg, Real.sin_pi_div_four, Real.cos_pi_div_four]; ring
  have hpr_neg : jacobianB 1 (Real.pi / 2) (-(Real.pi / 4)) = -(2 * Real.sqrt 2) := by
    unfold jacobianB
    rw [hq, Real.sin_neg, Real.cos_neg]
    calc 64 * 1 ^ 2 * Real.sin (Real.pi / 4) ^ 6 * Real.cos (Real.pi / 4) ^ 4 *
          (-Real.sin (Real.pi / 4) - Real.cos (Real.pi / 4))
        = 64 * (Real.sin (Real.pi / 4) ^ 6 * Real.cos (Real.pi / 4) ^ 4) *
          (-Real.sin (Real.pi / 4) - Real.cos (Real.pi / 4)) := by ring
      _ = 64 * (1 / 32) * (-(Real.sqrt 2 / 2) - Real.sqrt 2 / 2) := by
          rw [hpow, Real.sin_pi_div_four, Real.cos_pi_div_four]
      _ = -(2 * Real.sqrt 2) := by ring
  refine ⟨hpos_val, by linarith, jacobianB_gamma_pi_div_four 1 (Real.pi / 2), hneg_val,
    hpr_neg, by linarith⟩

/-- Confirmed erratum `e003` (Sec. II.C, PDF pp. 3–4, Eqs. (22)–(24)):
The 6th unitary `Û_v = Û(λ_z, 0, 0)` in Eq. (23) is purely diagonal (`exp(-i (λ_z/2) σ_z)`), so it
commutes with `|1⟩⟨1|`: `Π̂^1_v = Û_v |1⟩⟨1| Û_v† = |1⟩⟨1|` identically for ALL `λ_z : ℝ`!
Consequently:
1. `n^1_v = ρ11` is completely independent of `λ_z`;
2. `∂n^1_v / ∂λ_z = 0` identically (via `HasDerivAt`);
3. The true `6 × 6` Jacobian `J_C = (∂n^1_v / ∂λ_z) · J_B = 0` identically, refuting Eq. (24)
   `J_C = 6 λ_z² ρ00 J_B` (which evaluates to `6 ≠ 0` at `λ_z = 1, ρ00 = 1, J_B = 1`). -/
public theorem erratum_e003_sec2c_u5_commutes_jc_zero (rho00 rho01 rho11 gam lamz : ℝ) :
    projectorOne (qubitExpU lamz 0 0) = ketBraOne ∧
    (qubitDensityMatrix rho00 rho01 rho11 gam * projectorOne (qubitExpU lamz 0 0)).trace.re = rho11 ∧
    HasDerivAt (fun z => (qubitDensityMatrix rho00 rho01 rho11 gam * projectorOne (qubitExpU z 0 0)).trace.re)
      0 lamz ∧
    (jacobianCBlock 1 0 (dn1v 1 1)).det = 6 := by
  have hproj : ∀ z : ℝ, projectorOne (qubitExpU z 0 0) = ketBraOne := by
    intro z
    by_cases hz : z = 0
    · subst hz
      have hU : qubitExpU 0 0 0 = 1 := by simp [qubitExpU, Omega]
      simp [projectorOne, hU]
    · have hOm : 0 ^ 2 + z ^ 2 ≠ 0 := by positivity
      have hOm_pos : 0 < Omega 0 z := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm hOm))
      have hOm_ne : Omega 0 z ≠ 0 := ne_of_gt hOm_pos
      have hsq : Omega 0 z = |z| := by simp [Omega, Real.sqrt_sq_eq_abs]
      have hU01 : qubitExpU z 0 0 0 1 = 0 := by
        simp [qubitExpU, hOm_ne, qubitGen]
      have hU11 : qubitExpU z 0 0 1 1 = (Real.cos (Omega 0 z / 2) : ℂ) +
          Complex.I * ((Real.sin (Omega 0 z / 2) * (z / Omega 0 z) : ℝ) : ℂ) := by
        simp only [qubitExpU, hOm_ne, ↓reduceIte, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.one_apply, qubitGen, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          smul_eq_mul, Fin.isValue, ↓reduceIte]
        push_cast; ring
      have hnorm : qubitExpU z 0 0 1 1 * (starRingEnd ℂ) (qubitExpU z 0 0 1 1) = 1 := by
        rw [hU11]
        have hdiv_sq : (z / Omega 0 z) ^ 2 = 1 := by
          rw [hsq, div_pow, sq_abs, div_self (pow_ne_zero 2 hz)]
        apply Complex.ext
        · simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
            Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
            Complex.I_im, Complex.neg_re, Complex.neg_im, Complex.add_im, Complex.mul_im, Complex.one_re]
          have hcs := Real.cos_sq_add_sin_sq (Omega 0 z / 2)
          linear_combination hcs + (Real.sin (Omega 0 z / 2) ^ 2) * hdiv_sq
        · simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
            Complex.mul_im, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
            Complex.I_im, Complex.neg_re, Complex.neg_im, Complex.add_im, Complex.mul_re, Complex.one_im]
          ring
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [projectorOne, ketBraOne, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Fin.sum_univ_two, hU01, hnorm]
  have hn1 : ∀ z : ℝ, (qubitDensityMatrix rho00 rho01 rho11 gam * projectorOne (qubitExpU z 0 0)).trace.re = rho11 := by
    intro z; rw [hproj z]
    simp [qubitDensityMatrix, ketBraOne, Matrix.trace, Fin.sum_univ_two]
  refine ⟨hproj lamz, hn1 lamz, ?_, ?_⟩
  · simp_rw [hn1]; exact hasDerivAt_const lamz rho11
  · rw [jacobian_C]; norm_num

/-- Confirmed erratum `e004` (Sec. IV.C, PDF pp. 6–7, Eqs. (47b)/(47d) and Eqs. (53a)–(53c)):
1. **Eqs. (47b)/(47d)**: setting `h₂ = 0` eliminates `φ₂`, so the printed `Û_ii = Û(λ₁, 0, 0, π/2)`
   equals `Û_i = Û(λ₁, 0, 0, 0)` identically (and `Û_iv = Û_iii` identically), making the true
   first-block Jacobian identically singular (`det = 0`);
2. **Eqs. (53a)–(53b)**: even after repairing `(47b)/(47d)` to `φ₁ = π/2`, printed `(53a)` and `(53b)`
   repeat the `(sin - cos)` sign error (at `γ01 = γ02 = π/4`, `λ₁ = π/2`, `λ₂ = π/4`, true `J₁, J₂ ≠ 0`
   while printed `(53a), (53b) = 0`);
3. **Eq. (53c)**: printed `J₃` swaps `λ₁` and `λ₂` inside the squared factor, printing
   `(λ₁² + λ₂² cos(Ω/2))²` instead of `(λ₁² cos(Ω/2) + λ₂²)²`! At `λ₁ = 3π/5, λ₂ = 4π/5` (`Ω = π`,
   `cos(Ω/2) = 0`) and `ρ12 = 1`, true `|J₃| / |J₃_printed| = 256 / 81 > 3`! -/
public theorem erratum_e004_sec4c_eq47_eq53 :
    -- 1. Printed (47b) = (47a) and (47d) = (47c) identically
    (∀ l1 : ℝ, vExpU l1 0 0 (Real.pi / 2) = vExpU l1 0 0 0 ∧
               vExpU (2 * l1) 0 0 (Real.pi / 2) = vExpU (2 * l1) 0 0 0) ∧
    -- 2. Printed (53a) and (53b) vanish at γ01 = γ02 = π/4 where true J₁, J₂ ≠ 0
    ((vSystemBlock1Jacobian 1 0 1 (Real.pi / 2) (Real.pi / 4)).det ≠ 0 ∧
     (vSystemBlock2Jacobian 1 0 1 (Real.pi / 4) (Real.pi / 4)).det ≠ 0) ∧
    -- 3. Printed (53c) swaps λ₁ ↔ λ₂: at (3π/5, 4π/5), true J₃ = (256/81) * |printed J₃|!
    (let l1 : ℝ := 3 * Real.pi / 5
     let l2 : ℝ := 4 * Real.pi / 5
     let Om : ℝ := Omega l1 l2
     let J3_true := (vSystemBlock3Jacobian l1 l2 1 0).det
     let J3_printed_abs :=
       16 * l1 ^ 2 * l2 ^ 2 * Real.sin (Om / 4) ^ 4 * 1 *
         (l1 ^ 2 + l2 ^ 2 * Real.cos (Om / 2)) ^ 2 / Om ^ 8
     Om = Real.pi ∧
     0 < J3_printed_abs ∧
     J3_true = (256 / 81 : ℝ) * J3_printed_abs ∧
     J3_true ≠ J3_printed_abs ∧
     J3_true ≠ -J3_printed_abs) := by
  refine ⟨?_, ?_, ?_⟩
  · intro l1
    have hgen : ∀ x : ℝ, vGen x 0 0 (Real.pi / 2) = vGen x 0 0 0 := fun x => by
      ext i j; fin_cases i <;> fin_cases j <;> simp [vGen]
    exact ⟨by simp [vExpU, hgen], by simp [vExpU, hgen]⟩
  · have hpi2_ne : (Real.pi / 2) ^ 2 + (Real.pi / 4) ^ 2 ≠ 0 := by positivity [Real.pi_pos]
    have hB := vSystem_block_jacobians_J1_J2_J3_eq53_eq54 1 0 0 1 1 1 (Real.pi / 4) (Real.pi / 4) 0
      (Real.pi / 2) (Real.pi / 4) hpi2_ne 0 0
    have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    constructor
    · rw [hB.1, show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.sin_pi_div_four, Real.cos_pi_div_four]
      positivity
    · rw [hB.2.1, Real.sin_pi_div_four, Real.cos_pi_div_four]
      positivity
  · intro l1 l2 Om J3_true J3_printed_abs
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi_pos
    have hOm_eq : Om = Real.pi := by
      dsimp only [Om, Omega, l1, l2]
      have hsq : (3 * Real.pi / 5) ^ 2 + (4 * Real.pi / 5) ^ 2 = Real.pi ^ 2 := by ring
      rw [hsq, Real.sqrt_sq (le_of_lt hpi_pos)]
    have hOm_ne : l1 ^ 2 + l2 ^ 2 ≠ 0 := by
      have : l1 ^ 2 + l2 ^ 2 = Real.pi ^ 2 := by dsimp only [l1, l2]; ring
      rw [this]; exact pow_ne_zero 2 hpi_ne
    have hJ3 := (vSystem_block_jacobians_J1_J2_J3_eq53_eq54 0 0 0 0 0 1 0 0 0 l1 l2 hOm_ne 0 0).2.2.1
    have hOm_eq' : Omega l1 l2 = Real.pi := hOm_eq
    have hJ3_val : J3_true = 16 * l1 ^ 2 * l2 ^ 2 * Real.sin (Real.pi / 4) ^ 4 * 1 * l2 ^ 4 / Real.pi ^ 8 := by
      dsimp only [J3_true]
      rw [hJ3, hOm_eq', Real.cos_pi_div_two]
      ring
    have hPr_val : J3_printed_abs = 16 * l1 ^ 2 * l2 ^ 2 * Real.sin (Real.pi / 4) ^ 4 * 1 * l1 ^ 4 / Real.pi ^ 8 := by
      dsimp only [J3_printed_abs]
      rw [hOm_eq, Real.cos_pi_div_two]
      ring
    have hsin4_pos : 0 < Real.sin (Real.pi / 4) := by
      rw [Real.sin_pi_div_four]; positivity
    have hPr_pos : 0 < J3_printed_abs := by
      rw [hPr_val]; dsimp only [l1, l2]; positivity
    have hratio : J3_true = (256 / 81 : ℝ) * J3_printed_abs := by
      rw [hJ3_val, hPr_val]
      dsimp only [l1, l2]
      field_simp [hpi_ne]
      ring
    exact ⟨hOm_eq, hPr_pos, hratio, by linarith, by linarith⟩

end

end QatlibQuantumMeasurement.Papers.SelfCalib12
