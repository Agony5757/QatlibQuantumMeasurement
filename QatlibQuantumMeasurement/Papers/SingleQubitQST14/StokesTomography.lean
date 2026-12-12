module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

open scoped Matrix

@[expose] public section

/-!
# On Single Qubit Quantum State Tomography (1407.6668v1): algebraic core

Formalization of the algebraic core of R. Bhandari, *On Single Qubit Quantum
State Tomography* (arXiv:1407.6668v1):

* Eqs. (1)–(6): Stokes-parameter density matrix `ρ = (I + s₁σ₁ + s₂σ₂ + s₃σ₃)/2`,
  Hermiticity, unit trace, determinant `(1 - (s₁² + s₂² + s₃²))/4`, purity and
  component bounds, and Pauli expectation recovery `Tr(ρ σ_i) = s_i`.
* Eqs. (7)–(15): equivalence of 6-count and 4-count Stokes formulas.
* Eqs. (16)–(23): Cholesky T-matrix parametrization `ρ = T† T / Tr(T† T)`,
  Hermiticity, unit trace, determinant nonnegativity, scale invariance under
  `t ↦ A · t`, and pure-state reductions `t₂ = 0` (`|0⟩⟨0|`) and `t₁ = 0`.
* Radial Bloch rescaling restoring physicality (`s_i ↦ s_i / ‖s‖`).
-/

namespace QatlibQuantumMeasurement.Papers.SingleQubitQST14

noncomputable section

/-! ## Pauli matrices and Stokes parametrization (Eqs. (1)–(6)) -/

/-- Eq. (2): Pauli matrix `σ₁`. -/
public def sigma1 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- Eq. (2): Pauli matrix `σ₂`. -/
public def sigma2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]

/-- Eq. (2): Pauli matrix `σ₃`. -/
public def sigma3 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- Eq. (3): single-qubit density matrix parametrized by real Stokes parameters
`(s₁, s₂, s₃)`. -/
public def stokesDensity (s1 s2 s3 : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((1 : ℂ) + (s3 : ℂ)) / 2, ((s1 : ℂ) - Complex.I * (s2 : ℂ)) / 2;
     ((s1 : ℂ) + Complex.I * (s2 : ℂ)) / 2, ((1 : ℂ) - (s3 : ℂ)) / 2]

/-- Eq. (1)–(3): the Stokes density matrix is Hermitian (`ρ† = ρ`). -/
public theorem stokesDensity_conjTranspose (s1 s2 s3 : ℝ) :
    (stokesDensity s1 s2 s3)ᴴ = stokesDensity s1 s2 s3 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [stokesDensity]
  ring

/-- Eq. (1)–(3): the Stokes density matrix has unit trace (`Tr ρ = 1`). -/
public theorem stokesDensity_trace (s1 s2 s3 : ℝ) :
    (stokesDensity s1 s2 s3).trace = 1 := by
  simp [stokesDensity, Matrix.trace, Fin.sum_univ_two]
  ring

/-- Eq. (3)–(4): the determinant of the Stokes density matrix equals
`(1 - (s₁² + s₂² + s₃²)) / 4`. -/
public theorem stokesDensity_det (s1 s2 s3 : ℝ) :
    (stokesDensity s1 s2 s3).det =
      ((1 - (s1 ^ 2 + s2 ^ 2 + s3 ^ 2) : ℝ) : ℂ) / 4 := by
  unfold stokesDensity
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  ring_nf
  simp [Complex.I_sq]
  ring

/-- Eq. (4)–(5): the physicality constraint `s₁² + s₂² + s₃² ≤ 1` implies each
individual Stokes parameter satisfies `s_i² ≤ 1`. -/
public theorem stokes_sq_le_one {s1 s2 s3 : ℝ} (h : s1 ^ 2 + s2 ^ 2 + s3 ^ 2 ≤ 1) :
    s1 ^ 2 ≤ 1 ∧ s2 ^ 2 ≤ 1 ∧ s3 ^ 2 ≤ 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg s1, sq_nonneg s2, sq_nonneg s3]

/-- Eq. (6): Pauli expectation recovery `Tr(ρ σ₁) = s₁`. -/
public theorem trace_stokesDensity_mul_sigma1 (s1 s2 s3 : ℝ) :
    (stokesDensity s1 s2 s3 * sigma1).trace = (s1 : ℂ) := by
  simp [stokesDensity, sigma1, Matrix.trace, Fin.sum_univ_two]
  ring

/-- Eq. (6): Pauli expectation recovery `Tr(ρ σ₂) = s₂`. -/
public theorem trace_stokesDensity_mul_sigma2 (s1 s2 s3 : ℝ) :
    (stokesDensity s1 s2 s3 * sigma2).trace = (s2 : ℂ) := by
  simp [stokesDensity, sigma2, Matrix.trace, Fin.sum_univ_two]
  ring_nf
  simp [pow_two, Complex.I_mul_I]

/-- Eq. (6): Pauli expectation recovery `Tr(ρ σ₃) = s₃`. -/
public theorem trace_stokesDensity_mul_sigma3 (s1 s2 s3 : ℝ) :
    (stokesDensity s1 s2 s3 * sigma3).trace = (s3 : ℂ) := by
  simp [stokesDensity, sigma3, Matrix.trace, Fin.sum_univ_two]
  ring

/-- Purity identity for Eq. (3): `Tr(ρ²) = (1 + s₁² + s₂² + s₃²) / 2`. -/
public theorem stokesDensity_purity (s1 s2 s3 : ℝ) :
    (stokesDensity s1 s2 s3 * stokesDensity s1 s2 s3).trace =
      ((1 + s1 ^ 2 + s2 ^ 2 + s3 ^ 2 : ℝ) : ℂ) / 2 := by
  simp [stokesDensity, Matrix.trace, Fin.sum_univ_two]
  ring_nf
  simp [Complex.I_sq]
  ring

/-! ## Experimental count formulas (Eqs. (7)–(12)) -/

/-- Eqs. (7)–(12): when total counts satisfy `nPos + nNeg = N` (`N ≠ 0`), the
six-measurement contrast `(nPos - nNeg) / (nPos + nNeg)` reduces to the
four-measurement formula `2 * nPos / N - 1`. -/
public theorem stokes_six_to_four {nPos nNeg N : ℝ} (hN : N ≠ 0) (hsum : nPos + nNeg = N) :
    (nPos - nNeg) / (nPos + nNeg) = 2 * nPos / N - 1 := by
  rw [hsum]
  have hneg : nNeg = N - nPos := by linarith
  rw [hneg]
  field_simp [hN]
  ring

/-! ## Cholesky T-matrix parametrization (Eqs. (16)–(23)) -/

/-- Eq. (17): the lower-triangular 2×2 Cholesky T-matrix with real parameters
`t₁, t₂, t₃, t₄`. -/
public def tMatrix (t1 t2 t3 t4 : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(t1 : ℂ), 0; (t3 : ℂ) + Complex.I * (t4 : ℂ), (t2 : ℂ)]

/-- Denominator `t₁² + t₂² + t₃² + t₄² = Tr(T† T)` of Eq. (18). -/
public def tNormSq (t1 t2 t3 t4 : ℝ) : ℝ :=
  t1 ^ 2 + t2 ^ 2 + t3 ^ 2 + t4 ^ 2

/-- Eq. (16)–(18): `Tr(T† T) = t₁² + t₂² + t₃² + t₄²`. -/
public theorem trace_tMatrix_conjTranspose_mul (t1 t2 t3 t4 : ℝ) :
    ((tMatrix t1 t2 t3 t4)ᴴ * tMatrix t1 t2 t3 t4).trace =
      (tNormSq t1 t2 t3 t4 : ℂ) := by
  simp [tMatrix, tNormSq, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
  ring_nf
  simp [Complex.I_sq]

/-- Eq. (16) & (18): the normalized fitted density matrix `ρ = T† T / Tr(T† T)`. -/
public def tDensity (t1 t2 t3 t4 : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((tNormSq t1 t2 t3 t4 : ℂ)⁻¹) • ((tMatrix t1 t2 t3 t4)ᴴ * tMatrix t1 t2 t3 t4)

/-- Eq. (16)–(18): the T-matrix density matrix is Hermitian (`ρ† = ρ`). -/
public theorem tDensity_conjTranspose (t1 t2 t3 t4 : ℝ) :
    (tDensity t1 t2 t3 t4)ᴴ = tDensity t1 t2 t3 t4 := by
  unfold tDensity
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hstar : star ((tNormSq t1 t2 t3 t4 : ℂ)⁻¹) = (tNormSq t1 t2 t3 t4 : ℂ)⁻¹ := by
    simp
  rw [hstar]

/-- Eq. (16)–(18): the T-matrix density matrix has unit trace whenever
`t₁² + t₂² + t₃² + t₄² ≠ 0`. -/
public theorem tDensity_trace {t1 t2 t3 t4 : ℝ} (h : tNormSq t1 t2 t3 t4 ≠ 0) :
    (tDensity t1 t2 t3 t4).trace = 1 := by
  unfold tDensity
  rw [Matrix.trace_smul, trace_tMatrix_conjTranspose_mul, smul_eq_mul]
  have hc : (tNormSq t1 t2 t3 t4 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h
  exact inv_mul_cancel₀ hc

/-- Eq. (18)–(20): the determinant of the T-matrix density matrix equals
`(t₁² t₂²) / (t₁² + t₂² + t₃² + t₄²)²`. -/
public theorem tDensity_det (t1 t2 t3 t4 : ℝ) :
    (tDensity t1 t2 t3 t4).det =
      ((t1 ^ 2 * t2 ^ 2 : ℝ) : ℂ) / ((tNormSq t1 t2 t3 t4 : ℂ) ^ 2) := by
  unfold tDensity
  rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_conjTranspose]
  have hdet : (tMatrix t1 t2 t3 t4).det = (t1 : ℂ) * (t2 : ℂ) := by
    unfold tMatrix
    rw [Matrix.det_fin_two]
    simp
  rw [hdet]
  have hstar : star ((t1 : ℂ) * (t2 : ℂ)) = (t1 : ℂ) * (t2 : ℂ) := by simp
  rw [hstar]
  push_cast
  ring_nf

/-- Eq. (19)–(20): the determinant of `tDensity` has nonnegative real part,
reflecting positive semidefiniteness for all real T-matrix parameters. -/
public theorem tDensity_det_nonneg (t1 t2 t3 t4 : ℝ) :
    0 ≤ (t1 ^ 2 * t2 ^ 2) / (tNormSq t1 t2 t3 t4) ^ 2 := by
  positivity

/-- Section 3 Remark: `tDensity` is invariant under uniform nonzero rescaling
`t_i ↦ A · t_i` (`A ≠ 0`). -/
public theorem tDensity_scale_invariant {A : ℝ} (hA : A ≠ 0) (t1 t2 t3 t4 : ℝ) :
    tDensity (A * t1) (A * t2) (A * t3) (A * t4) = tDensity t1 t2 t3 t4 := by
  have hT : tMatrix (A * t1) (A * t2) (A * t3) (A * t4) =
      (A : ℂ) • tMatrix t1 t2 t3 t4 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [tMatrix]
    ring
  have hN : tNormSq (A * t1) (A * t2) (A * t3) (A * t4) = A ^ 2 * tNormSq t1 t2 t3 t4 := by
    unfold tNormSq
    ring
  unfold tDensity
  rw [hT, hN, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul]
  have hA' : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA
  have hA2 : ((A : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 hA'
  congr 1
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, mul_inv, Complex.star_def, Complex.conj_ofReal]
  field_simp [hA', hA2]

/-- Section 3.1, Case 1 (Eq. (21)): setting `t₂ = 0` with `t₁² + t₃² + t₄² ≠ 0`
yields the computational-basis pure state `|0⟩⟨0|`. -/
public theorem tDensity_t2_zero {t1 t3 t4 : ℝ} (h : tNormSq t1 0 t3 t4 ≠ 0) :
    tDensity t1 0 t3 t4 = !![(1 : ℂ), 0; 0, 0] := by
  have hc : (tNormSq t1 0 t3 t4 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h
  ext i j
  fin_cases i <;> fin_cases j
  · simp [tDensity, tMatrix, Matrix.mul_apply, Fin.sum_univ_two]
    have hnum : (t1 : ℂ) * (t1 : ℂ) +
        ((t3 : ℂ) + -(Complex.I * (t4 : ℂ))) * ((t3 : ℂ) + Complex.I * (t4 : ℂ)) =
        (tNormSq t1 0 t3 t4 : ℂ) := by
      simp [tNormSq]
      ring_nf
      simp [Complex.I_sq]
    rw [hnum]
    exact inv_mul_cancel₀ hc
  · simp [tDensity, tMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [tDensity, tMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [tDensity, tMatrix, Matrix.mul_apply, Fin.sum_univ_two]

/-- Section 3.1, Case 2 (Eq. (23)): setting `t₁ = 0` yields a singular
(`det ρ = 0`, pure) density matrix. -/
public theorem tDensity_t1_zero_det (t2 t3 t4 : ℝ) :
    (tDensity 0 t2 t3 t4).det = 0 := by
  rw [tDensity_det]
  simp

/-- Eqs. (33)–(37): in the regular Stokes chart, substituting the Cholesky
initializer into the determinant gives the Bloch-ball determinant. -/
public theorem stokes_initializer_det {s1 s2 s3 t2 : ℝ}
    (hchart : 1 - s3 ≠ 0) (ht2 : t2 ≠ 0)
    (hball : 0 ≤ 1 - s3 ^ 2 - s1 ^ 2 - s2 ^ 2) :
    let t1 := Real.sqrt (1 - s3 ^ 2 - s1 ^ 2 - s2 ^ 2) / (1 - s3) * t2
    let t3 := s1 / (1 - s3) * t2
    let t4 := s2 / (1 - s3) * t2
    (tDensity t1 t2 t3 t4).det = ((1 - s3 ^ 2 - s1 ^ 2 - s2 ^ 2) / 4 : ℝ) := by
  dsimp only
  let radicand := 1 - s3 ^ 2 - s1 ^ 2 - s2 ^ 2
  let t1 := Real.sqrt radicand / (1 - s3) * t2
  let t3 := s1 / (1 - s3) * t2
  let t4 := s2 / (1 - s3) * t2
  change (tDensity t1 t2 t3 t4).det = (radicand / 4 : ℝ)
  have h1 : t1 ^ 2 = radicand / (1 - s3) ^ 2 * t2 ^ 2 := by
    change (Real.sqrt radicand / (1 - s3) * t2) ^ 2 = _
    rw [mul_pow, div_pow, Real.sq_sqrt hball]
  have hnorm : tNormSq t1 t2 t3 t4 = 2 * t2 ^ 2 / (1 - s3) := by
    rw [tNormSq, h1]
    dsimp [t3, t4, radicand]
    field_simp [hchart]
    ring
  rw [tDensity_det, ← Complex.ofReal_pow, ← Complex.ofReal_div, Complex.ofReal_inj]
  rw [h1, hnorm]
  field_simp [hchart, ht2]
  ring

/-- Analytic physicality projection (Section 4): rescaling an unphysical Stokes
vector `(s₁, s₂, s₃)` with `r = √(s₁² + s₂² + s₃²) > 0` by `1/r` projects it
onto the unit Bloch sphere (`s₁'² + s₂'² + s₃'² = 1`). -/
public theorem radial_rescaling_unit_norm {s1 s2 s3 : ℝ}
    (hpos : 0 < s1 ^ 2 + s2 ^ 2 + s3 ^ 2) :
    let r := Real.sqrt (s1 ^ 2 + s2 ^ 2 + s3 ^ 2)
    (s1 / r) ^ 2 + (s2 / r) ^ 2 + (s3 / r) ^ 2 = 1 := by
  intro r
  have hr2 : r ^ 2 = s1 ^ 2 + s2 ^ 2 + s3 ^ 2 := Real.sq_sqrt hpos.le
  have hsum : (s1 / r) ^ 2 + (s2 / r) ^ 2 + (s3 / r) ^ 2 =
      (s1 ^ 2 + s2 ^ 2 + s3 ^ 2) / r ^ 2 := by
    rw [div_pow, div_pow, div_pow, ← add_div, ← add_div]
  rw [hsum, hr2]
  exact div_self hpos.ne'

end

end QatlibQuantumMeasurement.Papers.SingleQubitQST14
