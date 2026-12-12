module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! # Two-rate reconstruction in arXiv:2102.10132v1, Eqs. (7), (8), and (11) -/

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.HamProtocol21

open scoped Matrix

variable {d : ℕ}

/-- The matrix space for the computational basis of dimension `d`. -/
abbrev Operator (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

/-- Projection onto the computational-basis diagonal. -/
def diagonalProjection : Operator d →ₗ[ℂ] Operator d :=
  (Matrix.diagonalLinearMap (Fin d) ℂ ℂ).comp (Matrix.diagLinearMap (Fin d) ℂ ℂ)

private theorem diagonalProjection_apply (X : Operator d) :
    diagonalProjection X = Matrix.diagonal X.diag := rfl

/-- The scalar part of a matrix, namely `tr(X) I / d`. -/
noncomputable def scalarPart : Operator d →ₗ[ℂ] Operator d :=
  (d : ℂ)⁻¹ • (LinearMap.toSpanSingleton ℂ (Operator d) 1).comp
    (Matrix.traceLinearMap (Fin d) ℂ ℂ)

private theorem scalarPart_apply (X : Operator d) :
    scalarPart X = (X.trace / (d : ℂ)) • (1 : Operator d) := by
  change (d : ℂ)⁻¹ • (X.trace • (1 : Operator d)) = _
  rw [smul_smul, ← div_eq_inv_mul]

/-- The part of a matrix supported on entries off the computational diagonal. -/
def offDiagonal : Operator d →ₗ[ℂ] Operator d := LinearMap.id - diagonalProjection

/-- The computational diagonal with the scalar component removed. -/
noncomputable def tracelessDiagonal : Operator d →ₗ[ℂ] Operator d :=
  diagonalProjection - scalarPart

/-- Eq. (8): the supplied form-factor correction, with `r₁ = r(t)` and `r₂ = r(2t)`. -/
noncomputable def formFactorCorrection (d : ℕ) (r₁ r₂ : ℝ) : ℝ :=
  (((d : ℝ) * r₁ ^ 2 + r₂) ^ 2 - 4 * r₁ ^ 2) / (((d : ℝ) + 3) * ((d : ℝ) ^ 2 - 1))

/-- Eq. (8): the transmission coefficient `α_D(t)⁻¹` on off-diagonal entries. -/
noncomputable def offTransmission (d : ℕ) (r₁ r₂ : ℝ) : ℝ :=
  1 / ((d : ℝ) + 1) - formFactorCorrection d r₁ r₂

/-- Eq. (8): the transmission coefficient `β_D(t)⁻¹` on traceless diagonal entries. -/
noncomputable def diagTransmission (d : ℕ) (r₁ r₂ : ℝ) : ℝ :=
  1 / ((d : ℝ) + 1) + (d : ℝ) * formFactorCorrection d r₁ r₂

/-- Eq. (7), as a linear map on all matrices. On trace-one matrices the scalar part is `I/d`. -/
noncomputable def twoRateChannel (a b : ℂ) : Operator d →ₗ[ℂ] Operator d :=
  scalarPart + a • offDiagonal + b • tracelessDiagonal

private theorem twoRateChannel_apply (a b : ℂ) (X : Operator d) :
    twoRateChannel a b X = scalarPart X + a • offDiagonal X + b • tracelessDiagonal X := rfl

private theorem trace_scalarPart [NeZero d] (X : Operator d) : (scalarPart X).trace = X.trace := by
  have hd : (d : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
  rw [scalarPart_apply, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, Fintype.card_fin,
    div_mul_cancel₀ _ hd]

/-- The trace part has transmission one. -/
theorem trace_twoRateChannel [NeZero d] (a b : ℂ) (X : Operator d) :
    (twoRateChannel a b X).trace = X.trace := by
  have ht : (diagonalProjection X).trace = X.trace := by
    simp [diagonalProjection_apply, Matrix.trace, Matrix.diag]
  simp [twoRateChannel_apply, offDiagonal, tracelessDiagonal, ht, trace_scalarPart]

private theorem channel_diag (a b : ℂ) (X : Operator d) (i : Fin d) :
    twoRateChannel a b X i i = X.trace / (d : ℂ) +
      b * (X i i - X.trace / (d : ℂ)) := by
  simp [twoRateChannel_apply, scalarPart_apply, offDiagonal, tracelessDiagonal,
    diagonalProjection_apply, Matrix.diag, Matrix.smul_apply, Matrix.sub_apply]

private theorem channel_offdiag (a b : ℂ) (X : Operator d) (i j : Fin d) (h : i ≠ j) :
    twoRateChannel a b X i j = a * X i j := by
  simp [twoRateChannel_apply, scalarPart_apply, offDiagonal, tracelessDiagonal,
    diagonalProjection_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_apply_ne _ h,
    Matrix.one_apply_ne h]

/-- On a matrix with zero computational diagonal the off-diagonal transmission is `a`. -/
theorem twoRateChannel_offDiagonal (a b : ℂ) (X : Operator d) (h : ∀ i, X i i = 0) :
    twoRateChannel a b X = a • X := by
  have htrace : X.trace = 0 := by simp [Matrix.trace, Matrix.diag, h]
  ext i j
  by_cases hij : i = j
  · subst j
    simp [channel_diag, Matrix.smul_apply, htrace, h i]
  · rw [channel_offdiag _ _ _ _ _ hij]
    rfl

/-- On a traceless diagonal matrix the diagonal transmission is `b`. -/
theorem twoRateChannel_tracelessDiagonal (a b : ℂ) (X : Operator d)
    (htrace : X.trace = 0) (hdiag : ∀ i j, i ≠ j → X i j = 0) :
    twoRateChannel a b X = b • X := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [channel_diag, Matrix.smul_apply, htrace]
  · simp [channel_offdiag _ _ _ _ _ hij, hdiag i j hij, Matrix.smul_apply]

private theorem twoRateChannel_comp [NeZero d] (a b c e : ℂ) (X : Operator d) :
    twoRateChannel c e (twoRateChannel a b X) = twoRateChannel (c * a) (e * b) X := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [channel_diag, trace_twoRateChannel]
    ring
  · simp only [channel_offdiag _ _ _ _ _ hij, mul_assoc]

private theorem twoRateChannel_one (X : Operator d) : twoRateChannel 1 1 X = X := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [channel_diag, one_mul, add_sub_cancel]
  · simp [channel_offdiag _ _ _ _ _ hij]

/-- Eq. (11): the inverse applies the reciprocal off-diagonal and traceless diagonal rates. -/
noncomputable def reconstruction (a b : ℂ) : Operator d →ₗ[ℂ] Operator d :=
  twoRateChannel a⁻¹ b⁻¹

/-- When both rates are nonzero, the Eq. (11) reconstruction is a left inverse of Eq. (7). -/
theorem reconstruction_channel [NeZero d] {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (X : Operator d) : reconstruction a b (twoRateChannel a b X) = X := by
  rw [reconstruction, twoRateChannel_comp, inv_mul_cancel₀ ha, inv_mul_cancel₀ hb,
    twoRateChannel_one]

/-- When both rates are nonzero, the Eq. (11) reconstruction is also a right inverse. -/
theorem channel_reconstruction [NeZero d] {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (X : Operator d) : twoRateChannel a b (reconstruction a b X) = X := by
  rw [reconstruction, twoRateChannel_comp, mul_inv_cancel₀ ha, mul_inv_cancel₀ hb,
    twoRateChannel_one]

/-- The source normalization and two inverse coefficients on every trace-one snapshot. -/
theorem reconstruction_eq_eleven {a b : ℂ} {X : Operator d} (htrace : X.trace = 1) :
    reconstruction a b X = ((d : ℂ)⁻¹) • (1 : Operator d) +
      a⁻¹ • offDiagonal X + b⁻¹ • tracelessDiagonal X := by
  rw [reconstruction, twoRateChannel_apply, scalarPart_apply, htrace, one_div]

end QatlibQuantumMeasurement.Papers.HamProtocol21
