module

public import QatlibQuantumMeasurement.Papers.WeakMeasQST12.WeakMeasurementQST
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Pure-state rows of the weak-value table

Eqs. (3)–(6) of arXiv:1212.3655v1 follow from the finite rank-one
projector trace ratio. An orthonormal basis is represented by the columns
of a unitary matrix. Each nonzero postselection row reconstructs the state
coefficients with the phase of its postselection amplitude. The pointer
dynamics and noisy-data reconstruction are separate problems. -/

@[expose] public section

open scoped Matrix

namespace QatlibQuantumMeasurement.Papers.WeakMeasQST12

/-- The squared norm of a finite complex coordinate vector. -/
public def squaredNorm {d : ℕ} (x : Fin d → ℂ) : ℝ :=
  ∑ i, Complex.normSq (x i)

private theorem dot_self {d : ℕ} (x : Fin d → ℂ) :
    star x ⬝ᵥ x = (squaredNorm x : ℂ) := by
  rw [squaredNorm, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  change star (x i) * x i = (Complex.normSq (x i) : ℂ)
  rw [mul_comm]
  exact Complex.mul_conj _

private theorem coefficient_of_ket {d : ℕ} (ψ a b : Fin d → ℂ) :
    matrixCoefficient (ketProjector ψ) a b = (star a ⬝ᵥ ψ) * (star ψ ⬝ᵥ b) := by
  rw [matrixCoefficient, ketProjector, Matrix.vecMulVec_mulVec, dotProduct_smul,
    op_smul_eq_mul]

/-- The pure-state postselection weight is the squared modulus of its amplitude. -/
public theorem pure_postselection_weight {d : ℕ} (ψ b : Fin d → ℂ) :
    (ketProjector b * ketProjector ψ).trace = (Complex.normSq (star b ⬝ᵥ ψ) : ℂ) := by
  calc
    _ = matrixCoefficient (ketProjector ψ) b b := by
      conv_lhs => rw [ketProjector, Matrix.vecMulVec_mul, Matrix.trace_vecMulVec]
      rw [matrixCoefficient, Matrix.dotProduct_mulVec, dotProduct_comm b]
    _ = _ := by
      rw [coefficient_of_ket, Matrix.star_dotProduct ψ b]
      exact Complex.mul_conj _

/-- Equation (3) follows by evaluating the mixed-state trace ratio on `|ψ⟩⟨ψ|`. -/
public theorem pure_projector_weak_value {d : ℕ} (ψ a b : Fin d → ℂ)
    (hpost : star b ⬝ᵥ ψ ≠ 0) :
    weakValue (ketProjector b) (ketProjector a) (ketProjector ψ) =
      (star b ⬝ᵥ a) * (star a ⬝ᵥ ψ) / (star b ⬝ᵥ ψ) := by
  rw [weakValue_rankOne_eq, coefficient_of_ket, coefficient_of_ket,
    Matrix.star_dotProduct ψ b]
  have hconj : star (star b ⬝ᵥ ψ) ≠ 0 := star_ne_zero.mpr hpost
  field_simp

/-- Coordinates in a basis represented by its columns. -/
public def basisCoefficients {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (ψ : Fin d → ℂ) :
    Fin d → ℂ :=
  Aᴴ *ᵥ ψ

private theorem basisCoefficient_apply {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℂ) (ψ : Fin d → ℂ) (i : Fin d) :
    basisCoefficients A ψ i = star (A.col i) ⬝ᵥ ψ := rfl

/-- Coordinates in an orthonormal column basis preserve the squared norm. -/
public theorem basisCoefficients_norm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (hA : Aᴴ * A = 1) (ψ : Fin d → ℂ) :
    squaredNorm (basisCoefficients A ψ) = squaredNorm ψ := by
  have h : A * Aᴴ = 1 := mul_eq_one_comm.mp hA
  have heq : (squaredNorm (basisCoefficients A ψ) : ℂ) = (squaredNorm ψ : ℂ) := by
    rw [← dot_self, ← dot_self, basisCoefficients, Matrix.star_mulVec,
      Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
  exact_mod_cast heq

/-- The weak values in one postselection row, ordered by the measured basis. -/
public noncomputable def pureWeakRow {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (ψ b : Fin d → ℂ) (i : Fin d) : ℂ :=
  weakValue (ketProjector b) (ketProjector (A.col i)) (ketProjector ψ)

/-- Equation (4), with the measured weak value defined by the projector trace. -/
public theorem pure_coefficient_from_trace {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (ψ b : Fin d → ℂ) (hpost : star b ⬝ᵥ ψ ≠ 0) (i : Fin d)
    (hOverlap : star b ⬝ᵥ A.col i ≠ 0) :
    basisCoefficients A ψ i =
      pureWeakRow A ψ b i / (star b ⬝ᵥ A.col i) * (star b ⬝ᵥ ψ) := by
  rw [basisCoefficient_apply, pureWeakRow, pure_projector_weak_value ψ (A.col i) b hpost]
  field_simp

/-- Readout ratios after dividing by the respective known overlaps. -/
public noncomputable def overlapCorrectedRow {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (ψ b : Fin d → ℂ) (i : Fin d) : ℂ :=
  pureWeakRow A ψ b i / (star b ⬝ᵥ A.col i)

/-- Divide each coordinate by the norm of its row. -/
public noncomputable def normalizedRow {d : ℕ} (q : Fin d → ℂ) (i : Fin d) : ℂ :=
  q i / (Real.sqrt (squaredNorm q) : ℂ)

/-- The phase retained in the postselection amplitude. -/
public noncomputable def amplitudePhase (c : ℂ) : ℂ :=
  c / (‖c‖ : ℂ)

/-- A nonzero postselection amplitude contributes only a unit phase. -/
public theorem amplitudePhase_unit {c : ℂ} (hc : c ≠ 0) :
    Complex.normSq (amplitudePhase c) = 1 := by
  rw [amplitudePhase, Complex.normSq_div, Complex.normSq_ofReal,
    ← sq, Complex.sq_norm]
  exact div_self (by simpa [Complex.normSq_eq_zero] using hc)

/-- Equation (5): normalization removes the postselection magnitude from
the overlap-corrected row, leaving exactly its unit phase. -/
public theorem reconstruct_normalized_row {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℂ) (hA : Aᴴ * A = 1) (ψ b : Fin d → ℂ)
    (hψ : squaredNorm ψ = 1) (hpost : star b ⬝ᵥ ψ ≠ 0)
    (hOverlap : ∀ i, star b ⬝ᵥ A.col i ≠ 0) (i : Fin d) :
    basisCoefficients A ψ i = amplitudePhase (star b ⬝ᵥ ψ) *
      normalizedRow (overlapCorrectedRow A ψ b) i := by
  let α : ℂ := star b ⬝ᵥ ψ
  let q := overlapCorrectedRow A ψ b
  have hq (j : Fin d) : q j = basisCoefficients A ψ j / α := by
    apply (eq_div_iff hpost).2
    exact (pure_coefficient_from_trace A ψ b hpost j (hOverlap j)).symm
  have hqNorm : squaredNorm q = (Complex.normSq α)⁻¹ := by
    simp only [squaredNorm, hq, Complex.normSq_div]
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    change squaredNorm (basisCoefficients A ψ) * (Complex.normSq α)⁻¹ = _
    rw [basisCoefficients_norm A hA, hψ, one_mul]
  have hden : Real.sqrt (squaredNorm q) = ‖α‖⁻¹ := by
    rw [hqNorm, Real.sqrt_inv, Complex.norm_def]
  have hnorm : (‖α‖ : ℂ) ≠ 0 := by
    exact_mod_cast (norm_ne_zero_iff.mpr hpost)
  change basisCoefficients A ψ i = amplitudePhase α * normalizedRow q i
  rw [amplitudePhase, normalizedRow, hq, hden, Complex.ofReal_inv]
  have hα : α ≠ 0 := hpost
  field_simp

/-- Each valid postselection row determines the original state vector after
restoring its unit phase and summing in the measured basis. -/
public theorem reconstruct_pure_state {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℂ) (hA : Aᴴ * A = 1) (ψ b : Fin d → ℂ)
    (hψ : squaredNorm ψ = 1) (hpost : star b ⬝ᵥ ψ ≠ 0)
    (hOverlap : ∀ i, star b ⬝ᵥ A.col i ≠ 0) :
    ψ = A *ᵥ (fun i => amplitudePhase (star b ⬝ᵥ ψ) *
      normalizedRow (overlapCorrectedRow A ψ b) i) := by
  have hcoord := funext (reconstruct_normalized_row A hA ψ b hψ hpost hOverlap)
  rw [← hcoord, basisCoefficients, Matrix.mulVec_mulVec, mul_eq_one_comm.mp hA,
    Matrix.one_mulVec]

/-- The overlap-corrected row reconstructs the pure density operator without
the phase of the postselection amplitude. -/
public theorem reconstruct_pure_projector {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℂ) (hA : Aᴴ * A = 1) (ψ b : Fin d → ℂ)
    (hψ : squaredNorm ψ = 1) (hpost : star b ⬝ᵥ ψ ≠ 0)
    (hOverlap : ∀ i, star b ⬝ᵥ A.col i ≠ 0) :
    ketProjector ψ = ketProjector (A *ᵥ normalizedRow (overlapCorrectedRow A ψ b)) := by
  let c := amplitudePhase (star b ⬝ᵥ ψ)
  let q := normalizedRow (overlapCorrectedRow A ψ b)
  have hstate : ψ = A *ᵥ (c • q) := reconstruct_pure_state A hA ψ b hψ hpost hOverlap
  have hc : c * star c = 1 := by
    rw [show c * star c = (Complex.normSq c : ℂ) from Complex.mul_conj _]
    exact_mod_cast amplitudePhase_unit hpost
  change ketProjector ψ = ketProjector (A *ᵥ q)
  conv_lhs => rw [hstate]
  rw [Matrix.mulVec_smul, ketProjector, star_smul, Matrix.smul_vecMulVec,
    Matrix.vecMulVec_smul, smul_smul, hc, one_smul]
  rfl

/-- The postselection probabilities in an orthonormal basis form a complete
distribution for a unit pure state. -/
public theorem postselection_weights_sum_one {d : ℕ}
    (B : Matrix (Fin d) (Fin d) ℂ) (hB : Bᴴ * B = 1)
    (ψ : Fin d → ℂ) (hψ : squaredNorm ψ = 1) :
    (∑ j, (ketProjector (B.col j) * ketProjector ψ).trace) = 1 := by
  simp only [pure_postselection_weight, ← basisCoefficient_apply, ← Complex.ofReal_sum]
  change (squaredNorm (basisCoefficients B ψ) : ℂ) = 1
  rw [basisCoefficients_norm B hB, hψ, Complex.ofReal_one]

/-- Equation (6): in the mutually unbiased case the common overlap magnitude
cancels, leaving the conjugate of the phase of each overlap. -/
public theorem reconstruct_mutually_unbiased_row {d : ℕ} (hd : 0 < d)
    (A : Matrix (Fin d) (Fin d) ℂ) (hA : Aᴴ * A = 1) (ψ b : Fin d → ℂ)
    (hψ : squaredNorm ψ = 1) (hpost : star b ⬝ᵥ ψ ≠ 0)
    (ζ : Fin d → ℂ) (hζ : ∀ j, Complex.normSq (ζ j) = 1)
    (hβ : ∀ j, star b ⬝ᵥ A.col j = ζ j / (Real.sqrt (d : ℝ) : ℂ))
    (i : Fin d) :
    basisCoefficients A ψ i = amplitudePhase (star b ⬝ᵥ ψ) * star (ζ i) *
      normalizedRow (pureWeakRow A ψ b) i := by
  let R := Real.sqrt (d : ℝ)
  let W := pureWeakRow A ψ b
  let q := overlapCorrectedRow A ψ b
  have hR : 0 < R := Real.sqrt_pos.2 (by exact_mod_cast hd)
  have hRC : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hζmul (j : Fin d) : ζ j * star (ζ j) = 1 := by
    rw [show ζ j * star (ζ j) = (Complex.normSq (ζ j) : ℂ) from Complex.mul_conj _,
      hζ j, Complex.ofReal_one]
  have hζne (j : Fin d) : ζ j ≠ 0 := left_ne_zero_of_mul (hζmul j ▸ one_ne_zero)
  have hOver (j : Fin d) : star b ⬝ᵥ A.col j ≠ 0 :=
    (hβ j).trans_ne (div_ne_zero (hζne j) hRC)
  have hq (j : Fin d) : q j = (R : ℂ) * star (ζ j) * W j := by
    change W j / (star b ⬝ᵥ A.col j) = _
    rw [hβ, div_div_eq_mul_div, div_eq_mul_inv, inv_eq_of_mul_eq_one_right (hζmul j)]
    ring
  have hqNorm : squaredNorm q = (R * R) * squaredNorm W := by
    simp only [squaredNorm, hq, Complex.normSq_mul, Complex.normSq_ofReal,
      Complex.star_def, Complex.normSq_conj, hζ, mul_one, Finset.mul_sum]
  have hden : Real.sqrt (squaredNorm q) = R * Real.sqrt (squaredNorm W) := by
    rw [hqNorm, Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self hR.le]
  have hr := reconstruct_normalized_row A hA ψ b hψ hpost hOver i
  change basisCoefficients A ψ i = amplitudePhase (star b ⬝ᵥ ψ) * normalizedRow q i at hr
  rw [hr, normalizedRow, hq, hden, Complex.ofReal_mul, mul_assoc (R : ℂ),
    mul_div_mul_left _ _ hRC, normalizedRow, mul_div_assoc, mul_assoc]

end QatlibQuantumMeasurement.Papers.WeakMeasQST12
