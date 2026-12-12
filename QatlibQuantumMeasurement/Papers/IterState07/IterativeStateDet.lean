module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

open scoped Matrix

namespace QatlibQuantumMeasurement.Papers.IterState07

variable {n : ℕ}

/-! ## Real diagonal rescalings and the imposition step `ρ ↦ R ρ R` -/

/-- The real diagonal matrix `R = diag r` that rescales the moduli of the
expansion coefficients in the physical imposition operator of Eq. (6). -/
public def scaleMatrix (r : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal (fun i => (r i : ℂ))

/-- Entrywise description of the real diagonal rescaling matrix: only the
diagonal carries the moduli `rᵢ` of Eq. (6). -/
public theorem scaleMatrix_apply (r : Fin n → ℝ) (i j : Fin n) :
    scaleMatrix r i j = if i = j then (r i : ℂ) else 0 := by
  simp [scaleMatrix, Matrix.diagonal]

/-- The physical-imposition step `ρ ↦ R ρ R` in matrix form: the moduli of the
expansion coefficients are rescaled by the real diagonal `r` while all phases
are kept, matching the imposition operator `T_A^Φ` of Eq. (6). -/
public def imposeMap (r : Fin n → ℝ) (ρ : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  scaleMatrix r * ρ * scaleMatrix r

/-- Entrywise form of one imposition step: `(R ρ R)_{ij} = rᵢ ρ_{ij} rⱼ`, the
matrix form of Eq. (6). -/
public theorem imposeMap_apply (r : Fin n → ℝ) (ρ : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    imposeMap r ρ i j = (r i : ℂ) * ρ i j * (r j : ℂ) := by
  simp [imposeMap, scaleMatrix, Matrix.diagonal_mul, Matrix.mul_diagonal]

/-- Auxiliary algebraic fact for Eq. (6): a real modulus is self-adjoint as a
complex number, `star (r : ℂ) = (r : ℂ)`. -/
public theorem star_ofReal_eq (x : ℝ) : star (x : ℂ) = (x : ℂ) := by
  apply Complex.ext <;> simp

/-- The real diagonal rescaling is self-adjoint, `Rᴴ = R`, as required by the
real moduli of Eq. (6). -/
public theorem scaleMatrix_conjTranspose (r : Fin n → ℝ) :
    (scaleMatrix r)ᴴ = scaleMatrix r := by
  ext i j
  by_cases h : i = j
  · rw [h]
    simp [scaleMatrix, Matrix.diagonal, star_ofReal_eq]
  · simp [scaleMatrix, Matrix.diagonal, h, Ne.symm h]

/-- Hermiticity is preserved by the imposition step: `ρᴴ = ρ` implies
`(R ρ R)ᴴ = R ρ R`, so the step of Eq. (6) preserves the Hermiticity of
states. -/
public theorem imposeMap_conjTranspose (r : Fin n → ℝ) (ρ : Matrix (Fin n) (Fin n) ℂ)
    (hρ : ρᴴ = ρ) : (imposeMap r ρ)ᴴ = imposeMap r ρ := by
  simp only [imposeMap, Matrix.conjTranspose_mul, scaleMatrix_conjTranspose, hρ, mul_assoc]

/-- Predicate form of Hermiticity: `Mᴴ = M`. -/
public def IsHermitianMatrix (M : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  Mᴴ = M

/-- The imposition step of Eq. (6) preserves Hermiticity of the state matrix. -/
public theorem imposeMap_isHermitian (r : Fin n → ℝ) {ρ : Matrix (Fin n) (Fin n) ℂ}
    (hρ : IsHermitianMatrix ρ) : IsHermitianMatrix (imposeMap r ρ) :=
  imposeMap_conjTranspose r ρ hρ

/-! ## Quadratic-form positivity -/

/-- Quadratic form `xᴴ M x = ∑ᵢ ∑ⱼ conj(xᵢ) Mᵢⱼ xⱼ` of a complex matrix; this is
the form in which the imposition step of Eq. (6) acts diagonally. -/
public def quadForm (M : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) : ℂ :=
  ∑ i, ∑ j, star (x i) * M i j * x j

/-- Positivity through the quadratic form: the real part of `xᴴ M x` is
nonnegative for every vector `x`; for Hermitian matrices this is positive
semidefiniteness, the state-positivity property preserved by Eq. (6). -/
public def QuadFormNonneg (M : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ x : Fin n → ℂ, 0 ≤ (quadForm M x).re

/-- The quadratic form of `R ρ R` is the quadratic form of `ρ` evaluated at the
rescaled vector `xᵢ ↦ rᵢ xᵢ`; the phases encoded in `x` are untouched, as in
Eq. (6). -/
public theorem quadForm_imposeMap (r : Fin n → ℝ) (ρ : Matrix (Fin n) (Fin n) ℂ)
    (x : Fin n → ℂ) :
    quadForm (imposeMap r ρ) x = quadForm ρ (fun i => (r i : ℂ) * x i) := by
  simp only [quadForm, imposeMap_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [star_mul, star_ofReal_eq]
  ring

/-- The imposition step of Eq. (6) preserves quadratic-form positivity. -/
public theorem imposeMap_quadFormNonneg (r : Fin n → ℝ) {ρ : Matrix (Fin n) (Fin n) ℂ}
    (hρ : QuadFormNonneg ρ) : QuadFormNonneg (imposeMap r ρ) := by
  intro x
  rw [quadForm_imposeMap]
  exact hρ (fun i => (r i : ℂ) * x i)

/-! ## Trace normalization -/

/-- Trace of one imposition step: `tr(R ρ R) = ∑ᵢ rᵢ ρᵢᵢ rᵢ`, the diagonal
action of Eq. (6). -/
public theorem trace_imposeMap (r : Fin n → ℝ) (ρ : Matrix (Fin n) (Fin n) ℂ) :
    (imposeMap r ρ).trace = ∑ i, (r i : ℂ) * ρ i i * (r i : ℂ) := by
  simp [Matrix.trace, imposeMap_apply]

/-- Trace normalization: if the imposed diagonal reproduces a normalized
distribution `p` (`∑ᵢ pᵢ = 1`), the imposed matrix has unit trace, i.e. it is
normalized as a density matrix (Sec. III, Eq. (6)). -/
public theorem trace_imposeMap_eq_one {r : Fin n → ℝ} {ρ : Matrix (Fin n) (Fin n) ℂ}
    {p : Fin n → ℝ} (hdiag : ∀ i, (r i : ℂ) * ρ i i * (r i : ℂ) = (p i : ℂ))
    (hsum : ∑ i, (p i : ℂ) = 1) : (imposeMap r ρ).trace = 1 := by
  rw [trace_imposeMap]
  rw [Finset.sum_congr rfl fun i _ => hdiag i]
  rw [hsum]

/-- The measured-distribution rescaling `rᵢ = √(pᵢ/qᵢ)` used by the iterative
algorithm: it imposes the measured distribution `p` on the diagonal `q` of the
current iterate (Eq. (6)). -/
public noncomputable def measureScaling (p q : Fin n → ℝ) : Fin n → ℝ :=
  fun i => Real.sqrt (p i / q i)

/-- The measured-distribution rescaling reproduces the data on the diagonal:
`rᵢ² qᵢ = pᵢ`, the diagonal constraint of Eq. (6). -/
public theorem measureScaling_sq_mul {p q : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hq : ∀ i, 0 < q i) (i : Fin n) :
    measureScaling p q i ^ 2 * q i = p i := by
  have hpq : 0 ≤ p i / q i := div_nonneg (hp i) (le_of_lt (hq i))
  have hqne : q i ≠ 0 := ne_of_gt (hq i)
  have hsq : measureScaling p q i ^ 2 = p i / q i := by
    simpa [measureScaling] using Real.sq_sqrt hpq
  rw [hsq]
  field_simp

/-- One algorithmic step with the measured rescaling is trace-normalized: if
the state has diagonal `q` and `p` is a normalized distribution, then
`tr(R ρ R) = 1` (density-matrix normalization, Sec. III, Eq. (6)). -/
public theorem trace_measureScaling_imposeMap {p q : Fin n → ℝ}
    {ρ : Matrix (Fin n) (Fin n) ℂ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i)
    (hdiag : ∀ i, ρ i i = (q i : ℂ)) (hsum : ∑ i, (p i : ℂ) = 1) :
    (imposeMap (measureScaling p q) ρ).trace = 1 := by
  refine trace_imposeMap_eq_one (p := p) ?_ hsum
  intro i
  have hsq : measureScaling p q i ^ 2 * q i = p i := measureScaling_sq_mul hp hq i
  have hcast : ((measureScaling p q i * q i * measureScaling p q i : ℝ) : ℂ) = (p i : ℂ) := by
    have h : measureScaling p q i * q i * measureScaling p q i
        = measureScaling p q i ^ 2 * q i := by ring
    rw [h, hsq]
  rw [hdiag i, ← hcast]
  push_cast
  ring

/-! ## Fixed points and likelihood optimality -/

/-- A matrix is a fixed point of the imposition step when `R ρ R = ρ`; by
Sec. III these are exactly the states whose distribution for the measured
observable equals the imposed one. -/
public def IsFixedPoint (r : Fin n → ℝ) (ρ : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  imposeMap r ρ = ρ

/-- The identity rescaling fixes every matrix, `I ρ I = ρ`; this is the
trivial fixed point of the step of Eq. (6). -/
public theorem imposeMap_one (ρ : Matrix (Fin n) (Fin n) ℂ) :
    imposeMap (fun _ => (1 : ℝ)) ρ = ρ := by
  ext i j
  simp [imposeMap_apply]

/-- At a fixed point of the imposition step the diagonal is unchanged:
`rᵢ ρᵢᵢ rᵢ = ρᵢᵢ` (Sec. III, fix points of `T_A^Φ`). -/
public theorem fixedPoint_diag {r : Fin n → ℝ} {ρ : Matrix (Fin n) (Fin n) ℂ}
    (h : IsFixedPoint r ρ) (i : Fin n) :
    (r i : ℂ) * ρ i i * (r i : ℂ) = ρ i i := by
  have h' : imposeMap r ρ = ρ := h
  have hii : imposeMap r ρ i i = ρ i i := congrFun (congrFun h' i) i
  simpa [imposeMap_apply] using hii

/-- Fixed-point likelihood optimality: with the measured rescaling
`rᵢ = √(pᵢ/qᵢ)`, a fixed point of the algorithm is a state whose diagonal
distribution equals the measured distribution, `pᵢ = qᵢ`; this is the
likelihood-stationarity condition of the iterative scheme (Sec. III). -/
public theorem fixedPoint_distribution_eq {p q : Fin n → ℝ}
    {ρ : Matrix (Fin n) (Fin n) ℂ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i)
    (hdiag : ∀ i, ρ i i = (q i : ℂ))
    (hfix : IsFixedPoint (measureScaling p q) ρ) (i : Fin n) : p i = q i := by
  have hd : (measureScaling p q i : ℂ) * (q i : ℂ) * (measureScaling p q i : ℂ)
      = (q i : ℂ) := by
    have h' := fixedPoint_diag hfix i
    rwa [hdiag i] at h'
  have hreal : measureScaling p q i * q i * measureScaling p q i = q i := by
    have hcast : ((measureScaling p q i * q i * measureScaling p q i : ℝ) : ℂ)
        = (q i : ℂ) := by
      push_cast
      exact hd
    simpa using congrArg Complex.re hcast
  have h2 : measureScaling p q i ^ 2 * q i = q i := by
    rw [show measureScaling p q i ^ 2 * q i
        = measureScaling p q i * q i * measureScaling p q i by ring]
    exact hreal
  have hsq : measureScaling p q i ^ 2 = 1 := by
    have h2' : measureScaling p q i ^ 2 * q i = 1 * q i := by
      rw [one_mul]
      exact h2
    exact mul_right_cancel₀ (ne_of_gt (hq i)) h2'
  have hpq : 0 ≤ p i / q i := div_nonneg (hp i) (le_of_lt (hq i))
  have hqne : q i ≠ 0 := ne_of_gt (hq i)
  have hratio : p i / q i = 1 := by
    rw [← Real.sq_sqrt hpq]
    exact hsq
  calc p i = p i / q i * q i := by field_simp
    _ = 1 * q i := by rw [hratio]
    _ = q i := one_mul (q i)

/-- Converse direction of fixed-point optimality: if the measured distribution
already equals the state distribution, the rescaling is the identity and the
imposition step of Eq. (6) does not move the state. -/
public theorem fixedPoint_of_distribution_eq {p q : Fin n → ℝ}
    {ρ : Matrix (Fin n) (Fin n) ℂ} (hq : ∀ i, q i ≠ 0) (hpq : ∀ i, p i = q i) :
    IsFixedPoint (measureScaling p q) ρ := by
  have h1 : measureScaling p q = fun _ => (1 : ℝ) := by
    funext i
    simp [measureScaling, hpq i, hq i]
  show imposeMap (measureScaling p q) ρ = ρ
  rw [h1]
  exact imposeMap_one ρ

/-- Fixed points of the measured-rescaling algorithm are exactly the states
whose diagonal distribution equals the data: the likelihood-stationarity
condition of the iterative state-determination scheme (Sec. III). -/
public theorem fixedPoint_iff_distribution_eq {p q : Fin n → ℝ}
    {ρ : Matrix (Fin n) (Fin n) ℂ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i)
    (hdiag : ∀ i, ρ i i = (q i : ℂ)) :
    IsFixedPoint (measureScaling p q) ρ ↔ ∀ i, p i = q i :=
  ⟨fun h i => fixedPoint_distribution_eq hp hq hdiag h i,
   fun h => fixedPoint_of_distribution_eq (fun i => ne_of_gt (hq i)) h⟩

/-! ## Invariance along the iteration -/

/-- `k`-fold iteration of the imposition step with a fixed rescaling `r`. -/
public def iterateImpose (r : Fin n → ℝ) (k : ℕ)
    (ρ : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Nat.rec ρ (fun _ ih => imposeMap r ih) k

/-- Every iterate of the algorithm remains Hermitian (Sec. III, Eq. (6)). -/
public theorem iterateImpose_isHermitian (r : Fin n → ℝ) (k : ℕ)
    {ρ : Matrix (Fin n) (Fin n) ℂ} (hρ : IsHermitianMatrix ρ) :
    IsHermitianMatrix (iterateImpose r k ρ) := by
  induction k with
  | zero => exact hρ
  | succ k ih => exact imposeMap_isHermitian r ih

/-- Every iterate of the algorithm has a nonnegative quadratic form (Sec. III,
Eq. (6)). -/
public theorem iterateImpose_quadFormNonneg (r : Fin n → ℝ) (k : ℕ)
    {ρ : Matrix (Fin n) (Fin n) ℂ} (hρ : QuadFormNonneg ρ) :
    QuadFormNonneg (iterateImpose r k ρ) := by
  induction k with
  | zero => exact hρ
  | succ k ih => exact imposeMap_quadFormNonneg r ih

end QatlibQuantumMeasurement.Papers.IterState07

end
