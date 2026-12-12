module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-! # Finite pure-state quadrature and attained fidelity

The tensor basis is indexed by words. The symmetric projector in
arXiv:quant-ph/0410207v3 is the average of actual tensor permutations.
An exact finite moment gives the corresponding POVM on its range. -/

@[expose] public section

open scoped ComplexOrder Matrix

namespace QatlibQuantumMeasurement.Papers.FinitePureEst05

/-- Coordinate basis of the tensor power, indexed by words of length `N`. -/
public abbrev TensorBasis (ι : Type*) (N : ℕ) := Fin N → ι

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A]

/-- The action of a permutation of tensor factors on tensor-basis indices. -/
public def tensorPerm {N : ℕ} (p : Equiv.Perm (Fin N)) :
    Equiv.Perm (TensorBasis ι N) where
  toFun x := x ∘ p
  invFun x := x ∘ p.symm
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

/-- The orthogonal projector onto the totally symmetric tensor subspace. -/
public noncomputable def symmetricProjector (ι : Type*) [Fintype ι] [DecidableEq ι] (N : ℕ) :
    Matrix (TensorBasis ι N) (TensorBasis ι N) ℂ :=
  ((Fintype.card (Equiv.Perm (Fin N)) : ℂ)⁻¹) •
    ∑ p : Equiv.Perm (Fin N), (tensorPerm (ι := ι) p).permMatrix ℂ

private theorem projector_apply {N : ℕ} (x : TensorBasis ι N → ℂ) (i : TensorBasis ι N) :
    (symmetricProjector ι N *ᵥ x) i =
      (Fintype.card (Equiv.Perm (Fin N)) : ℂ)⁻¹ * ∑ p : Equiv.Perm (Fin N), x (i ∘ p) := by
  simp only [symmetricProjector, Matrix.smul_mulVec, Matrix.sum_mulVec, Matrix.permMatrix_mulVec,
    Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Function.comp_apply, tensorPerm, Equiv.coe_fn_mk]

private theorem projector_image_invariant {N : ℕ} (x : TensorBasis ι N → ℂ)
    (p : Equiv.Perm (Fin N)) (i : TensorBasis ι N) :
    (symmetricProjector ι N *ᵥ x) (i ∘ p) = (symmetricProjector ι N *ᵥ x) i := by
  rw [projector_apply, projector_apply]
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft p) (fun q : Equiv.Perm (Fin N) => x (i ∘ q))

/-- The projector fixes precisely the vectors invariant under all tensor-factor permutations. -/
public theorem symmetricProjector_fixed_iff {N : ℕ} (x : TensorBasis ι N → ℂ) :
    symmetricProjector ι N *ᵥ x = x ↔
      ∀ (p : Equiv.Perm (Fin N)) (i : TensorBasis ι N), x (i ∘ p) = x i := by
  constructor
  · intro h p i
    simpa only [h] using projector_image_invariant x p i
  · intro hx
    funext i
    rw [projector_apply]
    simp [hx, ← Nat.cast_smul_eq_nsmul ℂ, smul_eq_mul]

/-- The permutation average is a self-adjoint idempotent. -/
public theorem symmetricProjector_isProjection (ι : Type*) [Fintype ι] [DecidableEq ι] (N : ℕ) :
    (symmetricProjector ι N).IsHermitian ∧
      symmetricProjector ι N * symmetricProjector ι N = symmetricProjector ι N := by
  constructor
  · change (symmetricProjector ι N)ᴴ = _
    have hInv (p : Equiv.Perm (Fin N)) : (tensorPerm (ι := ι) p)⁻¹ = tensorPerm p⁻¹ := rfl
    have hc : star ((Fintype.card (Equiv.Perm (Fin N)) : ℂ)⁻¹) =
        (Fintype.card (Equiv.Perm (Fin N)) : ℂ)⁻¹ := by simp
    unfold symmetricProjector
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum, hc]
    simp only [Matrix.conjTranspose_permMatrix, hInv]
    exact congrArg ((Fintype.card (Equiv.Perm (Fin N)) : ℂ)⁻¹ • ·)
      (Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin N))) (fun p => (tensorPerm (ι := ι) p).permMatrix ℂ))
  · apply Matrix.mulVec_injective
    funext x
    rw [← Matrix.mulVec_mulVec]
    exact (symmetricProjector_fixed_iff _).2 (projector_image_invariant x)

/-- The coordinates of `φ` prepared in `N` identical copies. -/
public def copyKet (N : ℕ) (φ : ι → ℂ) (i : TensorBasis ι N) : ℂ :=
  ∏ t, φ (i t)

/-- Rank-one ket operator. It is a projector for a unit ket. -/
public def ketOperator (φ : ι → ℂ) : Matrix ι ι ℂ :=
  Matrix.vecMulVec φ (star φ)

/-- The actual tensor power of the pure-state projector in product coordinates. -/
public def copyProjector (N : ℕ) (φ : ι → ℂ) :
    Matrix (TensorBasis ι N) (TensorBasis ι N) ℂ :=
  ketOperator (copyKet N φ)

omit [Fintype ι] [DecidableEq ι] in
/-- The entries of the copy projector are the monomials in Eq. (13). -/
public theorem copyProjector_entry (N : ℕ) (φ : ι → ℂ) (i j : TensorBasis ι N) :
    copyProjector N φ i j = ∏ t, (φ (i t) * star (φ (j t))) := by
  simp [copyProjector, ketOperator, copyKet, Matrix.vecMulVec_apply, star_prod,
    Finset.prod_mul_distrib]

/-- An identical-copy pure-state operator lies in the symmetric subspace. -/
public theorem symmetricProjector_mul_copy (N : ℕ) (φ : ι → ℂ) :
    symmetricProjector ι N * copyProjector N φ = copyProjector N φ := by
  have h : symmetricProjector ι N *ᵥ copyKet N φ = copyKet N φ :=
    (symmetricProjector_fixed_iff _).2 (fun p i => Equiv.prod_comp p (fun t => φ (i t)))
  rw [copyProjector, ketOperator, Matrix.mul_vecMulVec, h]

omit [DecidableEq ι] in
private theorem copy_inner_pow (N : ℕ) (φ ψ : ι → ℂ) :
    star (copyKet N φ) ⬝ᵥ copyKet N ψ = (star φ ⬝ᵥ ψ) ^ N := by
  unfold dotProduct
  simp only [Pi.star_apply, copyKet, star_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (_ : Fin N) (i : ι) => star (φ i) * ψ i),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem dot_self_real {κ : Type*} [Fintype κ] (x : κ → ℂ) :
    star x ⬝ᵥ x = (↑(∑ i, Complex.normSq (x i)) : ℂ) := by
  rw [dotProduct, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact Complex.normSq_eq_conj_mul_self.symm

omit [DecidableEq ι] in
/-- Tensor copies of a unit pure state have trace one. -/
public theorem copyProjector_trace_one (N : ℕ) (φ : ι → ℂ)
    (hφ : (∑ i, Complex.normSq (φ i)) = 1) : (copyProjector N φ).trace = 1 := by
  rw [copyProjector, ketOperator, Matrix.trace_vecMulVec, dotProduct_comm, copy_inner_pow,
    dot_self_real, hφ, Complex.ofReal_one, one_pow]

omit [DecidableEq ι] in
/-- For a unit ket the copy operator is a self-adjoint idempotent. -/
public theorem copyProjector_isProjection (N : ℕ) (φ : ι → ℂ)
    (hφ : (∑ i, Complex.normSq (φ i)) = 1) :
    (copyProjector N φ).IsHermitian ∧ copyProjector N φ * copyProjector N φ = copyProjector N φ := by
  constructor
  · change (copyProjector N φ)ᴴ = _
    simp [copyProjector, ketOperator, Matrix.conjTranspose_vecMulVec]
  · unfold copyProjector ketOperator
    rw [Matrix.vecMulVec_mul_vecMulVec, copy_inner_pow, dot_self_real, hφ, Complex.ofReal_one,
      one_pow, one_smul]

private theorem pure_overlap_trace {κ : Type*} [Fintype κ] (φ ψ : κ → ℂ) :
    (ketOperator φ * ketOperator ψ).trace = (Complex.normSq (star φ ⬝ᵥ ψ) : ℂ) := by
  rw [ketOperator, ketOperator, Matrix.vecMulVec_mul_vecMulVec, Matrix.trace_vecMulVec,
    dotProduct_smul, smul_eq_mul, dotProduct_comm φ, Matrix.star_dotProduct ψ φ]
  exact Complex.mul_conj _

omit [DecidableEq ι] in
/-- The trace overlap of two pure tensor powers is the corresponding power
of the single-copy squared overlap. -/
public theorem copy_overlap_trace (N : ℕ) (φ ψ : ι → ℂ) :
    (copyProjector N φ * copyProjector N ψ).trace =
      (↑(Complex.normSq (star φ ⬝ᵥ ψ) ^ N) : ℂ) := by
  rw [copyProjector, copyProjector, pure_overlap_trace, copy_inner_pow, map_pow]

/-- The binomial dimension factor `d_N` used by the paper. -/
public def dimensionFactor (d N : ℕ) : ℕ := d.multichoose N

private theorem dimensionFactor_pos (d N : ℕ) (hd : 0 < d) : 0 < dimensionFactor d N := by
  rw [dimensionFactor, Nat.multichoose_eq]
  exact Nat.choose_pos (by omega)

/-- The ratio of the paper's two consecutive dimension factors. -/
public theorem dimensionFactor_ratio (d N : ℕ) (hd : 0 < d) :
    (dimensionFactor d N : ℝ) / dimensionFactor d (N + 1) = ((N : ℝ) + 1) / (N + d) := by
  let m := d + N - 1
  have hm : m + 1 = d + (N + 1) - 1 := by dsimp [m]; omega
  have hm' : m + 1 = N + d := by dsimp [m]; omega
  have hmul : dimensionFactor d N * (N + d) = dimensionFactor d (N + 1) * (N + 1) := by
    rw [dimensionFactor, dimensionFactor, Nat.multichoose_eq, Nat.multichoose_eq, ← hm, ← hm']
    exact (Nat.choose_mul_succ_eq m N).trans (Nat.choose_succ_right_eq (m + 1) N).symm
  have h₁ : (dimensionFactor d (N + 1) : ℝ) ≠ 0 := by
    exact_mod_cast (dimensionFactor_pos d (N + 1) hd).ne'
  have h₂ : (N : ℝ) + d ≠ 0 := by exact_mod_cast (show N + d ≠ 0 by omega)
  apply (div_eq_div_iff h₁ h₂).2
  exact_mod_cast hmul.trans (mul_comm _ _)

/-- The finite weighted tensor moment on the left of Eq. (11). -/
public noncomputable def tensorMoment (N : ℕ) (φ : A → ι → ℂ) (w : A → ℝ) :
    Matrix (TensorBasis ι N) (TensorBasis ι N) ℂ :=
  ∑ a, (w a : ℂ) • copyProjector N (φ a)

/-- The exact finite moment required in Eq. (11) at the selected copy order. -/
public def ExactMoment (N : ℕ) (φ : A → ι → ℂ) (w : A → ℝ) : Prop :=
  tensorMoment N φ w =
    ((dimensionFactor (Fintype.card ι) N : ℂ)⁻¹) • symmetricProjector ι N

/-- Eq. (13) and the tensor operator form of Eq. (11) are equivalent. -/
public theorem exactMoment_iff_coordinates (N : ℕ) (φ : A → ι → ℂ) (w : A → ℝ) :
    ExactMoment N φ w ↔ ∀ i j : TensorBasis ι N,
      (∑ a, (w a : ℂ) * ∏ t, (φ a (i t) * star (φ a (j t)))) =
        (dimensionFactor (Fintype.card ι) N : ℂ)⁻¹ * symmetricProjector ι N i j := by
  unfold ExactMoment
  constructor
  · intro h i j
    simpa only [tensorMoment, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      copyProjector_entry] using congrArg (fun M : Matrix (TensorBasis ι N) (TensorBasis ι N) ℂ => M i j) h
  · intro h
    ext i j
    simpa only [tensorMoment, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      copyProjector_entry] using h i j

/-- The measurement effect in Eq. (10). -/
public noncomputable def quadratureEffect (N : ℕ) (φ : ι → ℂ) (w : ℝ) :
    Matrix (TensorBasis ι N) (TensorBasis ι N) ℂ :=
  (↑(dimensionFactor (Fintype.card ι) N) * (w : ℂ)) • copyProjector N φ

/-- A positive finite quadrature defines a POVM on the totally symmetric
tensor subspace. Its effects sum to the symmetric projector. -/
public theorem exactMoment_povm (N : ℕ) (φ : A → ι → ℂ) (w : A → ℝ)
    (hd : 0 < Fintype.card ι) (hw : ∀ a, 0 ≤ w a) (hQ : ExactMoment N φ w) :
    (∀ a, (quadratureEffect N (φ a) (w a)).PosSemidef) ∧
      (∑ a, quadratureEffect N (φ a) (w a)) = symmetricProjector ι N := by
  constructor
  · intro a
    have hnonneg : (0 : ℂ) ≤ (dimensionFactor (Fintype.card ι) N : ℂ) * (w a : ℂ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.zero_le_real]
      exact mul_nonneg (Nat.cast_nonneg _) (hw a)
    exact (Matrix.posSemidef_vecMulVec_self_star (copyKet N (φ a))).smul hnonneg
  · have hD : (dimensionFactor (Fintype.card ι) N : ℂ) ≠ 0 := by
      exact_mod_cast (dimensionFactor_pos _ N hd).ne'
    calc
      _ = (dimensionFactor (Fintype.card ι) N : ℂ) • tensorMoment N φ w := by
        simp only [quadratureEffect, tensorMoment, Finset.smul_sum, smul_smul]
      _ = _ := by rw [hQ, smul_smul, mul_inv_cancel₀ hD, one_smul]

/-- The actual unaveraged fidelity uses the Born probabilities of the
quadrature effects and the pure-state fidelity of the guesses. -/
public noncomputable def estimateFidelity (N : ℕ) (φ : A → ι → ℂ) (w : A → ℝ)
    (ψ : ι → ℂ) : ℝ :=
  ∑ a, (quadratureEffect N (φ a) (w a) * copyProjector N ψ).trace.re *
    Complex.normSq (star (φ a) ⬝ᵥ ψ)

omit [DecidableEq ι] in
/-- Eq. (20): the actual register Born fidelity is the pairing with the
moment at copy order `N + 1`. -/
public theorem fidelity_moment (N : ℕ) (φ : A → ι → ℂ) (w : A → ℝ) (ψ : ι → ℂ) :
    estimateFidelity N φ w ψ =
      (dimensionFactor (Fintype.card ι) N : ℝ) *
        (tensorMoment (N + 1) φ w * copyProjector (N + 1) ψ).trace.re := by
  unfold estimateFidelity
  rw [tensorMoment, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp only [quadratureEffect, Matrix.smul_mul, Matrix.trace_smul, copy_overlap_trace, smul_eq_mul,
    ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [pow_succ]
  ring

/-- Eq. (21) is sufficient for universality. Given the moment at order
`N + 1`, all unit input kets attain the fidelity `(N + 1)/(N + d)`. -/
public theorem universal_fidelity (N : ℕ) (φ : A → ι → ℂ) (w : A → ℝ) (ψ : ι → ℂ)
    (hd : 0 < Fintype.card ι) (hψ : (∑ i, Complex.normSq (ψ i)) = 1)
    (hQ : ExactMoment (N + 1) φ w) :
    estimateFidelity N φ w ψ = ((N : ℝ) + 1) / (N + Fintype.card ι) := by
  rw [fidelity_moment, hQ, Matrix.smul_mul, symmetricProjector_mul_copy, Matrix.trace_smul,
    copyProjector_trace_one (N + 1) ψ hψ, smul_eq_mul, mul_one, ← Complex.ofReal_natCast,
    ← Complex.ofReal_inv, Complex.ofReal_re]
  rw [← div_eq_mul_inv, dimensionFactor_ratio _ _ hd]

end QatlibQuantumMeasurement.Papers.FinitePureEst05
