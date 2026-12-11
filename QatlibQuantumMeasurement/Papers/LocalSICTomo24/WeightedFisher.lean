module

public import QatlibQuantumMeasurement.Papers.LocalSICTomo24.GramSolve
public import QatlibQuantumMeasurement.Papers.LocalSICTomo24.ContrastCR
public import QatlibQuantumMeasurement.Papers.LocalSICTomo24.FisherGram
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.LocalSICTomo24

open Matrix WithLp

variable {W J : Type*} [Fintype W]

/-- Each outcome score row is weighted by the square root of its probability. -/
noncomputable def weightedScores (p : W → ℝ) (score : W → J → ℝ) : Matrix W J ℝ :=
  fun w j => Real.sqrt (p w) * score w j

/-- Eq. (11) is the Gram matrix of the weighted score rows. -/
theorem weightedScores_gram (p : W → ℝ) (score : W → J → ℝ) (hp : ∀ w, 0 ≤ p w) :
    (weightedScores p score)ᵀ * weightedScores p score =
      (fun i j => fisherEntry p score i j : Matrix J J ℝ) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, weightedScores, fisherEntry]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [show (Real.sqrt (p w) * score w i) * (Real.sqrt (p w) * score w j) =
      (Real.sqrt (p w) * Real.sqrt (p w)) * score w i * score w j by ring,
    Real.mul_self_sqrt (hp w)]

variable [Fintype J] [DecidableEq J]

/-- The Gram linear map used in the pseudoinverse is precisely the linear
map of the Fisher matrix in Eq. (11). -/
theorem fisherMatrix_gram [DecidableEq W] (p : W → ℝ) (score : W → J → ℝ)
    (hp : ∀ w, 0 ≤ p w) :
    Matrix.toEuclideanLin (fun i j => fisherEntry p score i j : Matrix J J ℝ) =
      gram (weightedScores p score).toEuclideanLin := by
  rw [← weightedScores_gram p score hp, gram, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    ← Matrix.toLpLin_mul_same]
  have htranspose : (weightedScores p score)ᵀ = (weightedScores p score)ᴴ := by
    ext i j
    simp
  rw [htranspose]

private theorem weightedScores_adjoint_resid [DecidableEq W]
    (p : W → ℝ) (score : W → J → ℝ) (e : W → ℝ) (hp : ∀ w, 0 ≤ p w) :
    (weightedScores p score).toEuclideanLin.adjoint (toLp 2 (fun w => Real.sqrt (p w) * e w)) =
      toLp 2 (fun j => ∑ w, p w * e w * score w j) := by
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, Matrix.toLpLin_apply]
  ext j
  change (∑ w, (star ((weightedScores p score) w j)) * (Real.sqrt (p w) * e w)) = _
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [star_trivial, weightedScores,
    show (Real.sqrt (p w) * score w j) * (Real.sqrt (p w) * e w) =
      (Real.sqrt (p w) * Real.sqrt (p w)) * e w * score w j by ring,
    Real.mul_self_sqrt (hp w)]

/-- The finite contrast Cramér–Rao bound with the Gram pseudoinverse.
The score moment gives the derivative vector and ensures it is in the Gram
range. The bound depends on the score law and that derivative vector. -/
theorem weightedFisher_contrast [DecidableEq W] (p : W → ℝ) (score : W → J → ℝ)
    (e : W → ℝ) (g : J → ℝ) (hp : ∀ w, 0 ≤ p w)
    (hmoment : ∀ j, (∑ w, p w * e w * score w j) = g j) :
    inner ℝ (toLp 2 g) (gramPseudoInv (weightedScores p score).toEuclideanLin (toLp 2 g))
      ≤ ∑ w, p w * (e w) ^ 2 := by
  let A := (weightedScores p score).toEuclideanLin
  let u : EuclideanSpace ℝ W := toLp 2 (fun w => Real.sqrt (p w) * e w)
  let x := gramPseudoInv A (toLp 2 g)
  have hg : A.adjoint u = toLp 2 g := by
    dsimp [A, u]
    rw [weightedScores_adjoint_resid p score e hp]
    congr 1
    exact funext hmoment
  have hx : A.adjoint (A x) = A.adjoint u := by
    change gram A x = A.adjoint u
    rw [hg]
    exact gramPseudoInv_apply_of_mem_range A _ (hg ▸ gram_adjoint_mem_range A u)
  change inner ℝ (toLp 2 g) x ≤ _
  rw [← hg, gram_energy_eq hx]
  refine (gram_energy_le hx).trans_eq ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun w _ => ?_
  change (Real.sqrt (p w) * e w) ^ 2 = p w * (e w) ^ 2
  rw [mul_pow, Real.sq_sqrt (hp w)]

end QatlibQuantumMeasurement.Papers.LocalSICTomo24
