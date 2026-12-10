module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Sym.Card
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Basic.Real.Basic

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix
open Polynomial

namespace QatlibQuantumMeasurement.Papers.GaussianDyn26

variable {N : Type*} [Fintype N] [DecidableEq N] [Nonempty N]

/-- The scalar homodyne first-moment signal in Eq. (13), in the convention
where the evolution (T) acts on the column of first moments. -/
noncomputable def homodyne (T : Matrix N N ℝ) (b x : N → ℝ) (k : ℕ) : ℝ :=
  b ⬝ᵥ ((T ^ k).mulVec x)

private theorem eval_remainder (T : Matrix N N ℝ) (k : ℕ) :
    T ^ k = ∑ i ∈ Finset.range (Fintype.card N),
      (X ^ k %ₘ T.charpoly).coeff i • T ^ i := by
  have hdegree : (X ^ k %ₘ T.charpoly).natDegree < Fintype.card N := by
    by_cases h : X ^ k %ₘ T.charpoly = (0 : ℝ[X])
    · simpa only [h, natDegree_zero] using Fintype.card_pos (α := N)
    · exact (natDegree_lt_iff_degree_lt h).2
        (by simpa only [Matrix.charpoly_natDegree_eq_dim T, degree_eq_natDegree T.charpoly_monic.ne_zero]
          using degree_modByMonic_lt (X ^ k) T.charpoly_monic)
  exact (Matrix.pow_eq_aeval_mod_charpoly T k).trans (aeval_eq_sum_range' hdegree T)

/-- Any linear signal of the matrix evolution at time (t+k) is recovered
from the first (d) observations starting at (t), using coefficients
determined by the characteristic polynomial of the known evolution. This
also applies to the covariance signal once represented on the symmetric
square. -/
theorem linear_signal_extension (T : Matrix N N ℝ) (signal : Matrix N N ℝ →ₗ[ℝ] ℝ)
    (t k : ℕ) :
    signal (T ^ (t + k)) = ∑ i ∈ Finset.range (Fintype.card N),
      (X ^ k %ₘ T.charpoly).coeff i * signal (T ^ (t + i)) := by
  conv_lhs => rw [pow_add, eval_remainder T k, Matrix.mul_sum, map_sum]
  simp only [Matrix.mul_smul, map_smul, smul_eq_mul, ← pow_add]

private def readout (b x : N → ℝ) : Matrix N N ℝ →ₗ[ℝ] ℝ where
  toFun M := b ⬝ᵥ (M.mulVec x)
  map_add' M K := by rw [Matrix.add_mulVec, dotProduct_add]
  map_smul' c M := by rw [Matrix.smul_mulVec, dotProduct_smul, RingHom.id_apply]

/-- Forward recovery of Eq. (13) from the specified homodyne measurements,
for a known time-homogeneous evolution and any start time. -/
theorem homodyne_forward (T : Matrix N N ℝ) (b x y : N → ℝ) (t : ℕ)
    (hdata : ∀ i < Fintype.card N, homodyne T b x (t + i) = homodyne T b y (t + i)) :
    ∀ k, homodyne T b x (t + k) = homodyne T b y (t + k) := by
  intro k
  change readout b x (T ^ (t + k)) = readout b y (T ^ (t + k))
  rw [linear_signal_extension, linear_signal_extension]
  apply Finset.sum_congr rfl
  intro i hi
  rw [show readout b x (T ^ (t + i)) = readout b y (T ^ (t + i)) from
    hdata i (Finset.mem_range.mp hi)]

private def symmetricEntries (A : Matrix N N ℝ) (hA : A.IsSymm) : Sym2 N → ℝ :=
  Sym2.lift ⟨fun i j => A i j, fun i j => (hA.apply i j).symm⟩

private def covarianceMatrix (x : Sym2 N → ℝ) : Matrix N N ℝ :=
  Matrix.of fun i j => x s(i, j)

omit [Fintype N] [DecidableEq N] [Nonempty N] in
private theorem covarianceMatrix_symm (x : Sym2 N → ℝ) : (covarianceMatrix x).IsSymm := by
  ext i j
  change x s(j,i) = x s(i,j)
  rw [Sym2.eq_swap]

omit [DecidableEq N] [Nonempty N] in
private theorem sandwich_symm (T A : Matrix N N ℝ) (hA : A.IsSymm) :
    (T * A * Tᵀ).IsSymm := by
  change (T * A * Tᵀ)ᵀ = _
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hA.eq, mul_assoc]

private noncomputable def covarianceStep (T : Matrix N N ℝ) :
    (Sym2 N → ℝ) →ₗ[ℝ] (Sym2 N → ℝ) where
  toFun x := symmetricEntries (T * covarianceMatrix x * Tᵀ)
    (sandwich_symm T _ (covarianceMatrix_symm x))
  map_add' x y := by
    funext z
    induction z using Sym2.ind with
    | _ i j =>
      change (T * (covarianceMatrix x + covarianceMatrix y) * Tᵀ) i j =
        (T * covarianceMatrix x * Tᵀ) i j + (T * covarianceMatrix y * Tᵀ) i j
      rw [mul_add, add_mul, Matrix.add_apply]
  map_smul' c x := by
    funext z
    induction z using Sym2.ind with
    | _ i j =>
      change (T * (c • covarianceMatrix x) * Tᵀ) i j = c * (T * covarianceMatrix x * Tᵀ) i j
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]

omit [Nonempty N] in
private theorem covariance_step_pow (T : Matrix N N ℝ) (A : Matrix N N ℝ) (hA : A.IsSymm)
    (k : ℕ) :
    covarianceMatrix (((LinearMap.toMatrix' (covarianceStep T)) ^ k).mulVec
      (symmetricEntries A hA)) = T ^ k * A * (T ^ k)ᵀ := by
  induction k with
  | zero => simp only [pow_zero, Matrix.one_mulVec, Matrix.transpose_one, one_mul, mul_one]; rfl
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec, pow_succ', Matrix.transpose_mul]
    change T * covarianceMatrix (((LinearMap.toMatrix' (covarianceStep T)) ^ k).mulVec
      (symmetricEntries A hA)) * Tᵀ = T * T ^ k * A * ((T ^ k)ᵀ * Tᵀ)
    rw [ih]
    simp only [mul_assoc]

private def covarianceReadout (b : N → ℝ) : (Sym2 N → ℝ) →ₗ[ℝ] ℝ where
  toFun x := b ⬝ᵥ ((covarianceMatrix x).mulVec b)
  map_add' x y := by
    change b ⬝ᵥ ((covarianceMatrix x + covarianceMatrix y).mulVec b) = _
    rw [Matrix.add_mulVec, dotProduct_add]
  map_smul' c x := by
    change b ⬝ᵥ ((c • covarianceMatrix x).mulVec b) = c * (b ⬝ᵥ ((covarianceMatrix x).mulVec b))
    rw [Matrix.smul_mulVec, dotProduct_smul]
    rfl

/-- The covariance part of Eq. (12) for a real homodyne direction after
subtracting the known deterministic noise contribution. -/
noncomputable def homodyneCov (T : Matrix N N ℝ) (b : N → ℝ) (A : Matrix N N ℝ) (k : ℕ) : ℝ :=
  b ⬝ᵥ ((T ^ k * A * (T ^ k)ᵀ).mulVec b)

/-- Forward recovery of the covariance signal from the dimension of the
symmetric square, with no assumptions on invertibility or genericity. -/
theorem homodyne_cov_forward (T A B : Matrix N N ℝ) (hA : A.IsSymm) (hB : B.IsSymm) (b : N → ℝ)
    (t : ℕ) (hdata : ∀ i < (Fintype.card N + 1).choose 2,
      homodyneCov T b A (t + i) = homodyneCov T b B (t + i)) :
    ∀ k, homodyneCov T b A (t + k) = homodyneCov T b B (t + k) := by
  let _ : Nonempty (Sym2 N) := ⟨Sym2.diag (Classical.choice (inferInstance : Nonempty N))⟩
  let S := LinearMap.toMatrix' (covarianceStep T)
  have hsignal (M : Matrix N N ℝ) (hM : M.IsSymm) (k : ℕ) :
      (covarianceReadout b) ((S ^ k).mulVec (symmetricEntries M hM)) = homodyneCov T b M k := by
    change b ⬝ᵥ ((covarianceMatrix ((S ^ k).mulVec (symmetricEntries M hM))).mulVec b) = _
    rw [covariance_step_pow]
    rfl
  let evolve (x : Sym2 N → ℝ) : Matrix (Sym2 N) (Sym2 N) ℝ →ₗ[ℝ] (Sym2 N → ℝ) :=
    { toFun M := M.mulVec x
      map_add' M K := Matrix.add_mulVec M K x
      map_smul' c M := by
        simpa only [RingHom.id_apply] using Matrix.smul_mulVec c M x }
  let obs (x : Sym2 N → ℝ) := (covarianceReadout b).comp (evolve x)
  have heq (k : ℕ) (M : Matrix N N ℝ) (hM : M.IsSymm) :
      obs (symmetricEntries M hM) (S ^ k) = homodyneCov T b M k := hsignal M hM k
  intro k
  rw [← heq (t + k) A hA, ← heq (t + k) B hB, linear_signal_extension, linear_signal_extension]
  apply Finset.sum_congr rfl
  intro i hi
  rw [heq, heq, hdata i (by simpa only [Sym2.card] using Finset.mem_range.mp hi)]

end QatlibQuantumMeasurement.Papers.GaussianDyn26
