module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

@[expose] public section

open scoped ComplexOrder Matrix

namespace QatlibQuantumMeasurement.Papers.FastOptQST18

variable {ι : Type*} [Fintype ι]

/-! ## Hilbert–Schmidt geometry and Frobenius projections -/

/-- The Hilbert–Schmidt (Frobenius) inner product
`⟪A, B⟫_HS = ∑ᵢ ∑ⱼ Aᵢⱼ Bᵢⱼ`, the real inner product whose induced norm is the
objective minimized in the PLS projection step (4) of 1809.11162v1. -/
public def hsInner (A B : Matrix ι ι ℝ) : ℝ :=
  ∑ i, ∑ j, A i j * B i j

/-- The squared Frobenius norm `‖A‖_F^2 = ⟪A, A⟫_HS`, the squared distance
used in the projection problem (4) of 1809.11162v1. -/
public def frobSq (A : Matrix ι ι ℝ) : ℝ := hsInner A A

/-- The Hilbert–Schmidt inner product is symmetric. -/
public theorem hsInner_comm (A B : Matrix ι ι ℝ) : hsInner A B = hsInner B A := by
  simp only [hsInner]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))

/-- Bilinearity of the Hilbert–Schmidt inner product in the left argument,
the algebra behind the Pythagorean expansion used for Eq. (4). -/
public theorem hsInner_add_left (A B C : Matrix ι ι ℝ) :
    hsInner (A + B) C = hsInner A C + hsInner B C := by
  simp only [hsInner, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

/-- Bilinearity of the Hilbert–Schmidt inner product in the right argument. -/
public theorem hsInner_add_right (A B C : Matrix ι ι ℝ) :
    hsInner A (B + C) = hsInner A B + hsInner A C := by
  simp only [hsInner, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

/-- Additivity of the Hilbert–Schmidt inner product in the left argument
under subtraction. -/
public theorem hsInner_sub_left (A B C : Matrix ι ι ℝ) :
    hsInner (A - B) C = hsInner A C - hsInner B C := by
  simp only [hsInner, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- Additivity of the Hilbert–Schmidt inner product in the right argument
under subtraction. -/
public theorem hsInner_sub_right (A B C : Matrix ι ι ℝ) :
    hsInner A (B - C) = hsInner A B - hsInner A C := by
  simp only [hsInner, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- The squared Frobenius norm is nonnegative. -/
public theorem frobSq_nonneg (A : Matrix ι ι ℝ) : 0 ≤ frobSq A := by
  simp only [frobSq, hsInner]
  exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => mul_self_nonneg (A i j)))

/-- Definiteness of the squared Frobenius norm: `‖A‖_F^2 = 0` implies `A = 0`. -/
public theorem frobSq_eq_zero {A : Matrix ι ι ℝ} (h : frobSq A = 0) : A = 0 := by
  ext i j
  have hrow : ∀ i, ∑ j, A i j * A i j = 0 := by
    intro i
    have hnn : ∀ k ∈ (Finset.univ : Finset ι), 0 ≤ ∑ j, A k j * A k j :=
      fun k _ => Finset.sum_nonneg (fun j _ => mul_self_nonneg (A k j))
    have hsum := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp (by simpa [frobSq, hsInner] using h)
    exact hsum i (Finset.mem_univ i)
  have hcell : A i j * A i j = 0 := by
    have hnn : ∀ k ∈ (Finset.univ : Finset ι), 0 ≤ A i k * A i k :=
      fun k _ => mul_self_nonneg (A i k)
    exact ((Finset.sum_eq_zero_iff_of_nonneg hnn).mp (hrow i)) j (Finset.mem_univ j)
  exact mul_self_eq_zero.mp hcell

/-- Pythagoras with a cross term:
`‖A + B‖_F^2 = ‖A‖_F^2 + 2⟪A, B⟫_HS + ‖B‖_F^2`, the expansion underlying
the projection inequality for Eq. (4). -/
public theorem frobSq_add (A B : Matrix ι ι ℝ) :
    frobSq (A + B) = frobSq A + 2 * hsInner A B + frobSq B := by
  unfold frobSq
  simp only [hsInner_add_left, hsInner_add_right]
  rw [hsInner_comm B A]
  ring

/-- Pythagoras identity for Frobenius-orthogonal matrices:
if `⟪A, B⟫_HS = 0` then `‖A + B‖_F^2 = ‖A‖_F^2 + ‖B‖_F^2`. -/
public theorem frobSq_add_of_orthogonal (A B : Matrix ι ι ℝ) (h : hsInner A B = 0) :
    frobSq (A + B) = frobSq A + frobSq B := by
  rw [frobSq_add, h]
  ring

/-- `IsProjectionOnto C x p` says that `p` is the Hilbert–Schmidt
(Frobenius) projection of `x` onto `C`, expressed by the first-order
variational inequality `⟪x - p, y - p⟫_HS ≤ 0` for every `y ∈ C`; this is
the characterization of the minimizer in Eq. (4) of 1809.11162v1. -/
public def IsProjectionOnto (C : Set (Matrix ι ι ℝ)) (x p : Matrix ι ι ℝ) : Prop :=
  p ∈ C ∧ ∀ y ∈ C, hsInner (x - p) (y - p) ≤ 0

/-- The variational characterization of Eq. (4) makes `p` a minimizer:
`‖x - p‖_F^2 ≤ ‖x - y‖_F^2` for every `y` in the constraint set. -/
public theorem frobSq_projection_minimal {C : Set (Matrix ι ι ℝ)} {x p : Matrix ι ι ℝ}
    (hp : IsProjectionOnto C x p) {y : Matrix ι ι ℝ} (hy : y ∈ C) :
    frobSq (x - p) ≤ frobSq (x - y) := by
  obtain ⟨-, hvar⟩ := hp
  have horth : hsInner (x - p) (p - y) = - hsInner (x - p) (y - p) := by
    simp only [hsInner_sub_right]
    ring
  have hnonneg : 0 ≤ hsInner (x - p) (p - y) := by
    rw [horth]
    have h := hvar y hy
    linarith
  have hdecomp : x - y = (x - p) + (p - y) := (sub_add_sub_cancel x p y).symm
  rw [hdecomp, frobSq_add]
  linarith [frobSq_nonneg (p - y), hnonneg]

/-- Contractive inequality for the Frobenius projection: if `p` is the
projection of `x` onto `C`, then for every `ρ ∈ C`,
`‖p - ρ‖_F^2 ≤ ‖x - ρ‖_F^2`. This is the norm-contraction step used after
Eq. (6) in the proof of Theorem 1 of 1809.11162v1. -/
public theorem frobSq_projection_le {C : Set (Matrix ι ι ℝ)} {x p ρ : Matrix ι ι ℝ}
    (hp : IsProjectionOnto C x p) (hρ : ρ ∈ C) :
    frobSq (p - ρ) ≤ frobSq (x - ρ) := by
  obtain ⟨-, hvar⟩ := hp
  have horth : hsInner (x - p) (p - ρ) = - hsInner (x - p) (ρ - p) := by
    simp only [hsInner_sub_right]
    ring
  have hnonneg : 0 ≤ hsInner (x - p) (p - ρ) := by
    rw [horth]
    have h := hvar ρ hρ
    linarith
  have hdecomp : x - ρ = (x - p) + (p - ρ) := (sub_add_sub_cancel x p ρ).symm
  rw [hdecomp, frobSq_add]
  linarith [frobSq_nonneg (x - p), hnonneg]

/-- The set of density matrices (quantum states) of a finite-dimensional
real Hilbert space: positive semidefinite matrices with unit trace, the
feasible set of the PLS projection (4) in 1809.11162v1. -/
public def stateSet : Set (Matrix ι ι ℝ) :=
  {ρ | Matrix.PosSemidef ρ ∧ ρ.trace = 1}

/-- The PLS projection onto the state space minimizes the Frobenius distance:
for every true state `ρ`, `‖x - p‖_F ≤ ‖x - ρ‖_F` (Eq. (4)). -/
public theorem stateProjection_minimal {x p ρ : Matrix ι ι ℝ}
    (hp : IsProjectionOnto stateSet x p) (hρ : ρ ∈ stateSet) :
    frobSq (x - p) ≤ frobSq (x - ρ) :=
  frobSq_projection_minimal hp hρ

/-- The PLS projection onto the state space contracts the Frobenius norm:
for every true state `ρ`, `‖p - ρ‖_F^2 ≤ ‖x - ρ‖_F^2` (Eq. (4) and the
projection step in the proof of Theorem 1). -/
public theorem stateProjection_contractive {x p ρ : Matrix ι ι ℝ}
    (hp : IsProjectionOnto stateSet x p) (hρ : ρ ∈ stateSet) :
    frobSq (p - ρ) ≤ frobSq (x - ρ) :=
  frobSq_projection_le hp hρ

/-- The contractive inequality in the norm form stated in the paper:
`‖p - ρ‖_F ≤ ‖x - ρ‖_F` for every true state `ρ` (Eq. (4)). -/
public theorem stateProjection_contractive_norm {x p ρ : Matrix ι ι ℝ}
    (hp : IsProjectionOnto stateSet x p) (hρ : ρ ∈ stateSet) :
    Real.sqrt (frobSq (p - ρ)) ≤ Real.sqrt (frobSq (x - ρ)) :=
  Real.sqrt_le_sqrt (stateProjection_contractive hp hρ)

/-! ## Linear least-squares estimator and its normal equations -/

/-- The linear least-squares (linear-inversion) estimator of Eq. (7)/(12) of
1809.11162v1: `L̂ = (Mᵀ M)⁻¹ Mᵀ f`, where `M` is the measurement matrix with
entries `M i k = tr(Mᵢ Xₖ)` and `f` is the vector of observed frequencies. -/
public noncomputable def lsEstimator {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ ℝ) (f : ι → ℝ) : κ → ℝ :=
  (Mᵀ * M)⁻¹ *ᵥ (Mᵀ *ᵥ f)

/-- Noiseless recovery / unbiasedness of linear inversion: if the Gram matrix
`Mᵀ M` is invertible and `f = M ρ` are exact Born probabilities, then the
least-squares estimator returns `ρ` exactly (Eq. (7)/(12)). -/
public theorem lsEstimator_exact {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ ℝ) {ρ : κ → ℝ}
    (h : (Mᵀ * M)⁻¹ * (Mᵀ * M) = 1) :
    lsEstimator M (M *ᵥ ρ) = ρ := by
  unfold lsEstimator
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, h, Matrix.one_mulVec]

/-- The least-squares estimator is the unique solution of the normal
equations `(Mᵀ M) L = Mᵀ f` (Eq. (3)/(12)). -/
public theorem lsEstimator_eq_of_normalEquations {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ ℝ) (f : ι → ℝ) {x : κ → ℝ}
    (hleft : (Mᵀ * M)⁻¹ * (Mᵀ * M) = 1)
    (hx : (Mᵀ * M) *ᵥ x = Mᵀ *ᵥ f) :
    x = lsEstimator M f := by
  unfold lsEstimator
  rw [← hx, Matrix.mulVec_mulVec, hleft, Matrix.one_mulVec]

/-- The linear-inversion estimator is additive in the frequency vector,
one half of the linearity underlying unbiasedness in Eq. (7)/(12). -/
public theorem lsEstimator_add {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ ℝ) (f g : ι → ℝ) :
    lsEstimator M (f + g) = lsEstimator M f + lsEstimator M g := by
  unfold lsEstimator
  rw [Matrix.mulVec_add, Matrix.mulVec_add]

/-- The linear-inversion estimator is homogeneous in the frequency vector,
the other half of the linearity underlying unbiasedness in Eq. (7)/(12). -/
public theorem lsEstimator_smul {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ ℝ) (c : ℝ) (f : ι → ℝ) :
    lsEstimator M (c • f) = c • lsEstimator M f := by
  unfold lsEstimator
  rw [Matrix.mulVec_smul, Matrix.mulVec_smul]

/-- The Pauli linear-inversion estimator of Eq. (9) of 1809.11162v1:
`L̂ = (1/d) ∑ᵢ μ̂ᵢ Wᵢ`, written for an arbitrary finite family of observables
`Wᵢ` and empirical means `μ̂ᵢ`. -/
public noncomputable def pauliEstimator {κ : Type*} [Fintype κ] [DecidableEq κ]
    (d : ℝ) (W : ι → Matrix κ κ ℝ) (μ : ι → ℝ) : Matrix κ κ ℝ :=
  (1 / d) • ∑ i, μ i • W i

/-- The Pauli estimator is additive in the empirical means, expressing the
linearity behind Eq. (9) of 1809.11162v1. -/
public theorem pauliEstimator_add {κ : Type*} [Fintype κ] [DecidableEq κ]
    (d : ℝ) (W : ι → Matrix κ κ ℝ) (μ ν : ι → ℝ) :
    pauliEstimator d W (μ + ν) = pauliEstimator d W μ + pauliEstimator d W ν := by
  unfold pauliEstimator
  simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, smul_add]

/-! ## Simplex water-filling (eigenvalue truncation) -/

/-- The probability simplex `Δ = {y | yᵢ ≥ 0, ∑ᵢ yᵢ = 1}`, the diagonal
model of trace-one positive semidefinite matrices on which the water-filling
solution (11) of 1809.11162v1 is computed. -/
public def simplex (α : Type*) [Fintype α] : Set (α → ℝ) :=
  {y | (∀ i : α, 0 ≤ y i) ∧ ∑ i : α, y i = 1}

/-- The water-filling / soft-thresholding map `[λ - x₀ 1]₊` of Eq. (11):
`(waterfill λ x₀) i = max (λ i - x₀) 0`. -/
public def waterfill (lam : ι → ℝ) (x₀ : ℝ) : ι → ℝ :=
  fun i => max (lam i - x₀) 0

/-- The water-filled vector is nonnegative, hence lies in the simplex
whenever its entries sum to one (Eq. (11) of 1809.11162v1). -/
public theorem waterfill_mem_simplex {lam : ι → ℝ} {x₀ : ℝ}
    (h : ∑ i, waterfill lam x₀ i = 1) :
    waterfill lam x₀ ∈ simplex ι := by
  refine ⟨fun i => ?_, h⟩
  simp [waterfill]

/-- Variational characterization of the water-filling projection: if
`y = [λ - x₀ 1]₊` has unit sum and all inactive coordinates satisfy
`λᵢ ≤ x₀`, then `y` minimizes `‖z - λ‖²` over the simplex, i.e.
`∑ᵢ (λᵢ - yᵢ)(zᵢ - yᵢ) ≤ 0` for every `z` in the simplex (Eq. (11)). -/
public theorem waterfill_variational {lam y : ι → ℝ} {x₀ : ℝ}
    (hy : y = waterfill lam x₀)
    (hsum : ∑ i, y i = 1)
    (hactive : ∀ i, waterfill lam x₀ i = 0 → lam i ≤ x₀)
    {z : ι → ℝ} (hz : ∀ i, 0 ≤ z i) (hzsum : ∑ i, z i = 1) :
    ∑ i, (lam i - y i) * (z i - y i) ≤ 0 := by
  have hterm : ∀ i, (lam i - y i) * (z i - y i) ≤ x₀ * (z i - y i) := by
    intro i
    by_cases hi : y i = 0
    · have hle : lam i ≤ x₀ := by
        refine hactive i ?_
        rw [← hy]
        exact hi
      rw [hi, sub_zero, sub_zero]
      exact mul_le_mul_of_nonneg_right hle (hz i)
    · have hnonneg : 0 ≤ y i := by
        rw [hy]
        simp [waterfill]
      have hpos : 0 < y i := lt_of_le_of_ne hnonneg (Ne.symm hi)
      have hleft : 0 ≤ lam i - x₀ := by
        by_contra hneg
        push Not at hneg
        have hmax : max (lam i - x₀) 0 = 0 := max_eq_right (le_of_lt hneg)
        have hy0 : y i = 0 := by
          rw [hy]
          simpa [waterfill] using hmax
        exact hi hy0
      have hyval : y i = lam i - x₀ := by
        rw [hy]
        simpa [waterfill] using max_eq_left hleft
      rw [hyval]
      have hx : lam i - (lam i - x₀) = x₀ := by ring
      rw [hx]
  have hsum_le : ∑ i, (lam i - y i) * (z i - y i) ≤ ∑ i, x₀ * (z i - y i) :=
    Finset.sum_le_sum (fun i _ => hterm i)
  have hzero : ∑ i, x₀ * (z i - y i) = 0 := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, hsum, hzsum]
    ring
  linarith

/-- `IsSimplexProjection λ y` says that `y` is the Euclidean projection of
`λ` onto the probability simplex, via the variational inequality of
Eq. (11) of 1809.11162v1. -/
public def IsSimplexProjection (lam y : ι → ℝ) : Prop :=
  y ∈ simplex ι ∧ ∀ z ∈ simplex ι, ∑ i, (lam i - y i) * (z i - y i) ≤ 0

/-- The water-filling vector `[λ - x₀ 1]₊` is the Euclidean projection of
`λ` onto the simplex whenever it has unit sum and the inactive coordinates
obey `λᵢ ≤ x₀` (the KKT conditions of Eq. (11)). -/
public theorem waterfill_isSimplexProjection {lam : ι → ℝ} {x₀ : ℝ}
    (hsum : ∑ i, waterfill lam x₀ i = 1)
    (hactive : ∀ i, waterfill lam x₀ i = 0 → lam i ≤ x₀) :
    IsSimplexProjection lam (waterfill lam x₀) := by
  refine ⟨waterfill_mem_simplex hsum, ?_⟩
  intro z hz
  have hz' : (∀ i, 0 ≤ z i) ∧ ∑ i, z i = 1 := hz
  exact waterfill_variational (y := waterfill lam x₀) rfl hsum hactive hz'.1 hz'.2

/-- The Euclidean projection onto the simplex is unique; this is the
uniqueness of the solution of Eq. (4) noted after Eq. (11) in
1809.11162v1. -/
public theorem simplexProjection_unique {lam y y' : ι → ℝ}
    (hy : IsSimplexProjection lam y) (hy' : IsSimplexProjection lam y') :
    y = y' := by
  have h1 : ∑ i, (lam i - y i) * (y' i - y i) ≤ 0 := hy.2 y' hy'.1
  have h2 : ∑ i, (lam i - y' i) * (y i - y' i) ≤ 0 := hy'.2 y hy.1
  have hsum : ∑ i, (y' i - y i) ^ 2 ≤ 0 := by
    have h := add_le_add h1 h2
    have hid : ∑ i, (lam i - y i) * (y' i - y i) +
        ∑ i, (lam i - y' i) * (y i - y' i) = ∑ i, (y' i - y i) ^ 2 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    linarith
  have hzero : ∀ i, (y' i - y i) ^ 2 = 0 := by
    intro i
    have hnn : ∀ k ∈ (Finset.univ : Finset ι), 0 ≤ (y' k - y k) ^ 2 :=
      fun k _ => sq_nonneg (y' k - y k)
    exact ((Finset.sum_eq_zero_iff_of_nonneg hnn).mp
      (le_antisymm hsum (Finset.sum_nonneg hnn))) i (Finset.mem_univ i)
  funext i
  have hd : y' i - y i = 0 := sq_eq_zero_iff.mp (hzero i)
  linarith

/-- The exact truncation identity for the simplex projection: every
simplex projection `y` of `λ` is the water-filling vector `[λ - x₀ 1]₊`
for the threshold `x₀` (Eq. (11) of 1809.11162v1). -/
public theorem eq_waterfill_of_isSimplexProjection {lam y : ι → ℝ} {x₀ : ℝ}
    (hsum : ∑ i, waterfill lam x₀ i = 1)
    (hactive : ∀ i, waterfill lam x₀ i = 0 → lam i ≤ x₀)
    (hy : IsSimplexProjection lam y) :
    y = waterfill lam x₀ :=
  simplexProjection_unique hy (waterfill_isSimplexProjection hsum hactive)

/-! ## Diagonal (eigenvalue) form of the state projection -/

section DiagonalProjection

variable [DecidableEq ι]

/-- Diagonal states: the image of the simplex under `Matrix.diagonal`. In an
eigenbasis of `L̂ₙ` the projection (11) acts on the eigenvalue vector by
water-filling. -/
public def diagonalStateSet : Set (Matrix ι ι ℝ) :=
  {A | ∃ y, y ∈ simplex ι ∧ A = Matrix.diagonal y}

/-- The Hilbert–Schmidt inner product of diagonal matrices is the Euclidean
inner product of their diagonal vectors, the isometry behind the diagonal
reduction of Eq. (11). -/
public theorem hsInner_diagonal (y z : ι → ℝ) :
    hsInner (Matrix.diagonal y) (Matrix.diagonal z) = ∑ i, y i * z i := by
  simp only [hsInner]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_eq_single i]
  · simp [Matrix.diagonal_apply_eq]
  · intro j _ hji
    simp [Matrix.diagonal_apply_ne _ (Ne.symm hji)]
  · intro hi
    simp at hi

/-- Every diagonal state is a density matrix: nonnegative diagonal entries
give a positive semidefinite diagonal matrix, and unit sum gives unit trace
(the diagonal case of the feasible set in Eq. (4)). -/
public theorem diagonalStateSet_subset_stateSet :
    (diagonalStateSet (ι := ι)) ⊆ (stateSet (ι := ι)) := by
  rintro A ⟨y, hy, rfl⟩
  have hy' : (∀ i, 0 ≤ y i) ∧ ∑ i, y i = 1 := hy
  refine ⟨Matrix.posSemidef_diagonal_iff.mpr hy'.1, ?_⟩
  simpa [Matrix.trace_diagonal] using hy'.2

/-- Water-filling is the Frobenius projection onto diagonal states: if
`y = [λ - x₀ 1]₊` has unit sum and satisfies `λᵢ ≤ x₀` on its inactive set,
then `diag y` is the closest diagonal state to `diag λ` in Frobenius norm,
the eigenvalue form (11) of the PLS projection. -/
public theorem diagonal_waterfill_isProjection {lam : ι → ℝ} {x₀ : ℝ}
    (hsum : ∑ i, waterfill lam x₀ i = 1)
    (hactive : ∀ i, waterfill lam x₀ i = 0 → lam i ≤ x₀) :
    IsProjectionOnto diagonalStateSet (Matrix.diagonal lam)
      (Matrix.diagonal (waterfill lam x₀)) := by
  constructor
  · exact ⟨waterfill lam x₀, waterfill_mem_simplex hsum, rfl⟩
  · rintro A ⟨z, hz, rfl⟩
    have hz' : (∀ i, 0 ≤ z i) ∧ ∑ i, z i = 1 := hz
    have hd₁ : Matrix.diagonal lam - Matrix.diagonal (waterfill lam x₀) =
        Matrix.diagonal (lam - waterfill lam x₀) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [Matrix.diagonal_apply_eq]
      · simp [Matrix.diagonal_apply_ne _ hij]
    have hd₂ : Matrix.diagonal z - Matrix.diagonal (waterfill lam x₀) =
        Matrix.diagonal (z - waterfill lam x₀) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [Matrix.diagonal_apply_eq]
      · simp [Matrix.diagonal_apply_ne _ hij]
    rw [hd₁, hd₂, hsInner_diagonal]
    simpa [Pi.sub_apply] using
      waterfill_variational (y := waterfill lam x₀) rfl hsum hactive hz'.1 hz'.2

/-- Contractive inequality for the eigenvalue water-filling projection:
for every diagonal state `diag z`, `‖diag y - diag z‖_F ≤ ‖diag λ - diag z‖_F`
(Eq. (4) combined with the solution (11) of 1809.11162v1). -/
public theorem diagonal_waterfill_contractive {lam : ι → ℝ} {x₀ : ℝ}
    (hsum : ∑ i, waterfill lam x₀ i = 1)
    (hactive : ∀ i, waterfill lam x₀ i = 0 → lam i ≤ x₀)
    {z : ι → ℝ} (hz : z ∈ simplex ι) :
    frobSq (Matrix.diagonal (waterfill lam x₀) - Matrix.diagonal z) ≤
      frobSq (Matrix.diagonal lam - Matrix.diagonal z) := by
  have hproj := diagonal_waterfill_isProjection (lam := lam) (x₀ := x₀) hsum hactive
  have hzA : Matrix.diagonal z ∈ diagonalStateSet := ⟨z, hz, rfl⟩
  exact frobSq_projection_le hproj hzA

end DiagonalProjection

end QatlibQuantumMeasurement.Papers.FastOptQST18
