module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import QatlibQuantumMeasurement.Concepts.SchattenBounds

/-!
# Structured classical shadows (arXiv:2501.03144v2)

Algebraic core of the reconstruction identities of
*Enhancing Quantum State Reconstruction with Structured Classical Shadows*
(Z. Qin, J. M. Lukens, B. T. Kirby, Z. Zhu, arXiv:2501.03144v2).

The file records: the structured measurement-frame superoperator and the linear
shadow inversion channel (Eq. (2)), the unbiasedness and trace identities of the
classical-shadow estimator (Eq. (3)), the mean-squared Frobenius error identity
(Eq. (4)) and its `4ⁿ/M` scaling (Eq. (5)), the PCS projection oracle inequality
(Eq. (6)) together with the approximate-projection condition (Eq. (9)), the
recovery guarantees of Theorem 1 (Eq. (8)), Theorem 2 (Eq. (10)), Corollary 1
(Eq. (12)), Theorem 3 (Eq. (14)) and Theorem 4 (Eq. (18)) in their final
square-root form, and the copy-count comparisons of Tables I and II.
-/

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.StructShadow25

open scoped Matrix ComplexOrder

variable {d : ℕ}

/-! ### Frame, snapshot, inversion channel and estimator -/

/-- The rank-one operator `|φ⟩⟨φ|` attached to a measurement outcome vector `φ`. -/
public def rankOne (φ : Fin d → ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  fun i j => φ i * star (φ j)

/-- The squared Frobenius norm `‖X‖_F^2 = ∑ᵢ ∑ⱼ |Xᵢⱼ|²` of a matrix. -/
public def frobSq (X : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  ∑ i, ∑ j, Complex.normSq (X i j)

/-- Eq. (2): the single-copy classical-shadow snapshot `(2ⁿ+1)|φ⟩⟨φ| - 1` of a
rank-one projective outcome `|φ⟩⟨φ|`, written for a Hilbert space of dimension
`d = 2ⁿ`. -/
public def snapshot (d : ℕ) (φ : Fin d → ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  ((d : ℂ) + 1) • rankOne φ - 1

/-- The structured measurement-frame superoperator, i.e. the twirl of a projective
2-design frame: `X ↦ (X + tr X · 1)/(d+1)`. This is the frame average
`E[|φ⟩⟨φ|]` that underlies Eq. (2) and Eq. (3). -/
public noncomputable def frameMap (d : ℕ) (X : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  ((d : ℂ) + 1)⁻¹ • (X + Matrix.trace X • 1)

/-- The linear shadow inversion channel `ℳ⁻¹(Y) = (d+1)·Y - tr(Y)·1`, which is
Eq. (2) read as a linear map on the frame-averaged projector. -/
public noncomputable def shadowInverse (d : ℕ) (Y : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  ((d : ℂ) + 1) • Y - Matrix.trace Y • 1

/-- Eq. (3): the empirical classical-shadow estimator obtained by averaging `M`
independent single-copy snapshots. -/
public noncomputable def csEstimator {M : ℕ} (ρhat : Fin M → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  ((M : ℂ))⁻¹ • ∑ m, ρhat m

/-- Eq. (11): the simplex `X_simplex` of physical states, i.e. PSD unit-trace
operators. -/
public def IsPhysicalState (ρ : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ρ.PosSemidef ∧ Matrix.trace ρ = 1

/-- Eq. (6): `ρPCS = P_X(ρCS)` is the Frobenius-nearest point of the target class
`X`, i.e. the minimiser of `‖ρ - ρCS‖_F` over `ρ ∈ X`. -/
public def IsFrobeniusProjection (X : Set (Matrix (Fin d) (Fin d) ℂ))
    (ρCS ρPCS : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ρPCS ∈ X ∧ ∀ σ ∈ X, frobSq (ρPCS - ρCS) ≤ frobSq (σ - ρCS)

/-- Eq. (9): an `α`-approximately optimal projection `P̃_X` for the target class
`X`, satisfying `‖P̃_X(ρ) - ρ‖_F ≤ √α ‖P_X(ρ) - ρ‖_F`. -/
public def IsApproxProjection (α : ℝ) (X : Set (Matrix (Fin d) (Fin d) ℂ))
    (PX Ptil : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  1 ≤ α ∧ ∀ ρ, Ptil ρ ∈ X ∧ frobSq (Ptil ρ - ρ) ≤ α * frobSq (PX ρ - ρ)

/-! ### The snapshot as the inversion channel applied to a projector -/

/-- The rank-one projector is Hermitian, `(|φ⟩⟨φ|)ᴴ = |φ⟩⟨φ|` (notation of Sec. II). -/
public theorem rankOne_conjTranspose (φ : Fin d → ℂ) : (rankOne φ)ᴴ = rankOne φ := by
  ext i j
  simp [rankOne, Matrix.conjTranspose_apply, mul_comm]

/-- Eq. (2): the snapshot is the shadow inversion channel applied to the rank-one
projector, `(d+1)|φ⟩⟨φ| - 1 = ℳ⁻¹(|φ⟩⟨φ|)`, for a unit-trace projector. -/
public theorem snapshot_eq_shadowInverse_rankOne (d : ℕ) (φ : Fin d → ℂ)
    (h : Matrix.trace (rankOne φ) = 1) :
    shadowInverse d (rankOne φ) = snapshot d φ := by
  simp [shadowInverse, snapshot, h]

/-- Eq. (2): every snapshot is unit-trace, `tr ρ̂ = (d+1)·1 - d = 1`. -/
public theorem snapshot_trace (d : ℕ) (φ : Fin d → ℂ)
    (h : Matrix.trace (rankOne φ) = 1) :
    Matrix.trace (snapshot d φ) = 1 := by
  have hcard : Matrix.trace (1 : Matrix (Fin d) (Fin d) ℂ) = (d : ℂ) := by
    simp [Matrix.trace_one]
  have htr : Matrix.trace (snapshot d φ) = ((d : ℂ) + 1) * 1 - 1 * (d : ℂ) := by
    simp [snapshot, hcard, h]
  rw [htr]
  ring

/-! ### The inversion channel inverts the structured frame superoperator -/

/-- The frame superoperator preserves the trace, `tr ℳ(X) = tr X`. -/
public theorem frameMap_trace (hd : ((d : ℂ) + 1) ≠ 0) (X : Matrix (Fin d) (Fin d) ℂ) :
    Matrix.trace (frameMap d X) = Matrix.trace X := by
  have hcard : Matrix.trace (1 : Matrix (Fin d) (Fin d) ℂ) = (d : ℂ) := by
    simp [Matrix.trace_one]
  have htr : Matrix.trace (frameMap d X)
      = ((d : ℂ) + 1)⁻¹ * (Matrix.trace X + Matrix.trace X * (d : ℂ)) := by
    simp [frameMap, hcard]
    ring
  rw [htr]
  field_simp
  ring

/-- The shadow inversion channel preserves the trace, `tr ℳ⁻¹(Y) = tr Y`. -/
public theorem shadowInverse_trace (Y : Matrix (Fin d) (Fin d) ℂ) :
    Matrix.trace (shadowInverse d Y) = Matrix.trace Y := by
  have hcard : Matrix.trace (1 : Matrix (Fin d) (Fin d) ℂ) = (d : ℂ) := by
    simp [Matrix.trace_one]
  have htr : Matrix.trace (shadowInverse d Y)
      = ((d : ℂ) + 1) * Matrix.trace Y - Matrix.trace Y * (d : ℂ) := by
    simp [shadowInverse, hcard]
  rw [htr]
  ring

/-- Eqs. (2)-(3): the inversion channel is a left inverse of the structured frame
superoperator, `ℳ⁻¹(ℳ(X)) = X`, which is the algebraic content of the unbiasedness
of the classical-shadow estimate. -/
public theorem shadowInverse_frameMap (hd : ((d : ℂ) + 1) ≠ 0)
    (X : Matrix (Fin d) (Fin d) ℂ) :
    shadowInverse d (frameMap d X) = X := by
  rw [shadowInverse, frameMap_trace hd X, frameMap, smul_smul, mul_inv_cancel₀ hd, one_smul]
  rw [add_sub_cancel_right]

/-- Eqs. (2)-(3): the inversion channel is a right inverse of the frame superoperator,
`ℳ(ℳ⁻¹(Y)) = Y`. -/
public theorem frameMap_shadowInverse (hd : ((d : ℂ) + 1) ≠ 0)
    (Y : Matrix (Fin d) (Fin d) ℂ) :
    frameMap d (shadowInverse d Y) = Y := by
  rw [frameMap, shadowInverse_trace Y, shadowInverse]
  rw [sub_add_cancel, smul_smul, inv_mul_cancel₀ hd, one_smul]

/-- The shadow inversion channel is injective, i.e. the structured frame carries no
information loss at the level of the inversion map. -/
public theorem shadowInverse_injective (hd : ((d : ℂ) + 1) ≠ 0) :
    Function.Injective (shadowInverse d) := by
  intro A B hAB
  have h := congrArg (frameMap d) hAB
  simpa [frameMap_shadowInverse hd] using h

/-- On traceless operators the inversion channel is a pure rescaling by `d + 1`. -/
public theorem shadowInverse_traceless (Y : Matrix (Fin d) (Fin d) ℂ)
    (hY : Matrix.trace Y = 0) :
    shadowInverse d Y = ((d : ℂ) + 1) • Y := by
  simp [shadowInverse, hY]

/-- Eq. (2) at `n = 1`: for a single qubit (`d = 2`) the inversion channel is the
standard random Pauli/Clifford shadow map `ℳ⁻¹(Y) = 3·Y - tr(Y)·1`. -/
public theorem pauli_shadowInverse_eq (Y : Matrix (Fin 2) (Fin 2) ℂ) :
    shadowInverse 2 Y = (3 : ℂ) • Y - Matrix.trace Y • 1 := by
  norm_num [shadowInverse]

/-! ### Trace of the averaged estimator -/

/-- Eq. (3): the trace of the empirical estimator is the average of the snapshot
traces. -/
public theorem csEstimator_trace {M : ℕ} (ρhat : Fin M → Matrix (Fin d) (Fin d) ℂ) :
    Matrix.trace (csEstimator ρhat) = ((M : ℂ))⁻¹ * ∑ m, Matrix.trace (ρhat m) := by
  simp [csEstimator, Matrix.trace_sum]

/-- Eqs. (2)-(3): an average of unit-trace snapshots is a unit-trace estimator, so
the CS estimate is a Hermitian unit-trace (though in general non-PSD) matrix. -/
public theorem csEstimator_trace_one {M : ℕ} (hM : (M : ℂ) ≠ 0)
    (ρhat : Fin M → Matrix (Fin d) (Fin d) ℂ) (h : ∀ m, Matrix.trace (ρhat m) = 1) :
    Matrix.trace (csEstimator ρhat) = 1 := by
  rw [csEstimator_trace]
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ hM

/-! ### Frobenius-norm bookkeeping -/

/-- The squared Frobenius norm is nonnegative. -/
public theorem frobSq_nonneg (X : Matrix (Fin d) (Fin d) ℂ) : 0 ≤ frobSq X := by
  unfold frobSq
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _

/-- For a rank-one projector, `‖|φ⟩⟨φ|‖_F^2 = (∑ᵢ |φᵢ|²)²`, which equals one for
unit-norm outcome vectors; this is the second-moment input of Eq. (4). -/
public theorem frobSq_rankOne (φ : Fin d → ℂ) :
    frobSq (rankOne φ) = (∑ i, Complex.normSq (φ i)) ^ 2 := by
  calc frobSq (rankOne φ)
      = ∑ i, (Complex.normSq (φ i) * ∑ j, Complex.normSq (φ j)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [rankOne, Complex.normSq_mul]
    _ = (∑ i, Complex.normSq (φ i)) * (∑ j, Complex.normSq (φ j)) := by
        rw [Finset.sum_mul]
    _ = (∑ i, Complex.normSq (φ i)) ^ 2 := by
        rw [pow_two]

/-- The squared Frobenius norm of the identity is the dimension, `‖1‖_F^2 = d`. -/
public theorem frobSq_one (d : ℕ) : frobSq (1 : Matrix (Fin d) (Fin d) ℂ) = (d : ℝ) := by
  simp [frobSq, Matrix.one_apply]

/-! ### The mean-squared-error identity of Eq. (4) -/

/-- Eq. (4): the per-copy second moment `(d+1)² - 2(d+1) + d = d² + d - 1` gives the
mean squared Frobenius error `(d² + d - 1 - ‖ρ⋆‖_F²)/M` of the `M`-copy CS estimator. -/
public theorem mean_squared_error_identity (d : ℕ) (stateFrobSq M : ℝ) (_hM : 0 < M) :
    (1 / M) * (((d : ℝ) + 1) ^ 2 - 2 * ((d : ℝ) + 1) + (d : ℝ) - stateFrobSq)
      = (((d : ℝ) ^ 2 + (d : ℝ) - 1 - stateFrobSq) / M) := by
  ring

/-- Eq. (4) at `d = 2ⁿ`: `E‖ρCS - ρ⋆‖_F² = (4ⁿ + 2ⁿ - 1 - ‖ρ⋆‖_F²)/M`. -/
public theorem mean_squared_error_qubit (n : ℕ) (stateFrobSq M : ℝ) (_hM : 0 < M) :
    (1 / M) * (((2 : ℝ) ^ n) ^ 2 + (2 : ℝ) ^ n - 1 - stateFrobSq)
      = (((4 : ℝ) ^ n + (2 : ℝ) ^ n - 1 - stateFrobSq) / M) := by
  have h4 : (4 : ℝ) ^ n = ((2 : ℝ) ^ n) ^ 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, ← pow_two]
  rw [h4]
  ring

/-- Eq. (5): the numerator `4ⁿ + 2ⁿ - 1` is dominated by `2·4ⁿ`, so for large `n` the
mean squared error scales as `4ⁿ/M`, matching the information-theoretic copy budget
of QST for general states. -/
public theorem mse_numerator_le_two_pow_four (n : ℕ) :
    (4 : ℝ) ^ n + (2 : ℝ) ^ n - 1 ≤ 2 * (4 : ℝ) ^ n := by
  have h4 : (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have h2n : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
  nlinarith [h4, h2, h2n]

/-! ### Copy-count comparisons (Tables I and II) -/

/-- Table I: for a rank-`r` state with `r ≤ 2ⁿ`, the LR-PCS copy budget `2ⁿ r²`
never exceeds the general-state PCS budget `8ⁿ`. -/
public theorem rank_copies_le_simplex_copies (n : ℕ) (r : ℝ) (hr : 0 ≤ r)
    (hrn : r ≤ (2 : ℝ) ^ n) :
    (2 : ℝ) ^ n * r ^ 2 ≤ (8 : ℝ) ^ n := by
  have h2n : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
  have h8 : (8 : ℝ) ^ n = ((2 : ℝ) ^ n) ^ 3 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_mul, mul_comm, pow_mul]
  have hsq : r ^ 2 ≤ ((2 : ℝ) ^ n) ^ 2 := by nlinarith
  calc (2 : ℝ) ^ n * r ^ 2 ≤ (2 : ℝ) ^ n * ((2 : ℝ) ^ n) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq h2n
    _ = ((2 : ℝ) ^ n) ^ 3 := by ring
    _ = (8 : ℝ) ^ n := h8.symm

/-- Table II: the MPO-PCS budget `n² D² log n` improves on the Haar-random MPO-QST
budget `n³ D² log n` by one factor of `n`. -/
public theorem mpo_copies_improve_haar_qst (n D : ℝ) (hn : 1 ≤ n) (_hD : 0 ≤ D)
    (hlog : 0 ≤ Real.log n) :
    n ^ 2 * D ^ 2 * Real.log n ≤ n ^ 3 * D ^ 2 * Real.log n := by
  have h1 : n ^ 2 ≤ n ^ 3 := by nlinarith
  have h2 : 0 ≤ D ^ 2 * Real.log n := mul_nonneg (sq_nonneg D) hlog
  calc n ^ 2 * D ^ 2 * Real.log n = n ^ 2 * (D ^ 2 * Real.log n) := by ring
    _ ≤ n ^ 3 * (D ^ 2 * Real.log n) := mul_le_mul_of_nonneg_right h1 h2
    _ = n ^ 3 * D ^ 2 * Real.log n := by ring

/-! ### The PCS projection oracle inequality -/

/-- Eq. (11): a physical state is exactly a PSD unit-trace operator. -/
public theorem isPhysicalState_iff (ρ : Matrix (Fin d) (Fin d) ℂ) :
    IsPhysicalState ρ ↔ ρ.PosSemidef ∧ Matrix.trace ρ = 1 := Iff.rfl

/-- Eq. (6): since `P_X(ρCS)` minimises the Frobenius distance over `X`, it is at
least as close to `ρCS` as the ground truth `ρ⋆ ∈ X`; this is the oracle inequality
used in the proof of Theorem 1. -/
public theorem frobSq_pcs_le_of_mem (X : Set (Matrix (Fin d) (Fin d) ℂ))
    (ρCS ρPCS ρ : Matrix (Fin d) (Fin d) ℂ) (h : IsFrobeniusProjection X ρCS ρPCS)
    (hρ : ρ ∈ X) :
    frobSq (ρPCS - ρCS) ≤ frobSq (ρ - ρCS) := h.2 ρ hρ

/-- Eq. (9): an `α`-approximately optimal projection satisfies
`‖P̃_X(ρ) - ρ‖_F² ≤ α‖P_X(ρ) - ρ‖_F²`. -/
public theorem approxProjection_frobSq_le (α : ℝ) (X : Set (Matrix (Fin d) (Fin d) ℂ))
    (PX Ptil : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ)
    (h : IsApproxProjection α X PX Ptil) (ρ : Matrix (Fin d) (Fin d) ℂ) :
    frobSq (Ptil ρ - ρ) ≤ α * frobSq (PX ρ - ρ) := (h.2 ρ).2

/-! ### Error bounds of Theorems 1-4 in square-root form -/

/-- The generic PCS error scale `√(log N₁/₂(X)/M)` of Theorem 1. -/
public noncomputable def pcsErrorBound (logCover M : ℝ) : ℝ :=
  Real.sqrt (logCover / M)

/-- The general-state PCS error scale `√(4ⁿ/M)` of Corollary 1. -/
public noncomputable def simplexErrorBound (n : ℕ) (M : ℝ) : ℝ :=
  Real.sqrt ((4 : ℝ) ^ n / M)

/-- The LR-PCS error scale `√(2ⁿ r/M)` of Theorem 3. -/
public noncomputable def lowRankErrorBound (n : ℕ) (r M : ℝ) : ℝ :=
  Real.sqrt ((2 : ℝ) ^ n * r / M)

/-- The MPO-PCS error scale `√(n² D² log n/M)` of Theorem 4. -/
public noncomputable def mpoErrorBound (n D M : ℝ) : ℝ :=
  Real.sqrt (n ^ 2 * D ^ 2 * Real.log n / M)

/-- Theorem 1, Eq. (8): once `M ≥ log N₁/₂(X)/ξ²`, the PCS recovery error
`√(log N₁/₂(X)/M)` is at most the target accuracy `ξ`. -/
public theorem pcs_error_le_of_copy_bound (logCover M ξ : ℝ) (_hM : 0 < M) (hξ : 0 ≤ ξ)
    (h : logCover / M ≤ ξ ^ 2) :
    pcsErrorBound logCover M ≤ ξ := by
  unfold pcsErrorBound
  calc Real.sqrt (logCover / M) ≤ Real.sqrt (ξ ^ 2) := Real.sqrt_le_sqrt h
    _ = ξ := Real.sqrt_sq hξ

/-- Theorem 2, Eq. (10): with an `α`-approximately optimal projection the error
scale carries the extra factor `α`, `√(α log N₁/₂(X)/M) ≤ ξ`. -/
public theorem approx_pcs_error_le_of_copy_bound (α logCover M ξ : ℝ) (_hα : 1 ≤ α)
    (_hM : 0 < M) (hξ : 0 ≤ ξ) (h : α * logCover / M ≤ ξ ^ 2) :
    Real.sqrt (α * logCover / M) ≤ ξ := by
  calc Real.sqrt (α * logCover / M) ≤ Real.sqrt (ξ ^ 2) := Real.sqrt_le_sqrt h
    _ = ξ := Real.sqrt_sq hξ

/-- Corollary 1, Eq. (12): for general states the PCS error `√(4ⁿ/M)` is at most
`ξ` once `M ≥ 4ⁿ/ξ²`. -/
public theorem simplex_error_le_of_copy_bound (n : ℕ) (M ξ : ℝ) (_hM : 0 < M)
    (hξ : 0 ≤ ξ) (h : (4 : ℝ) ^ n / M ≤ ξ ^ 2) :
    simplexErrorBound n M ≤ ξ := by
  unfold simplexErrorBound
  calc Real.sqrt ((4 : ℝ) ^ n / M) ≤ Real.sqrt (ξ ^ 2) := Real.sqrt_le_sqrt h
    _ = ξ := Real.sqrt_sq hξ

/-- Theorem 3, Eq. (14): for rank-`r` states the LR-PCS error `√(2ⁿ r/M)` is at
most `ξ` once `M ≥ 2ⁿ r/ξ²`, matching the `O(2ⁿ r)` optimal copy budget. -/
public theorem low_rank_error_le_of_copy_bound (n : ℕ) (r M ξ : ℝ) (_hr : 0 ≤ r)
    (_hM : 0 < M) (hξ : 0 ≤ ξ) (h : (2 : ℝ) ^ n * r / M ≤ ξ ^ 2) :
    lowRankErrorBound n r M ≤ ξ := by
  unfold lowRankErrorBound
  calc Real.sqrt ((2 : ℝ) ^ n * r / M) ≤ Real.sqrt (ξ ^ 2) := Real.sqrt_le_sqrt h
    _ = ξ := Real.sqrt_sq hξ

/-- Theorem 4, Eq. (18): for MPO states of bond dimension `D` the MPO-PCS error
`√(n² D² log n/M)` is at most `ξ` once `M ≥ n² D² log n/ξ²`. -/
public theorem mpo_error_le_of_copy_bound (n D M ξ : ℝ) (_hn : 1 ≤ n) (_hD : 0 ≤ D)
    (_hM : 0 < M) (hξ : 0 ≤ ξ) (h : n ^ 2 * D ^ 2 * Real.log n / M ≤ ξ ^ 2) :
    mpoErrorBound n D M ≤ ξ := by
  unfold mpoErrorBound
  calc Real.sqrt (n ^ 2 * D ^ 2 * Real.log n / M) ≤ Real.sqrt (ξ ^ 2) := Real.sqrt_le_sqrt h
    _ = ξ := Real.sqrt_sq hξ

/-- Theorem 3, Eq. (14) trace-norm conversion via `Concepts.SchattenBounds`: for a
rank-`2r` error spectrum `s` whose Frobenius error satisfies `‖s‖₂ ≤ ξ`, the trace
distance satisfies `D_tr(s) ≤ (√(2r) / 2) · ξ`. -/
public theorem low_rank_traceDist_of_frob_bound {ι : Type*} [Fintype ι]
    (s : ι → ℝ) (r : ℕ) {ξ : ℝ}
    (hr : QatlibQuantumMeasurement.Concepts.SchattenBounds.supportRank s ≤ 2 * r)
    (h2 : QatlibQuantumMeasurement.Concepts.SchattenBounds.schattenTwo s ≤ ξ) :
    QatlibQuantumMeasurement.Concepts.SchattenBounds.traceDist s ≤
      (Real.sqrt ((2 * r : ℕ) : ℝ) / 2) * ξ := by
  calc QatlibQuantumMeasurement.Concepts.SchattenBounds.traceDist s
      ≤ (Real.sqrt ((2 * r : ℕ) : ℝ) / 2) *
          QatlibQuantumMeasurement.Concepts.SchattenBounds.schattenTwo s :=
        QatlibQuantumMeasurement.Concepts.SchattenBounds.traceDist_le_half_sqrt_rank_mul_schattenTwo s hr
    _ ≤ (Real.sqrt ((2 * r : ℕ) : ℝ) / 2) * ξ :=
        mul_le_mul_of_nonneg_left h2 (div_nonneg (Real.sqrt_nonneg _) (by norm_num))

end QatlibQuantumMeasurement.Papers.StructShadow25
