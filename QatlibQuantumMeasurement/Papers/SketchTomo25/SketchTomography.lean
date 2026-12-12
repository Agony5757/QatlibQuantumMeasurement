module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

open scoped ComplexOrder Matrix

namespace QatlibQuantumMeasurement.Papers.SketchTomo25

@[expose] public section

/-! # Sketch Tomography (2512.03333v2): algebraic core

Formalization of the algebraic skeleton of "Sketch Tomography: Hybridizing Classical
Shadow and Matrix Product State": the normalized Pauli expansion of a density matrix
(Equation (1)), the tensor-train parametrization of its coefficient tensor
(Equations (2) and (8)), the classical-shadow linear sketch operator together with its
unbiasedness (Equations (5)--(7)), the partial-trace consistency of reduced density
matrices, and the Frobenius / bond-dimension error propagation behind Proposition 1.
-/

/-! ## Pauli basis, coefficient tensor and density matrices (Equation (1)) -/

/-- The normalized single-qubit Pauli operators
`(sigma^1, sigma^2, sigma^3, sigma^4) = (I/sqrt 2, X/sqrt 2, Y/sqrt 2, Z/sqrt 2)`.
Section 2 of the fixed edition fixes on every site `k` the quadruple
`(sigma_k^1, sigma_k^2, sigma_k^3, sigma_k^4) = (I_2/sqrt 2, sigma_k^X/sqrt 2,
sigma_k^Y/sqrt 2, sigma_k^Z/sqrt 2)`. -/
public noncomputable def pauliOp (a : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j =>
    if a = 0 then (if i = j then 1 / (Real.sqrt 2 : ℂ) else 0)
    else if a = 1 then (if i ≠ j then 1 / (Real.sqrt 2 : ℂ) else 0)
    else if a = 2 then
      (if i ≠ j then
        (if i = 0 then -(Complex.I) / (Real.sqrt 2 : ℂ) else Complex.I / (Real.sqrt 2 : ℂ))
      else 0)
    else
      (if i = j then
        (if i = 0 then 1 / (Real.sqrt 2 : ℂ) else -(1 / (Real.sqrt 2 : ℂ))) else 0)

/-- A density matrix on a finite-dimensional Hilbert space: positive semidefinite with unit
trace, as fixed for `rho` in Section 2 of the source. -/
public def IsDensityMatrix {H : Type*} [Fintype H] [DecidableEq H]
    (rho : Matrix H H ℂ) : Prop :=
  Matrix.PosSemidef rho ∧ Matrix.trace rho = 1

/-- Unit-trace normalization of a density matrix, as in Section 2 of the source. -/
public theorem IsDensityMatrix.trace_eq_one {H : Type*} [Fintype H] [DecidableEq H]
    (rho : Matrix H H ℂ) (h : IsDensityMatrix rho) : Matrix.trace rho = 1 :=
  h.2

/-- The Hilbert--Schmidt pairing `(A, B) ↦ tr(A * B)`, written as a sum over entries of the
product index type so that every linearity statement is a finite-sum identity. -/
public def hsPair {H : Type*} [Fintype H] (A B : Matrix H H ℂ) : ℂ :=
  ∑ p : H × H, A p.1 p.2 * B p.2 p.1

/-- Equation (5) of the fixed edition, linearity form: the Hilbert--Schmidt pairing is
linear in its first argument, `(sum_j c_j • A_j, B) = sum_j c_j (A_j, B)`. -/
public theorem hsPair_sum_smul {Idx H : Type*} [Fintype Idx] [Fintype H]
    (A : Idx → Matrix H H ℂ) (c : Idx → ℂ) (B : Matrix H H ℂ) :
    hsPair (∑ j, c j • A j) B = ∑ j, c j * hsPair (A j) B := by
  simp only [hsPair, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun p _ => by ring

/-- The coefficient tensor `C(i_1, ..., i_n) = tr(rho * P i)` of Equation (1) of the fixed
edition, where `P i` is the global operator `prod_l sigma_l^{i_l}` and `hsPair` is the
Hilbert--Schmidt pairing `tr(rho * P i)`. -/
public def tensorCoeff {Idx H : Type*} [Fintype H]
    (P : Idx → Matrix H H ℂ) (rho : Matrix H H ℂ) (i : Idx) : ℂ :=
  hsPair rho (P i)

/-- Equation (1), coefficient inversion: if `P` is orthonormal for the Hilbert--Schmidt
pairing (`(P i, P j) = delta_ij`) and `rho = sum_j c_j • P j`, then the expansion coefficient
of `rho` along `P i` is `(rho, P i) = c i`. -/
public theorem tensorCoeff_eq_of_expansion {Idx H : Type*} [Fintype Idx] [DecidableEq Idx]
    [Fintype H]
    (P : Idx → Matrix H H ℂ) (rho : Matrix H H ℂ) (c : Idx → ℂ)
    (hOrtho : ∀ i j, hsPair (P i) (P j) = if i = j then 1 else 0)
    (hExp : rho = ∑ j, c j • P j) (i : Idx) :
    tensorCoeff P rho i = c i := by
  rw [tensorCoeff, hExp, hsPair_sum_smul]
  calc ∑ j, c j * hsPair (P j) (P i) = c i * hsPair (P i) (P i) := by
        refine Finset.sum_eq_single i ?_ ?_
        · intro j _ hji
          simp [hOrtho, hji]
        · intro hi
          exact absurd (Finset.mem_univ i) hi
    _ = c i := by simp [hOrtho]

/-! ## Tensor-train (MPS) parametrization of the coefficient tensor (Equations (2) and (8)) -/

/-- Data of the tensor-train decomposition of Equation (2) of the fixed edition: the bond
dimensions `bond : Fin (n+1) -> Nat` (with `bond 0 = bond n = 1` for open boundaries) and the
site tensors `comp k` of shape `bond k x 4 x bond (k+1)`. -/
public structure TTData (n : ℕ) where
  bond : Fin (n + 1) → ℕ
  comp : (k : Fin n) → Fin (bond k.castSucc) → Fin 4 → Fin (bond k.succ) → ℂ

/-- The tensor-train contraction `C(i_1, ..., i_n)` of Equation (2) of the fixed edition: the
sum over all virtual bond configurations `alpha` of the product of the site tensors
`G_1, ..., G_n`. -/
public noncomputable def TTData.coeff {n : ℕ} (T : TTData n) (idx : Fin n → Fin 4) : ℂ :=
  ∑ alpha : ((k : Fin (n + 1)) → Fin (T.bond k)),
    ∏ k : Fin n, T.comp k (alpha k.castSucc) (idx k) (alpha k.succ)

/-- The density-matrix output `rho_tilde` of Equation (8) of the fixed edition: the
tensor-train coefficient tensor contracted with the (normalized) Pauli operator basis
`sigma`, using the estimated tensor components `G_1, ..., G_n`. -/
public noncomputable def TTData.density {n : ℕ} {H : Type*} [Fintype H] (T : TTData n)
    (sigma : (Fin n → Fin 4) → Matrix H H ℂ) : Matrix H H ℂ :=
  ∑ idx : Fin n → Fin 4, T.coeff idx • sigma idx

/-- MPS contraction consistency (Equations (2) and (8)): the Pauli coefficient tensor of the
tensor-train density matrix of Equation (8) is exactly the tensor-train contraction of the
site tensors, i.e. Equation (2) and Equation (8) are inverse to each other on coefficients. -/
public theorem tensorCoeff_density {n : ℕ} {H : Type*} [Fintype H]
    (T : TTData n) (sigma : (Fin n → Fin 4) → Matrix H H ℂ)
    (hOrtho : ∀ i j, hsPair (sigma i) (sigma j) = if i = j then 1 else 0)
    (idx : Fin n → Fin 4) :
    tensorCoeff sigma (TTData.density T sigma) idx = T.coeff idx := by
  refine tensorCoeff_eq_of_expansion sigma (TTData.density T sigma) T.coeff hOrtho ?_ idx
  rfl

/-! ## The linear sketch operator (Equations (5), (6) and (7)) -/

/-- The linear sketch `(S, C) ↦ sum_i S i * C i` of Equation (5) of the fixed edition: the
contraction of the coefficient tensor `C` with a sketch tensor `S = S^{>k} ⊗ S^{<k}`, i.e.
the value of the linear measurement `B_k` of Equation (6). -/
public def sketchB {n : ℕ} (S C : (Fin n → Fin 4) → ℂ) : ℂ :=
  ∑ i, S i * C i

/-- Equation (5), additivity: the sketch value `B_k` is additive in the coefficient tensor,
i.e. `B_k` is a linear measurement of `C` as asserted after Equation (6). -/
public theorem sketchB_add {n : ℕ} (S C C' : (Fin n → Fin 4) → ℂ) :
    sketchB S (C + C') = sketchB S C + sketchB S C' := by
  simp [sketchB, mul_add, Finset.sum_add_distrib]

/-- Equation (5), homogeneity: the sketch value `B_k` is complex-homogeneous in the
coefficient tensor, completing the linearity of the measurement `B_k` of Equation (6). -/
public theorem sketchB_smul {n : ℕ} (S C : (Fin n → Fin 4) → ℂ) (c : ℂ) :
    sketchB S (c • C) = c * sketchB S C := by
  simp only [sketchB, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Equation (5), subtractivity: differences of coefficient tensors produce differences of
sketch values, the form in which the sketch error is propagated below. -/
public theorem sketchB_sub {n : ℕ} (S C C' : (Fin n → Fin 4) → ℂ) :
    sketchB S (C - C') = sketchB S C - sketchB S C' := by
  simp [sketchB, mul_sub, Finset.sum_sub_distrib]

/-- The linear sketch operator of Equations (5)--(7) of the fixed edition: it sends a
coefficient tensor `C` to the vector `k ↦ (S^{>k} ⊗ S^{<k}, C)` of sketch values `B_k`. -/
public noncomputable def sketchOperator {n : ℕ} (S : Fin n → (Fin n → Fin 4) → ℂ) :
    ((Fin n → Fin 4) → ℂ) →ₗ[ℂ] (Fin n → ℂ) where
  toFun C := fun k => sketchB (S k) C
  map_add' C C' := by
    funext k
    simpa using sketchB_add (S k) C C'
  map_smul' c C := by
    funext k
    simpa using sketchB_smul (S k) C c

/-- Equation (5), evaluation form: the `k`-th sketch value of the sketch operator is the
contraction `(S^{>k} ⊗ S^{<k}, C)` of Equation (5). -/
public theorem sketchOperator_apply {n : ℕ} (S : Fin n → (Fin n → Fin 4) → ℂ)
    (C : (Fin n → Fin 4) → ℂ) (k : Fin n) :
    sketchOperator S C k = sketchB (S k) C := rfl

/-! ## Classical-shadow expectation and unbiasedness (Equations (5) and (6)) -/

/-- Expectation of a complex-valued statistic over a finite classical-shadow ensemble with
real weights `p` (the direct-mean reading of the estimates `rho_hat_1, ..., rho_hat_W` of
Section 2 of the source). -/
public def shadowExpect {Omega : Type*} [Fintype Omega] (p : Omega → ℝ) (f : Omega → ℂ) : ℂ :=
  ∑ omega, (p omega : ℂ) * f omega

/-- Linearity of the classical-shadow expectation: the expectation of a sum of statistics is
the sum of expectations, as used for the observable estimations of Section 2. -/
public theorem shadowExpect_add {Omega : Type*} [Fintype Omega] (p : Omega → ℝ)
    (f g : Omega → ℂ) :
    shadowExpect p (fun omega => f omega + g omega) = shadowExpect p f + shadowExpect p g := by
  simp [shadowExpect, mul_add, Finset.sum_add_distrib]

/-- Complex homogeneity of the classical-shadow expectation. -/
public theorem shadowExpect_smul {Omega : Type*} [Fintype Omega] (p : Omega → ℝ)
    (f : Omega → ℂ) (c : ℂ) :
    shadowExpect p (fun omega => c * f omega) = c * shadowExpect p f := by
  simp only [shadowExpect, Finset.mul_sum]
  exact Finset.sum_congr rfl fun omega _ => by ring

/-- Normalization of the constant statistic: for any `c` the expectation is
`(sum_omega p omega) * c`, which is `c` whenever the weights sum to one, as required for an
unbiased classical-shadow estimator in Section 2 of the source. -/
public theorem shadowExpect_const {Omega : Type*} [Fintype Omega] (p : Omega → ℝ) (c : ℂ) :
    shadowExpect p (fun _ => c) = (∑ omega, (p omega : ℂ)) * c := by
  simp only [shadowExpect]
  rw [Finset.sum_mul]

/-- Unbiasedness of the sketch of Equations (5)--(6): the expectation of the sketch value
`(S, C_hat)` is the sketch value `(S, E[C_hat])` of the expected coefficient tensor, i.e.
sketching commutes with the classical-shadow expectation. -/
public theorem shadowExpect_sketchB {n : ℕ} {Omega : Type*} [Fintype Omega] (p : Omega → ℝ)
    (S : (Fin n → Fin 4) → ℂ) (Chat : Omega → (Fin n → Fin 4) → ℂ) :
    shadowExpect p (fun omega => sketchB S (Chat omega))
      = sketchB S (fun idx => shadowExpect p (fun omega => Chat omega idx)) := by
  simp only [shadowExpect, sketchB, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun idx _ => Finset.sum_congr rfl fun omega _ => by ring

/-- Equation (5)--(6), unbiased sketch expectation identity: if the classical-shadow estimate
`C_hat` is unbiased for the coefficient tensor `C` entrywise, then each sketch value
`B_k = (S^{>k} ⊗ S^{<k}, C)` is estimated without bias by `(S^{>k} ⊗ S^{<k}, C_hat)`. -/
public theorem sketch_unbiased {n : ℕ} {Omega : Type*} [Fintype Omega] (p : Omega → ℝ)
    (S : Fin n → (Fin n → Fin 4) → ℂ) (Chat : Omega → (Fin n → Fin 4) → ℂ)
    (C : (Fin n → Fin 4) → ℂ)
    (h : ∀ idx, shadowExpect p (fun omega => Chat omega idx) = C idx) (k : Fin n) :
    shadowExpect p (fun omega => sketchB (S k) (Chat omega)) = sketchB (S k) C := by
  rw [shadowExpect_sketchB]
  simp only [sketchB]
  exact Finset.sum_congr rfl fun idx _ => by rw [h idx]

/-- Equation (5) evaluated on the tensor-train output of Equation (8): the sketch value of
the reconstructed density matrix is the contraction of the sketch tensor with the
tensor-train coefficient tensor of Equation (2). -/
public theorem sketchB_density {n : ℕ} {H : Type*} [Fintype H] (T : TTData n)
    (sigma : (Fin n → Fin 4) → Matrix H H ℂ)
    (hOrtho : ∀ i j, hsPair (sigma i) (sigma j) = if i = j then 1 else 0)
    (S : (Fin n → Fin 4) → ℂ) :
    sketchB S (fun idx => tensorCoeff sigma (TTData.density T sigma) idx)
      = ∑ idx, S idx * T.coeff idx := by
  simp only [sketchB]
  exact Finset.sum_congr rfl fun idx _ => by rw [tensorCoeff_density T sigma hOrtho idx]

/-! ## Reduced density matrices and partial-trace consistency (Section 2.1, Equation (8)) -/

/-- The reduced density matrix `rho_A = tr_B rho` obtained by tracing out the second factor of
a bipartite system, the object `rho_A` used for the entanglement entropy
`-log(tr rho_A^2)` in Section 3.1 of the fixed edition. -/
public def partialTrace {A B : Type*} [Fintype B] (rho : Matrix (A × B) (A × B) ℂ) :
    Matrix A A ℂ :=
  fun a a' => ∑ b, rho (a, b) (a', b)

/-- Additivity of the partial trace, i.e. `tr_B` is linear on density matrices. -/
public theorem partialTrace_add {A B : Type*} [Fintype B]
    (rho sigma : Matrix (A × B) (A × B) ℂ) :
    partialTrace (rho + sigma) = partialTrace rho + partialTrace sigma := by
  funext a a'
  simp [partialTrace, Finset.sum_add_distrib]

/-- Complex homogeneity of the partial trace. -/
public theorem partialTrace_smul {A B : Type*} [Fintype B] (c : ℂ)
    (rho : Matrix (A × B) (A × B) ℂ) :
    partialTrace (c • rho) = c • partialTrace rho := by
  funext a a'
  simp [partialTrace, Finset.mul_sum]

/-- Reduced-density-matrix consistency: the partial trace preserves the trace,
`tr_A (tr_B rho) = tr rho`, so `rho_A` is again a unit-trace state whenever `rho` is. -/
public theorem trace_partialTrace {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    [DecidableEq B] (rho : Matrix (A × B) (A × B) ℂ) :
    Matrix.trace (partialTrace rho) = Matrix.trace rho := by
  simp [Matrix.trace, partialTrace, Fintype.sum_prod_type]

/-- MPS contraction consistency for product states: contracting a product tensor
`rho = rho_A ⊗ rho_B` over the second factor returns `rho_A * tr rho_B`, the elementary
contraction identity behind the tensor-train reduction of Equation (8). -/
public theorem partialTrace_prod {A B : Type*} [Fintype B] [DecidableEq B]
    (rhoA : Matrix A A ℂ) (rhoB : Matrix B B ℂ) :
    partialTrace (fun (p : A × B) (q : A × B) => rhoA p.1 q.1 * rhoB p.2 q.2)
      = fun a a' => rhoA a a' * Matrix.trace rhoB := by
  funext a a'
  simp [partialTrace, Matrix.trace, Finset.mul_sum]

/-! ## Frobenius and bond-dimension error propagation (Proposition 1) -/

/-- Squared Frobenius norm `||rho||_F^2 = sum_ij ||rho_ij||^2` of a density matrix, the
quantity controlled by the convergence guarantee of Proposition 1. -/
public noncomputable def frobNormSq {H : Type*} [Fintype H] (rho : Matrix H H ℂ) : ℝ :=
  ∑ i, ∑ j, ‖rho i j‖ ^ 2

/-- Frobenius distance `||rho - rho_tilde||_F = sqrt (||rho - rho_tilde||_F^2)` between two
density matrices, the error measured in Proposition 1 of the fixed edition. -/
public noncomputable def frobDist {H : Type*} [Fintype H] (rho rhoTilde : Matrix H H ℂ) : ℝ :=
  Real.sqrt (frobNormSq (rho - rhoTilde))

/-- Proposition 1, squared Frobenius propagation: if every entry of `rho - rho_tilde` is
bounded by `delta`, then `||rho - rho_tilde||_F^2 <= delta^2 * (dim H)^2`. -/
public theorem frobNormSq_le_of_entrywise {H : Type*} [Fintype H] (rho rhoTilde : Matrix H H ℂ)
    (delta : ℝ) (_hdelta : 0 ≤ delta) (h : ∀ i j, ‖rho i j - rhoTilde i j‖ ≤ delta) :
    frobNormSq (rho - rhoTilde) ≤ delta ^ 2 * (Fintype.card H : ℝ) ^ 2 := by
  have hstep : frobNormSq (rho - rhoTilde) ≤ ∑ i : H, ∑ _j : H, delta ^ 2 := by
    simp only [frobNormSq, Matrix.sub_apply]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      pow_le_pow_left₀ (norm_nonneg _) (h i j) 2
  have hconst : (∑ i : H, ∑ _j : H, delta ^ 2) = delta ^ 2 * (Fintype.card H : ℝ) ^ 2 := by
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  exact le_trans hstep (le_of_eq hconst)

/-- Proposition 1, Frobenius form: an entrywise (sketch) error `delta` on the density matrix
propagates to the Frobenius error bound `||rho - rho_tilde||_F <= dim H * delta`. -/
public theorem frobDist_le_of_entrywise {H : Type*} [Fintype H] (rho rhoTilde : Matrix H H ℂ)
    (delta : ℝ) (hdelta : 0 ≤ delta) (h : ∀ i j, ‖rho i j - rhoTilde i j‖ ≤ delta) :
    frobDist rho rhoTilde ≤ (Fintype.card H : ℝ) * delta := by
  have hsq : frobNormSq (rho - rhoTilde) ≤ ((Fintype.card H : ℝ) * delta) ^ 2 := by
    refine le_trans (frobNormSq_le_of_entrywise rho rhoTilde delta hdelta h) ?_
    rw [mul_pow]
    exact le_of_eq (by ring)
  calc frobDist rho rhoTilde = Real.sqrt (frobNormSq (rho - rhoTilde)) := rfl
    _ ≤ Real.sqrt (((Fintype.card H : ℝ) * delta) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = (Fintype.card H : ℝ) * delta := Real.sqrt_sq (mul_nonneg (by positivity) hdelta)

/-- Proposition 1 for `n` qubits: with Hilbert-space dimension `2^n`, an entrywise error
`delta` on the density matrix propagates to `||rho - rho_tilde||_F <= 2^n * delta`. -/
public theorem frobDist_le_qubits (n : ℕ) (rho rhoTilde : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (delta : ℝ) (hdelta : 0 ≤ delta) (h : ∀ i j, ‖rho i j - rhoTilde i j‖ ≤ delta) :
    frobDist rho rhoTilde ≤ (2 : ℝ) ^ n * delta := by
  have hcard : ((Fintype.card (Fin (2 ^ n)) : ℕ) : ℝ) = (2 : ℝ) ^ n := by
    simp
  simpa [hcard] using frobDist_le_of_entrywise rho rhoTilde delta hdelta h

/-- Error propagation through the linear sketch of Equation (5): the sketch error is
bounded by the `S`-weighted accumulation of the coefficient-tensor errors. -/
public theorem sketchB_error_le {n : ℕ} (S Chat C : (Fin n → Fin 4) → ℂ) :
    ‖sketchB S Chat - sketchB S C‖ ≤ ∑ i, ‖S i‖ * ‖Chat i - C i‖ := by
  have hsub : sketchB S Chat - sketchB S C = ∑ i, S i * (Chat i - C i) := by
    simp only [sketchB, mul_sub]
    rw [Finset.sum_sub_distrib]
  rw [hsub]
  calc ‖∑ i, S i * (Chat i - C i)‖ ≤ ∑ i, ‖S i * (Chat i - C i)‖ :=
        norm_sum_le Finset.univ _
    _ = ∑ i, ‖S i‖ * ‖Chat i - C i‖ :=
        Finset.sum_congr rfl fun i _ => norm_mul (S i) (Chat i - C i)

/-- Uniform-error corollary of the sketch propagation bound: if every coefficient error is at
most `eta`, the sketch value `B_k` of Equation (5) is estimated with error at most
`(sum_i ||S i||) * eta`. -/
public theorem sketchB_error_le_of_uniform {n : ℕ} (S Chat C : (Fin n → Fin 4) → ℂ)
    (eta : ℝ) (h : ∀ i, ‖Chat i - C i‖ ≤ eta) :
    ‖sketchB S Chat - sketchB S C‖ ≤ (∑ i, ‖S i‖) * eta := by
  refine le_trans (sketchB_error_le S Chat C) ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (norm_nonneg _)

/-- Bond-dimension count behind Equation (2): the tensor-train contraction sums over
`prod_k bond k` virtual bond configurations `alpha_0, ..., alpha_n`. -/
public theorem tt_bond_config_card (n : ℕ) (bond : Fin (n + 1) → ℕ) :
    Fintype.card ((k : Fin (n + 1)) → Fin (bond k)) = ∏ k : Fin (n + 1), bond k := by
  simp [Fintype.card_pi]

/-- Bond-dimension parameter count: a tensor train with bond dimensions `bond` has
`sum_k 4 * bond k * bond (k+1)` complex variational parameters (physical dimension `4` per
site), the complexity budget of the ansatz of Equation (2). -/
public theorem tt_param_card (n : ℕ) (bond : Fin (n + 1) → ℕ) :
    Fintype.card (Σ k : Fin n, Fin (bond k.castSucc) × Fin 4 × Fin (bond k.succ))
      = ∑ k : Fin n, 4 * bond k.castSucc * bond k.succ := by
  rw [Fintype.card_sigma]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Fintype.card_prod, Fintype.card_fin]
  ring

/-! ## Sample-complexity statements of Proposition 1 and Proposition 2 -/

/-- Proposition 1 (informal upper bound) as a predicate on the number `B` of random Pauli
measurements: `B` dominating `c * n^2 * log(n / delta) / eps^2` suffices for
`||rho - rho_tilde||_F < eps` with probability at least `1 - delta`. -/
public noncomputable def prop1SampleComplexity (n B : ℕ) (c eps delta : ℝ) : Prop :=
  0 < c ∧ 0 < eps ∧ 0 < delta ∧
    c * (n : ℝ) ^ 2 * Real.log ((n : ℝ) / delta) / eps ^ 2 ≤ (B : ℝ)

/-- Proposition 2 (informal lower bound) as a predicate: some matrix product state requires
at least order `eps * n^2` measurements before `||rho_tilde - rho||_F <= eps` can be
guaranteed. -/
public noncomputable def prop2SampleLowerBound (n B : ℕ) (c eps : ℝ) : Prop :=
  0 < c ∧ 0 < eps ∧ c * eps * (n : ℝ) ^ 2 ≤ (B : ℝ)

end

end QatlibQuantumMeasurement.Papers.SketchTomo25
