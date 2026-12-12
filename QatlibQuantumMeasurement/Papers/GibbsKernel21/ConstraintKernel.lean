module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Gibbs commutator constraints and singular-vector truncation

Equations (3)–(7) and Appendix A of arXiv:2112.10418v1. The commutator
calculation works for every finite family of test operators. The error bound
is deterministic for each additive noise realization. The expectation and
perturbative remainder in Eq. (9) need further probabilistic analysis.
-/

@[expose] public section

open scoped Matrix

namespace QatlibQuantumMeasurement.Papers.GibbsKernel21

/-- Complex operators of dimension d. -/
public abbrev Op (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

variable {d m q : ℕ}

/-- Expansion in a fixed operator list, such as the specified local Paulis. -/
public noncomputable def ham (S : Fin m → Op d) (v : Fin m → ℝ) : Op d :=
  ∑ j, (v j : ℂ) • S j

/-- The normalized exponential in Eq. (1). Physical normalization requires
a nonzero partition function. -/
public noncomputable def gibbs (H : Op d) : Op d :=
  (NormedSpace.exp (-H)).trace⁻¹ • NormedSpace.exp (-H)

/-- The trace normalization of Eq. (1) when its denominator is nonzero. -/
public theorem gibbs_trace (H : Op d) (h : (NormedSpace.exp (-H)).trace ≠ 0) :
    (gibbs H).trace = 1 := by
  rw [gibbs, Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ h]

/-- Commutation follows from the matrix exponential and is preserved by normalization. -/
public theorem gibbs_commute (H : Op d) : Commute H (gibbs H) :=
  ((Commute.refl H).neg_right.exp_right).smul_right _

/-- Equation (3) holds for any stationary state and any constraint observable. -/
public theorem commutator_zero (A H ρ : Op d) (h : Commute H ρ) :
    ((A * H - H * A) * ρ).trace = 0 := by
  rw [sub_mul, Matrix.trace_sub, Matrix.mul_assoc, h.eq, ← Matrix.mul_assoc,
    Matrix.trace_mul_cycle A ρ H, sub_self]

/-- The real commutator measurement matrix in Eq. (6). -/
public noncomputable def constraints (A : Fin q → Op d) (S : Fin m → Op d)
    (ρ : Op d) : Matrix (Fin q) (Fin m) ℝ :=
  Matrix.of fun i j => (Complex.I * ((A i * S j - S j * A i) * ρ).trace).re

/-- For arbitrary coefficients the measured residual is the vector of
commutator expectations against the assembled Hamiltonian. -/
public theorem residual (A : Fin q → Op d) (S : Fin m → Op d) (ρ : Op d)
    (v : Fin m → ℝ) (i : Fin q) :
    (constraints A S ρ *ᵥ v) i =
      (Complex.I * ((A i * ham S v - ham S v * A i) * ρ).trace).re := by
  simp only [ham, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    ← Finset.sum_sub_distrib, ← smul_sub, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul,
    Finset.mul_sum, Complex.re_sum, Matrix.mulVec, dotProduct, constraints, Matrix.of_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_left_comm]
  simp [Complex.mul_re, mul_comm]

/-- Equations (5)–(6) for the actual exponential of a finite linear combination. -/
public theorem gibbs_kernel (A : Fin q → Op d) (S : Fin m → Op d) (v : Fin m → ℝ) :
    constraints A S (gibbs (ham S v)) *ᵥ v = 0 := by
  funext i
  rw [residual, commutator_zero _ _ _ (gibbs_commute _)]
  simp

/-- The residual on the true vector is purely the sampled noise term. -/
public theorem noisy_residual (K E : Matrix (Fin q) (Fin m) ℝ) (v : Fin m → ℝ)
    (h : K *ᵥ v = 0) (ε : ℝ) : (K + ε • E) *ᵥ v = ε • (E *ᵥ v) := by
  rw [Matrix.add_mulVec, h, zero_add, Matrix.smul_mulVec]

/-- Euclidean squared norm in coefficient space. -/
public noncomputable def normSqVec (x : Fin m → ℝ) : ℝ := ∑ i, x i ^ 2

/-- Orthogonal columns preserve the squared Euclidean norm. -/
public theorem orthogonal_sq (U : Matrix (Fin q) (Fin m) ℝ) (h : Uᵀ * U = 1)
    (x : Fin m → ℝ) : normSqVec (U *ᵥ x) = normSqVec x := by
  have hdot : ∀ {k : ℕ} (y : Fin k → ℝ), normSqVec y = y ⬝ᵥ y := by
    intro k y
    simp only [normSqVec, dotProduct, pow_two]
  rw [hdot, hdot, ← Matrix.dotProduct_transpose_mulVec U x (U *ᵥ x),
    Matrix.mulVec_mulVec, h, Matrix.one_mulVec]

/-- Project onto the right singular vectors indexed by the retained set. -/
public noncomputable def project (V : Matrix (Fin m) (Fin m) ℝ) (keep : Finset (Fin m))
    (v : Fin m → ℝ) : Fin m → ℝ :=
  V *ᵥ fun i => if i ∈ keep then (Vᵀ *ᵥ v) i else 0

/-- The squared projection error is exactly the discarded coordinate mass. -/
public theorem projection_error (V : Matrix (Fin m) (Fin m) ℝ)
    (h₁ : Vᵀ * V = 1) (h₂ : V * Vᵀ = 1) (keep : Finset (Fin m)) (v : Fin m → ℝ) :
    normSqVec (v - project V keep v) =
      ∑ i, if i ∈ keep then 0 else ((Vᵀ *ᵥ v) i) ^ 2 := by
  have hv : V *ᵥ Vᵀ *ᵥ v = v := by rw [Matrix.mulVec_mulVec, h₂, Matrix.one_mulVec]
  unfold project
  conv_lhs => arg 1; lhs; rw [← hv]
  rw [← Matrix.mulVec_sub, orthogonal_sq V h₁]
  unfold normSqVec
  exact Finset.sum_congr rfl fun i _ => by by_cases hi : i ∈ keep <;> simp [hi]

/-- A deterministic companion to Eq. (9). For a measured thin SVD, the
discarded singular values control the squared projection error by the
actual noise energy on the true kernel vector. -/
public theorem noise_bound (K E U : Matrix (Fin q) (Fin m) ℝ)
    (V : Matrix (Fin m) (Fin m) ℝ) (σ v : Fin m → ℝ) (keep : Finset (Fin m))
    (ε gap : ℝ) (hK : K *ᵥ v = 0) (hU : Uᵀ * U = 1)
    (h₁ : Vᵀ * V = 1) (h₂ : V * Vᵀ = 1)
    (hsvd : (K + ε • E) * V = U * Matrix.diagonal σ)
    (hgap : ∀ i, i ∉ keep → gap ≤ σ i ^ 2) :
    gap * normSqVec (v - project V keep v) ≤ ε ^ 2 * normSqVec (E *ᵥ v) := by
  have hv : V *ᵥ Vᵀ *ᵥ v = v := by rw [Matrix.mulVec_mulVec, h₂, Matrix.one_mulVec]
  have hr : U *ᵥ Matrix.diagonal σ *ᵥ (Vᵀ *ᵥ v) = ε • (E *ᵥ v) := by
    rw [Matrix.mulVec_mulVec, ← hsvd, ← Matrix.mulVec_mulVec, hv,
      noisy_residual K E v hK]
  have hsq : normSqVec (ε • (E *ᵥ v)) = ε ^ 2 * normSqVec (E *ᵥ v) := by
    simp [normSqVec, Finset.mul_sum, mul_pow]
  rw [projection_error V h₁ h₂, ← hsq, ← hr, orthogonal_sq U hU, normSqVec, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Matrix.mulVec_diagonal, mul_pow]
  by_cases hi : i ∈ keep
  · simp only [ite_eq_left hi, mul_zero]
    exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  · rw [ite_eq_right hi]
    exact mul_le_mul_of_nonneg_right (hgap i hi) (sq_nonneg _)

/-- The covariance contraction from Appendix A, Eqs. (A8)–(A10), for
a finite weighted noise ensemble with identity second-moment matrix.
The index can label all matrix entries and c their fixed test coefficients. -/
public theorem noise_moment {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι]
    (p : Ω → ℝ) (E : Ω → ι → ℝ) (c : ι → ℝ)
    (h : ∀ i j, (∑ w, p w * (E w i * E w j)) = if j = i then 1 else 0) :
    (∑ w, p w * (∑ i, c i * E w i) ^ 2) = ∑ i, c i ^ 2 := by
  have hp (w : Ω) : p w * (∑ i, c i * E w i) ^ 2 =
      ∑ i, ∑ j, c i * c j * (p w * (E w i * E w j)) := by
    rw [pow_two, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [hp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp [← Finset.mul_sum, h, mul_ite, pow_two]

/-- For fixed left and right unit vectors the projected matrix noise has
unit second moment, as in the zeroth-order term of Eq. (A10). -/
public theorem projected_moment {Ω : Type*} [Fintype Ω] (p : Ω → ℝ)
    (E : Ω → Matrix (Fin q) (Fin m) ℝ) (u : Fin q → ℝ) (v : Fin m → ℝ)
    (hu : normSqVec u = 1) (hv : normSqVec v = 1)
    (h : ∀ i j : Fin q × Fin m,
      (∑ w, p w * (E w i.1 i.2 * E w j.1 j.2)) = if j = i then 1 else 0) :
    (∑ w, p w * (u ⬝ᵥ (E w *ᵥ v)) ^ 2) = 1 := by
  have hproj (w : Ω) : u ⬝ᵥ (E w *ᵥ v) =
      ∑ i : Fin q × Fin m, u i.1 * v i.2 * E w i.1 i.2 := by
    rw [Fintype.sum_prod_type]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp_rw [hproj]
  rw [noise_moment p (fun w (i : Fin q × Fin m) => E w i.1 i.2)
    (fun i => u i.1 * v i.2) h, Fintype.sum_prod_type]
  simp only [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
  exact (congrArg₂ (· * ·) hu hv).trans (one_mul 1)

/-- The per-mode upper numerator in Eq. (9) follows from unit second
moments. This bound needs no independence between the two projected noises. -/
public theorem mode_bound {Ω : Type*} [Fintype Ω] (p X Y : Ω → ℝ)
    (hp : ∀ w, 0 ≤ p w) (hX : ∑ w, p w * (X w) ^ 2 = 1)
    (hY : ∑ w, p w * (Y w) ^ 2 = 1) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (∑ w, p w * (s * X w + t * Y w) ^ 2) ≤ (s + t) ^ 2 := by
  calc
    _ ≤ ∑ w, (s + t) * (s * (p w * (X w) ^ 2) + t * (p w * (Y w) ^ 2)) := by
      refine Finset.sum_le_sum fun w _ => ?_
      have hx := mul_nonneg (mul_nonneg (mul_nonneg (hp w) hs) ht) (sq_nonneg (X w - Y w))
      linarith only [hx]
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        hX, hY, mul_one, mul_one, pow_two]

end QatlibQuantumMeasurement.Papers.GibbsKernel21
