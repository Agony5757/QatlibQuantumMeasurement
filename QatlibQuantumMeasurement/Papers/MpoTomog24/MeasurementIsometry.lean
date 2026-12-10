module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The measurement isometry and deterministic least-squares inequality for
MPO tomography, Eqs. (6), (7), and (12). -/

public section

set_option autoImplicit false

open scoped Kronecker

namespace QatlibQuantumMeasurement.Papers.MpoTomog24

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]

/-- The matrix that exchanges the two copies of the measurement space. -/
@[expose] def copySwap : Matrix (I × I) (I × I) ℂ :=
  fun a b => if a = b.swap then 1 else 0

/-- The two-copy moment of uniform spherical 2-design effects, including the
normalization by dimension and number of effects. -/
@[expose] def UniformSecondMoment (A : J → Matrix I I ℂ) : Prop :=
  (∑ k, A k ⊗ₖ A k) =
    (((Fintype.card I : ℝ) / ((Fintype.card J : ℝ) * ((Fintype.card I : ℝ) + 1)) : ℝ) : ℂ) •
      ((1 : Matrix (I × I) (I × I) ℂ) + copySwap)

/-- The real Born linear functional of a measurement effect. -/
@[expose] def born (A X : Matrix I I ℂ) : ℝ := (A * X).trace.re

/-- The square of the Frobenius norm in the computational basis. -/
@[expose] def frobeniusSq (X : Matrix I I ℂ) : ℝ :=
  ∑ i, ∑ j, Complex.normSq (X i j)

omit [DecidableEq I] in
private theorem exchange_trace (X : Matrix I I ℂ) :
    (∑ a : I × I, (X ⊗ₖ X) a a.swap) = (X * X).trace := by
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type]

private theorem trace_swap_mul (X : Matrix I I ℂ) :
    ((copySwap : Matrix (I × I) (I × I) ℂ) * (X ⊗ₖ X)).trace = (X * X).trace := by
  rw [← exchange_trace]
  simp only [Matrix.trace, Matrix.diag]
  apply Finset.sum_congr rfl
  intro a _
  rw [Matrix.mul_apply]
  have hs (b : I × I) : a = b.swap ↔ b = a.swap := by
    constructor <;> intro h <;> simpa using (congrArg Prod.swap h).symm
  simp [copySwap, hs, mul_comm]

omit [DecidableEq I] in
/-- The trace of a product of Hermitian matrices is its real Born score. -/
theorem born_complex_eq_trace (A X : Matrix I I ℂ) (hA : A.IsHermitian) (hX : X.IsHermitian) :
    ((born A X : ℝ) : ℂ) = (A * X).trace := by
  apply Complex.ext
  · rfl
  change 0 = (A * X).trace.im
  symm
  apply Complex.conj_eq_iff_im.mp
  change star ((A * X).trace) = (A * X).trace
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hX.eq, Matrix.trace_mul_comm]

omit [DecidableEq I] in
/-- The real trace of a Hermitian square is its squared Frobenius norm. -/
theorem trace_square_re_eq_frobeniusSq (X : Matrix I I ℂ) (hX : X.IsHermitian) :
    ((X * X).trace).re = frobeniusSq X := by
  unfold frobeniusSq
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have he := congrFun (congrFun hX.eq j) i
  change star (X i j) = X j i at he
  rw [← he]
  simp [Complex.mul_conj]

omit [DecidableEq I] in
private theorem trace_real (X : Matrix I I ℂ) (hX : X.IsHermitian) :
    ((X.trace.re : ℝ) : ℂ) = X.trace := by
  apply Complex.ext
  · rfl
  change 0 = X.trace.im
  symm
  apply Complex.conj_eq_iff_im.mp
  change star X.trace = X.trace
  rw [← Matrix.trace_conjTranspose, hX.eq]

/-- Equation (6): the Born data of a Hermitian matrix have an exact
scaled Frobenius-and-trace squared norm. -/
theorem born_sq_sum (A : J → Matrix I I ℂ) (hA : ∀ k, (A k).IsHermitian)
    (hD : UniformSecondMoment A) (X : Matrix I I ℂ) (hX : X.IsHermitian) :
    (∑ k, (born (A k) X)^2) =
      (Fintype.card I : ℝ) / ((Fintype.card J : ℝ) * ((Fintype.card I : ℝ) + 1)) *
        (frobeniusSq X + X.trace.re ^ 2) := by
  let c : ℝ := (Fintype.card I : ℝ) / ((Fintype.card J : ℝ) * ((Fintype.card I : ℝ) + 1))
  have hM : (∑ k, A k ⊗ₖ A k) =
      (c : ℂ) • ((1 : Matrix (I × I) (I × I) ℂ) + copySwap) := hD
  have hSum : (∑ k, ((A k * X).trace)^2) = (c : ℂ) * ((X * X).trace + X.trace^2) := by
    calc
      _ = (∑ k, ((A k ⊗ₖ A k) * (X ⊗ₖ X)).trace) := by
        simp [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, pow_two]
      _ = (((∑ k, A k ⊗ₖ A k) * (X ⊗ₖ X))).trace := by
        rw [Finset.sum_mul, Matrix.trace_sum]
      _ = _ := by
        rw [hM, Matrix.smul_mul, add_mul, one_mul, Matrix.trace_smul, Matrix.trace_add,
          Matrix.trace_kronecker, trace_swap_mul, smul_eq_mul]
        ring
  have hL : (∑ k, ((A k * X).trace)^2).re = ∑ k, (born (A k) X)^2 := by
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [← born_complex_eq_trace (A k) X (hA k) hX, ← Complex.ofReal_pow, Complex.ofReal_re]
  have him : X.trace.im = 0 := congrArg Complex.im (trace_real X hX).symm
  have hX₁ : (X.trace^2).re = X.trace.re ^ 2 := by
    simp [pow_two, Complex.mul_re, him]
  have hp := congrArg Complex.re hSum
  rw [hL, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.add_re, trace_square_re_eq_frobeniusSq X hX, hX₁] at hp
  exact hp

/-- Equation (7): differences of trace-one Hermitian matrices have exact
measurement distance proportional to their squared Frobenius distance. -/
theorem born_difference_sq (A : J → Matrix I I ℂ) (hA : ∀ k, (A k).IsHermitian)
    (hD : UniformSecondMoment A) (X Y : Matrix I I ℂ) (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (htX : X.trace = 1) (htY : Y.trace = 1) :
    (∑ k, (born (A k) X - born (A k) Y)^2) =
      (Fintype.card I : ℝ) / ((Fintype.card J : ℝ) * ((Fintype.card I : ℝ) + 1)) *
        frobeniusSq (X - Y) := by
  have h := born_sq_sum A hA hD (X - Y) (hX.sub hY)
  simpa [born, Matrix.mul_sub, Matrix.trace_sub, htX, htY] using h

/-- The constrained least-squares objective for empirical probabilities. -/
@[expose] def fitLoss (A : J → Matrix I I ℂ) (y : J → ℝ) (X : Matrix I I ℂ) : ℝ :=
  ∑ k, (born (A k) X - y k)^2

omit [DecidableEq I] in
/-- Equation (12): the basic inequality from feasibility of the true MPO
and global optimality of the constrained fit. -/
theorem least_squares_basic (A : J → Matrix I I ℂ) (y : J → ℝ)
    (feasible : Set (Matrix I I ℂ)) (truth estimate : Matrix I I ℂ) (ht : truth ∈ feasible)
    (hfit : IsMinOn (fitLoss A y) feasible estimate) :
    (∑ k, (born (A k) estimate - born (A k) truth)^2) ≤
      2 * ∑ k, (y k - born (A k) truth) * (born (A k) estimate - born (A k) truth) := by
  have h : fitLoss A y estimate ≤ fitLoss A y truth := hfit ht
  have hexpand : fitLoss A y estimate =
      fitLoss A y truth + (∑ k, (born (A k) estimate - born (A k) truth)^2) -
      2 * ∑ k, (y k - born (A k) truth) * (born (A k) estimate - born (A k) truth) := by
    unfold fitLoss
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  linarith

/-- The exact deterministic Frobenius inequality obtained by combining
the 2-design isometry with the constrained least-squares basic inequality. -/
theorem least_squares_design_direction (A : J → Matrix I I ℂ) (y : J → ℝ)
    (hA : ∀ k, (A k).IsHermitian) (hD : UniformSecondMoment A)
    (feasible : Set (Matrix I I ℂ)) (truth estimate : Matrix I I ℂ)
    (ht : truth ∈ feasible) (hfit : IsMinOn (fitLoss A y) feasible estimate)
    (hTruth : truth.IsHermitian) (hEst : estimate.IsHermitian)
    (hTruthTr : truth.trace = 1) (hEstTr : estimate.trace = 1) :
    (Fintype.card I : ℝ) / ((Fintype.card J : ℝ) * ((Fintype.card I : ℝ) + 1)) *
      frobeniusSq (estimate - truth) ≤
      2 * ∑ k, (y k - born (A k) truth) * born (A k) (estimate - truth) := by
  rw [← born_difference_sq A hA hD estimate truth hEst hTruth hEstTr hTruthTr]
  simpa [born, Matrix.mul_sub, Matrix.trace_sub] using least_squares_basic A y feasible truth estimate ht hfit

end QatlibQuantumMeasurement.Papers.MpoTomog24
