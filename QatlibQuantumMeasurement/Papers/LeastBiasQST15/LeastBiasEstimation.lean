module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.LeastBiasQST15

/-!
# Least-bias state estimation with incomplete unbiased measurements

Algebraic core of arXiv:1509.07614v1 (Rehacek, Hradil, Teo, Sanchez-Soto, Ng, Chai,
Englert).  Formalized here: the mutual-unbiasedness trace kernel of Eq. (2.1) and the
completeness relation of Eq. (2.2); the affine feasibility constraint on outcome
probabilities and the zero-sum fluctuation weights of Eqs. (2.5)-(2.7); the orthogonality of
distinct weight hyperplanes of Eq. (2.8); the Euclidean coefficient metric of Eq. (2.9); the
Hilbert-Schmidt overlap decomposition of Eq. (2.10); the unbiased linear-inversion truncation
of Eqs. (2.11)-(2.12); the unit-trace normalizations of Eqs. (2.4)-(2.5); and the uniform
Shannon entropy value of Eq. (2.16).
-/

/-- The MU trace kernel of Eq. (2.1).  For projectors `Pi_{ak}` and `Pi_{bl}` indexed by
`(a, k)` and `(b, l)` it returns `delta_{ab} delta_{kl} + (1 - delta_{ab}) / d`. -/
public noncomputable def muTrace (d : ℕ) (x y : Fin (d + 1) × Fin d) : ℝ :=
  if x.1 = y.1 then (if x.2 = y.2 then 1 else 0) else (d : ℝ)⁻¹

/-- Eq. (2.1), diagonal case: `Tr(Pi_{ak} Pi_{ak}) = 1`. -/
public theorem muTrace_self (d : ℕ) (x : Fin (d + 1) × Fin d) :
    muTrace d x x = 1 := by
  simp [muTrace]

/-- Eq. (2.1), orthogonality within one basis: `Tr(Pi_{ak} Pi_{al}) = 0` for `k != l`. -/
public theorem muTrace_same_basis_ne (d : ℕ) (a : Fin (d + 1)) {k l : Fin d}
    (h : k ≠ l) : muTrace d (a, k) (a, l) = 0 := by
  simp [muTrace, h]

/-- Eq. (2.1), mutual unbiasedness: `Tr(Pi_{ak} Pi_{bl}) = 1/d` for `a != b`. -/
public theorem muTrace_ne_basis (d : ℕ) {a b : Fin (d + 1)} (h : a ≠ b) (k l : Fin d) :
    muTrace d (a, k) (b, l) = (d : ℝ)⁻¹ := by
  simp [muTrace, h]

/-- Eq. (2.2) in kernel form: summing the overlap over one complete MU basis gives unity. -/
public theorem sum_muTrace_complete (d : ℕ) (a : Fin (d + 1)) (l : Fin d) :
    ∑ k : Fin d, muTrace d (a, k) (a, l) = 1 := by
  have hterm : ∀ k : Fin d, muTrace d (a, k) (a, l) = if k = l then (1 : ℝ) else 0 := by
    intro k
    simp [muTrace]
  simp [hterm]

/-- Outcome probabilities of one MU basis, the data from which the fluctuation weights of
Eq. (2.6) are formed. -/
public structure BasisData (d : ℕ) where
  prob : Fin d → ℝ

/-- Affine feasibility of Eq. (2.3): the `d` outcome probabilities of a basis sum to one. -/
public def BasisData.Normalized {d : ℕ} (B : BasisData d) : Prop :=
  ∑ k, B.prob k = 1

/-- Fluctuation weights `w_k = p_k - 1/d` of Eq. (2.6). -/
public noncomputable def BasisData.weight {d : ℕ} (B : BasisData d) (k : Fin d) : ℝ :=
  B.prob k - (d : ℝ)⁻¹

/-- Eqs. (2.5)-(2.6) as a decomposition: `p_k = 1/d + w_k` splits every probability into the
unbiased part and its fluctuation weight. -/
public theorem BasisData.prob_eq_inv_add_weight {d : ℕ} (B : BasisData d) (k : Fin d) :
    B.prob k = (d : ℝ)⁻¹ + B.weight k := by
  simp only [BasisData.weight]
  ring

/-- Eqs. (2.6)-(2.7): normalized basis data gives zero-sum weights, so the hyperplane
`sum_k w_k = 0` has dimension `d - 1`. -/
public theorem BasisData.sum_weight_eq_zero {d : ℕ} [NeZero d] (B : BasisData d)
    (hB : B.Normalized) : ∑ k, B.weight k = 0 := by
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hB' : ∑ k, B.prob k = 1 := hB
  simp only [BasisData.weight]
  rw [Finset.sum_sub_distrib, hB', Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_inv_cancel₀ hd]
  ring

/-- Off-diagonal Hilbert-Schmidt overlap of weight components from two distinct MU bases,
Eq. (2.7): every pair of outcomes contributes the mutual-unbiasedness value `1/d`. -/
public noncomputable def crossInner (d : ℕ) (w v : Fin d → ℝ) : ℝ :=
  ∑ k : Fin d, ∑ l : Fin d, w k * v l * (d : ℝ)⁻¹

/-- Eq. (2.8), factorization step: the `1/d` cross kernel factors out of the double sum. -/
public theorem crossInner_eq_mul_sum {d : ℕ} (w v : Fin d → ℝ) :
    crossInner d w v = (∑ k, w k) * (∑ l, v l) * (d : ℝ)⁻¹ := by
  unfold crossInner
  calc ∑ k : Fin d, ∑ l : Fin d, w k * v l * (d : ℝ)⁻¹
      = ∑ k : Fin d, w k * (∑ l : Fin d, v l) * (d : ℝ)⁻¹ := by
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.mul_sum, Finset.sum_mul]
    _ = (∑ k : Fin d, w k) * (∑ l : Fin d, v l) * (d : ℝ)⁻¹ := by
        rw [Finset.sum_mul, Finset.sum_mul]

/-- Eq. (2.8): hyperplane components attached to distinct MU bases are orthogonal in the
Hilbert-Schmidt metric whenever the per-basis weights sum to zero. -/
public theorem crossInner_eq_zero {d : ℕ} (w v : Fin d → ℝ) (hw : ∑ k, w k = 0)
    (hv : ∑ l, v l = 0) : crossInner d w v = 0 := by
  rw [crossInner_eq_mul_sum, hw, hv]
  ring

/-- The convex-set remark after Eq. (2.13): convex combinations of zero-sum weight vectors
are again zero-sum, so the feasible weights form a convex set. -/
public theorem sum_weight_convex {d : ℕ} (w v : Fin d → ℝ) (t : ℝ)
    (hw : ∑ k, w k = 0) (hv : ∑ k, v k = 0) :
    ∑ k, (t * w k + (1 - t) * v k) = 0 := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw, hv]
  ring

/-- Eq. (2.9): squared Hilbert-Schmidt distance of two reconstructed operators, written as
the Euclidean squared distance of their fluctuation weights. -/
public noncomputable def hsDistSq (d : ℕ) (w v : Fin (d + 1) → Fin d → ℝ) : ℝ :=
  ∑ a : Fin (d + 1), ∑ k : Fin d, (w a k - v a k) ^ 2

/-- Eq. (2.9): the Euclidean coefficient metric is nonnegative. -/
public theorem hsDistSq_nonneg {d : ℕ} (w v : Fin (d + 1) → Fin d → ℝ) :
    0 ≤ hsDistSq d w v := by
  unfold hsDistSq
  apply Finset.sum_nonneg
  intro a _
  apply Finset.sum_nonneg
  intro k _
  exact sq_nonneg (w a k - v a k)

/-- Eq. (2.9): coinciding weight vectors are at zero distance. -/
public theorem hsDistSq_self {d : ℕ} (w : Fin (d + 1) → Fin d → ℝ) :
    hsDistSq d w w = 0 := by
  unfold hsDistSq
  simp

/-- Eq. (2.9): the Euclidean coefficient metric is symmetric. -/
public theorem hsDistSq_comm {d : ℕ} (w v : Fin (d + 1) → Fin d → ℝ) :
    hsDistSq d w v = hsDistSq d v w := by
  unfold hsDistSq
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Eqs. (2.10) and (2.15): Hilbert-Schmidt overlap of two reconstructed operators equals
`1/d` plus the Euclidean overlap of their traceless weight parts. -/
public noncomputable def overlap (d : ℕ) (w v : Fin (d + 1) → Fin d → ℝ) : ℝ :=
  (d : ℝ)⁻¹ + ∑ a : Fin (d + 1), ∑ k : Fin d, w a k * v a k

/-- Eqs. (2.10) and (2.15): the overlap is symmetric, as a Hilbert-Schmidt inner product. -/
public theorem overlap_comm {d : ℕ} (w v : Fin (d + 1) → Fin d → ℝ) :
    overlap d w v = overlap d v w := by
  unfold overlap
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Eqs. (2.10) and (2.15): the squared Hilbert-Schmidt norm of a reconstructed operator is
nonnegative. -/
public theorem overlap_self_nonneg {d : ℕ} (w : Fin (d + 1) → Fin d → ℝ) :
    0 ≤ overlap d w w := by
  unfold overlap
  have h1 : 0 ≤ (d : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg d)
  have h2 : 0 ≤ ∑ a : Fin (d + 1), ∑ k : Fin d, w a k * w a k := by
    apply Finset.sum_nonneg
    intro a _
    apply Finset.sum_nonneg
    intro k _
    exact mul_self_nonneg (w a k)
  linarith

/-- Eq. (2.5), normalization: the completely mixed state `(1/d) 1` on a `d`-dimensional
Hilbert space has unit trace. -/
public theorem trace_maximally_mixed {d : ℕ} [NeZero d] :
    Matrix.trace ((d : ℂ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ)) = 1 := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
  simp [hd]

/-- Eq. (2.4): the single-basis linear-inversion estimator `sum_k p_k Pi_k` has unit trace
when the projectors have unit trace and the probabilities are normalized. -/
public theorem trace_single_basis_estimator {d : ℕ} (p : Fin d → ℂ)
    (P : Fin d → Matrix (Fin d) (Fin d) ℂ) (hP : ∀ k, Matrix.trace (P k) = 1)
    (hp : ∑ k, p k = 1) :
    Matrix.trace (∑ k, p k • P k) = 1 := by
  rw [Matrix.trace_sum]
  simp [Matrix.trace_smul, hP, hp]

/-- Eq. (2.11): truncated fluctuation weights of the unbiased linear-inversion estimator.
The first `M` bases retain their measured weights; all bases with `a >= M` are set to zero. -/
public def ulinTrunc (M : ℕ) {d : ℕ} (w : Fin (d + 1) → Fin d → ℝ) :
    Fin (d + 1) → Fin d → ℝ :=
  fun a k => if (a : ℕ) < M then w a k else 0

/-- Eq. (2.11), measured bases: for `a < M` the truncated weight equals the measured one. -/
public theorem ulinTrunc_of_lt {M d : ℕ} (w : Fin (d + 1) → Fin d → ℝ) {a : Fin (d + 1)}
    (ha : (a : ℕ) < M) (k : Fin d) : ulinTrunc M w a k = w a k := by
  simp [ulinTrunc, ha]

/-- Eq. (2.11), unmeasured bases: for `a >= M` the truncated weight vanishes. -/
public theorem ulinTrunc_of_ge {M d : ℕ} (w : Fin (d + 1) → Fin d → ℝ) {a : Fin (d + 1)}
    (ha : M ≤ (a : ℕ)) (k : Fin d) : ulinTrunc M w a k = 0 := by
  have hlt : ¬ (a : ℕ) < M := not_lt.mpr ha
  simp [ulinTrunc, hlt]

/-- Eq. (2.12) in per-outcome form: estimated probability `p_hat_k = 1/d + w_k`. -/
public noncomputable def estProb {d : ℕ} (w : Fin d → ℝ) (k : Fin d) : ℝ :=
  (d : ℝ)⁻¹ + w k

/-- Eq. (2.12): for an unmeasured basis (`a >= M`) the ULIN estimator predicts the unbiased
probability `1/d` for every outcome. -/
public theorem estProb_ulinTrunc_ge {M d : ℕ} (w : Fin (d + 1) → Fin d → ℝ)
    {a : Fin (d + 1)} (ha : M ≤ (a : ℕ)) (k : Fin d) :
    estProb (fun l => ulinTrunc M w a l) k = (d : ℝ)⁻¹ := by
  have hlt : ¬ (a : ℕ) < M := not_lt.mpr ha
  simp [estProb, ulinTrunc, hlt]

/-- Eq. (2.16): the Shannon entropy of the uniform (ULIN) probabilities `1/d` on `d`
outcomes evaluates to `log d`. -/
public theorem shannon_entropy_uniform {d : ℕ} [NeZero d] :
    -(∑ _k : Fin d, (d : ℝ)⁻¹ * Real.log ((d : ℝ)⁻¹)) = Real.log (d : ℝ) := by
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hcancel : (d : ℝ) * (d : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hd
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.log_inv]
  have h : (d : ℝ) * ((d : ℝ)⁻¹ * -Real.log (d : ℝ)) = -Real.log (d : ℝ) := by
    rw [← mul_assoc, hcancel, one_mul]
  rw [h, neg_neg]

end QatlibQuantumMeasurement.Papers.LeastBiasQST15
