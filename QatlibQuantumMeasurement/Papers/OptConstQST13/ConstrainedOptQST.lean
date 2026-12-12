module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-!
# Optimal constrained tomography (arXiv:1311.1516v1)

Formalisation of the verifiable algebraic and analytic core of Mohammadi and
Branczyk, "Optimization of quantum state tomography in the presence of experimental
constraints". The file records the equally-weighted variance (EWV) of Eq. (12), its
propagation through the pseudo-inverse (Eq. (9), Eq. (14)), the Poisson and SVD forms
(Eq. (16), Eq. (18)), the averaged EWV of Eq. (26), the state factors of Eq. (28) and
the Gram and trace identities of Eq. (32), together with the frame-conditioning bounds
that control the EWV through the singular values of the measurement matrix.
-/

namespace QatlibQuantumMeasurement.Papers.OptConstQST13

@[expose] public section

/-- Euclidean inner product `x . y = sum_i x_i y_i` on a finite index type, i.e. the
`Delta a . Delta a` of Eq. (12). -/
public def dot {ι : Type*} [Fintype ι] (x y : ι → ℝ) : ℝ := ∑ i, x i * y i

/-- Equally-weighted variance of Eq. (12): `EWV = sum_i (Delta S_i)^2`. -/
public def ewv {ι : Type*} [Fintype ι] (da : ι → ℝ) : ℝ := ∑ i, da i ^ 2

/-- Error propagation `Delta a = M^+ Delta n` of Eq. (9), with `P` playing the role of
the pseudo-inverse `M^+`; `P j i` is the entry for parameter `i` and outcome `j`. -/
public def deltaParam {κ ι : Type*} [Fintype κ] (P : Matrix κ ι ℝ) (dn : κ → ℝ) : ι → ℝ :=
  fun i => ∑ j, P j i * dn j

/-- Poisson-noise EWV of Eq. (16): `EWV = sum_i sum_j (M^+_{ij})^2 n_j`. -/
public def poissonEWV {κ ι : Type*} [Fintype κ] [Fintype ι]
    (P : Matrix κ ι ℝ) (n : κ → ℝ) : ℝ :=
  ∑ i, ∑ j, (P j i) ^ 2 * n j

/-- Normalisation factor `1 / sqrt(2 d)` of the measurement matrix in Eq. (7). -/
public noncomputable def measNorm (d : ℝ) : ℝ := 1 / Real.sqrt (2 * d)

/-- Measurement matrix of Eq. (7), `M_{ij} = (1/sqrt(2d)) Tr[sigma_{j-1} E_i]`, with the
Hilbert-space trace data supplied as `T i j = Tr[sigma_{j-1} E_i]`. -/
public noncomputable def measMatrix {κ ι : Type*} (d : ℝ) (T : Matrix κ ι ℝ) : Matrix κ ι ℝ :=
  fun i j => measNorm d * T i j

/-- Weighted frame operator `M^T W M` with outcome weights `w`, cf. Eq. (32). -/
public def frameOp {κ ι : Type*} [Fintype κ] (w : κ → ℝ) (P : Matrix κ ι ℝ) : Matrix ι ι ℝ :=
  fun i k => ∑ j, w j * P j i * P j k

/-- Poisson Fisher information quadratic form `sum_j w_j (sum_i M_{ji} x_i)^2`; for the
weights `w_j = 1/n_j` this is the Fisher information of Eq. (16) in the direction `x`. -/
public def fisherForm {κ ι : Type*} [Fintype κ] [Fintype ι]
    (w : κ → ℝ) (P : Matrix κ ι ℝ) (x : ι → ℝ) : ℝ :=
  ∑ j, w j * (∑ i, P j i * x i) ^ 2

/-- SVD form of the EWV, Eq. (18): `EWV = sum_i (1/mu_i^2) (sum_k r_{ik} a_k)^2`. -/
public noncomputable def ewvSVD {ι : Type*} [Fintype ι]
    (mu : ι → ℝ) (R : Matrix ι ι ℝ) (a : ι → ℝ) : ℝ :=
  ∑ i, (1 / mu i ^ 2) * (∑ k, R i k * a k) ^ 2

/-- Average EWV of Eq. (26): `avgEWV = sum_i r_i / mu_i^2`. -/
public noncomputable def avgEWV {ι : Type*} [Fintype ι] (mu r : ι → ℝ) : ℝ :=
  ∑ i, r i / mu i ^ 2

/-- State factors `r_{i,1}` of Eq. (28): `r_{i,1} = (1/d) sum_j alpha_j U^2_{ji}`. -/
public noncomputable def rFirst {κ ι : Type*} [Fintype κ]
    (alpha : κ → ℝ) (U : Matrix κ ι ℝ) (d : ℝ) : ι → ℝ :=
  fun i => (1 / d) * ∑ j, alpha j * (U j i) ^ 2

/-- Condition number `mu_max / mu_min` of the measurement frame. -/
public noncomputable def condNumber (mumin mumax : ℝ) : ℝ := mumax / mumin

/-- Eq. (12): the EWV equals the Euclidean square `Delta a . Delta a` of the parameter
errors. -/
public theorem ewv_eq_dot {ι : Type*} [Fintype ι] (da : ι → ℝ) :
    ewv da = dot da da := by
  simp [ewv, dot, pow_two]

/-- Eq. (12): the EWV is a sum of squares, hence nonnegative. -/
public theorem ewv_nonneg {ι : Type*} [Fintype ι] (da : ι → ℝ) : 0 ≤ ewv da := by
  simp only [ewv]
  exact Finset.sum_nonneg (fun i _ => sq_nonneg (da i))

/-- Eq. (9) together with Eq. (14): substituting `Delta a = M^+ Delta n` writes the EWV
as the squared norm of the propagated count errors. -/
public theorem ewv_deltaParam {κ ι : Type*} [Fintype κ] [Fintype ι]
    (P : Matrix κ ι ℝ) (dn : κ → ℝ) :
    ewv (deltaParam P dn) = ∑ i, (∑ j, P j i * dn j) ^ 2 := by
  simp only [ewv, deltaParam]

/-- Eq. (16): the Poisson-noise EWV is nonnegative for nonnegative counts. -/
public theorem poissonEWV_nonneg {κ ι : Type*} [Fintype κ] [Fintype ι]
    (P : Matrix κ ι ℝ) {n : κ → ℝ} (hn : ∀ j, 0 ≤ n j) :
    0 ≤ poissonEWV P n := by
  simp only [poissonEWV]
  exact Finset.sum_nonneg (fun i _ =>
    Finset.sum_nonneg (fun j _ => mul_nonneg (sq_nonneg (P j i)) (hn j)))

/-- Eq. (16): the Poisson-noise EWV is monotone in the counts `n_j`. -/
public theorem poissonEWV_mono {κ ι : Type*} [Fintype κ] [Fintype ι]
    (P : Matrix κ ι ℝ) {n n' : κ → ℝ} (hn : ∀ j, n j ≤ n' j) :
    poissonEWV P n ≤ poissonEWV P n' := by
  simp only [poissonEWV]
  exact Finset.sum_le_sum (fun i _ =>
    Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hn j) (sq_nonneg (P j i))))

/-- Eq. (16): the Poisson Fisher information form is nonnegative for nonnegative
weights. -/
public theorem fisherForm_nonneg {κ ι : Type*} [Fintype κ] [Fintype ι]
    (P : Matrix κ ι ℝ) (x : ι → ℝ) {w : κ → ℝ} (hw : ∀ j, 0 ≤ w j) :
    0 ≤ fisherForm w P x := by
  simp only [fisherForm]
  exact Finset.sum_nonneg (fun j _ => mul_nonneg (hw j) (sq_nonneg _))

/-- Eq. (16): the Fisher information form is monotone in the outcome weights. -/
public theorem fisherForm_mono {κ ι : Type*} [Fintype κ] [Fintype ι]
    (P : Matrix κ ι ℝ) (x : ι → ℝ) {w w' : κ → ℝ} (hww : ∀ j, w j ≤ w' j) :
    fisherForm w P x ≤ fisherForm w' P x := by
  simp only [fisherForm]
  exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (hww j) (sq_nonneg _))

/-- Eq. (18): the SVD form of the EWV is nonnegative. -/
public theorem ewvSVD_nonneg {ι : Type*} [Fintype ι]
    (mu : ι → ℝ) (R : Matrix ι ι ℝ) (a : ι → ℝ) : 0 ≤ ewvSVD mu R a := by
  simp only [ewvSVD]
  exact Finset.sum_nonneg (fun i _ =>
    mul_nonneg (div_nonneg zero_le_one (sq_nonneg (mu i))) (sq_nonneg _))

/-- Eq. (32): the weighted frame operator `M^T W M` is symmetric. -/
public theorem frameOp_comm {κ ι : Type*} [Fintype κ]
    (w : κ → ℝ) (P : Matrix κ ι ℝ) (i k : ι) :
    frameOp w P i k = frameOp w P k i := by
  simp only [frameOp]
  exact Finset.sum_congr rfl (fun j _ => by ring)

/-- Eq. (32): the diagonal of the frame operator is the weighted squared column norm
`sum_j w_j (M_{ji})^2`. -/
public theorem frameOp_diag {κ ι : Type*} [Fintype κ]
    (w : κ → ℝ) (P : Matrix κ ι ℝ) (i : ι) :
    frameOp w P i i = ∑ j, w j * (P j i) ^ 2 := by
  simp only [frameOp]
  exact Finset.sum_congr rfl (fun j _ => by ring)

/-- Eq. (32): diagonal entries of the frame operator are nonnegative for nonnegative
weights. -/
public theorem frameOp_diag_nonneg {κ ι : Type*} [Fintype κ]
    (w : κ → ℝ) (P : Matrix κ ι ℝ) (i : ι) (hw : ∀ j, 0 ≤ w j) :
    0 ≤ frameOp w P i i := by
  rw [frameOp_diag]
  exact Finset.sum_nonneg (fun j _ => mul_nonneg (hw j) (sq_nonneg _))

/-- Eq. (32): the trace of `M^T W M` is the weighted total of squared matrix entries,
`sum_i d_i = sum_j w_j sum_i (M_{ji})^2`. -/
public theorem frameOp_trace {κ ι : Type*} [Fintype κ] [Fintype ι]
    (w : κ → ℝ) (P : Matrix κ ι ℝ) :
    (∑ i, frameOp w P i i) = ∑ j, w j * ∑ i, (P j i) ^ 2 := by
  simp only [frameOp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

/-- Eq. (7): pulling the normalisation constant out of the Gram sum of the measurement
matrix. -/
public theorem sum_sq_smul {κ ι : Type*} [Fintype κ] [Fintype ι]
    (c : ℝ) (T : Matrix κ ι ℝ) :
    (∑ i, ∑ j, (c * T i j) ^ 2) = c ^ 2 * ∑ i, ∑ j, T i j ^ 2 := by
  simp only [mul_pow]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum]

/-- Eq. (7): the squared normalisation satisfies `(1/sqrt(2d))^2 = 1/(2d)`. -/
public theorem measNorm_sq {d : ℝ} (hd : 0 < d) : measNorm d ^ 2 = 1 / (2 * d) := by
  have h2d : (0 : ℝ) ≤ 2 * d := by positivity
  simp only [measNorm]
  rw [div_pow, one_pow, Real.sq_sqrt h2d]

/-- Eq. (7) with Eq. (32): for the measurement matrix `M = (1/sqrt(2d)) T` the Gram sum
scales by `1/(2d)`. -/
public theorem gram_sq_scaled {κ ι : Type*} [Fintype κ] [Fintype ι]
    (T : Matrix κ ι ℝ) {d : ℝ} (hd : 0 < d) :
    (∑ i, ∑ j, (measMatrix d T) i j ^ 2) = (1 / (2 * d)) * ∑ i, ∑ j, T i j ^ 2 := by
  simp only [measMatrix]
  rw [sum_sq_smul, measNorm_sq hd]

/-- Eq. (26): the average EWV is nonnegative when the state factors `r_i` are. -/
public theorem avgEWV_nonneg {ι : Type*} [Fintype ι] (mu r : ι → ℝ) (hr : ∀ i, 0 ≤ r i) :
    0 ≤ avgEWV mu r := by
  simp only [avgEWV]
  exact Finset.sum_nonneg (fun i _ => div_nonneg (hr i) (sq_nonneg (mu i)))

/-- Eq. (26), bookkeeping: a constant denominator factors out of the sum. -/
public theorem sum_div_const {ι : Type*} [Fintype ι] (r : ι → ℝ) (c : ℝ) :
    (∑ i, r i / c) = (∑ i, r i) / c := by
  simp_rw [div_eq_mul_inv]
  rw [Finset.sum_mul]

/-- Eq. (26) at a tight frame: if every singular value equals `m`, the average EWV is
`(sum_i r_i)/m^2`. -/
public theorem avgEWV_of_singular_values_eq {ι : Type*} [Fintype ι]
    (mu r : ι → ℝ) {m : ℝ} (hmu : ∀ i, mu i = m) :
    avgEWV mu r = (∑ i, r i) / m ^ 2 := by
  simp only [avgEWV]
  have hcongr : (∑ i, r i / mu i ^ 2) = ∑ i, r i / m ^ 2 := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hmu i]
  rw [hcongr]
  exact sum_div_const r (m ^ 2)

/-- Eq. (26), conditioning bound: if every singular value is at least `m > 0` and the
state factors are nonnegative, then `avgEWV <= (sum_i r_i)/m^2`. -/
public theorem avgEWV_le_of_singular_values_ge {ι : Type*} [Fintype ι]
    (mu r : ι → ℝ) {m : ℝ} (hm : 0 < m) (hmu : ∀ i, m ≤ mu i) (hr : ∀ i, 0 ≤ r i) :
    avgEWV mu r ≤ (∑ i, r i) / m ^ 2 := by
  simp only [avgEWV]
  calc (∑ i, r i / mu i ^ 2) ≤ ∑ i, r i / m ^ 2 := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        have hpos : (0 : ℝ) < mu i := lt_of_lt_of_le hm (hmu i)
        have hmu2 : (0 : ℝ) < mu i ^ 2 := pow_pos hpos 2
        have hm2 : (0 : ℝ) < m ^ 2 := pow_pos hm 2
        have hsq : m ^ 2 ≤ mu i ^ 2 := by
          have h1 : 0 ≤ mu i - m := by linarith [hmu i]
          have h2 : 0 ≤ mu i + m := by linarith [hmu i]
          nlinarith [mul_nonneg h1 h2]
        rw [div_le_div_iff₀ hmu2 hm2]
        exact mul_le_mul_of_nonneg_left hsq (hr i)
    _ = (∑ i, r i) / m ^ 2 := sum_div_const r (m ^ 2)

/-- Eq. (26), conditioning bound in the other direction: if every singular value is
positive and at most `M`, then `(sum_i r_i)/M^2 <= avgEWV`. -/
public theorem avgEWV_ge_of_singular_values_le {ι : Type*} [Fintype ι]
    (mu r : ι → ℝ) {M : ℝ} (hM : 0 < M) (hmu0 : ∀ i, 0 < mu i) (hmu : ∀ i, mu i ≤ M)
    (hr : ∀ i, 0 ≤ r i) :
    (∑ i, r i) / M ^ 2 ≤ avgEWV mu r := by
  simp only [avgEWV]
  rw [← sum_div_const r (M ^ 2)]
  refine Finset.sum_le_sum (fun i _ => ?_)
  have hM2 : (0 : ℝ) < M ^ 2 := pow_pos hM 2
  have hmu2 : (0 : ℝ) < mu i ^ 2 := pow_pos (hmu0 i) 2
  have hsq : mu i ^ 2 ≤ M ^ 2 := by
    have h1 : 0 ≤ M - mu i := by linarith [hmu i]
    have h2 : 0 ≤ M + mu i := by linarith [hmu0 i]
    nlinarith [mul_nonneg h1 h2]
  rw [div_le_div_iff₀ hM2 hmu2]
  exact mul_le_mul_of_nonneg_left hsq (hr i)

/-- Frame conditioning: the condition number of the measurement frame is positive. -/
public theorem condNumber_pos {mumin mumax : ℝ} (hm : 0 < mumin) (hM : 0 < mumax) :
    0 < condNumber mumin mumax := by
  simp only [condNumber]
  exact div_pos hM hm

/-- Frame conditioning: a frame with `mu_min <= mu_max` has condition number at least
one. -/
public theorem one_le_condNumber {mumin mumax : ℝ} (hm : 0 < mumin) (hle : mumin ≤ mumax) :
    1 ≤ condNumber mumin mumax := by
  simp only [condNumber]
  rw [le_div_iff₀ hm]
  simpa using hle

/-- Eq. (28): the state factors `r_{i,1}` are nonnegative for `d > 0` and nonnegative
outcome weights `alpha`. -/
public theorem rFirst_nonneg {κ ι : Type*} [Fintype κ] (alpha : κ → ℝ) (U : Matrix κ ι ℝ)
    {d : ℝ} (hd : 0 < d) (ha : ∀ j, 0 ≤ alpha j) (i : ι) :
    0 ≤ rFirst alpha U d i := by
  simp only [rFirst]
  refine mul_nonneg ?_ ?_
  · positivity
  · exact Finset.sum_nonneg (fun j _ => mul_nonneg (ha j) (sq_nonneg _))

/-- Eq. (28): summing `r_{i,1}` over the parameters exchanges the two sums and factors
`1/d`. -/
public theorem sum_rFirst {κ ι : Type*} [Fintype κ] [Fintype ι]
    (alpha : κ → ℝ) (U : Matrix κ ι ℝ) (d : ℝ) :
    (∑ i, rFirst alpha U d i) = (1 / d) * ∑ j, alpha j * ∑ i, (U j i) ^ 2 := by
  simp only [rFirst]
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.mul_sum]

/-- Eq. (28) with Eq. (19): for a frame with orthonormal rows, i.e.
`sum_i U_{ji}^2 = 1` for every outcome, `sum_i r_{i,1} = (1/d) sum_j alpha_j`. -/
public theorem sum_rFirst_of_orthonormal {κ ι : Type*} [Fintype κ] [Fintype ι]
    (alpha : κ → ℝ) (U : Matrix κ ι ℝ) {d : ℝ}
    (hU : ∀ j, ∑ i, (U j i) ^ 2 = 1) :
    (∑ i, rFirst alpha U d i) = (1 / d) * ∑ j, alpha j := by
  rw [sum_rFirst]
  congr 1
  simp [hU]

end

end QatlibQuantumMeasurement.Papers.OptConstQST13
