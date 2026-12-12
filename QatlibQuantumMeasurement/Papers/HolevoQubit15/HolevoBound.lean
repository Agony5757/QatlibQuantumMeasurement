module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Explicit Holevo bound for two-parameter qubit estimation

Algebraic core of J. Suzuki, "Explicit formula for the Holevo bound for two-parameter
qubit estimation problem", arXiv:1505.06437v1 (fixed edition).

Formalized here: the SLD and RLD Cramer-Rao bounds of Eqs. (1), (2), (20), (21), the
third bound of Eq. (3), the nonnegative correction of Eq. (6), the piecewise Holevo
bound of Theorem I.1, Eq. (5), and the order relations of Lemma II.2 that follow from
the explicit formula.

All matrices below are real `2 x 2` matrices. In a bound `C[W]`, `W` is the weight
matrix of Eq. (11); `Rinv`, `Iinv`, `ReZ`, `ImZ` are the real and imaginary parts of
the Hermitian matrices appearing in Eqs. (2), (3), (21).
-/

namespace QatlibQuantumMeasurement.Papers.HolevoQubit15

@[expose] public section

/-- The trace `Tr A = A 0 0 + A 1 1` of a `2 x 2` real matrix; cf. Eqs. (1), (20). -/
public def tr2 (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := A 0 0 + A 1 1

/-- The determinant `det A = A 0 0 * A 1 1 - A 0 1 * A 1 0` of a `2 x 2` real matrix. -/
public def det2 (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := A 0 0 * A 1 1 - A 0 1 * A 1 0

/-- The trace of the product of two `2 x 2` real matrices, written out entrywise:
`Tr (W G) = sum over i, j of W i j * G j i`. -/
public def trMul (W G : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  W 0 0 * G 0 0 + W 0 1 * G 1 0 + W 1 0 * G 0 1 + W 1 1 * G 1 1

/-- `TrAbs {W X}` of Eqs. (3), (15), (16): the sum of the absolute values of the
eigenvalues of the product `W X`. For `W > 0` and Hermitian `X` those eigenvalues
`l 1`, `l 2` are real and Eq. (16) gives
`TrAbs {W X} = |l 1| + |l 2| = sqrt (l 1 ^ 2 + l 2 ^ 2 + 2 * |l 1 * l 2|)
= sqrt (tr (W X) ^ 2 + 2 * |det (W X)|)`; this closed form is taken as the
definition for `2 x 2` matrices. -/
public noncomputable def TrAbs (W X : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  Real.sqrt (tr2 ((W * X) * (W * X)) + 2 * |det2 (W * X)|)

/-- The SLD Cramer-Rao bound `C^S_theta[W] = Tr (W G_theta^{-1})` of Eqs. (1), (20),
where `Ginv` stands for the inverse SLD Fisher information matrix `G_theta^{-1}`. -/
public def CS (W Ginv : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := trMul W Ginv

/-- The RLD Cramer-Rao bound `C^R_theta[W] = Tr {W Re Gtilde_theta^{-1}} +
TrAbs {W Im Gtilde_theta^{-1}}` of Eqs. (2), (21), where `Rinv` and `Iinv` are the
real and imaginary parts of the inverse RLD Fisher information matrix. -/
public noncomputable def CR (W Rinv Iinv : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  trMul W Rinv + TrAbs W Iinv

/-- The third bound `C^Z_theta[W] = Tr {W Re Z_theta} + TrAbs {W Im Z_theta}` of
Eq. (3), where `Z_theta` is the Hermitian matrix of Eq. (4). -/
public noncomputable def CZ (W ReZ ImZ : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  trMul W ReZ + TrAbs W ImZ

/-- The set of weight matrices of Eq. (11): `2 x 2` real symmetric matrices with
positive leading principal minors (Sylvester's criterion for positive definiteness). -/
public def IsWeightMatrix (W : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  W 0 1 = W 1 0 ∧ 0 < W 0 0 ∧ 0 < W 0 0 * W 1 1 - W 0 1 * W 1 0

/-- The nonnegative function `S_theta[W]` of Eq. (6):
`S_theta[W] = ((C^Z_theta[W] + C^S_theta[W]) / 2 - C^R_theta[W]) ^ 2 /
(C^Z_theta[W] - C^R_theta[W])`. The arguments are `C^S_theta[W]`, `C^R_theta[W]`,
`C^Z_theta[W]`. -/
public noncomputable def S (cs cr cz : ℝ) : ℝ := ((cz + cs) / 2 - cr) ^ 2 / (cz - cr)

/-- The Holevo bound `C^H_theta[W]` of Theorem I.1, Eq. (5): it equals
`C^R_theta[W]` when `C^R_theta[W] >= (C^Z_theta[W] + C^S_theta[W]) / 2`, and
`C^R_theta[W] + S_theta[W]` otherwise. The arguments are `C^S_theta[W]`,
`C^R_theta[W]`, `C^Z_theta[W]`. -/
public noncomputable def CH (cs cr cz : ℝ) : ℝ := by
  classical
  exact if cr ≥ (cz + cs) / 2 then cr else cr + S cs cr cz

/-- Eq. (20) (and Eq. (1)): the SLD Cramer-Rao bound is additive in the weight
matrix. -/
public theorem CS_add (W₁ W₂ Ginv : Matrix (Fin 2) (Fin 2) ℝ) :
    CS (W₁ + W₂) Ginv = CS W₁ Ginv + CS W₂ Ginv := by
  simp only [CS, trMul, Matrix.add_apply]
  ring

/-- Eq. (20) (and Eq. (1)): the SLD Cramer-Rao bound is homogeneous of degree one in
the weight matrix. -/
public theorem CS_smul (c : ℝ) (W Ginv : Matrix (Fin 2) (Fin 2) ℝ) :
    CS (c • W) Ginv = c * CS W Ginv := by
  simp only [CS, trMul, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Eq. (16): `TrAbs {W X}` is a sum of absolute values, hence nonnegative. -/
public theorem TrAbs_nonneg (W X : Matrix (Fin 2) (Fin 2) ℝ) : 0 ≤ TrAbs W X := by
  unfold TrAbs
  exact Real.sqrt_nonneg _

/-- Eq. (21): the `TrAbs` term is a nonnegative correction, so `Tr {W Re Gtilde^{-1}}`
alone is a lower bound for the RLD Cramer-Rao bound. -/
public theorem trMul_le_CR (W Rinv Iinv : Matrix (Fin 2) (Fin 2) ℝ) :
    trMul W Rinv ≤ CR W Rinv Iinv := by
  unfold CR
  linarith [TrAbs_nonneg W Iinv]

/-- Eq. (3): the `TrAbs` term is a nonnegative correction, so `Tr {W Re Z_theta}`
alone is a lower bound for `C^Z_theta[W]`. -/
public theorem trMul_le_CZ (W ReZ ImZ : Matrix (Fin 2) (Fin 2) ℝ) :
    trMul W ReZ ≤ CZ W ReZ ImZ := by
  unfold CZ
  linarith [TrAbs_nonneg W ImZ]

/-- Eq. (11): the weight matrices form a cone, i.e. a positive multiple of a weight
matrix is again a weight matrix. -/
public theorem IsWeightMatrix.smul {W : Matrix (Fin 2) (Fin 2) ℝ} (hW : IsWeightMatrix W)
    {c : ℝ} (hc : 0 < c) : IsWeightMatrix (c • W) := by
  unfold IsWeightMatrix
  refine ⟨?_, ?_, ?_⟩
  · simp only [Matrix.smul_apply, smul_eq_mul]
    rw [hW.1]
  · simp only [Matrix.smul_apply, smul_eq_mul]
    exact mul_pos hc hW.2.1
  · simp only [Matrix.smul_apply, smul_eq_mul]
    have hD : 0 < W 0 0 * W 1 1 - W 0 1 * W 1 0 := hW.2.2
    have hsplit : c * W 0 0 * (c * W 1 1) - c * W 0 1 * (c * W 1 0)
        = c ^ 2 * (W 0 0 * W 1 1 - W 0 1 * W 1 0) := by ring
    rw [hsplit]
    exact mul_pos (pow_pos hc 2) hD

/-- Eq. (6) and the discussion after Eq. (60): the condition
`C^R_theta[W] < (C^Z_theta[W] + C^S_theta[W]) / 2` together with
`C^S_theta[W] <= C^Z_theta[W]` makes the denominator `C^Z_theta[W] - C^R_theta[W]` of
`S_theta[W]` strictly positive, so `S_theta[W]` is well defined there. -/
public theorem S_denom_pos {cs cr cz : ℝ} (hcs : cs ≤ cz) (h : cr < (cz + cs) / 2) :
    0 < cz - cr := by
  linarith

/-- Eq. (6): `S_theta[W]` is nonnegative whenever its denominator is positive. -/
public theorem S_nonneg {cs cr cz : ℝ} (h : cr < cz) : 0 ≤ S cs cr cz := by
  have hd : 0 < cz - cr := by linarith
  unfold S
  exact div_nonneg (sq_nonneg _) hd.le

/-- Eqs. (5)-(6): at `C^R_theta[W] = (C^Z_theta[W] + C^S_theta[W]) / 2` the correction
`S_theta[W]` vanishes, so the two branches of the Holevo bound agree at the switch
point and the formula depends smoothly on the weight matrix. -/
public theorem S_eq_zero_of_midpoint {cs cr cz : ℝ} (h : 2 * cr = cz + cs) :
    S cs cr cz = 0 := by
  have h1 : (cz + cs) / 2 - cr = 0 := by linarith
  unfold S
  rw [h1]
  ring

/-- Theorem I.1, Eq. (5), first branch: if
`C^R_theta[W] >= (C^Z_theta[W] + C^S_theta[W]) / 2` then the Holevo bound equals the
RLD Cramer-Rao bound. -/
public theorem CH_eq_CR {cs cr cz : ℝ} (h : cr ≥ (cz + cs) / 2) : CH cs cr cz = cr := by
  simp [CH, h]

/-- Theorem I.1, Eq. (5), second branch: if
`C^R_theta[W] < (C^Z_theta[W] + C^S_theta[W]) / 2` then the Holevo bound is
`C^R_theta[W] + S_theta[W]`. -/
public theorem CH_eq_CR_add_S {cs cr cz : ℝ} (h : cr < (cz + cs) / 2) :
    CH cs cr cz = cr + S cs cr cz := by
  have h' : ¬ cr ≥ (cz + cs) / 2 := not_le.mpr h
  simp [CH, h']

/-- Lemma II.2 (second inequality), derived from the explicit formula (5)-(6):
`C^H_theta[W] >= C^R_theta[W]`, i.e. the Holevo bound dominates the RLD Cramer-Rao
bound, whenever `C^S_theta[W] <= C^Z_theta[W]`. -/
public theorem CR_le_CH {cs cr cz : ℝ} (hcs : cs ≤ cz) : cr ≤ CH cs cr cz := by
  by_cases h : cr ≥ (cz + cs) / 2
  · rw [CH_eq_CR h]
  · have hlt : cr < (cz + cs) / 2 := not_le.mp h
    rw [CH_eq_CR_add_S hlt]
    have hd : 0 < cz - cr := S_denom_pos hcs hlt
    have hS : 0 ≤ S cs cr cz := by
      unfold S
      exact div_nonneg (sq_nonneg _) hd.le
    linarith

/-- Lemma II.2 (first inequality), first branch: if `C^S_theta[W] <= C^R_theta[W]` and
`C^R_theta[W] >= (C^Z_theta[W] + C^S_theta[W]) / 2`, then `C^H_theta[W] >=
C^S_theta[W]`. -/
public theorem CS_le_CH_of_ge {cs cr cz : ℝ} (hcs : cs ≤ cr) (h : cr ≥ (cz + cs) / 2) :
    cs ≤ CH cs cr cz := by
  rw [CH_eq_CR h]
  exact hcs

/-- Eqs. (5)-(6): in the second branch the Holevo bound takes the closed form
`C^S_theta[W] + (C^Z_theta[W] - C^S_theta[W]) ^ 2 / (4 * (C^Z_theta[W] -
C^R_theta[W]))`. -/
public theorem CH_eq_CS_add {cs cr cz : ℝ} (h : cr < (cz + cs) / 2) (hcz : cr < cz) :
    CH cs cr cz = cs + (cz - cs) ^ 2 / (4 * (cz - cr)) := by
  rw [CH_eq_CR_add_S h]
  have hd : cz - cr ≠ 0 := by linarith
  have h4 : 4 * (cz - cr) ≠ 0 := by
    have h4' : (4 : ℝ) ≠ 0 := by norm_num
    exact mul_ne_zero h4' hd
  unfold S
  field_simp
  ring

/-- Lemma II.2 (first inequality), second branch: when
`C^R_theta[W] < (C^Z_theta[W] + C^S_theta[W]) / 2` and `C^S_theta[W] <= C^Z_theta[W]`,
the Holevo bound dominates the SLD Cramer-Rao bound. -/
public theorem CS_le_CH {cs cr cz : ℝ} (h : cr < (cz + cs) / 2) (hcs : cs ≤ cz) :
    cs ≤ CH cs cr cz := by
  have hcz : cr < cz := sub_pos.mp (S_denom_pos hcs h)
  rw [CH_eq_CS_add h hcz]
  have h4 : 0 < 4 * (cz - cr) := by linarith
  have hq : 0 ≤ (cz - cs) ^ 2 / (4 * (cz - cr)) := div_nonneg (sq_nonneg _) h4.le
  linarith

/-- Theorem I.1 and the abstract of the paper: the Holevo bound coincides with the RLD
Cramer-Rao bound if and only if `C^R_theta[W] >= (C^Z_theta[W] + C^S_theta[W]) / 2`
(under `C^S_theta[W] <= C^Z_theta[W]`, which makes the correction `S_theta[W]` well
defined outside the first branch). -/
public theorem CH_eq_CR_iff {cs cr cz : ℝ} (hcs : cs ≤ cz) :
    CH cs cr cz = cr ↔ cr ≥ (cz + cs) / 2 := by
  constructor
  · intro hEq
    by_contra hcon
    have hlt : cr < (cz + cs) / 2 := not_le.mp hcon
    have hd : 0 < cz - cr := S_denom_pos hcs hlt
    have hm : 0 < (cz + cs) / 2 - cr := by linarith
    have hS : 0 < S cs cr cz := by
      unfold S
      exact div_pos (pow_pos hm 2) hd
    rw [CH_eq_CR_add_S hlt] at hEq
    linarith
  · intro h
    exact CH_eq_CR h

end

end QatlibQuantumMeasurement.Papers.HolevoQubit15
