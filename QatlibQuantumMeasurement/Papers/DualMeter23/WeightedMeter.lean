module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Weighted Postselection Meter Extraction of Off-Diagonal Density-Matrix Entries

Exact finite-dimensional algebraic formalization of the resource-efficient direct
characterization protocol in

  L. Xu, M. Zhou, R. Tao, Z. Zhong, B. Wang, Z. Cao, H. Xia, Q. Wang, H. Zhan,
  A. Zhang, S. Yu, N. Xu, Y. Dong, C. Ren, and L. Zhang,
  *Resource-efficient Direct Characterization of General Density Matrix*,
  arXiv:2303.06903v1, PDF p. 2, Theoretical framework, Eqs. (1)–(3).

For distinct computational basis indices `a ≠ a'` of a `d`-dimensional system, we construct
the ordinary observable `O_{a,a'} = |a⟩⟨a| - |a'⟩⟨a'|`, the subspace Hadamard `H_{a,a'}`,
the efficient observable `C_{a,a'} = H_{a,a'} O_{a,a'} H_{a,a'} = |a⟩⟨a'| + |a'⟩⟨a|`, and
the coupling unitary `U = exp(-i g C_{a,a'} ⊗ σ_y)`. Retaining the unnormalized
postselected meter states `ρ_{m,a'} = Tr_s[(π_{a'} ⊗ I) U (ρ ⊗ |0⟩⟨0|) U†]` and `ρ_{m,a}`,
we prove the branch identities `Tr(σ_+ ρ_{m,a'}) = sin(2g) ρ_{a,a'}` and
`Tr(σ_- ρ_{m,a}) = sin(2g) ρ_{a,a'}` without division, derive Eq. (1) when `sin(2g) ≠ 0`,
verify conjugate symmetry under index swap and non-invertibility at `g = 0`, and establish
the `N`-qudit product generalization of Eqs. (2)–(3).
-/

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.DualMeter23

open Matrix
open scoped Kronecker

/-! ## Meter Pauli operators and initial meter projector -/

/-- Meter Pauli `σ_x` matrix. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- Meter Pauli `σ_y` matrix. -/
def pauliY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]

/-- Meter Pauli `σ_z` matrix. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- Meter ladder observable `σ_+ = σ_x + i σ_y` paired with the `a'` postselection branch. -/
def sigmaPlus : Matrix (Fin 2) (Fin 2) ℂ := pauliX + Complex.I • pauliY

/-- Meter ladder observable `σ_- = σ_x - i σ_y` paired with the `a` postselection branch. -/
def sigmaMinus : Matrix (Fin 2) (Fin 2) ℂ := pauliX - Complex.I • pauliY

/-- Initial meter state `|0⟩⟨0|` on `ℂ^2`. -/
def meterZero : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]

/-! ## System observables, Hadamard conjugation, and coupling unitary -/

/-- Matrix unit `|u⟩⟨v|` on `ℂ^d`. -/
def unitMat {d : ℕ} (u v : Fin d) : Matrix (Fin d) (Fin d) ℂ :=
  fun i j => if i = u ∧ j = v then 1 else 0

/-- Basis projector `π_a = |a⟩⟨a|` on `ℂ^d`. -/
def basisProj {d : ℕ} (a : Fin d) : Matrix (Fin d) (Fin d) ℂ :=
  unitMat a a

/-- Ordinary system observable `O_{a,a'} = |a⟩⟨a| - |a'⟩⟨a'|` on `ℂ^d` (PDF p. 2). -/
def ordinaryObs {d : ℕ} (a a' : Fin d) : Matrix (Fin d) (Fin d) ℂ :=
  basisProj a - basisProj a'

/-- Efficient observable `C_{a,a'} = |a⟩⟨a'| + |a'⟩⟨a|` on `ℂ^d` (PDF p. 2). -/
def efficientObs {d : ℕ} (a a' : Fin d) : Matrix (Fin d) (Fin d) ℂ :=
  unitMat a a' + unitMat a' a

/-- Two-dimensional subspace projector `P_{a,a'} = |a⟩⟨a| + |a'⟩⟨a'|`. -/
def pairProj {d : ℕ} (a a' : Fin d) : Matrix (Fin d) (Fin d) ℂ :=
  basisProj a + basisProj a'

/-- Subspace Hadamard gate `H_{a,a'}` acting as the `2 × 2` Hadamard on `span{|a⟩, |a'⟩}` and
the identity on all orthogonal basis vectors (PDF p. 2). -/
noncomputable def subspaceHadamard {d : ℕ} (a a' : Fin d) : Matrix (Fin d) (Fin d) ℂ :=
  ((1 : Matrix (Fin d) (Fin d) ℂ) - pairProj a a') +
    (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) •
      (unitMat a a + unitMat a a' + unitMat a' a - unitMat a' a')

/-- Closed-form coupling unitary
`U = (I - P_{a,a'}) ⊗ I + cos(g) P_{a,a'} ⊗ I - i sin(g) C_{a,a'} ⊗ σ_y`. -/
noncomputable def couplingUnitary {d : ℕ} (a a' : Fin d) (g : ℝ) :
    Matrix (Fin d × Fin 2) (Fin d × Fin 2) ℂ :=
  ((1 : Matrix (Fin d) (Fin d) ℂ) - pairProj a a') ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) +
    (Real.cos g : ℂ) • (pairProj a a' ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) -
    (Complex.I * (Real.sin g : ℂ)) • (efficientObs a a' ⊗ₖ pauliY)

/-- Partial trace over the system `ℂ^d`, leaving an unnormalized `2 × 2` meter operator. -/
def partialTraceSystem {d : ℕ} (M : Matrix (Fin d × Fin 2) (Fin d × Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  fun r s => ∑ x : Fin d, M (x, r) (x, s)

/-- Joint system-meter state `ρ_jt = U (ρ ⊗ |0⟩⟨0|) U†` after coupling (PDF p. 2). -/
noncomputable def jointState {d : ℕ} (a a' : Fin d) (g : ℝ)
    (ρ : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d × Fin 2) (Fin d × Fin 2) ℂ :=
  couplingUnitary a a' g * (ρ ⊗ₖ meterZero) * (couplingUnitary a a' g)ᴴ

/-- Unnormalized postselected meter state `ρ_{m,b} = Tr_s[(π_b ⊗ I_m) ρ_jt]` retaining
the joint postselection probability weight `Tr(ρ_{m,b})` (PDF p. 2). -/
noncomputable def postselectedMeter {d : ℕ} (a a' b : Fin d) (g : ℝ)
    (ρ : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  partialTraceSystem ((basisProj b ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * jointState a a' g ρ)

private theorem inv_sqrt_two_sq :
    (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2 = (2 : ℂ)⁻¹ := by
  rw [inv_pow]
  congr 1
  have h : (Real.sqrt 2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  exact_mod_cast h

private theorem inv_sqrt_two_sq_mul_two :
    (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2 * 2 = 1 := by
  rw [inv_sqrt_two_sq]
  norm_num

private theorem unitMat_conjTranspose {d : ℕ} (u v : Fin d) :
    (unitMat u v)ᴴ = unitMat v u := by
  ext i j
  simp [unitMat, Matrix.conjTranspose_apply, and_comm]

private theorem unitMat_mul {d : ℕ} (u v w z : Fin d) :
    unitMat u v * unitMat w z = if v = w then unitMat u z else 0 := by
  ext i j
  by_cases hvw : v = w
  · subst hvw
    simp only [Matrix.mul_apply, ↓reduceIte]
    rw [Finset.sum_eq_single v]
    · by_cases hiu : i = u <;> by_cases hjz : j = z <;> simp [unitMat, hiu, hjz]
    · intro k _ hkv
      simp [unitMat, hkv]
    · intro hv; exact (hv (Finset.mem_univ v)).elim
  · simp only [Matrix.mul_apply, hvw, ↓reduceIte, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hkv : k = v
    · subst hkv; simp [unitMat, hvw]
    · simp [unitMat, hkv]

/-- Operator product decomposition `M_{a',a} = π_{a'} C_{a,a'} = |a'⟩⟨a|` (PDF p. 2). -/
theorem operator_decomp {d : ℕ} {a a' : Fin d} (h : a ≠ a') :
    basisProj a' * efficientObs a a' = unitMat a' a := by
  simp [basisProj, efficientObs, Matrix.mul_add, unitMat_mul, h.symm]

/-- Conjugate operator product decomposition `M_{a,a'} = π_a C_{a,a'} = |a⟩⟨a'|` (PDF p. 2). -/
theorem operator_decomp_conj {d : ℕ} {a a' : Fin d} (h : a ≠ a') :
    basisProj a * efficientObs a a' = unitMat a a' := by
  simp [basisProj, efficientObs, Matrix.mul_add, unitMat_mul, h]

/-- The subspace Hadamard gate `H_{a,a'}` is Hermitian. -/
theorem subspaceHadamard_hermitian {d : ℕ} (a a' : Fin d) :
    (subspaceHadamard a a')ᴴ = subspaceHadamard a a' := by
  simp only [subspaceHadamard, pairProj, basisProj, Matrix.conjTranspose_add,
    Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
    unitMat_conjTranspose]
  have hstar : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) := by
    simp
  rw [hstar]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- The subspace Hadamard gate is involutive (`H_{a,a'} H_{a,a'} = I`) for `a ≠ a'`. -/
theorem subspaceHadamard_mul_self {d : ℕ} {a a' : Fin d} (h : a ≠ a') :
    subspaceHadamard a a' * subspaceHadamard a a' = 1 := by
  simp only [subspaceHadamard, pairProj, basisProj]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    unitMat_mul, h, h.symm, ↓reduceIte]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
    smul_eq_mul]
  linear_combination (unitMat a a i j + unitMat a' a' i j) * inv_sqrt_two_sq_mul_two

/-- Hadamard conjugation transforms the ordinary observable into the efficient observable:
`H_{a,a'} O_{a,a'} H_{a,a'} = C_{a,a'}` for `a ≠ a'` (PDF p. 2). -/
theorem hadamard_conj_ordinaryObs {d : ℕ} {a a' : Fin d} (h : a ≠ a') :
    subspaceHadamard a a' * ordinaryObs a a' * subspaceHadamard a a' = efficientObs a a' := by
  simp only [subspaceHadamard, ordinaryObs, efficientObs, pairProj, basisProj]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    Matrix.zero_mul, unitMat_mul, h, h.symm, ↓reduceIte]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
    smul_eq_mul]
  linear_combination (unitMat a a' i j + unitMat a' a i j) * inv_sqrt_two_sq_mul_two

private theorem pauliY_hermitian : pauliYᴴ = pauliY := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliY, Matrix.conjTranspose_apply]

private theorem pauliY_mul_self : pauliY * pauliY = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliY, Matrix.mul_apply, Fin.sum_univ_two]

/-- The coupling unitary satisfies `U† U = I` for `a ≠ a'`. -/
theorem couplingUnitary_conjTranspose_mul_self {d : ℕ} {a a' : Fin d} (h : a ≠ a') (g : ℝ) :
    (couplingUnitary a a' g)ᴴ * couplingUnitary a a' g = 1 := by
  have hP_herm : (pairProj a a')ᴴ = pairProj a a' := by
    simp [pairProj, basisProj, unitMat_conjTranspose]
  have hC_herm : (efficientObs a a')ᴴ = efficientObs a a' := by
    simp [efficientObs, unitMat_conjTranspose, add_comm]
  have hP_sq : pairProj a a' * pairProj a a' = pairProj a a' := by
    simp [pairProj, basisProj, Matrix.add_mul, Matrix.mul_add, unitMat_mul, h, h.symm]
  have hC_sq : efficientObs a a' * efficientObs a a' = pairProj a a' := by
    simp [efficientObs, pairProj, basisProj, Matrix.add_mul, Matrix.mul_add,
      unitMat_mul, h, h.symm, add_comm]
  have hPC : pairProj a a' * efficientObs a a' = efficientObs a a' := by
    simp [pairProj, efficientObs, basisProj, Matrix.add_mul, Matrix.mul_add,
      unitMat_mul, h, h.symm, add_comm]
  have hCP : efficientObs a a' * pairProj a a' = efficientObs a a' := by
    simp [pairProj, efficientObs, basisProj, Matrix.add_mul, Matrix.mul_add,
      unitMat_mul, h, h.symm, add_comm]
  have htrig : (Real.cos g : ℂ) ^ 2 + (Real.sin g : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq g
  have hU_herm : (couplingUnitary a a' g)ᴴ =
      ((1 : Matrix (Fin d) (Fin d) ℂ) - pairProj a a') ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (Real.cos g : ℂ) • (pairProj a a' ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) +
        (Complex.I * (Real.sin g : ℂ)) • (efficientObs a a' ⊗ₖ pauliY) := by
    simp only [couplingUnitary, Matrix.conjTranspose_sub, Matrix.conjTranspose_add,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      hP_herm, hC_herm, pauliY_hermitian, star_mul', Complex.star_def, Complex.conj_ofReal,
      Complex.conj_I]
    ext x y
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hU_herm, couplingUnitary]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one, hP_sq, hC_sq, hPC, hCP, pauliY_mul_self, sub_self,
    Matrix.zero_kronecker, smul_zero, add_zero, sub_zero]
  ext ⟨i, r⟩ ⟨j, s⟩
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.kronecker_apply,
    Matrix.one_apply, Matrix.zero_apply, Prod.mk.injEq, smul_eq_mul]
  have hprod : (if i = j then (1 : ℂ) else 0) * (if r = s then (1 : ℂ) else 0) =
      if i = j ∧ r = s then 1 else 0 := by
    by_cases hij : i = j <;> by_cases hrs : r = s <;> simp [hij, hrs]
  rw [← hprod]
  linear_combination
    (pairProj a a' i j * (if r = s then (1 : ℂ) else 0)) * htrig -
    ((Real.sin g : ℂ) ^ 2 * pairProj a a' i j * (if r = s then (1 : ℂ) else 0)) * Complex.I_sq

private noncomputable def pauliYBasis : Matrix (Fin 2) (Fin 2) ℂ :=
  (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) • !![1, 1; Complex.I, -Complex.I]

private theorem pauliYBasis_mul_conjTranspose : pauliYBasis * pauliYBasisᴴ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliYBasis, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  · linear_combination inv_sqrt_two_sq_mul_two
  · linear_combination -(2 * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 2)) * Complex.I_sq +
      inv_sqrt_two_sq_mul_two

private theorem pauliYBasis_conjTranspose_mul : pauliYBasisᴴ * pauliYBasis = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliYBasis, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  · linear_combination -(((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 2) * Complex.I_sq + inv_sqrt_two_sq_mul_two
  · linear_combination (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 2) * Complex.I_sq
  · linear_combination (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 2) * Complex.I_sq
  · linear_combination -(((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 2) * Complex.I_sq + inv_sqrt_two_sq_mul_two

private theorem pauliYBasis_conj_pauliZ : pauliYBasis * pauliZ * pauliYBasisᴴ = pauliY := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliYBasis, pauliZ, pauliY, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two]
  · linear_combination -Complex.I * inv_sqrt_two_sq_mul_two
  · linear_combination Complex.I * inv_sqrt_two_sq_mul_two

/-- Matrix-exponential identification of the coupling unitary:
`exp(-i g C_{a,a'} ⊗ σ_y) = couplingUnitary a a' g` for `a ≠ a'` (PDF p. 2). -/
theorem exp_coupling_eq_couplingUnitary {d : ℕ} {a a' : Fin d} (h : a ≠ a') (g : ℝ) :
    NormedSpace.exp (-(Complex.I * (g : ℂ)) • (efficientObs a a' ⊗ₖ pauliY)) =
      couplingUnitary a a' g := by
  let W : Matrix (Fin d × Fin 2) (Fin d × Fin 2) ℂ := subspaceHadamard a a' ⊗ₖ pauliYBasis
  have hW_mul : W * Wᴴ = 1 := by
    simp only [W, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      subspaceHadamard_hermitian, subspaceHadamard_mul_self h,
      pauliYBasis_mul_conjTranspose, Matrix.one_kronecker_one]
  have hW_mul' : Wᴴ * W = 1 := by
    simp only [W, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      subspaceHadamard_hermitian, subspaceHadamard_mul_self h,
      pauliYBasis_conjTranspose_mul, Matrix.one_kronecker_one]
  have hW_unit : IsUnit W :=
    ⟨⟨W, Wᴴ, hW_mul, hW_mul'⟩, rfl⟩
  have hW_inv : W⁻¹ = Wᴴ := Matrix.inv_eq_right_inv hW_mul
  let eig : Fin d × Fin 2 → ℂ := fun p =>
    (if p.1 = a then (1 : ℂ) else if p.1 = a' then -1 else 0) *
      (if p.2 = 0 then (1 : ℂ) else -1)
  have hdiag : ordinaryObs a a' ⊗ₖ pauliZ = Matrix.diagonal eig := by
    ext ⟨i, r⟩ ⟨j, s⟩
    simp only [Matrix.kronecker_apply, ordinaryObs, basisProj, unitMat, pauliZ,
      Matrix.diagonal_apply, eig, Prod.mk.injEq, Matrix.sub_apply]
    by_cases hij : i = j
    · subst hij
      fin_cases r <;> fin_cases s <;>
        by_cases hia : i = a <;> by_cases hia' : i = a' <;>
        simp [hia, hia', h, h.symm]
    · have hna : ¬(i = a ∧ j = a) := fun ⟨h1, h2⟩ => hij (h1.trans h2.symm)
      have hna' : ¬(i = a' ∧ j = a') := fun ⟨h1, h2⟩ => hij (h1.trans h2.symm)
      simp [hij, hna, hna']
  have hconj : W * (-(Complex.I * (g : ℂ)) • Matrix.diagonal eig) * W⁻¹ =
      -(Complex.I * (g : ℂ)) • (efficientObs a a' ⊗ₖ pauliY) := by
    rw [hW_inv, ← hdiag, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    simp only [W, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      subspaceHadamard_hermitian, hadamard_conj_ordinaryObs h, pauliYBasis_conj_pauliZ]
  rw [← hconj, Matrix.exp_conj W _ hW_unit, hW_inv]
  have hsmul_diag : -(Complex.I * (g : ℂ)) • Matrix.diagonal eig =
      Matrix.diagonal (fun p => -(Complex.I * (g : ℂ)) * eig p) := by
    ext p q
    by_cases hpq : p = q <;> simp [hpq]
  rw [hsmul_diag, Matrix.exp_diagonal]
  have hdecomp : Matrix.diagonal (NormedSpace.exp (fun p => -(Complex.I * (g : ℂ)) * eig p)) =
      ((1 : Matrix (Fin d) (Fin d) ℂ) - pairProj a a') ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (Real.cos g : ℂ) • (pairProj a a' ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) -
        (Complex.I * (Real.sin g : ℂ)) • (ordinaryObs a a' ⊗ₖ pauliZ) := by
    ext ⟨i, r⟩ ⟨j, s⟩
    have hexp_val : NormedSpace.exp (fun p => -(Complex.I * (g : ℂ)) * eig p) (i, r) =
        Complex.exp (-(Complex.I * (g : ℂ)) * eig (i, r)) := by
      rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]
    have heuler_pos : Complex.exp (-(Complex.I * (g : ℂ))) =
        Complex.cos (g : ℂ) - Complex.I * Complex.sin (g : ℂ) := by
      have hc := Complex.exp_mul_I (-(g : ℂ))
      rw [Complex.cos_neg, Complex.sin_neg] at hc
      calc
        Complex.exp (-(Complex.I * (g : ℂ))) = Complex.exp (-(g : ℂ) * Complex.I) := by
          congr 1; ring
        _ = Complex.cos (g : ℂ) - Complex.I * Complex.sin (g : ℂ) := by rw [hc]; ring
    have heuler_neg : Complex.exp (Complex.I * (g : ℂ)) =
        Complex.cos (g : ℂ) + Complex.I * Complex.sin (g : ℂ) := by
      have hc := Complex.exp_mul_I (g : ℂ)
      calc
        Complex.exp (Complex.I * (g : ℂ)) = Complex.exp ((g : ℂ) * Complex.I) := by
          congr 1; ring
        _ = Complex.cos (g : ℂ) + Complex.I * Complex.sin (g : ℂ) := by rw [hc]; ring
    simp only [Matrix.diagonal_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.kronecker_apply, Matrix.one_apply, pairProj, ordinaryObs, basisProj, unitMat,
      pauliZ, smul_eq_mul, Prod.mk.injEq]
    by_cases hij : i = j
    · subst hij
      by_cases hrs : r = s
      · subst hrs
        simp only [and_self, ↓reduceIte, hexp_val]
        fin_cases r <;> by_cases hia : i = a <;> by_cases hia' : i = a'
        · exact (h (hia.symm.trans hia')).elim
        · subst hia; simp [eig, h, heuler_pos]
        · subst hia'; simp [eig, h.symm, heuler_neg]
        · simp [eig, hia, hia']
        · exact (h (hia.symm.trans hia')).elim
        · subst hia; simp [eig, h, heuler_neg]
        · subst hia'; simp [eig, h.symm, heuler_pos]
        · simp [eig, hia, hia']
      · fin_cases r <;> fin_cases s <;> simp at hrs ⊢
    · have hna : ¬(i = a ∧ j = a) := fun ⟨h1, h2⟩ => hij (h1.trans h2.symm)
      have hna' : ¬(i = a' ∧ j = a') := fun ⟨h1, h2⟩ => hij (h1.trans h2.symm)
      simp [hij, hna, hna']
  rw [hdecomp]
  have hWH : subspaceHadamard a a' * pairProj a a' * subspaceHadamard a a' = pairProj a a' := by
    simp only [subspaceHadamard, pairProj, basisProj]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      Matrix.zero_mul, unitMat_mul, h, h.symm, ↓reduceIte]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul]
    linear_combination (unitMat a a i j + unitMat a' a' i j) * inv_sqrt_two_sq_mul_two
  have hW1 : subspaceHadamard a a' * ((1 : Matrix (Fin d) (Fin d) ℂ) - pairProj a a') *
      subspaceHadamard a a' = 1 - pairProj a a' := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, subspaceHadamard_mul_self h, hWH]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul]
  simp only [W, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    subspaceHadamard_hermitian, Matrix.mul_one,
    pauliYBasis_mul_conjTranspose, pauliYBasis_conj_pauliZ,
    hW1, hWH, hadamard_conj_ordinaryObs h, couplingUnitary]

/-! ## Postselected meter states and Eq. (1) -/

private theorem couplingUnitary_apply {d : ℕ} (a a' : Fin d) (g : ℝ)
    (i j : Fin d) (r s : Fin 2) :
    couplingUnitary a a' g (i, r) (j, s) =
      ((if i = j then (1 : ℂ) else 0) -
        ((if i = a ∧ j = a then 1 else 0) + (if i = a' ∧ j = a' then 1 else 0))) *
        (if r = s then 1 else 0) +
      (Real.cos g : ℂ) *
        (((if i = a ∧ j = a then 1 else 0) + (if i = a' ∧ j = a' then 1 else 0)) *
          (if r = s then 1 else 0)) -
      (Complex.I * (Real.sin g : ℂ)) *
        (((if i = a ∧ j = a' then 1 else 0) + (if i = a' ∧ j = a then 1 else 0)) *
          pauliY r s) := by
  simp [couplingUnitary, pairProj, efficientObs, basisProj, unitMat, Matrix.one_apply]

private theorem couplingUnitary_a'_col {d : ℕ} {a a' : Fin d} (h : a ≠ a') (g : ℝ)
    (r : Fin 2) (x : Fin d) :
    couplingUnitary a a' g (a', r) (x, 0) =
      if r = 0 then (if x = a' then (Real.cos g : ℂ) else 0)
      else (if x = a then (Real.sin g : ℂ) else 0) := by
  rw [couplingUnitary_apply]
  fin_cases r <;> by_cases hxa : x = a <;> by_cases hxa' : x = a'
  · exact (h (hxa.symm.trans hxa')).elim
  · subst hxa; simp [h, h.symm, pauliY]
  · subst hxa'; simp [h.symm, pauliY]
  · simp [hxa, hxa', Ne.symm hxa', h.symm, pauliY]
  · exact (h (hxa.symm.trans hxa')).elim
  · subst hxa
    simp only [h, h.symm, pauliY]
    change (0 - (0 + 0)) * 0 + (Real.cos g : ℂ) * ((0 + 0) * 0) -
        (Complex.I * (Real.sin g : ℂ)) * ((0 + 1) * Complex.I) = (Real.sin g : ℂ)
    linear_combination -(Real.sin g : ℂ) * Complex.I_sq
  · subst hxa'; simp [h.symm, pauliY]
  · simp [hxa, hxa', h.symm, pauliY]

/-- Explicit `2 × 2` matrix of the unnormalized `a'` postselection meter branch `ρ_{m,a'}`:
`[[cos²g ρ_{a',a'}, cos g sin g ρ_{a',a}], [sin g cos g ρ_{a,a'}, sin²g ρ_{a,a}]]`. -/
theorem postselectedMeter_a'_eq {d : ℕ} {a a' : Fin d} (h : a ≠ a') (g : ℝ)
    (ρ : Matrix (Fin d) (Fin d) ℂ) :
    postselectedMeter a a' a' g ρ =
      !![(Real.cos g : ℂ) ^ 2 * ρ a' a', (Real.cos g : ℂ) * (Real.sin g : ℂ) * ρ a' a;
         (Real.sin g : ℂ) * (Real.cos g : ℂ) * ρ a a', (Real.sin g : ℂ) ^ 2 * ρ a a] := by
  have hrow : ∀ (s : Fin 2) (y : Fin d),
      (couplingUnitary a a' g)ᴴ (y, 0) (a', s) =
        if s = 0 then (if y = a' then (Real.cos g : ℂ) else 0)
        else (if y = a then (Real.sin g : ℂ) else 0) := by
    intro s y
    rw [Matrix.conjTranspose_apply, couplingUnitary_a'_col h g s y]
    fin_cases s
    · change star (if (0 : Fin 2) = 0 then (if y = a' then (Real.cos g : ℂ) else 0)
        else (if y = a then (Real.sin g : ℂ) else 0)) =
        if (0 : Fin 2) = 0 then (if y = a' then (Real.cos g : ℂ) else 0)
        else (if y = a then (Real.sin g : ℂ) else 0)
      by_cases hya' : y = a'
      · simp only [↓reduceIte, hya', Complex.star_def, Complex.conj_ofReal]
      · simp [hya']
    · change star (if (1 : Fin 2) = 0 then (if y = a' then (Real.cos g : ℂ) else 0)
        else (if y = a then (Real.sin g : ℂ) else 0)) =
        if (1 : Fin 2) = 0 then (if y = a' then (Real.cos g : ℂ) else 0)
        else (if y = a then (Real.sin g : ℂ) else 0)
      by_cases hya : y = a
      · simp only [Fin.isValue, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte, hya,
          Complex.star_def, Complex.conj_ofReal]
      · simp [hya]
  have hpm : ∀ r s : Fin 2, postselectedMeter a a' a' g ρ r s =
      jointState a a' g ρ (a', r) (a', s) := by
    intro r s
    unfold postselectedMeter partialTraceSystem
    rw [Finset.sum_eq_single a']
    · rw [Matrix.mul_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single a']
      · rw [Finset.sum_eq_single r]
        · simp [basisProj, unitMat]
        · intro r' _ hr'
          simp [Ne.symm hr']
        · intro hr; exact (hr (Finset.mem_univ r)).elim
      · intro x _ hx
        refine Finset.sum_eq_zero fun r' _ => ?_
        simp [basisProj, unitMat, hx]
      · intro ha'; exact (ha' (Finset.mem_univ a')).elim
    · intro x _ hx
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun p _ => ?_
      simp [basisProj, unitMat, hx]
    · intro ha'; exact (ha' (Finset.mem_univ a')).elim
  ext r s
  rw [hpm r s]
  unfold jointState
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [Fin.sum_univ_two, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    Matrix.kronecker_apply, meterZero]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_zero, mul_one, add_zero, couplingUnitary_a'_col h, hrow]
  fin_cases r <;> fin_cases s <;>
    simp [Finset.sum_ite_eq', Finset.mem_univ, sq] <;> ring

/-- Explicit `2 × 2` matrix of the unnormalized `a` postselection meter branch `ρ_{m,a}`:
`[[cos²g ρ_{a,a}, cos g sin g ρ_{a,a'}], [sin g cos g ρ_{a',a}, sin²g ρ_{a',a'}]]`. -/
theorem postselectedMeter_a_eq {d : ℕ} {a a' : Fin d} (h : a ≠ a') (g : ℝ)
    (ρ : Matrix (Fin d) (Fin d) ℂ) :
    postselectedMeter a a' a g ρ =
      !![(Real.cos g : ℂ) ^ 2 * ρ a a, (Real.cos g : ℂ) * (Real.sin g : ℂ) * ρ a a';
         (Real.sin g : ℂ) * (Real.cos g : ℂ) * ρ a' a, (Real.sin g : ℂ) ^ 2 * ρ a' a'] := by
  have hsymm : couplingUnitary a a' g = couplingUnitary a' a g := by
    simp [couplingUnitary, pairProj, efficientObs, add_comm]
  have hpm : postselectedMeter a a' a g ρ = postselectedMeter a' a a g ρ := by
    simp [postselectedMeter, jointState, hsymm]
  rw [hpm]
  exact postselectedMeter_a'_eq h.symm g ρ

/-- Trace weight (postselection probability) of the `a'` branch retains the unnormalized
population combination `cos²g ρ_{a',a'} + sin²g ρ_{a,a}`. -/
theorem trace_postselectedMeter_a' {d : ℕ} {a a' : Fin d} (h : a ≠ a') (g : ℝ)
    (ρ : Matrix (Fin d) (Fin d) ℂ) :
    (postselectedMeter a a' a' g ρ).trace =
      (Real.cos g : ℂ) ^ 2 * ρ a' a' + (Real.sin g : ℂ) ^ 2 * ρ a a := by
  rw [postselectedMeter_a'_eq h g ρ]
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]

/-- Trace weight (postselection probability) of the `a` branch retains
`cos²g ρ_{a,a} + sin²g ρ_{a',a'}`. -/
theorem trace_postselectedMeter_a {d : ℕ} {a a' : Fin d} (h : a ≠ a') (g : ℝ)
    (ρ : Matrix (Fin d) (Fin d) ℂ) :
    (postselectedMeter a a' a g ρ).trace =
      (Real.cos g : ℂ) ^ 2 * ρ a a + (Real.sin g : ℂ) ^ 2 * ρ a' a' := by
  rw [postselectedMeter_a_eq h g ρ]
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]

/-- Division-free `a'` branch identity: `Tr(σ_+ ρ_{m,a'}) = sin(2g) ρ_{a,a'}` (PDF p. 2). -/
theorem trace_sigmaPlus_postselectedMeter_a' {d : ℕ} {a a' : Fin d} (h : a ≠ a') (g : ℝ)
    (ρ : Matrix (Fin d) (Fin d) ℂ) :
    (sigmaPlus * postselectedMeter a a' a' g ρ).trace =
      (Real.sin (2 * g) : ℂ) * ρ a a' := by
  rw [postselectedMeter_a'_eq h g ρ]
  have hsin2 : (Real.sin (2 * g) : ℂ) = 2 * (Real.sin g : ℂ) * (Real.cos g : ℂ) := by
    exact_mod_cast Real.sin_two_mul g
  rw [hsin2]
  simp [sigmaPlus, pauliX, pauliY, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Fin.sum_univ_two]
  ring

/-- Division-free `a` branch identity: `Tr(σ_- ρ_{m,a}) = sin(2g) ρ_{a,a'}` (PDF p. 2). -/
theorem trace_sigmaMinus_postselectedMeter_a {d : ℕ} {a a' : Fin d} (h : a ≠ a') (g : ℝ)
    (ρ : Matrix (Fin d) (Fin d) ℂ) :
    (sigmaMinus * postselectedMeter a a' a g ρ).trace =
      (Real.sin (2 * g) : ℂ) * ρ a a' := by
  rw [postselectedMeter_a_eq h g ρ]
  have hsin2 : (Real.sin (2 * g) : ℂ) = 2 * (Real.sin g : ℂ) * (Real.cos g : ℂ) := by
    exact_mod_cast Real.sin_two_mul g
  rw [hsin2]
  simp [sigmaMinus, pauliX, pauliY, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Fin.sum_univ_two]
  ring

/-- Combined division-free weighted postselection identity (PDF p. 2, Eq. (1) numerator):
`Tr(σ_+ ρ_{m,a'}) + Tr(σ_- ρ_{m,a}) = 2 sin(2g) ρ_{a,a'}`. -/
theorem weighted_postselection_sum {d : ℕ} {a a' : Fin d} (h : a ≠ a') (g : ℝ)
    (ρ : Matrix (Fin d) (Fin d) ℂ) :
    (sigmaPlus * postselectedMeter a a' a' g ρ).trace +
      (sigmaMinus * postselectedMeter a a' a g ρ).trace =
      2 * (Real.sin (2 * g) : ℂ) * ρ a a' := by
  rw [trace_sigmaPlus_postselectedMeter_a' h, trace_sigmaMinus_postselectedMeter_a h]
  ring

/-- Eq. (1) of arXiv:2303.06903v1: when `sin(2g) ≠ 0`, dividing the combined weighted
postselection trace by `2 sin(2g)` recovers the exact off-diagonal matrix element `ρ_{a,a'}`. -/
theorem offDiag_eq_div_two_sin {d : ℕ} {a a' : Fin d} (h : a ≠ a') {g : ℝ}
    (hg : Real.sin (2 * g) ≠ 0) (ρ : Matrix (Fin d) (Fin d) ℂ) :
    ρ a a' =
      ((sigmaPlus * postselectedMeter a a' a' g ρ).trace +
        (sigmaMinus * postselectedMeter a a' a g ρ).trace) /
      (2 * (Real.sin (2 * g) : ℂ)) := by
  rw [weighted_postselection_sum h g ρ]
  have hden : (2 : ℂ) * (Real.sin (2 * g) : ℂ) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hg)
  rw [mul_div_cancel_left₀ _ hden]

/-- For a Hermitian matrix `ρ† = ρ`, swapping the basis indices `a ↔ a'` yields the complex
conjugate of the combined weighted postselection sum. -/
theorem weighted_postselection_sum_swap_conj {d : ℕ} {a a' : Fin d} (h : a ≠ a') (g : ℝ)
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : ρᴴ = ρ) :
    (sigmaPlus * postselectedMeter a' a a g ρ).trace +
      (sigmaMinus * postselectedMeter a' a a' g ρ).trace =
      star ((sigmaPlus * postselectedMeter a a' a' g ρ).trace +
        (sigmaMinus * postselectedMeter a a' a g ρ).trace) := by
  rw [weighted_postselection_sum h.symm g ρ, weighted_postselection_sum h g ρ]
  have hstar : star (ρ a a') = ρ a' a := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hρ a') a
  rw [star_mul', star_mul', hstar, Complex.star_def, Complex.conj_ofReal, map_ofNat]

/-- Zero-coupling degeneracy: at `g = 0`, both weighted meter traces vanish identically for
every matrix `ρ`, so the inversion formula Eq. (1) cannot distinguish off-diagonal entries. -/
theorem weighted_postselection_zero_coupling {d : ℕ} {a a' : Fin d} (h : a ≠ a')
    (ρ : Matrix (Fin d) (Fin d) ℂ) :
    (sigmaPlus * postselectedMeter a a' a' 0 ρ).trace = 0 ∧
      (sigmaMinus * postselectedMeter a a' a 0 ρ).trace = 0 := by
  rw [trace_sigmaPlus_postselectedMeter_a' h 0 ρ, trace_sigmaMinus_postselectedMeter_a h 0 ρ]
  simp

/-! ## Multi-qudit generalization (PDF p. 2, Eqs. (2)–(3)) -/

/-- Product basis type for an `N`-qudit system with local dimensions `d : Fin N → ℕ`. -/
abbrev MultiIdx {N : ℕ} (d : Fin N → ℕ) := (i : Fin N) → Fin (d i)

/-- Subtype of qudit sites where `S` and `S'` differ (`a_j ≠ a'_j`), each requiring one
meter qubit in Eqs. (2)–(3). -/
abbrev ActiveSite {N : ℕ} {d : Fin N → ℕ} (S S' : MultiIdx d) := {i : Fin N // S i ≠ S' i}

/-- Collective coupling unitary `U^(N)` acting as `couplingUnitary (S i) (S' i) g` on each
active site `i` with its meter qubit and as the identity on inactive sites (Eq. (2)). -/
noncomputable def multiCouplingUnitary {N : ℕ} {d : Fin N → ℕ} (S S' : MultiIdx d) (g : ℝ) :
    Matrix (MultiIdx d × (ActiveSite S S' → Fin 2))
           (MultiIdx d × (ActiveSite S S' → Fin 2)) ℂ :=
  fun p q =>
    ∏ i : Fin N,
      if h : S i ≠ S' i then
        couplingUnitary (S i) (S' i) g (p.1 i, p.2 ⟨i, h⟩) (q.1 i, q.2 ⟨i, h⟩)
      else
        if p.1 i = q.1 i then 1 else 0

/-- Initial product meter projector `(|0⟩⟨0|)^{⊗ l}` on the active meter qubits (Eq. (2)). -/
def multiMeterZero {N : ℕ} {d : Fin N → ℕ} (S S' : MultiIdx d) :
    Matrix (ActiveSite S S' → Fin 2) (ActiveSite S S' → Fin 2) ℂ :=
  fun r s => ∏ j : ActiveSite S S', meterZero (r j) (s j)

/-- Tensor product of `σ_+` across all active meter qubits (Eq. (3)). -/
def multiSigmaPlus {N : ℕ} {d : Fin N → ℕ} (S S' : MultiIdx d) :
    Matrix (ActiveSite S S' → Fin 2) (ActiveSite S S' → Fin 2) ℂ :=
  fun r s => ∏ j : ActiveSite S S', sigmaPlus (r j) (s j)

/-- Tensor product of `σ_-` across all active meter qubits (Eq. (3)). -/
def multiSigmaMinus {N : ℕ} {d : Fin N → ℕ} (S S' : MultiIdx d) :
    Matrix (ActiveSite S S' → Fin 2) (ActiveSite S S' → Fin 2) ℂ :=
  fun r s => ∏ j : ActiveSite S S', sigmaMinus (r j) (s j)

/-- Unnormalized postselected collective meter state
`ρ_{m,B} = Tr_s[(Π_B ⊗ I^{⊗ l}) U^(N) (ρ^(N) ⊗ |0⟩⟨0|^{⊗ l}) U^(N)†]` (Eq. (2)). -/
noncomputable def multiPostselectedMeter {N : ℕ} {d : Fin N → ℕ} (S S' B : MultiIdx d) (g : ℝ)
    (ρ : Matrix (MultiIdx d) (MultiIdx d) ℂ) :
    Matrix (ActiveSite S S' → Fin 2) (ActiveSite S S' → Fin 2) ℂ :=
  let ρjt := multiCouplingUnitary S S' g * (ρ ⊗ₖ multiMeterZero S S') *
    (multiCouplingUnitary S S' g)ᴴ
  fun r s => ρjt (B, r) (B, s)

private theorem couplingUnitary_zero_one {d : ℕ} {a a' : Fin d} (h : a ≠ a') (g : ℝ) (x : Fin d) :
    couplingUnitary a a' g (a', 1) (x, 0) = if x = a then (Real.sin g : ℂ) else 0 := by
  simpa using couplingUnitary_a'_col h g 1 x

private theorem couplingUnitary_zero_zero {d : ℕ} {a a' : Fin d} (h : a ≠ a') (g : ℝ) (x : Fin d) :
    couplingUnitary a a' g (a', 0) (x, 0) = if x = a' then (Real.cos g : ℂ) else 0 := by
  simpa using couplingUnitary_a'_col h g 0 x

private theorem multiCouplingUnitary_S'_one {N : ℕ} {d : Fin N → ℕ} (S S' : MultiIdx d) (g : ℝ)
    (x : MultiIdx d) :
    multiCouplingUnitary S S' g (S', fun _ => 1) (x, fun _ => 0) =
      if x = S then (Real.sin g : ℂ) ^ Fintype.card (ActiveSite S S') else 0 := by
  unfold multiCouplingUnitary
  by_cases hxS : x = S
  · subst hxS
    simp only [↓reduceIte]
    have hterm : ∀ i : Fin N,
        (if h : x i ≠ S' i then
            couplingUnitary (x i) (S' i) g (S' i, 1) (x i, 0)
         else if S' i = x i then (1 : ℂ) else 0) =
        if x i ≠ S' i then (Real.sin g : ℂ) else 1 := by
      intro i
      split_ifs with hi hEq
      · rw [couplingUnitary_zero_one hi]; simp
      · rfl
      · exfalso; push Not at hi; exact hEq hi.symm
    rw [Finset.prod_congr rfl fun i _ => hterm i, Finset.prod_ite, Finset.prod_const,
      Finset.prod_const_one, mul_one]
    congr 1
    exact (Fintype.card_subtype _).symm
  · simp only [hxS, ↓reduceIte]
    have hex : ∃ i : Fin N, x i ≠ S i := by
      by_contra hall
      push Not at hall
      exact hxS (funext hall)
    obtain ⟨i, hi⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    split_ifs with hSS' hEq
    · rw [couplingUnitary_zero_one hSS']; simp [hi]
    · exfalso; push Not at hSS'; exact hi (hEq.symm.trans hSS'.symm)
    · rfl

private theorem multiCouplingUnitary_S'_zero {N : ℕ} {d : Fin N → ℕ} (S S' : MultiIdx d) (g : ℝ)
    (y : MultiIdx d) :
    multiCouplingUnitary S S' g (S', fun _ => 0) (y, fun _ => 0) =
      if y = S' then (Real.cos g : ℂ) ^ Fintype.card (ActiveSite S S') else 0 := by
  unfold multiCouplingUnitary
  by_cases hyS' : y = S'
  · subst hyS'
    simp only [↓reduceIte]
    have hterm : ∀ i : Fin N,
        (if h : S i ≠ y i then
            couplingUnitary (S i) (y i) g (y i, 0) (y i, 0)
         else (1 : ℂ)) =
        if S i ≠ y i then (Real.cos g : ℂ) else 1 := by
      intro i
      split_ifs with hi
      · rw [couplingUnitary_zero_zero hi]; simp
      · rfl
    rw [Finset.prod_congr rfl fun i _ => hterm i, Finset.prod_ite, Finset.prod_const,
      Finset.prod_const_one, mul_one]
    congr 1
    exact (Fintype.card_subtype _).symm
  · simp only [hyS', ↓reduceIte]
    have hex : ∃ i : Fin N, y i ≠ S' i := by
      by_contra hall
      push Not at hall
      exact hyS' (funext hall)
    obtain ⟨i, hi⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    split_ifs with hSS' hEq
    · rw [couplingUnitary_zero_zero hSS']; simp [hi]
    · exfalso; exact hi hEq.symm
    · rfl

private theorem multiMeterZero_eq {N : ℕ} {d : Fin N → ℕ} (S S' : MultiIdx d)
    (r s : ActiveSite S S' → Fin 2) :
    multiMeterZero S S' r s = if r = (fun _ => 0) ∧ s = (fun _ => 0) then 1 else 0 := by
  unfold multiMeterZero
  have hm0 : ∀ a b : Fin 2, meterZero a b = if a = 0 ∧ b = 0 then 1 else 0 := by
    intro a b; fin_cases a <;> fin_cases b <;> simp [meterZero]
  by_cases h : r = (fun _ => 0) ∧ s = (fun _ => 0)
  · rcases h with ⟨rfl, rfl⟩
    simp [hm0]
  · simp only [h, ↓reduceIte]
    have hex : ∃ j : ActiveSite S S', r j ≠ 0 ∨ s j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact h ⟨funext (fun j => (hall j).1), funext (fun j => (hall j).2)⟩
    obtain ⟨j, hj⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    rw [hm0]
    rcases hj with hr | hs
    · simp [hr]
    · simp [hs]

private theorem multiSigmaPlus_eq {N : ℕ} {d : Fin N → ℕ} (S S' : MultiIdx d)
    (r s : ActiveSite S S' → Fin 2) :
    multiSigmaPlus S S' r s =
      if r = (fun _ => 0) ∧ s = (fun _ => 1) then
        (2 : ℂ) ^ Fintype.card (ActiveSite S S')
      else 0 := by
  unfold multiSigmaPlus
  have hsp : ∀ a b : Fin 2, sigmaPlus a b = if a = 0 ∧ b = 1 then 2 else 0 := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [sigmaPlus, pauliX, pauliY]
    ring
  by_cases h : r = (fun _ => 0) ∧ s = (fun _ => 1)
  · rcases h with ⟨rfl, rfl⟩
    simp [hsp]
  · simp only [h, ↓reduceIte]
    have hex : ∃ j : ActiveSite S S', r j ≠ 0 ∨ s j ≠ 1 := by
      by_contra hall
      push Not at hall
      exact h ⟨funext (fun j => (hall j).1), funext (fun j => (hall j).2)⟩
    obtain ⟨j, hj⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    rw [hsp]
    rcases hj with hr | hs
    · simp [hr]
    · simp [hs]

private theorem multiSigmaMinus_eq {N : ℕ} {d : Fin N → ℕ} (S S' : MultiIdx d)
    (r s : ActiveSite S S' → Fin 2) :
    multiSigmaMinus S S' r s =
      if r = (fun _ => 1) ∧ s = (fun _ => 0) then
        (2 : ℂ) ^ Fintype.card (ActiveSite S S')
      else 0 := by
  unfold multiSigmaMinus
  have hsm : ∀ a b : Fin 2, sigmaMinus a b = if a = 1 ∧ b = 0 then 2 else 0 := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [sigmaMinus, pauliX, pauliY]
    ring
  by_cases h : r = (fun _ => 1) ∧ s = (fun _ => 0)
  · rcases h with ⟨rfl, rfl⟩
    simp [hsm]
  · simp only [h, ↓reduceIte]
    have hex : ∃ j : ActiveSite S S', r j ≠ 1 ∨ s j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact h ⟨funext (fun j => (hall j).1), funext (fun j => (hall j).2)⟩
    obtain ⟨j, hj⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    rw [hsm]
    rcases hj with hr | hs
    · simp [hr]
    · simp [hs]

private theorem multiPostselectedMeter_entry {N : ℕ} {d : Fin N → ℕ} (S S' B : MultiIdx d) (g : ℝ)
    (ρ : Matrix (MultiIdx d) (MultiIdx d) ℂ) (r s : ActiveSite S S' → Fin 2) :
    multiPostselectedMeter S S' B g ρ r s =
      ∑ y : MultiIdx d, (∑ x : MultiIdx d,
        multiCouplingUnitary S S' g (B, r) (x, fun _ => 0) * ρ x y) *
          star (multiCouplingUnitary S S' g (B, s) (y, fun _ => 0)) := by
  unfold multiPostselectedMeter
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single (fun _ => (0 : Fin 2))]
  · rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single (fun _ => (0 : Fin 2))]
    · simp [multiMeterZero_eq]
    · intro u _ hu
      simp [multiMeterZero_eq, hu]
    · intro h0; exact (h0 (Finset.mem_univ _)).elim
  · intro t _ ht
    rw [Matrix.mul_apply]
    have hzero : (∑ p : MultiIdx d × (ActiveSite S S' → Fin 2),
        multiCouplingUnitary S S' g (B, r) p * (ρ ⊗ₖ multiMeterZero S S') p (y, t)) = 0 := by
      refine Finset.sum_eq_zero fun p _ => ?_
      simp [multiMeterZero_eq, ht]
    rw [hzero, zero_mul]
  · intro h0; exact (h0 (Finset.mem_univ _)).elim

/-- Multi-qudit `S'` branch trace identity (PDF p. 2, Eq. (3) first term):
`Tr[(⊗_{a_j ≠ a'_j} σ_{+,j}) ρ_{m,S'}] = sin^l(2g) ρ_{S,S'}` where `l = #{j | a_j ≠ a'_j}`. -/
theorem multi_trace_sigmaPlus_S' {N : ℕ} {d : Fin N → ℕ} (S S' : MultiIdx d) (g : ℝ)
    (ρ : Matrix (MultiIdx d) (MultiIdx d) ℂ) :
    (multiSigmaPlus S S' * multiPostselectedMeter S S' S' g ρ).trace =
      (Real.sin (2 * g) : ℂ) ^ Fintype.card (ActiveSite S S') * ρ S S' := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, multiSigmaPlus_eq]
  rw [Finset.sum_eq_single (fun _ => (0 : Fin 2))]
  · rw [Finset.sum_eq_single (fun _ => (1 : Fin 2))]
    · simp only [↓reduceIte, true_and]
      rw [multiPostselectedMeter_entry]
      simp_rw [multiCouplingUnitary_S'_one, multiCouplingUnitary_S'_zero]
      rw [Finset.sum_eq_single S']
      · rw [Finset.sum_eq_single S]
        · simp only [↓reduceIte, star_pow, Complex.star_def, Complex.conj_ofReal]
          have hsin2 : (Real.sin (2 * g) : ℂ) = 2 * (Real.sin g : ℂ) * (Real.cos g : ℂ) := by
            exact_mod_cast Real.sin_two_mul g
          rw [hsin2, mul_pow, mul_pow]
          ring
        · intro x _ hx; simp [hx]
        · intro hS; exact (hS (Finset.mem_univ S)).elim
      · intro y _ hy; simp [hy]
      · intro hS'; exact (hS' (Finset.mem_univ S')).elim
    · intro s _ hs; simp [hs]
    · intro h1; exact (h1 (Finset.mem_univ _)).elim
  · intro r _ hr
    refine Finset.sum_eq_zero fun s _ => ?_
    simp [hr]
  · intro h0; exact (h0 (Finset.mem_univ _)).elim

/-- Multi-qudit `S` branch trace identity (PDF p. 2, Eq. (3) second term):
`Tr[(⊗_{a_j ≠ a'_j} σ_{-,j}) ρ_{m,S}] = sin^l(2g) ρ_{S,S'}` where `l = #{j | a_j ≠ a'_j}`. -/
theorem multi_trace_sigmaMinus_S {N : ℕ} {d : Fin N → ℕ} (S S' : MultiIdx d) (g : ℝ)
    (ρ : Matrix (MultiIdx d) (MultiIdx d) ℂ) :
    (multiSigmaMinus S S' * multiPostselectedMeter S S' S g ρ).trace =
      (Real.sin (2 * g) : ℂ) ^ Fintype.card (ActiveSite S S') * ρ S S' := by
  have hU_zero : ∀ x : MultiIdx d,
      multiCouplingUnitary S S' g (S, fun _ => 0) (x, fun _ => 0) =
        if x = S then (Real.cos g : ℂ) ^ Fintype.card (ActiveSite S S') else 0 := by
    intro x
    unfold multiCouplingUnitary
    by_cases hxS : x = S
    · subst hxS
      simp only [↓reduceIte]
      have hterm : ∀ i : Fin N,
          (if h : x i ≠ S' i then
              couplingUnitary (x i) (S' i) g (x i, 0) (x i, 0)
           else (1 : ℂ)) =
          if x i ≠ S' i then (Real.cos g : ℂ) else 1 := by
        intro i
        split_ifs with hi
        · have hsymm : couplingUnitary (x i) (S' i) g = couplingUnitary (S' i) (x i) g := by
            simp [couplingUnitary, pairProj, efficientObs, add_comm]
          rw [hsymm, couplingUnitary_zero_zero hi.symm]; simp
        · rfl
      rw [Finset.prod_congr rfl fun i _ => hterm i, Finset.prod_ite, Finset.prod_const,
        Finset.prod_const_one, mul_one]
      congr 1
      exact (Fintype.card_subtype _).symm
    · simp only [hxS, ↓reduceIte]
      have hex : ∃ i : Fin N, x i ≠ S i := by
        by_contra hall; push Not at hall; exact hxS (funext hall)
      obtain ⟨i, hi⟩ := hex
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      split_ifs with hSS' hEq
      · have hsymm : couplingUnitary (S i) (S' i) g = couplingUnitary (S' i) (S i) g := by
          simp [couplingUnitary, pairProj, efficientObs, add_comm]
        rw [hsymm, couplingUnitary_zero_zero hSS'.symm]; simp [hi]
      · exfalso; exact hi hEq.symm
      · rfl
  have hU_one : ∀ y : MultiIdx d,
      multiCouplingUnitary S S' g (S, fun _ => 1) (y, fun _ => 0) =
        if y = S' then (Real.sin g : ℂ) ^ Fintype.card (ActiveSite S S') else 0 := by
    intro y
    unfold multiCouplingUnitary
    by_cases hyS' : y = S'
    · subst hyS'
      simp only [↓reduceIte]
      have hterm : ∀ i : Fin N,
          (if h : S i ≠ y i then
              couplingUnitary (S i) (y i) g (S i, 1) (y i, 0)
           else if S i = y i then (1 : ℂ) else 0) =
          if S i ≠ y i then (Real.sin g : ℂ) else 1 := by
        intro i
        split_ifs with hi hEq
        · have hsymm : couplingUnitary (S i) (y i) g = couplingUnitary (y i) (S i) g := by
            simp [couplingUnitary, pairProj, efficientObs, add_comm]
          rw [hsymm, couplingUnitary_zero_one hi.symm]; simp
        · rfl
        · exfalso; push Not at hi; exact hEq hi
      rw [Finset.prod_congr rfl fun i _ => hterm i, Finset.prod_ite, Finset.prod_const,
        Finset.prod_const_one, mul_one]
      congr 1
      exact (Fintype.card_subtype _).symm
    · simp only [hyS', ↓reduceIte]
      have hex : ∃ i : Fin N, y i ≠ S' i := by
        by_contra hall; push Not at hall; exact hyS' (funext hall)
      obtain ⟨i, hi⟩ := hex
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      split_ifs with hSS' hEq
      · have hsymm : couplingUnitary (S i) (S' i) g = couplingUnitary (S' i) (S i) g := by
          simp [couplingUnitary, pairProj, efficientObs, add_comm]
        rw [hsymm, couplingUnitary_zero_one hSS'.symm]; simp [hi]
      · exfalso; push Not at hSS'; exact hi (hEq.symm.trans hSS')
      · rfl
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, multiSigmaMinus_eq]
  rw [Finset.sum_eq_single (fun _ => (1 : Fin 2))]
  · rw [Finset.sum_eq_single (fun _ => (0 : Fin 2))]
    · simp only [↓reduceIte, true_and]
      rw [multiPostselectedMeter_entry]
      simp_rw [hU_zero, hU_one]
      rw [Finset.sum_eq_single S']
      · rw [Finset.sum_eq_single S]
        · simp only [↓reduceIte, star_pow, Complex.star_def, Complex.conj_ofReal]
          have hsin2 : (Real.sin (2 * g) : ℂ) = 2 * (Real.sin g : ℂ) * (Real.cos g : ℂ) := by
            exact_mod_cast Real.sin_two_mul g
          rw [hsin2, mul_pow, mul_pow]
          ring
        · intro x _ hx; simp [hx]
        · intro hS; exact (hS (Finset.mem_univ S)).elim
      · intro y _ hy; simp [hy]
      · intro hS'; exact (hS' (Finset.mem_univ S')).elim
    · intro s _ hs; simp [hs]
    · intro h0; exact (h0 (Finset.mem_univ _)).elim
  · intro r _ hr
    refine Finset.sum_eq_zero fun s _ => ?_
    simp [hr]
  · intro h1; exact (h1 (Finset.mem_univ _)).elim

/-- Multi-qudit Eq. (3) of arXiv:2303.06903v1: when `sin(2g) ≠ 0`, dividing the sum of the
collective `σ_+` and `σ_-` weighted postselection traces by `2 sin^l(2g)` recovers `ρ_{S,S'}`. -/
theorem multi_offDiag_eq_div_two_sin_pow {N : ℕ} {d : Fin N → ℕ} (S S' : MultiIdx d) {g : ℝ}
    (hg : Real.sin (2 * g) ≠ 0) (ρ : Matrix (MultiIdx d) (MultiIdx d) ℂ) :
    ρ S S' =
      ((multiSigmaPlus S S' * multiPostselectedMeter S S' S' g ρ).trace +
        (multiSigmaMinus S S' * multiPostselectedMeter S S' S g ρ).trace) /
      (2 * (Real.sin (2 * g) : ℂ) ^ Fintype.card (ActiveSite S S')) := by
  rw [multi_trace_sigmaPlus_S', multi_trace_sigmaMinus_S]
  have hden : (2 : ℂ) * (Real.sin (2 * g) : ℂ) ^ Fintype.card (ActiveSite S S') ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hg))
  calc
    ρ S S' = (2 * (Real.sin (2 * g) : ℂ) ^ Fintype.card (ActiveSite S S') * ρ S S') /
        (2 * (Real.sin (2 * g) : ℂ) ^ Fintype.card (ActiveSite S S')) :=
      (mul_div_cancel_left₀ _ hden).symm
    _ = _ := by congr 1; ring

end QatlibQuantumMeasurement.Papers.DualMeter23
