module

public import QatlibQuantumMeasurement.Papers.RehacekMin04.TetrahedralPOVM
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! # Double-tetrahedron tomography

The detector labels follow Eq. (3) of Durt, Ling, Lamas-Linares, and Kurtsiefer
(arXiv:0806.0272v1). Because Eq. (4) uses Weyl coefficients
`Tr(ρ σᵢⱼ)/2` and a further factor of one half, a local Wigner coefficient is
the trace against one quarter of the signed Pauli sum. With `c=(1−√3)/4`,
Eq. (10) has linear term `√3 c (Pᵃ+Pᵇ)` and constant `c²`. The construction
here fixes the same tetrahedral coordinate frame on both sides. -/

@[expose] public section

open scoped Kronecker

namespace QatlibQuantumMeasurement.Papers.Wigner2Qubit08

open QatlibQuantumMeasurement.Papers.RehacekMin04

/-- Relabel the verified tetrahedral effects into the paper's
order `(+,+,+), (−,−,+), (+,−,−), (−,+,−)`. -/
public def detectorLabel : Equiv.Perm (Fin 4) :=
  (Equiv.swap 2 3).trans (Equiv.swap 1 3)

/-- The local SIC effect in the published detector labels. -/
public noncomputable def detectorEffect (k : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  tetraPOVM (detectorLabel k)

/-- The signed Pauli coefficients of the corresponding Wigner phase point. -/
public def detectorSigns (k : Fin 4) : Vec3 :=
  match k with
  | ⟨0, _⟩ => (1, 1, 1)
  | ⟨1, _⟩ => (-1, -1, 1)
  | ⟨2, _⟩ => (1, -1, -1)
  | ⟨3, _⟩ => (-1, 1, -1)

/-- The trace operator for a single Wigner coefficient in Eq. (4). -/
public noncomputable def phasePoint (k : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 4 : ℂ) • blochOp (detectorSigns k)

/-- The single-qubit affine shift of Eq. (4) in the solving-for-Wigner direction. -/
public noncomputable def wignerOffset : ℂ :=
  (1 - (Real.sqrt 3 : ℂ)) / 4

/-- The local Wigner coefficient operator is the rescaled SIC effect plus the
scalar shift. The proof matches the Pauli coefficients of the four effects. -/
public theorem phasePoint_eq (k : Fin 4) :
    phasePoint k = (Real.sqrt 3 : ℂ) • detectorEffect k + wignerOffset • 1 := by
  have hs : (Real.sqrt 3 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)).ne'
  apply Matrix.ext
  intro i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    norm_num [phasePoint, detectorEffect, detectorSigns, detectorLabel, Equiv.swap_apply_def,
      tetraPOVM, tetraVec, blochOp, pauliX, pauliY, pauliZ, wignerOffset, Matrix.one_apply]
  all_goals field_simp
  all_goals ring

/-- The relabelled local effects resolve the identity. -/
public theorem detectorEffect_sum : ∑ k, detectorEffect k = 1 := by
  exact (Equiv.sum_comp detectorLabel tetraPOVM).trans tetraPOVM_complete

/-- The joint Born trace of the two labelled detector effects. -/
public noncomputable def jointBorn (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (k l : Fin 4) : ℂ :=
  (ρ * (detectorEffect k ⊗ₖ detectorEffect l)).trace

/-- Alice's marginal, obtained by summing over Bob's four outcomes. -/
public noncomputable def aliceMarginal (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (k : Fin 4) : ℂ :=
  ∑ l, jointBorn ρ k l

/-- Bob's marginal, obtained by summing over Alice's four outcomes. -/
public noncomputable def bobMarginal (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (l : Fin 4) : ℂ :=
  ∑ k, jointBorn ρ k l

private theorem aliceMarginal_trace (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (k : Fin 4) :
    aliceMarginal ρ k = (ρ * (detectorEffect k ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))).trace := by
  simp only [aliceMarginal, jointBorn, ← Matrix.trace_sum, ← Matrix.mul_sum]
  congr 2
  rw [← detectorEffect_sum]
  apply Matrix.ext
  intro i j
  simp [Matrix.sum_apply, Finset.mul_sum]

private theorem bobMarginal_trace (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (l : Fin 4) :
    bobMarginal ρ l = (ρ * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ detectorEffect l)).trace := by
  simp only [bobMarginal, jointBorn, ← Matrix.trace_sum, ← Matrix.mul_sum]
  congr 2
  rw [← detectorEffect_sum]
  apply Matrix.ext
  intro i j
  simp [Matrix.sum_apply, Finset.sum_mul]

/-- The double Wigner coefficient in the normalization of Eq. (10). -/
public noncomputable def doubleWigner (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (k l : Fin 4) : ℂ :=
  (ρ * (phasePoint k ⊗ₖ phasePoint l)).trace

private theorem sqrtThree_sq : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
  exact_mod_cast Real.sq_sqrt (show 0 ≤ (3 : ℝ) by norm_num)

/-- Equation (10): the exact affine relation for a trace-one bipartite
operator, with the marginals derived from the joint SIC data. -/
public theorem doubleWigner_eq10 (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hρ : ρ.trace = 1) (k l : Fin 4) :
    doubleWigner ρ k l = 3 * jointBorn ρ k l +
      (Real.sqrt 3 : ℂ) * wignerOffset * (aliceMarginal ρ k + bobMarginal ρ l) +
      wignerOffset ^ 2 := by
  have hjoint : (ρ * (detectorEffect k ⊗ₖ detectorEffect l)).trace = jointBorn ρ k l := rfl
  simp only [doubleWigner, phasePoint_eq, Matrix.add_kronecker, Matrix.kronecker_add,
    Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.one_kronecker_one, Matrix.mul_add,
    Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Matrix.mul_one,
    hjoint, ← aliceMarginal_trace, ← bobMarginal_trace, hρ]
  linear_combination (jointBorn ρ k l) * sqrtThree_sq

/-- Equation (11) is recovered from Eq. (10) when the local marginals
at the two indexed detectors both equal one quarter. -/
public theorem doubleWigner_eq11 (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hρ : ρ.trace = 1) (k l : Fin 4)
    (ha : aliceMarginal ρ k = 1 / 4) (hb : bobMarginal ρ l = 1 / 4) :
    doubleWigner ρ k l = 3 * jointBorn ρ k l - 1 / 8 := by
  rw [doubleWigner_eq10 ρ hρ, ha, hb, wignerOffset]
  linear_combination (-1 / 16 : ℂ) * sqrtThree_sq

end QatlibQuantumMeasurement.Papers.Wigner2Qubit08
