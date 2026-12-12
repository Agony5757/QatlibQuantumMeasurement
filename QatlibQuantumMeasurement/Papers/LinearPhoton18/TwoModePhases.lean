module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Tactic.Ring

/-! # The two-mode phase matrix of arXiv:1806.02436v1, Appendices B.3 and C.1. -/

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.LinearPhoton18

open scoped Matrix

/-- The `2N+1` indices parameterize the frequencies `−N, …, N`. -/
abbrev Band (N : ℕ) := Fin (2 * N + 1)

/-- The actual centered phase matrix of Appendix C, allowing a columnwise polar response. -/
noncomputable def phaseMatrix {N R : ℕ} (nodes : Fin R → ℂ) (response : Band N → ℂ) :
    Matrix (Fin R) (Band N) ℂ :=
  fun i j => nodes i ^ ((j.val : ℤ) - (N : ℤ)) * response j

/-- Appendix B.3's source grid of unit-circle phases. -/
noncomputable def sourceNodes (N : ℕ) (i : Band N) : ℂ :=
  (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / ((2 * N + 1 : ℕ) : ℂ))) ^ i.val

/-- The phase nodes are `exp(i φⱼ)` at the actual angles of Eq. (B28). -/
theorem sourceNodes_eq_exp (N : ℕ) (i : Band N) :
    sourceNodes N i = Complex.exp
      (((2 * Real.pi * (i.val : ℝ) / (2 * (N : ℝ) + 1) : ℝ) : ℂ) * Complex.I) := by
  unfold sourceNodes
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- A single phase readout per configuration needs at least `2N+1` settings to
identify the independent centered coefficients of the Appendix C two-mode model. -/
theorem phase_row_bound {N R : ℕ} (nodes : Fin R → ℂ) (response : Band N → ℂ)
    (h : Function.Injective (phaseMatrix nodes response).mulVecLin) : 2 * N + 1 ≤ R := by
  simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using
    LinearMap.finrank_le_finrank_of_injective h

/-- For two occupied modes and positive photon number, the row-count inequality of
Eq. (5) for one configuration is met exactly when at least four output modes are available. -/
theorem ancillary_row_count_iff {N P : ℕ} (hN : 0 < N) (hP : 2 ≤ P) :
    2 * N + 1 ≤ (N + P - 2).choose N ↔ 4 ≤ P := by
  constructor
  · intro h
    by_contra! hlt
    have hcases : P = 2 ∨ P = 3 := by omega
    rcases hcases with rfl | rfl
    · rw [show N + 2 - 2 = N by omega, Nat.choose_self] at h
      omega
    · rw [show N + 3 - 2 = N + 1 by omega, Nat.choose_succ_self_right] at h
      omega
  · intro h4
    cases N with
    | zero => omega
    | succ n =>
      have hbase : 2 * n.succ + 1 ≤ (n + 3).choose n.succ := by
        change 2 * n.succ + 1 ≤ (n + 2).succ.choose n.succ
        rw [Nat.choose_succ_succ, Nat.choose_succ_self_right]
        have hr := Nat.choose_le_choose n (show n + 1 ≤ n + 2 by omega)
        rw [Nat.choose_succ_self_right] at hr
        omega
      exact hbase.trans (Nat.choose_le_choose _ (by omega))

private theorem sourceNodes_injective (N : ℕ) : Function.Injective (sourceNodes N) := by
  let K := 2 * N + 1
  have hroot : IsPrimitiveRoot (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (K : ℂ))) K := by
    have hK : K ≠ 0 := by dsimp [K]; omega
    simpa only [Nat.cast_one, one_div, div_eq_mul_inv, one_mul] using
      Complex.isPrimitiveRoot_exp_of_coprime 1 K hK (Nat.coprime_one_left K)
  intro i j hij
  exact Fin.ext (hroot.pow_inj i.isLt j.isLt hij)

private theorem sourceNodes_ne_zero (N : ℕ) (i : Band N) : sourceNodes N i ≠ 0 :=
  pow_ne_zero _ (Complex.exp_ne_zero _)

/-- The Eq. (B28) phase grid gives full column rank for each collection of nonzero
angular column responses. This proves the finite inversion step at a fixed admissible tilt. -/
theorem phaseMatrix_det_ne_zero (N : ℕ) (response : Band N → ℂ)
    (hresponse : ∀ i, response i ≠ 0) : (phaseMatrix (sourceNodes N) response).det ≠ 0 := by
  have hV : (Matrix.vandermonde (sourceNodes N)).det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr (sourceNodes_injective N)
  have hfactor : phaseMatrix (sourceNodes N) response =
      Matrix.diagonal (fun i => ((sourceNodes N i) ^ N)⁻¹) *
        Matrix.vandermonde (sourceNodes N) * Matrix.diagonal response := by
    ext i j
    simp only [phaseMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.vandermonde_apply,
      zpow_sub₀ (sourceNodes_ne_zero N i), zpow_natCast, div_eq_mul_inv]
    ring
  rw [hfactor, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
  exact mul_ne_zero (mul_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (pow_ne_zero N (sourceNodes_ne_zero N i)))
    hV) (Finset.prod_ne_zero_iff.mpr fun i _ => hresponse i)

/-- Applying the inverse of the actual phase matrix recovers every centered coefficient. -/
theorem reconstruct_phase_coefficients (N : ℕ) (response coeff : Band N → ℂ)
    (hresponse : ∀ i, response i ≠ 0) :
    let A := phaseMatrix (sourceNodes N) response
    A⁻¹ *ᵥ (A *ᵥ coeff) = coeff := by
  let A := phaseMatrix (sourceNodes N) response
  have hA : IsUnit A.det := isUnit_iff_ne_zero.mpr (phaseMatrix_det_ne_zero N response hresponse)
  change A⁻¹ *ᵥ (A *ᵥ coeff) = coeff
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hA, Matrix.one_mulVec]

end QatlibQuantumMeasurement.Papers.LinearPhoton18
