module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Pi
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder Kronecker

namespace QatlibQuantumMeasurement.Papers.NussCher09

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

private noncomputable def diagonalStar : (I → ℂ) →⋆ₐ[ℝ] Matrix I I ℂ :=
  { Matrix.diagonalAlgHom ℝ with
    map_star' := fun a => by
      change Matrix.diagonal (fun i => star (a i)) = (Matrix.diagonal a)ᴴ
      exact (Matrix.diagonal_conjTranspose a).symm }

private def realDiagonal (a : I → ℝ) := Matrix.diagonal (fun i => (a i : ℂ))

private theorem continuous_diagonalStar :
    Continuous (diagonalStar : (I → ℂ) → Matrix I I ℂ) := by
  apply continuous_matrix
  intro i j
  change Continuous (fun a : I → ℂ => Matrix.diagonal a i j)
  by_cases hij : i = j
  · subst j
    simpa only [Matrix.diagonal_apply_eq] using (continuous_apply i : Continuous (fun a : I → ℂ => a i))
  · simpa only [Matrix.diagonal_apply_ne _ hij] using
      (continuous_const : Continuous (fun _ : I → ℂ => (0 : ℂ)))

private theorem cfc_realDiagonal (f : ℝ → ℝ) (hf : Continuous f) (a : I → ℝ) :
    cfc f (realDiagonal a) = realDiagonal (fun i => f (a i)) := by
  rcases isEmpty_or_nonempty I with hI | hI
  · exact Subsingleton.elim _ _
  have : ContinuousFunctionalCalculus ℂ (I → ℂ) IsStarNormal :=
    IsStarNormal.instContinuousFunctionalCalculus
  have : ContinuousFunctionalCalculus ℂ ℂ IsStarNormal :=
    IsStarNormal.instContinuousFunctionalCalculus
  have : ContinuousFunctionalCalculus ℝ (I → ℂ) IsSelfAdjoint :=
    IsSelfAdjoint.instContinuousFunctionalCalculus
  have : ContinuousFunctionalCalculus ℝ ℂ IsSelfAdjoint :=
    IsSelfAdjoint.instContinuousFunctionalCalculus
  let x : I → ℂ := fun i => a i
  have hself (i : I) : IsSelfAdjoint (x i) := by simp [x, isSelfAdjoint_iff]
  have hd : IsSelfAdjoint (diagonalStar x) := by
    change IsSelfAdjoint (Matrix.diagonal x)
    rw [isSelfAdjoint_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    exact (hself i).star_eq
  have hx : IsSelfAdjoint x := by exact funext fun i => (hself i).star_eq
  change cfc f (diagonalStar x) = diagonalStar (fun i => (f (a i) : ℂ))
  rw [← StarAlgHom.map_cfc diagonalStar f x hf.continuousOn continuous_diagonalStar hx hd,
    cfc_map_pi (S := ℝ) f x hf.continuousOn hx hself]
  congr 1
  funext i
  exact cfc_algebraMap (A := ℂ) (a i) f

private theorem rpow_conj_diagonal
    (V : Matrix.unitaryGroup I ℂ) (a : I → ℝ) (ha : ∀ i, 0 ≤ a i) (t : ℝ) (ht : 0 ≤ t) :
    (Unitary.conjStarAlgAut ℂ _ V (realDiagonal a)) ^ t =
      Unitary.conjStarAlgAut ℂ _ V (realDiagonal (fun i => a i ^ t)) := by
  let e := (Unitary.conjStarAlgAut ℂ _ V).restrictScalars ℝ
  have hd : (realDiagonal a).PosSemidef := by
    rw [realDiagonal, Matrix.posSemidef_diagonal_iff]
    intro i
    exact Complex.zero_le_real.mpr (ha i)
  have ha' : 0 ≤ Unitary.conjStarAlgAut ℂ _ V (realDiagonal a) := by
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Matrix.nonneg_iff_posSemidef]
    exact hd.mul_mul_conjTranspose_same _
  rw [CFC.rpow_eq_cfc_real ha']
  change cfc (fun x : ℝ => x ^ t) (e (realDiagonal a)) = e (realDiagonal (fun i => a i ^ t))
  have hc : Continuous e := by
    change Continuous (fun X : Matrix I I ℂ => (V : Matrix I I ℂ) * X * star (V : Matrix I I ℂ))
    exact (continuous_const.mul continuous_id).mul continuous_const
  rw [← StarAlgHomClass.map_cfc e (fun x : ℝ => x ^ t) (realDiagonal a)
    (Real.continuous_rpow_const ht).continuousOn hc hd.isHermitian.isSelfAdjoint
    ((Matrix.nonneg_iff_posSemidef.mp ha').isHermitian.isSelfAdjoint), cfc_realDiagonal _ (Real.continuous_rpow_const ht)]

/-- Nonnegative real powers of positive semidefinite matrices commute with their
Kronecker product. This includes exponent zero and singular matrices. -/
theorem kronecker_rpow (A : Matrix I I ℂ) (B : Matrix J J ℂ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) (t : ℝ) (ht : 0 ≤ t) :
    (A ⊗ₖ B) ^ t = (A ^ t) ⊗ₖ (B ^ t) := by
  let V := hA.isHermitian.eigenvectorUnitary
  let W := hB.isHermitian.eigenvectorUnitary
  let a := hA.isHermitian.eigenvalues
  let b := hB.isHermitian.eigenvalues
  let VW : Matrix.unitaryGroup (I × J) ℂ :=
    ⟨(V : Matrix I I ℂ) ⊗ₖ (W : Matrix J J ℂ), Matrix.kronecker_mem_unitary V.prop W.prop⟩
  have hconj (x : I → ℝ) (y : J → ℝ) :
      (Unitary.conjStarAlgAut ℂ _ V (realDiagonal x)) ⊗ₖ
        (Unitary.conjStarAlgAut ℂ _ W (realDiagonal y)) =
      Unitary.conjStarAlgAut ℂ _ VW (realDiagonal fun ij => x ij.1 * y ij.2) := by
    simp only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, realDiagonal]
    change ((↑V : Matrix I I ℂ) * Matrix.diagonal (fun i => (x i : ℂ)) * (↑V : Matrix I I ℂ)ᴴ) ⊗ₖ
      ((↑W : Matrix J J ℂ) * Matrix.diagonal (fun j => (y j : ℂ)) * (↑W : Matrix J J ℂ)ᴴ) =
      _ * _ * ((↑V : Matrix I I ℂ) ⊗ₖ (↑W : Matrix J J ℂ))ᴴ
    rw [Matrix.conjTranspose_kronecker, Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul,
      Matrix.diagonal_kronecker_diagonal]
    simp only [Complex.ofReal_mul]
    rfl
  have hsA : A = Unitary.conjStarAlgAut ℂ _ V (realDiagonal a) := hA.isHermitian.spectral_theorem
  have hsB : B = Unitary.conjStarAlgAut ℂ _ W (realDiagonal b) := hB.isHermitian.spectral_theorem
  rw [hsA, hsB, hconj,
    rpow_conj_diagonal VW _ (fun ij => mul_nonneg (hA.eigenvalues_nonneg ij.1)
      (hB.eigenvalues_nonneg ij.2)) t ht,
    rpow_conj_diagonal V a hA.eigenvalues_nonneg t ht,
    rpow_conj_diagonal W b hB.eigenvalues_nonneg t ht, hconj]
  congr 2 with ij
  exact Real.mul_rpow (hA.eigenvalues_nonneg ij.1) (hB.eigenvalues_nonneg ij.2)

/-- A recursively associated product index for (n) copies of a finite system. -/
abbrev CopyIndex (I : Type*) : ℕ → Type _
  | 0 => PUnit
  | n + 1 => I × CopyIndex I n

instance copyIndexFintype : (n : ℕ) → Fintype (CopyIndex I n)
  | 0 => inferInstanceAs (Fintype PUnit)
  | n + 1 => @instFintypeProd I (CopyIndex I n) _ (copyIndexFintype n)

instance copyIndexDecidableEq : (n : ℕ) → DecidableEq (CopyIndex I n)
  | 0 => inferInstanceAs (DecidableEq PUnit)
  | n + 1 => @instDecidableEqProd I (CopyIndex I n) _ (copyIndexDecidableEq n)

/-- The matrix Kronecker power on the recursively associated copy index. -/
def tensorCopies (A : Matrix I I ℂ) : (n : ℕ) → Matrix (CopyIndex I n) (CopyIndex I n) ℂ
  | 0 => 1
  | n + 1 => A ⊗ₖ tensorCopies A n

omit [DecidableEq I] in
/-- Tensor copies preserve positive semidefiniteness. -/
theorem tensorCopies_posSemidef (A : Matrix I I ℂ) (hA : A.PosSemidef) (n : ℕ) :
    (tensorCopies A n).PosSemidef := by
  induction n with
  | zero => exact Matrix.PosSemidef.one
  | succ n ih => exact hA.kronecker ih

/-- The trace moment of (n) copies is the (n)-th power of the one-copy
trace moment. This is the tensor-power identity used before taking a limit. -/
theorem trace_tensorCopies_rpow (A B : Matrix I I ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef)
    (s : ℝ) (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) (n : ℕ) :
    Matrix.trace ((tensorCopies A n) ^ (1 - s) * (tensorCopies B n) ^ s) =
      (Matrix.trace (A ^ (1 - s) * B ^ s)) ^ n := by
  induction n with
  | zero => simp [tensorCopies, CFC.one_rpow, Matrix.trace_one, CopyIndex]
  | succ n ih =>
      change Matrix.trace ((A ⊗ₖ tensorCopies A n) ^ (1 - s) * (B ⊗ₖ tensorCopies B n) ^ s) = _
      rw [kronecker_rpow _ _ hA (tensorCopies_posSemidef A hA n) _ (sub_nonneg.mpr hs₁),
        kronecker_rpow _ _ hB (tensorCopies_posSemidef B hB n) _ hs₀,
        ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, ih, pow_succ']

end QatlibQuantumMeasurement.Papers.NussCher09
