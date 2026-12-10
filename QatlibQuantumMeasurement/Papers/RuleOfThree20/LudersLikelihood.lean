module

public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import QatlibQuantumMeasurement.Papers.SeqTomog20.SequentialNormalize

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Unitary

namespace QatlibQuantumMeasurement.Papers.RuleOfThree20

open Qatlib.Concepts.AdaptiveCP.BranchTrace (Instrument)
open Qatlib.Foundations.PureStateMath (Operator IsDensityOperator)
open QatlibQuantumMeasurement.Papers.SeqTomog20 (repeatBranch)

variable {d : ℕ}

private theorem cfc_mul_real_smul (E X : Operator d) (hE : E.IsHermitian)
    (p : ℝ) (h : E * X = (p : ℂ) • X) (f : ℝ → ℝ) :
    cfc f E * X = (f p : ℂ) • X := by
  let U : Operator d := hE.eigenvectorUnitary
  let v : Fin d → ℝ := hE.eigenvalues
  have hU : U * Uᴴ = 1 := coe_mul_star_self hE.eigenvectorUnitary
  have hU' : Uᴴ * U = 1 := coe_star_mul_self hE.eigenvectorUnitary
  have hE' : E = U * Matrix.diagonal (fun i => (v i : ℂ)) * Uᴴ := by
    conv_lhs => rw [hE.spectral_theorem]
    simp only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
    rfl
  have hf : cfc f E = U * Matrix.diagonal (fun i => (f (v i) : ℂ)) * Uᴴ := by
    simp only [hE.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
    rfl
  let B : Operator d := Uᴴ * X
  have recover : U * B = X := by
    dsimp [B]
    rw [← mul_assoc, hU, one_mul]
  have hB : Matrix.diagonal (fun i => (v i : ℂ)) * B = (p : ℂ) • B := by
    have htmp := congrArg (fun Y : Operator d => Uᴴ * Y) h
    change Uᴴ * (E * X) = Uᴴ * ((p : ℂ) • X) at htmp
    rw [hE', Matrix.mul_smul, ← mul_assoc, ← mul_assoc, ← mul_assoc, hU', one_mul,
      mul_assoc] at htmp
    exact htmp
  have hBf : Matrix.diagonal (fun i => (f (v i) : ℂ)) * B = (f p : ℂ) • B := by
    ext i j
    have hcoord := congrArg (fun Y : Operator d => Y i j) hB
    simp only [Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul] at hcoord ⊢
    by_cases hi : v i = p
    · rw [hi]
    · have hn : (v i : ℂ) - (p : ℂ) ≠ 0 := by
        norm_cast
        exact sub_ne_zero.mpr hi
      have hz : ((v i : ℂ) - (p : ℂ)) * B i j = 0 := by rw [sub_mul, hcoord, sub_self]
      have hb : B i j = 0 := (mul_eq_zero.mp hz).resolve_left hn
      rw [hb, mul_zero, mul_zero]
  rw [hf, mul_assoc (U * _), mul_assoc]
  change U * (Matrix.diagonal (fun i => (f (v i) : ℂ)) * B) = _
  rw [hBf, Matrix.mul_smul, recover]

/-- If a positive effect acts by one real scalar on a Hermitian input, its
Lüders map acts on that input by the same scalar. -/
theorem luders_smul_of_effect_smul (E X : Operator d) (hE : E.PosSemidef)
    (hX : X.IsHermitian) (p : ℝ) (hp : 0 ≤ p) (h : E * X = (p : ℂ) • X) :
    CFC.sqrt E * X * CFC.sqrt E = (p : ℂ) • X := by
  have hn := Matrix.nonneg_iff_posSemidef.mpr hE
  have hleft : CFC.sqrt E * X = (Real.sqrt p : ℂ) • X := by
    rw [CFC.sqrt_eq_cfc, cfc_nnreal_eq_real _ E hn]
    simpa only [Real.coe_sqrt, Real.coe_toNNReal', max_eq_left hp] using
      cfc_mul_real_smul E X hE.isHermitian p h (fun x => (NNReal.sqrt x.toNNReal : ℝ))
  have hs : (CFC.sqrt E).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg E)).isHermitian
  have hright : X * CFC.sqrt E = (Real.sqrt p : ℂ) • X := by
    have hv := congrArg Matrix.conjTranspose hleft
    simpa only [Matrix.conjTranspose_mul, hs.eq, hX.eq, Matrix.conjTranspose_smul,
      Complex.star_def, Complex.conj_ofReal] using hv
  rw [hleft, Matrix.smul_mul, hright, smul_smul, ← Complex.ofReal_mul,
    Real.mul_self_sqrt hp]

/-- A sequential instrument whose branches scale a fixed input state gives
a record law equal to the product of those branch scalars. -/
theorem repeatBranch_scalar {O : Type*} [Fintype O] (I : Instrument O d d)
    (X : Operator d) (p : O → ℝ) (h : ∀ j, I.branch j X = (p j : ℂ) • X)
    (n : ℕ) (word : Fin n → O) :
    repeatBranch I n word X = ((∏ i, p (word i) : ℝ) : ℂ) • X := by
  induction n with
  | zero => simp [repeatBranch]
  | succ n ih =>
    change repeatBranch I n (Fin.tail word) (I.branch (word 0) X) = _
    rw [h, map_smul, ih, smul_smul, Fin.prod_univ_succ, Complex.ofReal_mul]
    rfl

/-- Repeating the binary Lüders instrument on an input in the specified
eigenspace gives the complementary binary record law in Equation (16). -/
theorem binary_luders_record_law (I : Instrument (Fin 2) d d) (E X : Operator d)
    (hE : E.PosSemidef) (hEc : (1 - E).PosSemidef) (hX : IsDensityOperator X)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hs : E * X = (p : ℂ) • X)
    (h0 : ∀ A, I.branch 0 A = CFC.sqrt E * A * CFC.sqrt E)
    (h1 : ∀ A, I.branch 1 A = CFC.sqrt (1 - E) * A * CFC.sqrt (1 - E))
    (n : ℕ) (word : Fin n → Fin 2) :
    (repeatBranch I n word X).trace.re =
      ∏ i, if word i = 0 then p else 1 - p := by
  let m : Fin 2 → ℝ := fun j => if j = 0 then p else 1 - p
  have hm (j : Fin 2) : I.branch j X = (m j : ℂ) • X := by
    fin_cases j
    · simpa [m, h0] using luders_smul_of_effect_smul E X hE hX.1.isHermitian p hp0 hs
    · have hc : (1 - E) * X = ((1 - p : ℝ) : ℂ) • X := by
        push_cast
        rw [sub_mul, one_mul, hs, sub_smul, one_smul]
      simpa [m, h1] using luders_smul_of_effect_smul (1 - E) X hEc hX.1.isHermitian
        (1 - p) (sub_nonneg.mpr hp1) hc
  rw [repeatBranch_scalar I X m hm, Matrix.trace_smul, hX.2, smul_eq_mul, mul_one]
  exact Complex.ofReal_re _

end QatlibQuantumMeasurement.Papers.RuleOfThree20
