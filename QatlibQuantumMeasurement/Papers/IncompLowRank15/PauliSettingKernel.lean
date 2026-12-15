module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic.NoncommRing
public import Qatlib.Concepts.Information.Channels.ChannelTheory.Stinespring.ShadowEstimator

/-! # The null direction of a missing multiple-ion Pauli setting

Section 2 of arXiv:1510.03229v1 uses the full product-eigenbasis outcome law.
Every omitted setting supplies an explicit pair of density matrices that agree
on all retained outcome probabilities. -/

@[expose] public section

open scoped ComplexOrder Matrix
open Qatlib.Concepts.ChannelTheory.Stinespring (pauliMatrix pauliX pauliY pauliZ
  PauliProjector pauliProjector_sum sum_bool trace_pauliX_mul trace_pauliY_mul trace_pauliZ_mul)

namespace QatlibQuantumMeasurement.Papers.IncompLowRank15

/-- An axis for each of the ions, in X, Y, Z order. -/
public abbrev Setting (n : ℕ) := Fin n → Fin 3

/-- The eigenvalue signs of the reported outcomes, with `true` denoting `+1`. -/
public abbrev Outcome (n : ℕ) := Fin n → Bool

/-- Computational basis labels for the `n`-ion Hilbert space. -/
public abbrev Basis (n : ℕ) := Fin n → Fin 2

/-- The finite tensor product of the one-ion matrix factors in the computational basis. -/
public def tensorMatrix {n : ℕ} (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Basis n) (Basis n) ℂ := Matrix.of fun x y => ∏ j, A j (x j) (y j)

private theorem tensorMatrix_mul {n : ℕ} (A B : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    tensorMatrix A * tensorMatrix B = tensorMatrix (fun j => A j * B j) := by
  ext x y
  simp only [tensorMatrix, Matrix.mul_apply, Matrix.of_apply, ← Finset.prod_mul_distrib]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

private theorem tensorMatrix_conjTranspose {n : ℕ} (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    (tensorMatrix A)ᴴ = tensorMatrix (fun j => (A j)ᴴ) := by
  ext x y
  simp only [tensorMatrix, Matrix.conjTranspose_apply, Matrix.of_apply, RCLike.star_def, map_prod]

private theorem tensorMatrix_trace {n : ℕ} (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    (tensorMatrix A).trace = ∏ j, (A j).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, tensorMatrix, Matrix.of_apply, Fintype.prod_sum]

private theorem tensorMatrix_one (n : ℕ) :
    tensorMatrix (fun _ : Fin n => 1) = (1 : Matrix (Basis n) (Basis n) ℂ) := by
  ext x y
  simp only [tensorMatrix, Matrix.of_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst y
    simp
  · obtain ⟨j, hj⟩ : ∃ j, x j ≠ y j := by
      by_contra! hxy
      exact h (funext hxy)
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)

/-- The full-weight Pauli word associated with a setting. -/
public def pauliWord {n : ℕ} (s : Setting n) : Matrix (Basis n) (Basis n) ℂ :=
  tensorMatrix fun j => pauliMatrix (s j)

/-- The tensor product of the one-ion eigenprojectors in Eq. (2). -/
public noncomputable def outcomeProjector {n : ℕ} (s : Setting n) (o : Outcome n) :
    Matrix (Basis n) (Basis n) ℂ :=
  tensorMatrix fun j => PauliProjector (s j) (o j)

/-- The individual outcome probability of Eq. (2). -/
public noncomputable def born {n : ℕ} (ρ : Matrix (Basis n) (Basis n) ℂ)
    (s : Setting n) (o : Outcome n) : ℝ :=
  (ρ * outcomeProjector s o).trace.re

/-- The real sign attached to a binary Pauli eigenvalue. -/
public def sign (b : Bool) : ℝ := if b then 1 else -1

private theorem local_trace (a : Fin 3) : (pauliMatrix a).trace = 0 := by
  fin_cases a <;> simp [pauliMatrix, pauliX, pauliY, pauliZ, Matrix.trace_fin_two]

private theorem local_hermitian (a : Fin 3) : (pauliMatrix a)ᴴ = pauliMatrix a := by
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [pauliMatrix, pauliX, pauliY, pauliZ, Matrix.conjTranspose_apply]

private theorem local_involution (a : Fin 3) : pauliMatrix a * pauliMatrix a = 1 := by
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [pauliMatrix, pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two, Complex.I_mul_I]

private theorem local_trace_product (a b : Fin 3) :
    (pauliMatrix a * pauliMatrix b).trace = if a = b then 2 else 0 := by
  fin_cases a <;> fin_cases b <;>
    norm_num [pauliMatrix, trace_pauliX_mul, trace_pauliY_mul, trace_pauliZ_mul, pauliX, pauliY, pauliZ,
      Complex.I_mul_I]

private theorem local_trace_projector (a : Fin 3) (b : Bool) :
    (PauliProjector a b).trace = 1 := by
  cases b <;> norm_num [PauliProjector, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one, local_trace]

private theorem local_trace_projection_word (a t : Fin 3) (b : Bool) :
    (pauliMatrix a * PauliProjector t b).trace =
      if a = t then ((sign b : ℝ) : ℂ) else 0 := by
  rw [PauliProjector, Matrix.mul_smul, mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.trace_smul,
    Matrix.trace_add, local_trace, Matrix.trace_smul, local_trace_product]
  by_cases h : a = t <;> cases b <;> norm_num [h, sign]

private theorem local_projector_hermitian (a : Fin 3) (b : Bool) :
    (PauliProjector a b)ᴴ = PauliProjector a b := by
  cases b <;> simp [PauliProjector, Matrix.conjTranspose_smul, local_hermitian]

private theorem local_projector_idempotent (a : Fin 3) (b : Bool) :
    PauliProjector a b * PauliProjector a b = PauliProjector a b := by
  cases b <;>
    norm_num [PauliProjector, smul_mul_assoc, Matrix.mul_smul, add_mul, mul_add,
      sub_mul, mul_sub, local_involution] <;> module

/-- Each tensor outcome in Eq. (2) is an orthogonal projection. -/
public theorem outcomeProjector_orthogonal {n : ℕ} (s : Setting n) (o : Outcome n) :
    (outcomeProjector s o)ᴴ = outcomeProjector s o ∧
      outcomeProjector s o * outcomeProjector s o = outcomeProjector s o := by
  simp [outcomeProjector, tensorMatrix_mul, tensorMatrix_conjTranspose,
    local_projector_hermitian, local_projector_idempotent]

private theorem word_hermitian {n : ℕ} (s : Setting n) : (pauliWord s)ᴴ = pauliWord s := by
  simp only [pauliWord, tensorMatrix_conjTranspose, local_hermitian]

private theorem word_involution {n : ℕ} (s : Setting n) : pauliWord s * pauliWord s = 1 := by
  simp only [pauliWord, tensorMatrix_mul, local_involution, tensorMatrix_one]

private theorem word_trace {n : ℕ} (hn : 0 < n) (s : Setting n) : (pauliWord s).trace = 0 := by
  rw [pauliWord, tensorMatrix_trace]
  exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, hn⟩ : Fin n)) (local_trace _)

/-- Every Eq. (2) outcome effect has unit trace. -/
public theorem outcomeProjector_trace {n : ℕ} (s : Setting n) (o : Outcome n) :
    (outcomeProjector s o).trace = 1 := by
  simp only [outcomeProjector, tensorMatrix_trace, local_trace_projector, Finset.prod_const_one]

/-- The Born effects for a complete outcome table in a fixed setting sum to the identity. -/
public theorem outcomeProjector_sum {n : ℕ} (s : Setting n) :
    (∑ o, outcomeProjector s o) = 1 := by
  ext x y
  simp only [Matrix.sum_apply, outcomeProjector, tensorMatrix, Matrix.of_apply]
  rw [← Fintype.prod_sum (fun (j : Fin n) (b : Bool) => PauliProjector (s j) b (x j) (y j))]
  have hlocal (j : Fin n) :
      (∑ b : Bool, PauliProjector (s j) b (x j) (y j)) = (1 : Matrix (Fin 2) (Fin 2) ℂ) (x j) (y j) := by
    rw [← Matrix.sum_apply, pauliProjector_sum]
  simp only [hlocal]
  exact congrFun (congrFun (tensorMatrix_one n) x) y

/-- The omitted full-weight word is trace-orthogonal to every projector in another setting.
In its own setting, the trace is the product of the observed signs. -/
public theorem trace_word_projector {n : ℕ} (excluded s : Setting n) (o : Outcome n) :
    (pauliWord excluded * outcomeProjector s o).trace =
      if excluded = s then ((∏ j, sign (o j) : ℝ) : ℂ) else 0 := by
  rw [pauliWord, outcomeProjector, tensorMatrix_mul, tensorMatrix_trace]
  simp only [local_trace_projection_word]
  by_cases h : excluded = s
  · subst s
    simp [Complex.ofReal_prod]
  · rw [ite_eq_right h]
    obtain ⟨j, hj⟩ : ∃ j, excluded j ≠ s j := by
      by_contra! he
      exact h (funext he)
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)

private theorem local_sign_sum (a : Fin 3) :
    (∑ b : Bool, (sign b : ℂ) • PauliProjector a b) = pauliMatrix a := by
  rw [sum_bool]
  norm_num [sign, PauliProjector]
  module

/-- The Pauli tensor obtained by retaining the setting axis on the selected sites. -/
public def maskedPauli {n : ℕ} (s : Setting n) (support : Fin n → Bool) :
    Matrix (Basis n) (Basis n) ℂ :=
  tensorMatrix fun j => if support j then pauliMatrix (s j) else 1

/-- The coarse outcome in Section 5, obtained by multiplying only the selected signs. -/
public def maskedSign {n : ℕ} (support : Fin n → Bool) (o : Outcome n) : ℝ :=
  ∏ j, if support j then sign (o j) else 1

/-- Section 5's parity coarse graining recovers the Pauli word with identity on omitted sites. -/
public theorem masked_projector_sum {n : ℕ} (s : Setting n) (support : Fin n → Bool) :
    (∑ o : Outcome n, (maskedSign support o : ℂ) • outcomeProjector s o) = maskedPauli s support := by
  ext x y
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, outcomeProjector, maskedPauli,
    maskedSign, tensorMatrix, Matrix.of_apply, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (j : Fin n) (b : Bool) =>
    ((if support j then sign b else 1 : ℝ) : ℂ) * PauliProjector (s j) b (x j) (y j))]
  apply Finset.prod_congr rfl
  intro j _
  have hlocal :
      (∑ b : Bool, ((if support j then sign b else 1 : ℝ) : ℂ) • PauliProjector (s j) b) =
        if support j then pauliMatrix (s j) else 1 := by
    cases support j
    · simpa only [Bool.false_eq_true, ite_false, Complex.ofReal_one, one_smul] using
        pauliProjector_sum (s j)
    · simpa only [ite_true] using local_sign_sum (s j)
  simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using
    congrFun (congrFun hlocal (x j)) (y j)

/-- The actual coarse Pauli expectation in Section 5 equals the parity-weighted sum
of the individual probabilities in Eq. (2). -/
public theorem masked_expectation_eq {n : ℕ} (ρ : Matrix (Basis n) (Basis n) ℂ)
    (s : Setting n) (support : Fin n → Bool) :
    (ρ * maskedPauli s support).trace.re = ∑ o, maskedSign support o * born ρ s o := by
  rw [← masked_projector_sum, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro o _
  rw [Matrix.mul_smul, Matrix.trace_smul]
  simp [born, smul_eq_mul, Complex.mul_re]

/-- The dimension of the `n`-ion Hilbert space. -/
public noncomputable def dimension (n : ℕ) : ℝ := Fintype.card (Basis n)

/-- The computational dimension `2^n`. -/
public theorem dimension_eq_pow (n : ℕ) : dimension n = 2 ^ n := by
  simp [dimension, Basis]

/-- The two density-matrix witnesses `(I ± P)/2^n` for the omitted Pauli word. -/
public noncomputable def witness {n : ℕ} (s : Setting n) (b : Bool) :
    Matrix (Basis n) (Basis n) ℂ :=
  (dimension n)⁻¹ • (1 + (sign b : ℂ) • pauliWord s)

private theorem id_add_involution_psd {N : Type*} [Fintype N] [DecidableEq N]
    (P : Matrix N N ℂ) (hH : Pᴴ = P) (hP : P * P = 1) : (1 + P).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (1 + P)
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, hH] at h
  have hs : (1 + P) * (1 + P) = (2 : ℝ) • (1 + P) := by
    calc
      (1 + P) * (1 + P) = 1 + P + P + P * P := by noncomm_ring
      _ = (2 : ℝ) • (1 + P) := by rw [hP, two_smul]; abel
  rw [hs] at h
  have hhalf := h.smul (a := (1 / 2 : ℝ)) (by norm_num)
  simpa [smul_smul] using hhalf

/-- Both witnesses are positive semidefinite. -/
public theorem witness_posSemidef {n : ℕ} (s : Setting n) (b : Bool) :
    (witness s b).PosSemidef := by
  unfold witness
  apply Matrix.PosSemidef.smul _ (inv_nonneg.mpr (by rw [dimension_eq_pow]; positivity))
  cases b
  · simp only [sign, Bool.false_eq_true, ite_false, Complex.ofReal_neg,
      Complex.ofReal_one, neg_smul, one_smul]
    apply id_add_involution_psd
    · simp [word_hermitian]
    · simp [word_involution]
  · simp only [sign, ite_true, Complex.ofReal_one, one_smul]
    exact id_add_involution_psd _ (word_hermitian s) (word_involution s)

/-- For a nonempty register the witness perturbation is traceless, so both states have trace one. -/
public theorem witness_trace {n : ℕ} (hn : 0 < n) (s : Setting n) (b : Bool) :
    (witness s b).trace = 1 := by
  have h : dimension n ≠ 0 := by rw [dimension_eq_pow]; positivity
  rw [witness, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul, word_trace hn,
    smul_zero, add_zero, Matrix.trace_one]
  change (dimension n)⁻¹ • ((Fintype.card (Basis n) : ℕ) : ℂ) = 1
  rw [Complex.real_smul, ← Complex.ofReal_natCast]
  change (((dimension n)⁻¹ : ℝ) : ℂ) * (dimension n : ℂ) = 1
  rw [← Complex.ofReal_mul, inv_mul_cancel₀ h, Complex.ofReal_one]

/-- The two witness distributions are uniform outside the omitted setting and split by parity in it. -/
public theorem witness_born {n : ℕ} (excluded s : Setting n) (o : Outcome n) (b : Bool) :
    born (witness excluded b) s o =
      (1 + sign b * (if excluded = s then ∏ j, sign (o j) else 0)) / dimension n := by
  rw [born, witness, smul_mul_assoc, Matrix.trace_smul, add_mul, Matrix.one_mul, smul_mul_assoc,
    Matrix.trace_add, outcomeProjector_trace, Matrix.trace_smul, trace_word_projector]
  have hre : ((sign b : ℂ) • (if excluded = s then ((∏ j, sign (o j) : ℝ) : ℂ) else 0)).re =
      sign b * (if excluded = s then ∏ j, sign (o j) else 0) := by
    by_cases h : excluded = s
    · simp only [h, ite_true, smul_eq_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
    · simp [h]
  rw [Complex.smul_re, Complex.add_re, Complex.one_re, hre, smul_eq_mul, div_eq_inv_mul]

/-- Section 2's nonidentifiability statement with explicit density matrices and all individual Born outcomes. -/
public theorem removing_setting_not_identifiable {n : ℕ} (hn : 0 < n)
    (excluded : Setting n) :
    ∃ ρ σ : Matrix (Basis n) (Basis n) ℂ,
      ρ.PosSemidef ∧ σ.PosSemidef ∧ ρ.trace = 1 ∧ σ.trace = 1 ∧ ρ ≠ σ ∧
        ∀ s : Setting n, s ≠ excluded → ∀ o : Outcome n, born ρ s o = born σ s o := by
  refine ⟨witness excluded true, witness excluded false, witness_posSemidef _ _,
    witness_posSemidef _ _, witness_trace hn _ _, witness_trace hn _ _, ?_, ?_⟩
  · intro h
    have he := congrArg (fun ρ => born ρ excluded (fun _ => true)) h
    rw [witness_born, witness_born] at he
    have hd : 0 < dimension n := by rw [dimension_eq_pow]; positivity
    have hbad : (2 : ℝ) / dimension n = 0 := by norm_num [sign] at he ⊢; exact he
    exact (div_pos (by norm_num) hd).ne' hbad
  · intro s hs o
    rw [witness_born, witness_born, ite_eq_right (Ne.symm hs)]
    simp

end QatlibQuantumMeasurement.Papers.IncompLowRank15
