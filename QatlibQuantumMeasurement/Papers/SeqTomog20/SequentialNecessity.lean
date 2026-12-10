module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import QatlibQuantumMeasurement.Papers.SeqTomog20.PhysicalPair

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace QatlibQuantumMeasurement.Papers.SeqTomog20

open Qatlib.Concepts.AdaptiveCP.BranchTrace (Instrument)
open Qatlib.Foundations.PureStateMath (Operator IsDensityOperator)

variable {O : Type*} [Fintype O] {d : ℕ}

private theorem trace_representation (f : Operator d →ₗ[ℂ] ℂ) :
    ∃ A : Operator d, ∀ X : Operator d, (X * A).trace = f X := by
  refine ⟨fun i j => f (Matrix.single j i 1), ?_⟩
  intro X
  let A : Operator d := fun i j => f (Matrix.single j i 1)
  change (X * A).trace = f X
  suffices ((∑ i, ∑ j, Matrix.single i j (X i j)) * A).trace =
      f (∑ i, ∑ j, Matrix.single i j (X i j)) by
    simpa only [← Matrix.matrix_eq_sum_single X] using this
  rw [Finset.sum_mul, Matrix.trace_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_mul, Matrix.trace_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.trace_single_mul]
  change X i j • f (Matrix.single i j 1) = f (Matrix.single i j (X i j))
  rw [← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]

private theorem visible_conjTranspose {X A : Operator d} (hX : X.IsHermitian)
    (h : (X * A).trace = 0) : (X * Aᴴ).trace = 0 := by
  rw [Matrix.trace_mul_comm, ← hX.eq, ← Matrix.conjTranspose_mul, Matrix.trace_conjTranspose,
    h, star_zero]

private theorem invisible_hermitian (I : Instrument O d d) (n : ℕ)
    (hspan : Submodule.span ℂ (Set.range (recordEffect I n)) ≠ ⊤) :
    ∃ A : Operator d, A.IsHermitian ∧ A.trace = 0 ∧ A ≠ 0 ∧
      ∀ word : Fin n → O, (recordEffect I n word * A).trace = 0 := by
  let p := Submodule.span ℂ (Set.range (recordEffect I n))
  have hproper : ¬ ∀ X : Operator d, X ∈ p := by
    intro h
    exact hspan (Submodule.eq_top_iff'.mpr h)
  push Not at hproper
  obtain ⟨X, hX⟩ := hproper
  obtain ⟨f, hfX, hpker⟩ := Submodule.exists_le_ker_of_notMem hX
  obtain ⟨A, hf⟩ := trace_representation f
  have hA : A ≠ 0 := by
    intro h
    exact hfX (by rw [← hf, h, mul_zero, Matrix.trace_zero])
  have hw word : (recordEffect I n word * A).trace = 0 := by
    rw [hf]
    exact LinearMap.mem_ker.mp (hpker (Submodule.subset_span ⟨word, rfl⟩))
  have hwc word : (recordEffect I n word * Aᴴ).trace = 0 :=
    visible_conjTranspose (recordEffect_posSemidef I n word).isHermitian (hw word)
  have htr : A.trace = 0 := by
    calc
      A.trace = ((∑ word : Fin n → O, recordEffect I n word) * A).trace := by
        rw [sum_recordEffect, one_mul]
      _ = 0 := by simp [Finset.sum_mul, Matrix.trace_sum, hw]
  have htrc : Aᴴ.trace = 0 := by
    rw [Matrix.trace_conjTranspose, htr, star_zero]
  by_cases hplus : A + Aᴴ = 0
  · have hminus : A - Aᴴ ≠ 0 := by
      intro h
      have hadd : (2 : ℂ) • A = 0 := by
        rw [two_smul]
        simpa only [← sub_eq_zero.mp h] using hplus
      exact hA ((smul_eq_zero.mp hadd).resolve_left (by norm_num))
    refine ⟨Complex.I • (A - Aᴴ), ?_, ?_,
      smul_ne_zero Complex.I_ne_zero hminus, ?_⟩
    · change (Complex.I • (A - Aᴴ))ᴴ = Complex.I • (A - Aᴴ)
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose]
      rw [Complex.star_def, Complex.conj_I, neg_smul, ← smul_neg, neg_sub]
    · simp [Matrix.trace_smul, Matrix.trace_sub, htr, htrc]
    · intro word
      simp [mul_sub, Matrix.trace_smul, Matrix.trace_sub, hw, hwc]
  · refine ⟨A + Aᴴ, Matrix.isHermitian_add_transpose_self A, ?_, hplus, ?_⟩
    · simp [Matrix.trace_add, htr, htrc]
    · intro word
      simp [mul_add, Matrix.trace_add, hw, hwc]

/-- The effects must span the matrix space if equal record probabilities identify
the input among density operators. -/
theorem spanning_of_injective_record_probs (I : Instrument O d d) (n : ℕ)
    (hinj : ∀ A B : Operator d, IsDensityOperator A → IsDensityOperator B →
      (∀ word : Fin n → O,
        (repeatBranch I n word A).trace.re = (repeatBranch I n word B).trace.re) → A = B) :
    Submodule.span ℂ (Set.range (recordEffect I n)) = ⊤ := by
  by_contra hspan
  obtain ⟨A, hA, htr, hne, hw⟩ := invisible_hermitian I n hspan
  obtain ⟨x, y, t, hx, hy, ht, hdiff⟩ := trace_zero_density_difference A hA htr hne
  have hxy : x = y := by
    apply hinj x y hx hy
    intro word
    have h := hw word
    rw [hdiff, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at h
    have heq : (recordEffect I n word * (x - y)).trace = 0 :=
      (mul_eq_zero.mp h).resolve_left (by exact_mod_cast ht.ne')
    simp only [mul_sub, Matrix.trace_sub, sub_eq_zero, trace_recordEffect] at heq
    exact congrArg Complex.re heq
  apply hne
  rw [hdiff, hxy, sub_self, smul_zero]

/-- The repeated-record probabilities identify every density operator exactly
when the effective effects span the full operator space. -/
theorem informationally_complete_iff_span (I : Instrument O d d) (n : ℕ) :
    (∀ A B : Operator d, IsDensityOperator A → IsDensityOperator B →
      (∀ word : Fin n → O,
        (repeatBranch I n word A).trace.re = (repeatBranch I n word B).trace.re) → A = B) ↔
      Submodule.span ℂ (Set.range (recordEffect I n)) = ⊤ := by
  refine ⟨spanning_of_injective_record_probs I n, ?_⟩
  intro h A B hA hB hab
  exact eq_of_spanning_record_probs I n h A B hA.1 hB.1 hab

/-- An informationally complete record of length N must have at least d²
possible words. -/
theorem pow_card_ge_of_injective_record_probs (I : Instrument O d d) (n : ℕ)
    (hinj : ∀ A B : Operator d, IsDensityOperator A → IsDensityOperator B →
      (∀ word : Fin n → O,
        (repeatBranch I n word A).trace.re = (repeatBranch I n word B).trace.re) → A = B) :
    d ^ 2 ≤ Fintype.card O ^ n := by
  simpa using dimension_le_record_count I n (spanning_of_injective_record_probs I n hinj)

/-- Proposition 3 of Zhuravlev and Filippov: an informationally complete
m-outcome instrument requires at least twice the logarithm of d to base m
sequential uses, for d positive and a logarithm base greater than one. -/
theorem log_le_uses_of_injective_record_probs (I : Instrument O d d) (n : ℕ)
    (hd : 0 < d) (hm : 1 < Fintype.card O)
    (hinj : ∀ A B : Operator d, IsDensityOperator A → IsDensityOperator B →
      (∀ word : Fin n → O,
        (repeatBranch I n word A).trace.re = (repeatBranch I n word B).trace.re) → A = B) :
    2 * Real.logb (Fintype.card O : ℝ) (d : ℝ) ≤ (n : ℝ) := by
  have hb : (1 : ℝ) < Fintype.card O := by exact_mod_cast hm
  have hx : (0 : ℝ) < (d : ℝ) ^ 2 := pow_pos (by exact_mod_cast hd) _
  have hpow : (d : ℝ) ^ 2 ≤ (Fintype.card O : ℝ) ^ n := by
    exact_mod_cast pow_card_ge_of_injective_record_probs I n hinj
  have h := Real.logb_le_logb_of_le hb hx hpow
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one hb,
    mul_one] at h
  simpa only [Nat.cast_ofNat] using h

end QatlibQuantumMeasurement.Papers.SeqTomog20
