module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# The printed four-level MUB readout

Czerwinski, arXiv:2101.00016v1, Eq. (15). The exact Gaussian-integer table
contains twice each printed vector. Its group sums and quartic coefficients
certify five complete measurement settings and an explicit ideal linear
inverse. All indices are zero-based and retain the paper's displayed order.
-/

open scoped BigOperators ComplexOrder Matrix

namespace QatlibQuantumMeasurement.Papers.NoisyFour21

@[expose] public section

/-- The Eq. (15) vectors multiplied by two, in the paper's order. -/
def mubNumerator : Fin 20 → Fin 4 → GaussianInt :=
  let i : GaussianInt := ⟨0, 1⟩
  ![![2, 0, 0, 0], ![0, 2, 0, 0], ![0, 0, 2, 0], ![0, 0, 0, 2],
    ![1, 1, 1, 1], ![1, 1, -1, -1], ![1, -1, -1, 1], ![1, -1, 1, -1],
    ![1, -1, -i, -i], ![1, -1, i, i], ![1, 1, i, -i], ![1, 1, -i, i],
    ![1, -i, -i, -1], ![1, -i, i, 1], ![1, i, i, -1], ![1, i, -i, 1],
    ![1, -i, -1, -i], ![1, -i, 1, i], ![1, i, -1, i], ![1, i, 1, -i]]

/-- The actual vector in Eq. (15), including its normalization. -/
noncomputable def mubVector (k : Fin 20) (a : Fin 4) : ℂ :=
  GaussianInt.toComplex (mubNumerator k a) / 2

/-- The outer-product effect corresponding to the displayed unit vector. -/
noncomputable def mubEffect (k : Fin 20) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.vecMulVec (mubVector k) (star ∘ mubVector k)

/-- The (j)-th outcome of the (b)-th printed basis. -/
def groupedOutcome (b : Fin 5) (j : Fin 4) : Fin 20 :=
  ⟨4 * b.val + j.val, by omega⟩

private def effectNumerator (k : Fin 20) (i j : Fin 4) : GaussianInt :=
  mubNumerator k i * star (mubNumerator k j)

private theorem mubEffect_apply (k : Fin 20) (i j : Fin 4) :
    mubEffect k i j = GaussianInt.toComplex (effectNumerator k i j) / 4 := by
  simp [mubEffect, mubVector, effectNumerator, Matrix.vecMulVec_apply,
    GaussianInt.toComplex_star]
  rw [map_ofNat]
  ring

private theorem basis_integer :
    ∀ (b : Fin 5) (i j : Fin 4),
      (∑ o : Fin 4, effectNumerator (groupedOutcome b o) i j) =
        (if i = j then 4 else 0) := by
  decide

private theorem unit_integer :
    ∀ k : Fin 20, (∑ i : Fin 4, effectNumerator k i i) = 4 := by
  decide

/-- Every Eq. (15) effect has unit trace. -/
theorem mubEffect_trace (k : Fin 20) : (mubEffect k).trace = 1 := by
  simp only [Matrix.trace, Matrix.diag, mubEffect_apply, div_eq_mul_inv]
  rw [← Finset.sum_mul, ← map_sum, unit_integer, map_ofNat]
  norm_num

/-- The displayed outer-product effect is positive semidefinite. -/
theorem mubEffect_positive (k : Fin 20) : (mubEffect k).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star (mubVector k)

/-- The four effects in each printed setting sum exactly to the identity. -/
theorem mub_basis_sum (b : Fin 5) :
    (∑ o : Fin 4, mubEffect (groupedOutcome b o)) = 1 := by
  ext i j
  simp only [Matrix.sum_apply, mubEffect_apply, div_eq_mul_inv, Matrix.one_apply]
  rw [← Finset.sum_mul, ← map_sum, basis_integer]
  split_ifs <;> norm_num [map_ofNat]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem overlap_integer :
    ∀ k l : Fin 20,
      (∑ i : Fin 4, ∑ j : Fin 4, effectNumerator k i j * effectNumerator l j i) =
        (if k = l then 16 else if k.val / 4 = l.val / 4 then 0 else 4) := by
  decide

/-- The actual Eq. (15) pairings are one on the diagonal, zero within a basis off
the diagonal, and one quarter between bases. -/
theorem mub_overlap (k l : Fin 20) :
    (mubEffect k * mubEffect l).trace =
      (if k = l then 1 else if k.val / 4 = l.val / 4 then 0 else 1 / 4) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, mubEffect_apply]
  calc
    _ = (∑ i : Fin 4, ∑ j : Fin 4, GaussianInt.toComplex
        (effectNumerator k i j * effectNumerator l j i)) / 16 := by
      simp only [div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      simp only [map_mul]
      ring
    _ = _ := by
      simp only [← map_sum, overlap_integer]
      split_ifs <;> norm_num [map_ofNat]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem quartic_integer :
    ∀ (i j a b : Fin 4),
      (∑ k : Fin 20, effectNumerator k i j * effectNumerator k b a) =
        (if b = j ∧ a = i then 16 else 0) + (if i = j ∧ a = b then 16 else 0) := by
  decide

private theorem mub_quartic (i j a b : Fin 4) :
    (∑ k : Fin 20, mubEffect k i j * mubEffect k b a) =
      (if b = j ∧ a = i then 1 else 0) + (if i = j ∧ a = b then 1 else 0) := by
  calc
    _ = (∑ k : Fin 20, GaussianInt.toComplex
        (effectNumerator k i j * effectNumerator k b a)) / 16 := by
      simp only [div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      simp only [mubEffect_apply, map_mul]
      ring
    _ = _ := by
      rw [← map_sum, quartic_integer, map_add]
      split_ifs <;> norm_num [map_ofNat]

/-- The ideal Born trace pairing for a displayed effect, as in Eq. (8). -/
noncomputable def mubReadout (X : Matrix (Fin 4) (Fin 4) ℂ) (k : Fin 20) : ℂ :=
  (mubEffect k * X).trace

/-- The Eq. (15) dual synthesis identity, valid even for general complex matrices. -/
theorem mub_synthesis (X : Matrix (Fin 4) (Fin 4) ℂ) :
    (∑ k : Fin 20, mubReadout X k • mubEffect k) =
      X + X.trace • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mubReadout,
    Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.add_apply]
  calc
    (∑ k : Fin 20, (∑ b : Fin 4, ∑ a : Fin 4, mubEffect k b a * X a b) * mubEffect k i j) =
        ∑ b : Fin 4, ∑ a : Fin 4, (∑ k : Fin 20, mubEffect k i j * mubEffect k b a) * X a b := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := by
      simp only [mub_quartic, add_mul, Finset.sum_add_distrib]
      have hcoord : (∑ b : Fin 4, ∑ a : Fin 4,
          (if b = j ∧ a = i then (1 : ℂ) else 0) * X a b) = X i j := by
        simp [ite_and, ite_mul]
      rw [hcoord]
      by_cases h : i = j
      · simp [h, Matrix.one_apply, ite_mul]
      · simp [h]

/-- All twenty actual Eq. (15) intensities determine the matrix already in the ideal model. -/
theorem mub_readout_injective : Function.Injective mubReadout := by
  intro X Y h
  have hdual : X + X.trace • (1 : Matrix (Fin 4) (Fin 4) ℂ) =
      Y + Y.trace • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    rw [← mub_synthesis X, ← mub_synthesis Y, h]
  have ht := congrArg Matrix.trace hdual
  simp only [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    Nat.cast_ofNat, smul_eq_mul] at ht
  have ht' : X.trace = Y.trace := by
    have hzero : (X.trace - Y.trace) * (5 : ℂ) = 0 := by linear_combination ht
    exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right (by norm_num))
  rwa [← ht', add_left_inj] at hdual

end
end QatlibQuantumMeasurement.Papers.NoisyFour21
