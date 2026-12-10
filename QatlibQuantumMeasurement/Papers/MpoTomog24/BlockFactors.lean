module

public import QatlibQuantumMeasurement.Papers.MpoTomog24.OpenChainNorm
import Mathlib.Data.Matrix.Block

/-! A block-diagonal sum of two collections of site factors. -/

public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.MpoTomog24

/-- Sum the two profiles bondwise and put the site matrices into separate
diagonal blocks of each enlarged bond matrix. -/
@[expose] noncomputable def mpoBlockFactors {n d : ℕ} {r s : Fin (n+1) → ℕ}
    (T : MpoFactors n d r) (U : MpoFactors n d s) :
    MpoFactors n d (fun i => r i + s i) :=
  fun i a b x y =>
    Matrix.fromBlocks (T i a b) 0 0 (U i a b) (finSumFinEquiv.symm x) (finSumFinEquiv.symm y)

@[simp] private theorem block_head_ll {n d : ℕ} {r s : Fin (n+2) → ℕ}
    (T : MpoFactors (n+1) d r) (U : MpoFactors (n+1) d s) (a b : Fin d)
    (x : Fin (r 0)) (y : Fin (r (0 : Fin (n+1)).succ)) :
    mpoBlockFactors T U 0 a b (x.castAdd (s 0)) (y.castAdd (s (0 : Fin (n+1)).succ)) = T 0 a b x y := by
  let W : Matrix (Fin (r 0) ⊕ Fin (s 0))
      (Fin (r (0 : Fin (n+1)).succ) ⊕ Fin (s (0 : Fin (n+1)).succ)) ℂ :=
    Matrix.fromBlocks (T 0 a b) 0 0 (U 0 a b)
  change W (finSumFinEquiv.symm (x.castAdd (s 0)))
    (finSumFinEquiv.symm (y.castAdd (s (0 : Fin (n+1)).succ))) = _
  simp only [W, finSumFinEquiv_symm_apply_castAdd]
  rfl

@[simp] private theorem block_head_lr {n d : ℕ} {r s : Fin (n+2) → ℕ}
    (T : MpoFactors (n+1) d r) (U : MpoFactors (n+1) d s) (a b : Fin d)
    (x : Fin (r 0)) (y : Fin (s (0 : Fin (n+1)).succ)) :
    mpoBlockFactors T U 0 a b (x.castAdd (s 0)) (y.natAdd (r (0 : Fin (n+1)).succ)) = 0 := by
  let W : Matrix (Fin (r 0) ⊕ Fin (s 0))
      (Fin (r (0 : Fin (n+1)).succ) ⊕ Fin (s (0 : Fin (n+1)).succ)) ℂ :=
    Matrix.fromBlocks (T 0 a b) 0 0 (U 0 a b)
  change W (finSumFinEquiv.symm (x.castAdd (s 0)))
    (finSumFinEquiv.symm (y.natAdd (r (0 : Fin (n+1)).succ))) = _
  simp only [W, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd]
  rfl

@[simp] private theorem block_head_rl {n d : ℕ} {r s : Fin (n+2) → ℕ}
    (T : MpoFactors (n+1) d r) (U : MpoFactors (n+1) d s) (a b : Fin d)
    (x : Fin (s 0)) (y : Fin (r (0 : Fin (n+1)).succ)) :
    mpoBlockFactors T U 0 a b (x.natAdd (r 0)) (y.castAdd (s (0 : Fin (n+1)).succ)) = 0 := by
  let W : Matrix (Fin (r 0) ⊕ Fin (s 0))
      (Fin (r (0 : Fin (n+1)).succ) ⊕ Fin (s (0 : Fin (n+1)).succ)) ℂ :=
    Matrix.fromBlocks (T 0 a b) 0 0 (U 0 a b)
  change W (finSumFinEquiv.symm (x.natAdd (r 0)))
    (finSumFinEquiv.symm (y.castAdd (s (0 : Fin (n+1)).succ))) = _
  simp only [W, finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_symm_apply_castAdd]
  rfl

@[simp] private theorem block_head_rr {n d : ℕ} {r s : Fin (n+2) → ℕ}
    (T : MpoFactors (n+1) d r) (U : MpoFactors (n+1) d s) (a b : Fin d)
    (x : Fin (s 0)) (y : Fin (s (0 : Fin (n+1)).succ)) :
    mpoBlockFactors T U 0 a b (x.natAdd (r 0)) (y.natAdd (r (0 : Fin (n+1)).succ)) = U 0 a b x y := by
  let W : Matrix (Fin (r 0) ⊕ Fin (s 0))
      (Fin (r (0 : Fin (n+1)).succ) ⊕ Fin (s (0 : Fin (n+1)).succ)) ℂ :=
    Matrix.fromBlocks (T 0 a b) 0 0 (U 0 a b)
  change W (finSumFinEquiv.symm (x.natAdd (r 0)))
    (finSumFinEquiv.symm (y.natAdd (r (0 : Fin (n+1)).succ))) = _
  simp only [W, finSumFinEquiv_symm_apply_natAdd]
  rfl

set_option maxHeartbeats 800000 in
/-- The open contraction of block-diagonal site factors has the original
open contractions as its diagonal blocks and zero cross blocks. -/
theorem mpoOpen_blockFactors {n d : ℕ} {r s : Fin (n+1) → ℕ}
    (T : MpoFactors n d r) (U : MpoFactors n d s) (a : Fin n → Fin d × Fin d) :
    (∀ u : Fin (r 0), ∀ v : Fin (r (Fin.last n)),
      mpoOpenMatrix n d (fun i => r i + s i) (mpoBlockFactors T U)
        (a,u.castAdd (s 0)) (v.castAdd (s (Fin.last n))) = mpoOpenMatrix n d r T (a,u) v) ∧
    (∀ u : Fin (r 0), ∀ v : Fin (s (Fin.last n)),
      mpoOpenMatrix n d (fun i => r i + s i) (mpoBlockFactors T U)
        (a,u.castAdd (s 0)) (v.natAdd (r (Fin.last n))) = 0) ∧
    (∀ u : Fin (s 0), ∀ v : Fin (r (Fin.last n)),
      mpoOpenMatrix n d (fun i => r i + s i) (mpoBlockFactors T U)
        (a,u.natAdd (r 0)) (v.castAdd (s (Fin.last n))) = 0) ∧
    (∀ u : Fin (s 0), ∀ v : Fin (s (Fin.last n)),
      mpoOpenMatrix n d (fun i => r i + s i) (mpoBlockFactors T U)
        (a,u.natAdd (r 0)) (v.natAdd (r (Fin.last n))) = mpoOpenMatrix n d s U (a,u) v) := by
  induction n with
  | zero =>
      refine ⟨?_, ?_, ?_, ?_⟩ <;> intro u v <;>
        simp [mpoOpenMatrix, ← finSumFinEquiv_apply_left, ← finSumFinEquiv_apply_right]
  | succ n ih =>
      let r' : Fin (n+1) → ℕ := fun i => r i.succ
      let s' : Fin (n+1) → ℕ := fun i => s i.succ
      let T' : MpoFactors n d r' := fun i => T i.succ
      let U' : MpoFactors n d s' := fun i => U i.succ
      let a' (i : Fin n) := a i.succ
      obtain ⟨hll, hlr, hrl, hrr⟩ := ih T' U' a'
      have hTail : (fun i : Fin n => mpoBlockFactors T U i.succ) = mpoBlockFactors T' U' := rfl
      refine ⟨?_, ?_, ?_, ?_⟩ <;> intro u v <;>
        simp only [mpoOpenMatrix, hTail]
      all_goals rw [Fin.sum_univ_add]
      · calc
          _ = _ + (0 : ℂ) := by
            apply congrArg₂ (· + ·)
            · refine Finset.sum_congr rfl fun j _ => ?_
              exact congrArg₂ (· * ·) (block_head_ll T U _ _ u j) (hll j v)
            · refine Finset.sum_eq_zero fun j _ => ?_
              exact (congrArg (fun z : ℂ => z * _) (block_head_lr T U _ _ u j)).trans (zero_mul _)
          _ = _ := add_zero _
      · calc
          _ = (0 : ℂ) + 0 := by
            apply congrArg₂ (· + ·)
            · refine Finset.sum_eq_zero fun j _ => ?_
              exact (congrArg (fun z : ℂ => _ * z) (hlr j v)).trans (mul_zero _)
            · refine Finset.sum_eq_zero fun j _ => ?_
              exact (congrArg (fun z : ℂ => z * _) (block_head_lr T U _ _ u j)).trans (zero_mul _)
          _ = _ := add_zero _
      · calc
          _ = (0 : ℂ) + 0 := by
            apply congrArg₂ (· + ·)
            · refine Finset.sum_eq_zero fun j _ => ?_
              exact (congrArg (fun z : ℂ => z * _) (block_head_rl T U _ _ u j)).trans (zero_mul _)
            · refine Finset.sum_eq_zero fun j _ => ?_
              exact (congrArg (fun z : ℂ => _ * z) (hrl j v)).trans (mul_zero _)
          _ = _ := add_zero _
      · calc
          _ = (0 : ℂ) + _ := by
            apply congrArg₂ (· + ·)
            · refine Finset.sum_eq_zero fun j _ => ?_
              exact (congrArg (fun z : ℂ => z * _) (block_head_rl T U _ _ u j)).trans (zero_mul _)
            · refine Finset.sum_congr rfl fun j _ => ?_
              exact congrArg₂ (· * ·) (block_head_rr T U _ _ u j) (hrr j v)
          _ = _ := zero_add _

end QatlibQuantumMeasurement.Papers.MpoTomog24
