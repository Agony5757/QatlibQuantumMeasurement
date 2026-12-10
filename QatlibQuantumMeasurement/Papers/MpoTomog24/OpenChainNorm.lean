module

public import QatlibQuantumMeasurement.Papers.MpoTomog24.SiteContraction
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.NormNum

/-! Frobenius control along an MPO chain, with both endpoint bonds kept open. -/

public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.MpoTomog24

/-- Contract an MPO with its left and right endpoint bonds still open. -/
@[expose] noncomputable def mpoOpenMatrix : (n d : ℕ) → (r : Fin (n + 1) → ℕ) →
    MpoFactors n d r → Matrix ((Fin n → Fin d × Fin d) × Fin (r 0)) (Fin (r (Fin.last n))) ℂ
  | 0, _, _, _ => fun p v => if p.2 = v then 1 else 0
  | n+1, d, r, T => fun p v =>
      ∑ j : Fin (r (0 : Fin (n+1)).succ),
        T 0 (p.1 0).1 (p.1 0).2 p.2 j *
          mpoOpenMatrix n d (fun i => r i.succ) (fun i => T i.succ)
            ((fun i => p.1 i.succ), j) v

/-- Move the left bond to the row index and group suffix outcomes into columns. -/
@[expose] def mpoSuffixColumns {n d l r : ℕ}
    (S : Matrix ((Fin n → Fin d × Fin d) × Fin l) (Fin r) ℂ) :
    Matrix (Fin l) ((Fin n → Fin d × Fin d) × Fin r) ℂ :=
  fun u p => S (p.1, u) p.2

open scoped Matrix.Norms.Frobenius in
private theorem frobeniusUnfold_entry_equiv {U V W Z : Type*}
    [Fintype U] [Fintype V] [Fintype W] [Fintype Z]
    (A : Matrix U V ℂ) (B : Matrix W Z ℂ) (e : U × V ≃ W × Z)
    (he : ∀ p, A p.1 p.2 = B (e p).1 (e p).2) :
    frobeniusUnfold A = frobeniusUnfold B := by
  simp only [frobeniusUnfold, Matrix.frobenius_norm_def]
  congr 1
  calc
    _ = ∑ p : U × V, ‖A p.1 p.2‖ ^ (2 : ℝ) := (Fintype.sum_prod_type _).symm
    _ = ∑ p : W × Z, ‖B p.1 p.2‖ ^ (2 : ℝ) :=
      Fintype.sum_equiv e _ _ fun p => congrArg (fun x : ℂ => ‖x‖ ^ (2 : ℝ)) (he p)
    _ = _ := Fintype.sum_prod_type _

/-- Reshaping a suffix into columns preserves its Frobenius norm. -/
theorem frobeniusUnfold_mpoSuffixColumns {n d l r : ℕ}
    (S : Matrix ((Fin n → Fin d × Fin d) × Fin l) (Fin r) ℂ) :
    frobeniusUnfold (mpoSuffixColumns S) = frobeniusUnfold S :=
  frobeniusUnfold_entry_equiv _ _
    { toFun := fun p => ((p.2.1, p.1), p.2.2)
      invFun := fun p => (p.1.2, (p.1.1, p.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    (fun _ => rfl)

/-- The open contraction has the Frobenius norm of the first unfolding
multiplying the reshaped remaining chain. -/
theorem frobeniusUnfold_open_succ {n d : ℕ} {r : Fin (n+2) → ℕ}
    (T : MpoFactors (n+1) d r) :
    frobeniusUnfold (mpoOpenMatrix (n+1) d r T) =
      frobeniusUnfold (unfoldSite (T 0) *
        mpoSuffixColumns (mpoOpenMatrix n d (fun i => r i.succ) (fun i => T i.succ))) := by
  let e : (((Fin (n+1) → Fin d × Fin d) × Fin (r 0)) × Fin (r (Fin.last (n+1)))) ≃
      (((Fin d × Fin d) × Fin (r 0)) × ((Fin n → Fin d × Fin d) × Fin (r (Fin.last (n+1))))) :=
    { toFun := fun p => ((p.1.1 0, p.1.2), ((fun i => p.1.1 i.succ), p.2))
      invFun := fun q => ((Fin.cons q.1.1 q.2.1, q.1.2), q.2.2)
      left_inv := fun p => by
        rcases p with ⟨⟨a,b⟩,c⟩
        have h : Fin.cons (a 0) (fun i => a i.succ) = a := by
          funext i
          refine Fin.cases ?_ (fun j => ?_) i
          · simp
          · simp
        change ((Fin.cons (a 0) (fun i => a i.succ), b), c) = ((a,b),c)
        rw [h]
      right_inv := fun p => by simp }
  exact frobeniusUnfold_entry_equiv _ _ e (fun _ => rfl)

/-- A one-site contraction has the Frobenius norm of its only unfolding. -/
theorem frobeniusUnfold_open_one {d : ℕ} {r : Fin 2 → ℕ}
    (T : MpoFactors 1 d r) :
    frobeniusUnfold (mpoOpenMatrix 1 d r T) = frobeniusUnfold (unfoldSite (T 0)) := by
  let e : (((Fin 1 → Fin d × Fin d) × Fin (r 0)) × Fin (r (Fin.last 1))) ≃
      (((Fin d × Fin d) × Fin (r 0)) × Fin (r (Fin.last 1))) :=
    { toFun := fun p => ((p.1.1 0, p.1.2), p.2)
      invFun := fun p => ((fun _ => p.1.1, p.1.2), p.2)
      left_inv := fun p => by
        have hp : (fun _ : Fin 1 => p.1.1 0) = p.1.1 := by
          funext i
          simp [Fin.eq_zero i]
        simp [hp]
      right_inv := fun p => rfl }
  apply frobeniusUnfold_entry_equiv _ _ e
  intro p
  change (∑ j : Fin (r (Fin.last 1)),
    T 0 (p.1.1 0).1 (p.1.1 0).2 p.1.2 j *
      (if j = p.2 then (1 : ℂ) else 0)) = T 0 (p.1.1 0).1 (p.1.1 0).2 p.1.2 p.2
  simp [mul_ite]

/-- Interior spectral unit bounds and the terminal Frobenius bound give
unit Frobenius norm for the entire open contraction. -/
theorem frobeniusUnfold_open_chain_le {n d : ℕ} (hn : 0 < n) (r : Fin (n+1) → ℕ)
    (T : MpoFactors n d r) (hunit : ∀ i, mpoFactorNorm i (T i) ≤ 1) :
    frobeniusUnfold (mpoOpenMatrix n d r T) ≤ 1 := by
  induction n with
  | zero => exact (Nat.lt_irrefl 0 hn).elim
  | succ n ih =>
      cases n with
      | zero =>
          rw [frobeniusUnfold_open_one]
          simpa [mpoFactorNorm] using hunit (0 : Fin 1)
      | succ n =>
          have hH : spectralUnfold (unfoldSite (T 0)) ≤ 1 := by
            simpa [mpoFactorNorm] using hunit (0 : Fin (n+2))
          let s : Fin (n+2) → ℕ := fun i => r i.succ
          let S : MpoFactors (n+1) d s := fun i => T i.succ
          have hS (i : Fin (n+1)) : mpoFactorNorm i (S i) ≤ 1 := by
            simpa [mpoFactorNorm, S, Fin.val_succ, Nat.add_right_cancel_iff] using hunit i.succ
          have htail := ih (by positivity) s S hS
          rw [frobeniusUnfold_open_succ]
          refine (frobeniusUnfold_mul_le _ _).trans ?_
          rw [frobeniusUnfold_mpoSuffixColumns]
          change spectralUnfold (unfoldSite (T 0)) * frobeniusUnfold (mpoOpenMatrix (n+1) d s S) ≤ 1
          calc
            _ ≤ spectralUnfold (unfoldSite (T 0)) * 1 := by
              exact mul_le_mul_of_nonneg_left htail (by
                open scoped Matrix.Norms.L2Operator in
                exact norm_nonneg _)
            _ ≤ _ := by simpa only [mul_one] using hH

private theorem mpoOpenMatrix_path_sum {n d : ℕ} (r : Fin (n+1) → ℕ)
    (T : MpoFactors n d r) (a : Fin n → Fin d × Fin d) (u : Fin (r 0)) (v : Fin (r (Fin.last n))) :
    mpoOpenMatrix n d r T (a,u) v = ∑ k : (∀ j, Fin (r j)),
      if k 0 = u ∧ k (Fin.last n) = v then
        ∏ i, T i (a i).1 (a i).2 (k i.castSucc) (k i.succ) else 0 := by
  induction n with
  | zero =>
      rw [← (Fin.consEquiv (fun j : Fin 1 => Fin (r j))).sum_comp, Fintype.sum_prod_type]
      by_cases h : u = v
      · subst v
        simp [mpoOpenMatrix, Fin.consEquiv]
      · have hbad (x : Fin (r 0)) : ¬ (x = u ∧ x = v) :=
          fun hh => h (hh.1.symm.trans hh.2)
        simp [mpoOpenMatrix, Fin.consEquiv, h, hbad]
  | succ n ih =>
      let F (k : ∀ j : Fin (n+1), Fin (r j.succ)) : ℂ :=
        if k (Fin.last n) = v then
          T 0 (a 0).1 (a 0).2 u (k 0) *
            ∏ i : Fin n, T i.succ (a i.succ).1 (a i.succ).2 (k i.castSucc) (k i.succ)
        else 0
      have hpath : (∑ k : (∀ j, Fin (r j)),
          if k 0 = u ∧ k (Fin.last (n+1)) = v then
            ∏ i, T i (a i).1 (a i).2 (k i.castSucc) (k i.succ) else 0) = ∑ k, F k := by
        rw [← (Fin.consEquiv (fun j : Fin (n+2) => Fin (r j))).sum_comp, Fintype.sum_prod_type]
        simp_rw [Fin.consEquiv_apply, Fin.prod_univ_succ]
        change (∑ x : Fin (r 0), ∑ k : (∀ j : Fin (n+1), Fin (r j.succ)),
          if x = u ∧ k (Fin.last n) = v then
            T 0 (a 0).1 (a 0).2 x (k 0) *
              ∏ i : Fin n, T i.succ (a i.succ).1 (a i.succ).2 (k i.castSucc) (k i.succ)
          else 0) = _
        simp [F, ite_and, Finset.sum_ite_irrel]
      rw [hpath]
      simp only [mpoOpenMatrix]
      simp_rw [ih, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k (Fin.last n) = v
      · change (∑ x : Fin (r (0 : Fin (n+1)).succ), T 0 (a 0).1 (a 0).2 u x *
          (if k 0 = x ∧ k (Fin.last n) = v then
            ∏ i : Fin n, T i.succ (a i.succ).1 (a i.succ).2 (k i.castSucc) (k i.succ) else 0)) =
              (if k (Fin.last n) = v then _ else (0 : ℂ))
        simp only [hk, and_true, ite_true, mul_ite, mul_zero]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      · simp [F, hk]

/-- Summing an open contraction over the two boundary indices recovers the
unrestricted contraction in the existing MPO definition. -/
theorem mpoMatrix_eq_sum_open {n d : ℕ} {r : Fin (n+1) → ℕ} (T : MpoFactors n d r)
    (a b : Fin n → Fin d) :
    mpoMatrix T a b = ∑ u : Fin (r 0), ∑ v : Fin (r (Fin.last n)),
      mpoOpenMatrix n d r T ((fun i => (a i,b i)),u) v := by
  simp only [mpoOpenMatrix_path_sum]
  let F (u : Fin (r 0)) (v : Fin (r (Fin.last n))) (k : ∀ j, Fin (r j)) :=
    if k 0 = u ∧ k (Fin.last n) = v then ∏ i, T i (a i) (b i) (k i.castSucc) (k i.succ) else 0
  change mpoMatrix T a b = ∑ u, ∑ v, ∑ k, F u v k
  calc
    _ = ∑ k, ∑ u, ∑ v, F u v k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [F, ite_and, Finset.sum_ite_irrel]
    _ = ∑ u, ∑ k, ∑ v, F u v k := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private theorem fin_eq_of_card_one {m : ℕ} (hm : m = 1) (u v : Fin m) : u = v := by
  apply Fin.ext
  have hu : (u : ℕ) < 1 := u.isLt.trans_le (le_of_eq hm)
  have hv : (v : ℕ) < 1 := v.isLt.trans_le (le_of_eq hm)
  omega

private theorem mpoOpenMatrix_closed_entry {n d : ℕ} {r : Fin (n+1) → ℕ}
    (T : MpoFactors n d r) (hleft : r 0 = 1) (hright : r (Fin.last n) = 1)
    (a : Fin n → Fin d × Fin d) (u : Fin (r 0)) (v : Fin (r (Fin.last n))) :
    mpoOpenMatrix n d r T (a,u) v = mpoMatrix T (fun i => (a i).1) (fun i => (a i).2) := by
  rw [mpoOpenMatrix_path_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [ite_eq_left ⟨fin_eq_of_card_one hleft _ _, fin_eq_of_card_one hright _ _⟩]

/-- When the two boundary bonds have dimension one, the closed MPO is the
open matrix with its unique bond indices suppressed. -/
theorem frobeniusUnfold_open_eq_mpo {n d : ℕ} {r : Fin (n+1) → ℕ}
    (T : MpoFactors n d r) (hleft : r 0 = 1) (hright : r (Fin.last n) = 1) :
    frobeniusUnfold (mpoOpenMatrix n d r T) = frobeniusUnfold (mpoMatrix T) := by
  let u : Fin (r 0) := ⟨0, by simp [hleft]⟩
  let v : Fin (r (Fin.last n)) := ⟨0, by simp [hright]⟩
  let e : (((Fin n → Fin d × Fin d) × Fin (r 0)) × Fin (r (Fin.last n))) ≃
      ((Fin n → Fin d) × (Fin n → Fin d)) :=
    { toFun := fun p => ((fun i => (p.1.1 i).1), (fun i => (p.1.1 i).2))
      invFun := fun p => (((fun i => (p.1 i, p.2 i)), u), v)
      left_inv := fun p => by
        rcases p with ⟨⟨a,i⟩,j⟩
        simp [fin_eq_of_card_one hleft u i, fin_eq_of_card_one hright v j]
      right_inv := fun _ => rfl }
  apply frobeniusUnfold_entry_equiv _ _ e
  rintro ⟨⟨a,i⟩,j⟩
  exact mpoOpenMatrix_closed_entry T hleft hright a i j

/-- With dimension-one endpoints, equality of open contractions implies
equality of the closed MPO matrices. -/
theorem mpoMatrix_eq_of_open_eq {n d : ℕ} {r : Fin (n+1) → ℕ}
    (U T : MpoFactors n d r) (hleft : r 0 = 1) (hright : r (Fin.last n) = 1)
    (hopen : mpoOpenMatrix n d r U = mpoOpenMatrix n d r T) :
    mpoMatrix U = mpoMatrix T := by
  let u : Fin (r 0) := ⟨0, by simp [hleft]⟩
  let v : Fin (r (Fin.last n)) := ⟨0, by simp [hright]⟩
  ext a b
  let ab (i : Fin n) := (a i, b i)
  exact (mpoOpenMatrix_closed_entry U hleft hright ab u v).symm.trans
    ((congrArg (fun M => M (ab,u) v) hopen).trans (mpoOpenMatrix_closed_entry T hleft hright ab u v))

/-- The complete chain is Frobenius contractive under the paper's site bounds. -/
theorem mpoMatrix_norm_le_one {n d : ℕ} (hn : 0 < n) {r : Fin (n+1) → ℕ}
    (T : MpoFactors n d r) (hleft : r 0 = 1) (hright : r (Fin.last n) = 1)
    (hunit : ∀ i, mpoFactorNorm i (T i) ≤ 1) : frobeniusUnfold (mpoMatrix T) ≤ 1 := by
  rw [← frobeniusUnfold_open_eq_mpo T hleft hright]
  exact frobeniusUnfold_open_chain_le hn r T hunit

end QatlibQuantumMeasurement.Papers.MpoTomog24
