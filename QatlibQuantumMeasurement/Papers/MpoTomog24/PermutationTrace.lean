module

public import QatlibQuantumMeasurement.Papers.MpoTomog24.TensorMoments

/-! Contract a permutation trace by deleting a vertex. A fixed vertex
contributes an ordinary trace, and a nonfixed vertex contracts its two edges. -/

public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.MpoTomog24

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
/-- A fixed first copy contributes an independent ordinary trace. -/
theorem permutationTrace_fixed_zero {n : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Fin (n+1) → Matrix I I ℂ) :
    permutationTrace (Equiv.Perm.decomposeFin.symm (0, σ)) A =
      (A 0).trace * permutationTrace σ (fun j => A j.succ) := by
  classical
  unfold permutationTrace
  rw [← (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n+1) => I)) _ _ (fun _ => rfl))]
  simp only [Fintype.sum_prod_type, Fin.consEquiv_apply, Fin.prod_univ_succ,
    Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_succ,
    Equiv.swap_self, Equiv.refl_apply, Fin.cons_zero, Fin.cons_succ, Matrix.trace, Matrix.diag]
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_mul]

omit [DecidableEq I] in
/-- A nonfixed first copy can be removed by multiplying its incident matrices. -/
theorem permutationTrace_splice_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) (q : Fin n)
    (A : Fin (n+1) → Matrix I I ℂ) :
    permutationTrace (Equiv.Perm.decomposeFin.symm (q.succ, σ)) A =
      permutationTrace σ
        (Function.update (fun j => A j.succ) (σ.symm q) (A (σ.symm q).succ * A 0)) := by
  classical
  unfold permutationTrace
  let pred := σ.symm q
  have hpred : σ pred = q := σ.apply_symm_apply q
  let S := (Finset.univ : Finset (Fin n)).erase pred
  rw [← (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n+1) => I)) _ _ (fun _ => rfl)),
    Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hother (i : I) (j : Fin n) (hj : j ∈ S) :
      A j.succ (x j)
        ((Fin.cons i x : Fin (n+1) → I) (Equiv.Perm.decomposeFin.symm (q.succ, σ) j.succ))
      = A j.succ (x j) (x (σ j)) := by
    have hneq : j ≠ pred := (Finset.mem_erase.mp hj).1
    have hσ : σ j ≠ q := fun h => hneq (σ.injective (h.trans hpred.symm))
    rw [Equiv.Perm.decomposeFin_symm_apply_succ,
      Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (fun h => hσ (Fin.succ_inj.mp h)),
      Fin.cons_succ]
  simp only [Fin.consEquiv_apply, Fin.prod_univ_succ]
  calc
    _ = ∑ i : I, (A pred.succ (x pred) i * A 0 i (x q)) *
          (∏ j ∈ S, A j.succ (x j) (x (σ j))) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ pred)]
      simp only [Equiv.Perm.decomposeFin_symm_apply_zero, Fin.cons_succ, Fin.cons_zero]
      have harg : Equiv.Perm.decomposeFin.symm (q.succ, σ) pred.succ = 0 := by
        rw [Equiv.Perm.decomposeFin_symm_apply_succ, hpred, Equiv.swap_apply_right]
      rw [harg, Fin.cons_zero]
      dsimp only [S] at hother
      rw [Finset.prod_congr rfl (hother i)]
      ring
    _ = ((A pred.succ * A 0) (x pred) (x q)) *
        (∏ j ∈ S, A j.succ (x j) (x (σ j))) := by
      rw [← Finset.sum_mul, Matrix.mul_apply]
    _ = _ := by
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ pred), Function.update_self, hpred]
      have hrest :
          (∏ j ∈ S, Function.update (fun j => A j.succ) pred (A pred.succ * A 0) j (x j) (x (σ j))) =
            ∏ j ∈ S, A j.succ (x j) (x (σ j)) := by
        refine Finset.prod_congr rfl fun j hj => ?_
        rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
      rw [show σ.symm q = pred from rfl, hrest]
      exact mul_comm _ _


omit [DecidableEq I] in
/-- If ordinary factors are closed under multiplication and may be combined
on either side of a single marked factor, a trace bound for both classes
bounds the entire permutation contraction. -/
theorem norm_permutationTrace_le_one {n : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Fin n → Matrix I I ℂ) (mark : Fin n → Bool)
    (S : Bool → Set (Matrix I I ℂ)) (hA : ∀ i, A i ∈ S (mark i))
    (hOne : ∀ i j, mark i = true → mark j = true → i = j)
    (hTrace : ∀ b, ∀ X ∈ S b, ‖X.trace‖ ≤ 1)
    (hMul : ∀ a b, (a = true → b ≠ true) → ∀ X ∈ S a, ∀ Y ∈ S b, X * Y ∈ S (a || b)) :
    ‖permutationTrace σ A‖ ≤ 1 := by
  classical
  induction n with
  | zero =>
    simp [permutationTrace]
  | succ n ih =>
    obtain ⟨⟨q, τ⟩, rfl⟩ := Equiv.Perm.decomposeFin.symm.surjective σ
    refine Fin.cases ?_ (fun q => ?_) q
    · rw [permutationTrace_fixed_zero, norm_mul]
      have hRest := ih τ (fun i => A i.succ) (fun i => mark i.succ) (fun i => hA i.succ)
        (fun i j hi hj => Fin.succ_inj.mp (hOne i.succ j.succ hi hj))
      calc
        _ ≤ 1 * ‖permutationTrace τ (fun i => A i.succ)‖ :=
          mul_le_mul_of_nonneg_right (hTrace _ _ (hA 0)) (norm_nonneg _)
        _ ≤ 1 := by simpa using hRest
    · rw [permutationTrace_splice_zero]
      let pred := τ.symm q
      let B := Function.update (fun j : Fin n => A j.succ) pred (A pred.succ * A 0)
      let mark' := Function.update (fun j : Fin n => mark j.succ) pred (mark pred.succ || mark 0)
      have hB (i : Fin n) : B i ∈ S (mark' i) := by
        by_cases hi : i = pred
        · subst i
          simp only [B, mark', Function.update_self]
          exact hMul _ _ (fun ha hb => Fin.succ_ne_zero _ (hOne pred.succ 0 ha hb))
            _ (hA pred.succ) _ (hA 0)
        · simpa only [B, mark', Function.update_of_ne hi] using hA i.succ
      have hOld (i : Fin n) (hi : mark' i = true) :
          ∃ j : Fin (n+1), mark j = true ∧ Fin.cases pred id j = i := by
        by_cases h : i = pred
        · subst i
          simp only [mark', Function.update_self, Bool.or_eq_true] at hi
          rcases hi with ha | hb
          · exact ⟨pred.succ, ha, rfl⟩
          · exact ⟨0, hb, rfl⟩
        · exact ⟨i.succ, by simpa only [mark', Function.update_of_ne h] using hi, rfl⟩
      have hUnique (i j : Fin n) (hi : mark' i = true) (hj : mark' j = true) : i = j := by
        obtain ⟨i₀, hi₀, hMapi⟩ := hOld i hi
        obtain ⟨j₀, hj₀, hMapj⟩ := hOld j hj
        rw [← hMapi, ← hMapj, hOne i₀ j₀ hi₀ hj₀]
      exact ih τ B mark' hB hUnique

end QatlibQuantumMeasurement.Papers.MpoTomog24
