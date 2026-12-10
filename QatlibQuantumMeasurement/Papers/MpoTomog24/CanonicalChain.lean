module

public import QatlibQuantumMeasurement.Papers.MpoTomog24.CanonicalSite
public import QatlibQuantumMeasurement.Papers.MpoTomog24.OpenChainNorm

/-! Sweep a square transfer matrix along the actual MPO contraction. -/

public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.MpoTomog24

private noncomputable def transferFirst {n d : ℕ} {r : Fin (n+2) → ℕ}
    (C : Matrix (Fin (r 0)) (Fin (r 0)) ℂ) (T : MpoFactors (n+1) d r) :
    MpoFactors (n+1) d r :=
  Fin.cons (fun i j a b => ∑ u : Fin (r 0), C a u * T 0 i j u b) (fun i => T i.succ)

private theorem suffix_transferFirst {n d : ℕ} {r : Fin (n+2) → ℕ}
    (C : Matrix (Fin (r 0)) (Fin (r 0)) ℂ) (T : MpoFactors (n+1) d r) :
    mpoSuffixColumns (mpoOpenMatrix (n+1) d r (transferFirst C T)) =
      C * mpoSuffixColumns (mpoOpenMatrix (n+1) d r T) := by
  ext u col
  rcases col with ⟨a,v⟩
  let suffix (k : Fin (r (0 : Fin (n+1)).succ)) : ℂ :=
    mpoOpenMatrix n d (fun i => r i.succ) (fun i => T i.succ) ((fun i => a i.succ), k) v
  change (∑ k, (∑ j : Fin (r 0), C u j * T 0 (a 0).1 (a 0).2 j k) * suffix k) =
    ∑ j : Fin (r 0), C u j * ∑ k, T 0 (a 0).1 (a 0).2 j k * suffix k
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

private theorem open_succ_apply {n d : ℕ} {r : Fin (n+2) → ℕ}
    (T : MpoFactors (n+1) d r) (a : Fin (n+1) → Fin d × Fin d)
    (u : Fin (r 0)) (v : Fin (r (Fin.last (n+1)))) :
    mpoOpenMatrix (n+1) d r T (a,u) v =
      (unfoldSite (T 0) * mpoSuffixColumns
        (mpoOpenMatrix n d (fun i => r i.succ) (fun i => T i.succ)))
        (a 0,u) ((fun i => a i.succ),v) := rfl

set_option maxHeartbeats 800000 in

/-- Every open MPO has a left-canonical representation on the same bond
profile, with the terminal Frobenius norm equal to the full contraction norm. -/
theorem exists_mpoOpen_left_canonical {n d : ℕ} (hn : 0 < n) (r : Fin (n+1) → ℕ)
    (T : MpoFactors n d r) :
    ∃ S : MpoFactors n d r, mpoOpenMatrix n d r S = mpoOpenMatrix n d r T ∧
      (∀ i : Fin n, (i : ℕ) + 1 < n → spectralUnfold (unfoldSite (S i)) ≤ 1) ∧
      (∀ i : Fin n, (i : ℕ) + 1 = n →
        frobeniusUnfold (unfoldSite (S i)) = frobeniusUnfold (mpoOpenMatrix n d r T)) := by
  induction n with
  | zero => exact (Nat.lt_irrefl 0 hn).elim
  | succ n ih =>
      cases n with
      | zero =>
          refine ⟨T, rfl, ?_, ?_⟩
          · intro i hi
            omega
          · intro i _
            rw [Fin.eq_zero i, frobeniusUnfold_open_one]
      | succ n =>
          let s : Fin (n+2) → ℕ := fun i => r i.succ
          let U : MpoFactors (n+1) d s := fun i => T i.succ
          obtain ⟨Q, C, hQC, hQ, hC⟩ := exists_canonical_site_factor (unfoldSite (T 0))
          let V : MpoFactors (n+1) d s := transferFirst C U
          obtain ⟨W, hVW, hWspec, hWfrob⟩ := ih (by positivity) s V
          let S : MpoFactors (n+2) d r := Fin.cons (unfoldSite.symm Q) W
          have hV : mpoSuffixColumns (mpoOpenMatrix (n+1) d s V) =
              C * mpoSuffixColumns (mpoOpenMatrix (n+1) d s U) := suffix_transferFirst C U
          have htransfer : mpoSuffixColumns (mpoOpenMatrix (n+1) d s W) =
              C * mpoSuffixColumns (mpoOpenMatrix (n+1) d s U) := by
            rw [hVW]
            exact hV
          have htailNorm : frobeniusUnfold (mpoOpenMatrix (n+1) d s V) =
              frobeniusUnfold (mpoOpenMatrix (n+2) d r T) := by
            rw [← frobeniusUnfold_mpoSuffixColumns (mpoOpenMatrix (n+1) d s V), hV]
            exact (hC (mpoSuffixColumns (mpoOpenMatrix (n+1) d s U))).trans
              (frobeniusUnfold_open_succ T).symm
          refine ⟨S, ?_, ?_, ?_⟩
          · ext p v
            rcases p with ⟨a,u⟩
            rw [open_succ_apply S, open_succ_apply T]
            have hhead : unfoldSite (S 0) = Q := by simp only [S, Fin.cons_zero, Equiv.apply_symm_apply]
            rw [hhead]
            change (Q * mpoSuffixColumns (mpoOpenMatrix (n+1) d s W)) (a 0,u) ((fun i => a i.succ),v) =
              (unfoldSite (T 0) * mpoSuffixColumns (mpoOpenMatrix (n+1) d s U)) (a 0,u) ((fun i => a i.succ),v)
            rw [htransfer, ← Matrix.mul_assoc, hQC]
          · intro i
            refine Fin.cases ?_ (fun j => ?_) i
            · intro _
              simpa only [S, Fin.cons_zero, Equiv.apply_symm_apply] using hQ
            · intro hj
              have hj' : (j : ℕ) + 1 < n+1 := by
                change (j : ℕ) + 1 + 1 < n+2 at hj
                omega
              exact hWspec j hj'
          · intro i
            refine Fin.cases ?_ (fun j => ?_) i
            · intro hi
              change 0 + 1 = n+2 at hi
              omega
            · intro hj
              have hj' : (j : ℕ) + 1 = n+1 := by
                change (j : ℕ) + 1 + 1 = n+2 at hj
                omega
              exact (hWfrob j hj').trans htailNorm

/-- For an MPO of Frobenius norm at most one, the same bonds admit a
representation whose actual site norms are at most one. -/
theorem exists_mpo_unit_factors {n d : ℕ} (hn : 0 < n) {r : Fin (n+1) → ℕ}
    (T : MpoFactors n d r) (hleft : r 0 = 1) (hright : r (Fin.last n) = 1)
    (hT : frobeniusUnfold (mpoMatrix T) ≤ 1) :
    ∃ S : MpoFactors n d r, mpoMatrix S = mpoMatrix T ∧ ∀ i, mpoFactorNorm i (S i) ≤ 1 := by
  obtain ⟨S, hS, hspec, hfrob⟩ := exists_mpoOpen_left_canonical hn r T
  refine ⟨S, mpoMatrix_eq_of_open_eq S T hleft hright hS, fun i => ?_⟩
  by_cases hi : (i : ℕ) + 1 = n
  · rw [mpoFactorNorm, ite_eq_left hi, hfrob i hi, frobeniusUnfold_open_eq_mpo T hleft hright]
    exact hT
  · rw [mpoFactorNorm, ite_eq_right hi]
    exact hspec i (by omega)

end QatlibQuantumMeasurement.Papers.MpoTomog24
