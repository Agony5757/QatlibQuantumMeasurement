module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import QatlibQuantumMeasurement.Papers.LocalSICTomo24.FisherGram

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.LocalSICTomo24

open Finset

variable {M ι : Type*}

/-- Joint weight of the outcome `x` under `n` identical independent draws. -/
noncomputable def iidMass {n : ℕ} (P : M → ℝ) (x : Fin n → M) : ℝ :=
  ∏ i, P (x i)

/-- The product of nonnegative one-shot probabilities is nonnegative. -/
theorem iidMass_nonneg {n : ℕ} (P : M → ℝ) (hP : ∀ m, 0 ≤ P m) (x : Fin n → M) :
    0 ≤ iidMass P x :=
  Finset.prod_nonneg fun i _ => hP (x i)

/-- Joint score of the outcome `x`: scores add over identical independent
draws, since the log-likelihood of the joint weight is a sum. -/
noncomputable def iidScore {n : ℕ} (score : M → ι → ℝ) (x : Fin n → M) (α : ι) : ℝ :=
  ∑ i, score (x i) α

variable [Fintype M]

/-- A normalized one-shot weight produces a normalized joint weight. -/
theorem iidMass_sum {n : ℕ} (P : M → ℝ) (hP : ∑ m, P m = 1) :
    ∑ x : Fin n → M, iidMass P x = 1 := by
  unfold iidMass
  rw [← Fintype.prod_sum (fun (_ : Fin n) (m : M) => P m)]
  simp [hP]

/-- One coordinate against the joint weight. The `if`-updated factor function
puts the observable `g` on coordinate `i` and leaves every other coordinate
with the plain weight; the other coordinates then average to one, so the sum
collapses to the one-shot sum. -/
theorem sum_iidMass_mul {n : ℕ} (P : M → ℝ) (hP : ∑ m, P m = 1)
    (i : Fin n) (g : M → ℝ) :
    ∑ x : Fin n → M, iidMass P x * g (x i) = ∑ m, P m * g m := by
  classical
  have hpt : ∀ x : Fin n → M,
      iidMass P x * g (x i)
        = ∏ k, (if k = i then P (x k) * g (x k) else P (x k)) := by
    intro x
    have hw : iidMass P x = P (x i) * ∏ k ∈ univ.erase i, P (x k) := by
      unfold iidMass
      rw [← Finset.mul_prod_erase univ (fun k => P (x k)) (Finset.mem_univ i)]
    have hp : (∏ k : Fin n, (if k = i then P (x k) * g (x k) else P (x k)))
        = (P (x i) * g (x i)) * ∏ k ∈ univ.erase i, P (x k) := by
      rw [← Finset.mul_prod_erase univ
        (fun k => if k = i then P (x k) * g (x k) else P (x k)) (Finset.mem_univ i)]
      rw [ite_eq_left rfl]
      congr 1
      refine Finset.prod_congr rfl fun k hk => ?_
      exact ite_eq_right (Finset.mem_erase.mp hk).1
    rw [hw, hp]
    ring
  calc ∑ x : Fin n → M, iidMass P x * g (x i)
      = ∑ x : Fin n → M, ∏ k,
          (if k = i then P (x k) * g (x k) else P (x k)) :=
        Finset.sum_congr rfl fun x _ => hpt x
    _ = ∏ k, ∑ m, (if k = i then P m * g m else P m) :=
        (Fintype.prod_sum (fun k m => if k = i then P m * g m else P m)).symm
    _ = ∏ k, (if k = i then (∑ m, P m * g m) else (∑ m, P m)) := by
        refine Finset.prod_congr rfl fun k _ => ?_
        by_cases h : k = i
        · simp [h]
        · simp [h]
    _ = (∑ m, P m * g m) * ∏ k ∈ univ.erase i, (∑ m, P m) := by
        rw [← Finset.mul_prod_erase univ
          (fun k => if k = i then (∑ m, P m * g m) else (∑ m, P m))
          (Finset.mem_univ i)]
        rw [ite_eq_left rfl]
        congr 1
        refine Finset.prod_congr rfl fun k hk => ?_
        exact ite_eq_right (Finset.mem_erase.mp hk).1
    _ = ∑ m, P m * g m := by
        simp [hP]

/-- Two distinct coordinates against the joint weight factorize: the updated
factor function carries `a` on coordinate `i` and `b` on coordinate `j`, all
other coordinates keep the plain weight, and the product-of-sums expansion
splits the sum into the product of the two one-shot sums. -/
theorem sum_iidMass_mul_two {n : ℕ} (P : M → ℝ) (hP : ∑ m, P m = 1)
    {i j : Fin n} (hij : i ≠ j) (a b : M → ℝ) :
    ∑ x : Fin n → M, iidMass P x * a (x i) * b (x j)
      = (∑ m, P m * a m) * (∑ m, P m * b m) := by
  classical
  have hmem : j ∈ (univ : Finset (Fin n)).erase i :=
    Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
  have hpt : ∀ x : Fin n → M,
      iidMass P x * a (x i) * b (x j)
        = ∏ k, (if k = i then P (x k) * a (x k)
                else if k = j then P (x k) * b (x k) else P (x k)) := by
    intro x
    have hw : iidMass P x
        = P (x i) * (P (x j) * ∏ k ∈ (univ.erase i).erase j, P (x k)) := by
      unfold iidMass
      rw [← Finset.mul_prod_erase univ (fun k => P (x k)) (Finset.mem_univ i)]
      rw [← Finset.mul_prod_erase (univ.erase i) (fun k => P (x k)) hmem]
    have hp : (∏ k : Fin n, (if k = i then P (x k) * a (x k)
          else if k = j then P (x k) * b (x k) else P (x k)))
        = (P (x i) * a (x i)) * ((P (x j) * b (x j))
            * ∏ k ∈ (univ.erase i).erase j, P (x k)) := by
      rw [← Finset.mul_prod_erase univ
        (fun k => if k = i then P (x k) * a (x k)
                  else if k = j then P (x k) * b (x k) else P (x k))
        (Finset.mem_univ i)]
      rw [ite_eq_left rfl]
      rw [← Finset.mul_prod_erase (univ.erase i)
        (fun k => if k = i then P (x k) * a (x k)
                  else if k = j then P (x k) * b (x k) else P (x k)) hmem]
      rw [ite_eq_right (Ne.symm hij), ite_eq_left rfl]
      congr 2
      refine Finset.prod_congr rfl fun k hk => ?_
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      rw [ite_eq_right hki, ite_eq_right hkj]
    rw [hw, hp]
    ring
  calc ∑ x : Fin n → M, iidMass P x * a (x i) * b (x j)
      = ∑ x : Fin n → M, ∏ k, (if k = i then P (x k) * a (x k)
          else if k = j then P (x k) * b (x k) else P (x k)) :=
        Finset.sum_congr rfl fun x _ => hpt x
    _ = ∏ k, ∑ m, (if k = i then P m * a m
          else if k = j then P m * b m else P m) :=
        (Fintype.prod_sum (fun k m =>
          if k = i then P m * a m else if k = j then P m * b m else P m)).symm
    _ = ∏ k, (if k = i then (∑ m, P m * a m)
          else if k = j then (∑ m, P m * b m) else (∑ m, P m)) := by
        refine Finset.prod_congr rfl fun k _ => ?_
        by_cases hki : k = i
        · simp [hki]
        · by_cases hkj : k = j
          · simp [hkj]
          · simp [hki, hkj]
    _ = (∑ m, P m * a m) * ((∑ m, P m * b m)
          * ∏ k ∈ (univ.erase i).erase j, (∑ m, P m)) := by
        rw [← Finset.mul_prod_erase univ
          (fun k => if k = i then (∑ m, P m * a m)
                    else if k = j then (∑ m, P m * b m) else (∑ m, P m))
          (Finset.mem_univ i)]
        rw [ite_eq_left rfl]
        rw [← Finset.mul_prod_erase (univ.erase i)
          (fun k => if k = i then (∑ m, P m * a m)
                    else if k = j then (∑ m, P m * b m) else (∑ m, P m)) hmem]
        rw [ite_eq_right (Ne.symm hij), ite_eq_left rfl]
        congr 1
        congr 1
        refine Finset.prod_congr rfl fun k hk => ?_
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        rw [ite_eq_right hki, ite_eq_right hkj]
    _ = (∑ m, P m * a m) * (∑ m, P m * b m) := by
        simp [hP]

/-- Diagonal term: both scores sit on the same draw, so the sum is exactly the
one-shot Fisher entry. -/
theorem sum_iidMass_score_diag {n : ℕ} (P : M → ℝ) (hP : ∑ m, P m = 1)
    (score : M → ι → ℝ) (α β : ι) (i : Fin n) :
    ∑ x : Fin n → M, iidMass P x * score (x i) α * score (x i) β
      = fisherEntry P score α β := by
  simpa only [fisherEntry, mul_assoc] using
    (sum_iidMass_mul P hP i (fun m => score m α * score m β))

/-- Off-diagonal term: distinct draws are independent, so the double sum
factors, and centered scores kill the product. -/
theorem sum_iidMass_score_offdiag {n : ℕ} (P : M → ℝ) (hP : ∑ m, P m = 1)
    (score : M → ι → ℝ) (hcenter : ∀ α, ∑ m, P m * score m α = 0) (α β : ι) {i j : Fin n} (hij : i ≠ j) :
    ∑ x : Fin n → M, iidMass P x * score (x i) α * score (x j) β = 0 := by
  rw [sum_iidMass_mul_two P hP hij (fun m => score m α) (fun m => score m β)]
  rw [hcenter α, hcenter β, mul_zero]

/-- Exact Fisher scaling for identical independent draws.

Given a normalized one-shot weight and centered one-shot scores, the Fisher
entry of the `n`-fold product experiment is `n` times the one-shot entry.
This is the finite algebraic source of the sample-count factor in Eq. (12). -/
theorem fisherEntry_iid {n : ℕ} (P : M → ℝ) (hP : ∑ m, P m = 1)
    (score : M → ι → ℝ) (hcenter : ∀ α, ∑ m, P m * score m α = 0)
    (α β : ι) :
    fisherEntry (fun x : Fin n → M => iidMass P x)
        (fun x α => iidScore score x α) α β
      = n * fisherEntry P score α β := by
  classical
  have hexp : fisherEntry (fun x : Fin n → M => iidMass P x)
        (fun x α => iidScore score x α) α β
      = ∑ x : Fin n → M, ∑ i : Fin n, ∑ j : Fin n,
          iidMass P x * score (x i) α * score (x j) β := by
    unfold fisherEntry
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [iidScore]
    calc iidMass P x * (∑ i, score (x i) α) * (∑ j, score (x j) β)
        = (∑ i, iidMass P x * score (x i) α) * (∑ j, score (x j) β) := by
          rw [← Finset.mul_sum]
      _ = ∑ i, (iidMass P x * score (x i) α) * (∑ j, score (x j) β) := by
          rw [Finset.sum_mul]
      _ = ∑ i, ∑ j, iidMass P x * score (x i) α * score (x j) β := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
  have hswap : (∑ x : Fin n → M, ∑ i : Fin n, ∑ j : Fin n,
        iidMass P x * score (x i) α * score (x j) β)
      = ∑ i : Fin n, ∑ j : Fin n, ∑ x : Fin n → M,
        iidMass P x * score (x i) α * score (x j) β := by
    calc ∑ x : Fin n → M, ∑ i : Fin n, ∑ j : Fin n,
          iidMass P x * score (x i) α * score (x j) β
        = ∑ i : Fin n, ∑ x : Fin n → M, ∑ j : Fin n,
          iidMass P x * score (x i) α * score (x j) β :=
          Finset.sum_comm
      _ = ∑ i : Fin n, ∑ j : Fin n, ∑ x : Fin n → M,
          iidMass P x * score (x i) α * score (x j) β := by
          refine Finset.sum_congr rfl fun i _ => ?_
          exact Finset.sum_comm
  have hinner : ∀ i : Fin n, ∑ j : Fin n, ∑ x : Fin n → M,
        iidMass P x * score (x i) α * score (x j) β
      = fisherEntry P score α β := by
    intro i
    calc ∑ j : Fin n, ∑ x : Fin n → M,
          iidMass P x * score (x i) α * score (x j) β
        = ∑ j : Fin n, (if i = j then fisherEntry P score α β else 0) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases h : i = j
          · rw [← h]
            simpa using sum_iidMass_score_diag P hP score α β i
          · rw [ite_eq_right h]
            exact sum_iidMass_score_offdiag P hP score hcenter α β h
      _ = fisherEntry P score α β := by
          rw [Finset.sum_ite_eq]
          simp
  rw [hexp, hswap]
  calc ∑ i : Fin n, ∑ j : Fin n, ∑ x : Fin n → M,
        iidMass P x * score (x i) α * score (x j) β
      = ∑ _i : Fin n, fisherEntry P score α β :=
        Finset.sum_congr rfl fun i _ => hinner i
    _ = n * fisherEntry P score α β := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end QatlibQuantumMeasurement.Papers.LocalSICTomo24
