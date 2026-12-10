module

public import QatlibQuantumMeasurement.Papers.MpoTomog24.ConstrainedMPO

/-! Scaling, adjoints and the identity on actual matrix product operators. -/

public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.MpoTomog24

/-- Multiplying the first site's factors scales the contracted matrix without
changing the bond profile. -/
theorem exists_mpo_scale {n d : ℕ} {r : Fin (n+2) → ℕ}
    (c : ℂ) (T : MpoFactors (n+1) d r) :
    ∃ S : MpoFactors (n+1) d r, mpoMatrix S = c • mpoMatrix T := by
  let S : MpoFactors (n+1) d r := Fin.cons (c • T 0) (fun i => T i.succ)
  refine ⟨S, ?_⟩
  ext x y
  change (∑ k : (∀ j, Fin (r j)), ∏ i, S i (x i) (y i) (k i.castSucc) (k i.succ)) =
    c * ∑ k : (∀ j, Fin (r j)), ∏ i, T i (x i) (y i) (k i.castSucc) (k i.succ)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Fin.prod_univ_succ, S, Fin.cons_zero, Fin.cons_succ, Pi.smul_apply,
    Matrix.smul_apply, smul_eq_mul, mul_assoc]

/-- Adjoining the contracted matrix swaps each site's physical indices and
conjugates each factor entry, without changing any bond dimension. -/
theorem exists_mpo_adjoint {n d : ℕ} {r : Fin (n+1) → ℕ}
    (T : MpoFactors n d r) :
    ∃ S : MpoFactors n d r, mpoMatrix S = (mpoMatrix T).conjTranspose := by
  let S : MpoFactors n d r := fun i a b l j => star (T i b a l j)
  refine ⟨S, ?_⟩
  ext x y
  change (∑ k : (∀ j, Fin (r j)), ∏ i, star (T i (y i) (x i) (k i.castSucc) (k i.succ))) =
    star (∑ k : (∀ j, Fin (r j)), ∏ i, T i (y i) (x i) (k i.castSucc) (k i.succ))
  rw [star_sum]
  exact Finset.sum_congr rfl fun k _ => (star_prod _ _).symm

/-- The identity has an MPO representation with every bond of dimension one. -/
theorem exists_mpo_identity (n d : ℕ) :
    ∃ S : MpoFactors n d (fun _ => 1), mpoMatrix S = (1 : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) := by
  classical
  let S : MpoFactors n d (fun _ => 1) := fun _ a b _ _ => if a = b then 1 else 0
  refine ⟨S, ?_⟩
  ext x y
  simp only [mpoMatrix, S, Fintype.sum_unique, Matrix.one_apply]
  by_cases h : x = y
  · subst y
    simp
  · rw [ite_eq_right h]
    have hi : ∃ i, x i ≠ y i := by
      by_contra! hpoint
      exact h (funext hpoint)
    obtain ⟨i, hi⟩ := hi
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

end QatlibQuantumMeasurement.Papers.MpoTomog24
