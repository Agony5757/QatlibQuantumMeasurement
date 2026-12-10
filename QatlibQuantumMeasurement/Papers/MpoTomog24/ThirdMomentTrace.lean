module

public import QatlibQuantumMeasurement.Papers.MpoTomog24.PermutationTrace

/-! Explicit permutation traces for the two- and three-copy spherical moments. -/

public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.MpoTomog24

variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem perm_sum_step {n : ℕ} (f : Equiv.Perm (Fin (n+1)) → ℂ) :
    ∑ σ, f σ = ∑ q : Fin (n+1), ∑ τ : Equiv.Perm (Fin n), f (Equiv.Perm.decomposeFin.symm (q, τ)) := by
  rw [Finset.univ_perm_fin_succ, Finset.sum_map, Fintype.sum_prod_type]
  rfl

/-- A sum over two copies consists of the identity and the transposition. -/
theorem perm_sum_two (f : Equiv.Perm (Fin 2) → ℂ) :
    ∑ σ, f σ = f 1 + f (Equiv.swap 0 1) := by
  rw [perm_sum_step]
  simp only [Fintype.sum_unique]
  rw [show (default : Equiv.Perm (Fin 1)) = 1 from Subsingleton.elim _ _, Fin.sum_univ_two]
  simp only [Equiv.Perm.decomposeFin_symm_of_one, Equiv.swap_self]
  rfl

omit [DecidableEq I] in
private theorem permutationTrace_one_copy (A : Fin 1 → Matrix I I ℂ)
    (σ : Equiv.Perm (Fin 1)) : permutationTrace σ A = (A 0).trace := by
  rw [Subsingleton.elim σ (Equiv.Perm.decomposeFin.symm (0, 1)), permutationTrace_fixed_zero]
  simp [permutationTrace]

omit [DecidableEq I] in
private theorem permutationTrace_two_unit (A : Fin 2 → Matrix I I ℂ) :
    permutationTrace 1 A = (A 0).trace * (A 1).trace := by
  have h : Equiv.Perm.decomposeFin.symm ((0 : Fin 2), (1 : Equiv.Perm (Fin 1))) = 1 := by
    rw [Equiv.Perm.decomposeFin_symm_of_one, Equiv.swap_self]
    rfl
  rw [← h, permutationTrace_fixed_zero, permutationTrace_one_copy]
  rfl

omit [DecidableEq I] in
private theorem permutationTrace_two_swap (A : Fin 2 → Matrix I I ℂ) :
    permutationTrace (Equiv.swap 0 1) A = (A 1 * A 0).trace := by
  rw [← Equiv.Perm.decomposeFin_symm_of_one (1 : Fin 2)]
  change permutationTrace (Equiv.Perm.decomposeFin.symm (Fin.succ (0 : Fin 1), 1)) A = _
  rw [permutationTrace_splice_zero, permutationTrace_one_copy]
  simp only [Equiv.Perm.one_def, Equiv.refl_symm, Equiv.refl_apply, Function.update_self]
  rfl

omit [DecidableEq I] in
/-- Summing the two possible copy connections gives separate traces
and the trace of the product. -/
theorem two_copy_permutation_sum (A : Fin 2 → Matrix I I ℂ) :
    (∑ σ : Equiv.Perm (Fin 2), permutationTrace σ A) =
      (A 0).trace * (A 1).trace + (A 1 * A 0).trace := by
  rw [perm_sum_two, permutationTrace_two_unit, permutationTrace_two_swap]

/-- The nonvanishing three-copy traces for a traceless direction give
the variance identity of Appendix D. -/
theorem third_mixed_permutation_sum (X R : Matrix I I ℂ) (htr : X.trace = 0)
    (hRtr : R.trace = 1) :
    (∑ σ : Equiv.Perm (Fin 3), permutationTrace σ (Fin.cons R (fun _ => X))) =
      (X^2).trace + 2 * (X^2 * R).trace := by
  let A : Fin 3 → Matrix I I ℂ := Fin.cons R (fun _ => X)
  change (∑ σ : Equiv.Perm (Fin 3), permutationTrace σ A) = _
  rw [perm_sum_step, Fin.sum_univ_succ]
  simp_rw [Fin.sum_univ_two, perm_sum_two]
  simp only [Fin.succ_zero_eq_one]
  change permutationTrace (Equiv.Perm.decomposeFin.symm (0, 1)) A +
      permutationTrace (Equiv.Perm.decomposeFin.symm (0, Equiv.swap 0 1)) A +
      (permutationTrace (Equiv.Perm.decomposeFin.symm (Fin.succ (0 : Fin 2), 1)) A +
       permutationTrace (Equiv.Perm.decomposeFin.symm (Fin.succ (0 : Fin 2), Equiv.swap 0 1)) A +
       (permutationTrace (Equiv.Perm.decomposeFin.symm (Fin.succ (1 : Fin 2), 1)) A +
        permutationTrace (Equiv.Perm.decomposeFin.symm (Fin.succ (1 : Fin 2), Equiv.swap 0 1)) A)) = _
  rw [permutationTrace_fixed_zero, permutationTrace_fixed_zero]
  simp only [permutationTrace_splice_zero, permutationTrace_two_unit, permutationTrace_two_swap]
  simp [A, htr, hRtr, Equiv.Perm.one_def, pow_two]
  rw [show (2 : Fin 3) = (1 : Fin 2).succ by decide, Fin.cons_succ]
  simp only [Matrix.mul_assoc]
  have hCycle : (X * (R * X)).trace = (X * (X * R)).trace := by
    rw [← Matrix.mul_assoc X R X, Matrix.trace_mul_cycle, Matrix.mul_assoc]
  rw [hCycle]
  ring

end QatlibQuantumMeasurement.Papers.MpoTomog24
