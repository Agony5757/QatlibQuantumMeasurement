module

public import QatlibQuantumMeasurement.Papers.LocalSICTomo24.TraceDeriv
public import Mathlib.Data.List.OfFn

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.LocalSICTomo24

open Matrix

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Frozen interface: replace the factor at site `r` of the ordered product. -/
noncomputable def siteReplace {N : ℕ} (A : Fin N → Matrix I I ℂ) (r : Fin N)
    (D : Matrix I I ℂ) : Matrix I I ℂ :=
  (List.ofFn (Function.update A r D)).prod

/-- Splitting the ordered product at the last site. -/
lemma siteReplace_last {n : ℕ} (A : Fin (n + 1) → Matrix I I ℂ) (M : Matrix I I ℂ) :
    siteReplace A (Fin.last n) M
      = (List.ofFn (fun k : Fin n => A k.castSucc)).prod * M := by
  unfold siteReplace
  conv_lhs => rw [List.ofFn_succ']
  rw [List.concat_eq_append, List.prod_append, List.prod_singleton, Function.update_self]
  congr 1
  apply congrArg (fun f : Fin n → Matrix I I ℂ => (List.ofFn f).prod)
  funext k
  exact Function.update_of_ne (Fin.castSucc_ne_last k) _ _

/-- Splitting the ordered product at a non-last site. -/
lemma siteReplace_castSucc {n : ℕ} (A : Fin (n + 1) → Matrix I I ℂ) (r' : Fin n)
    (M : Matrix I I ℂ) :
    siteReplace A r'.castSucc M
      = siteReplace (fun k : Fin n => A k.castSucc) r' M * A (Fin.last n) := by
  unfold siteReplace
  conv_lhs => rw [List.ofFn_succ']
  rw [List.concat_eq_append, List.prod_append, List.prod_singleton]
  have hlast : Function.update A r'.castSucc M (Fin.last n) = A (Fin.last n) :=
    Function.update_of_ne (Fin.castSucc_ne_last r').symm _ _
  rw [hlast]
  congr 1
  apply congrArg (fun f : Fin n → Matrix I I ℂ => (List.ofFn f).prod)
  funext k
  by_cases hk : k = r'
  · subst hk
    simp
  · rw [Function.update_of_ne (fun h => hk (Fin.castSucc_inj.mp h)),
      Function.update_of_ne hk]

omit [DecidableEq I] in
/-- Entrywise derivative of a constant left factor times a varying right factor. -/
lemma hasDerivAt_const_mul_entry (P : Matrix I I ℂ) {Q : ℝ → Matrix I I ℂ}
    {Q' : Matrix I I ℂ} (hQ : ∀ i j, HasDerivAt (fun u => Q u i j) (Q' i j) 0)
    (i j : I) :
    HasDerivAt (fun u => (P * Q u) i j) ((P * Q') i j) 0 := by
  simp only [Matrix.mul_apply]
  exact HasDerivAt.fun_sum fun k _ => (hQ k j).const_mul (P i k)

omit [DecidableEq I] in
/-- Entrywise derivative of a varying left factor times a constant right factor. -/
lemma hasDerivAt_mul_const_entry (Q : Matrix I I ℂ) {P : ℝ → Matrix I I ℂ}
    {P' : Matrix I I ℂ} (hP : ∀ i j, HasDerivAt (fun u => P u i j) (P' i j) 0)
    (i j : I) :
    HasDerivAt (fun u => (P u * Q) i j) ((P' * Q) i j) 0 := by
  simp only [Matrix.mul_apply]
  exact HasDerivAt.fun_sum fun k _ => (hP i k).mul_const (Q k j)

/-- Entrywise derivative under `siteReplace`, by induction on `N` and
splitting the site `r` with `Fin.lastCases`. -/
theorem hasDerivAt_siteReplace (N : ℕ) :
    ∀ (A : Fin N → Matrix I I ℂ) (r : Fin N) (D : Matrix I I ℂ)
      (X : ℝ → Matrix I I ℂ),
      (∀ i j, HasDerivAt (fun u => X u i j) (D i j) 0) →
      ∀ i j, HasDerivAt (fun u => siteReplace A r (X u) i j)
        (siteReplace A r D i j) 0 := by
  induction N with
  | zero =>
      intro A r D X hX i j
      exact Fin.elim0 r
  | succ n ih =>
      intro A r D X hX
      refine Fin.lastCases ?_ ?_ r
      · intro i j
        have hfun : (fun u => siteReplace A (Fin.last n) (X u) i j)
            = fun u =>
              ((List.ofFn (fun k : Fin n => A k.castSucc)).prod * X u) i j := by
          funext u
          rw [siteReplace_last]
        rw [hfun, siteReplace_last A D]
        exact hasDerivAt_const_mul_entry
          ((List.ofFn (fun k : Fin n => A k.castSucc)).prod) hX i j
      · intro r' i j
        have hfun : (fun u => siteReplace A r'.castSucc (X u) i j)
            = fun u =>
              (siteReplace (fun k : Fin n => A k.castSucc) r' (X u)
                * A (Fin.last n)) i j := by
          funext u
          rw [siteReplace_castSucc]
        rw [hfun, siteReplace_castSucc A r' D]
        exact hasDerivAt_mul_const_entry (A (Fin.last n))
          (fun i j => ih (fun k : Fin n => A k.castSucc) r' D X hX i j) i j

/-- Trace corollary: the trace inherits the entrywise derivative. -/
theorem hasDerivAt_trace_siteReplace {N : ℕ} (A : Fin N → Matrix I I ℂ) (r : Fin N)
    (D : Matrix I I ℂ) (X : ℝ → Matrix I I ℂ)
    (hX : ∀ i j, HasDerivAt (fun u => X u i j) (D i j) 0) :
    HasDerivAt (fun u => (siteReplace A r (X u)).trace)
      (siteReplace A r D).trace 0 := by
  exact trace_hasDerivAt _ _ _ (hasDerivAt_siteReplace N A r D X hX)

end QatlibQuantumMeasurement.Papers.LocalSICTomo24
