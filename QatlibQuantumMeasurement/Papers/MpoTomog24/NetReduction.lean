module

public import QatlibQuantumMeasurement.Papers.MpoTomog24.ConstrainedMPO
public import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Tactic.Linarith

/-! Reduction of a linear empirical score on admissible tensor factors to a
finite net, by replacing one site at a time as in Appendix C. -/

public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.MpoTomog24

private def siteProduct {n d : ℕ} {r : Fin (n + 1) → ℕ}
    (row col : Fin n → Fin d) (k : ∀ j, Fin (r j)) :
    MultilinearMap ℂ (fun i : Fin n =>
      Fin d → Fin d → Matrix (Fin (r i.castSucc)) (Fin (r i.succ)) ℂ) ℂ :=
  (MultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).compLinearMap fun i =>
    { toFun := fun T => T (row i) (col i) (k i.castSucc) (k i.succ)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private def mpoMultilinear {n d : ℕ} {r : Fin (n + 1) → ℕ} :
    MultilinearMap ℂ (fun i : Fin n =>
      Fin d → Fin d → Matrix (Fin (r i.castSucc)) (Fin (r i.succ)) ℂ)
      (Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) :=
  MultilinearMap.pi fun row => MultilinearMap.pi fun col =>
    ∑ k : (∀ j, Fin (r j)), siteProduct row col k

private theorem mpoMultilinear_apply {n d : ℕ} {r : Fin (n + 1) → ℕ}
    (T : MpoFactors n d r) : mpoMultilinear T = mpoMatrix T := by
  ext row col
  change (∑ k : (∀ j, Fin (r j)), siteProduct row col k) T =
    ∑ k : (∀ j, Fin (r j)), ∏ i, T i (row i) (col i) (k i.castSucc) (k i.succ)
  rw [_root_.sum_apply]
  exact Finset.sum_congr rfl fun _ _ => rfl

private theorem site_replacement_bound {n : ℕ} {E : Fin n → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    (f : MultilinearMap ℝ E ℝ) (P : ∀ i, E i → Prop) (X Y : ∀ i, E i)
    {ξ upper : ℝ} (hξ : 0 < ξ)
    (hX : ∀ i, P i (X i)) (hY : ∀ i, P i (Y i))
    (hclose : ∀ i, P i (ξ⁻¹ • (X i - Y i)))
    (hupper : ∀ T, (∀ i, P i (T i)) → f T ≤ upper) :
    f X ≤ f Y + (n : ℝ) * ξ * upper := by
  let mix (k : ℕ) (i : Fin n) : E i := if (i : ℕ) < k then Y i else X i
  have hm0 : mix 0 = X := by funext i; simp [mix]
  have hmn : mix n = Y := by funext i; simp [mix, i.isLt]
  have hstep (k : ℕ) (hk : k < n) : f (mix k) - f (mix (k + 1)) ≤ ξ * upper := by
    let i : Fin n := ⟨k, hk⟩
    let delta := ξ⁻¹ • (X i - Y i)
    have hi : (i : ℕ) = k := rfl
    have hleft : Function.update (mix k) i (X i) = mix k := by
      have he : mix k i = X i := by simp [mix, hi]
      rw [← he, Function.update_eq_self]
    have hright : Function.update (mix k) i (Y i) = mix (k + 1) := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [mix, hi]
      · rw [Function.update_of_ne hj]
        have hne : (j : ℕ) ≠ k := fun h => hj (Fin.ext (h.trans hi.symm))
        have ht : (j : ℕ) < k ↔ (j : ℕ) < k + 1 := by omega
        simp only [mix, ht]
    have hdelta : ξ • delta = X i - Y i := by
      dsimp [delta]
      rw [smul_smul, mul_inv_cancel₀ hξ.ne', one_smul]
    have hadm (j : Fin n) : P j (Function.update (mix k) i delta j) := by
      by_cases hj : j = i
      · subst j
        simpa only [Function.update_self] using hclose i
      · rw [Function.update_of_ne hj]
        dsimp [mix]
        split_ifs
        · exact hY j
        · exact hX j
    calc
      _ = f (Function.update (mix k) i (X i - Y i)) := by
        rw [f.map_update_sub, hleft, hright]
      _ = ξ * f (Function.update (mix k) i delta) := by
        rw [← smul_eq_mul, ← f.map_update_smul, hdelta]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hupper _ hadm) hξ.le
  have hbound : ∀ k ≤ n, f X ≤ f (mix k) + (k : ℝ) * ξ * upper := by
    intro k
    induction k with
    | zero => intro _; simp [hm0]
    | succ k ih =>
        intro hk
        have h₁ := ih (Nat.le_of_succ_le hk)
        have h₂ := hstep k (Nat.lt_of_succ_le hk)
        rw [Nat.cast_succ]
        linarith only [h₁, h₂]
  simpa only [hmn] using hbound n le_rfl

/-- At radius ξ with nξ = 1/2, a finite net of admissible factor tuples
controls the linear score on every admissible contracted matrix. -/
theorem mpo_net_factor_two {n d : ℕ} {r : Fin (n + 1) → ℕ} {W : Type*}
    (f : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ →ₗ[ℝ] ℝ)
    (P : ∀ i : Fin n,
      (Fin d → Fin d → Matrix (Fin (r i.castSucc)) (Fin (r i.succ)) ℂ) → Prop)
    (net : W → MpoFactors n d r) (X : MpoFactors n d r)
    {ξ upper : ℝ} (hξ : 0 < ξ) (hhalf : (n : ℝ) * ξ = 1 / 2)
    (hX : ∀ i, P i (X i)) (hnet : ∀ w i, P i (net w i))
    (hcover : ∀ T : MpoFactors n d r, (∀ i, P i (T i)) →
      ∃ w, ∀ i, P i (ξ⁻¹ • (T i - net w i)))
    (hbounded : BddAbove (f '' (mpoMatrix '' {T : MpoFactors n d r | ∀ i, P i (T i)})))
    (hnetUpper : ∀ w, f (mpoMatrix (net w)) ≤ upper) :
    f (mpoMatrix X) ≤ 2 * upper := by
  let values := f '' (mpoMatrix '' {T : MpoFactors n d r | ∀ i, P i (T i)})
  let F := f.compMultilinearMap ((mpoMultilinear (r := r) (d := d)).restrictScalars ℝ)
  have hF (T : MpoFactors n d r) : F T = f (mpoMatrix T) := by
    change f (mpoMultilinear T) = f (mpoMatrix T)
    rw [mpoMultilinear_apply]
  have hmem (T : MpoFactors n d r) (hT : ∀ i, P i (T i)) : f (mpoMatrix T) ∈ values :=
    ⟨mpoMatrix T, ⟨T, hT, rfl⟩, rfl⟩
  have hle (T : MpoFactors n d r) (hT : ∀ i, P i (T i)) : f (mpoMatrix T) ≤ sSup values :=
    le_csSup hbounded (hmem T hT)
  have hs : sSup values ≤ upper + (1/2 : ℝ) * sSup values := by
    apply csSup_le ⟨f (mpoMatrix X), hmem X hX⟩
    rintro _ ⟨_, ⟨T, hT, rfl⟩, rfl⟩
    obtain ⟨w, hw⟩ := hcover T hT
    have hf := site_replacement_bound F P T (net w) hξ hT (hnet w) hw
      (fun T hT => (hF T).le.trans (hle T hT))
    simp only [hF, hhalf] at hf
    linarith only [hf, hnetUpper w]
  linarith only [hle X hX, hs]

end QatlibQuantumMeasurement.Papers.MpoTomog24
