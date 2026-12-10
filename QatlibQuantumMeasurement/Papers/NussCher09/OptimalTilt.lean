module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import QatlibQuantumMeasurement.Papers.NussCher09.ClassicalRisk

@[expose] public section

open Set Filter
open scoped Topology

namespace QatlibQuantumMeasurement.Papers.NussCher09

private theorem derivative_nonneg_at_zero {f : ℝ → ℝ} {d : ℝ}
    (hmin : IsMinOn f (Icc 0 1) 0) (hd : HasDerivAt f d 0) : 0 ≤ d := by
  have ht : (1 : ℝ) ∈ posTangentConeAt (Icc 0 1) 0 := by
    rw [one_mem_posTangentConeAt_iff_frequently]
    have ht : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Icc 0 1 :=
      Icc_mem_nhdsGT_of_mem ⟨le_rfl, zero_lt_one⟩
    exact ht.frequently
  simpa using hmin.isLocalMinOn.hasFDerivWithinAt_nonneg hd.hasDerivWithinAt.hasFDerivWithinAt ht

private theorem derivative_nonpos_at_one {f : ℝ → ℝ} {d : ℝ}
    (hmin : IsMinOn f (Icc 0 1) 1) (hd : HasDerivAt f d 1) : d ≤ 0 := by
  have hmin' : IsMinOn (fun t : ℝ => f (1 - t)) (Icc 0 1) 0 := by
    intro x hx
    have hy : 1 - x ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩
    simpa using hmin hy
  have harg : HasDerivAt (fun t : ℝ => 1 - t) (-1) 0 := (hasDerivAt_id 0).const_sub 1
  have hd₁ : HasDerivAt f d (1 - (0 : ℝ)) := by simpa using hd
  have hd' : HasDerivAt (fun t : ℝ => f (1 - t)) (-d) 0 := by
    simpa [Function.comp_def] using hd₁.comp 0 harg
  exact neg_nonneg.mp (derivative_nonneg_at_zero hmin' hd')

variable {I : Type*} [Fintype I]

/-- The finite Chernoff moment on a positive alphabet. Restricting to the common
support allows this formula to extend continuously to both endpoints. -/
noncomputable def chernoffMass (p q : I → ℝ) (s : ℝ) : ℝ :=
  ∑ i, p i ^ (1 - s) * q i ^ s

/-- For strictly positive weights the derivative of the Chernoff moment is its
unnormalized tilted log-likelihood mean. -/
theorem hasDerivAt_chernoffMass (p q : I → ℝ) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (s : ℝ) : HasDerivAt (chernoffMass p q)
      (∑ i, (p i ^ (1 - s) * q i ^ s) * (Real.log (q i) - Real.log (p i))) s := by
  unfold chernoffMass
  apply HasDerivAt.fun_sum
  intro i _
  have hE : (fun t : ℝ => p i ^ (1 - t) * q i ^ t) =
      fun t => Real.exp (Real.log (p i) + t * (Real.log (q i) - Real.log (p i))) := by
    funext t
    rw [Real.rpow_def_of_pos (hp i), Real.rpow_def_of_pos (hq i), ← Real.exp_add]
    congr 1
    ring
  rw [hE, Real.rpow_def_of_pos (hp i), Real.rpow_def_of_pos (hq i), ← Real.exp_add]
  have hu := ((hasDerivAt_id s).mul_const (Real.log (q i) - Real.log (p i))).const_add (Real.log (p i))
  have hu' : HasDerivAt (fun t => Real.log (p i) + t * (Real.log (q i) - Real.log (p i)))
      (Real.log (q i) - Real.log (p i)) s := by simpa only [id_eq, one_mul] using hu
  convert hu'.exp using 1
  congr 2
  ring

/-- At a minimizer of the finite Chernoff moment on the closed interval,
the normalized tilted log-likelihood mean has the required endpoint signs. -/
theorem optimal_tilt_signs (p q : I → ℝ) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hmin : IsMinOn (chernoffMass p q) (Icc 0 1) s)
    (hM : 0 < chernoffMass p q s) :
    let m := (∑ i, (p i ^ (1 - s) * q i ^ s) * (Real.log (q i) - Real.log (p i))) /
      chernoffMass p q s
    s * m ≤ 0 ∧ -(1 - s) * m ≤ 0 := by
  let d := ∑ i, (p i ^ (1 - s) * q i ^ s) * (Real.log (q i) - Real.log (p i))
  have hd : HasDerivAt (chernoffMass p q) d s := hasDerivAt_chernoffMass p q hp hq s
  rcases eq_or_lt_of_le hs.1 with h | h₀
  · subst s
    have hm : 0 ≤ d / chernoffMass p q 0 := div_nonneg (derivative_nonneg_at_zero hmin hd) hM.le
    change 0 * (d / _) ≤ 0 ∧ -(1 - 0) * (d / _) ≤ 0
    simp [hm]
  · rcases eq_or_lt_of_le hs.2 with h | h₁
    · subst s
      have hm : d / chernoffMass p q 1 ≤ 0 := div_nonpos_of_nonpos_of_nonneg
        (derivative_nonpos_at_one hmin hd) hM.le
      change 1 * (d / _) ≤ 0 ∧ -(1 - 1) * (d / _) ≤ 0
      simp [hm]
    · have hz : d = 0 := (hmin.isLocalMin (Icc_mem_nhds h₀ h₁)).hasDerivAt_eq_zero hd
      change s * (d / _) ≤ 0 ∧ -(1 - s) * (d / _) ≤ 0
      simp [hz]

end QatlibQuantumMeasurement.Papers.NussCher09
