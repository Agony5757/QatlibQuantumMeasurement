module

public import QatlibQuantumMeasurement.Papers.MpoTomog24.RankClosure
public import QatlibQuantumMeasurement.Papers.MpoTomog24.StatisticalRate

/-! The actual low-bond constrained estimator under 2-design measurements,
with explicit constants and a dimension-dependent entropy term. -/

public section

set_option autoImplicit false

open scoped Matrix.Norms.Frobenius

namespace QatlibQuantumMeasurement.Papers.MpoTomog24

set_option maxHeartbeats 800000 in
/-- The two-design recovery bound uses only the actual low-bond constraint.
The pointwise 2rᵢ and 4rᵢ+1 caps for normalized differences and centered
coherence are constructed from the factors of the truth and the estimate. -/
theorem mpo_two_design_recovery {J : Type*} [Fintype J] [Nonempty J] [DecidableEq J]
    {n d R : ℕ} (hd : 0 < d) (hR₀ : 0 < R) (r : Fin (n+2) → ℕ)
    (hR : ∀ i, r i ≤ R)
    (A : J → Matrix (Fin (n+1) → Fin d) (Fin (n+1) → Fin d) ℂ)
    (hA : ∀ k, (A k).IsHermitian) (hDesign : UniformSecondMoment A)
    (c : ℝ) (hc : ∀ k, (A k).trace.re = c)
    (truth : Matrix (Fin (n+1) → Fin d) (Fin (n+1) → Fin d) ℂ)
    (htruth : truth ∈ mpoFeasible (n+1) d r)
    (p : J → ℝ) (hprob : p = fun k => born (A k) truth)
    (hp : ∀ k, 0 ≤ p k) (hp₁ : ∑ k, p k = 1) {M : ℕ} (hM : 0 < M)
    (estimate : (Fin M → J) → Matrix (Fin (n+1) → Fin d) (Fin (n+1) → Fin d) ℂ)
    (hadm : ∀ x, estimate x ∈ mpoFeasible (n+1) d r)
    (hfit : ∀ x, IsMinOn (fitLoss A (fun k => empiricalResidual p x k + p k))
      (mpoFeasible (n+1) d r) (estimate x))
    {pMin pMax B : ℝ} (hpMin : 0 < pMin) (hB : 0 ≤ B)
    (hlo : ∀ k, pMin ≤ p k) (hhi : ∀ k, p k ≤ pMax)
    (hcoherence : ∀ Y : Matrix (Fin (n+1) → Fin d) (Fin (n+1) → Fin d) ℂ,
      Y.IsHermitian → Y.trace = 0 → ‖Y‖ = 1 → HasMpoBondProfile (fun i => 4*r i+1) Y →
      ∀ k, |born (A k) Y| ≤ B)
    (hcount : 2 * pMax * mpoEntropy (n+1) d (2*R) * B^2 ≤
      (M : ℝ) * (Real.log 2)^2 * pMin^2 * designScale (Fin (n+1) → Fin d) J) :
    (∑ x : Fin M → J, if
      4 * Real.sqrt (8 * pMax * mpoEntropy (n+1) d (2*R) /
        ((M : ℝ) * designScale (Fin (n+1) → Fin d) J)) < ‖estimate x - truth‖
      then ∏ j, p (x j) else 0) ≤ Real.exp (-mpoEntropy (n+1) d (2*R)) := by
  classical
  let : Nonempty (Fin (n+1) → Fin d) := ⟨fun _ => ⟨0,hd⟩⟩
  let s := sumUnitProfile r r
  have hs (i : Fin (n+2)) : s i ≤ 2*R := by
    rw [two_mul]
    exact sumUnitProfile_le r r (by omega) hR hR i
  have hsPoint (i : Fin (n+2)) : s i ≤ 2*r i := by
    dsimp [s]
    by_cases hz : i = 0
    · rw [hz, sumUnitProfile_zero, htruth.1]
      decide
    by_cases hl : i = Fin.last (n+1)
    · rw [hl, sumUnitProfile_last, htruth.2.1]
      decide
    rw [sumUnitProfile_internal _ _ i hz hl, two_mul]
  obtain ⟨U, hU⟩ := htruth.2.2.2.2
  have hrepr (x : Fin M → J) :
      ∃ T : MpoFactors (n+1) d s,
        estimate x - truth = ‖estimate x - truth‖ • mpoMatrix T ∧
          ∀ i, mpoFactorNorm i (T i) ≤ 1 := by
    obtain ⟨V,hV⟩ := (hadm x).2.2.2.2
    simpa only [hU, hV] using exists_mpo_canonical_difference V U
  choose select hrep hselect using hrepr
  have hpoint (T : MpoFactors (n+1) d s) (_ : ∀ i, mpoFactorNorm i (T i) ≤ 1) (k : J) :
      born (A k) (unitCentered (mpoMatrix T)) ≤ B := by
    by_cases hZ : centeredHermitian (mpoMatrix T) = 0
    · simpa [unitCentered, hZ, born] using hB
    · let Y := unitCentered (mpoMatrix T)
      have hHerm : Y.IsHermitian := (centeredHermitian_isHermitian _).smul (by rfl)
      have hTrace : Y.trace = 0 := by
        simp [Y, unitCentered, Matrix.trace_smul, centeredHermitian_trace]
      have hnorm : ‖Y‖ = 1 := unitCentered_norm _ hZ
      have hCap : HasMpoBondProfile (fun i => 4*r i+1) Y :=
        (unitCentered_has_mpoBondProfile T).mono (fun i => by have := hsPoint i; omega)
      exact (le_abs_self _).trans (hcoherence Y hHerm hTrace hnorm hCap k)
  exact mpo_recovery_rate_with_factor_bounds (by omega) hd (by omega) r s hs A hA hDesign
    c hc truth htruth p hprob hp hp₁ hM estimate hadm hfit select hrep hselect
    (sumUnitProfile_zero r r) (sumUnitProfile_last r r) hpMin hB hlo hhi hpoint hcount

end QatlibQuantumMeasurement.Papers.MpoTomog24
