module

public import QatlibQuantumMeasurement.Papers.MpoTomog24.FactorCover
public import QatlibQuantumMeasurement.Papers.MpoTomog24.RecoveryFromNet

/-! Apply the constructed site covers to the high-probability constrained
estimator bound, with the number of net points already eliminated. -/

public section

set_option autoImplicit false

open scoped Matrix.Norms.Frobenius

namespace QatlibQuantumMeasurement.Papers.MpoTomog24

/-- The estimator tail with the explicit bond and chain-length entropy factor.
The normalized difference must admit factors in the indicated interior
spectral and terminal Frobenius balls. -/
theorem mpo_recovery_tail_with_cover_bound {J : Type*} [Fintype J] [Nonempty J] [DecidableEq J]
    {n d R : ℕ} (hn : 0 < n) (hd : 0 < d) (r s : Fin (n + 1) → ℕ)
    (hR : ∀ i, s i ≤ R)
    (A : J → Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)
    (hA : ∀ k, (A k).IsHermitian) (hDesign : UniformSecondMoment A)
    (c : ℝ) (hc : ∀ k, (A k).trace.re = c)
    (truth : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)
    (htruth : truth ∈ mpoFeasible n d r)
    (p : J → ℝ) (hprob : p = fun k => born (A k) truth)
    (hp : ∀ k, 0 ≤ p k) (hp₁ : ∑ k, p k = 1) {M : ℕ} (hM : 0 < M)
    (estimate : (Fin M → J) → Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)
    (hadm : ∀ x, estimate x ∈ mpoFeasible n d r)
    (hfit : ∀ x, IsMinOn (fitLoss A (fun k => empiricalResidual p x k + p k))
      (mpoFeasible n d r) (estimate x))
    (select : (Fin M → J) → MpoFactors n d s)
    (hrep : ∀ x, estimate x - truth = ‖estimate x - truth‖ • mpoMatrix (select x))
    (hselect : ∀ x i, mpoFactorNorm i (select x i) ≤ 1)
    (hunit : ∀ T : MpoFactors n d s, (∀ i, mpoFactorNorm i (T i) ≤ 1) → ‖mpoMatrix T‖ ≤ 1)
    {pMin pMax B τ : ℝ} (hpMin : 0 < pMin) (hB : 0 ≤ B) (hτ : 0 < τ)
    (hlo : ∀ k, pMin ≤ p k) (hhi : ∀ k, p k ≤ pMax)
    (hpoint : ∀ T : MpoFactors n d s, (∀ i, mpoFactorNorm i (T i) ≤ 1) →
      ∀ k, born (A k) (unitCentered (mpoMatrix T)) ≤ B)
    (hsmall : τ * B ≤ 2 * Real.log 2 * (pMin * designScale (Fin n → Fin d) J)) :
    (∑ x : Fin M → J, if 4 * τ / designScale (Fin n → Fin d) J < ‖estimate x - truth‖
      then ∏ j, p (x j) else 0) ≤
        (1 + 4 * (n : ℝ)) ^ (2 * n * d^2 * R^2) *
          Real.exp (-(M : ℝ) * τ^2 / (4 * (pMax * designScale (Fin n → Fin d) J))) := by
  classical
  obtain ⟨ε, C, hε, hhalf, hCunit, hcover, hcard⟩ := exists_mpo_half_cover (d := d) hn s hR
  let W := (i : Fin n) → ↥(C i)
  let net (w : W) : MpoFactors n d s := fun i => (w i).1
  have hnet (w : W) (i : Fin n) : mpoFactorNorm i (net w i) ≤ 1 :=
    hCunit i (w i).1 (w i).2
  have hε₀ : (0 : ℝ) < ε := by exact_mod_cast hε
  have htail := mpo_recovery_tail_of_net hd r s A hA hDesign c hc truth htruth p hprob
    hp hp₁ hM estimate hadm hfit (fun i t => mpoFactorNorm i t ≤ 1) select net hrep hε₀
    hhalf hselect hnet hcover hunit hpMin hB hτ hlo hhi (fun w => hpoint (net w) (hnet w)) hsmall
  have hW : (Fintype.card W : ℝ) ≤ (1 + 4 * (n : ℝ)) ^ (2 * n * d^2 * R^2) := by
    simp only [W, Fintype.card_pi, Nat.cast_prod, Fintype.card_coe]
    exact hcard
  exact htail.trans (mul_le_mul_of_nonneg_right hW (Real.exp_nonneg _))

end QatlibQuantumMeasurement.Papers.MpoTomog24
