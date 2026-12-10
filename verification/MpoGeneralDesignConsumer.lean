module

import QatlibQuantumMeasurement.Papers.MpoTomog24.GeneralDesignRecovery

open QatlibQuantumMeasurement.Papers.MpoTomog24
open scoped Matrix.Norms.Frobenius ComplexOrder

set_option autoImplicit false

private abbrev TwoQubitMatrix := Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ
private def unitBonds : Fin 3 → ℕ := fun _ => 1

/-- The two-qubit product-operator case exposes the same sample and order
conditions, with dimension four and coherence checked at bond cap five. -/
example {J : Type*} [Fintype J] [Nonempty J] [DecidableEq J]
    {t M : ℕ} (ht : 6 ≤ t) (hM : 0 < M)
    (P : J → TwoQubitMatrix) (hP : ∀ k, (P k).PosSemidef) (htr : ∀ k, (P k).trace = 1)
    (hDesign : UniformTensorMoments t P)
    (truth : TwoQubitMatrix) (hTruth : truth ∈ mpoFeasible 2 2 unitBonds) (hPSD : truth.PosSemidef)
    (estimate : (Fin M → J) → TwoQubitMatrix)
    (hAdm : ∀ x, estimate x ∈ mpoFeasible 2 2 unitBonds)
    (hFit : ∀ x, IsMinOn (fitLoss (sphericalEffect P)
      (fun k => empiricalResidual (fun j => born (sphericalEffect P j) truth) x k +
        born (sphericalEffect P k) truth))
      (mpoFeasible 2 2 unitBonds) (estimate x))
    {β : ℝ} (hβ : 0 ≤ β)
    (hCount : (2160 : ℝ)^2 * (768 * sphericalRecoveryScale 2 2 1) ≤ M)
    (hOrder : let δ := Real.sqrt (768 * sphericalRecoveryScale 2 2 1 / M)
      2*((3*δ/2)*β) ≤ ((t-6 : ℕ) : ℝ) * Real.log (1/(4*(3*δ/2))))
    (hCoherence : ∀ Y : TwoQubitMatrix,
      Y.IsHermitian → Y.trace = 0 → ‖Y‖ = 1 → HasMpoBondProfile (fun _ => 5) Y →
      ∀ k, |4 * born (P k) Y| ≤ β) :
    (∑ x : Fin M → J, if 6 * Real.sqrt (768 * sphericalRecoveryScale 2 2 1 / M) <
        ‖estimate x - truth‖ then ∏ j, born (sphericalEffect P (x j)) truth else 0) ≤
      Real.exp (-(32 * sphericalRecoveryScale 2 2 1)) := by
  refine mpo_general_design_sample_rate (n := 1) (d := 2) (R := 1) (by decide) (by decide)
    (by simp) ht hM unitBonds (fun _ => le_rfl) P hP htr hDesign truth hTruth hPSD
    estimate hAdm hFit hβ hCount hOrder ?_
  intro Y hY hYtr hn hCap k
  simpa [Fintype.card_fun, unitBonds] using hCoherence Y hY hYtr hn
    (by simpa [unitBonds] using hCap) k
