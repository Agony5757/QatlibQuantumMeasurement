module

import QatlibQuantumMeasurement.Papers.JamesQubit01.TraceDesign

namespace QatlibQuantumMeasurement.Verification.JamesQubit01

open Matrix QatlibQuantumMeasurement.Papers.JamesQubit01
open scoped ComplexOrder

private def ket00 : Fin 4 → ℂ := Pi.single 0 1

private theorem ket00_normalized : star ket00 ⬝ᵥ ket00 = 1 := by
  simp [ket00, Pi.star_apply, dotProduct, Pi.single_apply]

private theorem count_on_ket00 (ψ : Fin 16 → Fin 4 → ℂ) (hfirst : ψ 0 = ket00) (N : ℝ) :
    idealCounts N ψ (projector ket00) 0 = (N : ℂ) := by
  simp [idealCounts, hfirst, response, projector, Matrix.vecMulVec_mulVec, ket00_normalized]

/-- The sixteen ideal counts of the computational state |00⟩ have first
count N if the first analyzer is |00⟩. The physical state is recovered
in any supplied complete design satisfying the source's rank condition. -/
theorem recoverComputationalState (Γ : Fin 16 → Operator) (ψ : Fin 16 → Fin 4 → ℂ)
    (hΓ : IsTraceBasis Γ) (hB : IsUnit (design Γ ψ).det) (hfirst : ψ 0 = ket00)
    {N : ℝ} (hN : 0 < N) :
    let ρ := projector ket00
    let data := idealCounts N ψ ρ
    (∀ ν, 0 ≤ data ν) ∧ data 0 = (N : ℂ) ∧
      reconstruct Γ ψ N data = ρ ∧ ρ.PosSemidef ∧ ρ.trace = 1 := by
  have hρ := projector_state ket00 ket00_normalized
  exact ⟨fun ν => idealCounts_nonneg ψ hN hρ.1 ν, count_on_ket00 ψ hfirst N,
    recover_state Γ ψ hΓ hB hN _, hρ.1, hρ.2.1⟩

end QatlibQuantumMeasurement.Verification.JamesQubit01
