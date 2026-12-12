import QatlibQuantumMeasurement.Papers.UlamGraph18.OneCardRecovery

open QatlibQuantumMeasurement.Papers.UlamGraph18

private def mask : Fin 2 → Bit := ![1,0]
private def edgePhase (x : Fin 2 → Bit) : Bit := quadraticPhase {(0,1)} x

example : card edgePhase mask ![1,0] 0 = 0 := by
  rw [card_formula]
  have h₀ : neighborPhase mask ![1,0] = 1 := by decide
  have h₁ : neighborPhase mask 0 = 0 := by decide
  rw [h₀, h₁, ite_eq_right (by decide)]

example :
    card (fun x => edgePhase x + neighborPhase mask x) mask = card edgePhase mask := by
  simpa only [one_mul] using card_neighbor_Z_invariant edgePhase mask 1

example (g : (Fin 2 → Bit) → Bit) (other : Fin 2 → Bit)
    (h : card edgePhase mask = card g other) : other 0 = 1 ∧ other 1 = 0 := by
  have recovered := neighbors_recover h
  rw [← recovered]
  exact ⟨rfl,rfl⟩
