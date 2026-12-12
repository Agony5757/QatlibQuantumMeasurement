module

public import QatlibQuantumMeasurement.Papers.CavityWeak17.FockPostselection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.CavityWeak17

/-- One calibrated step of the recurrence using a known common overlap,
the current Fock coefficient and the measured weak value. -/
noncomputable def recoverSuccessor (α β current overlap value : ℂ) : ℂ :=
  (α * current - star (overlap * value / current)) / β

/-- Equation (7) gives the next coefficient when the common overlap, the
current coefficient and the successor coupling are all nonzero. -/
theorem recover_successor_eq {n : ℕ} (α β c : Fin (n + 1) → ℂ) (k : Fin n)
    (hOverlap : cavityOverlap α β c ≠ 0) (hc : c k.castSucc ≠ 0) (hβ : β k.succ ≠ 0) :
    recoverSuccessor (α k.castSucc) (β k.succ) (c k.castSucc)
      (cavityOverlap α β c) (cavityWeakValue α β c k.castSucc) = c k.succ := by
  unfold recoverSuccessor
  rw [cavityWeakValue_eval α β c k.castSucc hOverlap]
  have h :
      cavityOverlap α β c *
          (star (postselectionKet α β c k.castSucc) * c k.castSucc / cavityOverlap α β c) /
        c k.castSucc = star (postselectionKet α β c k.castSucc) := by
    field_simp
  rw [h, star_star, postselection_interior]
  field_simp
  ring

/-- The noiseless finite recurrence uniquely determines the full Fock ket
when the seed and common overlap are calibrated and all links are nonzero. -/
theorem recovery_unique {n : ℕ} (α β c c' : Fin (n + 1) → ℂ)
    (hSeed : c 0 = c' 0)
    (hOverlap : cavityOverlap α β c = cavityOverlap α β c')
    (hNonzero : cavityOverlap α β c ≠ 0)
    (hβ : ∀ k : Fin n, β k.succ ≠ 0) (hc : ∀ k : Fin n, c k.castSucc ≠ 0)
    (hData : ∀ k : Fin n, cavityWeakValue α β c k.castSucc = cavityWeakValue α β c' k.castSucc) :
    c = c' := by
  funext i
  refine Fin.induction hSeed (fun k hPrevious => ?_) i
  have hNonzero' : cavityOverlap α β c' ≠ 0 := hOverlap ▸ hNonzero
  have hc' : c' k.castSucc ≠ 0 := hPrevious ▸ (hc k)
  rw [← recover_successor_eq α β c k hNonzero (hc k) (hβ k),
    ← recover_successor_eq α β c' k hNonzero' hc' (hβ k),
    hPrevious, hOverlap, hData k]

end QatlibQuantumMeasurement.Papers.CavityWeak17
