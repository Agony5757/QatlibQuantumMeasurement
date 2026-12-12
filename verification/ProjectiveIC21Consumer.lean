module

import QatlibQuantumMeasurement.Papers.ProjectiveIC21.ReflectionBasis

open QatlibQuantumMeasurement.Papers.ProjectiveIC21

/-- Four qutrit settings that are jointly complete give nine independent operators. -/
example (M : Fin 4 → Setting 2) (hic : measured M = ⊤) :
    LinearIndependent ℂ (family M) := (unitary_basis M hic).1

/-- Three qutrit settings cannot be jointly complete. -/
example (M : Fin 3 → Setting 2) : measured M ≠ ⊤ := by
  intro h
  have hcount := setting_count (by decide) M h
  exact (by decide : ¬ 2 + 2 ≤ 3) hcount
