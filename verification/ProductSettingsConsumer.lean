import QatlibQuantumMeasurement.Papers.CouplingQST20.ProductSettings

open QatlibQuantumMeasurement.Papers.CouplingQST20

private example (settings : Finset (Setting 2))
    (hcover : ∀ w : Word 2, ∃ s ∈ settings, Reads s w) : settings.card = 9 :=
  covering_card settings hcover

private example (axis : Fin 3) (s : Setting 2)
    (h : Reads s (fun _ => some axis)) : s 0 = axis ∧ s 1 = axis :=
  ⟨h 0 axis rfl, h 1 axis rfl⟩
