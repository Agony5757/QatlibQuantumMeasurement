import QatlibQuantumMeasurement.Papers.SelEffQST25.EntryClasses

open QatlibQuantumMeasurement.Papers.SelEffQST25
open scoped BigOperators

private example (mask : Bits 3) :
    Nat.card (EntryClass mask) = 8 ∧ Nat.card (PauliClass mask) = 8 :=
  ⟨card_entryClass mask, card_pauliClass mask⟩

private example :
    localMatrixUnit true false = (2 : ℂ)⁻¹ •
      (factorMatrix .x + (-Complex.I) • factorMatrix .y) := by
  exact local_unit_expansion true false

private example (i j : Bits 2) :
    matrixUnit (fun _ => true) (fun _ => false) i j =
      ∑ choice : Bits 2, ∏ q, axisTerm true false (choice q) (i q) (j q) :=
  tensor_unit_expansion (fun _ => true) (fun _ => false) i j

private example :
    pauliTensor (fun _ : Fin 2 => true) (fun _ => false) *
      pauliTensor (fun _ => true) (fun _ => true) =
    pauliTensor (fun _ => true) (fun _ => true) *
      pauliTensor (fun _ => true) (fun _ => false) :=
  commute_same_parity (fun _ : Fin 2 => true) (fun _ => false) (fun _ => true) (by decide)
