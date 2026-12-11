import QatlibQuantumMeasurement.Concepts.RectTraceNorm
import QatlibQuantumMeasurement.Papers.LocalMinimax26.RectAdjoint
import QatlibQuantumMeasurement.Papers.LocalSICTomo24.PhysicalBorn
import QatlibQuantumMeasurement.Papers.Sugiyama13.Projection
import QatlibQuantumMeasurement.Papers.Toth10.PauliCounts

open Matrix QatlibQuantumMeasurement
open scoped Matrix

#check Concepts.RectTraceNorm.traceNorm_rect_adjoint
#check Papers.LocalSICTomo24.sicWeight_factor
#check Papers.LocalSICTomo24.sicTensor_mpdo_factor
#check Papers.LocalSICTomo24.mpdo_chainMass_eq_wordMass
#check Papers.Sugiyama13.projection_nonexpansive_sq
#check Papers.Sugiyama13.exists_bounded_projection

example (P : Matrix (Fin 1) (Fin 1) ℂ) (B : Matrix (Fin 1) (Fin 2) ℂ)
    (Q : Matrix (Fin 2) (Fin 2) ℂ) :
    B.traceNorm ≤ (fromBlocks P B Bᴴ Q).traceNorm / 2 :=
  Papers.LocalMinimax26.traceNorm_rect_block_le_half P B Q

example (N : ℕ) : Fintype.card (Papers.Toth10.PauliMultiplicities N) = (N + 2).choose 2 :=
  Papers.Toth10.card_pauli_multiplicities N

open Papers.LocalSICTomo24 in
example (C : Fin 2 → Bool → Matrix (Fin 2) (Fin 2) ℂ) (m : Fin 4) :
    0 ≤ wordMass 1 [mpdoTensor C] (fun _ => m) :=
  mpdo_wordMass_nonneg [C] (fun _ => m)
