import QatlibQuantumMeasurement.Papers.Li23.Purification
import QatlibQuantumMeasurement.Papers.LocalSICTomo24.PhysicalDensity
import QatlibQuantumMeasurement.Papers.Norkin24.QuadraticError
import QatlibQuantumMeasurement.Papers.Sugiyama13.Confidence

open QatlibQuantumMeasurement.Papers Matrix
open scoped ComplexOrder

#check LocalSICTomo24.sum_sicWeight
#check LocalSICTomo24.sum_wordEffect
#check LocalSICTomo24.mpdo_density_eq_reduced
#check LocalSICTomo24.mpdo_densityTrace_amplitudes
#check LocalSICTomo24.mpdo_born_im_zero
#check Sugiyama13.enm_error_measure_le
#check Sugiyama13.enm_subgaussian_error_le
#check Norkin24.centered_quadratic_expansion
#check Norkin24.frequency_covariance_contraction
#check Li23.purifiedState_physical

open LocalSICTomo24 in
example (C : List (Fin 2 → Bool → Matrix (Fin 2) (Fin 2) ℂ))
    (hn : (densityOperator (C.map mpdoTensor)).trace = 1)
    (w : Fin (C.map mpdoTensor).length → Fin 4) :
    chainMass 1 (C.map mpdoTensor) w =
      (densityOperator (C.map mpdoTensor) * wordEffect w).trace.re :=
  mpdo_chainMass_eq_born C hn w

open LocalSICTomo24 in
example (w : Fin 2 → Fin 4) : (wordEffect w).PosSemidef :=
  wordEffect_posSemidef w
