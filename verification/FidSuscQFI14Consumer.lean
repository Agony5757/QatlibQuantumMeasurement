module

import QatlibQuantumMeasurement.Papers.FidSuscQFI14.MainResults.DensityDerivative

set_option autoImplicit false
set_option warningAsError true

open QatlibQuantumMeasurement.Papers.FidSuscQFI14.MainResults

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

-- c005, e001. The printed entry is the sandwiched value and differs from the derivative.
example (overlap : QutritMatrix) :
    printedDerivativeEntry (varyingWeights 0) ![1, -1, 0] overlap 0 0 =
      (CFC.sqrt (varyingDensity 0) * varyingTangent * CFC.sqrt (varyingDensity 0)) 0 0 ∧
    deriv (fun θ => varyingDensity θ 0 0) 0 ≠
      printedDerivativeEntry (varyingWeights 0) ![1, -1, 0] overlap 0 0 := by
  obtain ⟨hp, hn⟩ := printed_derivative_counterexample overlap
  exact ⟨hp.trans weighted_diagonal_entry.symm, hn⟩

-- c006, e002. A zero column can have a nonzero derivative.
example : (∀ i, rotatingDensity 0 i 2 = 0) ∧
    deriv (fun θ => rotatingDensity θ 0 2) 0 ≠ 0 := by
  refine ⟨rotating_derivative_crosses_support.1, ?_⟩
  rw [rotating_derivative_crosses_support.2.2]
  norm_num

-- c002, c006. Compression annihilates the same mixed entry.
example : (CFC.sqrt (rotatingDensity 0) * rotatingTangent * CFC.sqrt (rotatingDensity 0)) 0 2 = 0 :=
  sqrt_sandwich_supported rotatingTangent 0 2 (Or.inr rfl)

-- c010, e003. An actual Hermitian solution has the forced mixed entry.
example : ∃ L : QutritMatrix, L.IsHermitian ∧ L 0 2 = 2 := by
  obtain ⟨L, hL, hEq⟩ := rotating_sld_exists
  exact ⟨L, hL, rotating_sld_support_entry L hEq⟩

-- Public name checks complement the ordinary use cases above.
#check base_density_sqrt
#check printed_derivative_counterexample
#check rotating_density_entries
#check rotating_density_hasDerivAt
#check rotating_density_physical
#check rotating_density_zero
#check rotating_derivative_crosses_support
#check rotating_sld_exists
#check rotating_sld_support_entry
#check sqrt_sandwich_supported
#check support_rotation_adjoint_mul
#check varying_density_deriv_zero_zero
#check varying_density_hasDerivAt
#check varying_density_physical
#check varying_density_rank
#check weighted_diagonal_entry
