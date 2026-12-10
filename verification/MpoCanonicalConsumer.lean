module

import QatlibQuantumMeasurement.Papers.MpoTomog24.RecoveryScaling

open QatlibQuantumMeasurement.Papers.MpoTomog24

private def bonds (i : Fin 3) : ℕ := if i.val = 1 then 2 else 1

/-- A two-site MPO with an internal bond of size two can be canonicalized
on the same profile while preserving its complete matrix. -/
example (T : MpoFactors 2 2 bonds) (hT : frobeniusUnfold (mpoMatrix T) ≤ 1) :
    ∃ S : MpoFactors 2 2 bonds, mpoMatrix S = mpoMatrix T ∧ ∀ i, mpoFactorNorm i (S i) ≤ 1 :=
  exists_mpo_unit_factors (by decide) T (by decide) (by decide) hT

open scoped Matrix.Norms.Frobenius in
/-- The centered direction of this two-site MPO still has a bounded bond
profile after both Hermitian symmetrization and trace removal. -/
example (T : MpoFactors 2 2 bonds) : HasMpoBondCap 5 (unitCentered (mpoMatrix T)) := by
  apply unitCentered_has_mpoBondCap T (R := 2)
  intro i
  unfold bonds
  split <;> decide
