module

import QatlibQuantumMeasurement.Papers.MpoTomog24.StatisticalRate

open QatlibQuantumMeasurement.Papers.MpoTomog24

private def bonds (i : Fin 3) : ℕ := if i.val = 1 then 2 else 1

/-- The contraction result uses the actual two-site MPO with a nontrivial connecting bond. -/
example (T : MpoFactors 2 2 bonds) (hT : ∀ i, mpoFactorNorm i (T i) ≤ 1) :
    frobeniusUnfold (mpoMatrix T) ≤ 1 :=
  mpoMatrix_norm_le_one (by decide) T (by decide) (by decide) hT
