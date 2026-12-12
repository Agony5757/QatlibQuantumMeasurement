module

import QatlibQuantumMeasurement.Papers.SternGerlach99.CoherentGrid

open QatlibQuantumMeasurement.Papers.SternGerlach99

private noncomputable def thirdRoot : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (3 : ℂ))

private theorem thirdRoot_primitive : IsPrimitiveRoot thirdRoot 3 := by
  simpa [thirdRoot] using Complex.isPrimitiveRoot_exp 3 (by decide)

/-- At spin one the wrapped term in mode two selects row one from column two. -/
private example (η : ℂ) :
    (3 : ℂ)⁻¹ * (∑ j : Fin 3, (angularSample thirdRoot η j) ^ (3 : ℤ)) = η ^ 3 := by
  simpa [cyclicRow, wrapPhase] using
    angularAverage thirdRoot η thirdRoot_primitive (2 : Fin 3) (2 : Fin 3) (1 : Fin 3)

/-- The nine actual rescaled samples separate two spin-one coefficient matrices. -/
private example (ρ σ : Matrix (Fin 3) (Fin 3) ℂ)
    (h : integerGridData 1 2 thirdRoot ρ = integerGridData 1 2 thirdRoot σ) : ρ = σ :=
  integerGrid_injective 1 (by norm_num) (by norm_num) thirdRoot thirdRoot_primitive h
