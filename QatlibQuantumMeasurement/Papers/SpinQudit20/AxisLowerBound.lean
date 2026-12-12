module

public import Mathlib.Data.Int.Interval
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! # Highest-degree axis count for spin qudit tomography

Perlin, Barberena, and Rey (arXiv:2012.06464v1) index the degree-`ℓ`
polarization operators by the orders from `-ℓ` through `ℓ`. Equation (11)
requires a finite decoder for the rotation coefficients at a fixed degree.
Each measurement axis supplies one moment in that degree. The rank argument
below uses these coordinates and the decoder identity. It leaves the
rotated-projector derivation and the geometry of spanning designs explicit. -/

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.SpinQudit20

/-- The integer orders of the polarization operators in Eq. (1) at degree `ℓ`. -/
public abbrev PolarizationOrder (ℓ : ℕ) : Type :=
  ↥(Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ))

/-- There are exactly `2ℓ+1` orders in the degree-`ℓ` sector. -/
public theorem order_card (ℓ : ℕ) :
    Fintype.card (PolarizationOrder ℓ) = 2 * ℓ + 1 := by
  change Fintype.card (↥(Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ))) = _
  rw [Fintype.card_coe, Int.card_Icc]
  omega

/-- At the maximal degree `d-1`, a decoder satisfying Eq. (11) needs at
least `2d-1` axes. Its product with the conjugated order-zero rotation row
matrix is the identity on all highest-degree orders. -/
public theorem axes_ge_of_recovery {Axis : Type*} [Fintype Axis] {d : ℕ} (hd : 0 < d)
    (decoder : Matrix (PolarizationOrder (d - 1)) Axis ℂ)
    (rotation : Matrix Axis (PolarizationOrder (d - 1)) ℂ)
    (hdecode : ∀ m n, ∑ v, decoder m v * star (rotation v n) = if m = n then 1 else 0) :
    2 * d - 1 ≤ Fintype.card Axis := by
  classical
  let analysis : Matrix Axis (PolarizationOrder (d - 1)) ℂ :=
    fun v n => star (rotation v n)
  have hab : decoder * analysis = 1 := by
    apply Matrix.ext
    intro m n
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact hdecode m n
  have hcount : Fintype.card (PolarizationOrder (d - 1)) = 2 * d - 1 := by
    rw [order_card]
    omega
  calc
    2 * d - 1 = (decoder * analysis).rank := by rw [hab, Matrix.rank_one, hcount]
    _ ≤ decoder.rank := Matrix.rank_mul_le_left _ _
    _ ≤ Fintype.card Axis := Matrix.rank_le_card_width _

/-- Coordinates of a Hermitian degree-`ℓ` sector from Eqs. (2)–(3):
one real order-zero coefficient and `ℓ` complex positive-order coefficients.
The negative-order coefficients are determined by conjugation and the phase. -/
public abbrev HermitianCoordinates (ℓ : ℕ) : Type :=
  ℝ × (Fin ℓ → ℂ)

/-- The Hermitian coefficient coordinates have real dimension `2ℓ+1`. -/
public theorem hermitian_finrank (ℓ : ℕ) :
    Module.finrank ℝ (HermitianCoordinates ℓ) = 2 * ℓ + 1 := by
  change Module.finrank ℝ (ℝ × (Fin ℓ → ℂ)) = _
  rw [Module.finrank_prod, Module.finrank_self, Module.finrank_pi_fintype]
  simp [Complex.finrank_real_complex, Nat.mul_comm, Nat.add_comm]

/-- The axis bound also holds for an injective real-linear readout of the
Hermitian highest-degree sector when every axis supplies one real moment. -/
public theorem axes_ge_of_real_readout {Axis : Type*} [Fintype Axis] {d : ℕ} (hd : 0 < d)
    (readout : HermitianCoordinates (d - 1) →ₗ[ℝ] (Axis → ℝ))
    (hreadout : Function.Injective readout) :
    2 * d - 1 ≤ Fintype.card Axis := by
  have h := LinearMap.finrank_le_finrank_of_injective hreadout
  rw [hermitian_finrank, Module.finrank_pi] at h
  omega

end QatlibQuantumMeasurement.Papers.SpinQudit20
