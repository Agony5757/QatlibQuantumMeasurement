module

import QatlibQuantumMeasurement.Papers.WeakMeasQST12.WeakMeasurementQST

open QatlibQuantumMeasurement.Papers.WeakMeasQST12
open scoped Matrix

private def basisKet (i : Fin 2) : Fin 2 → ℂ :=
  Pi.single i 1

private theorem basis_star (i : Fin 2) : star (basisKet i) = basisKet i := by
  rw [basisKet, ← Pi.single_star, star_one]

private theorem basis_overlap (i j : Fin 2) :
    star (basisKet i) ⬝ᵥ basisKet j = if i = j then 1 else 0 := by
  simp [basisKet, Pi.single_apply, eq_comm]

private theorem basis_entry (ρ : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    matrixCoefficient ρ (basisKet i) (basisKet j) = ρ i j := by
  rw [matrixCoefficient, basis_star, basisKet, basisKet, Matrix.mulVec_single_one,
    single_dotProduct, one_mul]
  rfl

private noncomputable def plusKet : Fin 2 → ℂ :=
  orthogonalKet (basisKet 0) (basisKet 1)

/-- Eq. (14) reads a coefficient between the computational zero ket and the
plus ket by postselecting the plus ket after measuring the zero projector. -/
private theorem read_tilted (ρ : Matrix (Fin 2) (Fin 2) ℂ)
    (hp : matrixCoefficient ρ plusKet plusKet ≠ 0) :
    matrixCoefficient ρ (basisKet 0) plusKet =
      matrixCoefficient ρ plusKet plusKet / ((Real.sqrt (2 : ℝ) : ℂ)⁻¹) *
        weakValue (ketProjector plusKet) (ketProjector (basisKet 0)) ρ := by
  have hroot : (Real.sqrt (2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : 0 < (2 : ℝ))).ne'
  have hoverlap : star plusKet ⬝ᵥ basisKet 0 = (Real.sqrt (2 : ℝ) : ℂ)⁻¹ := by
    rw [plusKet, orthogonalKet, star_smul, smul_dotProduct, star_add, add_dotProduct,
      basis_overlap, basis_overlap]
    simp
  have hh := recover_nonorthogonal_element ρ (basisKet 0) plusKet
    (hoverlap.trans_ne (inv_ne_zero hroot)) hp
  simpa [hoverlap] using hh

/-- Both off-diagonal entries can be read with one superposition observable. -/
private theorem read_off_diagonals (ρ : Matrix (Fin 2) (Fin 2) ℂ)
    (h0 : ρ 0 0 ≠ 0) (h1 : ρ 1 1 ≠ 0) :
    let C := ketProjector (orthogonalKet (basisKet 0) (basisKet 1))
    ρ 1 0 = ρ 0 0 * (2 * weakValue (ketProjector (basisKet 0)) C ρ - 1) ∧
      ρ 0 1 = ρ 1 1 * (2 * weakValue (ketProjector (basisKet 1)) C ρ - 1) := by
  simpa [basis_entry] using recover_orthogonal_elements ρ (basisKet 0) (basisKet 1)
    (basis_overlap 0 0) (basis_overlap 1 1) (basis_overlap 0 1)
    (by rwa [basis_entry]) (by rwa [basis_entry])
