module

public import Mathlib.Analysis.Matrix.PosDef
public import QatlibQuantumMeasurement.Papers.NussCher09.SpectralProjections

@[expose] public section

open scoped Matrix ComplexOrder

namespace QatlibQuantumMeasurement.Papers.NussCher09

variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem trace_unitary_change
    (U : Matrix.unitaryGroup I ℂ) (T : Matrix I I ℂ) :
    Matrix.trace (Unitary.conjStarAlgAut ℂ _ U T) = Matrix.trace T := by
  rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul]

/-- The finite quantum-to-classical error comparison of Eq. (12) for arbitrary
positive semidefinite matrices. Each eigenvalue is weighted by the squared
overlap of the eigenvectors, and the test error uses equal priors. -/
theorem error_ge_spectral_overlap (ρ σ P : Matrix I I ℂ)
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hP : Pᴴ = P) (hPP : P * P = P) :
    let U : Matrix I I ℂ := star (hρ.isHermitian.eigenvectorUnitary : Matrix I I ℂ) *
      (hσ.isHermitian.eigenvectorUnitary : Matrix I I ℂ)
    (1 / 4 : ℝ) * (∑ i, ∑ j,
      min (hρ.isHermitian.eigenvalues i * Complex.normSq (U i j))
          (hσ.isHermitian.eigenvalues j * Complex.normSq (U i j))) ≤
    (1 / 2 : ℝ) * ((Matrix.trace (ρ * P)).re + (Matrix.trace (σ * (1 - P))).re) := by
  let W := star hρ.isHermitian.eigenvectorUnitary
  let V := W * hσ.isHermitian.eigenvectorUnitary
  let e := Unitary.conjStarAlgAut ℂ _ W
  have hρ' : e ρ = Matrix.diagonal (fun i => (hρ.isHermitian.eigenvalues i : ℂ)) :=
    hρ.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  have hσ' : e σ = (V : Matrix I I ℂ) *
      Matrix.diagonal (fun i => (hσ.isHermitian.eigenvalues i : ℂ)) * (V : Matrix I I ℂ)ᴴ := by
    change Unitary.conjStarAlgAut ℂ _ W σ = _
    conv_lhs => rw [hσ.isHermitian.spectral_theorem]
    rw [← Unitary.conjStarAlgAut_mul_apply]
    rfl
  have hP' : (e P)ᴴ = e P := by
    change star (e P) = e P
    rw [← map_star, Matrix.star_eq_conjTranspose, hP]
  have hPP' : e P * e P = e P := by rw [← map_mul, hPP]
  have h := projection_error_ge_classical_overlap
    hρ.isHermitian.eigenvalues hσ.isHermitian.eigenvalues
    hρ.eigenvalues_nonneg hσ.eigenvalues_nonneg (e P) V V.prop hP' hPP'
  rw [← hρ', ← hσ', ← map_mul, trace_unitary_change, ← map_one e, ← map_sub,
    ← map_mul, trace_unitary_change] at h
  exact h

end QatlibQuantumMeasurement.Papers.NussCher09
