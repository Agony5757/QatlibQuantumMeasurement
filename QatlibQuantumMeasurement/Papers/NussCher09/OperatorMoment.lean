module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import QatlibQuantumMeasurement.Papers.NussCher09.ChernoffMoment

public import QatlibQuantumMeasurement.Concepts.UnitaryOverlap

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder

namespace QatlibQuantumMeasurement.Papers.NussCher09

open QatlibQuantumMeasurement.Concepts.OverlapLaws

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The classical moment of the two overlap laws is the trace of the corresponding
operator powers. Zero exponents are interpreted by the unital functional calculus. -/
theorem chernoff_moment_eq_operator_trace (ρ σ : Matrix I I ℂ)
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (s : ℝ) (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) :
    let U : Matrix I I ℂ := star (hρ.isHermitian.eigenvectorUnitary : Matrix I I ℂ) *
      (hσ.isHermitian.eigenvectorUnitary : Matrix I I ℂ)
    ((∑ i, ∑ j, (hρ.isHermitian.eigenvalues i * Complex.normSq (U i j)) ^ (1 - s) *
      (hσ.isHermitian.eigenvalues j * Complex.normSq (U i j)) ^ s : ℝ) : ℂ) =
        Matrix.trace (ρ ^ (1 - s) * σ ^ s) := by
  let V := hρ.isHermitian.eigenvectorUnitary
  let W := hσ.isHermitian.eigenvectorUnitary
  let e := Unitary.conjStarAlgAut ℂ _ (star V)
  let a := hρ.isHermitian.eigenvalues
  let b := hσ.isHermitian.eigenvalues
  let D := Matrix.diagonal (fun i => ((a i ^ (1 - s) : ℝ) : ℂ))
  let E := Matrix.diagonal (fun j => ((b j ^ s : ℝ) : ℂ))
  let U : Matrix I I ℂ := star (V : Matrix I I ℂ) * (W : Matrix I I ℂ)
  change ((∑ i, ∑ j, (a i * Complex.normSq (U i j)) ^ (1 - s) *
       (b j * Complex.normSq (U i j)) ^ s : ℝ) : ℂ) = Matrix.trace (ρ ^ (1 - s) * σ ^ s)
  rw [chernoff_moment_eq_trace a b U hρ.eigenvalues_nonneg hσ.eigenvalues_nonneg s hs₀ hs₁]
  have hρpow : ρ ^ (1 - s) = Unitary.conjStarAlgAut ℂ _ V D := by
    rw [CFC.rpow_eq_cfc_real hρ.nonneg, hρ.isHermitian.cfc_eq]
    rfl
  have hσpow : σ ^ s = Unitary.conjStarAlgAut ℂ _ W E := by
    rw [CFC.rpow_eq_cfc_real hσ.nonneg, hσ.isHermitian.cfc_eq]
    rfl
  have hleft : e (ρ ^ (1 - s)) = D := by
    rw [hρpow]
    change Unitary.conjStarAlgAut ℂ _ (star V) (Unitary.conjStarAlgAut ℂ _ V D) = D
    rw [← Unitary.conjStarAlgAut_mul_apply, Unitary.star_mul_self]
    simp
  have hright : e (σ ^ s) = U * E * Uᴴ := by
    rw [hσpow]
    change Unitary.conjStarAlgAut ℂ _ (star V) (Unitary.conjStarAlgAut ℂ _ W E) = _
    rw [← Unitary.conjStarAlgAut_mul_apply]
    rfl
  change Matrix.trace (D * (U * E * Uᴴ)) = _
  rw [← hleft, ← hright, ← map_mul]
  exact trace_conj_unitary _ _

end QatlibQuantumMeasurement.Papers.NussCher09
