module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Lattice.Fold

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.MinRelEnt13

open Matrix
open scoped ComplexOrder

variable {n k : ℕ}

/-- The affine family in Eq. (9), parameterized by the real coefficients of
the unmeasured directions `Y`. -/
def affineState (rho₀ : Matrix (Fin n) (Fin n) ℂ)
    (Y : Fin k → Matrix (Fin n) (Fin n) ℂ) (u : Fin k → ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  rho₀ + ∑ i, (u i : ℂ) • Y i

/-- An unmeasured direction orthogonal to an observed operator in the trace
pairing preserves its prescribed moment throughout the affine family. -/
theorem affine_moment (rho₀ X : Matrix (Fin n) (Fin n) ℂ)
    (Y : Fin k → Matrix (Fin n) (Fin n) ℂ) (u : Fin k → ℝ)
    (hY : ∀ i, (Y i * X).trace = 0) :
    (affineState rho₀ Y u * X).trace = (rho₀ * X).trace := by
  simp [affineState, Matrix.add_mul, Matrix.sum_mul, Matrix.trace_add,
    Matrix.trace_sum, Matrix.trace_smul, hY]

/-- The auxiliary matrix in Eq. (11), shifted in the normalized identity
direction `X₁ = I / √n`. -/
noncomputable def shiftedState (rho₀ : Matrix (Fin n) (Fin n) ℂ)
    (Y : Fin k → Matrix (Fin n) (Fin n) ℂ) (u : Fin k → ℝ) (s : ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  affineState rho₀ Y u + ((s / Real.sqrt n : ℝ) : ℂ) • 1

/-- The objective value of Problem 4 is attained and is minimal among all
feasible shifts. The statement leaves the existence of such a value separate. -/
def IsMinShift (rho₀ : Matrix (Fin n) (Fin n) ℂ)
    (Y : Fin k → Matrix (Fin n) (Fin n) ℂ) (μ : ℝ) : Prop :=
  (∃ u, (shiftedState rho₀ Y u μ).PosSemidef) ∧
    ∀ u s, (shiftedState rho₀ Y u s).PosSemidef → μ ≤ s

private theorem pos_smul_one {r : ℝ} (hr : 0 < r) :
    ((r : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).PosDef := by
  rw [← diagonal_one, ← diagonal_smul]
  exact Matrix.PosDef.diagonal fun _ => by
    simpa [smul_eq_mul] using (Complex.zero_lt_real.mpr hr)

/-- A finite positive definite matrix has a strictly positive spectral lower
bound. Subtracting this multiple of the identity preserves semidefiniteness. -/
theorem exists_psd_sub (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosDef) : ∃ ε : ℝ, 0 < ε ∧ (A - (ε : ℂ) • 1).PosSemidef := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let ε := Finset.univ.inf' hne hA.isHermitian.eigenvalues
  have hε : 0 < ε := by
    exact (Finset.lt_inf'_iff hne).mpr fun i _ => hA.eigenvalues_pos i
  let D : Matrix (Fin n) (Fin n) ℂ :=
    diagonal fun i => (hA.isHermitian.eigenvalues i : ℂ)
  let U := hA.isHermitian.eigenvectorUnitary
  let C := Unitary.conjStarAlgAut ℂ _ U
  have hDiag : A = C D := hA.isHermitian.spectral_theorem
  have hShift : A - (ε : ℂ) • 1 = C (D - (ε : ℂ) • 1) := by
    rw [map_sub, ← hDiag, map_smul, map_one]
  have hSub : D - (ε : ℂ) • 1 =
      diagonal fun i => ((hA.isHermitian.eigenvalues i - ε : ℝ) : ℂ) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [D, Complex.ofReal_sub]
    · simp [D, hij]
  have hNonneg : (diagonal fun i => ((hA.isHermitian.eigenvalues i - ε : ℝ) : ℂ)).PosSemidef :=
    Matrix.PosSemidef.diagonal fun i =>
      Complex.zero_le_real.mpr (sub_nonneg.mpr (Finset.inf'_le _ (Finset.mem_univ i)))
  refine ⟨ε, hε, ?_⟩
  rw [hShift, hSub]
  simpa only [C, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
    hNonneg.mul_mul_conjTranspose_same (U : Matrix (Fin n) (Fin n) ℂ)

/-- Proposition 3.1 for the affine family of Eq. (9), given an attained minimum
of the auxiliary shift problem. A positive minimum rules out feasible states,
a negative minimum gives a positive definite state, and a zero minimum gives
feasibility with every feasible state singular. -/
theorem feasibility31 (hn : 0 < n) (rho₀ : Matrix (Fin n) (Fin n) ℂ)
    (Y : Fin k → Matrix (Fin n) (Fin n) ℂ) (μ : ℝ) (hMin : IsMinShift rho₀ Y μ) :
    (0 < μ → ∀ u, ¬ (affineState rho₀ Y u).PosSemidef) ∧
    (μ < 0 → ∃ u, (affineState rho₀ Y u).PosDef) ∧
    (μ = 0 → (∃ u, (affineState rho₀ Y u).PosSemidef) ∧
      ∀ u, (affineState rho₀ Y u).PosSemidef → (affineState rho₀ Y u).det = 0) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hroot : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnR
  obtain ⟨⟨u₀, hu₀⟩, hleast⟩ := hMin
  refine ⟨?_, ?_, ?_⟩
  · intro hμ u hu
    have hzero : (shiftedState rho₀ Y u 0).PosSemidef := by
      simpa [shiftedState] using hu
    exact hμ.not_ge (hleast u 0 hzero)
  · intro hμ
    have hId : (((-μ / Real.sqrt n : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).PosDef :=
      pos_smul_one (div_pos (neg_pos.mpr hμ) hroot)
    refine ⟨u₀, ?_⟩
    simpa [shiftedState, neg_div, add_assoc] using Matrix.PosDef.posSemidef_add hu₀ hId
  · intro hμ
    have hzero : (affineState rho₀ Y u₀).PosSemidef := by
      simpa [shiftedState, hμ] using hu₀
    refine ⟨⟨u₀, hzero⟩, ?_⟩
    intro u hPSD
    by_contra hdet
    have hPD := hPSD.posDef_iff_det_ne_zero.mpr hdet
    obtain ⟨ε, hε, hSub⟩ := exists_psd_sub hn hPD
    have hShift : (shiftedState rho₀ Y u (-(ε * Real.sqrt n))).PosSemidef := by
      simpa [shiftedState, neg_div, mul_div_cancel_right₀ _ hroot.ne', sub_eq_add_neg] using hSub
    have hle := hleast u _ hShift
    rw [hμ] at hle
    exact (not_le_of_gt (neg_lt_zero.mpr (mul_pos hε hroot))) hle

end QatlibQuantumMeasurement.Papers.MinRelEnt13
