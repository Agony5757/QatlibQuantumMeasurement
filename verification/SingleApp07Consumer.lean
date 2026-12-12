module

import Mathlib.Tactic.NormNum
import QatlibQuantumMeasurement.Papers.SingleApp07.JaynesCummingsDet

open QatlibQuantumMeasurement.Papers.SingleApp07
open scoped Matrix

/-- Concrete physical Jaynes–Cummings parameters `g = 1/2`, `Δ = 1`, coherent amplitude `α = 1 + i`. -/
private noncomputable def alphaEx : ℂ := 1 + Complex.I

private theorem alphaEx_ne_zero : alphaEx ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp [alphaEx] at hre

/-- Eqs. (2.9) and (2.11): exact unitarity of the `n = 3` Jaynes–Cummings Fock excitation block. -/
example (t : ℝ) :
    (jcBlockUnitary (1 / 2) 1 t 3)ᴴ * jcBlockUnitary (1 / 2) 1 t 3 = 1 ∧
      jcBlockUnitary (1 / 2) 1 t 3 * (jcBlockUnitary (1 / 2) 1 t 3)ᴴ = 1 :=
  jcBlockUnitary_unitary (by norm_num) t 3

/-- Exact Jaynes–Cummings excitation conservation law `⟨σ_z⟩_t + 2 ⟨a† a⟩_t = ⟨σ_z⟩_0 + 2 ‖α‖²`. -/
example (t bx by_ bz : ℝ) :
    jcExpSigmaZ (1 / 2) 1 alphaEx t bx by_ bz +
        2 * jcExpPhotonNum (1 / 2) 1 alphaEx t bx by_ bz =
      bz + 2 * ‖alphaEx‖ ^ 2 :=
  jc_excitation_conservation (by norm_num) alphaEx t bx by_ bz

/-- Eq. (3.8): exact affine transfer relation for the three commuting expectations. -/
example (t bx by_ bz : ℝ) :
    ![jcExpSigmaZ (1 / 2) 1 alphaEx t bx by_ bz,
      jcExpPhotonNum (1 / 2) 1 alphaEx t bx by_ bz,
      jcExpCorrelator (1 / 2) 1 alphaEx t bx by_ bz] =
      (jcTransferMatrix (1 / 2) 1 alphaEx t).mulVec ![bx, by_, bz] +
        jcOffset (1 / 2) 1 alphaEx t :=
  jc_expectations_affine_eq38 (by norm_num) alphaEx t bx by_ bz

/-- Sec. 3 vanishing checks: determinant vanishes at `t = 0` and on resonance `Δ = 0`. -/
example : (jcTransferMatrix (1 / 2) 1 alphaEx 0).det = 0 :=
  jcTransferMatrix_det_vanishing (1 / 2) 1 alphaEx 0 (Or.inl rfl)

example (t : ℝ) : (jcTransferMatrix (1 / 2) 0 alphaEx t).det = 0 :=
  jcTransferMatrix_det_vanishing (1 / 2) 0 alphaEx t (Or.inr (Or.inl rfl))

/-- Sec. 3 main result: existence of `t > 0` with nonvanishing transfer determinant and unique
qubit state recovery from `(⟨σ_z⟩_t, ⟨a† a⟩_t, ⟨σ_z a† a⟩_t)`. -/
example :
    ∃ t : ℝ, 0 < t ∧ (jcTransferMatrix (1 / 2) 1 alphaEx t).det ≠ 0 :=
  exists_time_jcTransferMatrix_det_ne_zero (by norm_num) (by norm_num) alphaEx_ne_zero

example :
    ∃ t : ℝ, 0 < t ∧
      ∀ {ρ σ : Matrix (Fin 2) (Fin 2) ℂ}, ρ.trace = 1 → σ.trace = 1 →
        let M : Matrix (Fin 3) (Fin 3) ℂ := (jcTransferMatrix (1 / 2) 1 alphaEx t).map Complex.ofReal
        let c : Fin 3 → ℂ := fun i => (jcOffset (1 / 2) 1 alphaEx t i : ℂ)
        M.mulVec (blochVec ρ) + c = M.mulVec (blochVec σ) + c → ρ = σ :=
  jc_single_apparatus_identifiable (by norm_num) (by norm_num) alphaEx_ne_zero
