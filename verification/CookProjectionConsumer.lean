module

import QatlibQuantumMeasurement.Papers.CookProj13.ProductInnovation

namespace QatlibQuantumMeasurement.Verification.CookProj13

open Matrix QatlibQuantumMeasurement.Papers.CookProj13
open QatlibQuantumMeasurement.Papers.PauliSample20 (pauliX pauliY pauliZ)

/-- At unit measurement strength, the |+⟩ state's off-diagonal drift
is −1/4 in the absence of magnetic control. -/
theorem plusDephasing :
    drift (hamiltonian 0) (coupling 1) (blochState ![1, 0, 0]) 0 1 = -(1 / 4 : ℂ) := by
  rw [qubit_drift 1 (by norm_num)]
  norm_num [blochTangent, blochDrift, pauliX, pauliY, pauliZ, Matrix.smul_apply, smul_eq_mul]

private def allUp : Fin 2 → Fin 2 := fun _ => 0

/-- The two-spin product of maximally mixed states has a nonzero
collective Z innovation, with +1/2 as the all-up diagonal entry. -/
theorem mixedPairInnovation :
    innovation (collective (coupling 1)) (tensorFamily (fun _ : Fin 2 => blochState 0)) allUp allUp =
      (1 / 2 : ℂ) := by
  rw [collective_z_innovation 1 (0 : Fin 3 → ℝ), tangentLift_apply, Matrix.sum_apply]
  have hr : blochState 0 0 0 = (1 / 2 : ℂ) := by
    norm_num [blochState, blochTangent, pauliX, pauliY, pauliZ, Matrix.smul_apply, smul_eq_mul]
  have hz : blochTangent (blochNoise 1 0) 0 0 = (1 / 2 : ℂ) := by
    norm_num [blochTangent, blochNoise, pauliX, pauliY, pauliZ, Matrix.smul_apply, smul_eq_mul]
  have hsite (j : Fin 2) : insertion (blochState 0) j (blochTangent (blochNoise 1 0)) allUp allUp =
      (1 / 4 : ℂ) := by
    change blochTangent (blochNoise 1 0) 0 0 *
      (∏ _ ∈ Finset.univ.erase j, blochState 0 0 0) = _
    rw [hr, hz, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j)]
    norm_num
  simp_rw [hsite]
  norm_num [Fin.sum_univ_two]

end QatlibQuantumMeasurement.Verification.CookProj13
