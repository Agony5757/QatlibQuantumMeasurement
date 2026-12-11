module

public import QatlibQuantumMeasurement.Papers.Sugiyama13.PauliDesign
public import Mathlib.Tactic.FieldSimp

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.Yamagata11

open Matrix
open QatlibQuantumMeasurement.Papers.Sugiyama13 (QubitBloch pauliSign)

/-- The classical Fisher matrix of a uniformly selected Pauli setting.
The factor of three accounts for using the joint setting/outcome law. -/
noncomputable def pauliFisher (s : QubitBloch) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i k => ∑ j : Fin 3, ∑ b : Bool,
    (if i = j then pauliSign b / 2 else 0) * (if k = j then pauliSign b / 2 else 0) /
      (3 * ((1 + pauliSign b * s j) / 2))

/-- The diagonal classical Fisher matrix in Eq. (16) of arXiv:1010.3813v2
for the uniformly randomized three Pauli settings. -/
theorem pauliFisher_diagonal (s : QubitBloch) (hs : ∀ i, |s i| < 1) :
    pauliFisher s = Matrix.diagonal (fun i => 1 / (3 * (1 - (s i) ^ 2))) := by
  ext i k
  change (∑ j : Fin 3, ∑ b : Bool,
      (if i = j then pauliSign b / 2 else 0) * (if k = j then pauliSign b / 2 else 0) /
        (3 * ((1 + pauliSign b * s j) / 2))) = _
  rw [Finset.sum_eq_single i, Matrix.diagonal_apply]
  · by_cases hik : i = k
    · subst k
      have h1 : 1 + s i ≠ 0 := by linarith [(abs_lt.mp (hs i)).1]
      have h2 : 1 - s i ≠ 0 := by linarith [(abs_lt.mp (hs i)).2]
      have h3 : 1 - (s i) ^ 2 ≠ 0 := by
        rw [show 1 - (s i) ^ 2 = (1 + s i) * (1 - s i) by ring]
        exact mul_ne_zero h1 h2
      rw [Fintype.sum_bool]
      norm_num [pauliSign]
      simp only [← sub_eq_add_neg]
      field_simp [h1, h2, h3]
      field_simp [h1, h2, h3]
      ring
    · simp [hik, Ne.symm hik]
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

end QatlibQuantumMeasurement.Papers.Yamagata11
