module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.Ling08

/-- The individual sequence probability in Eq. (2) of arXiv:0807.0991v1
depends only on the counts per detector. The four-detector case is obtained
by taking `D = Fin 4`. -/
theorem sequence_likelihood_eq_counts {D : Type*} [Fintype D] [DecidableEq D]
    {n : ℕ} (p : D → ℝ) (data : Fin n → D) :
    (∏ i, p (data i)) =
      ∏ j : D, p j ^ (Finset.univ.filter (fun i => data i = j)).card := by
  rw [← Finset.prod_fiberwise' (Finset.univ : Finset (Fin n)) data p]
  exact Finset.prod_congr rfl fun j _ => Finset.prod_const _

end QatlibQuantumMeasurement.Papers.Ling08
