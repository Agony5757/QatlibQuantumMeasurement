module

public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.Sugiyama13

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Lemma 1, Eq. (A1), of arXiv:1306.4191v3. Projecting onto a convex set
cannot increase the squared error measured against any point of the set. -/
theorem projection_nonexpansive_sq {V : Set E} (hV : Convex ℝ V)
    {w v z : E} (hv : v ∈ V) (hz : z ∈ V)
    (hmin : ∀ x ∈ V, ‖w - v‖ ^ 2 ≤ ‖w - x‖ ^ 2) :
    ‖v - z‖ ^ 2 ≤ ‖w - z‖ ^ 2 := by
  let : Nonempty V := ⟨⟨v, hv⟩⟩
  have hnear (x : V) : ‖w - v‖ ≤ ‖w - (x : E)‖ := by
    nlinarith [hmin x x.property, norm_nonneg (w - v), norm_nonneg (w - (x : E))]
  have hBound : BddBelow (Set.range fun x : V => ‖w - (x : E)‖) :=
    ⟨0, Set.forall_mem_range.2 fun _ => norm_nonneg _⟩
  have hInf : ‖w - v‖ = ⨅ x : V, ‖w - (x : E)‖ := le_antisymm
    (le_ciInf hnear) (ciInf_le hBound (⟨v, hv⟩ : V))
  have hinter := (norm_eq_iInf_iff_real_inner_le_zero hV hv).mp hInf z hz
  have hdiff : w - z = (w - v) - (z - v) := by abel
  have hsquare : ‖w - z‖ ^ 2 =
      ‖w - v‖ ^ 2 - 2 * inner ℝ (w - v) (z - v) + ‖z - v‖ ^ 2 := by
    rw [hdiff]
    exact norm_sub_sq_real _ _
  rw [norm_sub_rev v z, hsquare]
  linarith [sq_nonneg ‖w - v‖]

/-- A nonempty complete convex feasible set admits a squared-distance
minimizer that satisfies the pointwise error bound. -/
theorem exists_bounded_projection {V : Set E} (hne : V.Nonempty) (hc : IsComplete V)
    (hV : Convex ℝ V) (w : E) :
    ∃ v ∈ V, (∀ x ∈ V, ‖w - v‖ ^ 2 ≤ ‖w - x‖ ^ 2) ∧
      (∀ z ∈ V, ‖v - z‖ ^ 2 ≤ ‖w - z‖ ^ 2) := by
  obtain ⟨v, hv, he⟩ := exists_norm_eq_iInf_of_complete_convex hne hc hV w
  have hBound : BddBelow (Set.range fun x : V => ‖w - (x : E)‖) :=
    ⟨0, Set.forall_mem_range.2 fun _ => norm_nonneg _⟩
  have hmin (x : E) (hx : x ∈ V) : ‖w - v‖ ^ 2 ≤ ‖w - x‖ ^ 2 := by
    have hn : ‖w - v‖ ≤ ‖w - x‖ := by
      rw [he]
      exact ciInf_le hBound (⟨x, hx⟩ : V)
    nlinarith [norm_nonneg (w - v), norm_nonneg (w - x)]
  exact ⟨v, hv, hmin, fun z hz => projection_nonexpansive_sq hV hv hz hmin⟩

end QatlibQuantumMeasurement.Papers.Sugiyama13
