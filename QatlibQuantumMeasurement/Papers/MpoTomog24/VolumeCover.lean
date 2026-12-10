module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Topology.MetricSpace.CoveringNumbers
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The volumetric source of the site cardinality bound in Appendix C. -/

public section

set_option autoImplicit false

open scoped NNReal ENNReal
open MeasureTheory Metric Set

namespace QatlibQuantumMeasurement.Papers.MpoTomog24

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem exists_unit_ball_packing (ε : ℝ≥0) (hε : 0 < ε) :
    ∃ C : Finset E, (↑C : Set E) ⊆ closedBall 0 1 ∧
      IsSeparated ε (↑C : Set E) ∧ IsCover ε (closedBall (0 : E) 1) (↑C : Set E) := by
  classical
  let A := closedBall (0 : E) 1
  let ρ := ε / 2
  have hρ : 0 < ρ := by positivity
  have hρeq : 2 * ρ = ε := by dsimp [ρ]; ring
  obtain ⟨N, _, hNfin, hNcover⟩ :=
    exists_finite_isCover_of_isCompact hρ.ne' (isCompact_closedBall (0 : E) 1)
  have hpacking : packingNumber ε A ≠ ⊤ := by
    refine ne_of_lt ?_
    rw [← hρeq]
    exact ((packingNumber_two_mul_le_externalCoveringNumber ρ A).trans
      hNcover.externalCoveringNumber_le_encard).trans_lt (encard_lt_top_iff.mpr hNfin)
  let C := maximalSeparatedSet ε A
  have hfin : C.Finite := encard_ne_top_iff.mp ((encard_maximalSeparatedSet hpacking).trans_ne hpacking)
  refine ⟨hfin.toFinset, ?_⟩
  rw [Set.Finite.coe_toFinset]
  exact ⟨maximalSeparatedSet_subset, isSeparated_maximalSeparatedSet, isCover_maximalSeparatedSet hpacking⟩

/-- An internal radius-ε net of a finite-dimensional real normed unit ball,
with the dimension exponent from the volumetric packing argument. -/
theorem exists_norm_ball_cover (ε : ℝ≥0) (hε : 0 < ε) :
    ∃ C : Finset E, (↑C : Set E) ⊆ closedBall 0 1 ∧
      IsCover ε (closedBall (0 : E) 1) (↑C : Set E) ∧
      (C.card : ℝ) ≤ (1 + 2 / (ε : ℝ)) ^ Module.finrank ℝ E := by
  classical
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := (Module.finBasis ℝ E).addHaar
  let ρ := (ε : ℝ) / 2
  have hε₀ : (0 : ℝ) < ε := by exact_mod_cast hε
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  obtain ⟨C, hC, hsep, hcover⟩ := exists_unit_ball_packing (E := E) ε hε
  refine ⟨C, hC, hcover, ?_⟩
  have hdisj : Set.PairwiseDisjoint (↑C : Set E) (fun x => ball x ρ) := by
    intro x hx y hy hne
    apply ball_disjoint_ball
    have hs := hsep hx hy hne
    change (ε : ℝ≥0∞) < edist x y at hs
    rw [edist_nndist, ENNReal.coe_lt_coe] at hs
    have hxy : (ε : ℝ) ≤ dist x y := by exact_mod_cast hs.le
    linarith only [hxy, show ρ + ρ = (ε : ℝ) by dsimp [ρ]; ring]
  have hsub : (⋃ x ∈ C, ball x ρ) ⊆ ball (0 : E) (1+ρ) := by
    simp only [Set.iUnion_subset_iff]
    intro x hx
    have hcent : dist x 0 ≤ (1 : ℝ) := hC hx
    exact ball_subset_ball' (by linarith)
  have hfinite (x : E) (r : ℝ) : μ (ball x r) ≠ ∞ := measure_ball_lt_top.ne
  have hbase : 0 < μ.real (ball (0 : E) 1) := by
    apply ENNReal.toReal_pos _ (hfinite 0 1)
    exact (isOpen_ball.measure_pos μ ⟨0, mem_ball_self (by norm_num)⟩).ne'
  have hvolume (x : E) (r : ℝ) (hr : 0 < r) :
      μ.real (ball x r) = r ^ Module.finrank ℝ E * μ.real (ball (0 : E) 1) := by
    rw [measureReal_def, Measure.addHaar_ball_of_pos μ x hr, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hr.le _), ← measureReal_def]
  have hvol := measureReal_mono (μ := μ) hsub (hfinite 0 (1+ρ))
  rw [measureReal_biUnion_finset hdisj (fun _ _ => measurableSet_ball)
    (fun x _ => hfinite x ρ)] at hvol
  simp_rw [hvolume _ ρ hρ, Finset.sum_const, nsmul_eq_mul] at hvol
  rw [hvolume _ (1+ρ) (by linarith)] at hvol
  have hmul : (C.card : ℝ) * (ρ ^ Module.finrank ℝ E) ≤
      (1+ρ) ^ Module.finrank ℝ E := by
    apply (mul_le_mul_iff_left₀ hbase).mp
    simpa only [mul_assoc] using hvol
  have hratio : (1+ρ) / ρ = 1 + 2 / (ε : ℝ) := by
    dsimp [ρ]
    field_simp [hε₀.ne']
    ring
  rw [← hratio, div_pow]
  exact (le_div_iff₀ (pow_pos hρ _)).mpr hmul

end QatlibQuantumMeasurement.Papers.MpoTomog24
