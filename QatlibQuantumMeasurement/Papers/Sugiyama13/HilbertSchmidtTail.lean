module

public import QatlibQuantumMeasurement.Papers.Sugiyama13.Confidence
public import QatlibQuantumMeasurement.Papers.Sugiyama13.CountConcentration
public import Mathlib.Tactic.FieldSimp

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.Sugiyama13

open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The exact Hilbert–Schmidt loss in the paper's Bloch coordinates is
half the unsquared Euclidean distance. The previous squared-loss bound
is applied at the corresponding squared threshold. -/
theorem enm_hs_subgaussian_error_le (μ : Measure Ω) [IsFiniteMeasure μ] {d : ℕ}
    (hd : 0 < d) {V : Set (EuclideanSpace ℝ (Fin d))} (hV : Convex ℝ V)
    {truth : EuclideanSpace ℝ (Fin d)} (ht : truth ∈ V)
    (lls enm : Ω → EuclideanSpace ℝ (Fin d))
    (hmem : ∀ ω, enm ω ∈ V)
    (hmin : ∀ ω x, x ∈ V → ‖lls ω - enm ω‖ ^ 2 ≤ ‖lls ω - x‖ ^ 2)
    {c : Fin d → ℝ≥0}
    (hmgf : ∀ i, HasSubgaussianMGF (fun ω => (lls ω - truth) i) (c i) μ)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    μ.real {ω | δ < ‖enm ω - truth‖ / 2} ≤
      ∑ i, 2 * Real.exp (-(2 * δ ^ 2) / (d * c i)) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  let e := 2 * δ / Real.sqrt d
  have he : 0 ≤ e := by
    dsimp [e]
    positivity
  have he2 : e ^ 2 = 4 * δ ^ 2 / d := by
    dsimp [e]
    rw [div_pow, Real.sq_sqrt hdR.le]
    ring
  have hthreshold : (d : ℝ) * e ^ 2 / 2 = 2 * δ ^ 2 := by
    rw [he2]
    field_simp [hdR.ne']
    ring
  have hevent : {ω | δ < ‖enm ω - truth‖ / 2} =
      {ω | (d : ℝ) * e ^ 2 / 2 < ‖enm ω - truth‖ ^ 2 / 2} := by
    ext ω
    simp only [Set.mem_ofPred_eq, hthreshold]
    have hsq := sq_lt_sq₀ (show 0 ≤ 2 * δ by positivity) (norm_nonneg (enm ω - truth))
    constructor
    · intro h
      have h' : 2 * δ < ‖enm ω - truth‖ := by linarith
      linarith [hsq.mpr h']
    · intro h
      have h' : (2 * δ) ^ 2 < ‖enm ω - truth‖ ^ 2 := by linarith
      linarith [hsq.mp h']
  rw [hevent]
  refine (enm_subgaussian_error_le μ hV ht lls enm hmem hmin hmgf he).trans_eq ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  rw [he2]
  field_simp [hdR.ne']
  ring

variable {J : Type*} {M : J → Type*} [Fintype J] [∀ j, Fintype (M j)]
  [∀ j, DecidableEq (M j)] [∀ j, MeasurableSpace (M j)] [∀ j, MeasurableSingletonClass (M j)]

/-- The Hilbert–Schmidt failure bound (A18) for independent categorical
shots. Here the denominator uses `c′α = cα/N` from (A13), with any lower and
upper coefficient endpoints that bound the given inverse-design row. -/
theorem enm_count_hs_error_le (μ : Measure Ω) [IsProbabilityMeasure μ] {d : ℕ}
    (hd : 0 < d) {V : Set (EuclideanSpace ℝ (Fin d))} (hV : Convex ℝ V)
    {truth : EuclideanSpace ℝ (Fin d)} (ht : truth ∈ V)
    (lls enm : Ω → EuclideanSpace ℝ (Fin d))
    (hmem : ∀ ω, enm ω ∈ V)
    (hmin : ∀ ω x, x ∈ V → ‖lls ω - enm ω‖ ^ 2 ≤ ‖lls ω - x‖ ^ 2)
    (n : J → ℕ) (hn : ∀ j, n j ≠ 0) (Y : (t : Trial n) → Ω → M t.1)
    (hy : ∀ t, Measurable (Y t)) (hind : iIndepFun Y μ)
    (p : (j : J) → M j → ℝ) (B : Fin d → (j : J) → M j → ℝ)
    (hp : ∀ t a, μ.real {ω | Y t ω = a} = p t.1 a)
    (lo hi : Fin d → J → ℝ) (hb : ∀ i j a, B i j a ∈ Set.Icc (lo i j) (hi i j))
    (hfit : ∀ ω i, (lls ω - truth) i = centeredFrequencyScore n (fun t => Y t ω) p (B i))
    {δ : ℝ} (hδ : 0 ≤ δ) :
    μ.real {ω | δ < ‖enm ω - truth‖ / 2} ≤
      ∑ i, 2 * Real.exp (-(8 * δ ^ 2) / (d * ∑ j, (hi i j - lo i j) ^ 2 / n j)) := by
  let c (i : Fin d) : ℝ≥0 := ∑ t : Trial n, trialProxy n (lo i) (hi i) t
  have hmgf (i : Fin d) : HasSubgaussianMGF (fun ω => (lls ω - truth) i) (c i) μ := by
    simp_rw [hfit]
    exact centeredFrequencyScore_subgaussian μ n hn Y hy hind p (B i) hp (lo i) (hi i) (hb i)
  refine (enm_hs_subgaussian_error_le μ hd hV ht lls enm hmem hmin hmgf hδ).trans_eq ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  have hproxy : (c i : ℝ) = (∑ j, (hi i j - lo i j) ^ 2 / n j) / 4 := by
    change ((∑ t : Trial n, trialProxy n (lo i) (hi i) t : ℝ≥0) : ℝ) = _
    rw [sum_trialProxy n hn]
    simp only [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp [Nat.cast_ne_zero.mpr (hn j)]
  rw [hproxy]
  congr 2
  ring

end QatlibQuantumMeasurement.Papers.Sugiyama13
