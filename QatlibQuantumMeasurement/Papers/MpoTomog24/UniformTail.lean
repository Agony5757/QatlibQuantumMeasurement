module

public import QatlibQuantumMeasurement.Papers.MpoTomog24.MatrixScore
public import QatlibQuantumMeasurement.Papers.MpoTomog24.NetReduction
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.Linarith

/-! Uniform empirical control from the matrix design identity and a factored net. -/

public section

set_option autoImplicit false

open scoped Matrix.Norms.Frobenius

namespace QatlibQuantumMeasurement.Papers.MpoTomog24

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- The coefficient of the squared Frobenius norm for a traceless direction. -/
@[expose] noncomputable def designScale (I J : Type*) [Fintype I] [Fintype J] : ℝ :=
  (Fintype.card I : ℝ) / ((Fintype.card J : ℝ) * ((Fintype.card I : ℝ) + 1))

omit [DecidableEq I] [DecidableEq J] in
/-- A design on a positive-dimensional space with a nonempty outcome set has
a positive coefficient. -/
theorem designScale_pos [Nonempty I] [Nonempty J] : 0 < designScale I J := by
  unfold designScale
  have hI : 0 < (Fintype.card I : ℝ) := by exact_mod_cast (Fintype.card_pos (α := I))
  have hJ : 0 < (Fintype.card J : ℝ) := by exact_mod_cast (Fintype.card_pos (α := J))
  positivity

omit [DecidableEq I] in
/-- The linear matrix score agrees with its weighted residual form. -/
theorem bornScore_residual_eq (A : J → Matrix I I ℂ) (p : J → ℝ)
    {M : ℕ} (x : Fin M → J) (Y : Matrix I I ℂ) :
    bornScore A (empiricalResidual p x) Y = weightedResidual p (fun k => born (A k) Y) x := by
  rw [bornScore_apply, weightedResidual]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- For a matrix in the unit Frobenius ball, the normalized centered direction
gives the explicit pointwise tail of Appendix C, Eqs. (50)–(54). -/
theorem raw_matrix_score_tail [Nonempty I] [Nonempty J] (A : J → Matrix I I ℂ)
    (hA : ∀ k, (A k).IsHermitian) (hDesign : UniformSecondMoment A)
    (c : ℝ) (hc : ∀ k, (A k).trace.re = c) (p : J → ℝ)
    (hp : ∀ k, 0 ≤ p k) (hp₁ : ∑ k, p k = 1)
    (X : Matrix I I ℂ) (hX : ‖X‖ ≤ 1) {M : ℕ} (hM : 0 < M)
    {pMin pMax B τ : ℝ} (hpMin : 0 < pMin) (hB : 0 ≤ B) (hτ : 0 < τ)
    (hlo : ∀ k, pMin ≤ p k) (hhi : ∀ k, p k ≤ pMax)
    (hpoint : ∀ k, born (A k) (unitCentered X) ≤ B)
    (hsmall : τ * B ≤ 2 * Real.log 2 * (pMin * designScale I J)) :
    (∑ x : Fin M → J,
      if τ < bornScore A (empiricalResidual p x) X then ∏ j, p (x j) else 0) ≤
        Real.exp (-(M : ℝ) * τ^2 / (4 * (pMax * designScale I J))) := by
  let Z := centeredHermitian X
  let Y := unitCentered X
  have hscale (x : Fin M → J) :
      bornScore A (empiricalResidual p x) X =
        ‖Z‖ * weightedResidual p (fun k => born (A k) Y) x := by
    rw [bornScore_eq_scaled_unit A _ X hA (empiricalResidual_sum_zero p hp₁ hM x) c hc,
      bornScore_residual_eq]
  by_cases hz : Z = 0
  · have hzero (x : Fin M → J) : bornScore A (empiricalResidual p x) X = 0 := by
      simp only [hscale, hz, norm_zero, zero_mul]
    simp [hzero, hτ.not_gt, Real.exp_nonneg]
  have hnorm : ‖Y‖ = 1 := unitCentered_norm X hz
  have hherm : Y.IsHermitian := (centeredHermitian_isHermitian X).smul (by rfl)
  have htrace : Y.trace = 0 := by
    simp [Y, unitCentered, Matrix.trace_smul, centeredHermitian_trace]
  have henergy : (∑ k, (born (A k) Y)^2) = designScale I J := by
    rw [born_sq_sum A hA hDesign Y hherm, htrace, frobeniusSq_eq_norm_sq, hnorm]
    simp [designScale]
  have hZn : ‖Z‖ ≤ 1 := (centeredHermitian_norm_le X).trans hX
  have htail := bounded_score_tail p (fun k => born (A k) Y) hp hp₁ hM hpMin hB
    (designScale_pos (I := I) (J := J)) hτ hlo hhi hpoint henergy hsmall
  refine le_trans ?_ htail
  refine Finset.sum_le_sum fun x _ => ?_
  have hm : 0 ≤ ∏ j, p (x j) := Finset.prod_nonneg fun j _ => hp (x j)
  split_ifs with hx hy
  · exact le_rfl
  · have hu : weightedResidual p (fun k => born (A k) Y) x ≤ τ := le_of_not_gt hy
    have hle := (mul_le_mul_of_nonneg_left hu (norm_nonneg Z)).trans
      (by nlinarith only [mul_le_mul_of_nonneg_right hZn hτ.le] : ‖Z‖ * τ ≤ τ)
    exact (hx.not_ge (by simpa only [hscale] using hle)).elim
  · exact hm
  · exact le_rfl

omit [DecidableEq I] in
/-- A uniform pointwise tail on the factor net bounds directions
chosen using the very same data. The admissible factor set only needs to
contract into the Frobenius unit ball and admit the stated factorwise net. -/
theorem mpo_uniform_score_tail_of_pointwise {n d : ℕ} {r : Fin (n + 1) → ℕ}
    {W : Type*} [Fintype W]
    (A : J → Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)
    (p : J → ℝ) (hp : ∀ k, 0 ≤ p k) {M : ℕ}
    (P : ∀ i : Fin n,
      (Fin d → Fin d → Matrix (Fin (r i.castSucc)) (Fin (r i.succ)) ℂ) → Prop)
    (net : W → MpoFactors n d r) (select : (Fin M → J) → MpoFactors n d r)
    {ξ : ℝ} (hξ : 0 < ξ) (hhalf : (n : ℝ) * ξ = 1 / 2)
    (hselect : ∀ x i, P i (select x i)) (hnet : ∀ w i, P i (net w i))
    (hcover : ∀ T : MpoFactors n d r, (∀ i, P i (T i)) →
      ∃ w, ∀ i, P i (ξ⁻¹ • (T i - net w i)))
    (hunit : ∀ T : MpoFactors n d r, (∀ i, P i (T i)) → ‖mpoMatrix T‖ ≤ 1)
    {τ U : ℝ} (hpoint : ∀ w,
      (∑ x : Fin M → J, if τ < bornScore A (empiricalResidual p x) (mpoMatrix (net w))
        then ∏ j, p (x j) else 0) ≤ U) :
    (∑ x : Fin M → J, if 2 * τ < bornScore A (empiricalResidual p x) (mpoMatrix (select x))
      then ∏ j, p (x j) else 0) ≤ (Fintype.card W : ℝ) * U := by
  let event (w : W) (x : Fin M → J) := τ < bornScore A (empiricalResidual p x) (mpoMatrix (net w))
  have hbounded (x : Fin M → J) :
      BddAbove (bornScore A (empiricalResidual p x) '' (mpoMatrix '' {T : MpoFactors n d r |
        ∀ i, P i (T i)})) := by
    let L := (bornScore A (empiricalResidual p x)).toContinuousLinearMap
    obtain ⟨C, hC, hL⟩ := L.bound
    refine ⟨C, ?_⟩
    rintro _ ⟨_, ⟨T, hT, rfl⟩, rfl⟩
    change L (mpoMatrix T) ≤ C
    have h := (le_abs_self _).trans (hL (mpoMatrix T))
    exact h.trans (by simpa using mul_le_mul_of_nonneg_left (hunit T hT) hC.le)
  have hsub (x : Fin M → J) (hx : 2 * τ <
      bornScore A (empiricalResidual p x) (mpoMatrix (select x))) : ∃ w, event w x := by
    by_contra hw
    have hno (w : W) : bornScore A (empiricalResidual p x) (mpoMatrix (net w)) ≤ τ :=
      le_of_not_gt (fun h => hw ⟨w, h⟩)
    exact hx.not_ge (mpo_net_factor_two (bornScore A (empiricalResidual p x)) P net
      (select x) hξ hhalf (hselect x) hnet hcover (hbounded x) hno)
  calc
    _ ≤ ∑ x : Fin M → J, if ∃ w, event w x then ∏ j, p (x j) else 0 := by
      refine Finset.sum_le_sum fun x _ => ?_
      have hm : 0 ≤ ∏ j, p (x j) := Finset.prod_nonneg fun j _ => hp (x j)
      split_ifs with hx hw
      · exact le_rfl
      · exact (hw (hsub x hx)).elim
      · exact hm
      · exact le_rfl
    _ ≤ ∑ w, ∑ x : Fin M → J, if event w x then ∏ j, p (x j) else 0 :=
      finite_sample_union p hp event
    _ ≤ ∑ _w : W, U := Finset.sum_le_sum fun w _ => hpoint w
    _ = _ := by simp

omit [DecidableEq I] in
/-- On the product categorical space, the net tail also bounds directions
chosen using the very same data. The admissible factor set only needs to
contract into the Frobenius unit ball and admit the stated factorwise net. -/
theorem mpo_uniform_score_tail {n d : ℕ} {r : Fin (n + 1) → ℕ}
    {W : Type*} [Fintype W] [Nonempty J] (hd : 0 < d)
    (A : J → Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)
    (hA : ∀ k, (A k).IsHermitian) (hDesign : UniformSecondMoment A)
    (c : ℝ) (hc : ∀ k, (A k).trace.re = c) (p : J → ℝ)
    (hp : ∀ k, 0 ≤ p k) (hp₁ : ∑ k, p k = 1)
    {M : ℕ} (hM : 0 < M)
    (P : ∀ i : Fin n,
      (Fin d → Fin d → Matrix (Fin (r i.castSucc)) (Fin (r i.succ)) ℂ) → Prop)
    (net : W → MpoFactors n d r) (select : (Fin M → J) → MpoFactors n d r)
    {ξ : ℝ} (hξ : 0 < ξ) (hhalf : (n : ℝ) * ξ = 1 / 2)
    (hselect : ∀ x i, P i (select x i)) (hnet : ∀ w i, P i (net w i))
    (hcover : ∀ T : MpoFactors n d r, (∀ i, P i (T i)) →
      ∃ w, ∀ i, P i (ξ⁻¹ • (T i - net w i)))
    (hunit : ∀ T : MpoFactors n d r, (∀ i, P i (T i)) → ‖mpoMatrix T‖ ≤ 1)
    {pMin pMax B τ : ℝ} (hpMin : 0 < pMin) (hB : 0 ≤ B) (hτ : 0 < τ)
    (hlo : ∀ k, pMin ≤ p k) (hhi : ∀ k, p k ≤ pMax)
    (hpoint : ∀ w k, born (A k) (unitCentered (mpoMatrix (net w))) ≤ B)
    (hsmall : τ * B ≤ 2 * Real.log 2 * (pMin * designScale (Fin n → Fin d) J)) :
    (∑ x : Fin M → J, if 2 * τ < bornScore A (empiricalResidual p x) (mpoMatrix (select x))
      then ∏ j, p (x j) else 0) ≤
      (Fintype.card W : ℝ) * Real.exp (-(M : ℝ) * τ^2 / (4 * (pMax * designScale (Fin n → Fin d) J))) := by
  let : Nonempty (Fin n → Fin d) := ⟨fun _ => ⟨0, hd⟩⟩
  exact mpo_uniform_score_tail_of_pointwise A p hp P net select
    hξ hhalf hselect hnet hcover hunit (fun w =>
      raw_matrix_score_tail A hA hDesign c hc p hp hp₁ (mpoMatrix (net w))
        (hunit _ (hnet w)) hM hpMin hB hτ hlo hhi (hpoint w) hsmall)

end QatlibQuantumMeasurement.Papers.MpoTomog24
