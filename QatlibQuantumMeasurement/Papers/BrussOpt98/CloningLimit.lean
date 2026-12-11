module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.Order.Field

/-!
# Optimal state estimation for d-dimensional quantum systems

This file formalizes the scalar cloning-to-estimation relations of
D. Bruß and C. Macchiavello, *Optimal state estimation for d-dimensional
quantum systems* (arXiv:quant-ph/9812016v1), Eqs. (1)–(2), (8), (12)–(14),
and (16).
-/

namespace QatlibQuantumMeasurement.Papers.BrussOpt98

open Filter
open scoped Topology

@[expose] public section

noncomputable section

/-- The universal `N → M` cloning fidelity for `d`-dimensional systems,
written in the reduced form used for the `M → ∞` limit. For `M ≠ 0` it is
equal to Eq. (2) of the fixed edition. -/
public def cloningFidelity (N M d : ℝ) : ℝ :=
  (N + 1 + N * (d - 1) / M) / (N + d)

/-- Equation (2): the universal `N → M` cloning fidelity
`(M(N+1) + N(d-1))/(M(N+d))`, obtained here as the unreduced form of
`cloningFidelity`. -/
public theorem cloningFidelity_eq_paper (N M d : ℝ) (hM : M ≠ 0)
    (hNd : N + d ≠ 0) :
    cloningFidelity N M d =
      (M * (N + 1) + N * (d - 1)) / (M * (N + d)) := by
  unfold cloningFidelity
  have hden : M * (N + d) ≠ 0 := mul_ne_zero hM hNd
  field_simp [hM, hNd, hden]

/-- Equation (16): the optimal average fidelity for estimating `N` identical
`d`-dimensional pure states is `(N+1)/(N+d)`. -/
public def estimationFidelity (N d : ℝ) : ℝ :=
  (N + 1) / (N + d)

/-- The finite-copy universal cloning fidelity upper-bounds the optimal
estimation fidelity for `N ≥ 0`, `M > 0`, and `d ≥ 1`. -/
public theorem estimationFidelity_le_cloningFidelity (N M d : ℝ)
    (hN : 0 ≤ N) (hM : 0 < M) (hd : 1 ≤ d) :
    estimationFidelity N d ≤ cloningFidelity N M d := by
  unfold estimationFidelity cloningFidelity
  have hNd : 0 < N + d := by linarith
  have hterm : 0 ≤ N * (d - 1) / M := by
    apply div_nonneg
    · exact mul_nonneg hN (by linarith)
    · exact le_of_lt hM
  exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hNd)

/-- The shrinking factor `η_d(N) = N/(N+d)` appearing in the covariant
description (7) of the optimal cloner. -/
public def shrinkingFactor (N d : ℝ) : ℝ :=
  N / (N + d)

/-- Equation (8): the fidelity associated with a shrinking factor `η`. -/
public def fidelityFromShrinking (d eta : ℝ) : ℝ :=
  (1 + (d - 1) * eta) / d

/-- Equation (8) evaluated at the shrinking factor `η = N/(N+d)` gives the
optimal estimation fidelity `(N+1)/(N+d)` of Eq. (16). -/
public theorem fidelityFromShrinking_shrinkingFactor (N d : ℝ) (hd : d ≠ 0)
    (hNd : N + d ≠ 0) :
    fidelityFromShrinking d (shrinkingFactor N d) = estimationFidelity N d := by
  unfold fidelityFromShrinking shrinkingFactor estimationFidelity
  have hden : d * (N + d) ≠ 0 := mul_ne_zero hd hNd
  field_simp [hd, hNd, hden]
  ring

/-- Equations (1) and (16): the universal cloning fidelity tends, as the
number `M` of outputs goes to infinity, to the optimal estimation fidelity
`(N+1)/(N+d)`. -/
public theorem estimationFidelity_eq_limit_cloningFidelity (N d : ℝ)
    (hNd : N + d ≠ 0) :
    Tendsto (fun M : ℝ => cloningFidelity N M d) atTop
      (𝓝 (estimationFidelity N d)) := by
  unfold cloningFidelity estimationFidelity
  have hInv : Tendsto (fun M : ℝ => M⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero
  have hConst : Tendsto (fun _ : ℝ => N * (d - 1)) atTop
      (𝓝 (N * (d - 1))) :=
    tendsto_const_nhds
  have hTerm : Tendsto (fun M : ℝ => N * (d - 1) / M) atTop
      (𝓝 0) := by
    have h := hConst.mul hInv
    simpa [div_eq_mul_inv] using h
  have hConstNum : Tendsto (fun _ : ℝ => N + 1) atTop
      (𝓝 (N + 1)) :=
    tendsto_const_nhds
  have hNum : Tendsto (fun M : ℝ => N + 1 + N * (d - 1) / M)
      atTop (𝓝 (N + 1)) := by
    have h := hConstNum.add hTerm
    simpa using h
  have hConstDen : Tendsto (fun _ : ℝ => N + d) atTop
      (𝓝 (N + d)) :=
    tendsto_const_nhds
  have hDiv := hNum.div hConstDen hNd
  exact hDiv

/-- The affine fidelity contribution of one component of the decomposition
(12), as used in Eq. (13): `η c + (1-η)/d`, where `c` is the squared overlap
`|⟨ψ|ψ_i⟩|²`. -/
public def mixtureFidelity (d eta c : ℝ) : ℝ :=
  (1 - eta) / d + eta * c

/-- Equation (13) is affine in the weights of the decomposition (12): for
weights `α_i` with `∑_i α_i = 1`, the average of the component fidelities
equals the fidelity of the averaged overlap. -/
public theorem mixtureFidelity_convexCombination {ι : Type*} [Fintype ι]
    (d eta : ℝ) (α c : ι → ℝ) (hα : ∑ i, α i = 1) :
    (∑ i, α i * mixtureFidelity d eta (c i)) =
      mixtureFidelity d eta (∑ i, α i * c i) := by
  calc
    (∑ i, α i * mixtureFidelity d eta (c i))
        = ∑ i, ((1 - eta) / d * α i + eta * (α i * c i)) := by
          refine Finset.sum_congr rfl ?_
          intro i _
          unfold mixtureFidelity
          ring
    _ = (∑ i, (1 - eta) / d * α i) + ∑ i, eta * (α i * c i) := by
          rw [Finset.sum_add_distrib]
    _ = (1 - eta) / d * (∑ i, α i) + eta * (∑ i, α i * c i) := by
          simp only [Finset.mul_sum]
    _ = (1 - eta) / d * 1 + eta * (∑ i, α i * c i) := by
          rw [hα]
    _ = mixtureFidelity d eta (∑ i, α i * c i) := by
          unfold mixtureFidelity
          ring

/-- In the limit `η → 1` (the `L → ∞` limit of Eq. (14)), the affine form of
Eq. (13) reduces to the overlap `c`. -/
public theorem mixtureFidelity_one (d c : ℝ) :
    mixtureFidelity d 1 c = c := by
  unfold mixtureFidelity
  simp

/-- Equation (8) is the special case `c = 1` of the affine fidelity form
(13). -/
public theorem mixtureFidelity_one_eq_fidelityFromShrinking (d eta : ℝ)
    (hd : d ≠ 0) :
    mixtureFidelity d eta 1 = fidelityFromShrinking d eta := by
  unfold mixtureFidelity fidelityFromShrinking
  field_simp [hd]
  ring

end

end

end QatlibQuantumMeasurement.Papers.BrussOpt98
