module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.MSEAdaptPure20

/-! ## Pure states and the squared error of Eq. (12) -/

/-- Probability amplitudes of a pure state of a single qudit in a fixed orthonormal basis,
`|psi> = ∑ i, amp i |i>`. -/
public structure PureState (d : ℕ) where
  amp : Fin d → ℂ

/-- Normalization `∑ i, ‖amp i‖ ^ 2 = 1` of a pure state, kept as a proposition so that the
structure `PureState` stays data-only. -/
public noncomputable def PureState.Normalized {d : ℕ} (psi : PureState d) : Prop :=
  ∑ i, ‖psi.amp i‖ ^ 2 = 1

/-- Squared error of Eq. (12) between the amplitudes `z` of the unknown state and the
amplitudes `zt` of the estimate, `SE(z, z̃) = ∑ i, |z i − z̃ i| ^ 2`. -/
public noncomputable def SE {d : ℕ} (z zt : Fin d → ℂ) : ℝ :=
  ∑ i, ‖z i - zt i‖ ^ 2

/-- Eq. (12) attains its minimum at the true state: `SE(z, z) = 0`. -/
public theorem SE_self {d : ℕ} (z : Fin d → ℂ) : SE z z = 0 := by
  unfold SE
  exact Finset.sum_eq_zero fun i _ => by simp [pow_two]

/-- The squared error of Eq. (12) is nonnegative for every pair of amplitude vectors. -/
public theorem SE_nonneg {d : ℕ} (z zt : Fin d → ℂ) : 0 ≤ SE z zt := by
  unfold SE
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

/-- Eq. (12) for a normalized state estimated by the zero vector: the squared error equals
the unit norm of the state, `SE(z, 0) = ∑ i, |z i| ^ 2 = 1`. -/
public theorem PureState.se_eq_one_of_normalized {d : ℕ} (psi : PureState d)
    (h : psi.Normalized) : SE psi.amp (fun _ => 0) = 1 := by
  simpa [SE, PureState.Normalized] using h

/-! ## Interferometric measurement of the squared error, Eqs. (17) to (20) -/

/-- Probability `P2` of Eq. (19) of detecting the photon at the second output port of the
multi-arm interferometer, `P2 = (1/4) ∑ i, |z i − z̃ i| ^ 2`. -/
public noncomputable def p2 {d : ℕ} (z zt : Fin d → ℂ) : ℝ :=
  (1 / 4) * ∑ i, ‖z i - zt i‖ ^ 2

/-- Eq. (20), which generalizes Eq. (18) to `d > 2`: the squared error is four times the
measured detection probability, `SE(z, z̃) = 4 P2`. -/
public theorem SE_eq_four_p2 {d : ℕ} (z zt : Fin d → ℂ) : SE z zt = 4 * p2 z zt := by
  unfold SE p2
  ring

/-- Probability `P2` of Eq. (17) at the second output port of the two-arm Mach-Zehnder
interferometer, `P2 = (|z h − z̃ h| ^ 2 + |z v − z̃ v| ^ 2)/4`. -/
public noncomputable def p2Qubit (zh zv zh' zv' : ℂ) : ℝ :=
  ‖zh - zh'‖ ^ 2 / 4 + ‖zv - zv'‖ ^ 2 / 4

/-- Eq. (18): for a single polarization qubit the squared error of Eq. (12) equals `4 P2`,
with `P2` given by Eq. (17). -/
public theorem seQubit_eq_four_p2Qubit (zh zv zh' zv' : ℂ) :
    ‖zh - zh'‖ ^ 2 + ‖zv - zv'‖ ^ 2 = 4 * p2Qubit zh zv zh' zv' := by
  unfold p2Qubit
  ring

/-! ## The MSE of Eq. (21) -/

/-- Sample mean of the squared error over the `m` estimates of a Monte Carlo run, the
finite-sample form of the MSE of Eq. (21), `MSE(z) = E[SE(z, z̃) | z̃]`. -/
public noncomputable def sampleMSE {d m : ℕ} (z : Fin d → ℂ) (zt : Fin m → Fin d → ℂ) : ℝ :=
  (∑ k, SE z (zt k)) / (m : ℝ)

/-- Eq. (21): the mean squared error of a finite sample of estimates is nonnegative. -/
public theorem sampleMSE_nonneg {d m : ℕ} (z : Fin d → ℂ) (zt : Fin m → Fin d → ℂ) :
    0 ≤ sampleMSE z zt := by
  unfold sampleMSE
  exact div_nonneg (Finset.sum_nonneg fun k _ => SE_nonneg z (zt k)) (by positivity)

/-- Eq. (21): a sample all of whose estimates are exact has vanishing mean squared error. -/
public theorem sampleMSE_eq_zero {d m : ℕ} {z : Fin d → ℂ} {zt : Fin m → Fin d → ℂ}
    (h : ∀ k, zt k = z) : sampleMSE z zt = 0 := by
  simp [sampleMSE, h, SE_self]

/-! ## Fidelity form of the squared error -/

/-- Infidelity `I = 1 − c ^ 2` of a pure-state estimate whose overlap with the true state
has real part `c`. -/
public def infidelity (c : ℝ) : ℝ :=
  1 - c ^ 2

/-- Squared error of Eq. (12) written through the overlap `c = Re⟨z, z̃⟩` of two normalized
amplitude vectors, `SE = 2 − 2 c`. -/
public def seOfOverlap (c : ℝ) : ℝ :=
  2 - 2 * c

/-- Fidelity form of Eq. (12): the infidelity of a pure-state estimate is at most its squared
error, `1 − c ^ 2 ≤ 2 − 2 c`. -/
public theorem infidelity_le_se (c : ℝ) : infidelity c ≤ seOfOverlap c := by
  unfold infidelity seOfOverlap
  nlinarith [sq_nonneg (1 - c)]

/-- Eq. (12) in fidelity form, exactly: `1 − c ^ 2 = (2 − 2 c) − (1 − c) ^ 2`, so infidelity
and squared error differ by the squared overlap mismatch. -/
public theorem infidelity_eq_se_sub_sq (c : ℝ) :
    infidelity c = seOfOverlap c - (1 - c) ^ 2 := by
  unfold infidelity seOfOverlap
  ring

/-! ## Gill-Massar optimality bounds, Eqs. (9) to (11) -/

/-- Gill-Massar lower bound on the MSE of a pure-state estimate, Eq. (11),
`MSE_GM(d, N_T) = (d − 1)/N_T`. -/
public noncomputable def mseGillMassarPure (dim NT : ℝ) : ℝ :=
  (dim - 1) / NT

/-- Eq. (11) at `d = 2`: for a single qubit the Gill-Massar bound is `1/N_T`. -/
public theorem mseGillMassarPure_qubit (NT : ℝ) : mseGillMassarPure 2 NT = 1 / NT := by
  unfold mseGillMassarPure
  norm_num

/-- Gill-Massar infidelity bound for mixed states quoted in the introduction,
`I_GM = (d ^ 2 − 1)(d + 1)/(4 N_T)`. -/
public noncomputable def mseGillMassarMixed (dim NT : ℝ) : ℝ :=
  (dim ^ 2 - 1) * (dim + 1) / (4 * NT)

/-- The mixed-state bound quoted in the introduction is `(d + 1) ^ 2/4` times the pure-state
bound of Eq. (11). -/
public theorem mseGillMassarMixed_eq_factor_mul_pure (dim NT : ℝ) :
    mseGillMassarMixed dim NT = (dim + 1) ^ 2 / 4 * mseGillMassarPure dim NT := by
  unfold mseGillMassarMixed mseGillMassarPure
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- Trace of `J ^ (-1/2)` for the pure-state quantum Fisher matrix of Eq. (10), `J = 4 · 1`
on the `2 (d − 1)`-dimensional real tangent space: every eigenvalue of `J ^ (-1/2)` is `1/2`,
so the trace is `d − 1`. -/
public noncomputable def fisherInvSqrtTrace (dim : ℝ) : ℝ :=
  (2 * (dim - 1)) * (1 / 2)

/-- Eq. (10) evaluated: for `J = 4 · 1` the trace of `J ^ (-1/2)` equals `d − 1`. -/
public theorem fisherInvSqrtTrace_eq (dim : ℝ) : fisherInvSqrtTrace dim = dim - 1 := by
  unfold fisherInvSqrtTrace
  ring

/-- Gill-Massar bound of Eq. (9) for the identity weight matrix `W = 1`,
`tr(W C) = (tr √(J ^ (-1/2) W J ^ (-1/2))) ^ 2 / (N_T (d − 1))`. -/
public noncomputable def mseGillMassarIdentityWeight (trInvSqrt dim NT : ℝ) : ℝ :=
  trInvSqrt ^ 2 / (NT * (dim - 1))

/-- Eqs. (9) to (11): with `W = 1`, the pure-state Fisher matrix `J = 4 · 1` of Eq. (10) and
the trace `d − 1` of its inverse square root, the bound of Eq. (9) takes the value
`(d − 1)/N_T` of Eq. (11). -/
public theorem mseGillMassarPure_from_fisher (dim NT : ℝ) (hdim : dim - 1 ≠ 0) (hNT : NT ≠ 0) :
    mseGillMassarIdentityWeight (fisherInvSqrtTrace dim) dim NT = mseGillMassarPure dim NT := by
  unfold mseGillMassarIdentityWeight fisherInvSqrtTrace mseGillMassarPure
  have h : NT * (dim - 1) ≠ 0 := mul_ne_zero hNT hdim
  have h' : (dim - 1) * NT ≠ 0 := mul_ne_zero hdim hNT
  field_simp

/-! ## Adaptive Fisher-information scaling -/

/-- Fisher information of a two-stage adaptive protocol: `n0` copies in the first stage and
`NT − n0` copies in the second stage, each copy contributing Fisher information `f`. -/
public def fisherTwoStage (n0 NT f : ℝ) : ℝ :=
  n0 * f + (NT - n0) * f

/-- Adaptive Fisher-information scaling: the two stages carry the Fisher information of the
full ensemble, `n0 * f + (NT − n0) * f = NT * f`. -/
public theorem fisherTwoStage_eq_total (n0 NT f : ℝ) : fisherTwoStage n0 NT f = NT * f := by
  unfold fisherTwoStage
  ring

/-- The adaptive two-stage scheme obeys the same bound of Eq. (11) as a single-stage scheme
with the full ensemble, since only the total number of copies `n0 + (NT − n0) = NT` enters
the bound. -/
public theorem mseGillMassarPure_twoStage (dim n0 NT : ℝ) :
    mseGillMassarPure dim (n0 + (NT - n0)) = mseGillMassarPure dim NT := by
  unfold mseGillMassarPure
  have h : n0 + (NT - n0) = NT := by ring
  rw [h]

/-- Total number of copies used after `k` CSPSA iterations, `N_T = 2 N k`: each iteration
evaluates the squared error at two points with `N` copies per evaluation. -/
public def copiesAfterIterations (N k : ℝ) : ℝ :=
  2 * N * k

/-- Eq. (11) under the CSPSA sampling budget `N_T = 2 N k`: the bound reads
`(d − 1)/(2 N k)`. -/
public theorem mseGillMassarPure_cspsaCopies (dim N k : ℝ) :
    mseGillMassarPure dim (copiesAfterIterations N k) = (dim - 1) / (2 * N * k) := by
  simp [mseGillMassarPure, copiesAfterIterations]

/-! ## Twice the bound and the unitary extension -/

/-- Twice the pure-state Gill-Massar bound, `2 (d − 1)/N_T`, the MSE level approached by the
adaptive protocol after a few iterations. -/
public noncomputable def mseTwiceGillMassar (dim NT : ℝ) : ℝ :=
  2 * mseGillMassarPure dim NT

/-- Twice the bound of Eq. (11): `2 MSE_GM(d, N_T) = 2 (d − 1)/N_T`. -/
public theorem mseTwiceGillMassar_eq (dim NT : ℝ) :
    mseTwiceGillMassar dim NT = 2 * (dim - 1) / NT := by
  unfold mseTwiceGillMassar mseGillMassarPure
  ring

/-- Accuracy of the column-by-column estimation of an unknown unitary transformation,
`2 d` times the single-state bound of Eq. (11). -/
public noncomputable def mseUnitary (dim NT : ℝ) : ℝ :=
  2 * dim * mseGillMassarPure dim NT

/-- The unitary-transformation protocol reaches `2 d (d − 1)/N_T`, that is, `2 d` times the
single-state bound of Eq. (11). -/
public theorem mseUnitary_eq (dim NT : ℝ) : mseUnitary dim NT = 2 * dim * (dim - 1) / NT := by
  unfold mseUnitary mseGillMassarPure
  ring

end QatlibQuantumMeasurement.Papers.MSEAdaptPure20
