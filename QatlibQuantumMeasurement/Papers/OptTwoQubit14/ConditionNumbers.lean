module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Optimal two-qubit tomography (1409.4622v1): condition-number core

Algebraic core of Miranowicz, Bartkiewicz, Perina, Koashi, Imoto and Nori,
*Optimal two-qubit tomography based on local and global measurements: maximal
robustness against errors as described by condition numbers* (arXiv:1409.4622v1).

The file formalizes the verifiable core of the fixed edition: the norm condition
number of Eq. (8), its spectral-norm specialization `κ(A) = σmax(A)/σmin(A)` of
Eqs. (16)-(18), the universal lower bound `cond ≥ 1` of Eq. (10), the
Gastinel-Kahan relation `dist = 1/cond` of Eq. (12), the sharp relative-error
window of Eq. (15), the ill-conditioned `2 × 2` example of Eq. (2) with its two
displayed solutions, and the condition-number comparison of Table I, in which
Protocol 1 (16 generalized Pauli operators: twelve local, four Bell) attains the
optimal value `κ = 1`.

Not formalized: the singular value decomposition, the geometric Gastinel-Kahan
theorem, the Fisher-information and variance comparisons of the later sections,
and the measurement settings of Table II.
-/

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.OptTwoQubit14

/-! ## Condition numbers: Eqs. (8), (10) and (16)-(18) -/

/-- Eq. (8): the condition number `cond_{α,β}(A) = ‖A‖_{α,β} ‖A⁻¹‖_{β,α}` of a
nonsingular matrix, written as the product of the two subordinate norms. -/
public noncomputable def condNorm (nrmA nrmAinv : ℝ) : ℝ := nrmA * nrmAinv

/-- Eq. (10): whenever the product of the subordinate norms of `A` and `A⁻¹` is at
least one, the condition number of Eq. (8) is at least one. -/
public theorem one_le_condNorm (nrmA nrmAinv : ℝ) (h : 1 ≤ nrmA * nrmAinv) :
    1 ≤ condNorm nrmA nrmAinv := h

/-- Eq. (16): the spectral norm `‖A‖₂` is the largest singular value `σmax(A)`. -/
public noncomputable def spectralNorm (sigmaMax : ℝ) : ℝ := sigmaMax

/-- Eq. (17): the condition number based on the spectral norm,
`κ(A) = σmax(A)/σmin(A)`. -/
public noncomputable def kappa (sigmaMax sigmaMin : ℝ) : ℝ := sigmaMax / sigmaMin

/-- Eq. (18): `1/σmin(A)` is the reciprocal of the smallest singular value. -/
public noncomputable def invSigmaMin (sigmaMin : ℝ) : ℝ := 1 / sigmaMin

/-- Eqs. (8) and (17): the spectral condition number is the special case
`cond_{2,2}(A) = ‖A‖₂ ‖A⁻¹‖₂` with `‖A‖₂ = σmax` and `‖A⁻¹‖₂ = 1/σmin`. -/
public theorem kappa_eq_condNorm (sigmaMax sigmaMin : ℝ) :
    kappa sigmaMax sigmaMin = condNorm sigmaMax (invSigmaMin sigmaMin) := by
  simp [kappa, condNorm, invSigmaMin, div_eq_mul_inv]

/-- Eqs. (16) and (17): `κ(A) = ‖A‖₂/σmin(A)` with the spectral norm `‖A‖₂ = σmax`. -/
public theorem kappa_eq_spectralNorm_div (sigmaMax sigmaMin : ℝ) :
    kappa sigmaMax sigmaMin = spectralNorm sigmaMax / sigmaMin := by
  simp [kappa, spectralNorm]

/-- Eqs. (17) and (18): `κ(A) = σmax(A) (1/σmin(A))`. -/
public theorem kappa_eq_mul_invSigmaMin (sigmaMax sigmaMin : ℝ) :
    kappa sigmaMax sigmaMin = sigmaMax * invSigmaMin sigmaMin := by
  simp [kappa, invSigmaMin, div_eq_mul_inv]

/-- Eq. (18): `(1/σmin) σmin = 1` for a nonzero smallest singular value. -/
public theorem invSigmaMin_mul (sigmaMin : ℝ) (h : sigmaMin ≠ 0) :
    invSigmaMin sigmaMin * sigmaMin = 1 := by
  show 1 / sigmaMin * sigmaMin = 1
  rw [div_mul_cancel₀ _ h]

/-- Eqs. (10) and (17): for `0 < σmin ≤ σmax` the spectral condition number is at
least one. -/
public theorem one_le_kappa (sigmaMax sigmaMin : ℝ) (hmin : 0 < sigmaMin)
    (h : sigmaMin ≤ sigmaMax) : 1 ≤ kappa sigmaMax sigmaMin := by
  show 1 ≤ sigmaMax / sigmaMin
  rw [le_div_iff₀ hmin]
  simpa using h

/-- Eq. (17): the condition number is positive for positive singular values. -/
public theorem kappa_pos (sigmaMax sigmaMin : ℝ) (hmax : 0 < sigmaMax)
    (hmin : 0 < sigmaMin) : 0 < kappa sigmaMax sigmaMin := by
  show 0 < sigmaMax / sigmaMin
  exact div_pos hmax hmin

/-- Eq. (17): the condition number is one exactly when the largest and smallest
singular values coincide, the optimal point of Eq. (10). -/
public theorem kappa_eq_one_iff (sigmaMax sigmaMin : ℝ) (hmin : 0 < sigmaMin) :
    kappa sigmaMax sigmaMin = 1 ↔ sigmaMax = sigmaMin := by
  constructor
  · intro h
    change sigmaMax / sigmaMin = 1 at h
    have h' : sigmaMax / sigmaMin * sigmaMin = 1 * sigmaMin := by rw [h]
    rw [div_mul_cancel₀ _ (ne_of_gt hmin), one_mul] at h'
    exact h'
  · intro h
    change sigmaMax / sigmaMin = 1
    rw [h, div_self (ne_of_gt hmin)]

/-- A frame is maximally robust when its condition number attains the lower bound
of Eq. (10), i.e. `κ(A) = 1`. -/
public noncomputable def MaximallyRobust (sigmaMax sigmaMin : ℝ) : Prop :=
  kappa sigmaMax sigmaMin = 1

/-- Eqs. (10) and (17): maximal robustness is equivalent to `σmax = σmin`. -/
public theorem maximallyRobust_iff (sigmaMax sigmaMin : ℝ) (hmin : 0 < sigmaMin) :
    MaximallyRobust sigmaMax sigmaMin ↔ sigmaMax = sigmaMin := by
  unfold MaximallyRobust
  exact kappa_eq_one_iff sigmaMax sigmaMin hmin

/-- Eq. (17): increasing `σmax` at fixed positive `σmin` cannot decrease `κ`. -/
public theorem kappa_mono_sigmaMax (sigmaMax₁ sigmaMax₂ sigmaMin : ℝ)
    (hmin : 0 < sigmaMin) (h : sigmaMax₁ ≤ sigmaMax₂) :
    kappa sigmaMax₁ sigmaMin ≤ kappa sigmaMax₂ sigmaMin := by
  change sigmaMax₁ / sigmaMin ≤ sigmaMax₂ / sigmaMin
  rw [div_le_iff₀ hmin, div_mul_cancel₀ _ (ne_of_gt hmin)]
  exact h

/-! ## Gastinel-Kahan distance, Eq. (12) -/

/-- Eq. (12): the normalized distance `dist_{α,β}(A)` of a nonsingular matrix to
the set of singular matrices, as a function of its condition number. -/
public noncomputable def gastinelKahanDist (k : ℝ) : ℝ := 1 / k

/-- Eq. (12): `dist_{α,β}(A) cond_{α,β}(A) = 1`. -/
public theorem gastinelKahanDist_mul (k : ℝ) (hk : k ≠ 0) :
    gastinelKahanDist k * k = 1 := by
  show 1 / k * k = 1
  rw [div_mul_cancel₀ _ hk]

/-- Eqs. (10) and (12): a condition number at least one gives a distance to the
singular matrices of at most one. -/
public theorem gastinelKahanDist_le_one (k : ℝ) (hk : 0 < k) (h : 1 ≤ k) :
    gastinelKahanDist k ≤ 1 := by
  show 1 / k ≤ 1
  rw [div_le_iff₀ hk]
  simpa using h

/-- Eq. (12) at the optimum: a condition number of one gives a distance of one. -/
public theorem gastinelKahanDist_one : gastinelKahanDist 1 = 1 := by
  show (1 : ℝ) / 1 = 1
  norm_num

/-! ## Relative-error window, Eq. (15) -/

/-- The relative error `‖δv‖/‖v‖` of a quantity `v` with error `δv`, as used in
Eq. (15). -/
public noncomputable def relErr (dv v : ℝ) : ℝ := dv / v

/-- Eq. (15), lower bound: in the extremal direction `‖δx‖/‖x‖ = κ ‖δb‖/‖b‖` the
estimate `(1/κ) ‖δb‖/‖b‖ ≤ ‖δx‖/‖x‖` becomes `(1/κ) r ≤ κ r`, which holds for
`κ ≥ 1`. -/
public theorem relErr_lower_bound (k r : ℝ) (hk : 1 ≤ k) (hr : 0 ≤ r) :
    1 / k * r ≤ k * r := by
  have hkpos : 0 < k := lt_of_lt_of_le zero_lt_one hk
  have h1 : 1 / k ≤ 1 := by
    rw [div_le_iff₀ hkpos]
    simpa using hk
  exact mul_le_mul_of_nonneg_right (le_trans h1 hk) hr

/-- Eq. (15), upper bound: in the extremal direction
`‖δx‖/‖x‖ = κ ‖δb‖/‖b‖` with `κ ≥ 1` and `0 ≤ ‖δb‖`, the relative error of the
state dominates the relative error of the observation vector. -/
public theorem relErr_le_relErr_of_amplification (k db b dx x : ℝ) (hk : 1 ≤ k)
    (hb : 0 < b) (hdb : 0 ≤ db) (h : relErr dx x = k * relErr db b) :
    relErr db b ≤ relErr dx x := by
  rw [h]
  have hr : 0 ≤ relErr db b := by
    show 0 ≤ db / b
    exact div_nonneg hdb (le_of_lt hb)
  calc relErr db b = 1 * relErr db b := by ring
    _ ≤ k * relErr db b := mul_le_mul_of_nonneg_right hk hr

/-! ## The ill-conditioned `2 × 2` example, Eq. (2) -/

/-- Eq. (2): the rotation matrix `A = [[6, 7], [5, 6]]` acting on column vectors. -/
public noncomputable def exampleA : ℝ × ℝ → ℝ × ℝ := fun v =>
  (6 * v.1 + 7 * v.2, 5 * v.1 + 6 * v.2)

/-- Eq. (2): the inverse `A⁻¹ = [[6, -7], [-5, 6]]` displayed in the text. -/
public noncomputable def exampleAInv : ℝ × ℝ → ℝ × ℝ := fun v =>
  (6 * v.1 - 7 * v.2, -5 * v.1 + 6 * v.2)

/-- Eq. (2): `det A = 6·6 - 7·5 = 1` for the example matrix. -/
public theorem exampleA_det : (6 : ℝ) * 6 - 7 * 5 = 1 := by norm_num

/-- Eq. (2): the displayed inverse is a left inverse of `A`. -/
public theorem exampleA_inv_left (v : ℝ × ℝ) : exampleA (exampleAInv v) = v := by
  obtain ⟨x, y⟩ := v
  apply Prod.ext
  · show 6 * (6 * x - 7 * y) + 7 * (-5 * x + 6 * y) = x
    ring
  · show 5 * (6 * x - 7 * y) + 6 * (-5 * x + 6 * y) = y
    ring

/-- Eq. (2): the displayed inverse is a right inverse of `A`. -/
public theorem exampleA_inv_right (v : ℝ × ℝ) : exampleAInv (exampleA v) = v := by
  obtain ⟨x, y⟩ := v
  apply Prod.ext
  · show 6 * (6 * x + 7 * y) - 7 * (5 * x + 6 * y) = x
    ring
  · show -5 * (6 * x + 7 * y) + 6 * (5 * x + 6 * y) = y
    ring

/-- Eq. (2) and the text below it: for the observation vector `(0.7, 0.6)` the
reconstructed vector is `(0, 0.1)`. -/
public theorem exampleA_solution_first :
    exampleA ((0 : ℝ), 1 / 10) = (7 / 10, 3 / 5) := by
  apply Prod.ext
  · show 6 * (0 : ℝ) + 7 * (1 / 10) = 7 / 10
    norm_num
  · show 5 * (0 : ℝ) + 6 * (1 / 10) = 3 / 5
    norm_num

/-- Eq. (2) and the text below it: for the perturbed observation vector
`(0.71, 0.59)` the reconstructed vector is `(0.13, -0.01)`. -/
public theorem exampleA_solution_second :
    exampleA ((13 / 100 : ℝ), -(1 / 100)) = (71 / 100, 59 / 100) := by
  apply Prod.ext
  · show 6 * (13 / 100) + 7 * (-(1 / 100)) = 71 / 100
    norm_num
  · show 5 * (13 / 100) + 6 * (-(1 / 100)) = 59 / 100
    norm_num

/-- Eq. (2): the displayed inverse maps the perturbed data `(0.71, 0.59)` back to
`(0.13, -0.01)`, the amplification of the text below Eq. (2). -/
public theorem exampleA_inv_solution :
    exampleAInv ((71 / 100 : ℝ), 59 / 100) = (13 / 100, -(1 / 100)) := by
  apply Prod.ext
  · show 6 * (71 / 100) - 7 * (59 / 100) = 13 / 100
    norm_num
  · show -5 * (71 / 100) + 6 * (59 / 100) = -(1 / 100)
    norm_num

/-! ## Condition-number comparison of Table I -/

/-- Table I: condition number of Protocol 1 (optimal GPOs, local and global
measurements), `κ = 1`. -/
public noncomputable def condProtocol1 : ℝ := 1

/-- Table I: condition number of Protocol 2 (tensor products of Pauli operators,
local measurements), `κ = 2`. -/
public noncomputable def condProtocol2 : ℝ := 2

/-- Table I: condition number of Protocol 3 (James et al. basis), `κ = 60.1`. -/
public noncomputable def condProtocol3 : ℝ := 601 / 10

/-- Table I: condition number of Protocol 4 (standard separable basis), `κ = 9`. -/
public noncomputable def condProtocol4 : ℝ := 9

/-- Table I: condition number of Protocol 5 (mutually unbiased bases), `κ = 5`. -/
public noncomputable def condProtocol5 : ℝ := 5

/-- Table I: condition number of Protocol 6 (Gell-Mann GPOs), `κ = 2`. -/
public noncomputable def condProtocol6 : ℝ := 2

/-- Table I: condition number of Protocol 7 (Patera-Zassenhaus GPOs), `κ = 4`. -/
public noncomputable def condProtocol7 : ℝ := 4

/-- Table I: Protocol 1 attains the lower bound `κ = 1` of Eq. (10). -/
public theorem protocol1_cond_eq_one : condProtocol1 = 1 := rfl

/-- Table I: the condition numbers of the seven protocols satisfy
`κ(1) ≤ κ(2) ≤ κ(6) ≤ κ(7) ≤ κ(5) ≤ κ(4) ≤ κ(3)`, so Protocol 1 is optimal. -/
public theorem protocol_cond_ordering :
    condProtocol1 ≤ condProtocol2 ∧ condProtocol2 ≤ condProtocol6 ∧
      condProtocol6 ≤ condProtocol7 ∧ condProtocol7 ≤ condProtocol5 ∧
        condProtocol5 ≤ condProtocol4 ∧ condProtocol4 ≤ condProtocol3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [condProtocol1, condProtocol2, condProtocol3, condProtocol4, condProtocol5,
      condProtocol6, condProtocol7]

/-- Table I and the introduction: Protocol 5 (mutually unbiased bases) is five
times more sensitive to errors than the optimal Protocol 1, `κ(5) = 5 κ(1)`. -/
public theorem protocol5_five_times_worse :
    condProtocol5 = 5 * condProtocol1 := by
  norm_num [condProtocol1, condProtocol5]

/-- Table I and the introduction: Protocol 5 is two and a half times worse than the
Pauli-operator protocol 2, `κ(5) = (5/2) κ(2)`. -/
public theorem protocol5_vs_protocol2 :
    condProtocol5 = (5 / 2) * condProtocol2 := by
  norm_num [condProtocol2, condProtocol5]

/-- Table I: Protocol 1 is maximally robust, its condition number being the lower
bound `1` of Eq. (10). -/
public theorem protocol1_maximallyRobust : MaximallyRobust 1 1 := by
  unfold MaximallyRobust
  show (1 : ℝ) / 1 = 1
  norm_num

/-! ## Protocol 1: 16 GPOs, twelve local and four nonlocal -/

/-- Data-only record of how a two-qubit frame splits into locally measurable and
nonlocal (Bell) measurement operators. -/
public structure GPOSplit where
  localCount : ℕ
  nonlocalCount : ℕ

/-- Protocol 1 of Table I: of the 16 generalized Pauli operators (GPOs, Eq. (3)),
twelve are local and four are nonlocal. -/
public def protocol1GPOs : GPOSplit := ⟨12, 4⟩

/-- Table I, Eq. (3) and the abstract: Protocol 1 measures 16 GPOs, twelve locally
and four with Bell measurements. -/
public theorem protocol1GPOs_split :
    protocol1GPOs.localCount = 12 ∧ protocol1GPOs.nonlocalCount = 4 ∧
      protocol1GPOs.localCount + protocol1GPOs.nonlocalCount = 16 := by
  refine ⟨rfl, rfl, rfl⟩

end QatlibQuantumMeasurement.Papers.OptTwoQubit14

end
