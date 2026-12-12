module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Few-basis quantum state tomography (2009.08216v1)

Algebraic and analytic core of Brandão, Kueng and França, *Fast and robust quantum state
tomography from few basis measurements* (arXiv:2009.08216v1).

Formalized here: the basis-measurement primitive of Eq. (1) and its normalization; the ℓ1
discrepancy and ensemble parameters of Rel. (2)-(3) together with their stability under
statistical noise (Sec. 4); the resource scalings of Theorem 1.1 and Eqs. (4)-(5); and the
algebraic phase and coherence recovery underlying pure-state reconstruction from few
orthonormal bases.
-/

namespace QatlibQuantumMeasurement.Papers.FewBasisQST20

@[expose] public section

/-! ## Outcome statistics of a basis measurement (Eq. (1)) -/

/-- The squared modulus `‖z‖^2 = (re z)^2 + (im z)^2` of a complex amplitude. -/
public noncomputable def absSq (z : ℂ) : ℝ := z.re ^ 2 + z.im ^ 2

/-- Eq. (1): the outcome probability `[p_U(ρ)]_i = ⟨i| U ρ U† |i⟩` is the `i`-th diagonal
entry of the rotated state, read as a real number. -/
public def outcomeProb {D : ℕ} (A : Matrix (Fin D) (Fin D) ℂ) (i : Fin D) : ℝ := (A i i).re

/-- Eq. (1): outcome statistics are additive in the rotated state. -/
public theorem outcomeProb_add {D : ℕ} (A B : Matrix (Fin D) (Fin D) ℂ) (i : Fin D) :
    outcomeProb (A + B) i = outcomeProb A i + outcomeProb B i := by
  simp [outcomeProb]

/-- Eq. (1): the entries of an outcome distribution sum to the trace of the rotated state, i.e.
basis measurements are normalized. -/
public theorem sum_outcomeProb {D : ℕ} (A : Matrix (Fin D) (Fin D) ℂ) :
    ∑ i, outcomeProb A i = (Matrix.trace A).re := by
  simp [outcomeProb, Matrix.trace]

/-! ## The ℓ1 discrepancy and the ensemble parameters of Rel. (2) -/

/-- Rel. (2): the ℓ1 distance `∑ i, |p i - q i|` between two outcome distributions. -/
public noncomputable def ell1 {D : ℕ} (p q : Fin D → ℝ) : ℝ := ∑ i, |p i - q i|

/-- Rel. (2): the ℓ1 distance between outcome distributions is non-negative. -/
public theorem ell1_nonneg {D : ℕ} (p q : Fin D → ℝ) : 0 ≤ ell1 p q :=
  Finset.sum_nonneg fun i _ => abs_nonneg (p i - q i)

/-- Rel. (2): the ℓ1 distance is symmetric. -/
public theorem ell1_comm {D : ℕ} (p q : Fin D → ℝ) : ell1 p q = ell1 q p := by
  unfold ell1
  exact Finset.sum_congr rfl fun i _ => abs_sub_comm (p i) (q i)

/-- Rel. (2): identical distributions have vanishing ℓ1 distance; this is the quantity tested in
line 7 of Algorithm 1. -/
public theorem ell1_self {D : ℕ} (p : Fin D → ℝ) : ell1 p p = 0 := by
  simp [ell1]

/-- Rel. (2): the ℓ1 distance satisfies the triangle inequality, the key ingredient for the
noise stability of the discrepancy statistic. -/
public theorem ell1_triangle {D : ℕ} (p q r : Fin D → ℝ) :
    ell1 p r ≤ ell1 p q + ell1 q r := by
  unfold ell1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h : p i - r i = (p i - q i) + (q i - r i) := by ring
  rw [h]
  exact abs_add_le (p i - q i) (q i - r i)

/-- Algorithm 1, lines 7-9: a strictly positive ℓ1 discrepancy certifies that the current guess
and the target have different outcome statistics, justifying an energy penalty. -/
public theorem ne_of_ell1_pos {D : ℕ} {p q : Fin D → ℝ} (h : 0 < ell1 p q) : p ≠ q := by
  rintro rfl
  rw [ell1_self] at h
  linarith

/-- Rel. (2)-(3): if the ℓ1 discrepancy dominates `theta_E(ρ)` times the Frobenius distance
`d = ‖ρ - σ‖` with `d > 0`, then the two outcome distributions differ. -/
public theorem ne_of_theta_mul_le {D : ℕ} {p q : Fin D → ℝ} {theta d : ℝ}
    (htheta : 0 < theta) (hd : 0 < d) (h : theta * d ≤ ell1 p q) : p ≠ q := by
  refine ne_of_ell1_pos ?_
  have hpos : 0 < theta * d := mul_pos htheta hd
  linarith

/-- Sec. 4 (noise robustness): if an estimated distribution is within `eta` of the true one in
ℓ1 distance, the discrepancy against a third distribution drops by at most `eta`. -/
public theorem ell1_close_sub {D : ℕ} {p q qhat : Fin D → ℝ} {gam eta : ℝ}
    (hgam : gam ≤ ell1 p q) (heta : ell1 q qhat ≤ eta) : gam - eta ≤ ell1 p qhat := by
  have h1 : ell1 p q ≤ ell1 p qhat + ell1 qhat q := ell1_triangle p qhat q
  have h2 : ell1 qhat q = ell1 q qhat := ell1_comm qhat q
  linarith

/-- Sec. 4: statistical errors of size at most `theta * d / 2` still let Algorithm 1 detect a
discrepancy of `theta * d`, so the threshold of Rel. (2) is stable under imperfect statistics. -/
public theorem robust_detection {D : ℕ} {p q qhat : Fin D → ℝ} {theta d eta : ℝ}
    (heta : eta ≤ theta * d / 2) (h : theta * d ≤ ell1 p q) (hnoise : ell1 q qhat ≤ eta) :
    theta * d / 2 ≤ ell1 p qhat := by
  have hstep : theta * d - eta ≤ ell1 p qhat := ell1_close_sub h hnoise
  linarith

/-- Sec. 2.2 (Helstrom): the optimal single-shot success probability `1/2 + d / 4` of
distinguishing two normalized states lies in `[1/2, 1]`, since their trace distance obeys
`0 ≤ d ≤ 2`. -/
public theorem helstrom_bounds {d : ℝ} (hd0 : 0 ≤ d) (hd2 : d ≤ 2) :
    (1 : ℝ) / 2 ≤ 1 / 2 + d / 4 ∧ 1 / 2 + d / 4 ≤ 1 := by
  constructor
  · linarith
  · linarith

/-! ## Resource scaling of Theorem 1.1 and Eqs. (4)-(5) -/

/-- Theorem 1.1: the number of Hamiltonian-update steps `T = O(r log D / (theta_E(ρ) ε)^2)`,
with `C` standing for the suppressed absolute constant. -/
public noncomputable def stepCount (C r dim theta eps : ℝ) : ℝ :=
  C * r * Real.log dim / (theta * eps) ^ 2

/-- Theorem 1.1: the size `L = O(log T / tau_E(ρ))` of the control loop that suppresses false
positives (Algorithm 1, lines 11-12). -/
public noncomputable def controlLoop (C tau T : ℝ) : ℝ := C * Real.log T / tau

/-- Eq. (4): the number of measurement settings `M = T L`. -/
public noncomputable def settingsCount (T L : ℝ) : ℝ := T * L

/-- Theorem 1.1: the number of measurement repetitions per basis, `O(D r / (theta_E(ρ) ε)^2)`. -/
public noncomputable def copiesPerBasis (C dim r theta eps : ℝ) : ℝ :=
  C * dim * r / (theta * eps) ^ 2

/-- Eq. (5): the sample complexity `N = M m`, the total number of state copies. -/
public noncomputable def totalCopies (M m : ℝ) : ℝ := M * m

/-- Eq. (4): a run of `T` steps, each consuming a control loop of `L ≥ 1` bases, needs at least
`T` measurement settings. -/
public theorem settingsCount_ge {T L : ℝ} (hL : 1 ≤ L) (hT : 0 ≤ T) :
    T ≤ settingsCount T L := by
  unfold settingsCount
  simpa using mul_le_mul_of_nonneg_left hL hT

/-- Eq. (4): with `T = C r log D / (theta ε)^2` steps and a control loop of size
`L = C' log T / tau`, the number of measurement settings is
`M = C C' r log D log T / (tau theta^2 ε^2)`. -/
public theorem settingsCount_factor (C C' r dim theta eps tau T : ℝ) (htheta : theta ≠ 0)
    (heps : eps ≠ 0) (htau : tau ≠ 0) :
    settingsCount (stepCount C r dim theta eps) (controlLoop C' tau T)
      = C * C' * r * Real.log dim * Real.log T / (tau * theta ^ 2 * eps ^ 2) := by
  unfold settingsCount stepCount controlLoop
  field_simp

/-- Eq. (5): `C r log D / (theta ε)^2` steps with `C' D r / (theta ε)^2` copies per basis give
the `D r^2 log D / (theta ε)^4` sample complexity of Theorem 1.1, i.e. the quartic accuracy
scaling at constant ensemble parameters. -/
public theorem sample_complexity_scaling (C C' dim r theta eps : ℝ) (htheta : theta ≠ 0)
    (heps : eps ≠ 0) :
    stepCount C r dim theta eps * copiesPerBasis C' dim r theta eps
      = C * C' * dim * r ^ 2 * Real.log dim / (theta * eps) ^ 4 := by
  unfold stepCount copiesPerBasis
  field_simp

/-- Eq. (5): the total number of copies `N = M m` is monotone in the settings count and in the
copies per setting, so lower bounds on both transfer to `N`. -/
public theorem totalCopies_ge {M m A B : ℝ} (hM : A ≤ M) (hm : B ≤ m) (hB : 0 ≤ B)
    (hM0 : 0 ≤ M) : A * B ≤ totalCopies M m := by
  unfold totalCopies
  exact mul_le_mul hM hm hB hM0

/-! ## Algebraic phase and coherence recovery from few orthonormal bases -/

/-- A unit-modulus phase rescales squared moduli multiplicatively: `‖z w‖^2 = ‖z‖^2 ‖w‖^2`. -/
public theorem absSq_mul (z w : ℂ) : absSq (z * w) = absSq z * absSq w := by
  simp only [absSq, Complex.mul_re, Complex.mul_im]
  ring

/-- Eq. (1): populations are non-negative, so `absSq` is a legitimate outcome probability. -/
public theorem absSq_nonneg (z : ℂ) : 0 ≤ absSq z := by
  unfold absSq
  exact add_nonneg (sq_nonneg z.re) (sq_nonneg z.im)

/-- The algebraic form of a unit-modulus phase: `z * star z` is the squared modulus, so
`‖c‖^2 = 1` is exactly `c * star c = 1`, the gauge freedom of pure-state reconstruction. -/
public theorem mul_star_self (z : ℂ) : z * star z = (absSq z : ℂ) := by
  apply Complex.ext
  · simp only [absSq, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re]
    ring
  · simp only [absSq, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_im]
    ring

/-- Global phase invariance: multiplying a pure state by a phase `c` with `‖c‖^2 = 1` leaves
every coherence `psi_i star psi_j`, and hence by Eq. (1) every basis reading, unchanged. -/
public theorem coherence_phase_invariant {D : ℕ} (psi : Fin D → ℂ) (c : ℂ) (hc : absSq c = 1) :
    ∀ i j, (c * psi i) * star (c * psi j) = psi i * star (psi j) := by
  intro i j
  have hc1 : c * star c = 1 := by
    rw [mul_star_self, hc]
    norm_num
  rw [star_mul]
  calc (c * psi i) * (star (psi j) * star c)
      = (c * star c) * (psi i * star (psi j)) := by ring
    _ = psi i * star (psi j) := by rw [hc1, one_mul]

/-- Eq. (1) in the balanced basis `{|i⟩ ± |j⟩}/√2`: the measured population of
`(|i⟩ + |j⟩)/√2`, minus half of each computational-basis population, is the real part of the
coherence `psi_i star psi_j`. -/
public theorem coherence_re_eq (x y : ℂ) :
    absSq (x + y) / 2 - absSq x / 2 - absSq y / 2 = (x * star y).re := by
  simp only [absSq, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  ring

/-- Eq. (1) in the imaginary balanced basis `{|i⟩ ± I|j⟩}/√2`: the same combination of
populations is the imaginary part of the coherence `psi_i star psi_j`. -/
public theorem coherence_im_eq (x y : ℂ) :
    absSq (x + Complex.I * y) / 2 - absSq x / 2 - absSq y / 2 = (x * star y).im := by
  simp only [absSq, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- Three families of orthonormal bases determine every coherence of a pure state: if two
amplitude vectors give identical populations in the computational basis, in every balanced
basis `{|i⟩ ± |j⟩}/√2` and in every basis `{|i⟩ ± I|j⟩}/√2`, then
`phi_i star phi_j = psi_i star psi_j` for all `i, j`. -/
public theorem coherence_eq_of_readings_eq {D : ℕ} {psi phi : Fin D → ℂ}
    (h_pop : ∀ i, absSq (phi i) = absSq (psi i))
    (h_bal : ∀ i j, absSq (phi i + phi j) = absSq (psi i + psi j))
    (h_imag : ∀ i j, absSq (phi i + Complex.I * phi j) = absSq (psi i + Complex.I * psi j)) :
    ∀ i j, phi i * star (phi j) = psi i * star (psi j) := by
  intro i j
  apply Complex.ext
  · have h1 := coherence_re_eq (phi i) (phi j)
    have h2 := coherence_re_eq (psi i) (psi j)
    rw [h_bal i j, h_pop i, h_pop j] at h1
    rw [← h1, h2]
  · have h1 := coherence_im_eq (phi i) (phi j)
    have h2 := coherence_im_eq (psi i) (psi j)
    rw [h_imag i j, h_pop i, h_pop j] at h1
    rw [← h1, h2]

/-- Gauge-fixed uniqueness: if all coherences agree and both states carry the same non-zero
real reference amplitude at `i0`, then the states coincide; this is the residual freedom left
once the global phase has been fixed as in `coherence_phase_invariant`. -/
public theorem pure_state_eq_of_coherence_eq {D : ℕ} {psi phi : Fin D → ℂ} {i0 : Fin D} {r : ℝ}
    (hr : r ≠ 0) (hpsi : psi i0 = (r : ℂ)) (hphi : phi i0 = (r : ℂ))
    (h : ∀ i j, phi i * star (phi j) = psi i * star (psi j)) : phi = psi := by
  funext i
  have hi : phi i * star (r : ℂ) = psi i * star (r : ℂ) := by
    have h0 := h i i0
    rwa [hphi, hpsi] at h0
  have hrC : (r : ℂ) ≠ 0 := by
    intro hz
    exact hr (by simpa using hz)
  have hreal : star (r : ℂ) = (r : ℂ) := by simp
  rw [hreal] at hi
  exact mul_right_cancel₀ hrC hi

/-- Few-basis pure-state reconstruction: two pure states with identical outcome statistics in
the computational basis, in all balanced bases `{|i⟩ ± |j⟩}/√2`, in all bases
`{|i⟩ ± I|j⟩}/√2`, and with the same non-zero real reference amplitude, coincide; combined
with `coherence_phase_invariant` this is recovery up to a single global phase. -/
public theorem pure_state_recovery {D : ℕ} {psi phi : Fin D → ℂ} {i0 : Fin D} {r : ℝ}
    (hr : r ≠ 0) (hpsi : psi i0 = (r : ℂ)) (hphi : phi i0 = (r : ℂ))
    (h_pop : ∀ i, absSq (phi i) = absSq (psi i))
    (h_bal : ∀ i j, absSq (phi i + phi j) = absSq (psi i + psi j))
    (h_imag : ∀ i j, absSq (phi i + Complex.I * phi j) = absSq (psi i + Complex.I * psi j)) :
    phi = psi :=
  pure_state_eq_of_coherence_eq hr hpsi hphi (coherence_eq_of_readings_eq h_pop h_bal h_imag)

end

end QatlibQuantumMeasurement.Papers.FewBasisQST20
