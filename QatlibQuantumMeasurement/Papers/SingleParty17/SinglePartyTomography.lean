module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.SingleParty17

/-! ## Spectra and generalized Pauli constraints -/

/-- The generalized Pauli constraint `D(lam) = kappa0 + sum_j kappa_j lam_j` of Eq. (4),
evaluated on the occupation-number vector `lam` of the one-particle reduced density matrix. -/
public def generalizedPauliConstraint {ι : Type*} [Fintype ι]
    (kappa0 : ℝ) (kappa lam : ι → ℝ) : ℝ :=
  kappa0 + ∑ j, kappa j * lam j

/-- The `i`-th Pauli constraint `D_i(lam) = -lam_i^(2) + sum_{j != i} lam_j^(2)` of Eq. (1),
written in terms of the smaller eigenvalues `mu i = lam_i^(2)` of the single-qubit marginals,
with `lam_i^(1) = 1 - lam_i^(2)`; the bracketed summand collects the sum over all `j != i`. -/
public def qubitPauliConstraint {ι : Type*} [Fintype ι] (mu : ι → ℝ) (i : ι) : ℝ :=
  -mu i + ((∑ j, (1 - mu j)) - (1 - mu i))

/-- The rank-one density matrix `|psi><psi|` of a pure state vector, whose partial traces are
the single-party marginals considered in the paper. -/
public def pureState {n : Type*} (psi : n → ℂ) : Matrix n n ℂ :=
  fun i j => psi i * star (psi j)

/-- The one-particle reduced density matrix `rho_1 = Tr_2 |psi><psi|` of Eq. (5), for a real
pure state on a bipartite system with local index sets `a` and `b`. -/
public def reducedState {a b : Type*} [Fintype b] (psi : a × b → ℝ) : Matrix a a ℝ :=
  fun i i' => ∑ j, psi (i, j) * psi (i', j)

/-- The variance `Var = sum_k p_k d_k^2 - (sum_k p_k d_k)^2` of Eq. (9), specialized to a
spectrum with the two values `d1` and `d2` and the weights `p` and `1 - p`. -/
public def twoOutcomeVariance (p d1 d2 : ℝ) : ℝ :=
  p * d1 ^ 2 + (1 - p) * d2 ^ 2 - (p * d1 + (1 - p) * d2) ^ 2

/-! ## Linearity of the constraints and the qubit facet -/

/-- Eq. (4): the generalized Pauli constraint is affine in the spectrum, i.e. additive up to
the constant `kappa0`. This is the linearity behind the identity `<Psi|D_hat|Psi> = D(lam)`
used between Eqs. (2) and (3). -/
public theorem generalizedPauliConstraint_add {ι : Type*} [Fintype ι]
    (kappa0 : ℝ) (kappa lam lam' : ι → ℝ) :
    generalizedPauliConstraint kappa0 kappa (fun j => lam j + lam' j)
      = generalizedPauliConstraint kappa0 kappa lam
        + generalizedPauliConstraint kappa0 kappa lam' - kappa0 := by
  simp only [generalizedPauliConstraint, mul_add, Finset.sum_add_distrib]
  ring

/-- Eq. (1): written with the smaller eigenvalues `mu` of the single-qubit marginals, the
`i`-th Pauli constraint equals `N - 1 - sum_j mu_j` and hence does not depend on `i`. -/
public theorem qubitPauliConstraint_eq {ι : Type*} [Fintype ι] (mu : ι → ℝ) (i : ι) :
    qubitPauliConstraint mu i = (Fintype.card ι : ℝ) - 1 - ∑ j, mu j := by
  simp only [qubitPauliConstraint, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]
  ring

/-- Eq. (1): saturation of any single qubit Pauli constraint is equivalent to the facet
equation `sum_j mu_j = N - 1` of the polytope `P`. -/
public theorem qubitPauliConstraint_saturate {ι : Type*} [Fintype ι] (mu : ι → ℝ) (i : ι) :
    qubitPauliConstraint mu i = 0 ↔ ∑ j, mu j = (Fintype.card ι : ℝ) - 1 := by
  rw [qubitPauliConstraint_eq]
  constructor
  · intro h
    linarith
  · intro h
    linarith

/-! ## Selection rule implied by a saturated constraint (Eqs. (2) and (3)) -/

/-- Eqs. (2) and (3): if the constraint expectation `sum_i p_i d_i` vanishes and all spectral
values `d_i` are nonnegative, then every configuration with strictly positive `d_i` carries
zero weight `p_i`; this is the selection rule restricting the expansion of `|Psi>` to `I_D`. -/
public theorem saturated_selection_rule {ι : Type*} [Fintype ι] (p d : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hd : ∀ i, 0 ≤ d i) (hzero : ∑ i, p i * d i = 0) :
    ∀ i, 0 < d i → p i = 0 := by
  intro i hi
  have hnonneg : ∀ j, 0 ≤ p j * d j := fun j => mul_nonneg (hp j) (hd j)
  have hle : p i * d i ≤ ∑ j, p j * d j :=
    Finset.single_le_sum (fun j _ => hnonneg j) (Finset.mem_univ i)
  have hle0 : p i * d i ≤ 0 := by linarith
  have hpi : p i * d i = 0 := le_antisymm hle0 (hnonneg i)
  rcases mul_eq_zero.mp hpi with h | h
  · exact h
  · exact absurd h (ne_of_gt hi)

/-! ## Local reduced-state marginal identities (Eq. (5)) -/

/-- Eq. (5): the trace of the one-particle reduced density matrix `Tr_2 |psi><psi|` equals the
squared norm `sum_{i,j} psi_(i,j)^2` of the total state. -/
public theorem trace_reducedState {a b : Type*} [Fintype a] [Fintype b] (psi : a × b → ℝ) :
    Matrix.trace (reducedState psi) = ∑ i, ∑ j, psi (i, j) ^ 2 := by
  simp [Matrix.trace, reducedState, pow_two]

/-- Eq. (5): for a normalized total state, the single-party marginal is trace one,
`Tr rho_1 = 1`. -/
public theorem trace_reducedState_of_normalized {a b : Type*} [Fintype a] [Fintype b]
    (psi : a × b → ℝ) (h : ∑ i, ∑ j, psi (i, j) ^ 2 = 1) :
    Matrix.trace (reducedState psi) = 1 := by
  rw [trace_reducedState, h]

/-- Eq. (5): the marginal is linear in the total state, `Tr(c rho) = c Tr rho`, applied to the
`N`-fold normalization `rho_1 = N Tr_(N-1)|Psi><Psi|`. -/
public theorem trace_smul_marginal {n : Type*} [Fintype n] (c : ℝ) (rho : Matrix n n ℝ) :
    Matrix.trace (fun i j => c * rho i j) = c * Matrix.trace rho := by
  simp [Matrix.trace, Matrix.diag, Finset.mul_sum]

/-- Eq. (5): the one-particle reduced density matrix of an `N`-fermion state has trace `N`. -/
public theorem trace_marginal_eq_particle_number {n : Type*} [Fintype n] (N : ℝ)
    (rho : Matrix n n ℝ) (h : Matrix.trace rho = 1) :
    Matrix.trace (fun i j => N * rho i j) = N := by
  rw [trace_smul_marginal, h, mul_one]

/-! ## Global phase and parameter uniqueness -/

/-- The state `|Psi>` is reconstructed from `|Psi><Psi|` only up to a global phase: multiplying
the state vector by a phase `c` with `c * star c = 1` leaves the rank-one density matrix
of Eq. (2) unchanged. -/
public theorem pureState_smul_phase {n : Type*} (c : ℂ) (hc : c * star c = 1)
    (psi : n → ℂ) : pureState (fun i => c * psi i) = pureState psi := by
  ext i j
  simp only [pureState, star_mul]
  rw [show c * psi i * (star (psi j) * star c) = c * star c * (psi i * star (psi j)) by ring,
    hc, one_mul]

/-- Global-phase uniqueness criterion: two phases producing the same state vector coincide,
provided some amplitude of the state is nonzero. Hence the phase is a unique parameter of the
state vector for fixed `|Psi><Psi|`. -/
public theorem phase_parameter_unique {n : Type*} {c1 c2 : ℂ} {psi : n → ℂ}
    (i : n) (hpsi : psi i ≠ 0)
    (h : (fun j => c1 * psi j) = fun j => c2 * psi j) : c1 = c2 := by
  have hi : c1 * psi i = c2 * psi i := congrFun h i
  have hzero : (c1 - c2) * psi i = 0 := by rw [sub_mul, hi, sub_self]
  rcases mul_eq_zero.mp hzero with h0 | h0
  · exact sub_eq_zero.mp h0
  · exact absurd h0 hpsi

/-- Eq. (5): the trace of the rank-one density matrix is `sum_i |psi_i|^2`; in particular the
marginal of a normalized state is trace one. -/
public theorem trace_pureState {n : Type*} [Fintype n] (psi : n → ℂ) :
    Matrix.trace (pureState psi) = ∑ i, psi i * star (psi i) := by
  simp [Matrix.trace, pureState]

/-- The trace of the pure-state marginal is invariant under a global phase, so the marginal
data of Eq. (5) cannot distinguish the phase of `|Psi>`. -/
public theorem trace_pureState_phase_invariant {n : Type*} [Fintype n] (c : ℂ)
    (hc : c * star c = 1) (psi : n → ℂ) :
    Matrix.trace (pureState (fun i => c * psi i)) = Matrix.trace (pureState psi) := by
  rw [pureState_smul_phase c hc psi]

/-! ## Trace-preserving projections -/

/-- Trace-preserving projection relation: an idempotent projection `P` with `P * P = P`
satisfies `Tr(P * P) = Tr P`, the normalization used for the projection `P_D` of Eq. (15). -/
public theorem trace_projection_eq {n : Type*} [Fintype n] (P : Matrix n n ℂ)
    (hP : P * P = P) : Matrix.trace (P * P) = Matrix.trace P := by
  rw [hP]

/-! ## Variance, decay along the flow, and the projection bound (Eqs. (9)-(15)) -/

/-- Eq. (9): the two-outcome variance equals `p (1 - p) (d1 - d2)^2`, the standard algebraic
form of `Var = <D_hat^2> - <D_hat>^2`. -/
public theorem twoOutcomeVariance_eq (p d1 d2 : ℝ) :
    twoOutcomeVariance p d1 d2 = p * (1 - p) * (d1 - d2) ^ 2 := by
  simp only [twoOutcomeVariance]
  ring

/-- Eq. (9): the variance is nonnegative for probability weights, so the constraint value is
monotonically nonincreasing along the flow, `d/dt D(lam) = -2 Var <= 0`. -/
public theorem twoOutcomeVariance_nonneg (p d1 d2 : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ twoOutcomeVariance p d1 d2 := by
  rw [twoOutcomeVariance_eq]
  exact mul_nonneg (mul_nonneg hp0 (by linarith)) (sq_nonneg (d1 - d2))

/-- Eq. (10) at a two-level spectrum: for the spectral values `0` and `1` the variance equals
`D (1 - D)` with `D = 1 - p`, so the bound `Var >= D (1 - D)` is saturated. -/
public theorem twoOutcomeVariance_gap (p : ℝ) :
    twoOutcomeVariance p 0 1 = (1 - p) * (1 - (1 - p)) := by
  simp only [twoOutcomeVariance]
  ring

/-- Eq. (10): the lower bound `D (1 - D) >= 0` for the variance of a two-level spectrum, valid
for the constraint value `D = 1 - p` in the unit interval. -/
public theorem twoOutcomeVariance_gap_nonneg (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    0 ≤ twoOutcomeVariance p 0 1 := by
  rw [twoOutcomeVariance_gap]
  exact mul_nonneg (by linarith) (by linarith)

/-- Eq. (11): for `D` in `[0, 1/2]` the exact decay rate `-2 D (1 - D)` is bounded by the
linear rate `-D`, so that `0 <= D(lam(t)) <= D(lam(0)) e^{-t}`. -/
public theorem decay_bound (d : ℝ) (h0 : 0 ≤ d) (h1 : d ≤ 1 / 2) :
    -2 * d * (1 - d) ≤ -d := by
  have h2d : 2 * d ≤ 1 := by linarith
  have hsq : 2 * d ^ 2 ≤ d := by
    calc 2 * d ^ 2 = d * (2 * d) := by ring
      _ ≤ d * 1 := mul_le_mul_of_nonneg_left h2d h0
      _ = d := by ring
  linarith

/-- Eq. (15), Pythagorean identity: for a unit vector `psi` and the vector `phi = P_D psi`
of an orthogonal projection (so that `sum_i psi_i phi_i = sum_i phi_i^2`), the weight outside
the projection equals the squared distance, `1 - sum_i phi_i^2 = sum_i (psi_i - phi_i)^2`. -/
public theorem projection_weight_identity {n : Type*} [Fintype n] (psi phi : n → ℝ)
    (hnorm : ∑ i, psi i ^ 2 = 1)
    (horth : ∑ i, psi i * phi i = ∑ i, phi i ^ 2) :
    1 - ∑ i, phi i ^ 2 = ∑ i, (psi i - phi i) ^ 2 := by
  have hsquare : ∀ i, (psi i - phi i) ^ 2
      = psi i ^ 2 - 2 * (psi i * phi i) + phi i ^ 2 := fun i => by ring
  have hexp : (∑ i, (psi i - phi i) ^ 2)
      = (∑ i, psi i ^ 2) - 2 * (∑ i, psi i * phi i) + ∑ i, phi i ^ 2 := by
    simp only [hsquare]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hexp, hnorm, horth]
  ring

/-- Eq. (15): `1 - ||P_D Psi||^2 <= 2 D(lam)`, i.e. a squared distance bound of `2 D` implies
that the weight of `|Psi>` outside the zero-eigenspace of `D_hat` is at most `2 D(lam)`. -/
public theorem projection_weight_bound {n : Type*} [Fintype n] (psi phi : n → ℝ) (d : ℝ)
    (hnorm : ∑ i, psi i ^ 2 = 1)
    (horth : ∑ i, psi i * phi i = ∑ i, phi i ^ 2)
    (hdist : ∑ i, (psi i - phi i) ^ 2 ≤ 2 * d) :
    1 - ∑ i, phi i ^ 2 ≤ 2 * d := by
  have h := projection_weight_identity psi phi hnorm horth
  linarith

/-- Eq. (14): the stated square-root bound `||Psi_inf - Psi|| <= sqrt (2 D(lam))` follows from
the squared distance bound `||Psi_inf - Psi||^2 <= 2 D(lam)`. -/
public theorem distance_bound (d dist : ℝ) (hdist0 : 0 ≤ dist)
    (hdist : dist ^ 2 ≤ 2 * d) : dist ≤ Real.sqrt (2 * d) := by
  rw [← Real.sqrt_sq hdist0]
  exact Real.sqrt_le_sqrt hdist

end QatlibQuantumMeasurement.Papers.SingleParty17
