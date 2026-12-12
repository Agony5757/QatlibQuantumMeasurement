module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import QatlibQuantumMeasurement.Concepts.RelativeEntropy
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.VarQST10

open scoped BigOperators

/-! ## Gibbs/MaxEnt exponential family -/

section Gibbs

variable {ι : Type*} [Fintype ι]

/-- The Gibbs partition function `Z(beta) = sum_i exp(-beta H_i)` of the
exponential-family (MaxEnt) ansatz for the trace-one feasible set of Eq. (16). -/
public noncomputable def partitionFunction (H : ι → ℝ) (beta : ℝ) : ℝ :=
  ∑ i, Real.exp (-(beta * H i))

/-- The Gibbs (MaxEnt) weights `p_i = exp(-beta H_i) / Z(beta)`, the diagonal
form of the exponential-family state constrained by Eq. (16). -/
public noncomputable def gibbsWeight (H : ι → ℝ) (beta : ℝ) (i : ι) : ℝ :=
  Real.exp (-(beta * H i)) / partitionFunction H beta

/-- Expected energy `sum_i q_i H_i`, the diagonal form of `E = Tr(H rho)` in
Eq. (9). -/
public def expectedEnergy (H : ι → ℝ) (q : ι → ℝ) : ℝ :=
  ∑ i, q i * H i

/-- Shannon entropy `-sum_i q_i log q_i` of a probability vector. -/
public noncomputable def shannonEntropy (q : ι → ℝ) : ℝ :=
  -∑ i, q i * Real.log (q i)

/-- Relative entropy (Kullback-Leibler divergence) `sum_i q_i log(q_i / p_i)`,
the convex dual objective associated with the MaxEnt problem of Eq. (16). -/
public noncomputable def relativeEntropy (q p : ι → ℝ) : ℝ :=
  ∑ i, q i * Real.log (q i / p i)

/-- Gibbs free energy `F_beta(q) = beta * E(q) + sum_i q_i log q_i`, the
convex dual objective corresponding to the SDP (16). -/
public noncomputable def freeEnergy (H : ι → ℝ) (beta : ℝ) (q : ι → ℝ) : ℝ :=
  beta * expectedEnergy H q + ∑ i, q i * Real.log (q i)

/-- Positivity of the partition function for the MaxEnt ansatz of Eq. (16). -/
public theorem partitionFunction_pos (H : ι → ℝ) (beta : ℝ) [Nonempty ι] :
    0 < partitionFunction H beta := by
  unfold partitionFunction
  exact Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty

/-- Positivity of every Gibbs weight, the diagonal positivity constraint in
Eq. (16). -/
public theorem gibbsWeight_pos (H : ι → ℝ) (beta : ℝ) [Nonempty ι] (i : ι) :
    0 < gibbsWeight H beta i := by
  unfold gibbsWeight
  exact div_pos (Real.exp_pos _) (partitionFunction_pos H beta)

/-- Normalization of the Gibbs weights, the diagonal form of the trace-one
constraint `Tr(rho) = 1` in Eq. (16). -/
public theorem gibbsWeight_sum_eq_one (H : ι → ℝ) (beta : ℝ) [Nonempty ι] :
    ∑ i, gibbsWeight H beta i = 1 := by
  unfold gibbsWeight
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul]
  exact mul_inv_cancel₀ (ne_of_gt (partitionFunction_pos H beta))

/-- Pointwise Gibbs inequality `q - p <= q log(q / p)` for `q >= 0` and
`p > 0`, the termwise inequality behind the dual objective of Eq. (16), via
`Concepts.RelativeEntropy.gibbsTerm_nonneg`. -/
public theorem gibbs_term_nonneg {q p : ℝ} (hq : 0 ≤ q) (hp : 0 < p) :
    0 ≤ q * Real.log (q / p) - (q - p) :=
  QatlibQuantumMeasurement.Concepts.RelativeEntropy.gibbsTerm_nonneg hq hp

/-- Gibbs' inequality: nonnegativity of the relative entropy for probability
vectors `q` and a strictly positive reference vector `p`, the dual inequality
for the MaxEnt problem constrained as in Eq. (16), via
`Concepts.RelativeEntropy.relEntropy_nonneg`. -/
public theorem gibbs_inequality {q p : ι → ℝ}
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1)
    (hp0 : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1) :
    0 ≤ relativeEntropy q p :=
  QatlibQuantumMeasurement.Concepts.RelativeEntropy.relEntropy_nonneg hq0 hp0 (by linarith)

/-- Equality case of Gibbs' inequality: vanishing relative entropy forces
`q = p`, the uniqueness statement for the MaxEnt/Gibbs optimizer in Eq. (16),
via `Concepts.RelativeEntropy.relEntropy_eq_zero_imp`. -/
public theorem gibbs_inequality_eq {q p : ι → ℝ}
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1)
    (hp0 : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1)
    (h : relativeEntropy q p = 0) : q = p :=
  QatlibQuantumMeasurement.Concepts.RelativeEntropy.relEntropy_eq_zero_imp hq0 hp0 (by linarith) h

/-- Logarithm of a Gibbs weight, `log p_i = -beta H_i - log Z(beta)`, used to
expand the dual objective of Eq. (16). -/
public theorem log_gibbsWeight (H : ι → ℝ) (beta : ℝ) [Nonempty ι] (i : ι) :
    Real.log (gibbsWeight H beta i) =
      -(beta * H i) - Real.log (partitionFunction H beta) := by
  unfold gibbsWeight
  rw [Real.log_div (ne_of_gt (Real.exp_pos _)) (ne_of_gt (partitionFunction_pos H beta))]
  rw [Real.log_exp]

/-- Termwise Gibbs free-energy identity, matching the decomposition of the
expectation value in Eqs. (6) and (9). -/
public theorem relativeEntropy_gibbs_term (H : ι → ℝ) (beta : ℝ) [Nonempty ι]
    {q : ι → ℝ} (hq0 : ∀ i, 0 ≤ q i) (i : ι) :
    q i * Real.log (q i / gibbsWeight H beta i) =
      q i * Real.log (q i) + beta * q i * H i +
        q i * Real.log (partitionFunction H beta) := by
  rcases eq_or_lt_of_le (hq0 i) with hq0i | hqpos
  · rw [← hq0i]
    simp
  · have hqne : q i ≠ 0 := ne_of_gt hqpos
    have hpne : gibbsWeight H beta i ≠ 0 := ne_of_gt (gibbsWeight_pos H beta i)
    rw [Real.log_div hqne hpne, log_gibbsWeight H beta i]
    ring

/-- Gibbs free-energy identity `D(q || p_beta) = F_beta(q) + log Z(beta)`:
the relative entropy is the convex dual objective of the MaxEnt problem
constrained as in Eq. (16). -/
public theorem relativeEntropy_gibbs (H : ι → ℝ) (beta : ℝ) [Nonempty ι]
    {q : ι → ℝ} (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1) :
    relativeEntropy q (gibbsWeight H beta) =
      freeEnergy H beta q + Real.log (partitionFunction H beta) := by
  unfold relativeEntropy freeEnergy expectedEnergy
  have hcongr : ∑ i, q i * Real.log (q i / gibbsWeight H beta i) =
      ∑ i, (q i * Real.log (q i) + beta * q i * H i +
        q i * Real.log (partitionFunction H beta)) :=
    Finset.sum_congr rfl (fun i _ => relativeEntropy_gibbs_term H beta hq0 i)
  rw [hcongr, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hbeta : ∑ i, beta * q i * H i = beta * ∑ i, q i * H i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hlogZ : ∑ i, q i * Real.log (partitionFunction H beta) =
      Real.log (partitionFunction H beta) := by
    rw [← Finset.sum_mul, hq1, one_mul]
  rw [hbeta, hlogZ]
  ring

/-- The Gibbs state saturates the dual bound: `F_beta(p_beta) = -log Z(beta)`,
the value of the Lagrangian (11) at the MaxEnt solution. -/
public theorem freeEnergy_gibbs (H : ι → ℝ) (beta : ℝ) [Nonempty ι] :
    freeEnergy H beta (gibbsWeight H beta) =
      -Real.log (partitionFunction H beta) := by
  have hself : relativeEntropy (gibbsWeight H beta) (gibbsWeight H beta) = 0 := by
    unfold relativeEntropy
    refine Finset.sum_eq_zero (fun i _ => ?_)
    rw [div_self (ne_of_gt (gibbsWeight_pos H beta i))]
    simp
  have hid := relativeEntropy_gibbs (H := H) (beta := beta) (q := gibbsWeight H beta)
    (fun i => le_of_lt (gibbsWeight_pos H beta i))
    (gibbsWeight_sum_eq_one H beta)
  rw [hself] at hid
  linarith

/-- Gibbs variational inequality `-log Z(beta) <= F_beta(q)` for every
probability vector `q`, the convex dual bound corresponding to the SDP (16). -/
public theorem gibbs_freeEnergy_ge (H : ι → ℝ) (beta : ℝ) [Nonempty ι] {q : ι → ℝ}
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1) :
    -Real.log (partitionFunction H beta) ≤ freeEnergy H beta q := by
  have hrel := gibbs_inequality (q := q) (p := gibbsWeight H beta) hq0 hq1
    (fun i => gibbsWeight_pos H beta i) (gibbsWeight_sum_eq_one H beta)
  have hid := relativeEntropy_gibbs (H := H) (beta := beta) (q := q) hq0 hq1
  rw [hid] at hrel
  linarith

/-- Equality case of the Gibbs variational principle: the lower bound
`-log Z(beta)` is attained exactly at the Gibbs state, the uniqueness of the
MaxEnt optimizer in Eq. (16). -/
public theorem gibbs_freeEnergy_eq_iff (H : ι → ℝ) (beta : ℝ) [Nonempty ι]
    {q : ι → ℝ} (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1) :
    freeEnergy H beta q = -Real.log (partitionFunction H beta) ↔
      q = gibbsWeight H beta := by
  constructor
  · intro heq
    have hrel0 : relativeEntropy q (gibbsWeight H beta) = 0 := by
      rw [relativeEntropy_gibbs (H := H) (beta := beta) (q := q) hq0 hq1, heq]
      ring
    exact gibbs_inequality_eq hq0 hq1 (fun i => gibbsWeight_pos H beta i)
      (gibbsWeight_sum_eq_one H beta) hrel0
  · intro hqp
    rw [hqp]
    exact freeEnergy_gibbs H beta

/-- MaxEnt principle at fixed energy: among probability vectors with the same
energy as the Gibbs state, the Gibbs state maximizes entropy, the primal form
of the dual inequality (16). -/
public theorem maxEnt_entropy_le (H : ι → ℝ) (beta : ℝ) [Nonempty ι] {q : ι → ℝ}
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1)
    (henergy : expectedEnergy H q = expectedEnergy H (gibbsWeight H beta)) :
    shannonEntropy q ≤ shannonEntropy (gibbsWeight H beta) := by
  have hdual := gibbs_freeEnergy_ge H beta hq0 hq1
  have hgibbs := freeEnergy_gibbs H beta
  simp only [freeEnergy, shannonEntropy] at hdual hgibbs ⊢
  rw [henergy] at hdual
  linarith

/-- Legendre/supporting-line inequality for the log-partition function,
`log Z(beta) >= log Z(beta0) - (beta - beta0) E(beta0)`, expressing the
convexity of the dual objective associated with Eq. (16). -/
public theorem log_partition_tangent (H : ι → ℝ) (beta0 beta : ℝ) [Nonempty ι] :
    Real.log (partitionFunction H beta0) -
        (beta - beta0) * expectedEnergy H (gibbsWeight H beta0) ≤
      Real.log (partitionFunction H beta) := by
  have hdual := gibbs_freeEnergy_ge (H := H) (beta := beta)
    (q := gibbsWeight H beta0)
    (fun i => le_of_lt (gibbsWeight_pos H beta0 i))
    (gibbsWeight_sum_eq_one H beta0)
  have hgibbs := freeEnergy_gibbs H beta0
  simp only [freeEnergy, expectedEnergy] at hdual hgibbs ⊢
  linarith

end Gibbs

/-! ## Incomplete-information variational tomography -/

section Tomography

variable {K U : Type*} [Fintype K] [Fintype U]

/-- The known (measured) part of the expectation value in Eq. (6),
`sum_{lambda=1}^{N} omega_lambda p_lambda`. -/
public def knownEnergy (a p : K → ℝ) : ℝ :=
  ∑ k, a k * p k

/-- The unknown-subspace part of the expectation value in Eq. (6), linear in
the variational probabilities `q` on the unmeasured subspace. -/
public def unknownEnergy (b q : U → ℝ) : ℝ :=
  ∑ u, b u * q u

/-- Total expectation value decomposed as in Eq. (6). -/
public def totalEnergy (a : K → ℝ) (p : K → ℝ) (b : U → ℝ) (q : U → ℝ) : ℝ :=
  knownEnergy a p + unknownEnergy b q

/-- The remaining probability mass on the unknown subspace,
`m = 1 - sum_{lambda=1}^{N} p_lambda`, appearing in Eq. (9). -/
public def unknownMass (p : K → ℝ) : ℝ :=
  1 - ∑ k, p k

/-- A completion of the incomplete data: nonnegative unknown probabilities
summing to the residual mass `m`, the diagonal form of the trace-one
feasible set in Eq. (16). -/
public def IsCompletion (q : U → ℝ) (m : ℝ) : Prop :=
  (∀ u, 0 ≤ q u) ∧ (∑ u, q u = m)

/-- The residual unknown-subspace mass is nonnegative for subnormalized
measured probabilities, as required by the constraints of Eq. (16). -/
public theorem unknownMass_nonneg {p : K → ℝ} (_hp0 : ∀ k, 0 ≤ p k)
    (hp1 : ∑ k, p k ≤ 1) : 0 ≤ unknownMass p := by
  unfold unknownMass
  linarith

/-- Any completion of the incomplete data restores the trace-one normalization
`Tr(rho) = 1` of Eq. (16). -/
public theorem total_mass_one {p : K → ℝ} {q : U → ℝ}
    (hq : IsCompletion q (unknownMass p)) :
    ∑ k, p k + ∑ u, q u = 1 := by
  unfold IsCompletion at hq
  rcases hq with ⟨_, hq1⟩
  unfold unknownMass at hq1
  linarith

/-- Expectation of the diagonal cost operator of Eq. (8): putting unit
coefficients on the unknown subspace gives the total unknown mass, the energy
`E` of Eq. (9). -/
public theorem costOperator_expectation (q : U → ℝ) :
    unknownEnergy (fun _ => (1 : ℝ)) q = ∑ u, q u := by
  unfold unknownEnergy
  simp

/-- Lower variational bound for the unknown-subspace energy: every completion
has energy at least `m * lo`, the dual inequality associated with the
Lagrangian (15). -/
public theorem unknownEnergy_ge (b q : U → ℝ) {m lo : ℝ}
    (hq : IsCompletion q m) (hlo : ∀ u, lo ≤ b u) :
    m * lo ≤ unknownEnergy b q := by
  unfold IsCompletion at hq
  rcases hq with ⟨hq0, hq1⟩
  unfold unknownEnergy
  calc
    m * lo = ∑ u, lo * q u := by
      rw [← Finset.mul_sum, hq1]
      ring
    _ ≤ ∑ u, b u * q u :=
      Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_right (hlo u) (hq0 u))

/-- Upper variational bound for the unknown-subspace energy: every completion
has energy at most `m * hi`, the companion dual inequality of (15). -/
public theorem unknownEnergy_le (b q : U → ℝ) {m hi : ℝ}
    (hq : IsCompletion q m) (hhi : ∀ u, b u ≤ hi) :
    unknownEnergy b q ≤ m * hi := by
  unfold IsCompletion at hq
  rcases hq with ⟨hq0, hq1⟩
  unfold unknownEnergy
  calc
    ∑ u, b u * q u ≤ ∑ u, hi * q u :=
      Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_right (hhi u) (hq0 u))
    _ = m * hi := by
      rw [← Finset.mul_sum, hq1]
      ring

/-- The single-outcome completion concentrating all unknown mass `m` on `u0`,
used to construct feasible points of the program (16). -/
public def deltaMass [DecidableEq U] (m : ℝ) (u0 : U) : U → ℝ :=
  fun u => if u = u0 then m else 0

/-- The single-outcome completion is feasible whenever `m >= 0`, giving a
feasible point of the program (16). -/
public theorem deltaMass_isCompletion [DecidableEq U] {m : ℝ} (hm : 0 ≤ m) (u0 : U) :
    IsCompletion (deltaMass m u0) m := by
  unfold IsCompletion
  constructor
  · intro u
    unfold deltaMass
    by_cases h : u = u0
    · simpa [h] using hm
    · simp [h]
  · unfold deltaMass
    simp

/-- Energy of the single-outcome completion equals `m * b u0`, the value used
to saturate the variational bounds of (16). -/
public theorem deltaMass_energy [DecidableEq U] (b : U → ℝ) (m : ℝ) (u0 : U) :
    unknownEnergy b (deltaMass m u0) = m * b u0 := by
  unfold unknownEnergy deltaMass
  have h : ∑ u, b u * (if u = u0 then m else 0) =
      b u0 * (if u0 = u0 then m else 0) :=
    Finset.sum_eq_single u0
      (fun u _ hu => by simp [hu])
      (fun hu => absurd (Finset.mem_univ u0) hu)
  rw [h]
  have hif : (if u0 = u0 then m else 0) = m := by simp
  rw [hif]
  ring

/-- Sharpness of the lower variational bound: if `b` attains its lower bound
`lo` at `u0`, the single-outcome completion is feasible, attains `m * lo`,
and no completion can do better; this is strong duality for the lower program
associated with (16). -/
public theorem unknownEnergy_lower_sharp [DecidableEq U] (b : U → ℝ) {m lo : ℝ}
    (hm : 0 ≤ m) {u0 : U} (hmin : ∀ u, lo ≤ b u) (hatt : b u0 = lo) :
    IsCompletion (deltaMass m u0) m ∧
      unknownEnergy b (deltaMass m u0) = m * lo ∧
      ∀ q : U → ℝ, IsCompletion q m → m * lo ≤ unknownEnergy b q := by
  refine ⟨deltaMass_isCompletion (m := m) hm u0, ?_, ?_⟩
  · rw [deltaMass_energy b m u0, hatt]
  · intro q hq
    exact unknownEnergy_ge b q hq hmin

/-- Sharpness of the upper variational bound: if `b` attains its upper bound
`hi` at `u0`, the single-outcome completion is feasible, attains `m * hi`,
and no completion can do better; this is strong duality for the upper program
associated with (16). -/
public theorem unknownEnergy_upper_sharp [DecidableEq U] (b : U → ℝ) {m hi : ℝ}
    (hm : 0 ≤ m) {u0 : U} (hmax : ∀ u, b u ≤ hi) (hatt : b u0 = hi) :
    IsCompletion (deltaMass m u0) m ∧
      unknownEnergy b (deltaMass m u0) = m * hi ∧
      ∀ q : U → ℝ, IsCompletion q m → unknownEnergy b q ≤ m * hi := by
  refine ⟨deltaMass_isCompletion (m := m) hm u0, ?_, ?_⟩
  · rw [deltaMass_energy b m u0, hatt]
  · intro q hq
    exact unknownEnergy_le b q hq hmax

/-- Reliable estimation: every completion of the incomplete data gives an
unknown-subspace energy in the interval `[m * lo, m * hi]`, so the variational
estimates bracket the true expectation value as required by (16). -/
public theorem tomography_reliable_bounds (b : U → ℝ) {q : U → ℝ} {m lo hi : ℝ}
    (hq : IsCompletion q m) (hlo : ∀ u, lo ≤ b u) (hhi : ∀ u, b u ≤ hi) :
    m * lo ≤ unknownEnergy b q ∧ unknownEnergy b q ≤ m * hi :=
  ⟨unknownEnergy_ge b q hq hlo, unknownEnergy_le b q hq hhi⟩

/-- The total expectation value decomposed as in Eq. (6) is bracketed by the
known part plus the variational bounds on the unknown part. -/
public theorem totalEnergy_bracket (a : K → ℝ) (p : K → ℝ) (b : U → ℝ)
    {q : U → ℝ} {m lo hi : ℝ} (hq : IsCompletion q m)
    (hlo : ∀ u, lo ≤ b u) (hhi : ∀ u, b u ≤ hi) :
    knownEnergy a p + m * lo ≤ totalEnergy a p b q ∧
      totalEnergy a p b q ≤ knownEnergy a p + m * hi := by
  constructor
  · unfold totalEnergy
    linarith [unknownEnergy_ge b q hq hlo]
  · unfold totalEnergy
    linarith [unknownEnergy_le b q hq hhi]

end Tomography

end QatlibQuantumMeasurement.Papers.VarQST10
