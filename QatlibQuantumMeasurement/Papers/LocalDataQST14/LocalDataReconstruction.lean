module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import QatlibQuantumMeasurement.Concepts.RelativeEntropy

open scoped ComplexOrder Matrix

namespace QatlibQuantumMeasurement.Papers.LocalDataQST14

@[expose] public section

/-! ## Density matrices and trace identities -/

/-- A density matrix (state) on a finite index set: positive semidefinite with unit
trace. This is the notion of state used in 1407.2658v1, Sec. "Reconstruction entropy". -/
public def IsState {n : Type*} [Fintype n] (rho : Matrix n n ℂ) : Prop :=
  rho.PosSemidef ∧ rho.trace = 1

/-- The state space is convex: a convex combination of two density matrices is again a
density matrix. This is the convexity of the set `C` of states consistent with the
local data in 1407.2658v1, Sec. "Reconstruction entropy". -/
public theorem state_convex {n : Type*} [Fintype n] {rho sigma : Matrix n n ℂ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hrho : IsState rho) (hsigma : IsState sigma) :
    IsState (p • rho + (1 - p) • sigma) := by
  refine ⟨?_, ?_⟩
  · exact (hrho.1.smul hp0).add (hsigma.1.smul (by linarith))
  · have h1 : (p • rho + (1 - p) • sigma).trace
        = p • rho.trace + (1 - p) • sigma.trace := by
      rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul]
    rw [h1, hrho.2, hsigma.2, Algebra.smul_def, Algebra.smul_def]
    simp

/-- Cyclicity of the trace, `tr(σ H) = tr(H σ)`, which allows a local Hamiltonian term
to be evaluated on either side of a state, as in Eq. (8) of 1407.2658v1. -/
public theorem trace_cyclic {n : Type*} [Fintype n] (A B : Matrix n n ℂ) :
    (A * B).trace = (B * A).trace :=
  Matrix.trace_mul_comm A B

/-- Projection identity `tr(σ (1 - P)) = tr σ - tr(σ P)` behind Eq. (18) of
1407.2658v1, where `1 - ρ` projects onto the orthogonal complement of the ground
state. -/
public theorem trace_projection_complement {n : Type*} [Fintype n] [DecidableEq n]
    (sigma P : Matrix n n ℂ) :
    (sigma * (1 - P)).trace = sigma.trace - (sigma * P).trace := by
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub]

/-! ## Boltzmann states, entropy, and local data -/

/-- A probability distribution on a finite configuration space, the commutative
analogue of a density matrix. -/
public def IsProbability {α : Type*} [Fintype α] (p : α → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

/-- Eq. (7): the expectation of the nonnegative operator `H - E0` is nonnegative in any
state. -/
public theorem energy_excess_nonneg {α : Type*} [Fintype α] {p A : α → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hA : ∀ x, 0 ≤ A x) : 0 ≤ ∑ x, p x * A x :=
  Finset.sum_nonneg (fun x _ => mul_nonneg (hp x) (hA x))

/-- Eq. (10): a state with vanishing energy excess above the ground energy is supported
on the ground space, i.e. on the null space of `H - E0`. -/
public theorem support_subset_nullspace {α : Type*} [Fintype α] {p A : α → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hA : ∀ x, 0 ≤ A x) (h0 : ∑ x, p x * A x = 0) :
    ∀ x, p x ≠ 0 → A x = 0 := by
  intro x hx
  by_contra hAx
  have hpx : 0 < p x := lt_of_le_of_ne (hp x) (Ne.symm hx)
  have hAx' : 0 < A x := lt_of_le_of_ne (hA x) (Ne.symm hAx)
  have hterm : 0 < p x * A x := mul_pos hpx hAx'
  have hle : p x * A x ≤ ∑ y, p y * A y :=
    Finset.single_le_sum (fun y _ => mul_nonneg (hp y) (hA y)) (Finset.mem_univ x)
  rw [h0] at hle
  linarith

/-- Unique determination criterion (Eqs. (7)-(10) of 1407.2658v1): if the ground space
of the Hamiltonian is one-dimensional, with unique zero `x0` of the energy excess `A`,
then the maximal-entropy state `p` and the ground state `rho` coincide, so the global
state is uniquely determined by local data. -/
public theorem eq_of_unique_ground {α : Type*} [Fintype α] {p rho A : α → ℝ} {x0 : α}
    (hp : ∀ x, 0 ≤ p x) (hrho : ∀ x, 0 ≤ rho x) (hA : ∀ x, 0 ≤ A x)
    (huniq : ∀ x, A x = 0 ↔ x = x0)
    (h0p : ∑ x, p x * A x = 0) (h0r : ∑ x, rho x * A x = 0)
    (hp1 : ∑ x, p x = 1) (hrho1 : ∑ x, rho x = 1) : p = rho := by
  have hpnull := support_subset_nullspace hp hA h0p
  have hrnul := support_subset_nullspace hrho hA h0r
  have hpzero : ∀ y, y ≠ x0 → p y = 0 := by
    intro y hy
    by_contra hne
    exact hy ((huniq y).mp (hpnull y hne))
  have hrzero : ∀ y, y ≠ x0 → rho y = 0 := by
    intro y hy
    by_contra hne
    exact hy ((huniq y).mp (hrnul y hne))
  have hps : p x0 = 1 := by
    have hsingle : ∑ y, p y = p x0 := by
      apply Finset.sum_eq_single x0
      · intro b _ hb
        exact hpzero b hb
      · intro h
        exact absurd (Finset.mem_univ x0) h
    rw [← hsingle, hp1]
  have hrs : rho x0 = 1 := by
    have hsingle : ∑ y, rho y = rho x0 := by
      apply Finset.sum_eq_single x0
      · intro b _ hb
        exact hrzero b hb
      · intro h
        exact absurd (Finset.mem_univ x0) h
    rw [← hsingle, hrho1]
  funext x
  by_cases hx : x = x0
  · rw [hx, hps, hrs]
  · rw [hpzero x hx, hrzero x hx]

/-- Eq. (3): the generalized Boltzmann state `σ = Z⁻¹ exp (-∑ i, λ i O i)`, with
partition function `Z = ∑ x, exp (-∑ i, λ i O i x)`. -/
public noncomputable def gibbs {α ι : Type*} [Fintype α] [Fintype ι] (lam : ι → ℝ)
    (O : ι → α → ℝ) (x : α) : ℝ :=
  Real.exp (-(∑ i, lam i * O i x)) / ∑ y, Real.exp (-(∑ i, lam i * O i y))

/-- Eq. (3): the Boltzmann weights are strictly positive. -/
public theorem gibbs_pos {α ι : Type*} [Fintype α] [Fintype ι] [Nonempty α]
    (lam : ι → ℝ) (O : ι → α → ℝ) (x : α) : 0 < gibbs lam O x := by
  have hZ : 0 < ∑ y, Real.exp (-(∑ i, lam i * O i y)) :=
    Finset.sum_pos (fun y _ => Real.exp_pos _) Finset.univ_nonempty
  unfold gibbs
  exact div_pos (Real.exp_pos _) hZ

/-- Eq. (3): the Boltzmann weights are normalized, so that `σ` is a state. -/
public theorem gibbs_sum_eq_one {α ι : Type*} [Fintype α] [Fintype ι] [Nonempty α]
    (lam : ι → ℝ) (O : ι → α → ℝ) : ∑ x, gibbs lam O x = 1 := by
  have hZ : (∑ y, Real.exp (-(∑ i, lam i * O i y))) ≠ 0 :=
    ne_of_gt (Finset.sum_pos (fun y _ => Real.exp_pos _) Finset.univ_nonempty)
  simp only [gibbs, div_eq_mul_inv]
  rw [← Finset.sum_mul]
  exact mul_inv_cancel₀ hZ

/-- Eq. (3): the Boltzmann state is a probability distribution, hence a legitimate
candidate in the variational problem of Eq. (2). -/
public theorem gibbs_is_probability {α ι : Type*} [Fintype α] [Fintype ι] [Nonempty α]
    (lam : ι → ℝ) (O : ι → α → ℝ) : IsProbability (gibbs lam O) :=
  ⟨fun x => le_of_lt (gibbs_pos lam O x), gibbs_sum_eq_one lam O⟩

/-- Eq. (11): the thermal state at temperature `T` is the Boltzmann state with the
single coupling `λ = 1/T` multiplying the Hamiltonian. -/
public noncomputable def thermal_state {α : Type*} [Fintype α] (T : ℝ) (H : α → ℝ)
    (x : α) : ℝ :=
  gibbs (fun _ : Unit => (1 : ℝ) / T) (fun _ : Unit => H) x

/-- Eq. (11): the thermal state is normalized. -/
public theorem thermal_state_sum_eq_one {α : Type*} [Fintype α] [Nonempty α] {T : ℝ}
    (H : α → ℝ) : ∑ x, thermal_state T H x = 1 := by
  simpa [thermal_state] using
    gibbs_sum_eq_one (α := α) (ι := Unit) (fun _ : Unit => (1 : ℝ) / T)
      (fun _ : Unit => H)

/-- The entropy `S(p) = -∑ x, p x log p x`, the commutative form of
`S(σ) = -tr(σ log σ)` used in 1407.2658v1, Sec. "Reconstruction entropy". -/
public noncomputable def entropy {α : Type*} [Fintype α] (p : α → ℝ) : ℝ :=
  -∑ x, p x * Real.log (p x)

/-- Eq. (12): the relative entropy `S(p|q) = ∑ x, p x (log p x - log q x)`. -/
public noncomputable def rel_entropy {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ :=
  ∑ x, p x * (Real.log (p x) - Real.log (q x))

/-- Eqs. (13)-(15): if `log q` is a sum of local operators whose expectation value
agrees in `p` and `q` (the consistency condition Eq. (14)), then the relative entropy
reduces to `S(q) - S(p)`. -/
public theorem rel_entropy_eq_entropy_sub {α : Type*} [Fintype α] {p q : α → ℝ}
    (h : ∑ x, p x * Real.log (q x) = ∑ x, q x * Real.log (q x)) :
    rel_entropy p q = entropy q - entropy p := by
  have hsplit : rel_entropy p q
      = (∑ x, p x * Real.log (p x)) - ∑ x, p x * Real.log (q x) := by
    simp only [rel_entropy, mul_sub, Finset.sum_sub_distrib]
  rw [hsplit, h]
  simp only [entropy]
  ring

/-- Eq. (12): the diagonal-state relative entropy is nonnegative for full-rank
distributions by the shared finite-support Gibbs inequality. -/
public theorem rel_entropy_nonneg {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 < q x)
    (hp1 : ∑ x, p x = 1) (hq1 : ∑ x, q x = 1) :
    0 ≤ rel_entropy p q := by
  simp only [rel_entropy, mul_sub, Finset.sum_sub_distrib]
  exact sub_nonneg.mpr
    (QatlibQuantumMeasurement.Concepts.RelativeEntropy.sum_mul_log_le_sum_mul_log
      hp hq (hp1.trans hq1.symm))

/-- Eq. (2): if the Boltzmann state `q` reproduces the local data of `p` (Eq. (14)),
then `q` has entropy at least that of `p`; this is the maximum-entropy property of the
reconstruction. -/
public theorem entropy_le_of_consistent {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 < q x)
    (hp1 : ∑ x, p x = 1) (hq1 : ∑ x, q x = 1)
    (h : ∑ x, p x * Real.log (q x) = ∑ x, q x * Real.log (q x)) :
    entropy p ≤ entropy q := by
  have hnonneg := rel_entropy_nonneg hp hq hp1 hq1
  rw [rel_entropy_eq_entropy_sub h] at hnonneg
  linarith

/-- Eq. (8): states with identical local data on a region have identical expectation
values for every observable supported on that region. -/
public theorem local_expectation_eq_of_marginal_eq {α β : Type*} [Fintype α] [Fintype β]
    (p q : α × β → ℝ) (f : α → ℝ)
    (h : ∀ a, ∑ b, p (a, b) = ∑ b, q (a, b)) :
    ∑ x, p x * f x.1 = ∑ x, q x * f x.1 := by
  have hp : ∑ x, p x * f x.1 = ∑ a, (∑ b, p (a, b)) * f a := by
    simp only [Fintype.sum_prod_type, Finset.sum_mul]
  have hq : ∑ x, q x * f x.1 = ∑ a, (∑ b, q (a, b)) * f a := by
    simp only [Fintype.sum_prod_type, Finset.sum_mul]
  rw [hp, hq]
  simp only [h]

/-- Eq. (9): if two states agree on every local term of a Hamiltonian, they agree on the
total energy, so the energy is computable from local data. -/
public theorem energy_expectation_eq_of_termwise {α ι : Type*} [Fintype α] [Fintype ι]
    (p q : α → ℝ) (Hx : ι → α → ℝ) (w : ι → ℝ)
    (h : ∀ i, ∑ x, p x * Hx i x = ∑ x, q x * Hx i x) :
    ∑ x, p x * (∑ i, w i * Hx i x) = ∑ x, q x * (∑ i, w i * Hx i x) := by
  have hp : ∑ x, p x * (∑ i, w i * Hx i x) = ∑ i, w i * ∑ x, p x * Hx i x := by
    calc ∑ x, p x * (∑ i, w i * Hx i x)
        = ∑ x, ∑ i, p x * (w i * Hx i x) := by simp only [Finset.mul_sum]
      _ = ∑ i, ∑ x, p x * (w i * Hx i x) := Finset.sum_comm
      _ = ∑ i, w i * ∑ x, p x * Hx i x := by
            apply Finset.sum_congr rfl
            intro i _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro x _
            ring
  have hq : ∑ x, q x * (∑ i, w i * Hx i x) = ∑ i, w i * ∑ x, q x * Hx i x := by
    calc ∑ x, q x * (∑ i, w i * Hx i x)
        = ∑ x, ∑ i, q x * (w i * Hx i x) := by simp only [Finset.mul_sum]
      _ = ∑ i, ∑ x, q x * (w i * Hx i x) := Finset.sum_comm
      _ = ∑ i, w i * ∑ x, q x * Hx i x := by
            apply Finset.sum_congr rfl
            intro i _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro x _
            ring
  rw [hp, hq]
  simp only [h]

/-- Eq. (16): the local data of `q` reproduce those of `p` up to `L1` error `eps`. -/
public def local_error {α : Type*} [Fintype α] (p q : α → ℝ) (eps : ℝ) : Prop :=
  ∑ x, |p x - q x| ≤ eps

/-- Eq. (17): if the local data are reproduced up to `L1` error `eps` and the local
Hamiltonian terms are bounded by `M`, then the error in the energy excess is at most
`eps * M`. -/
public theorem local_error_expectation_bound {α : Type*} [Fintype α] {p q f : α → ℝ}
    {eps M : ℝ} (hM : ∀ x, |f x| ≤ M) (hM0 : 0 ≤ M) (h : local_error p q eps) :
    |∑ x, (p x - q x) * f x| ≤ eps * M := by
  have h1 : |∑ x, (p x - q x) * f x| ≤ ∑ x, |(p x - q x) * f x| :=
    Finset.abs_sum_le_sum_abs _ _
  have h2 : ∑ x, |(p x - q x) * f x| ≤ ∑ x, |p x - q x| * M := by
    apply Finset.sum_le_sum
    intro x _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hM x) (abs_nonneg _)
  have h3 : ∑ x, |p x - q x| * M = (∑ x, |p x - q x|) * M := by
    rw [Finset.sum_mul]
  have h4 : (∑ x, |p x - q x|) * M ≤ eps * M :=
    mul_le_mul_of_nonneg_right h hM0
  calc |∑ x, (p x - q x) * f x| ≤ ∑ x, |(p x - q x) * f x| := h1
    _ ≤ ∑ x, |p x - q x| * M := h2
    _ = (∑ x, |p x - q x|) * M := h3
    _ ≤ eps * M := h4

/-- Eq. (18): if the Hamiltonian above the ground energy dominates `Delta` times the
indicator of the orthogonal complement of the ground state, then the population of the
complement is bounded by the energy excess divided by the gap. -/
public theorem gap_bound_expectation {α : Type*} [Fintype α] {p E G : α → ℝ} {Delta : ℝ}
    (hp : ∀ x, 0 ≤ p x) (hgap : ∀ x, Delta * (1 - G x) ≤ E x) :
    Delta * ∑ x, p x * (1 - G x) ≤ ∑ x, p x * E x := by
  have h : ∑ x, p x * (Delta * (1 - G x)) ≤ ∑ x, p x * E x := by
    apply Finset.sum_le_sum
    intro x _
    exact mul_le_mul_of_nonneg_left (hgap x) (hp x)
  calc Delta * ∑ x, p x * (1 - G x) = ∑ x, p x * (Delta * (1 - G x)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        ring
    _ ≤ ∑ x, p x * E x := h

/-- Eq. (1): the reconstruction functional
`f(σ, λ) = S(σ) + ∑ i, λ i (⟨O i⟩_ρ - ⟨O i⟩_σ)`. -/
public noncomputable def reconstruction_functional {α ι : Type*} [Fintype α] [Fintype ι]
    (rho p : α → ℝ) (lam : ι → ℝ) (O : ι → α → ℝ) : ℝ :=
  entropy p + ∑ i, lam i * ((∑ x, rho x * O i x) - ∑ x, p x * O i x)

/-- Eq. (1): for a state consistent with the local data of `rho` (all expectation values
agree), the reconstruction functional reduces to the entropy. -/
public theorem reconstruction_functional_eq_entropy {α ι : Type*} [Fintype α] [Fintype ι]
    (rho p : α → ℝ) (lam : ι → ℝ) (O : ι → α → ℝ)
    (h : ∀ i, ∑ x, p x * O i x = ∑ x, rho x * O i x) :
    reconstruction_functional rho p lam O = entropy p := by
  simp only [reconstruction_functional]
  have hzero : ∀ i, lam i * ((∑ x, rho x * O i x) - ∑ x, p x * O i x) = 0 := by
    intro i
    rw [h i, sub_self, mul_zero]
  rw [Finset.sum_eq_zero (fun i _ => hzero i), add_zero]

end

end QatlibQuantumMeasurement.Papers.LocalDataQST14
