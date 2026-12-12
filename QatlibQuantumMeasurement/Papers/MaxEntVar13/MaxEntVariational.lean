module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import QatlibQuantumMeasurement.Concepts.RelativeEntropy
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

open scoped ComplexOrder Matrix

namespace QatlibQuantumMeasurement.Papers.MaxEntVar13

/-! # Maximum entropy and variational quantum tomography

Algebraic and analytic core of *Quantum State Tomography with incomplete data: Maximum
Entropy and Variational Quantum Tomography* (arXiv:1306.0467v1).

The development works in the eigenbasis picture of Sections III and IV: a state is a
coefficient vector `c`, the MaxEnt estimate of Eq. (10) is the Gibbs vector
`cᵢ = exp(-lamᵢ)/N`, and the variational statement of Eq. (29) is the elementary bound
"the maximum of a finite family is at least its average". -/

/-! ## Density matrices (Eq. (1), (6)) -/

/-- A density matrix on `ℂ^d`, stored as matrix data. -/
public structure DensityMatrix (d : ℕ) where
  /-- The matrix representing the state. -/
  mat : Matrix (Fin d) (Fin d) ℂ

/-- The state conditions of Eq. (1): Hermiticity, positive semidefiniteness `ρ ⪰ 0` and
normalisation `tr ρ = 1`. -/
public def DensityMatrix.IsState {d : ℕ} (ρ : DensityMatrix d) : Prop :=
  Matrix.IsHermitian ρ.mat ∧ Matrix.PosSemidef ρ.mat ∧ Matrix.trace ρ.mat = 1

/-- Eq. (1): a state has unit trace, `tr ρ = 1`. -/
public theorem DensityMatrix.IsState.trace_eq_one {d : ℕ} (ρ : DensityMatrix d)
    (h : ρ.IsState) : Matrix.trace ρ.mat = 1 :=
  h.2.2

/-! ## The Gibbs (MaxEnt) form of the estimate (Eq. (9), (10)) -/

/-- Eq. (10): the normalisation constant `N = tr exp(-∑ᵢ lamᵢ Eᵢ)`, written in the eigenbasis
as `N = ∑ᵢ exp(-lamᵢ)`. -/
public noncomputable def gibbsPartition {ι : Type*} [Fintype ι] (lam : ι → ℝ) : ℝ :=
  ∑ i, Real.exp (-(lam i))

/-- Eq. (10): the normalisation constant is positive, `N > 0`, so the MaxEnt state is well
defined. -/
public theorem gibbsPartition_pos {ι : Type*} [Fintype ι] [Nonempty ι] (lam : ι → ℝ) :
    0 < gibbsPartition lam := by
  classical
  have hne : (Finset.univ : Finset ι).Nonempty := ⟨Classical.arbitrary ι, Finset.mem_univ _⟩
  simpa [gibbsPartition] using
    Finset.sum_pos (fun i (_ : i ∈ (Finset.univ : Finset ι)) => Real.exp_pos (-(lam i))) hne

/-- Eq. (10): the MaxEnt coefficients `cᵢ = exp(-lamᵢ)/N` of the estimate `ρME`. -/
public noncomputable def gibbsWeight {ι : Type*} [Fintype ι] (lam : ι → ℝ) (i : ι) : ℝ :=
  Real.exp (-(lam i)) / gibbsPartition lam

/-- Eq. (10): every MaxEnt coefficient is positive, `ρME ≻ 0`. -/
public theorem gibbsWeight_pos {ι : Type*} [Fintype ι] [Nonempty ι] (lam : ι → ℝ) (i : ι) :
    0 < gibbsWeight lam i := by
  simp only [gibbsWeight]
  exact div_pos (Real.exp_pos _) (gibbsPartition_pos lam)

/-- Eq. (10): the MaxEnt coefficients are normalised, `tr ρME = 1`, by the choice of `N`. -/
public theorem gibbsWeight_sum {ι : Type*} [Fintype ι] (lam : ι → ℝ)
    (hZ : gibbsPartition lam ≠ 0) : ∑ i, gibbsWeight lam i = 1 := by
  simp only [gibbsWeight, div_eq_mul_inv]
  rw [← Finset.sum_mul]
  exact mul_inv_cancel₀ hZ

/-- Eq. (10): the logarithm of a MaxEnt coefficient is `-lamᵢ - log N`. -/
public theorem log_gibbsWeight {ι : Type*} [Fintype ι] [Nonempty ι] (lam : ι → ℝ) (i : ι) :
    Real.log (gibbsWeight lam i) = -(lam i) - Real.log (gibbsPartition lam) := by
  have hZ : gibbsPartition lam ≠ 0 := ne_of_gt (gibbsPartition_pos lam)
  simp only [gibbsWeight, div_eq_mul_inv]
  rw [Real.log_mul (ne_of_gt (Real.exp_pos (-(lam i)))) (inv_ne_zero hZ), Real.log_inv,
    Real.log_exp]
  ring

/-- Eq. (11): the lam-weighted logarithmic mean of the MaxEnt coefficients is
`-∑ᵢ pᵢ lamᵢ - (∑ᵢ pᵢ) log N`. -/
public theorem sum_mul_log_gibbsWeight {ι : Type*} [Fintype ι] [Nonempty ι] (lam p : ι → ℝ) :
    ∑ i, p i * Real.log (gibbsWeight lam i)
      = -(∑ i, p i * lam i) - (∑ i, p i) * Real.log (gibbsPartition lam) := by
  have hstep : ∀ i, p i * Real.log (gibbsWeight lam i)
      = p i * (-(lam i)) - p i * Real.log (gibbsPartition lam) := by
    intro i
    rw [log_gibbsWeight lam i]
    ring
  calc ∑ i, p i * Real.log (gibbsWeight lam i)
      = ∑ i, (p i * (-(lam i)) - p i * Real.log (gibbsPartition lam)) :=
        Finset.sum_congr rfl (fun i _ => hstep i)
    _ = (∑ i, p i * (-(lam i))) - ∑ i, p i * Real.log (gibbsPartition lam) := by
        rw [Finset.sum_sub_distrib]
    _ = -(∑ i, p i * lam i) - (∑ i, p i) * Real.log (gibbsPartition lam) := by
        have hneg : ∑ i, p i * (-(lam i)) = -(∑ i, p i * lam i) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl (fun i _ => by ring)
        rw [hneg, ← Finset.sum_mul]

/-! ## MaxEnt optimality (Eq. (6), (11)) -/

/-- Eq. (6): Gibbs' inequality `∑ᵢ pᵢ log qᵢ ≤ ∑ᵢ pᵢ log pᵢ` for probability vectors, the
variational core of the MaxEnt optimality of Eq. (10), via
`Concepts.RelativeEntropy.sum_mul_log_le_sum_mul_log`. -/
public theorem gibbs_inequality {ι : Type*} [Fintype ι] (p q : ι → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (hp1 : ∑ i, p i = 1) (hq1 : ∑ i, q i = 1) :
    ∑ i, p i * Real.log (q i) ≤ ∑ i, p i * Real.log (p i) :=
  QatlibQuantumMeasurement.Concepts.RelativeEntropy.sum_mul_log_le_sum_mul_log hp hq (by linarith)

/-- Eq. (6): the von Neumann entropy `S(ρ) = -tr(ρ ln ρ)`, in the eigenbasis (diagonal) form
`S(p) = -∑ᵢ pᵢ log pᵢ`. -/
public noncomputable def entropy {ι : Type*} [Fintype ι] (p : ι → ℝ) : ℝ :=
  -∑ i, p i * Real.log (p i)

/-- Eq. (6) with Eq. (10): the variational bound `S(p) ≤ log N + ∑ᵢ pᵢ lamᵢ`. -/
public theorem entropy_le_gibbsPartition {ι : Type*} [Fintype ι] [Nonempty ι] (lam : ι → ℝ)
    (p : ι → ℝ) (hp : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1) :
    entropy p ≤ Real.log (gibbsPartition lam) + ∑ i, p i * lam i := by
  have hq : ∀ i, 0 < gibbsWeight lam i := fun i => gibbsWeight_pos lam i
  have hq1 : ∑ i, gibbsWeight lam i = 1 :=
    gibbsWeight_sum lam (ne_of_gt (gibbsPartition_pos lam))
  have hineq := gibbs_inequality p (gibbsWeight lam) hp hq hp1 hq1
  have hsum := sum_mul_log_gibbsWeight lam p
  rw [hp1, one_mul] at hsum
  simp only [entropy]
  linarith

/-- Eq. (11): the Gibbs state saturates the variational bound,
`S(ρME) = log N + tr(ρME ∑ᵢ lamᵢ Eᵢ)`. -/
public theorem entropy_gibbsWeight {ι : Type*} [Fintype ι] [Nonempty ι] (lam : ι → ℝ) :
    entropy (gibbsWeight lam) = Real.log (gibbsPartition lam) + ∑ i, gibbsWeight lam i * lam i := by
  have hq1 : ∑ i, gibbsWeight lam i = 1 :=
    gibbsWeight_sum lam (ne_of_gt (gibbsPartition_pos lam))
  have hsum := sum_mul_log_gibbsWeight lam (gibbsWeight lam)
  rw [hq1, one_mul] at hsum
  simp only [entropy]
  linarith

/-- Eq. (6) with Eq. (11): MaxEnt optimality — every state with the same measured moments
`∑ᵢ pᵢ lamᵢ = ∑ᵢ cᵢ lamᵢ` has entropy at most that of the MaxEnt state. -/
public theorem entropy_le_of_mean_eq {ι : Type*} [Fintype ι] [Nonempty ι] (lam : ι → ℝ)
    (p : ι → ℝ) (hp : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1)
    (hmean : ∑ i, p i * lam i = ∑ i, gibbsWeight lam i * lam i) :
    entropy p ≤ entropy (gibbsWeight lam) := by
  have h1 := entropy_le_gibbsPartition lam p hp hp1
  have h2 := entropy_gibbsWeight lam
  linarith

/-- Eq. (6): the entropy is at most `log d`, the value attained by the maximally mixed state. -/
public theorem entropy_le_log_card {ι : Type*} [Fintype ι] [Nonempty ι] (p : ι → ℝ)
    (hp : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1) :
    entropy p ≤ Real.log (Fintype.card ι) := by
  have h := entropy_le_gibbsPartition (fun _ : ι => (0 : ℝ)) p hp hp1
  have hZ : gibbsPartition (fun _ : ι => (0 : ℝ)) = (Fintype.card ι : ℝ) := by
    simp [gibbsPartition]
  rw [hZ] at h
  simpa using h

/-! ## Variational bounds on the unmeasured observables (Eq. (26)--(29)) -/

/-- Eq. (26): the `ℓ¹` norm of the unmeasured coefficient vector is its plain sum, because
every entry `c̃ᵢ = tr(Eᵢρ)` is nonnegative. -/
public theorem sum_abs_eq_sum {ι : Type*} [Fintype ι] (c : ι → ℝ) (h : ∀ i, 0 ≤ c i) :
    ∑ i, |c i| = ∑ i, c i :=
  Finset.sum_congr rfl (fun i _ => abs_of_nonneg (h i))

/-- Eq. (26): `tr(Hρ) = ∑ᵢ tr(Eᵢρ)` for `H = ∑ᵢ Eᵢ`, i.e. the expectation `E` of the summed
unmeasured POVM elements is the sum of the unmeasured expectations. -/
public theorem trace_mul_sum {ι : Type*} [Fintype ι] {d : ℕ}
    (E : ι → Matrix (Fin d) (Fin d) ℂ) (ρ : Matrix (Fin d) (Fin d) ℂ) :
    Matrix.trace ((∑ i, E i) * ρ) = ∑ i, Matrix.trace (E i * ρ) := by
  rw [Finset.sum_mul]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.sum_apply]
  exact Finset.sum_comm

/-- Eq. (29): the maximal unmeasured coefficient is at least the average,
`∑ᵢ cᵢ ≤ c_j * k` for some `j`, where `k = d - m`. -/
public theorem exists_card_mul_ge_sum {ι : Type*} [Fintype ι] [Nonempty ι] (c : ι → ℝ) (k : ℝ)
    (hcard : (Fintype.card ι : ℝ) = k) :
    ∃ j, ∑ i, c i ≤ c j * k := by
  classical
  by_contra h
  simp only [not_exists, not_le] at h
  have hlt : ∑ i, c i * k < ∑ _i : ι, ∑ i, c i := by
    refine Finset.sum_lt_sum (fun i _ => (h i).le)
      ⟨Classical.arbitrary ι, Finset.mem_univ _, h _⟩
  rw [← Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard] at hlt
  linarith

/-- Eq. (29): the `ℓ∞` objective of modified VQT is bounded below by the average
`‖c̃‖₁ / (d - m)` of the unmeasured coefficients. -/
public theorem exists_average_le {ι : Type*} [Fintype ι] [Nonempty ι] (c : ι → ℝ) (k : ℝ)
    (hk : 0 < k) (hcard : (Fintype.card ι : ℝ) = k) :
    ∃ j, (∑ i, c i) / k ≤ c j := by
  obtain ⟨j, hj⟩ := exists_card_mul_ge_sum c k hcard
  exact ⟨j, (div_le_iff₀ hk).mpr hj⟩

/-- Eq. (29): if every unmeasured coefficient is at most the average, then every coefficient
equals the average; this is the sense in which the `ℓ∞` objective promotes a uniform
distribution. -/
public theorem eq_of_forall_mul_le {ι : Type*} [Fintype ι] [Nonempty ι] (c : ι → ℝ) (R k : ℝ)
    (hcard : (Fintype.card ι : ℝ) = k) (hsum : ∑ i, c i = R)
    (hmax : ∀ i, c i * k ≤ R) : ∀ i, c i * k = R := by
  intro j
  by_contra hne
  have hlt : c j * k < R := lt_of_le_of_ne (hmax j) hne
  have hlt_sum : ∑ i, c i * k < ∑ _i : ι, R := by
    refine Finset.sum_lt_sum (fun i _ => hmax i) ⟨j, Finset.mem_univ j, hlt⟩
  rw [← Finset.sum_mul, hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard] at hlt_sum
  linarith

/-- Eq. (29): the uniform assignment is the minimiser of the `ℓ∞` objective, so the modified
VQT reproduces the MaxEnt coefficients of Eq. (21). -/
public theorem eq_of_forall_le_average {ι : Type*} [Fintype ι] [Nonempty ι] (c : ι → ℝ)
    (R k : ℝ) (hk : 0 < k) (hcard : (Fintype.card ι : ℝ) = k) (hsum : ∑ i, c i = R)
    (hmax : ∀ i, c i ≤ R / k) : ∀ i, c i = R / k := by
  intro i
  have hmul : c i * k = R :=
    eq_of_forall_mul_le c R k hcard hsum (fun j => (le_div_iff₀ hk).mp (hmax j)) i
  exact (eq_div_iff (ne_of_gt hk)).mpr hmul

/-! ## Consistency constraints (Eq. (12), (17), (19)--(22)) -/

/-- Eq. (17): normalisation forces the total mass of the unmeasured coefficients to be
`1 - ∑ᵢ∈I fᵢ`. -/
public theorem unmeasured_mass {ι : Type*} [Fintype ι] [DecidableEq ι] (I : Finset ι)
    (c f : ι → ℝ) (hprob : ∑ i, c i = 1) (hmeas : ∀ i ∈ I, c i = f i) :
    ∑ i ∈ Iᶜ, c i = 1 - ∑ i ∈ I, f i := by
  have hsplit : ∑ i ∈ I, c i + ∑ i ∈ Iᶜ, c i = ∑ i, c i := Finset.sum_add_sum_compl I c
  have hI : ∑ i ∈ I, c i = ∑ i ∈ I, f i := Finset.sum_congr rfl hmeas
  linarith

/-- Eq. (18): when the multipliers of the unmeasured projectors vanish, every unmeasured
MaxEnt coefficient equals `1/N`. -/
public theorem gibbsWeight_unmeasured {ι : Type*} [Fintype ι] (lam : ι → ℝ) (I : Finset ι)
    (hzero : ∀ j, j ∉ I → lam j = 0) :
    ∀ j, j ∉ I → gibbsWeight lam j = 1 / gibbsPartition lam := by
  intro j hj
  simp only [gibbsWeight, hzero j hj, neg_zero, Real.exp_zero]

/-- Eqs. (21)--(22): the MaxEnt state spreads the remaining mass `1 - ∑ᵢ∈I fᵢ` uniformly over
the `k = d - m` unmeasured coefficients. -/
public theorem gibbsWeight_unmeasured_eq {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (lam f : ι → ℝ) (I : Finset ι) (k : ℝ)
    (hzero : ∀ j, j ∉ I → lam j = 0) (hk : 0 < k) (hcard : ((Iᶜ).card : ℝ) = k)
    (hdata : ∑ i ∈ I, gibbsWeight lam i = ∑ i ∈ I, f i) :
    ∀ j, j ∉ I → gibbsWeight lam j = (1 - ∑ i ∈ I, f i) / k := by
  have hZpos : 0 < gibbsPartition lam := gibbsPartition_pos lam
  have hZne : gibbsPartition lam ≠ 0 := ne_of_gt hZpos
  have hconst : ∀ j, j ∉ I → gibbsWeight lam j = 1 / gibbsPartition lam :=
    gibbsWeight_unmeasured lam I hzero
  have hcompl : ∑ j ∈ Iᶜ, gibbsWeight lam j = k * (1 / gibbsPartition lam) := by
    have h1 : ∀ j ∈ Iᶜ, gibbsWeight lam j = 1 / gibbsPartition lam :=
      fun j hj => hconst j (by simpa using hj)
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, hcard]
  have htotal : ∑ j, gibbsWeight lam j = 1 := gibbsWeight_sum lam hZne
  have hsplit : ∑ j, gibbsWeight lam j
      = ∑ j ∈ I, gibbsWeight lam j + ∑ j ∈ Iᶜ, gibbsWeight lam j :=
    (Finset.sum_add_sum_compl I (gibbsWeight lam)).symm
  have hkey : k * (1 / gibbsPartition lam) = 1 - ∑ i ∈ I, f i := by
    have h1 : ∑ j, gibbsWeight lam j
        = ∑ i ∈ I, f i + k * (1 / gibbsPartition lam) := by
      rw [hsplit, hcompl, hdata]
    rw [htotal] at h1
    linarith
  intro j hj
  have hmul : gibbsWeight lam j * k = 1 - ∑ i ∈ I, f i := by
    rw [hconst j hj, ← hkey]
    ring
  exact (eq_div_iff (ne_of_gt hk)).mpr hmul

/-! ## Epigraph of the unmeasured maximum (Eqs. (27), (28), and (30)) -/

/-- Real expectation of a measured or unmeasured effect on a density matrix. -/
public noncomputable def vqtExpectation {d : ℕ}
    (E : Matrix (Fin d) (Fin d) ℂ) (ρ : DensityMatrix d) : ℝ :=
  (Matrix.trace (E * ρ.mat)).re

open scoped MatrixOrder Matrix.Norms.L2Operator in
/-- The expectation of a positive semidefinite effect on a state is nonnegative. -/
public theorem expectation_nonneg {d : ℕ} {E : Matrix (Fin d) (Fin d) ℂ}
    {ρ : DensityMatrix d} (hE : E.PosSemidef) (hρ : ρ.IsState) :
    0 ≤ vqtExpectation E ρ := by
  have hfactor : ∃ B : Matrix (Fin d) (Fin d) ℂ, E = star B * B :=
    CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hE.nonneg
  obtain ⟨B, rfl⟩ := hfactor
  change 0 ≤ (Matrix.trace ((Bᴴ * B) * ρ.mat)).re
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm Bᴴ]
  exact (Complex.nonneg_iff.mp (hρ.2.1.mul_mul_conjTranspose_same B).trace_nonneg).1

/-- The shared state and measured-data constraints of the two VQT programs. -/
public def VQTFeasible {ι : Type*} {d : ℕ} (I : Finset ι)
    (E : ι → Matrix (Fin d) (Fin d) ℂ) (f Δ : ι → ℝ) (ρ : DensityMatrix d) :
    Prop :=
  ρ.IsState ∧
    ∀ i ∈ I, 0 ≤ Δ i ∧ |vqtExpectation (E i) ρ - f i| ≤ Δ i * f i

/-- For positive unmeasured effects and at least one unmeasured index, Eqs. (28)
and (30) have the same feasible objective bounds. The lift chooses the unmeasured
maximum for the epigraph variable. The projection preserves the objective bound
by using positivity to drop the absolute values in the infinity norm. -/
public theorem epigraph_eq30 {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (I : Finset ι) (hI : Iᶜ.Nonempty) (E : ι → Matrix (Fin d) (Fin d) ℂ)
    (hE : ∀ i ∈ Iᶜ, (E i).PosSemidef) (f : ι → ℝ) (bound : ℝ) :
    (∃ ρ Δ, VQTFeasible I E f Δ ρ ∧
      (∑ i ∈ I, Δ i) + Iᶜ.sup' hI (fun i => |vqtExpectation (E i) ρ|) ≤ bound) ↔
    (∃ ρ Δ δ, VQTFeasible I E f Δ ρ ∧
      (∀ i ∈ Iᶜ, vqtExpectation (E i) ρ ≤ δ) ∧
      (∑ i ∈ I, Δ i) + δ ≤ bound) := by
  constructor
  · rintro ⟨ρ, Δ, hFeasible, hBound⟩
    refine ⟨ρ, Δ, Iᶜ.sup' hI (fun i => |vqtExpectation (E i) ρ|), hFeasible, ?_, hBound⟩
    intro i hi
    exact (le_abs_self _).trans (Finset.le_sup' (fun j => |vqtExpectation (E j) ρ|) hi)
  · rintro ⟨ρ, Δ, δ, hFeasible, hUpper, hBound⟩
    have hmax : Iᶜ.sup' hI (fun i => |vqtExpectation (E i) ρ|) ≤ δ := by
      apply Finset.sup'_le
      intro i hi
      rw [abs_of_nonneg (expectation_nonneg (hE i hi) hFeasible.1)]
      exact hUpper i hi
    exact ⟨ρ, Δ, hFeasible, (add_le_add (le_refl _) hmax).trans hBound⟩

end QatlibQuantumMeasurement.Papers.MaxEntVar13
