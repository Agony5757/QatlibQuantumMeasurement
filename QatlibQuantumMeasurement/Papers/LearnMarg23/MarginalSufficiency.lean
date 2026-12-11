module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

namespace QatlibQuantumMeasurement.Papers.LearnMarg23

@[expose] public section

/-! ## Pauli matrices (Section 2.2) -/

/-- Section 2.2: the identity Pauli matrix `σ_I`. -/
public def pauliI : Matrix (Fin 2) (Fin 2) ℂ := fun i j => if i = j then 1 else 0

/-- Section 2.2: the Pauli matrix `σ_X`. -/
public def pauliX : Matrix (Fin 2) (Fin 2) ℂ := fun i j => if i = j then 0 else 1

/-- Section 2.2: the Pauli matrix `σ_Y`. -/
public def pauliY : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => if i = j then 0 else if i = 0 then Complex.I else -Complex.I

/-- Section 2.2: the Pauli matrix `σ_Z`. -/
public def pauliZ : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => if i = j then (if i = 0 then 1 else -1) else 0

/-- Section 2.2: `σ_I` is the `2 × 2` identity matrix, i.e. the first of the four Pauli
matrices displayed in Section 2.2. -/
public theorem pauliI_eq_one : pauliI = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  simp [pauliI, Matrix.one_apply]

/-! ## Configurations and local observables (Section 2.3) -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Section 2.3: restriction of a configuration to the sites of `s`, set to `false` outside
`s`; this is the classical shadow of a local term `H_s ⊗ I_s̄`. -/
public def restrict (s : Finset ι) (x : ι → Bool) : ι → Bool :=
  fun i => if i ∈ s then x i else false

omit [Fintype ι] in
/-- Section 2.3: restriction to a set of sites is idempotent, as required of a local term
`H_s ⊗ I_s̄` on the subsystem `s`. -/
public theorem restrict_idem (s : Finset ι) (x : ι → Bool) :
    restrict s (restrict s x) = restrict s x := by
  funext i
  by_cases hi : i ∈ s <;> simp [restrict, hi]

/-- Section 2.3: an observable is local to `s` when it only depends on the sites of `s`. -/
public def IsLocalTo (s : Finset ι) (F : (ι → Bool) → ℝ) : Prop :=
  ∀ x y : ι → Bool, restrict s x = restrict s y → F x = F y

omit [Fintype ι] in
/-- Section 2.3: constant observables are local to every set of sites. -/
public theorem isLocalTo_const (s : Finset ι) (c : ℝ) : IsLocalTo s (fun _ => c) := by
  intro x y _
  rfl

omit [Fintype ι] in
/-- Section 2.3: a sum of two `s`-local observables is `s`-local, matching the closure of
local Hamiltonian terms under addition. -/
public theorem IsLocalTo.add {s : Finset ι} {F G : (ι → Bool) → ℝ}
    (hF : IsLocalTo s F) (hG : IsLocalTo s G) : IsLocalTo s (fun x => F x + G x) := by
  intro x y h
  show F x + G x = F y + G y
  rw [hF x y h, hG x y h]

omit [Fintype ι] in
/-- Section 2.3: a scalar multiple of an `s`-local observable is `s`-local. -/
public theorem IsLocalTo.smul {s : Finset ι} {F : (ι → Bool) → ℝ} (c : ℝ)
    (hF : IsLocalTo s F) : IsLocalTo s (fun x => c * F x) := by
  intro x y h
  show c * F x = c * F y
  rw [hF x y h]

omit [Fintype ι] in
/-- Section 2.3: if `t ⊆ s` in the interaction graph, every `t`-local observable is also
`s`-local. -/
public theorem isLocalTo_of_subset {s t : Finset ι} (hst : t ⊆ s) {F : (ι → Bool) → ℝ}
    (hF : IsLocalTo t F) : IsLocalTo s F := by
  intro x y h
  apply hF
  funext i
  by_cases hi : i ∈ t
  · have his : i ∈ s := hst hi
    have h' := congrFun h i
    simpa [restrict, hi, his] using h'
  · simp [restrict, hi]

/-! ## Weights, expectations and local marginals (Sections 2.1 and 2.3) -/

/-- Section 2.1: expectation of an observable `F` under a real weight function `P`, i.e. the
pairing `Tr(P F)` written in a fixed basis. -/
public def expect (P F : (ι → Bool) → ℝ) : ℝ :=
  ∑ x, P x * F x

/-- Section 2.1: the constant observable `1` has expectation equal to the total mass of the
weight function, the counterpart of `Tr(ρ) = 1`. -/
public theorem expect_one (P : (ι → Bool) → ℝ) : expect P (fun _ => 1) = ∑ x, P x := by
  simp [expect]

/-- Section 2.1: a nonnegative observable has nonnegative expectation under a nonnegative
weight function, the positivity of density operators. -/
public theorem expect_nonneg (P F : (ι → Bool) → ℝ) (hP : ∀ x, 0 ≤ P x)
    (hF : ∀ x, 0 ≤ F x) : 0 ≤ expect P F := by
  unfold expect
  exact Finset.sum_nonneg (fun x _ => mul_nonneg (hP x) (hF x))

/-- Section 2.3: for a local Hamiltonian written as `H = ∑ s ∈ S, H_s`, the expectation is
the sum of the local expectations. -/
public theorem expect_sum (P : (ι → Bool) → ℝ) (S : Finset (Finset ι))
    (G : Finset ι → (ι → Bool) → ℝ) :
    expect P (fun x => ∑ s ∈ S, G s x) = ∑ s ∈ S, expect P (G s) := by
  simp only [expect, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Section 2.3: expectation is additive in the observable. -/
public theorem expect_add (P F G : (ι → Bool) → ℝ) :
    expect P (fun x => F x + G x) = expect P F + expect P G := by
  simp [expect, mul_add, Finset.sum_add_distrib]

/-- Section 2.3: expectation is additive in the observable, in the form needed for gaps
`⟨H_s⟩ = ⟨H⟩ - ⟨H - H_s⟩`. -/
public theorem expect_sub (P F G : (ι → Bool) → ℝ) :
    expect P (fun x => F x - G x) = expect P F - expect P G := by
  simp [expect, mul_sub, Finset.sum_sub_distrib]

/-- Definition 2.3: the `s`-local marginal weight of `P`, namely the total mass of the
configurations that agree with `y` on the sites of `s`. -/
public def localMarginal (P : (ι → Bool) → ℝ) (s : Finset ι) (y : ι → Bool) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun z => restrict s z = restrict s y), P x

/-- Definition 2.3: local marginals only depend on the restricted configuration, so the
fiber of `restrict s` carries a single marginal value. -/
public theorem localMarginal_congr {P : (ι → Bool) → ℝ} {s : Finset ι} {y y' : ι → Bool}
    (h : restrict s y = restrict s y') : localMarginal P s y = localMarginal P s y' := by
  simp only [localMarginal, h]

/-- Section 2.1: local marginals of a nonnegative weight function are nonnegative. -/
public theorem localMarginal_nonneg {P : (ι → Bool) → ℝ} (hP : ∀ x, 0 ≤ P x)
    (s : Finset ι) (y : ι → Bool) : 0 ≤ localMarginal P s y := by
  unfold localMarginal
  exact Finset.sum_nonneg (fun x _ => hP x)

/-- Section 2.1: a probability weight on configurations, the diagonal of a density matrix in
a fixed basis, normalised as `Tr(ρ) = 1`. -/
public def IsProbabilityWeight (P : (ι → Bool) → ℝ) : Prop :=
  (∀ x, 0 ≤ P x) ∧ (∑ x, P x) = 1

/-! ## Marginal families and local decompositions (Sections 2.3 and 2.5) -/

/-- A family of local marginal functionals `F ↦ ⟨F⟩_s`, one for every set of sites `s`; this
is the data of all `k`-body reduced density matrices, read as expectation functionals. -/
public structure MarginalFamily (ι : Type*) where
  eval : Finset ι → ((ι → Bool) → ℝ) → ℝ

/-- Section 2.5: local consistency of a marginal family, i.e. the `s`-marginal restricts to
the `t`-marginal whenever `t ⊆ s`. -/
public def IsLocallyConsistent (m : MarginalFamily ι) : Prop :=
  ∀ (t s : Finset ι), t ⊆ s → ∀ F : (ι → Bool) → ℝ, IsLocalTo t F → m.eval s F = m.eval t F

/-- Section 2.3: additivity of the global marginal functional over finite sums of local
terms, the linearity of `Tr(ρ ·)` used for `H = ∑ s ∈ S, H_s`. -/
public def IsAdditiveFamily (m : MarginalFamily ι) : Prop :=
  ∀ (S : Finset (Finset ι)) (G : Finset ι → (ι → Bool) → ℝ),
    m.eval Finset.univ (fun x => ∑ s ∈ S, G s x) = ∑ s ∈ S, m.eval Finset.univ (G s)

/-- Section 2.5: agreement of two marginal families on every local observable, the analogue
of `φ_{s_i} = ψ_{s_i}` for all `1 ≤ i ≤ m`. -/
public def AgreesOnLocals (m m' : MarginalFamily ι) : Prop :=
  ∀ (s : Finset ι) (F : (ι → Bool) → ℝ), IsLocalTo s F → m.eval s F = m'.eval s F

/-- Section 2.3: a decomposition of a global observable into local terms of bounded body,
the `k`-local Hamiltonian `H = ∑ s ∈ S, H_s` with `|s| ≤ k`. -/
public structure LocalDecomposition (ι : Type*) where
  body : ℕ
  terms : Finset (Finset ι)
  coeff : Finset ι → (ι → Bool) → ℝ

/-- Section 2.3: a local decomposition is admissible when each term is supported on its site
set and no term involves more than `body` sites. -/
public def LocalDecomposition.IsAdmissible (D : LocalDecomposition ι) : Prop :=
  (∀ s ∈ D.terms, IsLocalTo s (D.coeff s)) ∧ (∀ s ∈ D.terms, s.card ≤ D.body)

/-- Section 2.3: the global observable `H = ∑ s ∈ S, H_s` of a local decomposition. -/
public def LocalDecomposition.observable (D : LocalDecomposition ι) : (ι → Bool) → ℝ :=
  fun x => ∑ s ∈ D.terms, D.coeff s x

/-- Section 2.3: the expectation of a local decomposition is the sum of the expectations of
its local terms. -/
public theorem expect_observable (P : (ι → Bool) → ℝ) (D : LocalDecomposition ι) :
    expect P D.observable = ∑ s ∈ D.terms, expect P (D.coeff s) := by
  calc expect P D.observable
      = expect P (fun x => ∑ s ∈ D.terms, D.coeff s x) := rfl
    _ = ∑ s ∈ D.terms, expect P (D.coeff s) := expect_sum P D.terms D.coeff

/-- Section 1 and Section 2.5: marginal sufficiency for one local decomposition. A locally
consistent additive marginal family evaluates every observable built from `k`-body terms as
the sum of its `k`-body marginals. -/
public theorem marginalSufficiency {m : MarginalFamily ι} (hcons : IsLocallyConsistent m)
    (hadd : IsAdditiveFamily m) (D : LocalDecomposition ι) (hD : D.IsAdmissible) :
    m.eval Finset.univ D.observable = ∑ s ∈ D.terms, m.eval s (D.coeff s) := by
  calc m.eval Finset.univ D.observable
      = m.eval Finset.univ (fun x => ∑ s ∈ D.terms, D.coeff s x) := rfl
    _ = ∑ s ∈ D.terms, m.eval Finset.univ (D.coeff s) := hadd D.terms D.coeff
    _ = ∑ s ∈ D.terms, m.eval s (D.coeff s) :=
        Finset.sum_congr rfl
          (fun s hs => hcons s Finset.univ (Finset.subset_univ s) (D.coeff s) (hD.1 s hs))

/-- Section 1, robustness of the determination: if two marginal families differ by at most
`eps s` on the `s`-marginal of each local term, then their global evaluations differ by at
most `∑ s ∈ S, eps s`. -/
public theorem marginalErrorBound {m₁ m₂ : MarginalFamily ι}
    (hcons₁ : IsLocallyConsistent m₁) (hadd₁ : IsAdditiveFamily m₁)
    (hcons₂ : IsLocallyConsistent m₂) (hadd₂ : IsAdditiveFamily m₂)
    (D : LocalDecomposition ι) (hD : D.IsAdmissible) (eps : Finset ι → ℝ)
    (h : ∀ s ∈ D.terms, |m₁.eval s (D.coeff s) - m₂.eval s (D.coeff s)| ≤ eps s) :
    |m₁.eval Finset.univ D.observable - m₂.eval Finset.univ D.observable|
      ≤ ∑ s ∈ D.terms, eps s := by
  have e₁ := marginalSufficiency hcons₁ hadd₁ D hD
  have e₂ := marginalSufficiency hcons₂ hadd₂ D hD
  calc |m₁.eval Finset.univ D.observable - m₂.eval Finset.univ D.observable|
      = |∑ s ∈ D.terms, m₁.eval s (D.coeff s) - ∑ s ∈ D.terms, m₂.eval s (D.coeff s)| := by
          rw [e₁, e₂]
    _ = |∑ s ∈ D.terms, (m₁.eval s (D.coeff s) - m₂.eval s (D.coeff s))| := by
          rw [Finset.sum_sub_distrib]
    _ ≤ ∑ s ∈ D.terms, |m₁.eval s (D.coeff s) - m₂.eval s (D.coeff s)| :=
          Finset.abs_sum_le_sum_abs (fun s => m₁.eval s (D.coeff s) - m₂.eval s (D.coeff s)) D.terms
    _ ≤ ∑ s ∈ D.terms, eps s := Finset.sum_le_sum h

/-- Section 2.5 (UDA, uniquely determined among all states): if two marginal families agree
on every local observable, then they agree on every observable with a local decomposition. -/
public theorem agreesOnObservable {m m' : MarginalFamily ι}
    (hcons : IsLocallyConsistent m) (hadd : IsAdditiveFamily m)
    (hcons' : IsLocallyConsistent m') (hadd' : IsAdditiveFamily m')
    (hloc : AgreesOnLocals m m') (D : LocalDecomposition ι) (D' : LocalDecomposition ι)
    (_hD : D.IsAdmissible) (hD' : D'.IsAdmissible) (hobs : D.observable = D'.observable) :
    m.eval Finset.univ D.observable = m'.eval Finset.univ D.observable := by
  rw [hobs, marginalSufficiency hcons hadd D' hD', marginalSufficiency hcons' hadd' D' hD']
  exact Finset.sum_congr rfl (fun s hs => hloc s (D'.coeff s) (hD'.1 s hs))

/-! ## Concrete marginal families induced by a weight function -/

/-- Section 2.5: the marginal family induced by a global weight function, whose local
marginal on `s` is the global expectation of the `s`-local observable. -/
public def expectFamily (P : (ι → Bool) → ℝ) : MarginalFamily ι where
  eval := fun _ F => expect P F

/-- Section 2.3: the family induced by a global weight function is additive. -/
public theorem expectFamily_additive (P : (ι → Bool) → ℝ) : IsAdditiveFamily (expectFamily P) := by
  intro S G
  exact expect_sum P S G

/-- Section 2.5: marginals of a single global state are locally consistent. -/
public theorem expectFamily_consistent (P : (ι → Bool) → ℝ) :
    IsLocallyConsistent (expectFamily P) := by
  intro t s _ F _
  rfl

/-! ## Frustration-free local Hamiltonians (Section 2.3) -/

omit [Fintype ι] [DecidableEq ι] in
/-- Section 2.3: a sum of nonnegative local expectation values vanishes only if every term
vanishes, so a frustration-free ground state lies in the intersection of the local kernels. -/
public theorem frustrationFree_vanishing (S : Finset (Finset ι)) (a : Finset ι → ℝ)
    (hnonneg : ∀ s ∈ S, 0 ≤ a s) (hsum : ∑ s ∈ S, a s = 0) : ∀ s ∈ S, a s = 0 := by
  intro s hs
  have hle : a s ≤ ∑ t ∈ S, a t := Finset.single_le_sum hnonneg hs
  rw [hsum] at hle
  exact le_antisymm hle (hnonneg s hs)

omit [Fintype ι] [DecidableEq ι] in
/-- Section 1, robustness of the determination against perturbation of the local terms: if
the total energy is at most `delta`, every nonnegative local term is at most `delta`. -/
public theorem localTerm_le_of_total_le (S : Finset (Finset ι)) (a : Finset ι → ℝ)
    (delta : ℝ) (hnonneg : ∀ s ∈ S, 0 ≤ a s) (hsum : ∑ s ∈ S, a s ≤ delta) :
    ∀ s ∈ S, a s ≤ delta := by
  intro s hs
  have hle : a s ≤ ∑ t ∈ S, a t := Finset.single_le_sum hnonneg hs
  linarith

omit [Fintype ι] [DecidableEq ι] in
/-- Section 1, union bound over the `m` local marginals: if every local term is at most
`eps`, the total energy is at most `|S| * eps`. -/
public theorem total_le_card_mul (S : Finset (Finset ι)) (a : Finset ι → ℝ) (eps : ℝ)
    (h : ∀ s ∈ S, a s ≤ eps) : ∑ s ∈ S, a s ≤ S.card * eps := by
  calc ∑ s ∈ S, a s ≤ ∑ s ∈ S, eps := Finset.sum_le_sum h
    _ = S.card * eps := by rw [Finset.sum_const, nsmul_eq_mul]

end

@[expose] public section

/-! ## Sample and copy complexity (Section 1) -/

/-- Section 1: `N` copies at target accuracy `eps` suffice for the tomography protocol when
the total cost is at most `eps ^ 2 * N`. -/
public def CopiesSuffice (cost eps N : ℝ) : Prop :=
  cost ≤ eps ^ 2 * N

/-- Section 1: the sample cost `10 ^ k * n ^ m` of learning `m` reduced density matrices of
`k` sites among `n` sites. -/
public def marginalCost (k m n : ℕ) : ℝ := (10 : ℝ) ^ k * (n : ℝ) ^ m

/-- Section 1: adding one body to the marginal multiplies the sample cost by `10`. -/
public theorem marginalCost_succ (k m n : ℕ) :
    marginalCost (k + 1) m n = 10 * marginalCost k m n := by
  unfold marginalCost
  rw [pow_succ]
  ring

/-- Section 1: halving the target error costs a factor `4` in the number of copies. -/
public theorem copiesSuffice_halveError {cost eps N : ℝ} (h : CopiesSuffice cost eps N) :
    CopiesSuffice cost (eps / 2) (4 * N) := by
  unfold CopiesSuffice at *
  nlinarith

/-- Section 1: doubling the target error is compensated by a factor `4` in the number of
copies. -/
public theorem copiesSuffice_doubleError {cost eps N : ℝ}
    (h : CopiesSuffice cost (2 * eps) N) : CopiesSuffice cost eps (4 * N) := by
  unfold CopiesSuffice at *
  nlinarith

/-- Section 1: one more body is paid for by a factor `10` in the number of copies. -/
public theorem copiesSuffice_ten_mul {cost eps N : ℝ} :
    CopiesSuffice (10 * cost) eps N ↔ CopiesSuffice cost eps (N / 10) := by
  unfold CopiesSuffice
  constructor <;> intro h <;> nlinarith

/-- Section 1: the number of copies `10 ^ k * n ^ m / eps ^ 2` prescribed by the marginal
tomography protocol. -/
public noncomputable def requiredCopies (k m n : ℕ) (eps : ℝ) : ℝ :=
  marginalCost k m n / eps ^ 2

/-- Section 1: `10 ^ k * n ^ m / eps ^ 2` copies at accuracy `eps` carry total cost
`10 ^ k * n ^ m`. -/
public theorem requiredCopies_spec {k m n : ℕ} {eps : ℝ} (heps : 0 < eps) :
    requiredCopies k m n eps * eps ^ 2 = marginalCost k m n := by
  unfold requiredCopies
  field_simp

/-- Section 1: the accuracy reached with `N` copies scales like `sqrt (cost / N)`. -/
public noncomputable def accuracy (cost N : ℝ) : ℝ := Real.sqrt (cost / N)

/-- Section 1: squaring the accuracy recovers the cost per copy, for a nonnegative ratio. -/
public theorem accuracy_sq {cost N : ℝ} (h : 0 ≤ cost / N) :
    accuracy cost N ^ 2 = cost / N := by
  unfold accuracy
  exact Real.sq_sqrt h

end

end QatlibQuantumMeasurement.Papers.LearnMarg23
