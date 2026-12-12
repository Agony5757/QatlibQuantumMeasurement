module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Ring

/-!
# Joint state and measurement tomography: algebraic core

Companion formalization for arXiv:1803.08245v1, *Joint Quantum State and Measurement
Tomography with Incomplete Measurements*. The declarations below isolate the
linear-algebraic content of the model:

* the bilinear Born-rule calibration model `p = Tr (F * rho)` of Eq. (5), together with the
  hidden-outcome factorizations of the bare POVM (Eq. (1)) and the engineered POVMs
  (Eq. (2));
* the gauge freedom `rho ↦ A * rho * A†`, `F ↦ (A⁻¹)† * F * A⁻¹` of joint estimation, and
  the equivalence between identifiability and a trivial kernel of the Born-probability map;
* the trace-preserving constraints: POVM completeness, preservation of completeness under
  the stochastic coarse graining of Eq. (1), and trace preservation of Kraus maps;
* the population factorization `H = P * Q` behind the pseudo-inverse initialization of
  Eq. (7), and the log-likelihood decomposition of Eq. (8) and Eq. (9).
-/

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.JointStateMeas18

open scoped Matrix ComplexOrder

/-! ## The bilinear Born-rule calibration model of Eq. (5) -/

/-- The Born-rule probability `Tr (F * rho)` of the outcome with measurement operator `F` on
the state `rho`. Eq. (5) of the fixed edition expresses every reference and probing
probability in this bilinear form. -/
public def bornProb {n : Type*} [Fintype n] (F rho : Matrix n n ℂ) : ℂ :=
  Matrix.trace (F * rho)

/-- Trace is additive over finite sums of operators. This is the linearity used to pass from
the operator decompositions of Eq. (1) and Eq. (2) to the outcome probabilities. -/
public theorem trace_finset_sum {n ι : Type*} [Fintype n] (s : Finset ι)
    (M : ι → Matrix n n ℂ) :
    Matrix.trace (∑ i ∈ s, M i) = ∑ i ∈ s, Matrix.trace (M i) := by
  rw [Matrix.trace_sum]

/-- Bilinearity of the Born-rule model in the state: the probabilities of Eq. (5) are
additive in the prepared state. -/
public theorem bornProb_add_state {n : Type*} [Fintype n] (F rho sigma : Matrix n n ℂ) :
    bornProb F (rho + sigma) = bornProb F rho + bornProb F sigma := by
  simp only [bornProb, Matrix.mul_add, Matrix.trace_add]

/-- Homogeneity of the Born-rule model in the state: Eq. (5) is linear in `rho`. -/
public theorem bornProb_smul_state {n : Type*} [Fintype n] (c : ℂ) (F rho : Matrix n n ℂ) :
    bornProb F (c • rho) = c * bornProb F rho := by
  simp only [bornProb, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

/-- Bilinearity of the Born-rule model in the measurement operator: the mixtures of Eq. (1)
and Eq. (2) enter the probabilities of Eq. (5) additively. -/
public theorem bornProb_add_meas {n : Type*} [Fintype n] (F G rho : Matrix n n ℂ) :
    bornProb (F + G) rho = bornProb F rho + bornProb G rho := by
  simp only [bornProb, Matrix.add_mul, Matrix.trace_add]

/-- Homogeneity of the Born-rule model in the measurement operator: Eq. (5) is linear in the
measurement operator. -/
public theorem bornProb_smul_meas {n : Type*} [Fintype n] (c : ℂ) (F rho : Matrix n n ℂ) :
    bornProb (c • F) rho = c * bornProb F rho := by
  simp only [bornProb, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

/-- The Born probability of the zero operator vanishes. -/
public theorem bornProb_zero {n : Type*} [Fintype n] (F : Matrix n n ℂ) :
    bornProb F 0 = 0 := by
  simp only [bornProb, Matrix.mul_zero, Matrix.trace_zero]

/-- The Born probability is linear under negation of the state. -/
public theorem bornProb_neg {n : Type*} [Fintype n] (F rho : Matrix n n ℂ) :
    bornProb F (-rho) = -bornProb F rho := by
  simp only [bornProb, Matrix.mul_neg, Matrix.trace_neg]

/-- The Born probability of a difference of states is the difference of the probabilities;
this linearity identifies the kernel of the Born-probability map. -/
public theorem bornProb_sub {n : Type*} [Fintype n] (F rho sigma : Matrix n n ℂ) :
    bornProb F (rho - sigma) = bornProb F rho - bornProb F sigma := by
  simp only [sub_eq_add_neg, bornProb_add_state, bornProb_neg]

/-- The Born-rule model is additive over finite families of measurement operators; this is
the linearity behind the mixtures of Eq. (1) and Eq. (2). -/
public theorem bornProb_finset_sum {n ι : Type*} [Fintype n] (s : Finset ι)
    (F : ι → Matrix n n ℂ) (rho : Matrix n n ℂ) :
    bornProb (∑ i ∈ s, F i) rho = ∑ i ∈ s, bornProb (F i) rho := by
  simp only [bornProb, Finset.sum_mul, Matrix.trace_sum]

/-! ## The bare and engineered POVMs of Eq. (1) and Eq. (2) -/

/-- The bare measurement operators of Eq. (1), `F_b = ∑_k Q_{k,b} Π_k`: the observed outcome
`b` arises from the hidden outcome `k` of the underlying POVM through the transition matrix
`Q` of the Markov process. -/
public def bareMeas {n κ β : Type*} [Fintype κ]
    (Q : κ → β → ℂ) (Pi : κ → Matrix n n ℂ) (b : β) : Matrix n n ℂ :=
  ∑ k, Q k b • Pi k

/-- Conjugation `U† M U` of an operator by `U`: the rotated measurement operator
`Π_{i,k} = U_i† [Π_k]` of Eq. (2). -/
public def conjBy {n : Type*} [Fintype n] (U M : Matrix n n ℂ) : Matrix n n ℂ :=
  Uᴴ * M * U

/-- The engineered measurement operators of Eq. (2), `F_{i,b} = ∑_k Q_{k,b} Π_{i,k}` with
`Π_{i,k} = U_i† [Π_k]`. -/
public def engineeredMeas {n κ β ι : Type*} [Fintype n] [Fintype κ]
    (Q : κ → β → ℂ) (Pi : κ → Matrix n n ℂ) (U : ι → Matrix n n ℂ) (i : ι) (b : β) :
    Matrix n n ℂ :=
  ∑ k, Q k b • conjBy (U i) (Pi k)

/-- Eq. (1) on the bilinear model: the probability of the observed outcome `b` is the
`Q`-mixture of the hidden-outcome probabilities `Tr (Π_k rho)`. -/
public theorem bornProb_bareMeas {n κ β : Type*} [Fintype n] [Fintype κ]
    (Q : κ → β → ℂ) (Pi : κ → Matrix n n ℂ) (rho : Matrix n n ℂ) (b : β) :
    bornProb (bareMeas Q Pi b) rho = ∑ k, Q k b * bornProb (Pi k) rho := by
  simp only [bareMeas]
  rw [bornProb_finset_sum]
  exact Finset.sum_congr rfl fun k _ => bornProb_smul_meas (Q k b) (Pi k) rho

/-- Eq. (2) on the bilinear model: the engineered probability is the `Q`-mixture of the
probabilities of the rotated hidden POVM elements `U_i† [Π_k]`. -/
public theorem bornProb_engineered {n κ β ι : Type*} [Fintype n] [Fintype κ]
    (Q : κ → β → ℂ) (Pi : κ → Matrix n n ℂ) (U : ι → Matrix n n ℂ) (rho : Matrix n n ℂ)
    (i : ι) (b : β) :
    bornProb (engineeredMeas Q Pi U i b) rho
      = ∑ k, Q k b * bornProb (conjBy (U i) (Pi k)) rho := by
  simp only [engineeredMeas]
  rw [bornProb_finset_sum]
  exact Finset.sum_congr rfl fun k _ => bornProb_smul_meas (Q k b) (conjBy (U i) (Pi k)) rho

/-- Eq. (2) and Eq. (4): measuring with the rotated operator `U† F U` gives the same
probability as measuring the rotated state `U rho U†` with `F`. This is the cyclicity of the
trace that lets the high-fidelity unitaries be applied on either side. -/
public theorem bornProb_conjBy {n : Type*} [Fintype n] (U F rho : Matrix n n ℂ) :
    bornProb (conjBy U F) rho = bornProb F (U * rho * Uᴴ) := by
  have h1 : (Uᴴ * F * U) * rho = Uᴴ * (F * (U * rho)) := by
    simp only [Matrix.mul_assoc]
  have h2 : Matrix.trace (Uᴴ * (F * (U * rho))) = Matrix.trace (F * (U * rho * Uᴴ)) := by
    conv_lhs => rw [Matrix.trace_mul_comm Uᴴ (F * (U * rho))]
    conv_lhs => rw [Matrix.mul_assoc]
  simp only [bornProb, conjBy, h1, h2]

/-! ## Gauge freedom and identifiability -/

/-- Gauge freedom of joint state and measurement tomography: the simultaneous
transformation `rho ↦ A rho A†`, `F ↦ (A⁻¹)† F A⁻¹` leaves every Born probability of
Eq. (5) invariant. The inverse data are the hypotheses `C * A = 1` and `A† * B = 1`, that is,
`C = A⁻¹` and `B = (A†)⁻¹`. Consequently the data fix `(rho, F)` at most up to this gauge
orbit. -/
public theorem bornProb_gauge {n : Type*} [Fintype n] [DecidableEq n]
    (A C B F rho : Matrix n n ℂ) (hCA : C * A = 1) (hAB : Aᴴ * B = 1) :
    bornProb (B * F * C) (A * rho * Aᴴ) = bornProb F rho := by
  have h1 : (B * F * C) * (A * rho * Aᴴ) = B * F * rho * Aᴴ := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc C A (rho * Aᴴ), hCA, Matrix.one_mul]
  have h2 : Matrix.trace (B * F * rho * Aᴴ) = Matrix.trace (F * rho) := by
    conv_lhs => rw [Matrix.trace_mul_comm (B * F * rho) Aᴴ]
    rw [Matrix.mul_assoc B F rho, ← Matrix.mul_assoc Aᴴ B (F * rho), hAB, Matrix.one_mul]
  simp only [bornProb, h1, h2]

/-- Unitary gauge freedom: conjugating both the state and the measurement operator by the
same unitary `U` leaves the Born probability invariant. This is the invertible gauge of
`bornProb_gauge` with `A = U`, `C = U†` and `B = U`. -/
public theorem bornProb_unitary_conj {n : Type*} [Fintype n] [DecidableEq n]
    (U F rho : Matrix n n ℂ) (hU : Uᴴ * U = 1) :
    bornProb (U * F * Uᴴ) (U * rho * Uᴴ) = bornProb F rho :=
  bornProb_gauge U Uᴴ U F rho hU hU

/-- Completeness (trace preservation) of a POVM: if `∑_b F_b = 1`, the Born probabilities of
Eq. (5) sum to `Tr rho`. -/
public theorem sum_bornProb_eq_trace {n β : Type*} [Fintype n] [Fintype β] [DecidableEq n]
    (F : β → Matrix n n ℂ) (rho : Matrix n n ℂ) (hF : ∑ b, F b = 1) :
    ∑ b, bornProb (F b) rho = Matrix.trace rho := by
  rw [← bornProb_finset_sum, hF]
  simp only [bornProb, Matrix.one_mul]

/-- Normalization of the Born-rule model: for a complete POVM and a normalized state, all
outcome probabilities of Eq. (5) sum to one. -/
public theorem sum_bornProb_eq_one {n β : Type*} [Fintype n] [Fintype β] [DecidableEq n]
    (F : β → Matrix n n ℂ) (rho : Matrix n n ℂ) (hF : ∑ b, F b = 1)
    (hrho : Matrix.trace rho = 1) :
    ∑ b, bornProb (F b) rho = 1 := by
  rw [sum_bornProb_eq_trace F rho hF, hrho]

/-- A finite-outcome POVM as in Sec. II: every element is positive semidefinite and the
elements sum to the identity, encoding `F_b ≥ 0` and `∑_b F_b = 1`. -/
public def isPOVM {n β : Type*} [Fintype n] [Fintype β] [DecidableEq n]
    (F : β → Matrix n n ℂ) : Prop :=
  (∀ b, Matrix.PosSemidef (F b)) ∧ ∑ b, F b = 1

/-- A density matrix as in Sec. II: positive semidefinite and of unit trace. -/
public def isDensity {n : Type*} [Fintype n] [DecidableEq n] (rho : Matrix n n ℂ) : Prop :=
  Matrix.PosSemidef rho ∧ Matrix.trace rho = 1

/-- Trace preservation for a POVM and a density matrix: the outcome probabilities of Eq. (5)
sum to one. -/
public theorem isPOVM_sum_bornProb {n β : Type*} [Fintype n] [Fintype β] [DecidableEq n]
    (F : β → Matrix n n ℂ) (rho : Matrix n n ℂ) (hF : isPOVM F) (hrho : isDensity rho) :
    ∑ b, bornProb (F b) rho = 1 :=
  sum_bornProb_eq_one F rho hF.2 hrho.2

/-! ## Trace-preserving constraints -/

/-- Cyclicity of the trace for conjugated products: `Tr (A rho A†) = Tr (A† A rho)`. -/
public theorem trace_mul_conj {n : Type*} [Fintype n] (A rho : Matrix n n ℂ) :
    Matrix.trace (A * rho * Aᴴ) = Matrix.trace (Aᴴ * A * rho) := by
  rw [Matrix.trace_mul_comm (A * rho) Aᴴ, Matrix.mul_assoc]

/-- Distributivity of a finite sum of matrices over matrix multiplication on the right. -/
public theorem finset_sum_mul {n ι : Type*} [Fintype n] (s : Finset ι)
    (M : ι → Matrix n n ℂ) (N : Matrix n n ℂ) :
    (∑ i ∈ s, M i) * N = ∑ i ∈ s, M i * N := by
  rw [Finset.sum_mul]

/-- Pulling a matrix out of a finite sum of scalar multiples:
`∑_i c_i • M = (∑_i c_i) • M`. -/
public theorem finset_sum_smul_const {n ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (M : Matrix n n ℂ) :
    ∑ i ∈ s, c i • M = (∑ i ∈ s, c i) • M := by
  rw [Finset.sum_smul]

/-- Trace preservation of a Kraus map: the trace-preserving constraint
`∑_k K_k† K_k = 1` implies `Tr (∑_k K_k rho K_k†) = Tr rho`. -/
public theorem trace_krausMap {n κ : Type*} [Fintype n] [Fintype κ] [DecidableEq n]
    (K : κ → Matrix n n ℂ) (rho : Matrix n n ℂ) (hK : ∑ k, (K k)ᴴ * K k = 1) :
    Matrix.trace (∑ k, K k * rho * (K k)ᴴ) = Matrix.trace rho := by
  rw [trace_finset_sum]
  simp only [trace_mul_conj]
  have hmerge : (∑ k, (K k)ᴴ * K k) * rho = ∑ k, (K k)ᴴ * K k * rho :=
    finset_sum_mul Finset.univ (fun k => (K k)ᴴ * K k) rho
  rw [← trace_finset_sum, ← hmerge, hK, Matrix.one_mul]

/-- Eq. (1) preserves completeness: if `Q` maps hidden outcomes to observed ones
stochastically (`∑_b Q_{k,b} = 1` for every `k`) and the underlying POVM is complete, then
the bare POVM `{F_b}` of Eq. (1) is complete as well. -/
public theorem bareMeas_sum_eq_one {n κ β : Type*} [Fintype n] [Fintype κ] [Fintype β]
    [DecidableEq n] (Q : κ → β → ℂ) (Pi : κ → Matrix n n ℂ)
    (hQ : ∀ k, ∑ b, Q k b = 1) (hPi : ∑ k, Pi k = 1) :
    ∑ b, bareMeas Q Pi b = 1 := by
  simp only [bareMeas]
  rw [Finset.sum_comm]
  simp_rw [finset_sum_smul_const, hQ, one_smul]
  exact hPi

/-! ## Population factorization and the pseudo-inverse of Eq. (7) -/

/-- Eq. (3) and Eq. (5) in matrix form: the table of Born probabilities factorizes as
`H_{i,b} = ∑_k P_{i,k} Q_{k,b}`, with the known populations `P_{i,k} = Tr (Π_k τ_i)` and the
unknown transition matrix `Q` of Eq. (1). -/
public theorem bornTable_factorizes {n κ β ι : Type*} [Fintype n] [Fintype κ]
    (Q : κ → β → ℂ) (Pi : κ → Matrix n n ℂ) (tau : ι → Matrix n n ℂ) (i : ι) (b : β) :
    bornProb (bareMeas Q Pi b) (tau i) = ∑ k, Matrix.trace (Pi k * tau i) * Q k b := by
  rw [bornProb_bareMeas]
  simp only [bornProb]
  exact Finset.sum_congr rfl fun k _ => mul_comm (Q k b) (Matrix.trace (Pi k * tau i))

/-- Eq. (7): if `P` has a left inverse `L` (the pseudo-inverse `(Pᵀ P)⁻¹ Pᵀ` in the
full-column-rank case) and the exact histogram matrix satisfies `H = P * Q`, then the
pseudo-inverse estimate recovers the transition matrix, `L * H = Q`. -/
public theorem pseudoInverse_recovers {ι κ γ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (P : Matrix ι κ ℂ) (L : Matrix κ ι ℂ) (Q : Matrix κ γ ℂ)
    (H : Matrix ι γ ℂ) (hL : L * P = 1) (hH : H = P * Q) : L * H = Q := by
  rw [hH, ← Matrix.mul_assoc, hL, Matrix.one_mul]

/-! ## Identifiability and set-identifiability (Sec. V) -/

/-- Two states are indistinguishable by a measurement family when all their Born
probabilities of Eq. (5) agree. -/
public def indistinguishable {n β : Type*} [Fintype n] (F : β → Matrix n n ℂ)
    (rho sigma : Matrix n n ℂ) : Prop :=
  ∀ b, bornProb (F b) rho = bornProb (F b) sigma

/-- Identifiability, that is, informational completeness as in Sec. II: the Born
probabilities determine the state uniquely. -/
public def identifiable {n β : Type*} [Fintype n] (F : β → Matrix n n ℂ) : Prop :=
  ∀ rho sigma, indistinguishable F rho sigma → rho = sigma

/-- Indistinguishability is symmetric. -/
public theorem indistinguishable_symm {n β : Type*} [Fintype n] (F : β → Matrix n n ℂ)
    {rho sigma : Matrix n n ℂ} (h : indistinguishable F rho sigma) :
    indistinguishable F sigma rho := fun b => (h b).symm

/-- Identifiability is equivalent to a trivial kernel of the Born-probability map: the states
are identifiable from the data of Eq. (5) if and only if no nonzero operator is invisible to
every measurement operator. This is the gauge analysis behind the identifiable and
non-identifiable cases discussed in Sec. V. -/
public theorem identifiable_iff_trivial_kernel {n β : Type*} [Fintype n]
    (F : β → Matrix n n ℂ) :
    identifiable F ↔ ∀ D : Matrix n n ℂ, (∀ b, bornProb (F b) D = 0) → D = 0 := by
  constructor
  · intro h D hD
    have h0 : indistinguishable F 0 D := by
      intro b
      rw [bornProb_zero, hD b]
    exact (h 0 D h0).symm
  · intro h rho sigma hrs
    have hD : ∀ b, bornProb (F b) (rho - sigma) = 0 := by
      intro b
      rw [bornProb_sub, hrs b, sub_self]
    exact sub_eq_zero.mp (h (rho - sigma) hD)

/-- The compatible set of Sec. V: the states whose Born probabilities of Eq. (5) agree with
those of `rho`. These are the states that cannot be distinguished from `rho` by the
available measurements, the set-identifiable family of the paper. -/
public def compatibleSet {n β : Type*} [Fintype n] (F : β → Matrix n n ℂ)
    (rho : Matrix n n ℂ) : Set (Matrix n n ℂ) :=
  {sigma | indistinguishable F rho sigma}

/-- The compatible set is closed under mixing: if `sigma` is compatible with `rho`, then so is
every affine combination `(1 - t) sigma + t rho`. For a real weight `t` this is a convex
mixture of compatible states, the relaxation used for the bounds of Sec. V. -/
public theorem compatibleSet_mix {n β : Type*} [Fintype n] (F : β → Matrix n n ℂ)
    {rho sigma : Matrix n n ℂ} (h : indistinguishable F rho sigma) (t : ℂ) :
    (1 - t) • sigma + t • rho ∈ compatibleSet F rho := by
  change indistinguishable F rho ((1 - t) • sigma + t • rho)
  intro b
  rw [bornProb_add_state, bornProb_smul_state, bornProb_smul_state, ← h b]
  ring

/-! ## The likelihood of Eq. (8) and Eq. (9) -/

/-- Log-likelihood decomposition behind Eq. (8) and Eq. (9): for positive probabilities and
observed counts `N`, the logarithm of the product likelihood is the count-weighted sum of the
log-probabilities. This is the objective that the alternating maximization of Sec. IV splits
into the state part and the measurement part. -/
public theorem logLikelihood_eq_sum {ι : Type*} [Fintype ι] (p : ι → ℝ) (N : ι → ℕ)
    (hp : ∀ i, 0 < p i) :
    Real.log (∏ i, p i ^ N i) = ∑ i, (N i : ℝ) * Real.log (p i) := by
  calc
    Real.log (∏ i, p i ^ N i) = ∑ i, Real.log (p i ^ N i) :=
      Real.log_prod (fun i _ => ne_of_gt (pow_pos (hp i) (N i)))
    _ = ∑ i, (N i : ℝ) * Real.log (p i) :=
      Finset.sum_congr rfl fun i _ => Real.log_pow (p i) (N i)

end QatlibQuantumMeasurement.Papers.JointStateMeas18

end
