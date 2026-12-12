module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Verification of state and entanglement with incomplete tomography

Algebraic layer of arXiv:1207.5386v1: convexity of the feasible set of
maximum-likelihood estimators fixed by incomplete expectation data, positivity and
Cauchy--Schwarz coherence bounds for density-matrix blocks, and certification of
fidelity and entanglement-witness bounds.
-/

namespace QatlibQuantumMeasurement.Papers.IncompVerif12

/-! ## Two-level positivity and coherence bounds -/

/-- Diagonal populations and off-diagonal coherence of a two-level density-matrix
block, representing the matrix `!![a, z; star z, d]`. -/
public structure QubitBlock where
  a : ℝ
  d : ℝ
  z : ℂ

/-- Positivity certificate for a `2 × 2` block: nonnegative populations together
with the coherence bound `|z|² ≤ a d`. For `2 × 2` matrices this certificate is
equivalent to positive semidefiniteness. -/
public def QubitBlock.Positive (X : QubitBlock) : Prop :=
  0 ≤ X.a ∧ 0 ≤ X.d ∧ Complex.normSq X.z ≤ X.a * X.d

/-- Determinant `ρ_{00} ρ_{11} - |ρ_{01}|²` of the represented `2 × 2` block. -/
public def QubitBlock.det (X : QubitBlock) : ℝ :=
  X.a * X.d - Complex.normSq X.z

/-- The positivity constraint `ρ ≥ 0` for a `2 × 2` block makes its determinant
nonnegative. -/
public theorem qubitBlock_det_nonneg (X : QubitBlock) (hX : X.Positive) :
    0 ≤ X.det := by
  change 0 ≤ X.a * X.d - Complex.normSq X.z
  linarith [hX.2.2]

/-- Cauchy–Schwarz positivity bound `|ρ_{01}|² ≤ ρ_{00} ρ_{11}` for a positive
`2 × 2` block, the coherence constraint used in Sec. 3 of 1207.5386v1. -/
public theorem coherence_bound (X : QubitBlock) (hX : X.Positive) :
    Complex.normSq X.z ≤ X.a * X.d :=
  hX.2.2

/-- Normalized qubit coherence bound: under the trace constraint
`ρ_{00} + ρ_{11} = 1`, positivity gives `|ρ_{01}|² ≤ 1/4`. -/
public theorem coherence_bound_normalized (X : QubitBlock) (hX : X.Positive)
    (htr : X.a + X.d = 1) : Complex.normSq X.z ≤ 1 / 4 := by
  have hsum : (X.a + X.d) ^ 2 = 1 := by
    rw [htr]
    norm_num
  have hfour : 4 * (X.a * X.d) = (X.a + X.d) ^ 2 - (X.a - X.d) ^ 2 := by
    ring
  have hsq : 0 ≤ (X.a - X.d) ^ 2 := sq_nonneg (X.a - X.d)
  have hprod : X.a * X.d ≤ 1 / 4 := by
    have h4 : 4 * (X.a * X.d) ≤ 1 := by
      rw [hfour]
      linarith
    linarith
  linarith [hX.2.2]

/-! ## Coherence bounds in dimension `D` -/

/-- Diagonal populations and off-diagonal coherences of a density-matrix candidate
on a `D`-dimensional Hilbert space. -/
public structure MatrixData (D : ℕ) where
  diag : Fin D → ℝ
  offdiag : Fin D → Fin D → ℂ

/-- Hermiticity `ρ_{ji} = conjugate ρ_{ij}` of the represented matrix. -/
public def MatrixData.Hermitian {D : ℕ} (X : MatrixData D) : Prop :=
  ∀ i j, X.offdiag j i = star (X.offdiag i j)

/-- Every two-dimensional principal block satisfies the positivity certificate;
this is the blockwise form of `ρ ≥ 0` used for the coherence bounds. -/
public def MatrixData.BlockPositive {D : ℕ} (X : MatrixData D) : Prop :=
  ∀ i j, (⟨X.diag i, X.diag j, X.offdiag i j⟩ : QubitBlock).Positive

/-- The coherence bound `|ρ_{ij}|² ≤ ρ_{ii} ρ_{jj}` for all level pairs, obtained
from the positivity certificate of the `2 × 2` principal blocks (Sec. 3 of
1207.5386v1). -/
public theorem coherence_bound_general {D : ℕ} (X : MatrixData D)
    (hX : X.BlockPositive) (i j : Fin D) :
    Complex.normSq (X.offdiag i j) ≤ X.diag i * X.diag j :=
  (hX i j).2.2

/-- Pair-normalized coherence bound: if the diagonal populations satisfy
`ρ_{ii} + ρ_{jj} ≤ 1`, then `|ρ_{ij}|² ≤ 1/4`. -/
public theorem coherence_bound_pair_normalized {D : ℕ} (X : MatrixData D)
    (hX : X.BlockPositive) (i j : Fin D) (hpair : X.diag i + X.diag j ≤ 1) :
    Complex.normSq (X.offdiag i j) ≤ 1 / 4 := by
  have hi : 0 ≤ X.diag i := (hX i i).1
  have hj : 0 ≤ X.diag j := (hX j j).1
  have ht0 : 0 ≤ X.diag i + X.diag j := add_nonneg hi hj
  have htsq : (X.diag i + X.diag j) ^ 2 ≤ X.diag i + X.diag j := by
    have hnonneg : 0 ≤ (X.diag i + X.diag j) * (1 - (X.diag i + X.diag j)) :=
      mul_nonneg ht0 (sub_nonneg.mpr hpair)
    have hdiff : (X.diag i + X.diag j) - (X.diag i + X.diag j) ^ 2 =
        (X.diag i + X.diag j) * (1 - (X.diag i + X.diag j)) := by
      ring
    linarith
  have hfour : 4 * (X.diag i * X.diag j) =
      (X.diag i + X.diag j) ^ 2 - (X.diag i - X.diag j) ^ 2 := by
    ring
  have hsq : 0 ≤ (X.diag i - X.diag j) ^ 2 := sq_nonneg (X.diag i - X.diag j)
  have hprod : X.diag i * X.diag j ≤ 1 / 4 := by
    have h4 : 4 * (X.diag i * X.diag j) ≤ 1 := by
      rw [hfour]
      linarith
    linarith
  linarith [(hX i j).2.2]

/-! ## Convex feasible sets of estimators -/

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable {ι : Type*}

/-- Convexity of a set in a real vector space: closure under convex combinations
`a • x + b • y` with `a, b ≥ 0` and `a + b = 1`. -/
public def ConvexSet (S : Set E) : Prop :=
  ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → ∀ ⦃a b : ℝ⦄,
    0 ≤ a → 0 ≤ b → a + b = 1 → a • x + b • y ∈ S

/-- The feasible set of estimators consistent with incomplete data: the positivity
cone `C`, the unit-trace constraint, and the measured expectation values
`tr{ρ P_j} = tr{ρ̂_ML P_j}`. This is the constraint set of Sec. 3 of 1207.5386v1. -/
public def FeasibleSet (C : Set E) (tr : E →ₗ[ℝ] ℝ) (p : ι → E →ₗ[ℝ] ℝ)
    (target : ι → ℝ) : Set E :=
  {rho | rho ∈ C ∧ tr rho = 1 ∧ ∀ j, p j rho = target j}

/-- The feasible set is convex: the positivity cone is convex and the trace and
measured-expectation constraints are affine. Cf. Sec. 2 of 1207.5386v1: "This set
is convex since the likelihood functional is concave in ρ". -/
public theorem feasibleSet_convex (C : Set E) (tr : E →ₗ[ℝ] ℝ)
    (p : ι → E →ₗ[ℝ] ℝ) (target : ι → ℝ) (hC : ConvexSet C) :
    ConvexSet (FeasibleSet C tr p target) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hxC, hxtr, hxp⟩ := hx
  obtain ⟨hyC, hytr, hyp⟩ := hy
  change a • x + b • y ∈ C ∧ tr (a • x + b • y) = 1 ∧
    ∀ j, p j (a • x + b • y) = target j
  refine ⟨hC hxC hyC ha hb hab, ?_, ?_⟩
  · have hlin : tr (a • x + b • y) = a * tr x + b * tr y := by simp
    rw [hlin, hxtr, hytr]
    linarith
  · intro j
    have hlin : p j (a • x + b • y) = a * p j x + b * p j y := by simp
    rw [hlin, hxp j, hyp j, ← add_mul, hab, one_mul]

/-- The set of feasible estimators attaining a fixed value of a linear functional is
convex; in particular the ML plateau of estimators with maximal likelihood is
convex, as noted in Sec. 2 of 1207.5386v1. -/
public theorem levelSet_convex (S : Set E) (hS : ConvexSet S) (f : E →ₗ[ℝ] ℝ)
    (c : ℝ) : ConvexSet {rho | rho ∈ S ∧ f rho = c} := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hxS, hxf⟩ := hx
  obtain ⟨hyS, hyf⟩ := hy
  change a • x + b • y ∈ S ∧ f (a • x + b • y) = c
  refine ⟨hS hxS hyS ha hb hab, ?_⟩
  have hlin : f (a • x + b • y) = a * f x + b * f y := by simp
  rw [hlin, hxf, hyf, ← add_mul, hab, one_mul]

/-- The feasible set of density-matrix estimators in dimension `D`, a specialization
of `FeasibleSet` to complex `D × D` matrices. -/
public def MatrixFeasibleSet {D : ℕ} (C : Set (Matrix (Fin D) (Fin D) ℂ))
    (tr : Matrix (Fin D) (Fin D) ℂ →ₗ[ℝ] ℝ)
    (p : ι → Matrix (Fin D) (Fin D) ℂ →ₗ[ℝ] ℝ) (target : ι → ℝ) :
    Set (Matrix (Fin D) (Fin D) ℂ) :=
  FeasibleSet C tr p target

/-- Convexity of the density-matrix feasible set in dimension `D` (Sec. 3 of
1207.5386v1, constraint list for the SDP). -/
public theorem matrixFeasibleSet_convex {D : ℕ} (C : Set (Matrix (Fin D) (Fin D) ℂ))
    (tr : Matrix (Fin D) (Fin D) ℂ →ₗ[ℝ] ℝ)
    (p : ι → Matrix (Fin D) (Fin D) ℂ →ₗ[ℝ] ℝ) (target : ι → ℝ)
    (hC : ConvexSet C) : ConvexSet (MatrixFeasibleSet C tr p target) :=
  feasibleSet_convex C tr p target hC

/-- Face property of the maximum of a linear functional over a convex set: if a
maximizer is a strict convex combination of two feasible points, both points are
maximizers. This is the algebraic content of the statement in Sec. 3 of
1207.5386v1 that maxima and minima of `f(H; ρ) = tr{ρH}` lie on the boundary of
the feasible set. -/
public theorem maximizer_strict_convex_combination (S : Set E) (f : E →ₗ[ℝ] ℝ)
    (c : ℝ) (hmax : ∀ x ∈ S, f x ≤ c) {x y z : E} (_hx : x ∈ S) (hy : y ∈ S)
    (hz : z ∈ S) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hxval : f x = c) (hmix : x = a • y + b • z) :
    f y = c ∧ f z = c := by
  have hy' : f y ≤ c := hmax y hy
  have hz' : f z ≤ c := hmax z hz
  have hlin : f x = a * f y + b * f z := by
    rw [hmix]
    simp
  have hc : a * c + b * c = c := by
    rw [← add_mul, hab, one_mul]
  constructor
  · by_contra hne
    have hlt : f y < c := lt_of_le_of_ne hy' hne
    have hlt' : a * f y < a * c := mul_lt_mul_of_pos_left hlt ha
    have hcz : b * f z ≤ b * c := mul_le_mul_of_nonneg_left hz' (le_of_lt hb)
    have hstrict : a * f y + b * f z < c := by linarith
    linarith
  · by_contra hne
    have hlt : f z < c := lt_of_le_of_ne hz' hne
    have hlt' : b * f z < b * c := mul_lt_mul_of_pos_left hlt hb
    have hcy : a * f y ≤ a * c := mul_le_mul_of_nonneg_left hy' (le_of_lt ha)
    have hstrict : a * f y + b * f z < c := by linarith
    linarith

/-! ## Fidelity and witness certification -/

/-- A Hermitian operator `W`, represented by its expectation functional
`rho ↦ tr{rho W}`, is an entanglement witness when every separable state has
nonnegative expectation, `tr{ρ_sep W} ≥ 0`; cf. Sec. 3 of 1207.5386v1. -/
public def IsWitness (sep : E → Prop) (fW : E →ₗ[ℝ] ℝ) : Prop :=
  ∀ sigma, sep sigma → 0 ≤ fW sigma

/-- `M` is the maximum of the linear functional `f` over `S`, attained at a point
of `S`. -/
public def IsMaxOver (S : Set E) (f : E →ₗ[ℝ] ℝ) (M : ℝ) : Prop :=
  (∃ x, x ∈ S ∧ f x = M) ∧ ∀ x, x ∈ S → f x ≤ M

/-- `m` is the minimum of the linear functional `f` over `S`, attained at a point
of `S`. -/
public def IsMinOver (S : Set E) (f : E →ₗ[ℝ] ℝ) (m : ℝ) : Prop :=
  (∃ x, x ∈ S ∧ f x = m) ∧ ∀ x, x ∈ S → m ≤ f x

/-- A certified lower bound for a fidelity functional over a set of estimators is
inherited by every feasible state; this is the transfer step of the fidelity bounds
obtained by SDP in Sec. 3 of 1207.5386v1. -/
public theorem fidelity_lower_bound_transfer (S : Set E) (fid : E →ₗ[ℝ] ℝ)
    (m : ℝ) (hlower : ∀ rho ∈ S, m ≤ fid rho) {rhoTrue : E}
    (htrue : rhoTrue ∈ S) : m ≤ fid rhoTrue :=
  hlower rhoTrue htrue

/-- Specialization of the fidelity lower-bound transfer to the incomplete-data
feasible set (Sec. 3 of 1207.5386v1). -/
public theorem feasible_fidelity_lower_bound (C : Set E) (tr : E →ₗ[ℝ] ℝ)
    (p : ι → E →ₗ[ℝ] ℝ) (target : ι → ℝ) (fid : E →ₗ[ℝ] ℝ) (m : ℝ)
    (hlower : ∀ rho ∈ FeasibleSet C tr p target, m ≤ fid rho) {rhoTrue : E}
    (htrue : rhoTrue ∈ FeasibleSet C tr p target) : m ≤ fid rhoTrue :=
  hlower rhoTrue htrue

/-- An upper bound `M` for the witness expectation over a set of feasible states
certifies entanglement whenever `M < 0`: no state in the set can be separable. This
is the inference of Sec. 3 of 1207.5386v1 ("if the maximum value ... is negative,
we can immediately conclude that the true state is entangled"). -/
public theorem witness_certifies_entanglement (sep : E → Prop) (fW : E →ₗ[ℝ] ℝ)
    (S : Set E) (M : ℝ) (hW : IsWitness sep fW)
    (hbound : ∀ rho ∈ S, fW rho ≤ M) (hM : M < 0) :
    ∀ rho ∈ S, ¬ sep rho := by
  intro rho hrho hsep
  have h0 : 0 ≤ fW rho := hW rho hsep
  have hle : fW rho ≤ M := hbound rho hrho
  linarith

/-- Witness verification from incomplete data: if the maximum witness expectation
over the feasible set is negative, every estimator consistent with the data is
entangled (Sec. 3 of 1207.5386v1). -/
public theorem feasible_witness_certifies (C : Set E) (tr : E →ₗ[ℝ] ℝ)
    (p : ι → E →ₗ[ℝ] ℝ) (target : ι → ℝ) (sep : E → Prop)
    (fW : E →ₗ[ℝ] ℝ) (M : ℝ) (hW : IsWitness sep fW)
    (hmax : IsMaxOver (FeasibleSet C tr p target) fW M) (hM : M < 0) :
    ∀ rho ∈ FeasibleSet C tr p target, ¬ sep rho := by
  intro rho hrho hsep
  have h0 : 0 ≤ fW rho := hW rho hsep
  have hle : fW rho ≤ M := hmax.2 rho hrho
  linarith

/-- The true state, being consistent with the incomplete data, is certified
entangled whenever the maximum witness expectation over the feasible set is
negative (Sec. 3 of 1207.5386v1). -/
public theorem trueState_entangled_of_witness (C : Set E) (tr : E →ₗ[ℝ] ℝ)
    (p : ι → E →ₗ[ℝ] ℝ) (target : ι → ℝ) (sep : E → Prop)
    (fW : E →ₗ[ℝ] ℝ) (M : ℝ) (hW : IsWitness sep fW)
    (hmax : IsMaxOver (FeasibleSet C tr p target) fW M) (hM : M < 0)
    {rhoTrue : E} (htrue : rhoTrue ∈ FeasibleSet C tr p target) :
    ¬ sep rhoTrue :=
  feasible_witness_certifies C tr p target sep fW M hW hmax hM rhoTrue htrue

/-- The true witness expectation is bracketed by the minimum and maximum of the
witness functional over the feasible set, the certified interval obtained by SDP in
Sec. 3 of 1207.5386v1. -/
public theorem witness_expectation_interval (S : Set E) (fW : E →ₗ[ℝ] ℝ)
    (m M : ℝ) (hmin : IsMinOver S fW m) (hmax : IsMaxOver S fW M)
    {rhoTrue : E} (htrue : rhoTrue ∈ S) :
    m ≤ fW rhoTrue ∧ fW rhoTrue ≤ M :=
  ⟨hmin.2 rhoTrue htrue, hmax.2 rhoTrue htrue⟩

end QatlibQuantumMeasurement.Papers.IncompVerif12

end
