module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# The Fidelity of Recovery is Multiplicative

Formalization of the finite-dimensional algebraic and convex-duality core of
M. Berta and M. Tomamichel, *The Fidelity of Recovery is Multiplicative*,
arXiv:1502.07973v1 (fixed edition), Sections II and III.

The development has five layers.

* **Squared overlaps of product purifications.**  `cAbs2`, `overlap`, `uhlmannFid` and
  `pairVec` model the squared Uhlmann fidelity `F(ρ,σ) = (tr √(√ρ σ √ρ))²` of eq. (4) for
  pure states.  `overlap_pairVec` and `uhlmannFid_pairVec` are the multiplicative
  identities for bipartite product purifications used around eqs. (13) and (14).
* **Trace algebra of tensor products.**  `kron`, `kron_trace`, `kron_mul` and
  `matDualObj_tensor` are the matrix identities that make the Alberti-form objective of
  eq. (28) factorize over tensor products.
* **Scalar convex analysis.**  `sqrt_mul_le_half_add` is the arithmetic--geometric mean
  step of eq. (27) and `exists_scale_eq` is the rescaling of `(R_AB, Q_AD)` performed
  between eq. (26) and eq. (28).
* **The Alberti-form program.**  `Feas` and `dualVal` present the dual program of
  eqs. (11) and (28) in the commuting (diagonal) presentation of the finite-dimensional
  operators, in which the Loewner inequality `1_B ⊗ Q_AD ≥ R_AB ⊗ 1_D` becomes the
  entrywise condition `Q a d ≥ R a b`.  `feas_tensor` is eq. (31) and `dualVal_tensor` is
  eq. (32); `recFid` is the infimum of eq. (28).
* **Multiplicativity.**  `recFid_tensor_le_mul` is the dual bound of eqs. (32) and (33),
  `clFid_tensor` is the product-fidelity identity underlying the product-recovery-map
  bound of eq. (30), and `recFid_mul` assembles eq. (29) (Proposition 2).

The appendix-style operational statements of Sections IV and V (Theorem 3, eq. (48)) are
outside the algebraic core and are not formalized here.
-/

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.MultFidel15

/-! ## 1. Squared overlaps and Uhlmann fidelities of product purifications -/

/-- The squared modulus `z.re ^ 2 + z.im ^ 2` of a complex number.  This is the
`|tr √(√ρ σ √ρ)|²` quantity of eq. (4) in the pure-state case, written without relying on
`Complex.normSq`. -/
public def cAbs2 (z : ℂ) : ℝ := z.re ^ 2 + z.im ^ 2

/-- The squared modulus of a complex number is nonnegative (auxiliary identity for the
fidelity `F(ρ,σ) = (tr √(√ρ σ √ρ))²` of eq. (4)). -/
public theorem cAbs2_nonneg (z : ℂ) : 0 ≤ cAbs2 z := by
  unfold cAbs2
  positivity

/-- The squared modulus is multiplicative, `cAbs2 (z * w) = cAbs2 z * cAbs2 w`.  This is
the arithmetic content of the multiplicativity of the fidelity `F` of eq. (4) for product
states. -/
public theorem cAbs2_mul (z w : ℂ) : cAbs2 (z * w) = cAbs2 z * cAbs2 w := by
  simp only [cAbs2, Complex.mul_re, Complex.mul_im]
  ring

/-- The sesquilinear overlap `∑ i, conj (x i) * y i` of two vectors. -/
public def overlap {ι : Type*} [Fintype ι] (x y : ι → ℂ) : ℂ := ∑ i, star (x i) * y i

/-- Uhlmann's squared fidelity of two unnormalised pure states, i.e. the pure-state case of
`F(ρ,σ) = (tr √(√ρ σ √ρ))²` from eq. (4). -/
public def uhlmannFid {ι : Type*} [Fintype ι] (x y : ι → ℂ) : ℝ := cAbs2 (overlap x y)

/-- The product vector `(i, j) ↦ x i * y j` on the product index set, i.e. the bipartite
product purification appearing in the Schmidt decomposition of eq. (14). -/
public def pairVec {ι κ : Type*} (x : ι → ℂ) (y : κ → ℂ) : ι × κ → ℂ := fun i => x i.1 * y i.2

/-- Overlaps of product vectors factorize, `⟨x ⊗ y, x' ⊗ y'⟩ = ⟨x, x'⟩ ⟨y, y'⟩`.  This is
the pure-state content of the purification identities (13) and (14) of `1502.07973v1`. -/
public theorem overlap_pairVec {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x x' : ι → ℂ) (y y' : κ → ℂ) :
    overlap (pairVec x y) (pairVec x' y') = overlap x x' * overlap y y' := by
  simp only [overlap, pairVec, star_mul]
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

/-- The squared Uhlmann fidelity is multiplicative on bipartite product purifications,
`F(x ⊗ y, x' ⊗ y') = F(x, x') · F(y, y')`.  For maximally entangled `Φ_AB` this is the
statement that the fidelity of eqs. (8) and (10) factorizes over tensor products, and it is
the purification-side input to Proposition 2 (eq. (29)) of `1502.07973v1`. -/
public theorem uhlmannFid_pairVec {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x x' : ι → ℂ) (y y' : κ → ℂ) :
    uhlmannFid (pairVec x y) (pairVec x' y') = uhlmannFid x x' * uhlmannFid y y' := by
  simp only [uhlmannFid, overlap_pairVec, cAbs2_mul]

/-! ## 2. Trace algebra of tensor products (the objective of eq. (28)) -/

/-- The Kronecker product of square complex matrices. -/
public def kron {ι κ : Type*} (M : Matrix ι ι ℂ) (N : Matrix κ κ ℂ) : Matrix (ι × κ) (ι × κ) ℂ :=
  fun i j => M i.1 j.1 * N i.2 j.2

/-- The trace of a tensor product is the product of the traces,
`tr (M ⊗ N) = tr M · tr N`.  This is the identity that makes the Alberti-form objective
`tr (ρ_AB R_AB⁻¹) · tr (σ_AD Q_AD)` of eq. (28) multiplicative for product states. -/
public theorem kron_trace {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι ι ℂ) (N : Matrix κ κ ℂ) : (kron M N).trace = M.trace * N.trace := by
  simp only [Matrix.trace, Matrix.diag, kron]
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]

/-- The Kronecker product is multiplicative, `(M ⊗ N) (M' ⊗ N') = (M M') ⊗ (N N')`.  This
is the operator identity behind the feasibility computation `(1 ⊗ Q)(1 ⊗ Q') ≥ (R ⊗ 1)(R' ⊗ 1)`
of eq. (31) in `1502.07973v1`. -/
public theorem kron_mul {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M M' : Matrix ι ι ℂ) (N N' : Matrix κ κ ℂ) :
    kron M N * kron M' N' = kron (M * M') (N * N') := by
  ext i j
  simp only [kron, Matrix.mul_apply]
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

/-- The Alberti-form objective `tr (ρ R⁻¹) · tr (σ Q⁻¹)` of eq. (28) factorizes over tensor
products: `tr ((ρ ⊗ σ)(R ⊗ Q)) = tr (ρ R) · tr (σ Q)`.  Combined with `kron_mul` this is the
matrix-level statement that the dual objective of eq. (11) is multiplicative. -/
public theorem matDualObj_tensor {ι κ : Type*} [Fintype ι] [Fintype κ]
    (ρ Rinv : Matrix ι ι ℂ) (σ Qinv : Matrix κ κ ℂ) :
    (kron ρ σ * kron Rinv Qinv).trace = (ρ * Rinv).trace * (σ * Qinv).trace := by
  rw [kron_mul, kron_trace]

/-! ## 3. Scalar convex analysis of eqs. (26)--(28) -/

/-- The arithmetic--geometric mean inequality of eq. (27) of `1502.07973v1`:
`√(a b) ≤ (a + b) / 2` for nonnegative `a`, `b`.  This is the step that replaces the sum of
the two trace terms in eq. (26) by `2 √(tr (ρ R⁻¹) · tr (σ Q))`. -/
public theorem sqrt_mul_le_half_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a * b) ≤ (a + b) / 2 := by
  have h : a * b ≤ ((a + b) / 2) ^ 2 := by nlinarith [sq_nonneg (a - b)]
  calc Real.sqrt (a * b) ≤ Real.sqrt (((a + b) / 2) ^ 2) := Real.sqrt_le_sqrt h
    _ = (a + b) / 2 := Real.sqrt_sq (by linarith)

/-- The rescaling used between eq. (26) and eq. (28) of `1502.07973v1`: for positive trace
values `c` and `d` there is a scale `λ > 0` for which the two trace terms `λ c` and `d / λ`
coincide, and their sum is `2 √(c d)`.  This justifies restricting the minimization of
eq. (28) to rescaled pairs of operators, as done in the proof of Lemma 1. -/
public theorem exists_scale_eq {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    ∃ lam : ℝ, 0 < lam ∧ lam * c + d / lam = 2 * Real.sqrt (c * d) := by
  have hcd : 0 ≤ c * d := le_of_lt (mul_pos hc hd)
  have hx : 0 < Real.sqrt (c * d) := Real.sqrt_pos.2 (mul_pos hc hd)
  refine ⟨Real.sqrt (c * d) / c, div_pos hx hc, ?_⟩
  have h1 : Real.sqrt (c * d) / c * c = Real.sqrt (c * d) :=
    div_mul_cancel₀ (Real.sqrt (c * d)) (ne_of_gt hc)
  have h2 : d / (Real.sqrt (c * d) / c) = Real.sqrt (c * d) := by
    rw [div_div_eq_mul_div]
    rw [show d * c = Real.sqrt (c * d) ^ 2 from by rw [Real.sq_sqrt hcd]; ring]
    rw [div_eq_iff (ne_of_gt hx)]
    ring
  rw [h1, h2]
  ring

/-! ## 4. The Alberti-form program of eqs. (11) and (28) -/

/-- Feasibility for the dual program of eqs. (11) and (28) in the commuting presentation:
`R_AB > 0`, `Q_AD > 0`, and the operator inequality `1_B ⊗ Q_AD ≥ R_AB ⊗ 1_D` holding
entrywise as `R a b ≤ Q a d` for all `a`, `b`, `d`. -/
public def Feas {A B D : Type*} (r : A × B → ℝ) (q : A × D → ℝ) : Prop :=
  (∀ i, 0 < r i) ∧ (∀ j, 0 < q j) ∧ ∀ (a : A) (b : B) (d : D), r (a, b) ≤ q (a, d)

/-- The pointwise tensor product of functions on `A × B` and `A' × B'`.  Applied to the
states it is `ρ_AB ⊗ τ_A'B'`, applied to the dual variables it is `R_AB ⊗ R_A'B'`, and
similarly for `Q_AD`. -/
public def funTensor {A B A' B' : Type*} (f : A × B → ℝ) (f' : A' × B' → ℝ) :
    (A × A') × (B × B') → ℝ :=
  fun i => f (i.1.1, i.2.1) * f' (i.1.2, i.2.2)

/-- The objective `tr (ρ_AB R_AB⁻¹) · tr (σ_AC Q_AD)` of the Alberti-form dual program,
eq. (28) of `1502.07973v1`, in the commuting presentation. -/
public noncomputable def dualVal {A B D : Type*} [Fintype A] [Fintype B] [Fintype D]
    (ρ : A × B → ℝ) (σ : A × D → ℝ) (r : A × B → ℝ) (q : A × D → ℝ) : ℝ :=
  (∑ i, ρ i / r i) * (∑ j, σ j * q j)

/-- Equation (31) of `1502.07973v1`: the tensor product of two feasible pairs is feasible
for the tensor-product program.  If `1_B ⊗ Q_AD ≥ R_AB ⊗ 1_D` and
`1_B' ⊗ Q_A'D' ≥ R_A'B' ⊗ 1_D'`, then `1_BB' ⊗ Q_AD ⊗ Q_A'D' ≥ R_AB ⊗ R_A'B' ⊗ 1_DD'`, which
in the commuting presentation is the entrywise inequality
`R a b · R' a' b' ≤ Q a d · Q' a' d'`. -/
public theorem feas_tensor {A B D A' B' D' : Type*}
    [Fintype A] [Fintype B] [Fintype D] [Fintype A'] [Fintype B'] [Fintype D']
    {r : A × B → ℝ} {q : A × D → ℝ} {r' : A' × B' → ℝ} {q' : A' × D' → ℝ}
    (h : Feas r q) (h' : Feas r' q') :
    Feas (funTensor r r') (funTensor q q') := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨⟨a, a'⟩, ⟨b, b'⟩⟩
    exact mul_pos (h.1 (a, b)) (h'.1 (a', b'))
  · rintro ⟨⟨a, a'⟩, ⟨d, d'⟩⟩
    exact mul_pos (h.2.1 (a, d)) (h'.2.1 (a', d'))
  · rintro ⟨a, a'⟩ ⟨b, b'⟩ ⟨d, d'⟩
    exact mul_le_mul (h.2.2 a b d) (h'.2.2 a' b' d') (le_of_lt (h'.1 (a', b')))
      (le_of_lt (h.2.1 (a, d)))

/-- Auxiliary reindexing for eq. (32) of `1502.07973v1`: swapping the two inner sums. -/
public theorem sum_four_swap {A B A' B' : Type*}
    [Fintype A] [Fintype B] [Fintype A'] [Fintype B'] (f : A → A' → B → B' → ℝ) :
    (∑ a, ∑ a', ∑ b, ∑ b', f a a' b b') = ∑ a, ∑ b, ∑ a', ∑ b', f a a' b b' := by
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]

/-- Auxiliary factorization for eq. (32) of `1502.07973v1`: a fourfold sum whose summand is
a product of an `(a, b)`-term and an `(a', b')`-term factors into a product of twofold sums. -/
public theorem sum_four_factor {A B A' B' : Type*}
    [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
    (F : A → B → ℝ) (G : A' → B' → ℝ) :
    (∑ a, ∑ a', ∑ b, ∑ b', F a b * G a' b')
      = (∑ a, ∑ b, F a b) * (∑ a', ∑ b', G a' b') := by
  rw [sum_four_swap]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [Finset.mul_sum]

/-- The `tr (ρ R⁻¹)`-factor of the objective (28) of `1502.07973v1` factorizes over tensor
products, i.e. `tr ((ρ ⊗ ρ')(R ⊗ R')⁻¹) = tr (ρ R⁻¹) · tr (ρ' R'⁻¹)` in the commuting
presentation. -/
public theorem sum_div_funTensor {A B A' B' : Type*}
    [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
    (ρ r : A × B → ℝ) (ρ' r' : A' × B' → ℝ) :
    (∑ i : (A × A') × (B × B'),
        (ρ (i.1.1, i.2.1) * ρ' (i.1.2, i.2.2)) / (r (i.1.1, i.2.1) * r' (i.1.2, i.2.2)))
      = (∑ i : A × B, ρ i / r i) * (∑ i : A' × B', ρ' i / r' i) := by
  have h : ∀ (a : A) (a' : A') (b : B) (b' : B'),
      (ρ (a, b) * ρ' (a', b')) / (r (a, b) * r' (a', b'))
        = (ρ (a, b) / r (a, b)) * (ρ' (a', b') / r' (a', b')) := by
    intro a a' b b'
    rw [div_mul_div_comm]
  simp only [Fintype.sum_prod_type, h]
  exact sum_four_factor (fun a b => ρ (a, b) / r (a, b))
    (fun a' b' => ρ' (a', b') / r' (a', b'))

/-- The `tr (σ Q)`-factor of the objective (28) of `1502.07973v1` factorizes over tensor
products, i.e. `tr ((σ ⊗ σ')(Q ⊗ Q')) = tr (σ Q) · tr (σ' Q')` in the commuting
presentation. -/
public theorem sum_mul_funTensor {A D A' D' : Type*}
    [Fintype A] [Fintype D] [Fintype A'] [Fintype D']
    (σ q : A × D → ℝ) (σ' q' : A' × D' → ℝ) :
    (∑ j : (A × A') × (D × D'),
        (σ (j.1.1, j.2.1) * σ' (j.1.2, j.2.2)) * (q (j.1.1, j.2.1) * q' (j.1.2, j.2.2)))
      = (∑ j : A × D, σ j * q j) * (∑ j : A' × D', σ' j * q' j) := by
  have h : ∀ (a : A) (a' : A') (d : D) (d' : D'),
      (σ (a, d) * σ' (a', d')) * (q (a, d) * q' (a', d'))
        = (σ (a, d) * q (a, d)) * (σ' (a', d') * q' (a', d')) := by
    intro a a' d d'
    ring
  simp only [Fintype.sum_prod_type, h]
  exact sum_four_factor (fun a d => σ (a, d) * q (a, d))
    (fun a' d' => σ' (a', d') * q' (a', d'))

/-- Equation (32) of `1502.07973v1`: the dual objective of eq. (28) factorizes over tensor
products,
`tr ((ρ ⊗ ρ')(R ⊗ R')⁻¹) · tr ((σ ⊗ σ')(Q ⊗ Q')) = [tr (ρ R⁻¹) tr (σ Q)] · [tr (ρ' R'⁻¹) tr (σ' Q')]`.
This is the algebraic identity that converts the feasible tensor pair of eq. (31) into the
multiplicative upper bound of eq. (33). -/
public theorem dualVal_tensor {A B D A' B' D' : Type*}
    [Fintype A] [Fintype B] [Fintype D] [Fintype A'] [Fintype B'] [Fintype D']
    (ρ : A × B → ℝ) (σ : A × D → ℝ) (ρ' : A' × B' → ℝ) (σ' : A' × D' → ℝ)
    (r : A × B → ℝ) (q : A × D → ℝ) (r' : A' × B' → ℝ) (q' : A' × D' → ℝ) :
    dualVal (funTensor ρ ρ') (funTensor σ σ') (funTensor r r') (funTensor q q')
      = dualVal ρ σ r q * dualVal ρ' σ' r' q' := by
  simp only [dualVal, funTensor]
  rw [sum_div_funTensor, sum_mul_funTensor]
  ring

/-- The fidelity of recovery in the Alberti form of eq. (28) of `1502.07973v1`: the infimum
of the dual objective `tr (ρ_AB R_AB⁻¹) · tr (σ_AC Q_AD)` over all feasible pairs of
eq. (11). -/
public noncomputable def recFid {A B D : Type*} [Fintype A] [Fintype B] [Fintype D]
    (ρ : A × B → ℝ) (σ : A × D → ℝ) : ℝ :=
  sInf {v : ℝ | ∃ r : A × B → ℝ, ∃ q : A × D → ℝ, Feas r q ∧ dualVal ρ σ r q = v}

/-- The value set of eq. (28) is bounded below by `0` as soon as both states are
nonnegative.  This is the boundedness needed for the infimum in eq. (28) to be well
behaved. -/
public theorem bddBelow_valueSet {A B D : Type*} [Fintype A] [Fintype B] [Fintype D]
    {ρ : A × B → ℝ} {σ : A × D → ℝ} (hρ : ∀ i, 0 ≤ ρ i) (hσ : ∀ j, 0 ≤ σ j) :
    BddBelow {v : ℝ | ∃ r : A × B → ℝ, ∃ q : A × D → ℝ, Feas r q ∧ dualVal ρ σ r q = v} := by
  refine ⟨0, ?_⟩
  rintro v ⟨r, q, hf, rfl⟩
  exact mul_nonneg (Finset.sum_nonneg fun i _ => div_nonneg (hρ i) (le_of_lt (hf.1 i)))
    (Finset.sum_nonneg fun j _ => mul_nonneg (hσ j) (le_of_lt (hf.2.1 j)))

/-- The value set of eq. (28) is nonempty: the constant pair `R = Q = 1` is feasible. -/
public theorem nonempty_valueSet {A B D : Type*} [Fintype A] [Fintype B] [Fintype D]
    (ρ : A × B → ℝ) (σ : A × D → ℝ) :
    {v : ℝ | ∃ r : A × B → ℝ, ∃ q : A × D → ℝ, Feas r q ∧ dualVal ρ σ r q = v}.Nonempty :=
  ⟨dualVal ρ σ (fun _ => 1) (fun _ => 1),
    ⟨fun _ => 1, fun _ => 1, ⟨fun _ => one_pos, fun _ => one_pos, fun _ _ _ => le_rfl⟩, rfl⟩⟩

/-- Any feasible pair gives an upper bound for the infimum of eq. (28): this is the
elementary half of the duality statement of Lemma 1 of `1502.07973v1`. -/
public theorem recFid_le_dualVal {A B D : Type*} [Fintype A] [Fintype B] [Fintype D]
    {ρ : A × B → ℝ} {σ : A × D → ℝ} (hρ : ∀ i, 0 ≤ ρ i) (hσ : ∀ j, 0 ≤ σ j)
    {r : A × B → ℝ} {q : A × D → ℝ} (hf : Feas r q) :
    recFid ρ σ ≤ dualVal ρ σ r q :=
  csInf_le (bddBelow_valueSet hρ hσ) ⟨r, q, hf, rfl⟩

/-- A value `F` is optimal for the dual program of eq. (28) of `1502.07973v1` if it is
attained by a feasible pair and is a lower bound for all feasible dual values. -/
public def IsOpt {A B D : Type*} [Fintype A] [Fintype B] [Fintype D]
    (ρ : A × B → ℝ) (σ : A × D → ℝ) (F : ℝ) : Prop :=
  (∀ r q, Feas r q → F ≤ dualVal ρ σ r q) ∧
    ∃ r q, Feas r q ∧ dualVal ρ σ r q = F

/-- If `F` is an attained minimum of the dual program, then it computes the infimum of
eq. (28) of `1502.07973v1`. -/
public theorem recFid_eq_of_isOpt {A B D : Type*} [Fintype A] [Fintype B] [Fintype D]
    {ρ : A × B → ℝ} {σ : A × D → ℝ} {F : ℝ}
    (hρ : ∀ i, 0 ≤ ρ i) (hσ : ∀ j, 0 ≤ σ j) (h : IsOpt ρ σ F) :
    recFid ρ σ = F := by
  obtain ⟨hlb, r, q, hf, he⟩ := h
  refine le_antisymm ?_ ?_
  · rw [← he]
    exact recFid_le_dualVal hρ hσ hf
  · exact le_csInf (nonempty_valueSet ρ σ) fun v hv => by
      obtain ⟨r', q', hf', rfl⟩ := hv
      exact hlb r' q' hf'

/-- Equations (32) and (33) of `1502.07973v1`: the fidelity of recovery is submultiplicative
under tensor products in the dual formulation.  Given optimal dual pairs for `ρ_AB ‖ σ_AC`
and `τ_A'B' ‖ ω_A'C'`, the tensored pair is feasible by eq. (31), its objective is the
product of the objectives by eq. (32), and hence the infimum of eq. (28) for the product
problem is at most the product of the two infima. -/
public theorem recFid_tensor_le_mul {A B D A' B' D' : Type*}
    [Fintype A] [Fintype B] [Fintype D] [Fintype A'] [Fintype B'] [Fintype D']
    {ρ : A × B → ℝ} {σ : A × D → ℝ} {ρ' : A' × B' → ℝ} {σ' : A' × D' → ℝ}
    (hρ : ∀ i, 0 ≤ ρ i) (hσ : ∀ j, 0 ≤ σ j) (hρ' : ∀ i, 0 ≤ ρ' i) (hσ' : ∀ j, 0 ≤ σ' j)
    {F₁ F₂ : ℝ} (h₁ : IsOpt ρ σ F₁) (h₂ : IsOpt ρ' σ' F₂) :
    recFid (funTensor ρ ρ') (funTensor σ σ') ≤ F₁ * F₂ := by
  obtain ⟨-, r₁, q₁, hf₁, he₁⟩ := h₁
  obtain ⟨-, r₂, q₂, hf₂, he₂⟩ := h₂
  have hfeas : Feas (funTensor r₁ r₂) (funTensor q₁ q₂) := feas_tensor hf₁ hf₂
  have hnn₁ : ∀ i, 0 ≤ funTensor ρ ρ' i :=
    fun i => mul_nonneg (hρ (i.1.1, i.2.1)) (hρ' (i.1.2, i.2.2))
  have hnn₂ : ∀ j, 0 ≤ funTensor σ σ' j :=
    fun j => mul_nonneg (hσ (j.1.1, j.2.1)) (hσ' (j.1.2, j.2.2))
  calc recFid (funTensor ρ ρ') (funTensor σ σ')
      ≤ dualVal (funTensor ρ ρ') (funTensor σ σ') (funTensor r₁ r₂) (funTensor q₁ q₂) :=
        recFid_le_dualVal hnn₁ hnn₂ hfeas
    _ = dualVal ρ σ r₁ q₁ * dualVal ρ' σ' r₂ q₂ :=
        dualVal_tensor ρ σ ρ' σ' r₁ q₁ r₂ q₂
    _ = F₁ * F₂ := by rw [he₁, he₂]

/-! ## 5. Product recovery maps and multiplicativity (eqs. (29) and (30)) -/

/-- The classical fidelity `F(ρ, γ) = (∑ᵢ √(ρᵢ γᵢ))²`, the commuting presentation of
Uhlmann's fidelity `(tr √(√ρ σ √ρ))²` of eq. (4) of `1502.07973v1`.  It is the quantity
reconstructed by a recovery map in the definition (6). -/
public noncomputable def clFid {ι : Type*} [Fintype ι] (ρ γ : ι → ℝ) : ℝ :=
  (∑ i, Real.sqrt (ρ i * γ i)) ^ 2

/-- The fidelity of eq. (4) is multiplicative for product states and product
reconstructions, `F(ρ ⊗ ρ', γ ⊗ γ') = F(ρ, γ) · F(ρ', γ')`.  This is the substantive input
to eq. (30) of `1502.07973v1`, where restricting the supremum of eq. (6) to recovery maps of
product structure yields `F_rec(ρ ⊗ τ ‖ σ ⊗ ω) ≥ F_rec(ρ ‖ σ) · F_rec(τ ‖ ω)`. -/
public theorem clFid_tensor {A B A' B' : Type*}
    [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
    (ρ γ : A × B → ℝ) (ρ' γ' : A' × B' → ℝ)
    (hρ : ∀ i, 0 ≤ ρ i) (hγ : ∀ i, 0 ≤ γ i) (hρ' : ∀ i, 0 ≤ ρ' i) (_hγ' : ∀ i, 0 ≤ γ' i) :
    clFid (funTensor ρ ρ') (funTensor γ γ') = clFid ρ γ * clFid ρ' γ' := by
  have h : ∀ (a : A) (a' : A') (b : B) (b' : B'),
      Real.sqrt ((ρ (a, b) * ρ' (a', b')) * (γ (a, b) * γ' (a', b')))
        = Real.sqrt (ρ (a, b) * γ (a, b)) * Real.sqrt (ρ' (a', b') * γ' (a', b')) := by
    intro a a' b b'
    calc Real.sqrt ((ρ (a, b) * ρ' (a', b')) * (γ (a, b) * γ' (a', b')))
        = Real.sqrt (ρ (a, b) * ρ' (a', b')) * Real.sqrt (γ (a, b) * γ' (a', b')) :=
          Real.sqrt_mul (mul_nonneg (hρ (a, b)) (hρ' (a', b'))) _
      _ = (Real.sqrt (ρ (a, b)) * Real.sqrt (ρ' (a', b'))) *
            (Real.sqrt (γ (a, b)) * Real.sqrt (γ' (a', b'))) := by
          rw [Real.sqrt_mul (hρ (a, b)), Real.sqrt_mul (hγ (a, b))]
      _ = Real.sqrt (ρ (a, b) * γ (a, b)) * Real.sqrt (ρ' (a', b') * γ' (a', b')) := by
          rw [Real.sqrt_mul (hρ (a, b)), Real.sqrt_mul (hρ' (a', b'))]
          ring
  have hsum : (∑ i : (A × A') × (B × B'),
        Real.sqrt ((ρ (i.1.1, i.2.1) * ρ' (i.1.2, i.2.2)) *
          (γ (i.1.1, i.2.1) * γ' (i.1.2, i.2.2))))
      = (∑ a, ∑ b, Real.sqrt (ρ (a, b) * γ (a, b))) *
          (∑ a', ∑ b', Real.sqrt (ρ' (a', b') * γ' (a', b'))) := by
    simp only [Fintype.sum_prod_type, h]
    exact sum_four_factor (fun a b => Real.sqrt (ρ (a, b) * γ (a, b)))
      (fun a' b' => Real.sqrt (ρ' (a', b') * γ' (a', b')))
  simp only [clFid, funTensor]
  rw [hsum]
  rw [Fintype.sum_prod_type (f := fun i : A × B => Real.sqrt (ρ i * γ i)),
    Fintype.sum_prod_type (f := fun i : A' × B' => Real.sqrt (ρ' i * γ' i))]
  ring

/-- Equation (29), Proposition 2 of `1502.07973v1`: the fidelity of recovery is
multiplicative for product states,
`F(AA'; BB' | CC')_{ρ ⊗ τ} = F(A; B|C)_ρ · F(A'; B'|C')_τ`.
The upper bound is the dual estimate of eqs. (32) and (33), formalized as
`recFid_tensor_le_mul`; the hypothesis `h30` is the supermultiplicativity of eq. (30), which
the paper obtains by restricting the supremum of eq. (4) to recovery maps of product
structure (see `clFid_tensor`). -/
public theorem recFid_mul {A B D A' B' D' : Type*}
    [Fintype A] [Fintype B] [Fintype D] [Fintype A'] [Fintype B'] [Fintype D']
    {ρ : A × B → ℝ} {σ : A × D → ℝ} {ρ' : A' × B' → ℝ} {σ' : A' × D' → ℝ}
    (hρ : ∀ i, 0 ≤ ρ i) (hσ : ∀ j, 0 ≤ σ j) (hρ' : ∀ i, 0 ≤ ρ' i) (hσ' : ∀ j, 0 ≤ σ' j)
    {F₁ F₂ : ℝ} (h₁ : IsOpt ρ σ F₁) (h₂ : IsOpt ρ' σ' F₂)
    (h30 : F₁ * F₂ ≤ recFid (funTensor ρ ρ') (funTensor σ σ')) :
    recFid (funTensor ρ ρ') (funTensor σ σ') = F₁ * F₂ :=
  le_antisymm (recFid_tensor_le_mul hρ hσ hρ' hσ' h₁ h₂) h30

/-! ## 6. General non-commuting SDP adjoint, Schur equivalence, weak duality, and Kronecker feasibility (Lemma 1 & Eq. (31)) -/

open scoped ComplexOrder Matrix

/-- Partial trace over system `D` of a tripartite operator `τ_{ABD}` acting on `A × B × D`,
yielding the marginal operator `tr_D[τ_{ABD}]` on `A × B` (eq. (21) of `1502.07973v1`). -/
public def pTraceD {A B D : Type*} [Fintype D]
    (τ : Matrix (A × B × D) (A × B × D) ℂ) : Matrix (A × B) (A × B) ℂ :=
  fun ab ab' => ∑ d : D, τ (ab.1, ab.2, d) (ab'.1, ab'.2, d)

/-- Partial trace over system `B` of a tripartite operator `τ_{ABD}` acting on `A × B × D`,
yielding the marginal operator `tr_B[τ_{ABD}]` on `A × D` (eq. (21) of `1502.07973v1`). -/
public def pTraceB {A B D : Type*} [Fintype B]
    (τ : Matrix (A × B × D) (A × B × D) ℂ) : Matrix (A × D) (A × D) ℂ :=
  fun ad ad' => ∑ b : B, τ (ad.1, b, ad.2) (ad'.1, b, ad'.2)

/-- Operator embedding `R_{AB} ⊗ 1_D` on `A × B × D` (eqs. (11), (23), (26), (31) of
`1502.07973v1`). -/
public def liftAB {A B D : Type*} [DecidableEq D]
    (R : Matrix (A × B) (A × B) ℂ) : Matrix (A × B × D) (A × B × D) ℂ :=
  fun x y => if x.2.2 = y.2.2 then R (x.1, x.2.1) (y.1, y.2.1) else 0

/-- Operator embedding `1_B ⊗ Q_{AD}` on `A × B × D` (eqs. (11), (23), (26), (31) of
`1502.07973v1`). -/
public def liftAD {A B D : Type*} [DecidableEq B]
    (Q : Matrix (A × D) (A × D) ℂ) : Matrix (A × B × D) (A × B × D) ℂ :=
  fun x y => if x.2.1 = y.2.1 then Q (x.1, x.2.2) (y.1, y.2.2) else 0

/-- Hilbert–Schmidt adjoint identity for `tr_D` and `· ⊗ 1_D`:
`tr[(R_{AB} ⊗ 1_D) τ_{ABD}] = tr[R_{AB} tr_D(τ_{ABD})]`. -/
public theorem trace_liftAB_mul {A B D : Type*} [Fintype A] [Fintype B] [Fintype D] [DecidableEq D]
    (R : Matrix (A × B) (A × B) ℂ) (τ : Matrix (A × B × D) (A × B × D) ℂ) :
    (liftAB R * τ).trace = (R * pTraceD τ).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, liftAB, pTraceD]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  calc
    ∑ a : A, ∑ bd : B × D, ∑ x : A × B × D,
        (if bd.2 = x.2.2 then R (a, bd.1) (x.1, x.2.1) else 0) * τ x (a, bd.1, bd.2)
      = ∑ a : A, ∑ b : B, ∑ d : D, ∑ a' : A, ∑ b' : B, ∑ d' : D,
          (if d = d' then R (a, b) (a', b') else 0) * τ (a', b', d') (a, b, d) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => ?_
          simp only [Fintype.sum_prod_type]
    _ = ∑ a : A, ∑ b : B, ∑ d : D, ∑ a' : A, ∑ b' : B,
          R (a, b) (a', b') * τ (a', b', d) (a, b, d) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
            Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun a' _ =>
            Finset.sum_congr rfl fun b' _ => ?_
          simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    _ = ∑ a : A, ∑ b : B, ∑ x : A × B, R (a, b) x * ∑ d : D, τ (x.1, x.2, d) (a, b, d) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          simp only [Fintype.sum_prod_type, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a' _ => ?_
          rw [Finset.sum_comm]

/-- Hilbert–Schmidt adjoint identity for `tr_B` and `1_B ⊗ ·`:
`tr[(1_B ⊗ Q_{AD}) τ_{ABD}] = tr[Q_{AD} tr_B(τ_{ABD})]`. -/
public theorem trace_liftAD_mul {A B D : Type*} [Fintype A] [Fintype B] [Fintype D] [DecidableEq B]
    (Q : Matrix (A × D) (A × D) ℂ) (τ : Matrix (A × B × D) (A × B × D) ℂ) :
    (liftAD Q * τ).trace = (Q * pTraceB τ).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, liftAD, pTraceB]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  calc
    ∑ a : A, ∑ bd : B × D, ∑ x : A × B × D,
        (if bd.1 = x.2.1 then Q (a, bd.2) (x.1, x.2.2) else 0) * τ x (a, bd.1, bd.2)
      = ∑ a : A, ∑ b : B, ∑ d : D, ∑ a' : A, ∑ b' : B, ∑ d' : D,
          (if b = b' then Q (a, d) (a', d') else 0) * τ (a', b', d') (a, b, d) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => ?_
          simp only [Fintype.sum_prod_type]
    _ = ∑ a : A, ∑ d : D, ∑ b : B, ∑ a' : A, ∑ d' : D,
          Q (a, d) (a', d') * τ (a', b, d') (a, b, d) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun b _ =>
            Finset.sum_congr rfl fun a' _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d' _ => ?_
          simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    _ = ∑ a : A, ∑ d : D, ∑ x : A × D, Q (a, d) x * ∑ b : B, τ (x.1, b, x.2) (a, b, d) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
          simp only [Fintype.sum_prod_type, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a' _ => ?_
          rw [Finset.sum_comm]

/-- Repaired Eq. (23) of `1502.07973v1`: the exact Hilbert–Schmidt adjoint `Φ†(Y)` of the SDP
constraint map `Φ(X)` in Eq. (21). For any dual triple `(L, R, Q)`, primal variables
`(X₁₁, X₂₂, τ)`, and operator `S` (representing `1_B ⊗ √σ_{AD}`),
`⟨Y, Φ(X)⟩ = ⟨Φ†(Y), X⟩`, where the third diagonal block of `Φ†(Y)` is
`1_B ⊗ Q_{AD} - S (R_{AB} ⊗ 1_D) S`. -/
public theorem sdp_adjoint_identity_eq23 {A B D : Type*}
    [Fintype A] [Fintype B] [Fintype D] [DecidableEq B] [DecidableEq D]
    (L R X11 X22 : Matrix (A × B) (A × B) ℂ)
    (Q : Matrix (A × D) (A × D) ℂ)
    (S τ : Matrix (A × B × D) (A × B × D) ℂ) :
    (L * X11).trace + (R * (X22 - pTraceD (S * τ * S))).trace + (Q * pTraceB τ).trace =
      (L * X11).trace + (R * X22).trace + ((liftAD Q - S * liftAB R * S) * τ).trace := by
  have h1 : (R * pTraceD (S * τ * S)).trace = (S * liftAB R * S * τ).trace := by
    rw [← trace_liftAB_mul R (S * τ * S)]
    calc
      (liftAB R * (S * τ * S)).trace = ((liftAB R * S) * (τ * S)).trace := by
        simp only [Matrix.mul_assoc]
      _ = ((τ * S) * (liftAB R * S)).trace := Matrix.trace_mul_comm _ _
      _ = (τ * (S * liftAB R * S)).trace := by simp only [Matrix.mul_assoc]
      _ = (S * liftAB R * S * τ).trace := Matrix.trace_mul_comm _ _
  have h2 : (Q * pTraceB τ).trace = (liftAD Q * τ).trace := (trace_liftAD_mul Q τ).symm
  rw [Matrix.mul_sub, Matrix.trace_sub, h1, h2, Matrix.sub_mul, Matrix.trace_sub]
  ring

/-- The Hilbert–Schmidt inner product `tr(A B)` of two complex positive semidefinite matrices
is real and nonnegative. -/
public theorem posSemidef_trace_mul_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re ∧ (A * B).trace.im = 0 := by
  set U : Matrix n n ℂ := hA.1.eigenvectorUnitary.1
  set D : Matrix n n ℂ := Matrix.diagonal (RCLike.ofReal ∘ hA.1.eigenvalues)
  have hA' : A = U * D * Uᴴ := by
    simpa [U, D, Matrix.star_eq_conjTranspose] using hA.1.spectral_theorem
  have htr : (A * B).trace = ∑ i : n, (hA.1.eigenvalues i : ℂ) * (Uᴴ * B * U) i i := by
    calc
      (A * B).trace = (U * D * Uᴴ * B).trace := by rw [hA']
      _ = (U * (D * Uᴴ * B)).trace := by simp only [Matrix.mul_assoc]
      _ = ((D * Uᴴ * B) * U).trace := Matrix.trace_mul_comm _ _
      _ = (D * (Uᴴ * B * U)).trace := by simp only [Matrix.mul_assoc]
      _ = ∑ i : n, (hA.1.eigenvalues i : ℂ) * (Uᴴ * B * U) i i := by
        simp [Matrix.trace, Matrix.diag, D, Matrix.diagonal_mul]
  have hUBU : (Uᴴ * B * U).PosSemidef := hB.conjTranspose_mul_mul_same U
  have hdiag : ∀ i : n, 0 ≤ ((Uᴴ * B * U) i i).re ∧ ((Uᴴ * B * U) i i).im = 0 := by
    intro i
    have h0 := hUBU.dotProduct_mulVec_nonneg (Pi.single i 1)
    have hval : star (Pi.single i (1 : ℂ)) ⬝ᵥ (Uᴴ * B * U) *ᵥ Pi.single i 1 =
        (Uᴴ * B * U) i i := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [hval] at h0
    exact ⟨(Complex.nonneg_iff.mp h0).1, (Complex.nonneg_iff.mp h0).2.symm⟩
  rw [htr]
  constructor
  · rw [Complex.re_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonneg (hA.eigenvalues_nonneg i) (hdiag i).1
  · rw [Complex.im_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      (hdiag i).2, mul_zero]

/-- Exact quadratic-form expansion for the `2 × 2` Schur block `[[L, -c I], [-c I, R]]`
appearing in Eq. (25) of `1502.07973v1`. -/
public theorem fromBlocks_neg_smul_quadForm {n : Type*} [Fintype n] [DecidableEq n]
    (L R : Matrix n n ℂ) (c : ℝ) (u v : n → ℂ) :
    star (Sum.elim u v) ⬝ᵥ
        (Matrix.fromBlocks L (-(c : ℂ) • (1 : Matrix n n ℂ))
          (-(c : ℂ) • (1 : Matrix n n ℂ)) R *ᵥ Sum.elim u v) =
      star u ⬝ᵥ (L *ᵥ u) - (c : ℂ) * (star u ⬝ᵥ v) - (c : ℂ) * (star v ⬝ᵥ u) +
        star v ⬝ᵥ (R *ᵥ v) := by
  have h1 : Matrix.fromBlocks L (-(c : ℂ) • (1 : Matrix n n ℂ))
      (-(c : ℂ) • (1 : Matrix n n ℂ)) R *ᵥ Sum.elim u v =
      Sum.elim (L *ᵥ u + (-(c : ℂ) • (1 : Matrix n n ℂ)) *ᵥ v)
        ((-(c : ℂ) • (1 : Matrix n n ℂ)) *ᵥ u + R *ᵥ v) := by
    ext x
    cases x <;> simp [Matrix.fromBlocks, Matrix.mulVec, dotProduct]
  rw [h1]
  have hstar : star (Sum.elim u v) = Sum.elim (star u) (star v) := by
    funext x; cases x <;> rfl
  rw [hstar]
  have helim : ∀ a b c d : n → ℂ, Sum.elim a b ⬝ᵥ Sum.elim c d = a ⬝ᵥ c + b ⬝ᵥ d := by
    intro a b c d; simp [dotProduct, Fintype.sum_sum_type]
  rw [helim, dotProduct_add, dotProduct_add]
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, neg_mul]
  ring

/-- Repaired Eq. (25) of `1502.07973v1` (domain necessity): if the `2 × 2` block matrix
`[[L, -c I], [-c I, R]]` (`c ≠ 0`) is positive semidefinite, then BOTH `L` and `R` must be
strictly positive definite (`L > 0` and `R > 0`), not merely positive semidefinite. -/
public theorem schurBlock_posSemidef_imp_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {L R : Matrix n n ℂ} {c : ℝ} (hc : c ≠ 0)
    (hB : (Matrix.fromBlocks L (-(c : ℂ) • (1 : Matrix n n ℂ))
      (-(c : ℂ) • (1 : Matrix n n ℂ)) R).PosSemidef) :
    L.PosDef ∧ R.PosDef := by
  have hHerm : L.IsHermitian ∧ R.IsHermitian := by
    have hH := hB.1
    constructor
    · ext i j
      have := congr_fun (congr_fun hH (Sum.inl i)) (Sum.inl j)
      simpa [Matrix.conjTranspose_apply] using this
    · ext i j
      have := congr_fun (congr_fun hH (Sum.inr i)) (Sum.inr j)
      simpa [Matrix.conjTranspose_apply] using this
  have hquad : ∀ u v : n → ℂ,
      0 ≤ star u ⬝ᵥ (L *ᵥ u) - (c : ℂ) * (star u ⬝ᵥ v) - (c : ℂ) * (star v ⬝ᵥ u) +
        star v ⬝ᵥ (R *ᵥ v) := by
    intro u v
    rw [← fromBlocks_neg_smul_quadForm L R c u v]
    exact hB.dotProduct_mulVec_nonneg (Sum.elim u v)
  have hLpsd : L.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hHerm.1, fun u => ?_⟩
    simpa using hquad u 0
  have hRpsd : R.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hHerm.2, fun v => ?_⟩
    simpa using hquad 0 v
  have hLpos : L.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hHerm.1, fun u hu => ?_⟩
    have hnn := hLpsd.dotProduct_mulVec_nonneg u
    have hre_nn : 0 ≤ (star u ⬝ᵥ (L *ᵥ u)).re := (Complex.nonneg_iff.mp hnn).1
    have him_eq : (star u ⬝ᵥ (L *ᵥ u)).im = 0 := (Complex.nonneg_iff.mp hnn).2.symm
    have hre_pos : 0 < (star u ⬝ᵥ (L *ᵥ u)).re := by
      by_contra hle
      push Not at hle
      have hre0 : (star u ⬝ᵥ (L *ᵥ u)).re = 0 := le_antisymm hle hre_nn
      have hLu0 : star u ⬝ᵥ (L *ᵥ u) = 0 := Complex.ext hre0 him_eq
      have hnorm_pos : 0 < (star u ⬝ᵥ u).re := by
        obtain ⟨k, hk⟩ : ∃ k, u k ≠ 0 := Function.ne_iff.mp hu
        have hsum : (star u ⬝ᵥ u).re = ∑ i : n, Complex.normSq (u i) := by
          simp only [dotProduct, Complex.re_sum, Pi.star_apply]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.ofReal_re]
        rw [hsum]
        exact Finset.sum_pos' (fun i _ => Complex.normSq_nonneg (u i))
          ⟨k, Finset.mem_univ k, Complex.normSq_pos.mpr hk⟩
      set a := (star u ⬝ᵥ (R *ᵥ u)).re
      have ha : 0 ≤ a := (Complex.nonneg_iff.mp (hRpsd.dotProduct_mulVec_nonneg u)).1
      set t : ℝ := c * (star u ⬝ᵥ u).re / (a + 1)
      have hval := hquad u ((t : ℂ) • u)
      have hval_re := (Complex.nonneg_iff.mp hval).1
      rw [hLu0, zero_sub] at hval_re
      have hdot_u : (star u ⬝ᵥ u).im = 0 := by
        simp only [dotProduct, Complex.im_sum, Pi.star_apply]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.ofReal_im]
      have hRu_im : (star u ⬝ᵥ (R *ᵥ u)).im = 0 :=
        (Complex.nonneg_iff.mp (hRpsd.dotProduct_mulVec_nonneg u)).2.symm
      have hsimp : (-((c : ℂ) * (star u ⬝ᵥ ((t : ℂ) • u))) -
          (c : ℂ) * (star ((t : ℂ) • u) ⬝ᵥ u) +
          star ((t : ℂ) • u) ⬝ᵥ (R *ᵥ ((t : ℂ) • u))).re =
          t ^ 2 * a - 2 * c * t * (star u ⬝ᵥ u).re := by
        have hst : star ((t : ℂ) • u) = (t : ℂ) • star u := by
          funext i; simp
        rw [hst, dotProduct_smul, smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul,
          smul_dotProduct]
        simp only [smul_eq_mul, Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, hdot_u, hRu_im, a]
        ring
      rw [hsimp] at hval_re
      have hden : 0 < a + 1 := by linarith
      have hneg : t ^ 2 * a - 2 * c * t * (star u ⬝ᵥ u).re < 0 := by
        have ht_eq : t * (a + 1) = c * (star u ⬝ᵥ u).re := div_mul_cancel₀ _ (ne_of_gt hden)
        have hct_pos : 0 < (c * (star u ⬝ᵥ u).re) ^ 2 :=
          sq_pos_of_ne_zero (mul_ne_zero hc (ne_of_gt hnorm_pos))
        have hstep : (t ^ 2 * a - 2 * c * t * (star u ⬝ᵥ u).re) * (a + 1) ^ 2 =
            -(c * (star u ⬝ᵥ u).re) ^ 2 * (a + 2) := by
          calc
            (t ^ 2 * a - 2 * c * t * (star u ⬝ᵥ u).re) * (a + 1) ^ 2
              = (t * (a + 1)) ^ 2 * a - 2 * (c * (star u ⬝ᵥ u).re) * (t * (a + 1)) * (a + 1) := by
                ring
            _ = (c * (star u ⬝ᵥ u).re) ^ 2 * a -
                2 * (c * (star u ⬝ᵥ u).re) * (c * (star u ⬝ᵥ u).re) * (a + 1) := by
                rw [ht_eq]
            _ = -(c * (star u ⬝ᵥ u).re) ^ 2 * (a + 2) := by ring
        have hsq_pos : 0 < (a + 1) ^ 2 := sq_pos_of_pos hden
        have hrhs_neg : -(c * (star u ⬝ᵥ u).re) ^ 2 * (a + 2) < 0 := by nlinarith
        nlinarith
      linarith
    exact Complex.pos_iff.mpr ⟨hre_pos, him_eq.symm⟩
  have hRpos : R.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hHerm.2, fun v hv => ?_⟩
    have hnn := hRpsd.dotProduct_mulVec_nonneg v
    have hre_nn : 0 ≤ (star v ⬝ᵥ (R *ᵥ v)).re := (Complex.nonneg_iff.mp hnn).1
    have him_eq : (star v ⬝ᵥ (R *ᵥ v)).im = 0 := (Complex.nonneg_iff.mp hnn).2.symm
    have hre_pos : 0 < (star v ⬝ᵥ (R *ᵥ v)).re := by
      by_contra hle
      push Not at hle
      have hre0 : (star v ⬝ᵥ (R *ᵥ v)).re = 0 := le_antisymm hle hre_nn
      have hRv0 : star v ⬝ᵥ (R *ᵥ v) = 0 := Complex.ext hre0 him_eq
      have hnorm_pos : 0 < (star v ⬝ᵥ v).re := by
        obtain ⟨k, hk⟩ : ∃ k, v k ≠ 0 := Function.ne_iff.mp hv
        have hsum : (star v ⬝ᵥ v).re = ∑ i : n, Complex.normSq (v i) := by
          simp only [dotProduct, Complex.re_sum, Pi.star_apply]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.ofReal_re]
        rw [hsum]
        exact Finset.sum_pos' (fun i _ => Complex.normSq_nonneg (v i))
          ⟨k, Finset.mem_univ k, Complex.normSq_pos.mpr hk⟩
      set a := (star v ⬝ᵥ (L *ᵥ v)).re
      have ha : 0 ≤ a := (Complex.nonneg_iff.mp (hLpsd.dotProduct_mulVec_nonneg v)).1
      set t : ℝ := c * (star v ⬝ᵥ v).re / (a + 1)
      have hval := hquad ((t : ℂ) • v) v
      have hval_re := (Complex.nonneg_iff.mp hval).1
      rw [hRv0, add_zero] at hval_re
      have hdot_v : (star v ⬝ᵥ v).im = 0 := by
        simp only [dotProduct, Complex.im_sum, Pi.star_apply]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.ofReal_im]
      have hLv_im : (star v ⬝ᵥ (L *ᵥ v)).im = 0 :=
        (Complex.nonneg_iff.mp (hLpsd.dotProduct_mulVec_nonneg v)).2.symm
      have hsimp : (star ((t : ℂ) • v) ⬝ᵥ (L *ᵥ ((t : ℂ) • v)) -
          (c : ℂ) * (star ((t : ℂ) • v) ⬝ᵥ v) -
          (c : ℂ) * (star v ⬝ᵥ ((t : ℂ) • v))).re =
          t ^ 2 * a - 2 * c * t * (star v ⬝ᵥ v).re := by
        have hst : star ((t : ℂ) • v) = (t : ℂ) • star v := by
          funext i; simp
        rw [hst, dotProduct_smul, smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul,
          smul_dotProduct]
        simp only [smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, hdot_v, hLv_im, a]
        ring
      rw [hsimp] at hval_re
      have hden : 0 < a + 1 := by linarith
      have hneg : t ^ 2 * a - 2 * c * t * (star v ⬝ᵥ v).re < 0 := by
        have ht_eq : t * (a + 1) = c * (star v ⬝ᵥ v).re := div_mul_cancel₀ _ (ne_of_gt hden)
        have hct_pos : 0 < (c * (star v ⬝ᵥ v).re) ^ 2 :=
          sq_pos_of_ne_zero (mul_ne_zero hc (ne_of_gt hnorm_pos))
        have hstep : (t ^ 2 * a - 2 * c * t * (star v ⬝ᵥ v).re) * (a + 1) ^ 2 =
            -(c * (star v ⬝ᵥ v).re) ^ 2 * (a + 2) := by
          calc
            (t ^ 2 * a - 2 * c * t * (star v ⬝ᵥ v).re) * (a + 1) ^ 2
              = (t * (a + 1)) ^ 2 * a - 2 * (c * (star v ⬝ᵥ v).re) * (t * (a + 1)) * (a + 1) := by
                ring
            _ = (c * (star v ⬝ᵥ v).re) ^ 2 * a -
                2 * (c * (star v ⬝ᵥ v).re) * (c * (star v ⬝ᵥ v).re) * (a + 1) := by
                rw [ht_eq]
            _ = -(c * (star v ⬝ᵥ v).re) ^ 2 * (a + 2) := by ring
        have hsq_pos : 0 < (a + 1) ^ 2 := sq_pos_of_pos hden
        have hrhs_neg : -(c * (star v ⬝ᵥ v).re) ^ 2 * (a + 2) < 0 := by nlinarith
        nlinarith
      linarith
    exact Complex.pos_iff.mpr ⟨hre_pos, him_eq.symm⟩
  exact ⟨hLpos, hRpos⟩

/-- Repaired Eq. (25) of `1502.07973v1` (Schur-complement equivalence): for positive definite
`L` with Hermitian inverse `Linv` (`L * Linv = 1`, `Linv * L = 1`, `Linvᴴ = Linv`) and Hermitian
`R`, the `2 × 2` block matrix `[[L, -c I], [-c I, R]]` is positive semidefinite if and only if
`R ≥ c² L⁻¹`. Specializing to `c = 1` (or `c = 1/2` for Eq. (24)) yields the corrected
equivalence of Eq. (25). -/
public theorem schurBlock_posSemidef_iff {n : Type*} [Fintype n] [DecidableEq n]
    {L Linv R : Matrix n n ℂ} {c : ℝ}
    (hL : L.PosDef) (hR : R.IsHermitian)
    (hLL : L * Linv = 1) (hLinvH : Linv.IsHermitian) :
    (Matrix.fromBlocks L (-(c : ℂ) • (1 : Matrix n n ℂ))
      (-(c : ℂ) • (1 : Matrix n n ℂ)) R).PosSemidef ↔
      (R - ((c ^ 2 : ℝ) : ℂ) • Linv).PosSemidef := by
  have hHermBlock : (Matrix.fromBlocks L (-(c : ℂ) • (1 : Matrix n n ℂ))
      (-(c : ℂ) • (1 : Matrix n n ℂ)) R).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, hL.1.eq, hR.eq]
    simp [Matrix.conjTranspose_smul]
  have hHermSchur : (R - ((c ^ 2 : ℝ) : ℂ) • Linv).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hR.eq, hLinvH.eq]
    simp
  have hsplit : ∀ u v : n → ℂ,
      star (Sum.elim u v) ⬝ᵥ
          (Matrix.fromBlocks L (-(c : ℂ) • (1 : Matrix n n ℂ))
            (-(c : ℂ) • (1 : Matrix n n ℂ)) R *ᵥ Sum.elim u v) =
        star (u - (c : ℂ) • (Linv *ᵥ v)) ⬝ᵥ (L *ᵥ (u - (c : ℂ) • (Linv *ᵥ v))) +
          star v ⬝ᵥ ((R - ((c ^ 2 : ℝ) : ℂ) • Linv) *ᵥ v) := by
    intro u v
    rw [fromBlocks_neg_smul_quadForm L R c u v]
    have hLL' : Linv * L = 1 := mul_eq_one_comm.1 hLL
    have hL_Linv : L *ᵥ (Linv *ᵥ v) = v := by
      rw [Matrix.mulVec_mulVec, hLL, Matrix.one_mulVec]
    have hstar_Linv : star (Linv *ᵥ v) ⬝ᵥ (L *ᵥ u) = star v ⬝ᵥ u := by
      rw [Matrix.star_mulVec, hLinvH.eq, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hLL',
        Matrix.one_mulVec]
    have hstar_Linv2 : star (Linv *ᵥ v) ⬝ᵥ v = star v ⬝ᵥ (Linv *ᵥ v) := by
      rw [Matrix.star_mulVec, hLinvH.eq, ← Matrix.dotProduct_mulVec]
    have hsub : star (u - (c : ℂ) • (Linv *ᵥ v)) ⬝ᵥ (L *ᵥ (u - (c : ℂ) • (Linv *ᵥ v))) =
        star u ⬝ᵥ (L *ᵥ u) - (c : ℂ) * (star u ⬝ᵥ v) - (c : ℂ) * (star v ⬝ᵥ u) +
          ((c ^ 2 : ℝ) : ℂ) * (star v ⬝ᵥ (Linv *ᵥ v)) := by
      have hst : star (u - (c : ℂ) • (Linv *ᵥ v)) = star u - (c : ℂ) • star (Linv *ᵥ v) := by
        funext i; simp
      rw [hst, Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub,
        dotProduct_sub, dotProduct_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        hL_Linv, hstar_Linv, hstar_Linv2]
      push_cast
      ring
    have hschur : star v ⬝ᵥ ((R - ((c ^ 2 : ℝ) : ℂ) • Linv) *ᵥ v) =
        star v ⬝ᵥ (R *ᵥ v) - ((c ^ 2 : ℝ) : ℂ) * (star v ⬝ᵥ (Linv *ᵥ v)) := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    rw [hsub, hschur]
    ring
  constructor
  · intro hB
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hHermSchur, fun v => ?_⟩
    have h0 := hB.dotProduct_mulVec_nonneg (Sum.elim ((c : ℂ) • (Linv *ᵥ v)) v)
    rw [hsplit] at h0
    simpa using h0
  · intro hS
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hHermBlock, fun x => ?_⟩
    rcases (show ∃ u v, x = Sum.elim u v from
      ⟨fun i => x (Sum.inl i), fun j => x (Sum.inr j), by funext y; cases y <;> rfl⟩)
      with ⟨u, v, rfl⟩
    rw [hsplit]
    exact add_nonneg (hL.posSemidef.dotProduct_mulVec_nonneg _)
      (hS.dotProduct_mulVec_nonneg _)

/-- General non-commuting SDP weak duality for Lemma 1 (Eqs. (19)–(28) of `1502.07973v1`):
for any primal-feasible `(X₁₁, Z, X₂₂, τ)` with `[[X₁₁, Z], [Zᴴ, X₂₂]] ≥ 0`, `X₁₁ = ρ`,
`X₂₂ = tr_D(S τ S)`, `tr_B(τ) = σ_proj`, `τ ≥ 0`, and any dual-feasible `(R, Rinv, Q)` with
`R > 0`, `R * Rinv = 1`, `Rinvᴴ = Rinv`, `1_B ⊗ Q ≥ S (R ⊗ 1_D) S`, we have the linear weak
duality bound `Re(tr(Z)) ≤ (1/2) Re(tr(ρ R⁻¹)) + (1/2) Re(tr(σ_proj Q))` (Eq. (26)). -/
public theorem noncommuting_sdp_weak_duality_eq26 {A B D : Type*}
    [Fintype A] [Fintype B] [Fintype D] [DecidableEq A] [DecidableEq B] [DecidableEq D]
    {ρ X22 Z R Rinv : Matrix (A × B) (A × B) ℂ}
    {σ_proj Q : Matrix (A × D) (A × D) ℂ}
    {S τ : Matrix (A × B × D) (A × B × D) ℂ}
    (hP1 : (Matrix.fromBlocks ρ Z Zᴴ X22).PosSemidef)
    (hP2 : X22 = pTraceD (S * τ * S))
    (hP3 : pTraceB τ = σ_proj)
    (hτ : τ.PosSemidef)
    (hR : R.PosDef) (hRR : R * Rinv = 1) (hRinvH : Rinv.IsHermitian)
    (hD2 : (liftAD Q - S * liftAB R * S).PosSemidef) :
    Z.trace.re ≤ ((ρ * Rinv).trace.re + (σ_proj * Q).trace.re) / 2 := by
  have hhalf_Rinv : (((1 / 2 : ℝ) : ℂ) • Rinv).PosDef := by
    have hRinv_pos : Rinv.PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨hRinvH, fun v hv => ?_⟩
      have hw : Rinv *ᵥ v ≠ 0 := by
        intro h0
        have := congr_arg (R *ᵥ ·) h0
        rw [Matrix.mulVec_mulVec, hRR, Matrix.one_mulVec, Matrix.mulVec_zero] at this
        exact hv this
      have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hR).2 hw
      have heq : star (Rinv *ᵥ v) ⬝ᵥ (R *ᵥ (Rinv *ᵥ v)) = star v ⬝ᵥ (Rinv *ᵥ v) := by
        rw [Matrix.mulVec_mulVec, hRR, Matrix.one_mulVec, Matrix.star_mulVec, hRinvH.eq,
          ← Matrix.dotProduct_mulVec]
      rwa [heq] at hpos
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hRinvH.eq]; simp,
      fun v hv => ?_⟩
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    have h1 := (Matrix.posDef_iff_dotProduct_mulVec.mp hRinv_pos).2 hv
    have h2 : (0 : ℂ) < ((1 / 2 : ℝ) : ℂ) := Complex.pos_iff.mpr ⟨by norm_num, rfl⟩
    exact mul_pos h2 h1
  have hDualBlock : (Matrix.fromBlocks (((1 / 2 : ℝ) : ℂ) • Rinv)
      (-((1 / 2 : ℝ) : ℂ) • (1 : Matrix (A × B) (A × B) ℂ))
      (-((1 / 2 : ℝ) : ℂ) • (1 : Matrix (A × B) (A × B) ℂ))
      (((1 / 2 : ℝ) : ℂ) • R)).PosSemidef := by
    have hinv : (((1 / 2 : ℝ) : ℂ) • Rinv) * (((2 : ℝ) : ℂ) • R) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have hRR' : Rinv * R = 1 := mul_eq_one_comm.1 hRR
      rw [hRR']
      norm_num
    have h2RH : (((2 : ℝ) : ℂ) • R).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hR.1.eq]; simp
    have hhalfRH : (((1 / 2 : ℝ) : ℂ) • R).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hR.1.eq]; simp
    rw [schurBlock_posSemidef_iff hhalf_Rinv hhalfRH hinv h2RH]
    have hzero : (((1 / 2 : ℝ) : ℂ) • R - (((1 / 2 : ℝ) ^ 2 : ℝ) : ℂ) • (((2 : ℝ) : ℂ) • R)) = 0 := by
      ext i j; simp; ring
    rw [hzero]
    exact Matrix.PosSemidef.zero
  have htr1 := (posSemidef_trace_mul_nonneg hDualBlock hP1).1
  have htr2 := (posSemidef_trace_mul_nonneg hD2 hτ).1
  have hblock_tr : (Matrix.fromBlocks (((1 / 2 : ℝ) : ℂ) • Rinv)
        (-((1 / 2 : ℝ) : ℂ) • (1 : Matrix (A × B) (A × B) ℂ))
        (-((1 / 2 : ℝ) : ℂ) • (1 : Matrix (A × B) (A × B) ℂ))
        (((1 / 2 : ℝ) : ℂ) • R) * Matrix.fromBlocks ρ Z Zᴴ X22).trace =
      ((1 / 2 : ℝ) : ℂ) * (Rinv * ρ).trace + ((1 / 2 : ℝ) : ℂ) * (R * X22).trace -
        ((1 / 2 : ℝ) : ℂ) * Z.trace - ((1 / 2 : ℝ) : ℂ) * Zᴴ.trace := by
    rw [Matrix.fromBlocks_multiply]
    have htr_fb : ∀ P Q' R' S' : Matrix (A × B) (A × B) ℂ,
        (Matrix.fromBlocks P Q' R' S').trace = P.trace + S'.trace := by
      intro P Q' R' S'; simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]
    rw [htr_fb]
    simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_add, Matrix.trace_smul,
      smul_eq_mul, neg_mul]
    ring
  rw [hblock_tr] at htr1
  have hZstar : Zᴴ.trace.re = Z.trace.re := by
    simp [Matrix.trace, Matrix.diag, Complex.re_sum]
  have htr1' : Z.trace.re ≤ ((ρ * Rinv).trace.re + (R * X22).trace.re) / 2 := by
    have hcomm : (Rinv * ρ).trace = (ρ * Rinv).trace := Matrix.trace_mul_comm _ _
    rw [hcomm] at htr1
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, hZstar] at htr1
    linarith
  have hadj := sdp_adjoint_identity_eq23 (0 : Matrix (A × B) (A × B) ℂ) R 0 X22 Q S τ
  simp only [← hP2, sub_self, Matrix.mul_zero, Matrix.trace_zero, zero_add, hP3] at hadj
  have htr2' : (R * X22).trace.re ≤ (σ_proj * Q).trace.re := by
    have hcomm : (Q * σ_proj).trace = (σ_proj * Q).trace := Matrix.trace_mul_comm _ _
    have heq : ((liftAD Q - S * liftAB R * S) * τ).trace = (σ_proj * Q).trace - (R * X22).trace := by
      rw [← hcomm]
      linear_combination -hadj
    rw [heq, Complex.sub_re] at htr2
    linarith
  linarith

/-- Non-commuting Alberti upper bound (Eqs. (26)–(28) of `1502.07973v1`): optimizing the positive
scale `λ > 0` in `(λ R, λ Q)` turns the additive weak-duality bound of Eq. (26) into the
multiplicative Alberti upper bound `Re(tr(Z))² ≤ Re(tr(ρ R⁻¹)) · Re(tr(σ_proj Q))`. -/
public theorem noncommuting_alberti_upper_eq28 {A B D : Type*}
    [Fintype A] [Fintype B] [Fintype D] [DecidableEq A] [DecidableEq B] [DecidableEq D]
    {ρ X22 Z R Rinv : Matrix (A × B) (A × B) ℂ}
    {σ_proj Q : Matrix (A × D) (A × D) ℂ}
    {S τ : Matrix (A × B × D) (A × B × D) ℂ}
    (hP1 : (Matrix.fromBlocks ρ Z Zᴴ X22).PosSemidef)
    (hP2 : X22 = pTraceD (S * τ * S))
    (hP3 : pTraceB τ = σ_proj)
    (hτ : τ.PosSemidef)
    (hR : R.PosDef) (hRR : R * Rinv = 1) (hRinvH : Rinv.IsHermitian)
    (hD2 : (liftAD Q - S * liftAB R * S).PosSemidef)
    (hZnn : 0 ≤ Z.trace.re)
    (hc : 0 < (ρ * Rinv).trace.re) (hd : 0 < (σ_proj * Q).trace.re) :
    Z.trace.re ^ 2 ≤ (ρ * Rinv).trace.re * (σ_proj * Q).trace.re := by
  obtain ⟨lam, hlam, heq⟩ := exists_scale_eq hd hc
  have hlamR : ((lam : ℂ) • R).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hR.1.eq]; simp,
      fun v hv => ?_⟩
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_pos (Complex.pos_iff.mpr ⟨hlam, rfl⟩)
      ((Matrix.posDef_iff_dotProduct_mulVec.mp hR).2 hv)
  have hinv_lam : ((lam : ℂ) • R) * ((lam⁻¹ : ℂ) • Rinv) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hRR]
    have hne : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hlam)
    rw [mul_inv_cancel₀ hne, one_smul]
  have hRinv_lamH : ((lam⁻¹ : ℂ) • Rinv).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hRinvH.eq]
    simp
  have hD2_lam : (liftAD ((lam : ℂ) • Q) - S * liftAB ((lam : ℂ) • R) * S).PosSemidef := by
    have hfactor : liftAD (B := B) ((lam : ℂ) • Q) - S * liftAB (D := D) ((lam : ℂ) • R) * S =
        (lam : ℂ) • (liftAD (B := B) Q - S * liftAB (D := D) R * S) := by
      have h1 : liftAD (B := B) ((lam : ℂ) • Q) = (lam : ℂ) • liftAD (B := B) Q := by
        ext a b; simp [liftAD]
      have h2 : liftAB (D := D) ((lam : ℂ) • R) = (lam : ℂ) • liftAB (D := D) R := by
        ext a b; simp [liftAB]
      rw [h1, h2, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]
    rw [hfactor]
    exact hD2.smul (Complex.nonneg_iff.mpr ⟨le_of_lt hlam, rfl⟩)
  have hwd := noncommuting_sdp_weak_duality_eq26 hP1 hP2 hP3 hτ hlamR hinv_lam hRinv_lamH hD2_lam
  have htr_inv : (ρ * ((lam⁻¹ : ℂ) • Rinv)).trace.re = (ρ * Rinv).trace.re / lam := by
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
      show (lam⁻¹ : ℂ) = ((lam⁻¹ : ℝ) : ℂ) from by simp,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, div_eq_inv_mul]
  have htr_Q : (σ_proj * ((lam : ℂ) • Q)).trace.re = lam * (σ_proj * Q).trace.re := by
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [htr_inv, htr_Q] at hwd
  have hle_sqrt : Z.trace.re ≤ Real.sqrt ((ρ * Rinv).trace.re * (σ_proj * Q).trace.re) := by
    have hcomm_sq : (σ_proj * Q).trace.re * (ρ * Rinv).trace.re =
        (ρ * Rinv).trace.re * (σ_proj * Q).trace.re := mul_comm _ _
    rw [hcomm_sq] at heq
    linarith
  calc
    Z.trace.re ^ 2 ≤ Real.sqrt ((ρ * Rinv).trace.re * (σ_proj * Q).trace.re) ^ 2 := by
      nlinarith [Real.sqrt_nonneg ((ρ * Rinv).trace.re * (σ_proj * Q).trace.re)]
    _ = (ρ * Rinv).trace.re * (σ_proj * Q).trace.re :=
      Real.sq_sqrt (le_of_lt (mul_pos hc hd))

/-- Conjugate transpose commutes with the Kronecker product: `(M ⊗ N)ᴴ = Mᴴ ⊗ Nᴴ`. -/
public theorem kron_conjTranspose {ι κ : Type*} (M : Matrix ι ι ℂ) (N : Matrix κ κ ℂ) :
    (kron M N)ᴴ = kron Mᴴ Nᴴ := by
  ext i j
  simp [kron, Matrix.conjTranspose_apply, star_mul, mul_comm]

/-- Gram factorization of a complex positive semidefinite matrix: every `X ≥ 0` satisfies
`X = Aᴴ * A` for a square matrix `A`. -/
public theorem posSemidef_exists_gram {α : Type*} [Fintype α] [DecidableEq α]
    {X : Matrix α α ℂ} (hX : X.PosSemidef) : ∃ A : Matrix α α ℂ, X = Aᴴ * A := by
  set U : Matrix α α ℂ := hX.1.eigenvectorUnitary.1
  set Dhalf : Matrix α α ℂ :=
    Matrix.diagonal (fun i : α => (Real.sqrt (hX.1.eigenvalues i) : ℂ))
  refine ⟨Dhalf * Uᴴ, ?_⟩
  have hDhalfH : Dhalfᴴ = Dhalf := by
    ext i j
    by_cases h : i = j
    · subst h; simp [Dhalf, Matrix.conjTranspose_apply, Matrix.diagonal]
    · simp [Dhalf, Matrix.conjTranspose_apply, Matrix.diagonal, h, Ne.symm h]
  have hDsq : Dhalf * Dhalf = Matrix.diagonal (RCLike.ofReal ∘ hX.1.eigenvalues) := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [Matrix.diagonal, Matrix.of_apply, Function.comp]
    split_ifs with h
    · subst h
      have hnn := hX.eigenvalues_nonneg i
      simpa [← Complex.ofReal_mul] using congr_arg (fun r : ℝ => (r : ℂ)) (Real.mul_self_sqrt hnn)
    · rfl
  have hspec : X = U * Matrix.diagonal (RCLike.ofReal ∘ hX.1.eigenvalues) * Uᴴ := by
    simpa [U, Matrix.star_eq_conjTranspose] using hX.1.spectral_theorem
  calc
    X = U * (Dhalf * Dhalf) * Uᴴ := by rw [hspec, hDsq]
    _ = (U * Dhalfᴴ) * (Dhalf * Uᴴ) := by rw [hDhalfH]; simp only [Matrix.mul_assoc]
    _ = (Dhalf * Uᴴ)ᴴ * (Dhalf * Uᴴ) := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

/-- Positivity of the Kronecker product of complex positive semidefinite matrices:
if `M ≥ 0` and `N ≥ 0`, then `M ⊗ N ≥ 0`. -/
public theorem posSemidef_kron {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {M : Matrix ι ι ℂ} {N : Matrix κ κ ℂ} (hM : M.PosSemidef) (hN : N.PosSemidef) :
    (kron M N).PosSemidef := by
  obtain ⟨A, hA⟩ := posSemidef_exists_gram hM
  obtain ⟨B, hB⟩ := posSemidef_exists_gram hN
  have hfac : kron M N = (kron A B)ᴴ * kron A B := by
    rw [kron_conjTranspose, kron_mul, ← hA, ← hB]
  rw [hfac]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- Non-commuting matrix feasibility of Eq. (31) of `1502.07973v1`: if `Q₁ ≥ R₁ ≥ 0` and
`Q₂ ≥ R₂ ≥ 0` in the Loewner order on finite-dimensional complex Hilbert spaces, then
`Q₁ ⊗ Q₂ ≥ R₁ ⊗ R₂`. Applying this with `Qᵢ = 1_{Bᵢ} ⊗ Q_{AᵢDᵢ}` and
`Rᵢ = R_{AᵢBᵢ} ⊗ 1_{Dᵢ}` gives the non-commuting operator inequality of Eq. (31). -/
public theorem posSemidef_kron_sub_kron_eq31 {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {R₁ Q₁ : Matrix ι ι ℂ} {R₂ Q₂ : Matrix κ κ ℂ}
    (hR₁ : R₁.PosSemidef) (hQ₂ : Q₂.PosSemidef)
    (h₁ : (Q₁ - R₁).PosSemidef) (h₂ : (Q₂ - R₂).PosSemidef) :
    (kron Q₁ Q₂ - kron R₁ R₂).PosSemidef := by
  have hsplit : kron Q₁ Q₂ - kron R₁ R₂ = kron (Q₁ - R₁) Q₂ + kron R₁ (Q₂ - R₂) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, kron]
    ring
  rw [hsplit]
  exact (posSemidef_kron h₁ hQ₂).add (posSemidef_kron hR₁ h₂)

/-! ## 7. Operational Fawzi–Renner bound (Theorem 3, Eqs. (34), (39)–(46)) and Rényi-1/2 additivity (Eq. (48)) -/

/-- One-shot smooth-entropy lower bound of Theorem 3 (Eqs. (39)–(43) of `1502.07973v1`):
combining the fidelity bound `d_Q² F_dec ≥ 1 - 144 ε²` (Eqs. (39)–(40)) with the one-shot
state-redistribution cost `log d_Q ≤ (1/2)(H_max^ε - H_min^ε) + log(4 / ε⁴)` (Eq. (41)) and
`F_dec ≤ F_rec` yields
`H_max^ε - H_min^ε ≥ -log F_rec - log(16 / ε⁸) + log(1 - 144 ε²)`. -/
public theorem theorem3_oneshot_eq42_eq43
    {ε dQ F_dec F_rec Hmax Hmin : ℝ}
    (hε_pos : 0 < ε) (hε_small : 144 * ε ^ 2 < 1)
    (hdQ : 0 < dQ) (hF_dec_pos : 0 < F_dec) (hF_le : F_dec ≤ F_rec)
    (h39_40 : 1 - 144 * ε ^ 2 ≤ dQ ^ 2 * F_dec)
    (h41 : Real.log dQ ≤ (Hmax - Hmin) / 2 + Real.log (4 / ε ^ 4)) :
    -Real.log F_rec - Real.log (16 / ε ^ 8) + Real.log (1 - 144 * ε ^ 2) ≤ Hmax - Hmin := by
  have h144 : 0 < 1 - 144 * ε ^ 2 := by linarith
  have hF_rec_pos : 0 < F_rec := lt_of_lt_of_le hF_dec_pos hF_le
  have hlog_39 : Real.log (1 - 144 * ε ^ 2) ≤ 2 * Real.log dQ + Real.log F_rec := by
    have h1 : Real.log (1 - 144 * ε ^ 2) ≤ Real.log (dQ ^ 2 * F_dec) :=
      Real.log_le_log h144 h39_40
    have h2 : Real.log (dQ ^ 2 * F_dec) = 2 * Real.log dQ + Real.log F_dec := by
      rw [Real.log_mul (ne_of_gt (sq_pos_of_pos hdQ)) (ne_of_gt hF_dec_pos), Real.log_pow]
      norm_num
    have h3 : Real.log F_dec ≤ Real.log F_rec := Real.log_le_log hF_dec_pos hF_le
    linarith
  have hlog_16 : 2 * Real.log (4 / ε ^ 4) = Real.log (16 / ε ^ 8) := by
    have h4ε : 0 < 4 / ε ^ 4 := div_pos (by norm_num) (pow_pos hε_pos 4)
    have hsq : (4 / ε ^ 4) ^ 2 = 16 / ε ^ 8 := by field_simp; ring
    rw [← hsq, Real.log_pow]
    norm_num
  linarith

/-- Asymptotic Fawzi–Renner conditional mutual information bound (Theorem 3, Eqs. (34), (44)–(46)
of `1502.07973v1`): applying the one-shot bound Eq. (44) to `ρ^{⊗ n}` together with
Proposition 2 multiplicativity `F(ρ^{⊗ n}) = F(ρ)^n` and the smooth-entropy AEP
`(H_max^ε(C^n|B^n) - H_min^ε(C^n|B^n D^n)) / n → I(C:D|B)_ρ` yields
`I(C:D|B)_ρ ≥ -log F(C;D|B)_ρ`. -/
public theorem theorem3_asymptotic_eq45_eq46
    {F_rec I_CMI c_ε : ℝ} {Hdiff : ℕ → ℝ}
    (h44 : ∀ n : ℕ, 1 ≤ n → -Real.log (F_rec ^ n) + c_ε ≤ Hdiff n)
    (hAEP : Filter.Tendsto (fun n : ℕ => Hdiff n / (n : ℝ)) Filter.atTop (nhds I_CMI)) :
    -Real.log F_rec ≤ I_CMI := by
  have hlim_rhs : Filter.Tendsto (fun n : ℕ => -Real.log F_rec + c_ε / (n : ℝ))
      Filter.atTop (nhds (-Real.log F_rec)) := by
    have h0 := tendsto_const_div_atTop_nhds_zero_nat c_ε
    simpa using tendsto_const_nhds.add h0
  have hle : ∀ᶠ n : ℕ in Filter.atTop,
      -Real.log F_rec + c_ε / (n : ℝ) ≤ Hdiff n / (n : ℝ) := by
    refine Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
    have hstep := h44 n hn
    rw [Real.log_pow] at hstep
    have hdiv := div_le_div_of_nonneg_right hstep (le_of_lt hn_pos)
    have hlhs : (-(↑n * Real.log F_rec) + c_ε) / (n : ℝ) = -Real.log F_rec + c_ε / (n : ℝ) := by
      field_simp [ne_of_gt hn_pos]
    rwa [hlhs] at hdiv
  exact le_of_tendsto_of_tendsto hlim_rhs hAEP hle

/-- Sandwiched Rényi divergence of order `1/2`, expressed in terms of Uhlmann fidelity as
`D_{1/2}(ρ ‖ σ) = -log F(ρ, σ)` (Section V, Eq. (48) of `1502.07973v1`). -/
public noncomputable def renyiHalfDiv (F : ℝ) : ℝ := -Real.log F

/-- Section V, Eq. (48) of `1502.07973v1`: additivity of the minimal sandwiched Rényi-`1/2`
divergence of recovery under tensor powers, directly equivalent to Proposition 2
multiplicativity `F_n = F^n`: `D_{1/2}(ρ^{⊗ n} ‖ Γ_n(ρ_{BC}^{⊗ n})) = n · D_{1/2}(ρ ‖ Γ(ρ_{BC}))`. -/
public theorem renyi_half_additivity_eq48 {F : ℝ} (n : ℕ) :
    renyiHalfDiv (F ^ n) = (n : ℝ) * renyiHalfDiv F := by
  simp only [renyiHalfDiv, Real.log_pow]
  ring

/-! ## 8. Source Erratum Witness (`e001`, p. 3 Eqs. (23), (25)–(27)) -/

/-- Witness for confirmed source erratum `e001` on p. 3 of `1502.07973v1` (below Eq. (25),
Eq. (26), and below Eq. (27)):
(1) the Schur-complement equivalence below Eq. (25) fails for singular PSD `L = 0, R = 1`
(since `[[0, -1], [-1, 1]]` has quadratic form `-1 < 0` on `(1, 1)`);
(2) the unconstrained rescaling `λ ∈ ℝ` below Eq. (27) permits `λ = -1 < 0`, which equalizes
the two trace terms `λ · 1 = 1 / λ = -1` while violating positivity `λ R ≥ 0` and reversing
the Loewner inequality `1 ≤ 2` to `-1 > -2`;
(3) on the semidefinite boundary `Q = 0 ≥ 0` allowed by Eq. (26), if `tr(ρ R⁻¹) = 1 > 0` and
`tr(σ Q) = 0`, no scalar `λ ∈ ℝ` equalizes `λ · 0` with `1 / λ`. -/
public theorem erratum_e001_p3_eq23_eq25_eq27_sdp_domain_and_scaling :
    (let L : Matrix (Fin 1) (Fin 1) ℂ := 0
     let R : Matrix (Fin 1) (Fin 1) ℂ := 1
     L.PosSemidef ∧ R.PosSemidef ∧
       ¬ (Matrix.fromBlocks L (-1) (-1) R).PosSemidef) ∧
    (let lam : ℝ := -1
     lam * 1 = 1 / lam ∧ lam * 1 < 0 ∧ ¬ (lam * 1 ≤ lam * 2)) ∧
    (∀ lam : ℝ, lam ≠ 0 → lam * 0 ≠ 1 / lam) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨Matrix.PosSemidef.zero, Matrix.PosSemidef.one, ?_⟩
    intro hB
    have h0 := hB.dotProduct_mulVec_nonneg (Sum.elim (fun _ : Fin 1 => (1 : ℂ)) (fun _ : Fin 1 => (1 : ℂ)))
    have hre := (Complex.nonneg_iff.mp h0).1
    have hval : (star (Sum.elim (fun _ : Fin 1 => (1 : ℂ)) (fun _ : Fin 1 => (1 : ℂ))) ⬝ᵥ
        (Matrix.fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℂ) (-1) (-1) 1 *ᵥ
          Sum.elim (fun _ : Fin 1 => (1 : ℂ)) (fun _ : Fin 1 => (1 : ℂ)))).re = -1 := by
      have hq := fromBlocks_neg_smul_quadForm (0 : Matrix (Fin 1) (Fin 1) ℂ) 1 1
        (fun _ => 1) (fun _ => 1)
      simp only [Complex.ofReal_one, neg_smul, one_smul] at hq
      rw [hq]
      simp [dotProduct, Matrix.mulVec]
    linarith
  · norm_num
  · intro lam hne h
    rw [mul_zero] at h
    exact (div_ne_zero one_ne_zero hne) h.symm

end QatlibQuantumMeasurement.Papers.MultFidel15

end
