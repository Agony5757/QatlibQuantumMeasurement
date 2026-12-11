module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Analysis.Real.Sqrt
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

end QatlibQuantumMeasurement.Papers.MultFidel15

end
