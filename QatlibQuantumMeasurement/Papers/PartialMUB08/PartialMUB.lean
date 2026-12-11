module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Partial unbiasedness of MUB-associated maximally entangled states

Formalization of the finite-dimensional construction of Sec. II of "Entanglement associated
with mutually unbiased bases" (Kalev, Khanna and Revzen, arXiv:0812.0636v1).

Single-particle MUB labels are modelled by a finite additive commutative group `G`; for an odd
prime `d` the paper uses the labels `0, ..., d-1` with arithmetic modulo `d`, i.e. `G = ZMod d`
and `d = Fintype.card G`.  The MUB family is packaged as `MubData G` together with the predicate
`IsMUB`, which records Eqs. (2.1)-(2.3): amplitudes of modulus `1/√d` (Eq. (2.1)),
orthonormality inside each basis (Eq. (2.2)), completeness of each basis, and constant overlap
of squared modulus `1/d` between vectors of different bases (Eq. (2.3)).

The two-particle states `|Φ^(b)_{c,s}⟩` of Eq. (2.7) are encoded as `d × d` matrices of
coefficients in the product computational basis `|n⟩₁|m⟩₂`.  We prove their normalization and
mutual orthonormality for fixed `b`, the uniform reduced density matrix of Eq. (2.8) (maximal
entanglement), the overlap formula of Eq. (2.9) for distinct bases (partial unbiasedness), and
completeness of the `d²` states.
-/

namespace QatlibQuantumMeasurement.Papers.PartialMUB08

@[expose] public section

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ### Single-particle MUB data -/

/-- Amplitude data for the single-particle MUB: `amp b c n` is the coefficient of the
computational basis vector `|n⟩` in the `c`-th vector `|φ_c^(b)⟩` of the basis labelled `b`
(Paper Eq. (2.1), with `d = Fintype.card G`). -/
public structure MubData (G : Type*) where
  /-- Coefficient of `|n⟩` in the `c`-th vector of the basis labelled `b`. -/
  amp : G → G → G → ℂ

/-- The MUB axioms used in Sec. II of 0812.0636v1, for the label group `G` with
`d = Fintype.card G`: unit-modulus amplitudes (Eq. (2.1)), orthonormality inside each basis
(Eq. (2.2)), completeness of each basis, and constant cross-basis overlap of squared modulus
`1/d` (Eq. (2.3)). -/
public def IsMUB (M : MubData G) : Prop :=
  (∀ b c n : G, M.amp b c n * star (M.amp b c n) = (Fintype.card G : ℂ)⁻¹) ∧
    ((∀ b c c' : G,
        (∑ n : G, star (M.amp b c n) * M.amp b c' n) = if c = c' then 1 else 0) ∧
      ((∀ b n n' : G,
          (∑ c : G, M.amp b c n * star (M.amp b c n')) = if n = n' then 1 else 0) ∧
        (∀ (b b' : G), b ≠ b' → ∀ c c' : G,
          Complex.normSq (∑ n : G, star (M.amp b c n) * M.amp b' c' n) =
            (Fintype.card G : ℝ)⁻¹)))

/-! ### Elementary finite sums -/

/-- Sum of a single non-zero term: `∑ x, [x = a] f x = f a`. -/
private theorem sum_ite_single_eq {α : Type*} [Fintype α] [DecidableEq α]
    (a : α) (f : α → ℂ) : (∑ x : α, (if x = a then f x else 0)) = f a := by
  simp

/-- Sum of a product of two translate indicators: `∑ s, [m = n + s] [m' = n' + s] c`
equals `c` exactly when `m - n = m' - n'`, and `0` otherwise. -/
private theorem sum_ite_pair (n m n' m' : G) (c : ℂ) :
    (∑ s : G, (if m = n + s then (if m' = n' + s then c else 0) else 0))
      = if m - n = m' - n' then c else 0 := by
  classical
  have hleft : ∀ s : G, m = n + s → s = -n + m := by
    intro s h
    rw [h]
    abel
  have hzero : ∀ s ∈ (Finset.univ : Finset G), s ≠ -n + m →
      (if m = n + s then (if m' = n' + s then c else 0) else 0) = 0 := by
    intro s _ hs
    have hne : m ≠ n + s := fun h => hs (hleft s h)
    simp [hne]
  rw [Finset.sum_eq_single_of_mem (-n + m) (Finset.mem_univ (-n + m)) hzero]
  have h1 : m = n + (-n + m) := by
    abel
  rw [ite_eq_left_iff.mpr (fun hc => absurd h1 hc)]
  have h2 : (m' = n' + (-n + m)) ↔ (m - n = m' - n') := by
    constructor
    · intro h
      rw [h]
      abel
    · intro h
      have h3 : -n + m = m' - n' := by
        rw [← h]
        abel
      rw [h3]
      abel
  by_cases hh : m - n = m' - n'
  · simp [h2.mpr hh, hh]
  · have hne' : ¬ (m' = n' + (-n + m)) := fun h => hh (h2.mp h)
    simp [hne', hh]

omit [DecidableEq G] in
/-- The constant amplitude `(card G)⁻¹` sums to `1` over the label group. -/
private theorem sum_inv_card :
    (∑ _x : G, ((Fintype.card G : ℂ))⁻¹) = 1 := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (by
    have hpos : 0 < Fintype.card G := Fintype.card_pos_iff.mpr ⟨0⟩
    exact_mod_cast hpos.ne')

/-! ### Two-particle states -/

/-- Hilbert–Schmidt inner product `⟨A, B⟩ = ∑_{n,m} \overline{A_{nm}} B_{nm}` on the
two-particle space `C^d ⊗ C^d`, `d = Fintype.card G`. -/
public def hsInner (A B : Matrix G G ℂ) : ℂ :=
  ∑ n : G, ∑ m : G, star (A n m) * B n m

/-- The two-particle state `|Φ^(b)_{c,s}⟩` of Eq. (2.7) of 0812.0636v1, written in the product
computational basis: the entry `(n, m)` is the coefficient of `|n⟩₁ |m⟩₂`. -/
public def twoPart (M : MubData G) (b c s : G) : Matrix G G ℂ :=
  fun n m => if m = n + s then M.amp b c n else 0

/-- Overlap formula behind Eqs. (2.7)-(2.9): the overlap of `|Φ^(b)_{c,s}⟩` with
`|Φ^(b')_{c',s'}⟩` equals the single-particle MUB overlap when the shift labels agree, and
vanishes otherwise. -/
public theorem hsInner_twoPart (M : MubData G) (b c s b' c' s' : G) :
    hsInner (twoPart M b c s) (twoPart M b' c' s')
      = if s = s' then (∑ n : G, star (M.amp b c n) * M.amp b' c' n) else 0 := by
  classical
  have hinner : ∀ n : G,
      (∑ m : G, star (twoPart M b c s n m) * twoPart M b' c' s' n m)
        = if s = s' then star (M.amp b c n) * M.amp b' c' n else 0 := by
    intro n
    have hterm : ∀ m : G, star (twoPart M b c s n m) * twoPart M b' c' s' n m
        = if m = n + s then
            (if s = s' then star (M.amp b c n) * M.amp b' c' n else 0) else 0 := by
      intro m
      by_cases hm : m = n + s
      · subst hm
        by_cases hs : s = s'
        · simp [twoPart, hs]
        · have hne : n + s ≠ n + s' := fun h => hs (add_left_cancel_iff.mp h)
          simp [twoPart, hs, hne]
      · simp [twoPart, hm]
    exact (Finset.sum_congr rfl (fun m _ => hterm m)).trans
      (sum_ite_single_eq (n + s)
        (fun _ => if s = s' then star (M.amp b c n) * M.amp b' c' n else 0))
  show (∑ n : G, ∑ m : G, star (twoPart M b c s n m) * twoPart M b' c' s' n m)
      = if s = s' then (∑ n : G, star (M.amp b c n) * M.amp b' c' n) else 0
  rw [Finset.sum_congr rfl (fun n _ => hinner n)]
  by_cases hs : s = s' <;> simp [hs]

variable {M : MubData G}

/-- Normalization of Eq. (2.7): every state `|Φ^(b)_{c,s}⟩` has unit norm,
`⟨Φ^(b)_{c,s}|Φ^(b)_{c,s}⟩ = 1`. -/
public theorem twoPart_normalized (h : IsMUB M) (b c s : G) :
    hsInner (twoPart M b c s) (twoPart M b c s) = 1 := by
  rw [hsInner_twoPart M b c s b c s]
  simp only [↓reduceIte]
  calc (∑ n : G, star (M.amp b c n) * M.amp b c n)
      = ∑ _n : G, ((Fintype.card G : ℂ))⁻¹ :=
        Finset.sum_congr rfl (fun n _ => by rw [mul_comm]; exact h.1 b c n)
    _ = 1 := sum_inv_card

/-- Eq. (2.2) for the two-particle family of Eq. (2.7): for a fixed basis label `b` the `d²`
states are mutually orthonormal,
`⟨Φ^(b)_{c,s}|Φ^(b)_{c',s'}⟩ = δ_{c,c'} δ_{s,s'}`. -/
public theorem twoPart_orthonormal (h : IsMUB M) (b c s c' s' : G) :
    hsInner (twoPart M b c s) (twoPart M b c' s') = if s = s' ∧ c = c' then 1 else 0 := by
  rw [hsInner_twoPart M b c s b c' s']
  by_cases hs : s = s'
  · simp only [hs, ↓reduceIte, true_and]
    exact h.2.1 b c c'
  · simp [hs]

/-- Eq. (2.8) on matrix elements: the partial trace of `|Φ^(b)_{c,s}⟩⟨Φ^(b)_{c,s}|` over the
second particle is the maximally mixed state, `(Tr₂ |Φ⟩⟨Φ|)_{n,n'} = δ_{n,n'}/d`. -/
public theorem twoPart_reducedDensity_apply (h : IsMUB M) (b c s n n' : G) :
    (∑ m : G, twoPart M b c s n m * star (twoPart M b c s n' m))
      = if n = n' then (Fintype.card G : ℂ)⁻¹ else 0 := by
  have hterm : ∀ m : G, twoPart M b c s n m * star (twoPart M b c s n' m)
      = if m = n + s then
          (M.amp b c n * star (if n + s = n' + s then M.amp b c n' else 0)) else 0 := by
    intro m
    by_cases hm : m = n + s
    · subst hm
      simp [twoPart]
    · simp [twoPart, hm]
  rw [Finset.sum_congr rfl (fun m _ => hterm m),
    sum_ite_single_eq (n + s)
      (fun _ => M.amp b c n * star (if n + s = n' + s then M.amp b c n' else 0))]
  by_cases hn : n = n'
  · subst hn
    simp only [ite_true]
    exact h.1 b c n
  · have hne : n + s ≠ n' + s := fun h => hn (add_right_cancel_iff.mp h)
    simp [hn, hne]

/-- Eq. (2.8) in matrix form: `Tr₂ |Φ^(b)_{c,s}⟩⟨Φ^(b)_{c,s}| = (1/d) I_d`, i.e. every state of
Eq. (2.7) is maximally entangled. -/
public theorem twoPart_reducedDensity (h : IsMUB M) (b c s : G) :
    twoPart M b c s * Matrix.conjTranspose (twoPart M b c s)
      = (Fintype.card G : ℂ)⁻¹ • (1 : Matrix G G ℂ) := by
  classical
  ext n n'
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
  simp only [Matrix.conjTranspose_apply]
  rw [twoPart_reducedDensity_apply h b c s n n']
  by_cases hn : n = n' <;> simp [hn, smul_eq_mul]

/-- Eq. (2.9) (with the companion statement for `s ≠ s'`): for distinct bases `b ≠ b'` the
two-particle overlap has squared modulus `1/d` when the shift labels agree and is zero
otherwise.  Hence the states are partially unbiased, but do not form a MUB. -/
public theorem twoPart_partialUnbiased (h : IsMUB M) {b b' : G} (hbb : b ≠ b') (c s c' s' : G) :
    Complex.normSq (hsInner (twoPart M b c s) (twoPart M b' c' s'))
      = if s = s' then (Fintype.card G : ℝ)⁻¹ else 0 := by
  rw [hsInner_twoPart M b c s b' c' s']
  by_cases hs : s = s'
  · simp only [hs, ↓reduceIte]
    exact h.2.2.2 b b' hbb c c'
  · simp [hs]

/-- Completeness of the `d²` states of Eq. (2.7): the rank-one operators
`|Φ^(b)_{c,s}⟩⟨Φ^(b)_{c,s}|` sum to the identity on `C^d ⊗ C^d`, written on matrix elements as
`∑_{c,s} Φ_{c,s}(n,m) \overline{Φ_{c,s}(n',m')} = δ_{n,n'} δ_{m,m'}`. -/
public theorem twoPart_complete (h : IsMUB M) (b n m n' m' : G) :
    (∑ s : G, ∑ c : G, twoPart M b c s n m * star (twoPart M b c s n' m'))
      = if n = n' ∧ m = m' then 1 else 0 := by
  classical
  have hterm : ∀ s c : G, twoPart M b c s n m * star (twoPart M b c s n' m')
      = (if m = n + s then
          (if m' = n' + s then M.amp b c n * star (M.amp b c n') else 0) else 0) := by
    intro s c
    by_cases h1 : m = n + s <;> by_cases h2 : m' = n' + s <;> simp [twoPart, h1, h2]
  have hc : ∀ s : G,
      (∑ c : G, (if m = n + s then
          (if m' = n' + s then M.amp b c n * star (M.amp b c n') else 0) else 0))
        = (if m = n + s then
            (if m' = n' + s then (if n = n' then (1 : ℂ) else 0) else 0) else 0) := by
    intro s
    by_cases h1 : m = n + s
    · by_cases h2 : m' = n' + s
      · simp only [h1, h2, ↓reduceIte]
        exact h.2.2.1 b n n'
      · simp [h1, h2]
    · simp [h1]
  calc (∑ s : G, ∑ c : G, twoPart M b c s n m * star (twoPart M b c s n' m'))
      = ∑ s : G, (if m = n + s then
          (if m' = n' + s then (if n = n' then (1 : ℂ) else 0) else 0) else 0) := by
        apply Finset.sum_congr rfl
        intro s _
        exact (Finset.sum_congr rfl (fun c _ => hterm s c)).trans (hc s)
    _ = if n = n' ∧ m = m' then 1 else 0 := by
        rw [sum_ite_pair n m n' m' (if n = n' then (1 : ℂ) else 0)]
        by_cases hn : n = n'
        · rw [hn]
          have hsub : m - n' = m' - n' ↔ m = m' := by
            constructor
            · intro hh
              have h2 := congrArg (fun x => x + n') hh
              simpa using h2
            · intro hh
              simp [hh]
          by_cases hm : m = m'
          · simp [hm]
          · have hne : ¬ (m - n' = m' - n') := fun hh => hm (hsub.mp hh)
            simp [hm, hne]
        · simp [hn]

end
