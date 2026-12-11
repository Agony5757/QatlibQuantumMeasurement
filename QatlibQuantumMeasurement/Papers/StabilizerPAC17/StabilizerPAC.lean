module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.StabilizerPAC17

open scoped BigOperators
open Matrix

variable {n : ℕ}

/-- The algebra of linear operators on the `2^n`-dimensional Hilbert space of `n` qubits
(Section 2 of 1705.00345v1). -/
public abbrev Op (n : ℕ) : Type := Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ

/-- The identity operator on `n` qubits has trace `2^n`, the dimension of the underlying
Hilbert space (Section 2 of 1705.00345v1). -/
public theorem trace_one_qubit (n : ℕ) : (1 : Op n).trace = (2 : ℂ) ^ n := by
  simp

/-- The operator `-1` on `n` qubits has trace `-2^n`; this is the value of `Tr(-P)` used in
the case `-P ∈ G` of Lemma 1 of 1705.00345v1. -/
public theorem trace_neg_one_qubit (n : ℕ) : (-1 : Op n).trace = -((2 : ℂ) ^ n) := by
  rw [Matrix.trace_neg, trace_one_qubit]

/-- A Pauli operator on `n` qubits, presented as a matrix: Hermitian and squaring to the
identity (Section 3 of 1705.00345v1: "The Pauli matrices are a set of Hermitian, idempotent,
unitary matrices"). -/
public def IsPauli (P : Op n) : Prop := P * P = 1 ∧ P.conjTranspose = P

/-- The two-outcome POVM element `E_P = (I + P)/2` associated with the Pauli measurement `P`
(Section 3 of 1705.00345v1: `E_i^{(1)} = (I + P_i)/2`). -/
public noncomputable def pauliPOVM (P : Op n) : Op n := (2 : ℂ)⁻¹ • (1 + P)

/-- For a Pauli operator `P` the POVM element `E_P = (I + P)/2` is a projection: this is the
statement of Eq. (5) of Section 3 of 1705.00345v1 that `(I + S)/2` is the projection onto the
`+1` eigenspace of `S`. -/
public theorem pauliPOVM_mul_self {P : Op n} (hP : P * P = 1) :
    pauliPOVM P * pauliPOVM P = pauliPOVM P := by
  have hsq : (1 + P) * (1 + P) = (2 : ℂ) • (1 + P) := by
    rw [add_mul, one_mul, mul_add, mul_one, hP, show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]
    abel
  unfold pauliPOVM
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, hsq, smul_smul]
  congr 1
  norm_num

/-- A faithful matrix representation `rep` of the `n`-qubit Pauli group modulo the phase
`±i`, in which `neg` denotes the central element `-I`. Every element squares to the identity,
`-I` acts as `-1`, and every Pauli operator other than `±I` is traceless (Section 3 of
1705.00345v1: "Apart from the identity operator the Pauli matrices are traceless"). -/
public def IsPauliGroupRep {𝔓 : Type*} [AddCommGroup 𝔓] (rep : 𝔓 → Op n) (neg : 𝔓) : Prop :=
  rep 0 = 1 ∧
    (∀ a b, rep (a + b) = rep a * rep b) ∧
    (∀ a : 𝔓, a + a = 0) ∧
    rep neg = -1 ∧
    Function.Injective rep ∧
    (∀ a, (rep a).conjTranspose = rep a) ∧
    (∀ a, a ≠ 0 → a ≠ neg → (rep a).trace = 0)

/-- An abelian Pauli subgroup `G`, given as a finite set of group elements, of order `2^n` and
not containing `-I`: the stabiliser group of a pure stabiliser state (Section 3 of
1705.00345v1: "`S` must be Abelian and not include `-I`"; "When a stabiliser contains `2^n`
elements then `|V_S| = 1`"). -/
public def IsStabilizerGroup (n : ℕ) {𝔓 : Type*} [AddCommGroup 𝔓] (G : Finset 𝔓) (neg : 𝔓) : Prop :=
  0 ∈ G ∧ (∀ a ∈ G, ∀ b ∈ G, a + b ∈ G) ∧ neg ∉ G ∧ G.card = 2 ^ n

/-- The stabiliser group of a pure stabiliser state has order `2^n` (Section 3 of
1705.00345v1), the normalisation used in Eq. (5). -/
public theorem card_of_isStabilizerGroup {𝔓 : Type*} [AddCommGroup 𝔓] {G : Finset 𝔓}
    {neg : 𝔓} (hG : IsStabilizerGroup n G neg) : G.card = 2 ^ n :=
  hG.2.2.2

/-- Every element of the Pauli group is a Pauli operator in the sense of `IsPauli`: it is
Hermitian and squares to the identity (Section 3 of 1705.00345v1). -/
public theorem isPauli_rep {𝔓 : Type*} [AddCommGroup 𝔓] (rep : 𝔓 → Op n) (neg : 𝔓)
    (hrep : IsPauliGroupRep rep neg) (p : 𝔓) : IsPauli (rep p) := by
  obtain ⟨h0, hadd, h2, _, _, hherm, _⟩ := hrep
  refine ⟨?_, hherm p⟩
  rw [← hadd p p, h2 p, h0]

/-- The stabiliser state of Eq. (5) of Section 3 of 1705.00345v1:
`ρ = (1/2^n) ∑_{S ∈ G} S`. Applied to a subgroup of order `2^l` with `l < n` the same
formula is the (generally mixed) state of Eq. (6). -/
public noncomputable def stabilizerState {𝔓 : Type*} [AddCommGroup 𝔓] (rep : 𝔓 → Op n)
    (G : Finset 𝔓) : Op n :=
  ((2 : ℂ) ^ n)⁻¹ • ∑ a ∈ G, rep a

/-- The state of Eq. (5)/(6) of Section 3 of 1705.00345v1 is normalised: `Tr(ρ) = 1`
("this expression is still a valid quantum state because `Tr(ρ) = 1`"). -/
public theorem trace_stabilizerState {𝔓 : Type*} [AddCommGroup 𝔓] [DecidableEq 𝔓]
    (rep : 𝔓 → Op n) (neg : 𝔓) (G : Finset 𝔓)
    (hrep : IsPauliGroupRep rep neg) (hG : IsStabilizerGroup n G neg) :
    (stabilizerState rep G).trace = 1 := by
  obtain ⟨h0, _, _, _, _, _, htrace⟩ := hrep
  obtain ⟨hG0, _, hGneg, _⟩ := hG
  unfold stabilizerState
  rw [Matrix.trace_smul, smul_eq_mul]
  have hsum : (∑ a ∈ G, rep a).trace = (2 : ℂ) ^ n := by
    rw [Matrix.trace_sum]
    refine (Finset.sum_eq_single 0 ?_ ?_).trans ?_
    · intro b hb hb0
      exact htrace b hb0 (fun h => hGneg (h ▸ hb))
    · intro h0not
      exact absurd hG0 h0not
    · rw [h0]
      exact trace_one_qubit n
  rw [hsum]
  exact inv_mul_cancel₀ (pow_ne_zero n (by norm_num))

/-- The key computation behind Lemma 1 of Section 3 of 1705.00345v1: for a Pauli operator
`P = rep p` and the stabiliser state `ρ = (1/2^n) ∑_{S ∈ G} S` of Eq. (5) one has
`Tr(P ρ) = 1` if `P ∈ G` (so `Tr(P ρ) = 1`), `Tr(P ρ) = -1` if `-P ∈ G`, and `Tr(P ρ) = 0`
otherwise. This is the displayed computation
`Tr(Eρ) = (1/2^{n+1})(2^n + Tr(∑_{S_i ∈ S ∖ I} P S_i))` of the proof of Lemma 1. -/
public theorem trace_pauli_mul_stabilizerState {𝔓 : Type*} [AddCommGroup 𝔓] [DecidableEq 𝔓]
    (rep : 𝔓 → Op n) (neg : 𝔓) (G : Finset 𝔓)
    (hrep : IsPauliGroupRep rep neg) (hG : IsStabilizerGroup n G neg) (p : 𝔓) :
    (rep p * stabilizerState rep G).trace
      = if p ∈ G then 1 else if p + neg ∈ G then -1 else 0 := by
  obtain ⟨h0, hadd, h2, hneg, _, _, htrace⟩ := hrep
  obtain ⟨hG0, hGadd, hGneg, _⟩ := hG
  have hmul : rep p * (∑ a ∈ G, rep a) = ∑ a ∈ G, rep (p + a) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun a _ => (hadd p a).symm)
  have hshift : (∑ a ∈ G, (rep (p + a)).trace)
      = if p ∈ G then (2 : ℂ) ^ n else if p + neg ∈ G then -((2 : ℂ) ^ n) else 0 := by
    by_cases hp : p ∈ G
    · simp only [hp, ↓reduceIte]
      have hsingle : (∑ a ∈ G, (rep (p + a)).trace) = (rep (p + p)).trace := by
        refine Finset.sum_eq_single p ?_ ?_
        · intro b hb hbp
          refine htrace (p + b) ?_ ?_
          · intro hzero
            exact hbp (add_left_cancel (by rw [hzero, h2 p]))
          · intro hnegh
            exact hGneg (by rw [← hnegh]; exact hGadd p hp b hb)
        · intro hpnot
          exact absurd hp hpnot
      rw [hsingle, h2 p, h0]
      exact trace_one_qubit n
    · simp only [hp, ↓reduceIte]
      by_cases hpn : p + neg ∈ G
      · simp only [hpn, ↓reduceIte]
        have hsingle : (∑ a ∈ G, (rep (p + a)).trace) = (rep (p + (p + neg))).trace := by
          refine Finset.sum_eq_single (p + neg) ?_ ?_
          · intro b hb hbne
            refine htrace (p + b) ?_ ?_
            · intro hzero
              have hbp : b = p := add_left_cancel (by rw [hzero, h2 p])
              exact hp (hbp ▸ hb)
            · intro hnegh
              exact hbne (add_left_cancel (by rw [hnegh, ← add_assoc, h2 p, zero_add]))
          · intro hnot
            exact absurd hpn hnot
        have hpp : p + (p + neg) = neg := by rw [← add_assoc, h2 p, zero_add]
        rw [hsingle, hpp, hneg]
        exact trace_neg_one_qubit n
      · simp only [hpn, ↓reduceIte]
        refine Finset.sum_eq_zero ?_
        intro b hb
        refine htrace (p + b) ?_ ?_
        · intro hzero
          have hbp : b = p := add_left_cancel (by rw [hzero, h2 p])
          exact hp (hbp ▸ hb)
        · intro hnegh
          have hbn : b = p + neg :=
            add_left_cancel (by rw [hnegh, ← add_assoc, h2 p, zero_add])
          exact hpn (hbn ▸ hb)
  calc (rep p * stabilizerState rep G).trace
      = ((2 : ℂ) ^ n)⁻¹ * (rep p * ∑ a ∈ G, rep a).trace := by
        unfold stabilizerState
        rw [Algebra.mul_smul_comm, Matrix.trace_smul, smul_eq_mul]
    _ = ((2 : ℂ) ^ n)⁻¹ * (∑ a ∈ G, (rep (p + a)).trace) := by
        rw [hmul, Matrix.trace_sum]
    _ = ((2 : ℂ) ^ n)⁻¹ *
          (if p ∈ G then (2 : ℂ) ^ n
            else if p + neg ∈ G then -((2 : ℂ) ^ n) else 0) := by
        rw [hshift]
    _ = if p ∈ G then 1 else if p + neg ∈ G then -1 else 0 := by
        by_cases hp : p ∈ G
        · simp only [hp, ↓reduceIte]
          exact inv_mul_cancel₀ (pow_ne_zero n (by norm_num))
        · simp only [hp, ↓reduceIte]
          by_cases hpn : p + neg ∈ G
          · simp only [hpn, ↓reduceIte]
            rw [mul_neg, inv_mul_cancel₀ (pow_ne_zero n (by norm_num))]
          · simp only [hpn, ↓reduceIte, mul_zero]

/-- The expectation of the Pauli POVM `E_P = (I + P)/2` is `Tr(E_P ρ) = (1 + Tr(P ρ))/2`,
the algebraic identity used in Lemma 1 of Section 3 of 1705.00345v1. -/
public theorem trace_povm_mul_stabilizerState {𝔓 : Type*} [AddCommGroup 𝔓] [DecidableEq 𝔓]
    (rep : 𝔓 → Op n) (neg : 𝔓) (G : Finset 𝔓)
    (hrep : IsPauliGroupRep rep neg) (hG : IsStabilizerGroup n G neg) (p : 𝔓) :
    (pauliPOVM (rep p) * stabilizerState rep G).trace
      = (1 + (rep p * stabilizerState rep G).trace) / 2 := by
  unfold pauliPOVM
  rw [Algebra.smul_mul_assoc, Matrix.trace_smul, smul_eq_mul, add_mul, one_mul,
    Matrix.trace_add, trace_stabilizerState rep neg G hrep hG, div_eq_mul_inv]
  ring

/-- Algorithm 2 of Section 4 of 1705.00345v1 is exact: for the stabiliser state `ρ` of
Eq. (5) the prediction `1` (if `P ∈ G`), `0` (if `-P ∈ G`) and `1/2` (otherwise) computed
from the generator list coincides with the true expectation `Tr(E_P ρ)`. Consequently Eq. (1)
holds with `η = 0` on any Pauli training set, i.e. the hypothesis of Eq. (7) is exactly
consistent with the training data. -/
public theorem predictions_exact {𝔓 : Type*} [AddCommGroup 𝔓] [DecidableEq 𝔓]
    (rep : 𝔓 → Op n) (neg : 𝔓) (G : Finset 𝔓)
    (hrep : IsPauliGroupRep rep neg) (hG : IsStabilizerGroup n G neg) (p : 𝔓) :
    (pauliPOVM (rep p) * stabilizerState rep G).trace
      = if p ∈ G then 1 else if p + neg ∈ G then 0 else 1 / 2 := by
  rw [trace_povm_mul_stabilizerState rep neg G hrep hG,
    trace_pauli_mul_stabilizerState rep neg G hrep hG]
  by_cases hp : p ∈ G
  · simp only [hp, ↓reduceIte]
    norm_num
  · simp only [hp, ↓reduceIte]
    by_cases hpn : p + neg ∈ G
    · simp only [hpn, ↓reduceIte]
      norm_num
    · simp only [hpn, ↓reduceIte]
      norm_num

/-- Lemma 1(1) of Section 3 of 1705.00345v1: `Tr(E_P ρ) = 1` if and only if `P` is a
stabiliser of `ρ`, that is, if and only if `P ∈ G` (equivalently `Tr(P ρ) = 1`). -/
public theorem lemma1_eq_one_iff {𝔓 : Type*} [AddCommGroup 𝔓] [DecidableEq 𝔓]
    (rep : 𝔓 → Op n) (neg : 𝔓) (G : Finset 𝔓)
    (hrep : IsPauliGroupRep rep neg) (hG : IsStabilizerGroup n G neg) (p : 𝔓) :
    (pauliPOVM (rep p) * stabilizerState rep G).trace = 1 ↔ p ∈ G := by
  rw [predictions_exact rep neg G hrep hG]
  by_cases hp : p ∈ G
  · simp [hp]
  · by_cases hpn : p + neg ∈ G <;> simp [hp, hpn]

/-- Lemma 1(3) of Section 3 of 1705.00345v1: `Tr(E_P ρ) = 0` if and only if `-P` is a
stabiliser of `ρ`, that is, if and only if `-P ∈ G` (equivalently `Tr(P ρ) = -1`). -/
public theorem lemma1_eq_zero_iff {𝔓 : Type*} [AddCommGroup 𝔓] [DecidableEq 𝔓]
    (rep : 𝔓 → Op n) (neg : 𝔓) (G : Finset 𝔓)
    (hrep : IsPauliGroupRep rep neg) (hG : IsStabilizerGroup n G neg) (p : 𝔓) :
    (pauliPOVM (rep p) * stabilizerState rep G).trace = 0 ↔ p + neg ∈ G := by
  rw [predictions_exact rep neg G hrep hG]
  obtain ⟨_, _, h2, _, _, _, _⟩ := hrep
  obtain ⟨_, hGadd, hGneg, _⟩ := hG
  by_cases hp : p ∈ G
  · have hnot : p + neg ∉ G := by
      intro hmem
      have hnegG : p + (p + neg) ∈ G := hGadd p hp (p + neg) hmem
      rw [show p + (p + neg) = neg by rw [← add_assoc, h2 p, zero_add]] at hnegG
      exact hGneg hnegG
    simp [hp, hnot]
  · by_cases hpn : p + neg ∈ G <;> simp [hp, hpn]

/-- Lemma 1(2) of Section 3 of 1705.00345v1: `Tr(E_P ρ) = 1/2` if and only if neither `P`
nor `-P` is a stabiliser of `ρ` (equivalently `Tr(P ρ) = 0`). -/
public theorem lemma1_eq_half_iff {𝔓 : Type*} [AddCommGroup 𝔓] [DecidableEq 𝔓]
    (rep : 𝔓 → Op n) (neg : 𝔓) (G : Finset 𝔓)
    (hrep : IsPauliGroupRep rep neg) (hG : IsStabilizerGroup n G neg) (p : 𝔓) :
    (pauliPOVM (rep p) * stabilizerState rep G).trace = 1 / 2 ↔
      p ∉ G ∧ p + neg ∉ G := by
  rw [predictions_exact rep neg G hrep hG]
  by_cases hp : p ∈ G
  · simp [hp]
  · by_cases hpn : p + neg ∈ G <;> simp [hp, hpn]

/-- Lemma 1 of Section 3 of 1705.00345v1: `Tr(E_P ρ)` takes only the values `{0, 1/2, 1}`
for every Pauli measurement `P`. -/
public theorem lemma1_trichotomy {𝔓 : Type*} [AddCommGroup 𝔓] [DecidableEq 𝔓]
    (rep : 𝔓 → Op n) (neg : 𝔓) (G : Finset 𝔓)
    (hrep : IsPauliGroupRep rep neg) (hG : IsStabilizerGroup n G neg) (p : 𝔓) :
    (pauliPOVM (rep p) * stabilizerState rep G).trace = 1 ∨
      (pauliPOVM (rep p) * stabilizerState rep G).trace = 1 / 2 ∨
      (pauliPOVM (rep p) * stabilizerState rep G).trace = 0 := by
  rw [predictions_exact rep neg G hrep hG]
  by_cases hp : p ∈ G
  · exact Or.inl (by simp only [hp, ↓reduceIte])
  · simp only [hp, ↓reduceIte]
    by_cases hpn : p + neg ∈ G
    · exact Or.inr (Or.inr (by simp only [hpn, ↓reduceIte]))
    · exact Or.inr (Or.inl (by simp only [hpn, ↓reduceIte]))

/-- Section 3 of 1705.00345v1: every `P ∈ G` stabilises the state of Eq. (5),
`P ρ = ρ`. -/
public theorem mul_stabilizerState_of_mem {𝔓 : Type*} [AddCommGroup 𝔓] [DecidableEq 𝔓]
    (rep : 𝔓 → Op n) (neg : 𝔓) (G : Finset 𝔓)
    (hrep : IsPauliGroupRep rep neg) (hG : IsStabilizerGroup n G neg) {p : 𝔓} (hp : p ∈ G) :
    rep p * stabilizerState rep G = stabilizerState rep G := by
  obtain ⟨_, hadd, h2, _, _, _, _⟩ := hrep
  obtain ⟨_, hGadd, _, _⟩ := hG
  have himage : G.image (fun a => p + a) = G := by
    ext b
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact hGadd p hp a ha
    · intro hb
      exact ⟨p + b, hGadd p hp b hb, by rw [← add_assoc, h2 p, zero_add]⟩
  unfold stabilizerState
  rw [Algebra.mul_smul_comm]
  congr 1
  rw [Finset.mul_sum]
  have hcongr : (∑ a ∈ G, rep p * rep a) = ∑ a ∈ G, rep (p + a) :=
    Finset.sum_congr rfl (fun a _ => (hadd p a).symm)
  rw [hcongr]
  have hinj : ∀ x ∈ G, ∀ y ∈ G, p + x = p + y → x = y := fun x _ y _ h => add_left_cancel h
  rw [← Finset.sum_image hinj, himage]

/-- Lemma 1(1) of Section 3 of 1705.00345v1 in state form: `P` stabilises the state of
Eq. (5) if and only if `P ∈ G`. Hence the stabiliser subgroup of `ρ` is exactly `G`, which
is what singles out `ρ` among the states of Eq. (5). -/
public theorem stabilizes_iff_mem {𝔓 : Type*} [AddCommGroup 𝔓] [DecidableEq 𝔓]
    (rep : 𝔓 → Op n) (neg : 𝔓) (G : Finset 𝔓)
    (hrep : IsPauliGroupRep rep neg) (hG : IsStabilizerGroup n G neg) (p : 𝔓) :
    rep p * stabilizerState rep G = stabilizerState rep G ↔ p ∈ G := by
  constructor
  · intro hstab
    have h1 : (rep p * stabilizerState rep G).trace = 1 := by
      rw [hstab, trace_stabilizerState rep neg G hrep hG]
    rw [trace_pauli_mul_stabilizerState rep neg G hrep hG p] at h1
    by_cases hp : p ∈ G
    · exact hp
    · simp only [hp, ↓reduceIte] at h1
      by_cases hpn : p + neg ∈ G
      · simp only [hpn, ↓reduceIte] at h1
        norm_num at h1
      · simp only [hpn, ↓reduceIte] at h1
        norm_num at h1
  · exact fun hp => mul_stabilizerState_of_mem rep neg G hrep hG hp

/-- Uniqueness of a stabiliser state from its Pauli expectation values (Section 3 of
1705.00345v1: "When a stabiliser contains `2^n` elements then `|V_S| = 1` and the state
stabilised is unique"). If two operators have the same expectations against every Pauli
operator and Pauli operators separate operators (trace orthogonality of the Pauli basis),
then they coincide, so the subgroup `G` together with Eq. (5) determines `ρ` uniquely. -/
public theorem stabilizerState_unique_of_pauli_expectations {𝔓 : Type*} [AddCommGroup 𝔓]
    (rep : 𝔓 → Op n) (_neg : 𝔓) (G : Finset 𝔓)
    (hsep : ∀ X : Op n, (∀ q : 𝔓, (rep q * X).trace = 0) → X = 0)
    (ρ : Op n) (hexp : ∀ q : 𝔓, (rep q * ρ).trace = (rep q * stabilizerState rep G).trace) :
    ρ = stabilizerState rep G := by
  have hzero : ∀ q : 𝔓, (rep q * (ρ - stabilizerState rep G)).trace = 0 := by
    intro q
    rw [mul_sub, Matrix.trace_sub, hexp q, sub_self]
  have hsub : ρ - stabilizerState rep G = 0 := hsep _ hzero
  exact sub_eq_zero.mp hsub

end QatlibQuantumMeasurement.Papers.StabilizerPAC17
