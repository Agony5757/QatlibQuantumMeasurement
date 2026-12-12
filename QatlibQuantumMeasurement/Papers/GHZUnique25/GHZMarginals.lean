module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Four-Qubit Symmetric States and Generalized GHZ Uniqueness from 2-RDMs

Exact formalization of Appendix B.1 (Eqs. (B1)–(B8), Theorem 3, and Corollary 2) of

  J. Wu, Z. An, C. Zhang, X. Zhu, S. Huang, and B. Zeng,
  *Investigating Pure State Uniqueness in Tomography via Optimization* (arXiv:2501.00327v1,
  PDF p. 11, Appendix B.1).

We formalize:
* The 4-qubit computational basis `FourQubitBasis := Fin 4 → Bool`, the five orthonormal Dicke
  basis states `|ω₀⟩, …, |ω₄⟩` (Eq. (B2)), and general 4-qubit symmetric pure states
  `|ϕ⟩ = ∑_{k=0}^4 b_k |ω_k⟩` (Eqs. (B1), (B3), (B5));
* Exact 2-qubit reduced density matrices `twoRDM i j ψ` for every ordered pair of distinct qubits
  `i ≠ j : Fin 4`, showing that every symmetric state has identical 2-RDMs across all 6 qubit
  pairs and deriving all six equality constraints in Eq. (B4);
* Generalized 4-qubit GHZ states `|ψ_GHZ(Θ)⟩ = sin Θ |ω₀⟩ + cos Θ |ω₄⟩` (Eq. (B7)) and the
  optimal competitor `|ϕ*_GHZ(Θ)⟩ = sin Θ |ω₀⟩ − cos Θ |ω₄⟩` (Eq. (B8));
* Theorem 3 (strengthened to all 4-qubit pure states, not only symmetric ones): every normalized
  4-qubit pure state `|ϕ⟩` sharing the 2-RDMs of `|ψ_GHZ(Θ)⟩` satisfies
  `‖⟨ψ_GHZ(Θ) | ϕ⟩‖² ≥ cos²(2Θ)`, with equality attained by `|ϕ*_GHZ(Θ)⟩`;
* Corollary 2: `|ψ_GHZ(Θ)⟩` is uniquely determined among pure states (UDP) by its 2-RDMs if and
  only if `Θ = kπ/2` for some `k : ℤ` (equivalently `±|ω₀⟩` or `±|ω₄⟩`), and at those endpoints
  it is in fact uniquely determined among all 4-qubit density matrices (UDA).
-/

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.GHZUnique25

open Matrix
open scoped ComplexOrder

/-- Four-qubit computational basis `Fin 4 → Bool`. -/
abbrev FourQubitBasis := Fin 4 → Bool

/-- All-zero 4-qubit basis bitstring `|0000⟩`. -/
def allZeroBit : FourQubitBasis := fun _ => false

/-- All-one 4-qubit basis bitstring `|1111⟩`. -/
def allOneBit : FourQubitBasis := fun _ => true

/-- Hamming weight (number of `true` qubits) of a 4-qubit computational basis bitstring. -/
def hammingWeight (x : FourQubitBasis) : ℕ :=
  (Finset.univ.filter fun i : Fin 4 => x i = true).card

/-- Standard inner product `⟨ψ | φ⟩ = ∑_x ψ(x)* φ(x)` on the 4-qubit Hilbert space. -/
def innerProd (ψ φ : FourQubitBasis → ℂ) : ℂ :=
  ∑ x : FourQubitBasis, star (ψ x) * φ x

/-- Pure-state fidelity `|⟨ψ | φ⟩|² = Complex.normSq ⟨ψ | φ⟩`. -/
def pureFidelity (ψ φ : FourQubitBasis → ℂ) : ℝ :=
  Complex.normSq (innerProd ψ φ)

theorem pureFidelity_eq_norm_sq (ψ φ : FourQubitBasis → ℂ) :
    pureFidelity ψ φ = ‖innerProd ψ φ‖ ^ 2 := by
  rw [pureFidelity, Complex.sq_norm]

/-- Normalization condition `∑_x |ψ(x)|² = 1` for a 4-qubit pure state vector. -/
def IsNormalized (ψ : FourQubitBasis → ℂ) : Prop :=
  ∑ x : FourQubitBasis, Complex.normSq (ψ x) = 1

/-- Pure-state density matrix `|ψ⟩⟨ψ|` on the 4-qubit Hilbert space. -/
def pureDensity (ψ : FourQubitBasis → ℂ) : Matrix FourQubitBasis FourQubitBasis ℂ :=
  fun x y => ψ x * star (ψ y)

/-- Density-matrix predicate on the 4-qubit Hilbert space. -/
def IsFourQubitDensity (ρ : Matrix FourQubitBasis FourQubitBasis ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- Two-qubit reduced density matrix `ρ_{i,j}` of a 4-qubit density matrix `ρ` on an ordered pair
of distinct qubits `(i, j)`. -/
def twoRDMMatrix (i j : Fin 4) (ρ : Matrix FourQubitBasis FourQubitBasis ℂ) :
    Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  fun p q =>
    ∑ x : FourQubitBasis,
      if x i = p.1 ∧ x j = p.2 then
        ρ x (Function.update (Function.update x i q.1) j q.2)
      else 0

/-- Two-qubit reduced density matrix `ρ_{i,j}` of a 4-qubit pure state `|ψ⟩`. -/
def twoRDM (i j : Fin 4) (ψ : FourQubitBasis → ℂ) : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  twoRDMMatrix i j (pureDensity ψ)

/-! ## Dicke basis states `|ω₀⟩, …, |ω₄⟩` and symmetric states (Eqs. (B1)–(B5)) -/

/-- The five normalized 4-qubit Dicke basis states `|ω₀⟩, |ω₁⟩, |ω₂⟩, |ω₃⟩, |ω₄⟩` (Eq. (B2)). -/
noncomputable def dicke : Fin 5 → FourQubitBasis → ℂ
  | ⟨0, _⟩ => fun x => if hammingWeight x = 0 then 1 else 0
  | ⟨1, _⟩ => fun x => if hammingWeight x = 1 then (1 / 2 : ℂ) else 0
  | ⟨2, _⟩ => fun x => if hammingWeight x = 2 then ((Real.sqrt 6 : ℝ) : ℂ)⁻¹ else 0
  | ⟨3, _⟩ => fun x => if hammingWeight x = 3 then (1 / 2 : ℂ) else 0
  | ⟨4, _⟩ => fun x => if hammingWeight x = 4 then 1 else 0

/-- General 4-qubit symmetric state `|ϕ⟩ = ∑_{k=0}^4 b_k |ω_k⟩` (Eqs. (B1), (B3)). -/
noncomputable def symState (b : Fin 5 → ℂ) : FourQubitBasis → ℂ :=
  fun x => ∑ k : Fin 5, b k * dicke k x

private theorem hammingWeight_eq_zero_iff (x : FourQubitBasis) :
    hammingWeight x = 0 ↔ x = allZeroBit := by
  constructor
  · intro h
    funext i
    have hfilt : (Finset.univ.filter fun j : Fin 4 => x j = true) = ∅ :=
      Finset.card_eq_zero.mp h
    have hnot : x i ≠ true := by
      intro ht
      have hmem : i ∈ Finset.univ.filter (fun j : Fin 4 => x j = true) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, ht⟩
      rw [hfilt] at hmem
      exact Finset.notMem_empty i hmem
    cases hx : x i
    · rfl
    · exact (hnot hx).elim
  · rintro rfl
    decide

private theorem hammingWeight_eq_four_iff (x : FourQubitBasis) :
    hammingWeight x = 4 ↔ x = allOneBit := by
  constructor
  · intro h
    funext i
    have hfilt : (Finset.univ.filter fun j : Fin 4 => x j = true) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa [hammingWeight] using h)
    have hmem : i ∈ Finset.univ.filter (fun j : Fin 4 => x j = true) := by
      rw [hfilt]; exact Finset.mem_univ i
    exact (Finset.mem_filter.mp hmem).2
  · rintro rfl
    decide

private theorem card_hammingWeight (k : ℕ) :
    (Finset.univ.filter fun x : FourQubitBasis => hammingWeight x = k).card =
      match k with
      | 0 => 1
      | 1 => 4
      | 2 => 6
      | 3 => 4
      | 4 => 1
      | _ => 0 := by
  match k with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | k + 5 =>
    apply Finset.card_eq_zero.mpr
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    have hle : hammingWeight x ≤ 4 := by
      have := Finset.card_le_univ (Finset.univ.filter fun i : Fin 4 => x i = true)
      simpa [hammingWeight] using this
    omega

private theorem dicke_apply_of_hammingWeight (k : Fin 5) (x : FourQubitBasis) :
    dicke k x ≠ 0 → hammingWeight x = k.1 := by
  fin_cases k <;> simp [dicke]

private theorem sq_inv_sqrt_six :
    star (((Real.sqrt 6 : ℝ) : ℂ)⁻¹) * ((Real.sqrt 6 : ℝ) : ℂ)⁻¹ = (6 : ℂ)⁻¹ := by
  rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
  norm_num

/-- The five Dicke basis states `|ω₀⟩, …, |ω₄⟩` form an orthonormal set in the 4-qubit space. -/
theorem dicke_orthonormal (k l : Fin 5) :
    innerProd (dicke k) (dicke l) = if k = l then 1 else 0 := by
  by_cases hkl : k = l
  · subst hkl
    simp only [↓reduceIte, innerProd]
    fin_cases k
    · change ∑ x : FourQubitBasis, star (dicke 0 x) * dicke 0 x = 1
      have hsum : ∑ x : FourQubitBasis, star (dicke 0 x) * dicke 0 x =
          ((Finset.univ.filter fun x : FourQubitBasis => hammingWeight x = 0).card : ℂ) * 1 := by
        rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul, Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [dicke]; split_ifs <;> simp
      rw [hsum, card_hammingWeight 0]; norm_num
    · change ∑ x : FourQubitBasis, star (dicke 1 x) * dicke 1 x = 1
      have hsum : ∑ x : FourQubitBasis, star (dicke 1 x) * dicke 1 x =
          ((Finset.univ.filter fun x : FourQubitBasis => hammingWeight x = 1).card : ℂ) *
            ((1 / 4 : ℂ)) := by
        rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul, Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [dicke]; split_ifs <;> norm_num
      rw [hsum, card_hammingWeight 1]; norm_num
    · change ∑ x : FourQubitBasis, star (dicke 2 x) * dicke 2 x = 1
      have hsum : ∑ x : FourQubitBasis, star (dicke 2 x) * dicke 2 x =
          ((Finset.univ.filter fun x : FourQubitBasis => hammingWeight x = 2).card : ℂ) *
            (6 : ℂ)⁻¹ := by
        rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul, Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [dicke]; split_ifs
        · simpa using sq_inv_sqrt_six
        · simp
      rw [hsum, card_hammingWeight 2]; norm_num
    · change ∑ x : FourQubitBasis, star (dicke 3 x) * dicke 3 x = 1
      have hsum : ∑ x : FourQubitBasis, star (dicke 3 x) * dicke 3 x =
          ((Finset.univ.filter fun x : FourQubitBasis => hammingWeight x = 3).card : ℂ) *
            ((1 / 4 : ℂ)) := by
        rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul, Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [dicke]; split_ifs <;> norm_num
      rw [hsum, card_hammingWeight 3]; norm_num
    · change ∑ x : FourQubitBasis, star (dicke 4 x) * dicke 4 x = 1
      have hsum : ∑ x : FourQubitBasis, star (dicke 4 x) * dicke 4 x =
          ((Finset.univ.filter fun x : FourQubitBasis => hammingWeight x = 4).card : ℂ) * 1 := by
        rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul, Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [dicke]; split_ifs <;> simp
      rw [hsum, card_hammingWeight 4]; norm_num
  · simp only [hkl, ↓reduceIte, innerProd]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases h1 : dicke k x = 0
    · simp [h1]
    · by_cases h2 : dicke l x = 0
      · simp [h2]
      · exfalso
        have hk := dicke_apply_of_hammingWeight k x h1
        have hl := dicke_apply_of_hammingWeight l x h2
        exact hkl (Fin.ext (hk.symm.trans hl))

/-- Inner product of two symmetric 4-qubit states reduces to the Euclidean inner product of
their Dicke coefficients. -/
theorem innerProd_symState (b c : Fin 5 → ℂ) :
    innerProd (symState b) (symState c) = ∑ k : Fin 5, star (b k) * c k := by
  simp only [innerProd, symState, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  calc
    ∑ x : FourQubitBasis, ∑ l : Fin 5, ∑ k : Fin 5,
        star (b k) * star (dicke k x) * (c l * dicke l x)
        = ∑ k : Fin 5, ∑ l : Fin 5, star (b k) * c l * innerProd (dicke k) (dicke l) := by
          rw [Finset.sum_comm]
          conv_lhs =>
            arg 2; ext l
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
          simp only [innerProd, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by ring
    _ = ∑ k : Fin 5, ∑ l : Fin 5, star (b k) * c l * (if k = l then 1 else 0) := by
          simp_rw [dicke_orthonormal]
    _ = ∑ k : Fin 5, star (b k) * c k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_eq_single k]
          · simp
          · intro l _ hlk; simp [Ne.symm hlk]
          · intro hk; exact (hk (Finset.mem_univ k)).elim

/-- Normalization of a symmetric 4-qubit state (Eq. (B5)):
`∑_x |ϕ(x)|² = 1 ↔ ∑_{k=0}^4 |b_k|² = 1`. -/
theorem isNormalized_symState_iff (b : Fin 5 → ℂ) :
    IsNormalized (symState b) ↔ ∑ k : Fin 5, Complex.normSq (b k) = 1 := by
  have hcast : ((∑ x : FourQubitBasis, Complex.normSq (symState b x) : ℝ) : ℂ) =
      ((∑ k : Fin 5, Complex.normSq (b k) : ℝ) : ℂ) := by
    have hL : ((∑ x : FourQubitBasis, Complex.normSq (symState b x) : ℝ) : ℂ) =
        innerProd (symState b) (symState b) := by
      simp only [innerProd, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [mul_comm, Complex.star_def, Complex.mul_conj]
    have hR : ((∑ k : Fin 5, Complex.normSq (b k) : ℝ) : ℂ) =
        ∑ k : Fin 5, star (b k) * b k := by
      simp only [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_comm, Complex.star_def, Complex.mul_conj]
    rw [hL, hR, innerProd_symState]
  have hreal : ∑ x : FourQubitBasis, Complex.normSq (symState b x) =
      ∑ k : Fin 5, Complex.normSq (b k) := Complex.ofReal_injective hcast
  simp only [IsNormalized, hreal]

/-! ## Explicit 2-RDMs of symmetric states and Eq. (B4) -/

/-- The common 2-qubit reduced density matrix `ρ_{2,ϕ}` of any 4-qubit symmetric state
`|ϕ⟩ = ∑ b_k |ω_k⟩` (encoding all six coefficients of Eq. (B4)). -/
noncomputable def symTwoRDM (b : Fin 5 → ℂ) : Matrix (Bool × Bool) (Bool × Bool) ℂ
  | (false, false), (false, false) =>
      ((Complex.normSq (b 0) + (1 / 2 : ℝ) * Complex.normSq (b 1) +
        (1 / 6 : ℝ) * Complex.normSq (b 2) : ℝ) : ℂ)
  | (true, true), (true, true) =>
      ((Complex.normSq (b 4) + (1 / 2 : ℝ) * Complex.normSq (b 3) +
        (1 / 6 : ℝ) * Complex.normSq (b 2) : ℝ) : ℂ)
  | (false, true), (false, true) | (true, false), (true, false)
  | (false, true), (true, false) | (true, false), (false, true) =>
      (((1 / 4 : ℝ) * Complex.normSq (b 1) + (1 / 4 : ℝ) * Complex.normSq (b 3) +
        (1 / 3 : ℝ) * Complex.normSq (b 2) : ℝ) : ℂ)
  | (false, false), (false, true) | (false, false), (true, false) =>
      (1 / 2 : ℂ) * star (b 1) * b 0 + ((Real.sqrt 6 : ℝ) : ℂ)⁻¹ * star (b 2) * b 1 +
        (2 * ((Real.sqrt 6 : ℝ) : ℂ))⁻¹ * star (b 3) * b 2
  | (false, true), (false, false) | (true, false), (false, false) =>
      star ((1 / 2 : ℂ) * star (b 1) * b 0 + ((Real.sqrt 6 : ℝ) : ℂ)⁻¹ * star (b 2) * b 1 +
        (2 * ((Real.sqrt 6 : ℝ) : ℂ))⁻¹ * star (b 3) * b 2)
  | (false, true), (true, true) | (true, false), (true, true) =>
      (1 / 2 : ℂ) * star (b 4) * b 3 + ((Real.sqrt 6 : ℝ) : ℂ)⁻¹ * star (b 3) * b 2 +
        (2 * ((Real.sqrt 6 : ℝ) : ℂ))⁻¹ * star (b 2) * b 1
  | (true, true), (false, true) | (true, true), (true, false) =>
      star ((1 / 2 : ℂ) * star (b 4) * b 3 + ((Real.sqrt 6 : ℝ) : ℂ)⁻¹ * star (b 3) * b 2 +
        (2 * ((Real.sqrt 6 : ℝ) : ℂ))⁻¹ * star (b 2) * b 1)
  | (false, false), (true, true) =>
      ((Real.sqrt 6 : ℝ) : ℂ)⁻¹ * star (b 2) * b 0 + (1 / 2 : ℂ) * star (b 3) * b 1 +
        ((Real.sqrt 6 : ℝ) : ℂ)⁻¹ * star (b 4) * b 2
  | (true, true), (false, false) =>
      star (((Real.sqrt 6 : ℝ) : ℂ)⁻¹ * star (b 2) * b 0 + (1 / 2 : ℂ) * star (b 3) * b 1 +
        ((Real.sqrt 6 : ℝ) : ℂ)⁻¹ * star (b 4) * b 2)

private def boolWeight : Bool → ℕ
  | false => 0
  | true => 1

private noncomputable def symCoeff (b : Fin 5 → ℂ) : ℕ → ℂ
  | 0 => b 0
  | 1 => b 1 * (1 / 2 : ℂ)
  | 2 => b 2 * ((Real.sqrt 6 : ℝ) : ℂ)⁻¹
  | 3 => b 3 * (1 / 2 : ℂ)
  | 4 => b 4
  | _ => 0

private theorem symState_eq_symCoeff (b : Fin 5 → ℂ) (x : FourQubitBasis) :
    symState b x = symCoeff b (hammingWeight x) := by
  have hle : hammingWeight x ≤ 4 := by
    have := Finset.card_le_univ (Finset.univ.filter fun i : Fin 4 => x i = true)
    simpa [hammingWeight] using this
  simp only [symState, Fin.sum_univ_five, dicke]
  have hw : hammingWeight x = 0 ∨ hammingWeight x = 1 ∨ hammingWeight x = 2 ∨
      hammingWeight x = 3 ∨ hammingWeight x = 4 := by omega
  rcases hw with h | h | h | h | h <;> simp [h, symCoeff]

private theorem twoRDM_symState_pair_eval (b : Fin 5 → ℂ) {i j : Fin 4} (hij : i ≠ j)
    (p q : Bool × Bool) :
    twoRDM i j (symState b) p q =
      symCoeff b (boolWeight p.1 + boolWeight p.2) *
        star (symCoeff b (boolWeight q.1 + boolWeight q.2)) +
      2 * (symCoeff b (boolWeight p.1 + boolWeight p.2 + 1) *
        star (symCoeff b (boolWeight q.1 + boolWeight q.2 + 1))) +
      symCoeff b (boolWeight p.1 + boolWeight p.2 + 2) *
        star (symCoeff b (boolWeight q.1 + boolWeight q.2 + 2)) := by
  -- Express `twoRDM i j (symState b) p q` by summing over the 4 assignments to the complement of `{i, j}`.
  have hS : ({i, j}ᶜ : Finset (Fin 4)).card = 2 := by
    rw [Finset.card_compl, Finset.card_pair hij, Fintype.card_fin]
  obtain ⟨k, l, hkl, hcompl⟩ := Finset.card_eq_two.mp hS
  have hki : k ≠ i := fun h => by
    have hm : k ∈ ({i, j}ᶜ : Finset (Fin 4)) := by rw [hcompl]; simp
    exact (Finset.mem_compl.mp hm) (by simp [h])
  have hkj : k ≠ j := fun h => by
    have hm : k ∈ ({i, j}ᶜ : Finset (Fin 4)) := by rw [hcompl]; simp
    exact (Finset.mem_compl.mp hm) (by simp [h])
  have hli : l ≠ i := fun h => by
    have hm : l ∈ ({i, j}ᶜ : Finset (Fin 4)) := by rw [hcompl]; simp
    exact (Finset.mem_compl.mp hm) (by simp [h])
  have hlj : l ≠ j := fun h => by
    have hm : l ∈ ({i, j}ᶜ : Finset (Fin 4)) := by rw [hcompl]; simp
    exact (Finset.mem_compl.mp hm) (by simp [h])
  have huniv : ∀ r : Fin 4, r = i ∨ r = j ∨ r = k ∨ r = l := fun r => by
    by_cases hri : r = i
    · exact Or.inl hri
    · by_cases hrj : r = j
      · exact Or.inr (Or.inl hrj)
      · have hr : r ∈ ({i, j}ᶜ : Finset (Fin 4)) := by
          rw [Finset.mem_compl]; simp [hri, hrj]
        rw [hcompl] at hr
        rcases Finset.mem_insert.mp hr with rfl | hr'
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Finset.mem_singleton.mp hr')))
  let mkState : Bool → Bool → Bool → Bool → FourQubitBasis := fun a₁ a₂ a₃ a₄ r =>
    if r = i then a₁ else if r = j then a₂ else if r = k then a₃ else a₄
  have hmk_i : ∀ a₁ a₂ a₃ a₄, mkState a₁ a₂ a₃ a₄ i = a₁ := fun _ _ _ _ => by simp [mkState]
  have hmk_j : ∀ a₁ a₂ a₃ a₄, mkState a₁ a₂ a₃ a₄ j = a₂ := fun _ _ _ _ => by
    simp [mkState, hij.symm]
  have hmk_k : ∀ a₁ a₂ a₃ a₄, mkState a₁ a₂ a₃ a₄ k = a₃ := fun _ _ _ _ => by
    simp [mkState, hki, hkj]
  have hmk_l : ∀ a₁ a₂ a₃ a₄, mkState a₁ a₂ a₃ a₄ l = a₄ := fun _ _ _ _ => by
    simp [mkState, hli, hlj, hkl.symm]
  have hmk_wt : ∀ a₁ a₂ a₃ a₄,
      hammingWeight (mkState a₁ a₂ a₃ a₄) =
        boolWeight a₁ + boolWeight a₂ + boolWeight a₃ + boolWeight a₄ := by
    intro a₁ a₂ a₃ a₄
    have huniv_fin : (Finset.univ : Finset (Fin 4)) = {i, j, k, l} := by
      ext r; simp [huniv r]
    unfold hammingWeight
    rw [huniv_fin]
    have hdisj1 : i ∉ ({j, k, l} : Finset (Fin 4)) := by simp [hij, hki.symm, hli.symm]
    have hdisj2 : j ∉ ({k, l} : Finset (Fin 4)) := by simp [hkj.symm, hlj.symm]
    have hdisj3 : k ∉ ({l} : Finset (Fin 4)) := by simp [hkl]
    have hcard_ins : ∀ (r : Fin 4) (s : Finset (Fin 4)) (a : Bool),
        r ∉ s →
        (if a = true then insert r s else s).card = boolWeight a + s.card := by
      intro r s a hr
      cases a
      · simp [boolWeight]
      · simp [boolWeight, Finset.card_insert_of_notMem hr, add_comm]
    have hnot1 : i ∉ Finset.filter (fun r => mkState a₁ a₂ a₃ a₄ r = true) {j, k, l} :=
      fun h => hdisj1 (Finset.mem_filter.mp h).1
    have hnot2 : j ∉ Finset.filter (fun r => mkState a₁ a₂ a₃ a₄ r = true) {k, l} :=
      fun h => hdisj2 (Finset.mem_filter.mp h).1
    have hnot3 : k ∉ Finset.filter (fun r => mkState a₁ a₂ a₃ a₄ r = true) {l} :=
      fun h => hdisj3 (Finset.mem_filter.mp h).1
    rw [Finset.filter_insert, hmk_i, hcard_ins i _ a₁ hnot1,
      Finset.filter_insert, hmk_j, hcard_ins j _ a₂ hnot2,
      Finset.filter_insert, hmk_k, hcard_ins k _ a₃ hnot3]
    have hsing : (Finset.filter (fun r => mkState a₁ a₂ a₃ a₄ r = true) {l}).card =
        boolWeight a₄ := by
      rw [Finset.filter_singleton, hmk_l]
      cases a₄ <;> simp [boolWeight]
    rw [hsing]
    omega
  have hupd : ∀ a₁ a₂ a₃ a₄ b₁ b₂,
      Function.update (Function.update (mkState a₁ a₂ a₃ a₄) i b₁) j b₂ =
        mkState b₁ b₂ a₃ a₄ := by
    intro a₁ a₂ a₃ a₄ b₁ b₂
    funext r
    rcases huniv r with rfl | rfl | rfl | rfl
    · simp [Function.update, hij, hmk_i]
    · simp [Function.update, hmk_j]
    · simp [Function.update, hki, hkj, hmk_k]
    · simp [Function.update, hli, hlj, hmk_l]
  let e4 : (Bool × Bool × Bool × Bool) ≃ FourQubitBasis :=
    { toFun := fun t => mkState t.1 t.2.1 t.2.2.1 t.2.2.2
      invFun := fun x => (x i, x j, x k, x l)
      left_inv := fun ⟨a₁, a₂, a₃, a₄⟩ => by simp [hmk_i, hmk_j, hmk_k, hmk_l]
      right_inv := fun x => by
        funext r
        rcases huniv r with rfl | rfl | rfl | rfl
        · exact hmk_i _ _ _ _
        · exact hmk_j _ _ _ _
        · exact hmk_k _ _ _ _
        · exact hmk_l _ _ _ _ }
  unfold twoRDM twoRDMMatrix pureDensity
  rw [← e4.sum_comp]
  simp only [Fintype.sum_prod_type, e4, Equiv.coe_fn_mk, hmk_i, hmk_j]
  rw [Finset.sum_eq_single p.1]
  · rw [Finset.sum_eq_single p.2]
    · simp only [true_and, ↓reduceIte, hupd, symState_eq_symCoeff, hmk_wt, Fintype.sum_bool]
      have hbf : boolWeight false = 0 := rfl
      have hbt : boolWeight true = 1 := rfl
      simp only [hbf, hbt, add_zero]
      have h12 : ∀ n : ℕ, n + 1 + 1 = n + 2 := fun n => by omega
      simp only [h12]
      ring
    · intro a₂ _ ha₂; simp [ha₂]
    · intro hp2; exact (hp2 (Finset.mem_univ p.2)).elim
  · intro a₁ _ ha₁
    refine Finset.sum_eq_zero fun a₂ _ => Finset.sum_eq_zero fun a₃ _ =>
      Finset.sum_eq_zero fun a₄ _ => ?_
    simp [ha₁]
  · intro hp1; exact (hp1 (Finset.mem_univ p.1)).elim

private theorem normSq_mul_inv_four (z : ℂ) :
    z * (1 / 2 : ℂ) * star (z * (1 / 2 : ℂ)) = ((1 / 4 : ℝ) * Complex.normSq z : ℝ) := by
  have h1 : star (z * (1 / 2 : ℂ)) = star z * (1 / 2 : ℂ) := by
    rw [star_mul']
    norm_num
  rw [h1]
  calc
    z * (1 / 2 : ℂ) * (star z * (1 / 2 : ℂ)) = (z * star z) * (1 / 4 : ℂ) := by ring
    _ = (Complex.normSq z : ℂ) * (1 / 4 : ℂ) := by rw [Complex.star_def, Complex.mul_conj]
    _ = ((1 / 4 : ℝ) * Complex.normSq z : ℝ) := by push_cast; ring

private theorem normSq_mul_inv_six (z : ℂ) :
    z * ((Real.sqrt 6 : ℝ) : ℂ)⁻¹ * star (z * ((Real.sqrt 6 : ℝ) : ℂ)⁻¹) =
      ((1 / 6 : ℝ) * Complex.normSq z : ℝ) := by
  have h1 : star (z * ((Real.sqrt 6 : ℝ) : ℂ)⁻¹) = star z * star (((Real.sqrt 6 : ℝ) : ℂ)⁻¹) := by
    rw [star_mul', mul_comm]
  rw [h1]
  calc
    z * ((Real.sqrt 6 : ℝ) : ℂ)⁻¹ * (star z * star (((Real.sqrt 6 : ℝ) : ℂ)⁻¹))
        = (z * star z) * (star (((Real.sqrt 6 : ℝ) : ℂ)⁻¹) * ((Real.sqrt 6 : ℝ) : ℂ)⁻¹) := by ring
    _ = (Complex.normSq z : ℂ) * (6 : ℂ)⁻¹ := by
          rw [sq_inv_sqrt_six, Complex.star_def, Complex.mul_conj]
    _ = ((1 / 6 : ℝ) * Complex.normSq z : ℝ) := by push_cast; ring

/-- Every 2-RDM of a symmetric 4-qubit state `|ϕ⟩ = ∑ b_k |ω_k⟩` equals `symTwoRDM b`,
independently of which distinct qubit pair `(i, j)` is kept. -/
theorem twoRDM_symState_eq (b : Fin 5 → ℂ) {i j : Fin 4} (hij : i ≠ j) :
    twoRDM i j (symState b) = symTwoRDM b := by
  ext p q
  rw [twoRDM_symState_pair_eval b hij p q]
  have hsqrt : star (((Real.sqrt 6 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 6 : ℝ) : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hhalf : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
    rw [Complex.star_def, map_div₀, map_one, Complex.conj_ofNat]
  have htwo_inv : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofNat]
  have hsq6 : (((Real.sqrt 6 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 6 : ℝ) : ℂ)⁻¹) = (6 : ℂ)⁻¹ := by
    simpa [hsqrt] using sq_inv_sqrt_six
  have hnorm : ∀ z : ℂ, (Complex.normSq z : ℂ) = z * star z := fun z => by
    rw [Complex.star_def, Complex.mul_conj]
  rcases p with ⟨p1, p2⟩
  rcases q with ⟨q1, q2⟩
  cases p1 <;> cases p2 <;> cases q1 <;> cases q2 <;>
    dsimp only [boolWeight, symCoeff, symTwoRDM] <;>
    simp only [star_add, star_mul', star_star, mul_inv, hsqrt, hhalf, htwo_inv] <;>
    (try push_cast) <;>
    (try simp only [hnorm]) <;>
    (try linear_combination (b 2 * star (b 2)) * hsq6) <;>
    (try linear_combination (2 * b 2 * star (b 2)) * hsq6) <;>
    ring

/-- Eq. (B4) of arXiv:2501.00327v1: two symmetric 4-qubit states `symState b` and `symState c`
sharing the same 2-RDM on any pair `i ≠ j` satisfy all six explicit coefficient equations. -/
theorem symState_same_twoRDM_eqB4 {b c : Fin 5 → ℂ} {i j : Fin 4} (hij : i ≠ j)
    (h : twoRDM i j (symState b) = twoRDM i j (symState c)) :
    (Complex.normSq (b 0) + (1 / 2 : ℝ) * Complex.normSq (b 1) +
        (1 / 6 : ℝ) * Complex.normSq (b 2) =
      Complex.normSq (c 0) + (1 / 2 : ℝ) * Complex.normSq (c 1) +
        (1 / 6 : ℝ) * Complex.normSq (c 2)) ∧
    (Complex.normSq (b 4) + (1 / 2 : ℝ) * Complex.normSq (b 3) +
        (1 / 6 : ℝ) * Complex.normSq (b 2) =
      Complex.normSq (c 4) + (1 / 2 : ℝ) * Complex.normSq (c 3) +
        (1 / 6 : ℝ) * Complex.normSq (c 2)) ∧
    ((1 / 4 : ℝ) * Complex.normSq (b 1) + (1 / 4 : ℝ) * Complex.normSq (b 3) +
        (1 / 3 : ℝ) * Complex.normSq (b 2) =
      (1 / 4 : ℝ) * Complex.normSq (c 1) + (1 / 4 : ℝ) * Complex.normSq (c 3) +
        (1 / 3 : ℝ) * Complex.normSq (c 2)) ∧
    ((1 / 2 : ℂ) * star (b 1) * b 0 + ((Real.sqrt 6 : ℝ) : ℂ)⁻¹ * star (b 2) * b 1 +
        (2 * ((Real.sqrt 6 : ℝ) : ℂ))⁻¹ * star (b 3) * b 2 =
      (1 / 2 : ℂ) * star (c 1) * c 0 + ((Real.sqrt 6 : ℝ) : ℂ)⁻¹ * star (c 2) * c 1 +
        (2 * ((Real.sqrt 6 : ℝ) : ℂ))⁻¹ * star (c 3) * c 2) ∧
    ((1 / 2 : ℂ) * star (b 4) * b 3 + ((Real.sqrt 6 : ℝ) : ℂ)⁻¹ * star (b 3) * b 2 +
        (2 * ((Real.sqrt 6 : ℝ) : ℂ))⁻¹ * star (b 2) * b 1 =
      (1 / 2 : ℂ) * star (c 4) * c 3 + ((Real.sqrt 6 : ℝ) : ℂ)⁻¹ * star (c 3) * c 2 +
        (2 * ((Real.sqrt 6 : ℝ) : ℂ))⁻¹ * star (c 2) * c 1) ∧
    (((Real.sqrt 6 : ℝ) : ℂ)⁻¹ * star (b 2) * b 0 + (1 / 2 : ℂ) * star (b 3) * b 1 +
        ((Real.sqrt 6 : ℝ) : ℂ)⁻¹ * star (b 4) * b 2 =
      ((Real.sqrt 6 : ℝ) : ℂ)⁻¹ * star (c 2) * c 0 + (1 / 2 : ℂ) * star (c 3) * c 1 +
        ((Real.sqrt 6 : ℝ) : ℂ)⁻¹ * star (c 4) * c 2) := by
  rw [twoRDM_symState_eq b hij, twoRDM_symState_eq c hij] at h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Complex.ofReal_injective (congrFun (congrFun h (false, false)) (false, false))
  · exact Complex.ofReal_injective (congrFun (congrFun h (true, true)) (true, true))
  · exact Complex.ofReal_injective (congrFun (congrFun h (false, true)) (false, true))
  · exact congrFun (congrFun h (false, false)) (false, true)
  · exact congrFun (congrFun h (false, true)) (true, true)
  · exact congrFun (congrFun h (false, false)) (true, true)

/-! ## Generalized 4-qubit GHZ states: Theorem 3 and Corollary 2 (Eqs. (B6)–(B8)) -/

/-- Generalized 4-qubit GHZ state `|ψ_GHZ(Θ)⟩ = sin Θ |ω₀⟩ + cos Θ |ω₄⟩` (Eq. (B7)). -/
noncomputable def ghzState (Θ : ℝ) : FourQubitBasis → ℂ :=
  fun x => (Real.sin Θ : ℂ) * dicke 0 x + (Real.cos Θ : ℂ) * dicke 4 x

/-- Optimal UDP competitor `|ϕ*_GHZ(Θ)⟩ = sin Θ |ω₀⟩ − cos Θ |ω₄⟩` (Eq. (B8)). -/
noncomputable def ghzMinimizer (Θ : ℝ) : FourQubitBasis → ℂ :=
  fun x => (Real.sin Θ : ℂ) * dicke 0 x - (Real.cos Θ : ℂ) * dicke 4 x

theorem ghzState_eq_symState (Θ : ℝ) :
    ghzState Θ = symState ![((Real.sin Θ : ℝ) : ℂ), 0, 0, 0, ((Real.cos Θ : ℝ) : ℂ)] := by
  funext x
  simp [ghzState, symState, Fin.sum_univ_five]

theorem ghzMinimizer_eq_symState (Θ : ℝ) :
    ghzMinimizer Θ = symState ![((Real.sin Θ : ℝ) : ℂ), 0, 0, 0, -((Real.cos Θ : ℝ) : ℂ)] := by
  funext x
  simp [ghzMinimizer, symState, Fin.sum_univ_five, sub_eq_add_neg]

theorem isNormalized_ghzState (Θ : ℝ) : IsNormalized (ghzState Θ) := by
  rw [ghzState_eq_symState, isNormalized_symState_iff]
  simp only [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Complex.normSq_ofReal, Complex.normSq_zero, add_zero]
  have h := Real.sin_sq_add_cos_sq Θ
  linarith [sq (Real.sin Θ), sq (Real.cos Θ)]

theorem isNormalized_ghzMinimizer (Θ : ℝ) : IsNormalized (ghzMinimizer Θ) := by
  rw [ghzMinimizer_eq_symState, isNormalized_symState_iff]
  simp only [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Complex.normSq_neg, Complex.normSq_ofReal, Complex.normSq_zero, add_zero]
  have h := Real.sin_sq_add_cos_sq Θ
  linarith [sq (Real.sin Θ), sq (Real.cos Θ)]

/-- Every 2-RDM of `|ψ_GHZ(Θ)⟩` is diagonal with entries `(sin²Θ, 0, 0, cos²Θ)`. -/
theorem twoRDM_ghzState (Θ : ℝ) {i j : Fin 4} (hij : i ≠ j) :
    twoRDM i j (ghzState Θ) =
      fun p q =>
        if p = (false, false) ∧ q = (false, false) then (((Real.sin Θ) ^ 2 : ℝ) : ℂ)
        else if p = (true, true) ∧ q = (true, true) then (((Real.cos Θ) ^ 2 : ℝ) : ℂ)
        else 0 := by
  rw [ghzState_eq_symState, twoRDM_symState_eq _ hij]
  ext ⟨p1, p2⟩ ⟨q1, q2⟩
  cases p1 <;> cases p2 <;> cases q1 <;> cases q2 <;>
    simp only [symTwoRDM, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Complex.normSq_ofReal, Complex.normSq_zero, mul_zero, add_zero, star_zero,
      zero_mul, Complex.ofReal_zero, Prod.mk.injEq, and_self, and_false, false_and,
      Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, sq]

/-- `|ϕ*_GHZ(Θ)⟩` shares every 2-RDM with `|ψ_GHZ(Θ)⟩`. -/
theorem twoRDM_ghzMinimizer_eq (Θ : ℝ) {i j : Fin 4} (hij : i ≠ j) :
    twoRDM i j (ghzMinimizer Θ) = twoRDM i j (ghzState Θ) := by
  rw [ghzMinimizer_eq_symState, ghzState_eq_symState,
    twoRDM_symState_eq _ hij, twoRDM_symState_eq _ hij]
  ext ⟨p1, p2⟩ ⟨q1, q2⟩
  cases p1 <;> cases p2 <;> cases q1 <;> cases q2 <;> simp [symTwoRDM]

/-- Exact fidelity between `|ψ_GHZ(Θ)⟩` and `|ϕ*_GHZ(Θ)⟩`:
`‖⟨ψ_GHZ(Θ) | ϕ*_GHZ(Θ)⟩‖² = cos²(2Θ)`. -/
theorem pureFidelity_ghzState_ghzMinimizer (Θ : ℝ) :
    pureFidelity (ghzState Θ) (ghzMinimizer Θ) = (Real.cos (2 * Θ)) ^ 2 := by
  rw [pureFidelity, ghzState_eq_symState, ghzMinimizer_eq_symState, innerProd_symState]
  simp only [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Complex.star_def, map_zero, zero_mul, add_zero, Complex.conj_ofReal, mul_neg]
  have hreal : ((Real.sin Θ : ℂ) * (Real.sin Θ : ℂ) + -((Real.cos Θ : ℂ) * (Real.cos Θ : ℂ))) =
      ((-(Real.cos (2 * Θ)) : ℝ) : ℂ) := by
    have hcos : Real.sin Θ * Real.sin Θ + -(Real.cos Θ * Real.cos Θ) = -Real.cos (2 * Θ) := by
      rw [Real.cos_two_mul]
      linarith [Real.sin_sq_add_cos_sq Θ, sq (Real.sin Θ), sq (Real.cos Θ)]
    exact_mod_cast hcos
  rw [hreal, Complex.normSq_ofReal]
  ring

private theorem twoRDMMatrix_diag_eq (i j : Fin 4) (ρ : Matrix FourQubitBasis FourQubitBasis ℂ)
    (b₁ b₂ : Bool) :
    twoRDMMatrix i j ρ (b₁, b₂) (b₁, b₂) =
      ∑ x : FourQubitBasis, if x i = b₁ ∧ x j = b₂ then ρ x x else 0 := by
  unfold twoRDMMatrix
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs with h
  · have hupd : Function.update (Function.update x i b₁) j b₂ = x := by
      funext r
      by_cases hrj : r = j
      · subst hrj; simp [Function.update, h.2]
      · by_cases hri : r = i
        · subst hri; simp [Function.update, hrj, h.1]
        · simp [Function.update, hrj, hri]
    rw [hupd]
  · rfl

/-- Any 4-qubit density matrix `ρ` sharing all 2-RDMs with `|ψ_GHZ(Θ)⟩` is supported strictly on
`{|0000⟩, |1111⟩}` with diagonal entries `sin²Θ` and `cos²Θ`. -/
theorem ghz_density_same_twoRDM_support {Θ : ℝ}
    {ρ : Matrix FourQubitBasis FourQubitBasis ℂ} (hρ : ρ.PosSemidef)
    (hmarg : ∀ i j : Fin 4, i ≠ j → twoRDMMatrix i j ρ = twoRDM i j (ghzState Θ)) :
    (∀ x : FourQubitBasis, x ≠ allZeroBit → x ≠ allOneBit → ρ x x = 0) ∧
    ρ allZeroBit allZeroBit = (((Real.sin Θ) ^ 2 : ℝ) : ℂ) ∧
    ρ allOneBit allOneBit = (((Real.cos Θ) ^ 2 : ℝ) : ℂ) := by
  have hdiag_nonneg : ∀ x : FourQubitBasis, (0 : ℂ) ≤ ρ x x := fun x => by
    have h := hρ.dotProduct_mulVec_nonneg (Pi.single x (1 : ℂ))
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using h
  have hoff : ∀ x : FourQubitBasis, x ≠ allZeroBit → x ≠ allOneBit → ρ x x = 0 := by
    intro x h0 h1
    have h0' : ∃ i : Fin 4, x i = true := by
      by_contra hall
      push Not at hall
      apply h0
      funext i
      cases hxi : x i
      · rfl
      · exact (hall i hxi).elim
    have h1' : ∃ j : Fin 4, x j = false := by
      by_contra hall
      push Not at hall
      apply h1
      funext i
      cases hxi : x i
      · exact (hall i hxi).elim
      · rfl
    obtain ⟨i, hi⟩ := h0'
    obtain ⟨j, hj⟩ := h1'
    have hij : i ≠ j := fun heq => by rw [heq, hj] at hi; exact Bool.noConfusion hi
    have hentry := congrFun (congrFun (hmarg i j hij) (true, false)) (true, false)
    rw [twoRDMMatrix_diag_eq, twoRDM_ghzState Θ hij] at hentry
    simp only [Prod.mk.injEq, Bool.true_eq_false, false_and, Bool.false_eq_true, and_false,
      ↓reduceIte] at hentry
    have hterm_nonneg : ∀ y : FourQubitBasis,
        (0 : ℂ) ≤ (if y i = true ∧ y j = false then ρ y y else 0) := fun y => by
      split_ifs
      · exact hdiag_nonneg y
      · exact le_rfl
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hterm_nonneg y)).mp
      hentry x (Finset.mem_univ x)
    simpa [hi, hj] using hzero
  have h00 : ρ allZeroBit allZeroBit = (((Real.sin Θ) ^ 2 : ℝ) : ℂ) := by
    have hij : (0 : Fin 4) ≠ 1 := by decide
    have hentry := congrFun (congrFun (hmarg 0 1 hij) (false, false)) (false, false)
    rw [twoRDMMatrix_diag_eq, twoRDM_ghzState Θ hij] at hentry
    simp only [and_self, ↓reduceIte] at hentry
    rw [← hentry]
    rw [Finset.sum_eq_single allZeroBit]
    · simp [allZeroBit]
    · intro x _ hx0
      split_ifs with hcond
      · have hx1 : x ≠ allOneBit := fun h => by
          have := hcond.1; rw [h] at this; simp [allOneBit] at this
        exact hoff x hx0 hx1
      · rfl
    · intro h; exact (h (Finset.mem_univ allZeroBit)).elim
  have h11 : ρ allOneBit allOneBit = (((Real.cos Θ) ^ 2 : ℝ) : ℂ) := by
    have hij : (0 : Fin 4) ≠ 1 := by decide
    have hentry := congrFun (congrFun (hmarg 0 1 hij) (true, true)) (true, true)
    rw [twoRDMMatrix_diag_eq, twoRDM_ghzState Θ hij] at hentry
    simp only [Prod.mk.injEq, Bool.true_eq_false, and_self, ↓reduceIte] at hentry
    rw [← hentry]
    rw [Finset.sum_eq_single allOneBit]
    · simp [allOneBit]
    · intro x _ hx1
      split_ifs with hcond
      · have hx0 : x ≠ allZeroBit := fun h => by
          have := hcond.1; rw [h] at this; simp [allZeroBit] at this
        exact hoff x hx0 hx1
      · rfl
    · intro h; exact (h (Finset.mem_univ allOneBit)).elim
  exact ⟨hoff, h00, h11⟩

private theorem pureDensity_posSemidef (φ : FourQubitBasis → ℂ) :
    (pureDensity φ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v => ?_⟩
  · ext x y
    simp [pureDensity, Matrix.conjTranspose_apply, mul_comm]
  · have hfac : star v ⬝ᵥ (pureDensity φ).mulVec v =
        star (∑ x : FourQubitBasis, star (φ x) * v x) *
          (∑ y : FourQubitBasis, star (φ y) * v y) := by
      simp only [dotProduct, Pi.star_apply, Matrix.mulVec, pureDensity, star_sum, star_mul',
        star_star]
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by ring
    rw [hfac]
    exact star_mul_self_nonneg _

/-- Any 4-qubit pure state `|ϕ⟩` (symmetric or not) sharing all 2-RDMs with `|ψ_GHZ(Θ)⟩` vanishes
outside `{|0000⟩, |1111⟩}` and satisfies `|ϕ(0000)|² = sin²Θ`, `|ϕ(1111)|² = cos²Θ`. -/
theorem ghz_pure_same_twoRDM_support {Θ : ℝ} {φ : FourQubitBasis → ℂ}
    (hmarg : ∀ i j : Fin 4, i ≠ j → twoRDM i j φ = twoRDM i j (ghzState Θ)) :
    (∀ x : FourQubitBasis, x ≠ allZeroBit → x ≠ allOneBit → φ x = 0) ∧
    Complex.normSq (φ allZeroBit) = (Real.sin Θ) ^ 2 ∧
    Complex.normSq (φ allOneBit) = (Real.cos Θ) ^ 2 := by
  obtain ⟨hoff, h00, h11⟩ :=
    ghz_density_same_twoRDM_support (pureDensity_posSemidef φ) hmarg
  have hzero : ∀ x : FourQubitBasis, x ≠ allZeroBit → x ≠ allOneBit → φ x = 0 := by
    intro x h0 h1
    have hmul : φ x * star (φ x) = 0 := hoff x h0 h1
    rw [Complex.star_def, Complex.mul_conj] at hmul
    exact Complex.normSq_eq_zero.mp (Complex.ofReal_eq_zero.mp hmul)
  have hnorm0 : Complex.normSq (φ allZeroBit) = (Real.sin Θ) ^ 2 := by
    apply Complex.ofReal_injective
    simpa [pureDensity, Complex.star_def, Complex.mul_conj] using h00
  have hnorm1 : Complex.normSq (φ allOneBit) = (Real.cos Θ) ^ 2 := by
    apply Complex.ofReal_injective
    simpa [pureDensity, Complex.star_def, Complex.mul_conj] using h11
  exact ⟨hzero, hnorm0, hnorm1⟩

/-- Theorem 3 of arXiv:2501.00327v1 (universal lower bound): every 4-qubit pure state `|ϕ⟩`
sharing all 2-RDMs with `|ψ_GHZ(Θ)⟩` satisfies `‖⟨ψ_GHZ(Θ) | ϕ⟩‖² ≥ cos²(2Θ)`. -/
theorem ghz_fidelity_lower_bound {Θ : ℝ} {φ : FourQubitBasis → ℂ}
    (hmarg : ∀ i j : Fin 4, i ≠ j → twoRDM i j φ = twoRDM i j (ghzState Θ)) :
    (Real.cos (2 * Θ)) ^ 2 ≤ pureFidelity (ghzState Θ) φ := by
  obtain ⟨hzero, hnorm0, hnorm1⟩ := ghz_pure_same_twoRDM_support hmarg
  have hne01 : allZeroBit ≠ allOneBit := by
    intro h
    have := congrFun h 0
    simp [allZeroBit, allOneBit] at this
  have hinner : innerProd (ghzState Θ) φ =
      (Real.sin Θ : ℂ) * φ allZeroBit + (Real.cos Θ : ℂ) * φ allOneBit := by
    unfold innerProd
    have hsum_eq : ∑ x : FourQubitBasis, star (ghzState Θ x) * φ x =
        ∑ x ∈ ({allZeroBit, allOneBit} : Finset FourQubitBasis),
          star (ghzState Θ x) * φ x := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_).symm
      have hx0 : x ≠ allZeroBit := fun h => hx (by simp [h])
      have hx1 : x ≠ allOneBit := fun h => hx (by simp [h])
      simp [hzero x hx0 hx1]
    rw [hsum_eq, Finset.sum_pair hne01]
    have hw0 : hammingWeight allZeroBit = 0 := (hammingWeight_eq_zero_iff _).mpr rfl
    have hw4 : hammingWeight allOneBit = 4 := (hammingWeight_eq_four_iff _).mpr rfl
    simp only [ghzState, dicke, hw0, hw4, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add,
      Complex.star_def, Complex.conj_ofReal, Nat.reduceEqDiff]
  rw [pureFidelity_eq_norm_sq, hinner]
  set u : ℂ := (Real.sin Θ : ℂ) * φ allZeroBit
  set v : ℂ := (Real.cos Θ : ℂ) * φ allOneBit
  have hu_norm : ‖u‖ = (Real.sin Θ) ^ 2 := by
    have hsq : ‖u‖ ^ 2 = ((Real.sin Θ) ^ 2) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq]
      simp only [u, Complex.normSq_mul, Complex.normSq_ofReal, hnorm0]
      ring
    nlinarith [norm_nonneg u, sq_nonneg (Real.sin Θ)]
  have hv_norm : ‖v‖ = (Real.cos Θ) ^ 2 := by
    have hsq : ‖v‖ ^ 2 = ((Real.cos Θ) ^ 2) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq]
      simp only [v, Complex.normSq_mul, Complex.normSq_ofReal, hnorm1]
      ring
    nlinarith [norm_nonneg v, sq_nonneg (Real.cos Θ)]
  have hrev1 : ‖u‖ - ‖v‖ ≤ ‖u + v‖ := by
    have h := norm_sub_le (u + v) v
    simpa [add_sub_cancel_right] using h
  have hrev2 : ‖v‖ - ‖u‖ ≤ ‖u + v‖ := by
    have h := norm_sub_le (u + v) u
    simpa [add_sub_cancel_left] using h
  have habs : |‖u‖ - ‖v‖| ≤ ‖u + v‖ := abs_sub_le_iff.mpr ⟨hrev1, hrev2⟩
  have hsq_le : (‖u‖ - ‖v‖) ^ 2 ≤ ‖u + v‖ ^ 2 := by
    have habs' : |‖u‖ - ‖v‖| ≤ |‖u + v‖| := by
      rwa [abs_of_nonneg (norm_nonneg (u + v))]
    exact sq_le_sq.mpr habs'
  have hcos2 : (Real.cos (2 * Θ)) ^ 2 = ((Real.sin Θ) ^ 2 - (Real.cos Θ) ^ 2) ^ 2 := by
    rw [Real.cos_two_mul]
    have h := Real.sin_sq_add_cos_sq Θ
    nlinarith
  rw [hcos2, ← hu_norm, ← hv_norm]
  exact hsq_le

/-- Theorem 3 of arXiv:2501.00327v1: `cos²(2Θ)` is the exact global minimum fidelity over all
normalized 4-qubit pure states sharing the 2-RDMs of `|ψ_GHZ(Θ)⟩`, attained by `|ϕ*_GHZ(Θ)⟩`. -/
theorem ghz_udp_optimal_fidelity (Θ : ℝ) :
    IsLeast
      {f : ℝ | ∃ φ : FourQubitBasis → ℂ, IsNormalized φ ∧
        (∀ i j : Fin 4, i ≠ j → twoRDM i j φ = twoRDM i j (ghzState Θ)) ∧
        f = pureFidelity (ghzState Θ) φ}
      ((Real.cos (2 * Θ)) ^ 2) := by
  refine ⟨⟨ghzMinimizer Θ, isNormalized_ghzMinimizer Θ,
    fun _ _ hij => twoRDM_ghzMinimizer_eq Θ hij, (pureFidelity_ghzState_ghzMinimizer Θ).symm⟩, ?_⟩
  rintro f ⟨φ, _, hmarg, rfl⟩
  exact ghz_fidelity_lower_bound hmarg

/-- A normalized 4-qubit pure state `|ψ⟩` is uniquely determined among pure states (UDP) by its
2-RDMs if every normalized pure state sharing all 2-RDMs with `|ψ⟩` has fidelity `1` with `|ψ⟩`. -/
def IsUDPByTwoRDMs (ψ : FourQubitBasis → ℂ) : Prop :=
  IsNormalized ψ ∧
    ∀ φ : FourQubitBasis → ℂ, IsNormalized φ →
      (∀ i j : Fin 4, i ≠ j → twoRDM i j φ = twoRDM i j ψ) →
      pureFidelity ψ φ = 1

/-- Corollary 2 of arXiv:2501.00327v1: a generalized 4-qubit GHZ state `|ψ_GHZ(Θ)⟩` is UDP by
its 2-RDMs if and only if `Θ = k · (π / 2)` for some integer `k`. -/
theorem ghz_udp_iff (Θ : ℝ) :
    IsUDPByTwoRDMs (ghzState Θ) ↔ ∃ k : ℤ, Θ = k * (Real.pi / 2) := by
  constructor
  · intro h
    have hfid1 : pureFidelity (ghzState Θ) (ghzMinimizer Θ) = 1 :=
      h.2 (ghzMinimizer Θ) (isNormalized_ghzMinimizer Θ)
        (fun _ _ hij => twoRDM_ghzMinimizer_eq Θ hij)
    rw [pureFidelity_ghzState_ghzMinimizer] at hfid1
    have hsin0 : Real.sin (2 * Θ) = 0 := by
      have hsc := Real.sin_sq_add_cos_sq (2 * Θ)
      have hsq : Real.sin (2 * Θ) ^ 2 = 0 := by linarith
      exact sq_eq_zero_iff.mp hsq
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin0
    exact ⟨k, by linarith⟩
  · rintro ⟨k, rfl⟩
    refine ⟨isNormalized_ghzState _, fun φ _ hmarg => ?_⟩
    have hlb : (Real.cos (2 * (k * (Real.pi / 2)))) ^ 2 ≤ pureFidelity (ghzState _) φ :=
      ghz_fidelity_lower_bound hmarg
    have hcos_sq : (Real.cos (2 * (k * (Real.pi / 2)))) ^ 2 = 1 := by
      have harg : 2 * ((k : ℝ) * (Real.pi / 2)) = k * Real.pi := by ring
      rw [harg, Real.cos_int_mul_pi]
      rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have : ((-1 : ℝ) ^ (m + m)) = 1 := by
          rw [← two_mul, _root_.zpow_mul]
          norm_num
        rw [this]; norm_num
      · have : ((-1 : ℝ) ^ (2 * m + 1)) = -1 := by
          rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), _root_.zpow_mul]
          norm_num
        rw [this]; norm_num
    -- Upper bound `pureFidelity ≤ 1` by Cauchy-Schwarz (directly from `hnorm0, hnorm1`).
    obtain ⟨hzero, hnorm0, hnorm1⟩ := ghz_pure_same_twoRDM_support hmarg
    have hne01 : allZeroBit ≠ allOneBit := by
      intro h; have := congrFun h 0; simp [allZeroBit, allOneBit] at this
    have hub : pureFidelity (ghzState (k * (Real.pi / 2))) φ ≤ 1 := by
      have hinner : innerProd (ghzState (k * (Real.pi / 2))) φ =
          (Real.sin (k * (Real.pi / 2)) : ℂ) * φ allZeroBit +
            (Real.cos (k * (Real.pi / 2)) : ℂ) * φ allOneBit := by
        unfold innerProd
        have hsum_eq : ∑ x : FourQubitBasis, star (ghzState (k * (Real.pi / 2)) x) * φ x =
            ∑ x ∈ ({allZeroBit, allOneBit} : Finset FourQubitBasis),
              star (ghzState (k * (Real.pi / 2)) x) * φ x := by
          refine (Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_).symm
          have hx0 : x ≠ allZeroBit := fun h => hx (by simp [h])
          have hx1 : x ≠ allOneBit := fun h => hx (by simp [h])
          simp [hzero x hx0 hx1]
        rw [hsum_eq, Finset.sum_pair hne01]
        have hw0 : hammingWeight allZeroBit = 0 := (hammingWeight_eq_zero_iff _).mpr rfl
        have hw4 : hammingWeight allOneBit = 4 := (hammingWeight_eq_four_iff _).mpr rfl
        simp only [ghzState, dicke, hw0, hw4, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add,
          Complex.star_def, Complex.conj_ofReal, Nat.reduceEqDiff]
      rw [pureFidelity_eq_norm_sq, hinner]
      set Θ' : ℝ := k * (Real.pi / 2)
      set u : ℂ := (Real.sin Θ' : ℂ) * φ allZeroBit
      set v : ℂ := (Real.cos Θ' : ℂ) * φ allOneBit
      have hu_norm : ‖u‖ = (Real.sin Θ') ^ 2 := by
        have hsq : ‖u‖ ^ 2 = ((Real.sin Θ') ^ 2) ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq]
          simp only [u, Complex.normSq_mul, Complex.normSq_ofReal, hnorm0]; ring
        nlinarith [norm_nonneg u, sq_nonneg (Real.sin Θ')]
      have hv_norm : ‖v‖ = (Real.cos Θ') ^ 2 := by
        have hsq : ‖v‖ ^ 2 = ((Real.cos Θ') ^ 2) ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq]
          simp only [v, Complex.normSq_mul, Complex.normSq_ofReal, hnorm1]; ring
        nlinarith [norm_nonneg v, sq_nonneg (Real.cos Θ')]
      have htri : ‖u + v‖ ≤ 1 := by
        calc ‖u + v‖ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
          _ = (Real.sin Θ') ^ 2 + (Real.cos Θ') ^ 2 := by rw [hu_norm, hv_norm]
          _ = 1 := Real.sin_sq_add_cos_sq Θ'
      nlinarith [norm_nonneg (u + v)]
    linarith

/-- Explicit state-form characterization of Corollary 2: `|ψ_GHZ(Θ)⟩` is UDP by its 2-RDMs if and
only if it equals one of `±|ω₀⟩` or `±|ω₄⟩`. -/
theorem ghz_udp_iff_endpoints (Θ : ℝ) :
    IsUDPByTwoRDMs (ghzState Θ) ↔
      ghzState Θ = dicke 0 ∨ ghzState Θ = -dicke 0 ∨
      ghzState Θ = dicke 4 ∨ ghzState Θ = -dicke 4 := by
  rw [ghz_udp_iff]
  constructor
  · rintro ⟨k, rfl⟩
    have hsin_cos : (Real.sin (k * (Real.pi / 2)) = 0 ∧
        (Real.cos (k * (Real.pi / 2)) = 1 ∨ Real.cos (k * (Real.pi / 2)) = -1)) ∨
        (Real.cos (k * (Real.pi / 2)) = 0 ∧
        (Real.sin (k * (Real.pi / 2)) = 1 ∨ Real.sin (k * (Real.pi / 2)) = -1)) := by
      rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · left
        have harg : ((m + m : ℤ) : ℝ) * (Real.pi / 2) = (m : ℝ) * Real.pi := by push_cast; ring
        rw [harg, Real.sin_int_mul_pi, Real.cos_int_mul_pi]
        refine ⟨rfl, ?_⟩
        rcases Int.even_or_odd m with ⟨n, rfl⟩ | ⟨n, rfl⟩
        · left; rw [← two_mul, _root_.zpow_mul]; norm_num
        · right; rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), _root_.zpow_mul]; norm_num
      · right
        have harg : ((2 * m + 1 : ℤ) : ℝ) * (Real.pi / 2) =
            (m : ℝ) * Real.pi + Real.pi / 2 := by push_cast; ring
        rw [harg, Real.cos_add_pi_div_two, Real.sin_int_mul_pi, neg_zero,
          Real.sin_add_pi_div_two, Real.cos_int_mul_pi]
        refine ⟨rfl, ?_⟩
        rcases Int.even_or_odd m with ⟨n, rfl⟩ | ⟨n, rfl⟩
        · left; rw [← two_mul, _root_.zpow_mul]; norm_num
        · right; rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), _root_.zpow_mul]; norm_num
    rcases hsin_cos with ⟨hs, hc | hc⟩ | ⟨hc, hs | hs⟩
    · right; right; left; funext x; simp [ghzState, hs, hc]
    · right; right; right; funext x; simp [ghzState, hs, hc]
    · left; funext x; simp [ghzState, hs, hc]
    · right; left; funext x; simp [ghzState, hs, hc]
  · intro h
    have hw0 : hammingWeight allZeroBit = 0 := (hammingWeight_eq_zero_iff _).mpr rfl
    have hw4 : hammingWeight allOneBit = 4 := (hammingWeight_eq_four_iff _).mpr rfl
    have hsc : Real.sin Θ = 0 ∨ Real.cos Θ = 0 := by
      rcases h with h | h | h | h
      · right
        have h1 := congrFun h allOneBit
        simp only [ghzState, dicke, hw4, ↓reduceIte, mul_one, mul_zero, zero_add,
          Nat.reduceEqDiff] at h1
        exact Complex.ofReal_eq_zero.mp h1
      · right
        have h1 := congrFun h allOneBit
        simp only [ghzState, dicke, Pi.neg_apply, hw4, ↓reduceIte, mul_one, mul_zero, zero_add,
          neg_zero, Nat.reduceEqDiff] at h1
        exact Complex.ofReal_eq_zero.mp h1
      · left
        have h0 := congrFun h allZeroBit
        simp only [ghzState, dicke, hw0, ↓reduceIte, mul_one, mul_zero, add_zero,
          Nat.reduceEqDiff] at h0
        exact Complex.ofReal_eq_zero.mp h0
      · left
        have h0 := congrFun h allZeroBit
        simp only [ghzState, dicke, Pi.neg_apply, hw0, ↓reduceIte, mul_one, mul_zero, add_zero,
          neg_zero, Nat.reduceEqDiff] at h0
        exact Complex.ofReal_eq_zero.mp h0
    have hsin2 : Real.sin (2 * Θ) = 0 := by
      rw [Real.sin_two_mul]
      rcases hsc with hs | hc
      · simp [hs]
      · simp [hc]
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin2
    exact ⟨k, by linarith⟩

/-- Stronger endpoint uniqueness (UDA): at `Θ = k · (π / 2)`, `|ψ_GHZ(Θ)⟩` is uniquely determined
by its 2-RDMs not only among pure states, but among **all** 4-qubit density matrices. -/
theorem ghz_endpoints_uda {Θ : ℝ} (hΘ : ∃ k : ℤ, Θ = k * (Real.pi / 2))
    {ρ : Matrix FourQubitBasis FourQubitBasis ℂ} (hρ : IsFourQubitDensity ρ)
    (hmarg : ∀ i j : Fin 4, i ≠ j → twoRDMMatrix i j ρ = twoRDM i j (ghzState Θ)) :
    ρ = pureDensity (ghzState Θ) := by
  obtain ⟨hoff, h00, h11⟩ := ghz_density_same_twoRDM_support hρ.1 hmarg
  have hdiag_zero_ker : ∀ x : FourQubitBasis, ρ x x = 0 → ∀ y : FourQubitBasis, ρ x y = 0 ∧ ρ y x = 0 := by
    intro x hxx y
    have hq : star (Pi.single x (1 : ℂ)) ⬝ᵥ ρ.mulVec (Pi.single x (1 : ℂ)) = 0 := by
      simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using hxx
    have hmul0 : ρ.mulVec (Pi.single x (1 : ℂ)) = 0 :=
      hρ.1.dotProduct_mulVec_zero_iff.mp hq
    have hyx : ρ y x = 0 := by
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congrFun hmul0 y
    have hxy : ρ x y = 0 := by
      have hh := congrFun (congrFun hρ.1.isHermitian.eq y) x
      simp only [Matrix.conjTranspose_apply] at hh
      exact star_eq_zero.mp (hh.trans hyx)
    exact ⟨hxy, hyx⟩
  have hsin2 : Real.sin (2 * Θ) = 0 := by
    rcases hΘ with ⟨k, rfl⟩
    have harg : 2 * ((k : ℝ) * (Real.pi / 2)) = (k : ℝ) * Real.pi := by ring
    rw [harg, Real.sin_int_mul_pi]
  have hsc : Real.sin Θ = 0 ∨ Real.cos Θ = 0 := by
    rw [Real.sin_two_mul] at hsin2
    rcases mul_eq_zero.mp hsin2 with h2s | hc
    · left; linarith [mul_eq_zero.mp h2s |>.resolve_left (by norm_num : (2 : ℝ) ≠ 0)]
    · right; exact hc
  have hw0 : hammingWeight allZeroBit = 0 := (hammingWeight_eq_zero_iff _).mpr rfl
  have hw4 : hammingWeight allOneBit = 4 := (hammingWeight_eq_four_iff _).mpr rfl
  have hne01 : allZeroBit ≠ allOneBit := by
    intro h; have := congrFun h 0; simp [allZeroBit, allOneBit] at this
  rcases hsc with hs | hc
  · have hcos2 : (Real.cos Θ) ^ 2 = 1 := by linarith [Real.sin_sq_add_cos_sq Θ, sq_eq_zero_iff.mpr hs]
    have h00' : ρ allZeroBit allZeroBit = 0 := by simp [h00, hs]
    have h11' : ρ allOneBit allOneBit = 1 := by simp [h11, hcos2]
    ext x y
    by_cases hx1 : x = allOneBit
    · subst hx1
      by_cases hy1 : y = allOneBit
      · subst hy1
        simp only [h11', pureDensity, ghzState, dicke, hw4, ↓reduceIte, hs, Complex.ofReal_zero,
          zero_mul, zero_add, mul_one, Complex.star_def, Complex.conj_ofReal, Nat.reduceEqDiff]
        have hcos2C : ((Real.cos Θ : ℂ) * (Real.cos Θ : ℂ)) = 1 := by
          have : Real.cos Θ * Real.cos Θ = 1 := by nlinarith [hcos2]
          exact_mod_cast this
        exact hcos2C.symm
      · have hy0 : ρ y y = 0 := by
          by_cases hyz : y = allZeroBit
          · subst hyz; exact h00'
          · exact hoff y hyz hy1
        rw [(hdiag_zero_ker y hy0 allOneBit).2]
        have hwy : hammingWeight y ≠ 4 := fun hw => hy1 ((hammingWeight_eq_four_iff y).mp hw)
        simp [pureDensity, ghzState, dicke, hs, hwy]
    · have hx0 : ρ x x = 0 := by
        by_cases hxz : x = allZeroBit
        · subst hxz; exact h00'
        · exact hoff x hxz hx1
      rw [(hdiag_zero_ker x hx0 y).1]
      have hwx : hammingWeight x ≠ 4 := fun hw => hx1 ((hammingWeight_eq_four_iff x).mp hw)
      simp [pureDensity, ghzState, dicke, hs, hwx]
  · have hsin2' : (Real.sin Θ) ^ 2 = 1 := by linarith [Real.sin_sq_add_cos_sq Θ, sq_eq_zero_iff.mpr hc]
    have h11' : ρ allOneBit allOneBit = 0 := by simp [h11, hc]
    have h00' : ρ allZeroBit allZeroBit = 1 := by simp [h00, hsin2']
    ext x y
    by_cases hx0 : x = allZeroBit
    · subst hx0
      by_cases hy0 : y = allZeroBit
      · subst hy0
        simp only [h00', pureDensity, ghzState, dicke, hw0, ↓reduceIte, hc, Complex.ofReal_zero,
          zero_mul, add_zero, mul_one, Complex.star_def, Complex.conj_ofReal, Nat.reduceEqDiff]
        have hsin2C : ((Real.sin Θ : ℂ) * (Real.sin Θ : ℂ)) = 1 := by
          have : Real.sin Θ * Real.sin Θ = 1 := by nlinarith [hsin2']
          exact_mod_cast this
        exact hsin2C.symm
      · have hy1 : ρ y y = 0 := by
          by_cases hyo : y = allOneBit
          · subst hyo; exact h11'
          · exact hoff y hy0 hyo
        rw [(hdiag_zero_ker y hy1 allZeroBit).2]
        have hwy : hammingWeight y ≠ 0 := fun hw => hy0 ((hammingWeight_eq_zero_iff y).mp hw)
        simp [pureDensity, ghzState, dicke, hc, hwy]
    · have hx1 : ρ x x = 0 := by
        by_cases hxo : x = allOneBit
        · subst hxo; exact h11'
        · exact hoff x hx0 hxo
      rw [(hdiag_zero_ker x hx1 y).1]
      have hwx : hammingWeight x ≠ 0 := fun hw => hx0 ((hammingWeight_eq_zero_iff x).mp hw)
      simp [pureDensity, ghzState, dicke, hc, hwx]

/-- Explicit non-uniqueness witness at the equal-superposition GHZ point `Θ = π / 4`:
`|ψ_GHZ(π/4)⟩` and `|ϕ*_GHZ(π/4)⟩` share all 2-RDMs yet are orthogonal (`fidelity = 0`). -/
theorem ghz_pi_div_four_orthogonal_competitor :
    ¬ IsUDPByTwoRDMs (ghzState (Real.pi / 4)) ∧
    pureFidelity (ghzState (Real.pi / 4)) (ghzMinimizer (Real.pi / 4)) = 0 := by
  have hfid : pureFidelity (ghzState (Real.pi / 4)) (ghzMinimizer (Real.pi / 4)) = 0 := by
    rw [pureFidelity_ghzState_ghzMinimizer]
    have harg : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
    rw [harg, Real.cos_pi_div_two]
    norm_num
  refine ⟨fun h => ?_, hfid⟩
  have h1 := h.2 (ghzMinimizer (Real.pi / 4)) (isNormalized_ghzMinimizer _)
    (fun _ _ hij => twoRDM_ghzMinimizer_eq _ hij)
  linarith

end QatlibQuantumMeasurement.Papers.GHZUnique25
