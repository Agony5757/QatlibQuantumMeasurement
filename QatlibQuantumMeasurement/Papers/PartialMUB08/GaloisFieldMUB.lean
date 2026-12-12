module

public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Trace
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import QatlibQuantumMeasurement.Papers.PartialMUB08.PartialMUB

@[expose] public section

/-!
# Odd prime-power Galois-field MUBs, Schwinger operators, and Footnote [14] entanglement

Extension of `QatlibQuantumMeasurement.Papers.PartialMUB08.PartialMUB` formalizing the
explicit finite-dimensional constructions and operator theorems of A. Kalev, F. C. Khanna,
and M. Revzen, *Entanglement associated with mutually unbiased bases*, fixed edition
`0812.0636v1`:

1. **Appendix A, Eqs. (A1)–(A3) — Odd prime-power Galois-field MUBs (`𝔽_{p^n}`, `p` odd prime)**:
   - Canonical additive character `fieldChar F x = ω_p^{tr(x)}` using Mathlib's field trace
     `Algebra.trace (ZMod (ringChar F)) F`, with additivity, unit modulus, character orthogonality
     (via `FiniteField.trace_to_zmod_nondegenerate`), and the quadratic Gauss-sum modulus identity
     `|∑_{n ∈ F} χ(a n² + c n)|² = |F|` for `a ≠ 0` and `(2 : F) ≠ 0`.
   - Explicit Galois-field MUB family `galoisMUB F` of Eq. (A1) proven to satisfy `IsMUB`
     (hence all two-particle theorems of `PartialMUB.lean` — Eqs. (2.7)–(2.9) — instantiate
     immediately for every odd prime power `d = p^n`).
   - Two-particle projection identity Eq. (A3):
     `₁⟨φ_{c₁}^{(b₁)} | Φ_c^{(b)}⟩₁,₂ = (1/√d) |φ_{c₂}^{(b₂)}⟩₂` whenever `b₁ + b₂ = b`, `c₁ + c₂ = c`.

2. **Sec. II, Eqs. (2.1), (2.4)–(2.7), (2.10)–(2.11) — Odd-prime Schwinger operators**:
   - Explicit Eq. (2.1) odd-prime MUB `primeMUB p` proven to satisfy `IsMUB`.
   - Schwinger shift and clock operators `X`, `Z` (Eq. 2.4), Weyl relation `Z X = ω X Z`,
     diagonalization Eq. (2.5) `X Z^b = ∑_c ω^c |φ_c^{(b)}⟩⟨φ_c^{(b)}|`, commuting Hermitian pair
     `M₁, M₂` (Eq. 2.6), two-particle eigenvalue equation `(X Z^{b₁} ⊗ X Z^{b₂}) |Φ_{c,s}^{(b)}⟩ =
     ω^{c + b₂ s} |Φ_{c,s}^{(b)}⟩` (p. 2), projection identity Eq. (2.11), and witness that
     `b₁ = b₂` occurs uniquely at `b₁ = 2⁻¹ b` for every odd prime `p` (clarifying p. 2's remark).

3. **Footnote [14] (pp. 4–5) — Entanglement from Weyl-commuting tensor operators**:
   - If `A B = a B A`, `U V = u V U`, `a u = 1`, then `A ⊗ U` commutes with `B ⊗ V`.
   - If additionally `a ≠ 1`, no nonzero product state `x ⊗ y` can be a common eigenstate of
     `A ⊗ U` and `B ⊗ V` with nonzero eigenvalues; in particular every nonzero common eigenstate
     of `X Z^{b₁} ⊗ X Z^{b₂}` and `X Z^{b₁'} ⊗ X Z^{b₂'}` (`b₁ ≠ b₁'`, `b₁ + b₂ = b₁' + b₂'`)
     is necessarily entangled.
-/

namespace QatlibQuantumMeasurement.Papers.PartialMUB08

open Finset Matrix
open scoped Kronecker

/-! ### Part 1: Canonical additive character and odd prime-power Galois-field MUBs (Appendix A) -/

section GaloisFieldMUB

/-- Primitive `p`-th root of unity `ω_p = exp(2 π i / p)` raised to `k : ZMod p`. -/
public noncomputable def zmodRootOfUnity (p : ℕ) (k : ZMod p) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) / (p : ℂ))

private lemma zmodRootOfUnity_zero (p : ℕ) : zmodRootOfUnity p 0 = 1 := by
  unfold zmodRootOfUnity
  simp

private lemma zmodRootOfUnity_add {p : ℕ} [NeZero p] (x y : ZMod p) :
    zmodRootOfUnity p (x + y) = zmodRootOfUnity p x * zmodRootOfUnity p y := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  unfold zmodRootOfUnity
  rw [← Complex.exp_add]
  have hmod : (x + y).val + p * ((x.val + y.val) / p) = x.val + y.val := by
    rw [ZMod.val_add, add_comm]
    exact Nat.div_add_mod (x.val + y.val) p
  set q : ℕ := (x.val + y.val) / p
  have hcast : ((x.val : ℂ) + (y.val : ℂ)) = ((x + y).val : ℂ) + (p : ℂ) * (q : ℂ) := by
    exact_mod_cast hmod.symm
  have hexp_eq : 2 * ↑Real.pi * Complex.I * ↑x.val / ↑p +
      2 * ↑Real.pi * Complex.I * ↑y.val / ↑p =
      2 * ↑Real.pi * Complex.I * ↑(x + y).val / ↑p + (q : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    calc 2 * ↑Real.pi * Complex.I * ↑x.val / ↑p + 2 * ↑Real.pi * Complex.I * ↑y.val / ↑p
        = 2 * ↑Real.pi * Complex.I * (↑x.val + ↑y.val) / ↑p := by ring
      _ = 2 * ↑Real.pi * Complex.I * (↑(x + y).val + ↑p * ↑q) / ↑p := by rw [hcast]
      _ = 2 * ↑Real.pi * Complex.I * ↑(x + y).val / ↑p +
            ↑q * (2 * ↑Real.pi * Complex.I) * (↑p / ↑p) := by ring
      _ = 2 * ↑Real.pi * Complex.I * ↑(x + y).val / ↑p +
            ↑q * (2 * ↑Real.pi * Complex.I) := by rw [div_self hp, mul_one]
  rw [hexp_eq, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

private lemma zmodRootOfUnity_mul_star {p : ℕ} (x : ZMod p) :
    zmodRootOfUnity p x * star (zmodRootOfUnity p x) = 1 := by
  unfold zmodRootOfUnity
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  have hconj : (starRingEnd ℂ) (2 * ↑Real.pi * Complex.I * ↑x.val / ↑p) =
      -(2 * ↑Real.pi * Complex.I * ↑x.val / ↑p) := by
    simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
    ring
  rw [hconj, add_neg_cancel, Complex.exp_zero]

private lemma zmodRootOfUnity_neg {p : ℕ} [NeZero p] (x : ZMod p) :
    zmodRootOfUnity p (-x) = star (zmodRootOfUnity p x) := by
  have h1 : zmodRootOfUnity p (-x) * zmodRootOfUnity p x = 1 := by
    rw [← zmodRootOfUnity_add, neg_add_cancel, zmodRootOfUnity_zero]
  have h2 : star (zmodRootOfUnity p x) * zmodRootOfUnity p x = 1 := by
    rw [mul_comm]; exact zmodRootOfUnity_mul_star x
  have hne : zmodRootOfUnity p x ≠ 0 := Complex.exp_ne_zero _
  exact mul_right_cancel₀ hne (h1.trans h2.symm)

private lemma zmodRootOfUnity_ne_one_of_ne_zero {p : ℕ} [NeZero p] {x : ZMod p} (hx : x ≠ 0) :
    zmodRootOfUnity p x ≠ 1 := by
  unfold zmodRootOfUnity
  intro h1
  rw [Complex.exp_eq_one_iff] at h1
  obtain ⟨k, hk⟩ := h1
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hI_ne : Complex.I ≠ 0 := Complex.I_ne_zero
  have hreal : (x.val : ℝ) / (p : ℝ) = (k : ℝ) := by
    have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) hI_ne
      exact_mod_cast hpi_ne
    have hmul : (2 * (Real.pi : ℂ) * Complex.I) * ((x.val : ℂ) / (p : ℂ)) =
        (2 * (Real.pi : ℂ) * Complex.I) * (k : ℂ) := by
      calc (2 * (Real.pi : ℂ) * Complex.I) * ((x.val : ℂ) / (p : ℂ))
          = 2 * ↑Real.pi * Complex.I * ↑x.val / ↑p := by ring
        _ = (k : ℂ) * (2 * ↑Real.pi * Complex.I) := hk
        _ = (2 * (Real.pi : ℂ) * Complex.I) * (k : ℂ) := by ring
    have hC := mul_left_cancel₀ h2piI hmul
    have hre := congrArg Complex.re hC
    have hdiv : ((x.val : ℂ) / (p : ℂ)).re = (x.val : ℝ) / (p : ℝ) := by
      have : ((x.val : ℂ) / (p : ℂ)) = (((x.val : ℝ) / (p : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.ofReal_re]
    rw [hdiv, Complex.intCast_re] at hre
    exact hre
  have hx_pos : 0 < x.val := Nat.pos_of_ne_zero (fun h0 => hx ((ZMod.val_eq_zero x).mp h0))
  have hx_lt : x.val < p := x.val_lt
  have h0_lt : (0 : ℝ) < (k : ℝ) := by rw [← hreal]; positivity
  have h_lt1 : (k : ℝ) < 1 := by
    rw [← hreal, div_lt_one hp_pos]
    exact_mod_cast hx_lt
  have hk_pos : (0 : ℤ) < k := by exact_mod_cast h0_lt
  have hk_lt1 : k < (1 : ℤ) := by exact_mod_cast h_lt1
  omega

variable (F : Type*) [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod (ringChar F)) F]

/-- Canonical additive character `χ(x) = ω_p^{tr(x)}` on a finite field `F` of characteristic
`p = ringChar F` (Appendix A, Eq. (A1)). -/
public noncomputable def fieldChar (x : F) : ℂ :=
  zmodRootOfUnity (ringChar F) (Algebra.trace (ZMod (ringChar F)) F x)

omit [DecidableEq F] [Algebra (ZMod (ringChar F)) F] in
private lemma ringChar_neZero : NeZero (ringChar F) :=
  ⟨(CharP.char_is_prime F (ringChar F)).ne_zero⟩

omit [Fintype F] [DecidableEq F] in
public theorem fieldChar_zero : fieldChar F 0 = 1 := by
  unfold fieldChar
  rw [map_zero]
  exact zmodRootOfUnity_zero _

omit [DecidableEq F] in
public theorem fieldChar_add (x y : F) :
    fieldChar F (x + y) = fieldChar F x * fieldChar F y := by
  have := ringChar_neZero F
  unfold fieldChar
  rw [map_add]
  exact zmodRootOfUnity_add _ _

omit [DecidableEq F] in
public theorem fieldChar_neg (x : F) :
    fieldChar F (-x) = star (fieldChar F x) := by
  have := ringChar_neZero F
  unfold fieldChar
  rw [map_neg]
  exact zmodRootOfUnity_neg _

omit [Fintype F] [DecidableEq F] in
public theorem fieldChar_mul_star (x : F) :
    fieldChar F x * star (fieldChar F x) = 1 :=
  zmodRootOfUnity_mul_star _

/-- Character orthogonality on a finite field: `∑_{x ∈ F} χ(a x) = |F| δ_{a, 0}`. -/
public theorem sum_fieldChar_mul (a : F) :
    (∑ x : F, fieldChar F (a * x)) = if a = 0 then (Fintype.card F : ℂ) else 0 := by
  have := ringChar_neZero F
  by_cases ha : a = 0
  · subst ha
    simp [fieldChar_zero]
  · simp only [ha, ↓reduceIte]
    obtain ⟨b, hb⟩ := FiniteField.trace_to_zmod_nondegenerate F ha
    have hchi_ne : fieldChar F (a * b) ≠ 1 := zmodRootOfUnity_ne_one_of_ne_zero hb
    set S : ℂ := ∑ x : F, fieldChar F (a * x)
    have hshift : S = fieldChar F (a * b) * S := by
      calc S = ∑ x : F, fieldChar F (a * (x + b)) := by
            dsimp only [S]
            exact (Equiv.sum_comp (Equiv.addRight b) (fun x => fieldChar F (a * x))).symm
        _ = ∑ x : F, fieldChar F (a * b) * fieldChar F (a * x) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [mul_add, fieldChar_add, mul_comm]
        _ = fieldChar F (a * b) * S := by
            rw [← Finset.mul_sum]
    have hmul0 : (1 - fieldChar F (a * b)) * S = 0 := by
      calc (1 - fieldChar F (a * b)) * S = S - fieldChar F (a * b) * S := by ring
        _ = 0 := sub_eq_zero.mpr hshift
    exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hchi_ne.symm)

/-- **Quadratic Gauss-sum modulus identity on any odd-characteristic finite field**:
for `a ≠ 0` and `(2 : F) ≠ 0`, `|∑_{n ∈ F} χ(a n² + c n)|² = |F|`. -/
public theorem normSq_quadratic_fieldChar_sum (h2 : (2 : F) ≠ 0) {a : F} (ha : a ≠ 0) (c : F) :
    Complex.normSq (∑ n : F, fieldChar F (a * n ^ 2 + c * n)) = (Fintype.card F : ℝ) := by
  set S : ℂ := ∑ n : F, fieldChar F (a * n ^ 2 + c * n)
  have hprod : star S * S = (Fintype.card F : ℂ) := by
    have h1 : star S * S =
        ∑ m : F, ∑ n : F, fieldChar F (-(a * m ^ 2 + c * m) + (a * n ^ 2 + c * n)) := by
      dsimp only [S]
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [← fieldChar_neg, ← fieldChar_add]
    have h2' : ∀ m : F,
        (∑ n : F, fieldChar F (-(a * m ^ 2 + c * m) + (a * n ^ 2 + c * n))) =
        ∑ k : F, fieldChar F (a * k ^ 2 + c * k) * fieldChar F ((2 * a * k) * m) := by
      intro m
      rw [← Equiv.sum_comp (Equiv.addLeft m)
        (fun n => fieldChar F (-(a * m ^ 2 + c * m) + (a * n ^ 2 + c * n)))]
      refine Finset.sum_congr rfl fun k _ => ?_
      have halg : -(a * m ^ 2 + c * m) + (a * (m + k) ^ 2 + c * (m + k)) =
          (a * k ^ 2 + c * k) + (2 * a * k) * m := by ring
      change fieldChar F (-(a * m ^ 2 + c * m) + (a * (m + k) ^ 2 + c * (m + k))) = _
      rw [halg, fieldChar_add]
    rw [h1]
    simp_rw [h2']
    rw [Finset.sum_comm]
    have hinner : ∀ k : F,
        (∑ m : F, fieldChar F (a * k ^ 2 + c * k) * fieldChar F ((2 * a * k) * m)) =
        if k = 0 then (Fintype.card F : ℂ) else 0 := by
      intro k
      rw [← Finset.mul_sum, sum_fieldChar_mul F (2 * a * k)]
      have hiff : 2 * a * k = 0 ↔ k = 0 := by
        constructor
        · intro h0
          have h2a : (2 : F) * a ≠ 0 := mul_ne_zero h2 ha
          exact (mul_eq_zero.mp h0).resolve_left h2a
        · rintro rfl; simp
      by_cases hk : k = 0
      · subst hk
        simp [fieldChar_zero]
      · have hne : 2 * a * k ≠ 0 := fun h0 => hk (hiff.mp h0)
        simp [hk, hne]
    simp_rw [hinner]
    simp
  have hns : ((Complex.normSq S : ℝ) : ℂ) = star S * S := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj]
  have hC : ((Complex.normSq S : ℝ) : ℂ) = ((Fintype.card F : ℝ) : ℂ) := by
    rw [hns, hprod]
    norm_cast
  exact_mod_cast hC

/-- **Appendix A, Eq. (A1) of `0812.0636v1`**: the explicit odd prime-power Galois-field MUB
`|φ_c^{(b)}⟩ = (1/√d) ∑_{n ∈ F} ω_p^{tr((b/2) n² + c n)} |n⟩` packaged as `MubData F`. -/
public noncomputable def galoisMUB : MubData F where
  amp b c n := ((Real.sqrt (Fintype.card F) : ℝ) : ℂ)⁻¹ *
    fieldChar F ((2 : F)⁻¹ * b * n ^ 2 + c * n)

/-- **Verification of Appendix A Eq. (A1) (`IsMUB (galoisMUB F)`)**:
for every finite field `F` of odd characteristic (`2 ≠ 0` in `F`, i.e., `|F| = p^n` with `p`
an odd prime), `galoisMUB F` satisfies all MUB axioms Eqs. (2.1)–(2.3). Consequently, all
two-particle theorems of `PartialMUB.lean` (Eqs. (2.7)–(2.9)) hold for every odd prime power. -/
public theorem galoisMUB_isMUB (h2 : (2 : F) ≠ 0) : IsMUB (galoisMUB F) := by
  have hd_pos : 0 < Fintype.card F := Fintype.card_pos_iff.mpr ⟨0⟩
  have hsqrt_sq : ((Real.sqrt (Fintype.card F) : ℝ) : ℂ) *
      ((Real.sqrt (Fintype.card F) : ℝ) : ℂ) = (Fintype.card F : ℂ) := by
    norm_cast
    exact Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hinv_sq : ((Real.sqrt (Fintype.card F) : ℝ) : ℂ)⁻¹ *
      ((Real.sqrt (Fintype.card F) : ℝ) : ℂ)⁻¹ = (Fintype.card F : ℂ)⁻¹ := by
    rw [← mul_inv, hsqrt_sq]
  have hstar_inv : star (((Real.sqrt (Fintype.card F) : ℝ) : ℂ)⁻¹) =
      ((Real.sqrt (Fintype.card F) : ℝ) : ℂ)⁻¹ := by
    simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b c n
    simp only [galoisMUB, star_mul', hstar_inv]
    calc ((Real.sqrt (Fintype.card F) : ℝ) : ℂ)⁻¹ *
            fieldChar F ((2 : F)⁻¹ * b * n ^ 2 + c * n) *
            (((Real.sqrt (Fintype.card F) : ℝ) : ℂ)⁻¹ *
              star (fieldChar F ((2 : F)⁻¹ * b * n ^ 2 + c * n)))
        = (((Real.sqrt (Fintype.card F) : ℝ) : ℂ)⁻¹ *
            ((Real.sqrt (Fintype.card F) : ℝ) : ℂ)⁻¹) *
            (fieldChar F ((2 : F)⁻¹ * b * n ^ 2 + c * n) *
              star (fieldChar F ((2 : F)⁻¹ * b * n ^ 2 + c * n))) := by ring
      _ = (Fintype.card F : ℂ)⁻¹ := by rw [hinv_sq, fieldChar_mul_star, mul_one]
  · intro b c c'
    have hterm : ∀ n : F, star ((galoisMUB F).amp b c n) * (galoisMUB F).amp b c' n =
        (Fintype.card F : ℂ)⁻¹ * fieldChar F ((c' - c) * n) := by
      intro n
      simp only [galoisMUB, star_mul', hstar_inv]
      have hchi : star (fieldChar F ((2 : F)⁻¹ * b * n ^ 2 + c * n)) *
          fieldChar F ((2 : F)⁻¹ * b * n ^ 2 + c' * n) =
          fieldChar F ((c' - c) * n) := by
        rw [← fieldChar_neg, ← fieldChar_add]
        congr 1; ring
      calc ((Real.sqrt (Fintype.card F) : ℝ) : ℂ)⁻¹ *
              star (fieldChar F ((2 : F)⁻¹ * b * n ^ 2 + c * n)) *
              (((Real.sqrt (Fintype.card F) : ℝ) : ℂ)⁻¹ *
                fieldChar F ((2 : F)⁻¹ * b * n ^ 2 + c' * n))
          = (((Real.sqrt (Fintype.card F) : ℝ) : ℂ)⁻¹ *
              ((Real.sqrt (Fintype.card F) : ℝ) : ℂ)⁻¹) *
              (star (fieldChar F ((2 : F)⁻¹ * b * n ^ 2 + c * n)) *
                fieldChar F ((2 : F)⁻¹ * b * n ^ 2 + c' * n)) := by ring
        _ = (Fintype.card F : ℂ)⁻¹ * fieldChar F ((c' - c) * n) := by rw [hinv_sq, hchi]
    simp_rw [hterm]
    rw [← Finset.mul_sum, sum_fieldChar_mul F (c' - c)]
    by_cases hcc : c = c'
    · subst hcc
      simp only [sub_self, ↓reduceIte]
      exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hd_pos.ne')
    · have hne : c' - c ≠ 0 := sub_ne_zero.mpr (Ne.symm hcc)
      simp [hcc, hne]
  · intro b n n'
    have hterm : ∀ c : F, (galoisMUB F).amp b c n * star ((galoisMUB F).amp b c n') =
        ((Fintype.card F : ℂ)⁻¹ * fieldChar F ((2 : F)⁻¹ * b * (n ^ 2 - n' ^ 2))) *
          fieldChar F ((n - n') * c) := by
      intro c
      simp only [galoisMUB, star_mul', hstar_inv]
      have hchi : fieldChar F ((2 : F)⁻¹ * b * n ^ 2 + c * n) *
          star (fieldChar F ((2 : F)⁻¹ * b * n' ^ 2 + c * n')) =
          fieldChar F ((2 : F)⁻¹ * b * (n ^ 2 - n' ^ 2)) * fieldChar F ((n - n') * c) := by
        rw [← fieldChar_neg, ← fieldChar_add, ← fieldChar_add]
        congr 1; ring
      calc ((Real.sqrt (Fintype.card F) : ℝ) : ℂ)⁻¹ *
              fieldChar F ((2 : F)⁻¹ * b * n ^ 2 + c * n) *
              (((Real.sqrt (Fintype.card F) : ℝ) : ℂ)⁻¹ *
                star (fieldChar F ((2 : F)⁻¹ * b * n' ^ 2 + c * n')))
          = (((Real.sqrt (Fintype.card F) : ℝ) : ℂ)⁻¹ *
              ((Real.sqrt (Fintype.card F) : ℝ) : ℂ)⁻¹) *
              (fieldChar F ((2 : F)⁻¹ * b * n ^ 2 + c * n) *
                star (fieldChar F ((2 : F)⁻¹ * b * n' ^ 2 + c * n'))) := by ring
        _ = ((Fintype.card F : ℂ)⁻¹ * fieldChar F ((2 : F)⁻¹ * b * (n ^ 2 - n' ^ 2))) *
              fieldChar F ((n - n') * c) := by rw [hinv_sq, hchi]; ring
    simp_rw [hterm]
    rw [← Finset.mul_sum, sum_fieldChar_mul F (n - n')]
    by_cases hnn : n = n'
    · subst hnn
      simp only [sub_self, mul_zero, fieldChar_zero, mul_one, ↓reduceIte]
      exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hd_pos.ne')
    · have hne : n - n' ≠ 0 := sub_ne_zero.mpr hnn
      simp [hnn, hne]
  · intro b b' hbb c c'
    have hterm : ∀ n : F, star ((galoisMUB F).amp b c n) * (galoisMUB F).amp b' c' n =
        (Fintype.card F : ℂ)⁻¹ *
          fieldChar F (((2 : F)⁻¹ * (b' - b)) * n ^ 2 + (c' - c) * n) := by
      intro n
      simp only [galoisMUB, star_mul', hstar_inv]
      have hchi : star (fieldChar F ((2 : F)⁻¹ * b * n ^ 2 + c * n)) *
          fieldChar F ((2 : F)⁻¹ * b' * n ^ 2 + c' * n) =
          fieldChar F (((2 : F)⁻¹ * (b' - b)) * n ^ 2 + (c' - c) * n) := by
        rw [← fieldChar_neg, ← fieldChar_add]
        congr 1; ring
      calc ((Real.sqrt (Fintype.card F) : ℝ) : ℂ)⁻¹ *
              star (fieldChar F ((2 : F)⁻¹ * b * n ^ 2 + c * n)) *
              (((Real.sqrt (Fintype.card F) : ℝ) : ℂ)⁻¹ *
                fieldChar F ((2 : F)⁻¹ * b' * n ^ 2 + c' * n))
          = (((Real.sqrt (Fintype.card F) : ℝ) : ℂ)⁻¹ *
              ((Real.sqrt (Fintype.card F) : ℝ) : ℂ)⁻¹) *
              (star (fieldChar F ((2 : F)⁻¹ * b * n ^ 2 + c * n)) *
                fieldChar F ((2 : F)⁻¹ * b' * n ^ 2 + c' * n)) := by ring
        _ = (Fintype.card F : ℂ)⁻¹ *
              fieldChar F (((2 : F)⁻¹ * (b' - b)) * n ^ 2 + (c' - c) * n) := by rw [hinv_sq, hchi]
    simp_rw [hterm]
    rw [← Finset.mul_sum, map_mul]
    have ha_ne : (2 : F)⁻¹ * (b' - b) ≠ 0 :=
      mul_ne_zero (inv_ne_zero h2) (sub_ne_zero.mpr (Ne.symm hbb))
    rw [normSq_quadratic_fieldChar_sum F h2 ha_ne (c' - c)]
    have hns_inv : Complex.normSq ((Fintype.card F : ℂ)⁻¹) = ((Fintype.card F : ℝ) ^ 2)⁻¹ := by
      rw [map_inv₀, Complex.normSq_natCast, sq]
    rw [hns_inv]
    have hd_ne : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    field_simp [hd_ne]

/-- **Appendix A, Eq. (A3) of `0812.0636v1`** (p. 4):
projecting particle 1 of the two-particle entangled state `|Φ_c^{(b)}⟩ = twoPart (galoisMUB F) b c 0`
(Eq. (A2)) onto `|φ_{c₁}^{(b₁)}⟩` leaves particle 2 in `(1/√d) |φ_{c₂}^{(b₂)}⟩` with
`b₁ + b₂ = b` and `c₁ + c₂ = c`. -/
public theorem galoisTwoPart_proj (b b₁ b₂ c c₁ c₂ : F)
    (hb : b₁ + b₂ = b) (hc : c₁ + c₂ = c) (m : F) :
    (∑ n : F, star ((galoisMUB F).amp b₁ c₁ n) * twoPart (galoisMUB F) b c 0 n m) =
      ((Real.sqrt (Fintype.card F) : ℝ) : ℂ)⁻¹ * (galoisMUB F).amp b₂ c₂ m := by
  have hterm : ∀ n : F,
      star ((galoisMUB F).amp b₁ c₁ n) * twoPart (galoisMUB F) b c 0 n m =
      if n = m then star ((galoisMUB F).amp b₁ c₁ m) * (galoisMUB F).amp b c m else 0 := by
    intro n
    by_cases hnm : n = m
    · subst hnm; simp [twoPart]
    · simp [twoPart, hnm, Ne.symm hnm]
  rw [Finset.sum_congr rfl fun n _ => hterm n]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, galoisMUB, star_mul']
  have hstar_inv : star (((Real.sqrt (Fintype.card F) : ℝ) : ℂ)⁻¹) =
      ((Real.sqrt (Fintype.card F) : ℝ) : ℂ)⁻¹ := by simp
  rw [hstar_inv]
  have hchi : star (fieldChar F ((2 : F)⁻¹ * b₁ * m ^ 2 + c₁ * m)) *
      fieldChar F ((2 : F)⁻¹ * b * m ^ 2 + c * m) =
      fieldChar F ((2 : F)⁻¹ * b₂ * m ^ 2 + c₂ * m) := by
    rw [← fieldChar_neg, ← fieldChar_add]
    congr 1
    rw [← hb, ← hc]
    ring
  calc ((Real.sqrt (Fintype.card F) : ℝ) : ℂ)⁻¹ *
          star (fieldChar F ((2 : F)⁻¹ * b₁ * m ^ 2 + c₁ * m)) *
          (((Real.sqrt (Fintype.card F) : ℝ) : ℂ)⁻¹ *
            fieldChar F ((2 : F)⁻¹ * b * m ^ 2 + c * m))
      = ((Real.sqrt (Fintype.card F) : ℝ) : ℂ)⁻¹ *
          (((Real.sqrt (Fintype.card F) : ℝ) : ℂ)⁻¹ *
            (star (fieldChar F ((2 : F)⁻¹ * b₁ * m ^ 2 + c₁ * m)) *
              fieldChar F ((2 : F)⁻¹ * b * m ^ 2 + c * m))) := by ring
    _ = ((Real.sqrt (Fintype.card F) : ℝ) : ℂ)⁻¹ *
          (((Real.sqrt (Fintype.card F) : ℝ) : ℂ)⁻¹ *
            fieldChar F ((2 : F)⁻¹ * b₂ * m ^ 2 + c₂ * m)) := by rw [hchi]

end GaloisFieldMUB

/-! ### Part 2: Odd-prime MUB, Schwinger operators, and Sec. II Eqs. (2.1)–(2.11) -/

section OddPrimeSchwinger

variable (p : ℕ) [Fact p.Prime]

private lemma two_ne_zero_zmod (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h0
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
  have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
  have hge : 2 ≤ p := (Fact.out : p.Prime).two_le
  exact hp2 (le_antisymm hle hge)

/-- **Sec. II, Eq. (2.1) of `0812.0636v1`**: the explicit odd-prime MUB
`|φ_c^{(b)}⟩ = (1/√p) ∑_{n ∈ ZMod p} ω^{(b/2) n (n - 1) - c n} |n⟩`. -/
public noncomputable def primeMUB : MubData (ZMod p) where
  amp b c n := ((Real.sqrt (p : ℝ) : ℝ) : ℂ)⁻¹ *
    zmodRootOfUnity p ((2 : ZMod p)⁻¹ * b * n * (n - 1) - c * n)

/-- Verification that `primeMUB p` satisfies `IsMUB` for every odd prime `p`
(Sec. II, Eqs. (2.1)–(2.3)). -/
public theorem primeMUB_isMUB (hp2 : p ≠ 2) : IsMUB (primeMUB p) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod p hp2
  have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  have hchar : ringChar (ZMod p) = p := ZMod.ringChar_zmod_n p
  have : CharP (ZMod p) (ringChar (ZMod p)) := ringChar.charP (ZMod p)
  let : Algebra (ZMod (ringChar (ZMod p))) (ZMod p) :=
    ZMod.algebra (ZMod p) (ringChar (ZMod p))
  have hgalois : IsMUB (galoisMUB (ZMod p)) := galoisMUB_isMUB (ZMod p) h2
  have htr_zmod : ∀ y : ZMod p, fieldChar (ZMod p) y = zmodRootOfUnity p y := by
    intro y
    have htr_self : ∀ (q : ℕ) [Fact q.Prime] (instA : Algebra (ZMod q) (ZMod p)) (h : q = p)
        (z : ZMod p),
        zmodRootOfUnity q (@Algebra.trace (ZMod q) (ZMod p) _ _ instA z) = zmodRootOfUnity p z := by
      intro q _ instA hq z
      subst hq
      obtain rfl : instA = Algebra.id (ZMod q) := Subsingleton.elim _ _
      simp [Algebra.trace_self]
    have : Fact (ringChar (ZMod p)).Prime := ⟨by rw [hchar]; exact Fact.out⟩
    exact htr_self (ringChar (ZMod p)) _ hchar y
  have hamp : ∀ b c n : ZMod p,
      (primeMUB p).amp b c n =
        (galoisMUB (ZMod p)).amp b (-c - (2 : ZMod p)⁻¹ * b) n := by
    intro b c n
    simp only [primeMUB, galoisMUB, hcard, htr_zmod]
    congr 2
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b c n
    rw [hamp]
    exact hgalois.1 b (-c - (2 : ZMod p)⁻¹ * b) n
  · intro b c c'
    simp_rw [hamp]
    have h := hgalois.2.1 b (-c - (2 : ZMod p)⁻¹ * b) (-c' - (2 : ZMod p)⁻¹ * b)
    have hiff : (-c - (2 : ZMod p)⁻¹ * b = -c' - (2 : ZMod p)⁻¹ * b) ↔ c = c' := by
      constructor
      · intro heq; linear_combination -heq
      · rintro rfl; rfl
    simpa [hiff] using h
  · intro b n n'
    simp_rw [hamp]
    let e : ZMod p ≃ ZMod p :=
      { toFun := fun c => -c - (2 : ZMod p)⁻¹ * b
        invFun := fun y => -y - (2 : ZMod p)⁻¹ * b
        left_inv := fun c => by ring
        right_inv := fun y => by ring }
    have hsum : (∑ c : ZMod p, (galoisMUB (ZMod p)).amp b (e c) n *
          star ((galoisMUB (ZMod p)).amp b (e c) n')) =
        ∑ c : ZMod p, (galoisMUB (ZMod p)).amp b c n *
          star ((galoisMUB (ZMod p)).amp b c n') :=
      Equiv.sum_comp e (fun c => (galoisMUB (ZMod p)).amp b c n *
        star ((galoisMUB (ZMod p)).amp b c n'))
    rw [show (∑ c : ZMod p, (galoisMUB (ZMod p)).amp b (-c - (2 : ZMod p)⁻¹ * b) n *
        star ((galoisMUB (ZMod p)).amp b (-c - (2 : ZMod p)⁻¹ * b) n')) =
        ∑ c : ZMod p, (galoisMUB (ZMod p)).amp b (e c) n *
        star ((galoisMUB (ZMod p)).amp b (e c) n') from rfl, hsum]
    exact hgalois.2.2.1 b n n'
  · intro b b' hbb c c'
    simp_rw [hamp]
    exact hgalois.2.2.2 b b' hbb (-c - (2 : ZMod p)⁻¹ * b) (-c' - (2 : ZMod p)⁻¹ * b')

/-- **Schwinger shift operator `X`** (Eq. (2.4)): `X |n⟩ = |n + 1⟩`, i.e., `X_{m, n} = δ_{m, n + 1}`. -/
public def schwingerX : Matrix (ZMod p) (ZMod p) ℂ :=
  Matrix.of fun m n => if m = n + 1 then 1 else 0

/-- **Schwinger clock operator `Z`** (Eq. (2.4)): `Z |n⟩ = ω^n |n⟩`. -/
public noncomputable def schwingerZ : Matrix (ZMod p) (ZMod p) ℂ :=
  Matrix.diagonal fun n => zmodRootOfUnity p n

/-- **Schwinger MUB operator `X Z^b`** (Eq. (2.5)): `(X Z^b)_{m, n} = δ_{m, n + 1} ω^{b n}`. -/
public noncomputable def schwingerXZPow (b : ZMod p) : Matrix (ZMod p) (ZMod p) ℂ :=
  Matrix.of fun m n => if m = n + 1 then zmodRootOfUnity p (b * n) else 0

/-- `schwingerXZPow b` equals `X * diag(n ↦ ω^{b n})`. -/
public theorem schwingerXZPow_eq_mul_diag (b : ZMod p) :
    schwingerXZPow p b = schwingerX p * Matrix.diagonal (fun n => zmodRootOfUnity p (b * n)) := by
  ext m n
  simp [schwingerXZPow, schwingerX, Matrix.mul_diagonal]

/-- **Weyl commutation relation for Schwinger operators** (Sec. II & Footnote [14]):
`Z * X = ω • (X * Z)` and `(X Z^{b₁}) * (X Z^{b₁'}) = ω^{b₁ - b₁'} • ((X Z^{b₁'}) * (X Z^{b₁}))`. -/
public theorem schwingerZ_mul_X :
    schwingerZ p * schwingerX p = zmodRootOfUnity p 1 • (schwingerX p * schwingerZ p) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  ext m n
  simp only [schwingerZ, schwingerX, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply,
    Matrix.smul_apply, smul_eq_mul]
  by_cases h : m = n + 1
  · subst h
    simp only [↓reduceIte, mul_one, one_mul]
    rw [zmodRootOfUnity_add, mul_comm]
  · simp [h]

public theorem schwingerXZPow_weyl_comm (b₁ b₂ : ZMod p) :
    schwingerXZPow p b₁ * schwingerXZPow p b₂ =
      zmodRootOfUnity p (b₁ - b₂) • (schwingerXZPow p b₂ * schwingerXZPow p b₁) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  ext m n
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
  have h11 : n + 1 + 1 = n + 2 := by ring
  have hlhs : ∀ k : ZMod p,
      schwingerXZPow p b₁ m k * schwingerXZPow p b₂ k n =
      if k = n + 1 then (if m = n + 2 then zmodRootOfUnity p (b₁ * (n + 1) + b₂ * n) else 0)
      else 0 := by
    intro k
    by_cases hk : k = n + 1
    · subst hk
      simp only [schwingerXZPow, Matrix.of_apply, h11, ↓reduceIte]
      by_cases hm : m = n + 2
      · simp [hm, zmodRootOfUnity_add]
      · simp [hm]
    · simp [schwingerXZPow, hk]
  have hrhs : ∀ k : ZMod p,
      schwingerXZPow p b₂ m k * schwingerXZPow p b₁ k n =
      if k = n + 1 then (if m = n + 2 then zmodRootOfUnity p (b₂ * (n + 1) + b₁ * n) else 0)
      else 0 := by
    intro k
    by_cases hk : k = n + 1
    · subst hk
      simp only [schwingerXZPow, Matrix.of_apply, h11, ↓reduceIte]
      by_cases hm : m = n + 2
      · simp [hm, zmodRootOfUnity_add]
      · simp [hm]
    · simp [schwingerXZPow, hk]
  rw [Finset.sum_congr rfl (fun k _ => hlhs k), Finset.sum_congr rfl (fun k _ => hrhs k)]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases hm : m = n + 2
  · simp only [hm, ↓reduceIte, ← zmodRootOfUnity_add]
    congr 1; ring
  · simp [hm]

/-- **Eq. (2.5) eigenvector equation of `0812.0636v1`** (p. 2):
`(X Z^b) |φ_c^{(b)}⟩ = ω^c |φ_c^{(b)}⟩` for every odd prime `p` and `b, c ∈ ZMod p`. -/
public theorem schwingerXZPow_mulVec_primeMUB (hp2 : p ≠ 2) (b c : ZMod p) :
    (schwingerXZPow p b).mulVec ((primeMUB p).amp b c) =
      zmodRootOfUnity p c • ((primeMUB p).amp b c) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod p hp2
  ext m
  rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  have hterm : ∀ n : ZMod p,
      schwingerXZPow p b m n * (primeMUB p).amp b c n =
      if n = m - 1 then zmodRootOfUnity p (b * (m - 1)) * (primeMUB p).amp b c (m - 1) else 0 := by
    intro n
    by_cases hnm : n = m - 1
    · subst hnm
      have hm1 : m - 1 + 1 = m := sub_add_cancel m 1
      simp only [schwingerXZPow, Matrix.of_apply, hm1, ↓reduceIte]
    · have hm : m ≠ n + 1 := fun h => hnm (by linear_combination -h)
      simp [schwingerXZPow, hnm, hm]
  rw [Finset.sum_congr rfl fun n _ => hterm n]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, primeMUB]
  calc zmodRootOfUnity p (b * (m - 1)) *
          (((Real.sqrt (p : ℝ) : ℝ) : ℂ)⁻¹ *
            zmodRootOfUnity p ((2 : ZMod p)⁻¹ * b * (m - 1) * (m - 1 - 1) - c * (m - 1)))
      = ((Real.sqrt (p : ℝ) : ℝ) : ℂ)⁻¹ *
          (zmodRootOfUnity p (b * (m - 1)) *
            zmodRootOfUnity p ((2 : ZMod p)⁻¹ * b * (m - 1) * (m - 1 - 1) - c * (m - 1))) := by
        ring
    _ = ((Real.sqrt (p : ℝ) : ℝ) : ℂ)⁻¹ *
          zmodRootOfUnity p (c + ((2 : ZMod p)⁻¹ * b * m * (m - 1) - c * m)) := by
        rw [← zmodRootOfUnity_add]
        congr 2
        have h2inv : (2 : ZMod p)⁻¹ * 2 = 1 := inv_mul_cancel₀ h2
        linear_combination -b * (m - 1) * h2inv
    _ = zmodRootOfUnity p c *
          (((Real.sqrt (p : ℝ) : ℝ) : ℂ)⁻¹ *
            zmodRootOfUnity p ((2 : ZMod p)⁻¹ * b * m * (m - 1) - c * m)) := by
        rw [zmodRootOfUnity_add]; ring

/-- **Eq. (2.5) spectral decomposition of `X Z^b`** (p. 2):
`X Z^b = ∑_{c ∈ ZMod p} ω^c |φ_c^{(b)}⟩⟨φ_c^{(b)}|`. -/
public theorem schwingerXZPow_spectral_decomp (hp2 : p ≠ 2) (b : ZMod p) :
    schwingerXZPow p b =
      Matrix.of fun m n =>
        ∑ c : ZMod p, zmodRootOfUnity p c *
          (primeMUB p).amp b c m * star ((primeMUB p).amp b c n) := by
  have hmub := primeMUB_isMUB p hp2
  ext m n
  simp only [Matrix.of_apply]
  have h1 : ∀ c : ZMod p,
      zmodRootOfUnity p c * (primeMUB p).amp b c m =
      ∑ k : ZMod p, schwingerXZPow p b m k * (primeMUB p).amp b c k := fun c => by
    have hv := congrFun (schwingerXZPow_mulVec_primeMUB p hp2 b c) m
    simpa [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using hv.symm
  simp_rw [h1, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hcomp : ∀ k : ZMod p,
      (∑ c : ZMod p, schwingerXZPow p b m k * (primeMUB p).amp b c k *
        star ((primeMUB p).amp b c n)) =
      if k = n then schwingerXZPow p b m n else 0 := by
    intro k
    have hfac : (∑ c : ZMod p, schwingerXZPow p b m k * (primeMUB p).amp b c k *
        star ((primeMUB p).amp b c n)) =
        schwingerXZPow p b m k *
          ∑ c : ZMod p, (primeMUB p).amp b c k * star ((primeMUB p).amp b c n) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => by ring
    rw [hfac, hmub.2.2.1 b k n]
    by_cases hkn : k = n
    · subst hkn; simp
    · simp [hkn]
  rw [Finset.sum_congr rfl fun k _ => hcomp k]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Unitarity of the Schwinger MUB operator `X Z^b`. -/
public theorem schwingerXZPow_unitary (b : ZMod p) :
    (schwingerXZPow p b)ᴴ * schwingerXZPow p b = 1 ∧
    schwingerXZPow p b * (schwingerXZPow p b)ᴴ = 1 := by
  constructor
  · ext m n
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hterm : ∀ k : ZMod p,
        (schwingerXZPow p b)ᴴ m k * schwingerXZPow p b k n =
        if k = m + 1 then (if m = n then 1 else 0) else 0 := by
      intro k
      simp only [Matrix.conjTranspose_apply, schwingerXZPow, Matrix.of_apply]
      by_cases hk : k = m + 1
      · subst hk
        by_cases hmn : m = n
        · subst hmn
          simp only [↓reduceIte]
          rw [mul_comm]
          exact zmodRootOfUnity_mul_star _
        · have hne : m + 1 ≠ n + 1 := fun h => hmn (add_right_cancel h)
          simp [hmn, hne]
      · simp [hk]
    rw [Finset.sum_congr rfl fun k _ => hterm k]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · ext m n
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hterm : ∀ k : ZMod p,
        schwingerXZPow p b m k * (schwingerXZPow p b)ᴴ k n =
        if k = m - 1 then (if m = n then 1 else 0) else 0 := by
      intro k
      simp only [Matrix.conjTranspose_apply, schwingerXZPow, Matrix.of_apply]
      by_cases hk : k = m - 1
      · subst hk
        have hm1 : m - 1 + 1 = m := sub_add_cancel m 1
        rw [hm1]
        by_cases hmn : m = n
        · subst hmn
          simp only [↓reduceIte]
          exact zmodRootOfUnity_mul_star _
        · simp [hmn, Ne.symm hmn]
      · have hm1 : m ≠ k + 1 := fun h => hk (by linear_combination -h)
        simp [hk, hm1]
    rw [Finset.sum_congr rfl fun k _ => hterm k]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- **Eq. (2.6) of `0812.0636v1`**: `M₁ = X Z^b + (X Z^b)ᴴ` and `M₂ = i (X Z^b - (X Z^b)ᴴ)`
are Hermitian and commute. -/
public theorem schwinger_M1_M2_hermitian_commute (b : ZMod p) :
    let U : Matrix (ZMod p) (ZMod p) ℂ := schwingerXZPow p b
    let M₁ : Matrix (ZMod p) (ZMod p) ℂ := U + Uᴴ
    let M₂ : Matrix (ZMod p) (ZMod p) ℂ := Complex.I • (U - Uᴴ)
    M₁.IsHermitian ∧ M₂.IsHermitian ∧ M₁ * M₂ = M₂ * M₁ := by
  intro U M₁ M₂
  obtain ⟨hU1, hU2⟩ := schwingerXZPow_unitary p b
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.IsHermitian]
    simp [M₁, Matrix.conjTranspose_add, add_comm]
  · rw [Matrix.IsHermitian]
    simp only [M₂, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_conjTranspose, RCLike.star_def, Complex.conj_I]
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  · simp only [M₁, M₂, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add,
      Matrix.mul_add, hU1, hU2]
    abel

/-- **Two-particle eigenvalue equation on p. 2 of `0812.0636v1`**:
for `b₁ + b₂ = b`, the state `|Φ_{c,s}^{(b)}⟩` of Eq. (2.7) is an eigenstate of
`X Z^{b₁} ⊗ X Z^{b₂}` with exact eigenvalue `ω^{c + b₂ s}`.
In matrix representation `Ψ_{n,m} = ⟨n, m | Φ⟩`, `(A ⊗ U) |Φ⟩` corresponds to `A * Φ * Uᵀ`. -/
public theorem twoPart_primeMUB_eigenstate (hp2 : p ≠ 2) (b b₁ b₂ c s : ZMod p)
    (hb : b₁ + b₂ = b) :
    schwingerXZPow p b₁ * twoPart (primeMUB p) b c s * (schwingerXZPow p b₂)ᵀ =
      zmodRootOfUnity p (c + b₂ * s) • twoPart (primeMUB p) b c s := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod p hp2
  ext m₁ m₂
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  have hrow : ∀ k : ZMod p,
      (schwingerXZPow p b₁ * twoPart (primeMUB p) b c s) m₁ k =
      if k = m₁ - 1 + s then
        zmodRootOfUnity p (b₁ * (m₁ - 1)) * (primeMUB p).amp b c (m₁ - 1)
      else 0 := by
    intro k
    rw [Matrix.mul_apply]
    have ht : ∀ n : ZMod p,
        schwingerXZPow p b₁ m₁ n * twoPart (primeMUB p) b c s n k =
        if n = m₁ - 1 then
          (if k = m₁ - 1 + s then
            zmodRootOfUnity p (b₁ * (m₁ - 1)) * (primeMUB p).amp b c (m₁ - 1)
          else 0)
        else 0 := by
      intro n
      by_cases hn : n = m₁ - 1
      · subst hn
        have hm1 : m₁ - 1 + 1 = m₁ := sub_add_cancel m₁ 1
        simp only [schwingerXZPow, Matrix.of_apply, hm1, ↓reduceIte, twoPart]
        split_ifs <;> simp
      · have hm1 : m₁ ≠ n + 1 := fun h => hn (by linear_combination -h)
        simp [schwingerXZPow, hn, hm1]
    rw [Finset.sum_congr rfl fun n _ => ht n]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [hrow]
  have hcol : ∀ k : ZMod p,
      (if k = m₁ - 1 + s then
        zmodRootOfUnity p (b₁ * (m₁ - 1)) * (primeMUB p).amp b c (m₁ - 1)
       else 0) * (schwingerXZPow p b₂)ᵀ k m₂ =
      if k = m₁ - 1 + s then
        (if m₂ = m₁ + s then
          zmodRootOfUnity p (b₁ * (m₁ - 1)) * (primeMUB p).amp b c (m₁ - 1) *
            zmodRootOfUnity p (b₂ * (m₁ - 1 + s))
         else 0)
      else 0 := by
    intro k
    by_cases hk : k = m₁ - 1 + s
    · subst hk
      have heq : m₁ - 1 + s + 1 = m₁ + s := by ring
      simp [schwingerXZPow, Matrix.transpose_apply, heq]
    · simp [hk]
  rw [Finset.sum_congr rfl fun k _ => hcol k]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases hm : m₂ = m₁ + s
  · simp only [hm, twoPart, ↓reduceIte, primeMUB]
    calc zmodRootOfUnity p (b₁ * (m₁ - 1)) *
            (((Real.sqrt (p : ℝ) : ℝ) : ℂ)⁻¹ *
              zmodRootOfUnity p ((2 : ZMod p)⁻¹ * b * (m₁ - 1) * (m₁ - 1 - 1) - c * (m₁ - 1))) *
            zmodRootOfUnity p (b₂ * (m₁ - 1 + s))
        = ((Real.sqrt (p : ℝ) : ℝ) : ℂ)⁻¹ *
            (zmodRootOfUnity p (b₁ * (m₁ - 1)) *
              zmodRootOfUnity p ((2 : ZMod p)⁻¹ * b * (m₁ - 1) * (m₁ - 1 - 1) - c * (m₁ - 1)) *
              zmodRootOfUnity p (b₂ * (m₁ - 1 + s))) := by ring
      _ = ((Real.sqrt (p : ℝ) : ℝ) : ℂ)⁻¹ *
            zmodRootOfUnity p ((c + b₂ * s) + ((2 : ZMod p)⁻¹ * b * m₁ * (m₁ - 1) - c * m₁)) := by
          rw [← zmodRootOfUnity_add, ← zmodRootOfUnity_add]
          congr 2
          have h2inv : (2 : ZMod p)⁻¹ * 2 = 1 := inv_mul_cancel₀ h2
          linear_combination (m₁ - 1) * hb - b * (m₁ - 1) * h2inv
      _ = zmodRootOfUnity p (c + b₂ * s) *
            (((Real.sqrt (p : ℝ) : ℝ) : ℂ)⁻¹ *
              zmodRootOfUnity p ((2 : ZMod p)⁻¹ * b * m₁ * (m₁ - 1) - c * m₁)) := by
          rw [zmodRootOfUnity_add]; ring
  · simp [twoPart, hm]

/-- **Sec. II, Eq. (2.11) of `0812.0636v1`** (p. 2):
projecting particle 1 of `|Φ_c^{(b)}⟩` (Eq. (2.10)) onto `|φ_{c₁}^{(b₁)}⟩` leaves particle 2
in `(1/√p) |φ_{c₂}^{(b₂)}⟩` with `b₁ + b₂ = b` and `c₁ + c₂ = c`. -/
public theorem primeTwoPart_proj (b b₁ b₂ c c₁ c₂ : ZMod p)
    (hb : b₁ + b₂ = b) (hc : c₁ + c₂ = c) (m : ZMod p) :
    (∑ n : ZMod p, star ((primeMUB p).amp b₁ c₁ n) * twoPart (primeMUB p) b c 0 n m) =
      ((Real.sqrt (p : ℝ) : ℝ) : ℂ)⁻¹ * (primeMUB p).amp b₂ c₂ m := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hterm : ∀ n : ZMod p,
      star ((primeMUB p).amp b₁ c₁ n) * twoPart (primeMUB p) b c 0 n m =
      if n = m then star ((primeMUB p).amp b₁ c₁ m) * (primeMUB p).amp b c m else 0 := by
    intro n
    by_cases hnm : n = m
    · subst hnm; simp [twoPart]
    · simp [twoPart, hnm, Ne.symm hnm]
  rw [Finset.sum_congr rfl fun n _ => hterm n]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, primeMUB, star_mul']
  have hstar_inv : star (((Real.sqrt (p : ℝ) : ℝ) : ℂ)⁻¹) =
      ((Real.sqrt (p : ℝ) : ℝ) : ℂ)⁻¹ := by simp
  rw [hstar_inv]
  have hchi : star (zmodRootOfUnity p ((2 : ZMod p)⁻¹ * b₁ * m * (m - 1) - c₁ * m)) *
      zmodRootOfUnity p ((2 : ZMod p)⁻¹ * b * m * (m - 1) - c * m) =
      zmodRootOfUnity p ((2 : ZMod p)⁻¹ * b₂ * m * (m - 1) - c₂ * m) := by
    rw [← zmodRootOfUnity_neg, ← zmodRootOfUnity_add]
    congr 1
    rw [← hb, ← hc]
    ring
  calc ((Real.sqrt (p : ℝ) : ℝ) : ℂ)⁻¹ *
          star (zmodRootOfUnity p ((2 : ZMod p)⁻¹ * b₁ * m * (m - 1) - c₁ * m)) *
          (((Real.sqrt (p : ℝ) : ℝ) : ℂ)⁻¹ *
            zmodRootOfUnity p ((2 : ZMod p)⁻¹ * b * m * (m - 1) - c * m))
      = ((Real.sqrt (p : ℝ) : ℝ) : ℂ)⁻¹ *
          (((Real.sqrt (p : ℝ) : ℝ) : ℂ)⁻¹ *
            (star (zmodRootOfUnity p ((2 : ZMod p)⁻¹ * b₁ * m * (m - 1) - c₁ * m)) *
              zmodRootOfUnity p ((2 : ZMod p)⁻¹ * b * m * (m - 1) - c * m))) := by ring
    _ = ((Real.sqrt (p : ℝ) : ℝ) : ℂ)⁻¹ *
          (((Real.sqrt (p : ℝ) : ℝ) : ℂ)⁻¹ *
            zmodRootOfUnity p ((2 : ZMod p)⁻¹ * b₂ * m * (m - 1) - c₂ * m)) := by rw [hchi]

/-- **Clarification / erratum witness for p. 2 of `0812.0636v1`**:
contrary to the remark "Note that for an odd dimension `d`, `b₁` is always different from `b₂`",
in odd prime dimension `p` (where `2` is invertible in `ZMod p`), for every `b ∈ ZMod p` there
exists a unique `b₁ = 2⁻¹ * b` such that `b₁ + b₁ = b`, i.e., `b₁ = b₂`. -/
public theorem odd_prime_equal_basis_label_exists (hp2 : p ≠ 2) (b : ZMod p) :
    ∃! b₁ : ZMod p, b₁ + b₁ = b := by
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod p hp2
  refine ⟨(2 : ZMod p)⁻¹ * b, ?_, ?_⟩
  · calc (2 : ZMod p)⁻¹ * b + (2 : ZMod p)⁻¹ * b = (2 : ZMod p) * (2 : ZMod p)⁻¹ * b := by ring
      _ = b := by rw [mul_inv_cancel₀ h2, one_mul]
  · intro y hy
    have hmul : (2 : ZMod p) * y = b := by linear_combination hy
    calc y = (2 : ZMod p)⁻¹ * ((2 : ZMod p) * y) := by rw [← mul_assoc, inv_mul_cancel₀ h2, one_mul]
      _ = (2 : ZMod p)⁻¹ * b := by rw [hmul]

end OddPrimeSchwinger

/-! ### Part 3: Footnote [14] (pp. 4–5) — Entanglement from Weyl-commuting tensor operators -/

section Footnote14Entanglement

variable {α β : Type*} [Fintype α] [Fintype β]

/-- **Footnote [14] commutation lemma (pp. 4–5)**:
if `A * B = a • (B * A)`, `U * V = u • (V * U)`, and `a * u = 1`, then `A ⊗ U` commutes
with `B ⊗ V`. -/
public theorem kronecker_commute_of_weyl
    (A B : Matrix α α ℂ) (U V : Matrix β β ℂ) {a u : ℂ}
    (hAB : A * B = a • (B * A)) (hUV : U * V = u • (V * U)) (hau : a * u = 1) :
    (A ⊗ₖ U) * (B ⊗ₖ V) = (B ⊗ₖ V) * (A ⊗ₖ U) := by
  rw [← Matrix.mul_kronecker_mul, hAB, hUV, Matrix.smul_kronecker, Matrix.kronecker_smul,
    smul_smul, hau, one_smul, Matrix.mul_kronecker_mul]

/-- **Footnote [14] entanglement theorem (pp. 4–5)**:
if `A * B = a • (B * A)` with `a ≠ 1`, then no nonzero product state `Ψ = x ⊗ y`
(`Ψ i j = x i * y j`, `x ≠ 0`, `y ≠ 0`) can be a common eigenstate of `A ⊗ U` and `B ⊗ V`
(represented on bipartite amplitude matrices by `Ψ ↦ A * Ψ * Uᵀ` and `Ψ ↦ B * Ψ * Vᵀ`) with
nonzero eigenvalues `lam ≠ 0, μ ≠ 0`. -/
public theorem common_eigenstate_not_product_of_weyl
    (A B : Matrix α α ℂ) (U V : Matrix β β ℂ) {a lam μ : ℂ}
    (hAB : A * B = a • (B * A)) (ha : a ≠ 1) (hlam : lam ≠ 0) (hμ : μ ≠ 0)
    (x : α → ℂ) (y : β → ℂ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h1 : A * Matrix.of (fun i j => x i * y j) * Uᵀ = lam • Matrix.of (fun i j => x i * y j))
    (h2 : B * Matrix.of (fun i j => x i * y j) * Vᵀ = μ • Matrix.of (fun i j => x i * y j)) :
    False := by
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : β, y j₀ ≠ 0 := Function.ne_iff.mp hy
  have hact : ∀ (M : Matrix α α ℂ) (W : Matrix β β ℂ) (i : α) (j : β),
      (M * Matrix.of (fun r s => x r * y s) * Wᵀ) i j =
      (M.mulVec x i) * (W.mulVec y j) := by
    intro M W i j
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct]
    calc ∑ s : β, (∑ r : α, M i r * (x r * y s)) * W j s
        = ∑ s : β, ((∑ r : α, M i r * x r) * y s) * W j s := by
          refine Finset.sum_congr rfl fun s _ => ?_
          congr 1
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ => by ring
      _ = (∑ r : α, M i r * x r) * ∑ s : β, W j s * y s := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => by ring
  have h1' : ∀ i : α, (A.mulVec x i) * (U.mulVec y j₀) = lam * (x i * y j₀) := fun i => by
    have he := congrFun (congrFun h1 i) j₀
    rw [hact] at he
    simpa [Matrix.smul_apply, smul_eq_mul] using he
  have h2' : ∀ i : α, (B.mulVec x i) * (V.mulVec y j₀) = μ * (x i * y j₀) := fun i => by
    have he := congrFun (congrFun h2 i) j₀
    rw [hact] at he
    simpa [Matrix.smul_apply, smul_eq_mul] using he
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : α, x i₀ ≠ 0 := Function.ne_iff.mp hx
  have hUy_ne : U.mulVec y j₀ ≠ 0 := by
    intro h0
    have := h1' i₀
    rw [h0, mul_zero] at this
    exact mul_ne_zero hlam (mul_ne_zero hi₀ hj₀) this.symm
  have hVy_ne : V.mulVec y j₀ ≠ 0 := by
    intro h0
    have := h2' i₀
    rw [h0, mul_zero] at this
    exact mul_ne_zero hμ (mul_ne_zero hi₀ hj₀) this.symm
  set lam₁ : ℂ := lam * y j₀ / U.mulVec y j₀
  set μ₁ : ℂ := μ * y j₀ / V.mulVec y j₀
  have hlam₁_ne : lam₁ ≠ 0 := div_ne_zero (mul_ne_zero hlam hj₀) hUy_ne
  have hμ₁_ne : μ₁ ≠ 0 := div_ne_zero (mul_ne_zero hμ hj₀) hVy_ne
  have hAx : A.mulVec x = lam₁ • x := by
    ext i
    rw [Pi.smul_apply, smul_eq_mul]
    have hi := h1' i
    dsimp only [lam₁]
    field_simp [hUy_ne]
    linear_combination hi
  have hBx : B.mulVec x = μ₁ • x := by
    ext i
    rw [Pi.smul_apply, smul_eq_mul]
    have hi := h2' i
    dsimp only [μ₁]
    field_simp [hVy_ne]
    linear_combination hi
  have hABx : (A * B).mulVec x = (lam₁ * μ₁) • x := by
    rw [← Matrix.mulVec_mulVec, hBx, Matrix.mulVec_smul, hAx, smul_smul, mul_comm]
  have haBAx : (a • (B * A)).mulVec x = (a * (lam₁ * μ₁)) • x := by
    rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hAx, Matrix.mulVec_smul, hBx, smul_smul,
      smul_smul]
    congr 1; ring
  rw [hAB] at hABx
  have heq_vec : (lam₁ * μ₁) • x = (a * (lam₁ * μ₁)) • x := hABx.symm.trans haBAx
  have hi_eq := congrFun heq_vec i₀
  simp only [Pi.smul_apply, smul_eq_mul] at hi_eq
  have hfac : (1 - a) * (lam₁ * μ₁ * x i₀) = 0 := by linear_combination hi_eq
  have hne : lam₁ * μ₁ * x i₀ ≠ 0 := mul_ne_zero (mul_ne_zero hlam₁_ne hμ₁_ne) hi₀
  exact (sub_ne_zero.mpr ha.symm) ((mul_eq_zero.mp hfac).resolve_right hne)

/-- **Footnote [14] specialization to Schwinger MUB operators** (pp. 2, 4–5):
for any odd prime `p`, `b₁ ≠ b₁'`, and `b₁ + b₂ = b₁' + b₂'`, the two-particle operators
`X Z^{b₁} ⊗ X Z^{b₂}` and `X Z^{b₁'} ⊗ X Z^{b₂'}` commute, and no nonzero product state
`x ⊗ y` can be a common eigenstate of both (every nonzero common eigenstate is entangled). -/
public theorem schwinger_kronecker_commute_and_entangled
    (p : ℕ) [Fact p.Prime] {b₁ b₂ b₁' b₂' : ZMod p}
    (hb : b₁ + b₂ = b₁' + b₂') (hne : b₁ ≠ b₁') :
    (schwingerXZPow p b₁ ⊗ₖ schwingerXZPow p b₂) *
        (schwingerXZPow p b₁' ⊗ₖ schwingerXZPow p b₂') =
      (schwingerXZPow p b₁' ⊗ₖ schwingerXZPow p b₂') *
        (schwingerXZPow p b₁ ⊗ₖ schwingerXZPow p b₂) ∧
    ∀ (x y : ZMod p → ℂ) (lam μ : ℂ), x ≠ 0 → y ≠ 0 →
      schwingerXZPow p b₁ * Matrix.of (fun i j => x i * y j) * (schwingerXZPow p b₂)ᵀ =
        lam • Matrix.of (fun i j => x i * y j) →
      schwingerXZPow p b₁' * Matrix.of (fun i j => x i * y j) * (schwingerXZPow p b₂')ᵀ =
        μ • Matrix.of (fun i j => x i * y j) →
      False := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hAB := schwingerXZPow_weyl_comm p b₁ b₁'
  have hUV := schwingerXZPow_weyl_comm p b₂ b₂'
  have hau : zmodRootOfUnity p (b₁ - b₁') * zmodRootOfUnity p (b₂ - b₂') = 1 := by
    rw [← zmodRootOfUnity_add]
    have h0 : (b₁ - b₁') + (b₂ - b₂') = 0 := by linear_combination hb
    rw [h0, zmodRootOfUnity_zero]
  refine ⟨kronecker_commute_of_weyl _ _ _ _ hAB hUV hau, ?_⟩
  intro x y lam μ hx hy h1 h2
  have ha_ne1 : zmodRootOfUnity p (b₁ - b₁') ≠ 1 :=
    zmodRootOfUnity_ne_one_of_ne_zero (sub_ne_zero.mpr hne)
  have hPsi_ne : Matrix.of (fun i j => x i * y j) ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hy
    intro h0
    have := congrFun (congrFun h0 i₀) j₀
    simp only [Matrix.of_apply, Matrix.zero_apply] at this
    exact mul_ne_zero hi₀ hj₀ this
  have hlam_ne : lam ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at h1
    obtain ⟨hU1, -⟩ := schwingerXZPow_unitary p b₁
    obtain ⟨hV1, -⟩ := schwingerXZPow_unitary p b₂
    have hV2T : (schwingerXZPow p b₂)ᵀ * ((schwingerXZPow p b₂)ᴴ)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, hV1, Matrix.transpose_one]
    have hrec : Matrix.of (fun i j => x i * y j) = 0 := by
      calc Matrix.of (fun i j => x i * y j)
          = ((schwingerXZPow p b₁)ᴴ * schwingerXZPow p b₁) *
              Matrix.of (fun i j => x i * y j) *
              ((schwingerXZPow p b₂)ᵀ * ((schwingerXZPow p b₂)ᴴ)ᵀ) := by
            rw [hU1, hV2T, Matrix.one_mul, Matrix.mul_one]
        _ = (schwingerXZPow p b₁)ᴴ *
              (schwingerXZPow p b₁ * Matrix.of (fun i j => x i * y j) * (schwingerXZPow p b₂)ᵀ) *
              ((schwingerXZPow p b₂)ᴴ)ᵀ := by simp [Matrix.mul_assoc]
        _ = 0 := by rw [h1]; simp
    exact hPsi_ne hrec
  have hμ_ne : μ ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at h2
    obtain ⟨hU1, -⟩ := schwingerXZPow_unitary p b₁'
    obtain ⟨hV1, -⟩ := schwingerXZPow_unitary p b₂'
    have hV2T : (schwingerXZPow p b₂')ᵀ * ((schwingerXZPow p b₂')ᴴ)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, hV1, Matrix.transpose_one]
    have hrec : Matrix.of (fun i j => x i * y j) = 0 := by
      calc Matrix.of (fun i j => x i * y j)
          = ((schwingerXZPow p b₁')ᴴ * schwingerXZPow p b₁') *
              Matrix.of (fun i j => x i * y j) *
              ((schwingerXZPow p b₂')ᵀ * ((schwingerXZPow p b₂')ᴴ)ᵀ) := by
            rw [hU1, hV2T, Matrix.one_mul, Matrix.mul_one]
        _ = (schwingerXZPow p b₁')ᴴ *
              (schwingerXZPow p b₁' * Matrix.of (fun i j => x i * y j) * (schwingerXZPow p b₂')ᵀ) *
              ((schwingerXZPow p b₂')ᴴ)ᵀ := by simp [Matrix.mul_assoc]
        _ = 0 := by rw [h2]; simp
    exact hPsi_ne hrec
  exact common_eigenstate_not_product_of_weyl _ _ _ _ hAB ha_ne1 hlam_ne hμ_ne x y hx hy h1 h2

end Footnote14Entanglement

end QatlibQuantumMeasurement.Papers.PartialMUB08

end