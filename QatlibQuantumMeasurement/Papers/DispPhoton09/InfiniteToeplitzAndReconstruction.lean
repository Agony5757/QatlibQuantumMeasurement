module

public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import QatlibQuantumMeasurement.Papers.DispPhoton09.DisplacedPhoton

/-!
# Infinite upper-triangular & Toeplitz inversion and displaced photon-number reconstruction

Formalization of the infinite-dimensional matrix inversion and reconstruction results of
"Density matrix reconstruction from displaced photon number distributions"
(Jukka Kiukas, Juha-Pekka Pellonpää, and Jussi Schultz, arXiv:0910.3571v1):

* **Sec. 2 (Eq. 1 & Lemma 1 algebraic core, pp. 2–3)**:
  Associated Laguerre polynomials `L_s^α(x)`, evaluation `L_s^α(0) = C(s + α, s)`, degree `s`
  and nonvanishing leading coefficient `(-1)^s / s!`, implying finiteness of real zeros.
* **Sec. 3 (Infinite Lemma 2, Corollary 1, Lemma 3(a)–(b) & Remark 1, pp. 4–8)**:
  Genuine infinite upper-triangular matrices `ℕ → ℕ → ℂ`, well-defined finite-sum product
  `(A * B)_{m, n} = ∑_{k=m}^n A_{m,k} B_{k,n}`, recursive construction and uniqueness of the
  two-sided formal inverse `infInv A` whenever `∀ m, A_{m,m} ≠ 0` (Corollary 1), exact inversion
  on finitely supported sequences, unique Toeplitz inverse symbol `b` for any upper-triangular
  Toeplitz symbol `a` with `a 0 ≠ 0` (Lemma 3(a)), exact partial-sum remainder formula
  `S_k - c_n = ∑_{n'=1}^l ∑_{s=n'}^l b_{n'+k-s} a_s c_{n'+n+k}` (Remark 1(a)), and exact
  infinite-series convergence `lim_{k→∞} ∑_{s=0}^k b_s d_{n+s} = c_n` under the limit condition
  of Lemma 3(b) (plus necessity and sufficiency at `l = 1`, Remark 1(b)).
* **Sec. 4.2 (Eqs. 5–7 & Remark 2, pp. 11–13)**:
  Exact binomial Toeplitz inverse pair `a^l_u = (-1)^u C(l, u)` and `b^l_u = C(u + l - 1, l - 1)`
  for all `l ≥ 1`, exact factorial-binomial upper bound `≤ 2^{l-1} m^{3l/2 - 1}` (p. 12), full
  infinite-series reconstruction theorem Eq. (7) under the decay condition Eq. (6)
  `m^{3l/2 - 1} ρ_{m, m-l} → 0`, and explicit divergence witness for Remark 2 (`ψ_n = √6 / (π n)`
  for all `l ≥ 2`).
* **Sec. 4.3 (Lemma 4(a)–(b) & Example 1 Eq. 13, pp. 13–17)**:
  Exact Maclaurin coefficient formulas for `(1 - λ)^p λ^q` and `(1 - λ)^p λ^q e^{λ x}` (Lemma 4),
  and exact inversion of `A^{1,0}` in Example 1 recovering `(ρ_{00}, ρ_{11}, ρ_{22}) = (α₀, α₁, α₂)`.
-/

namespace QatlibQuantumMeasurement.Papers.DispPhoton09

@[expose] public section

open scoped BigOperators
open Filter Topology

/-! ## Section 1: Associated Laguerre polynomials (Sec. 2, Eq. 1 & Lemma 1 core) -/

/-- Associated Laguerre polynomial `L_s^α(x) = ∑_{u=0}^s ((-1)^u / u!) C(s + α, s - u) x^u`
as a formal polynomial over `ℝ` (Eq. (1), p. 2 of arXiv:0910.3571v1). -/
public noncomputable def assocLaguerrePoly (α s : ℕ) : Polynomial ℝ :=
  ∑ u ∈ Finset.range (s + 1),
    Polynomial.C (((-1 : ℝ) ^ u / (u.factorial : ℝ)) * (((s + α).choose (s - u) : ℕ) : ℝ)) *
      Polynomial.X ^ u

/-- Evaluation of `L_s^α(x)` at `0` equals `C(s + α, s)` (used in Sec. 4.2, p. 11). -/
public theorem assocLaguerrePoly_eval_zero (α s : ℕ) :
    (assocLaguerrePoly α s).eval 0 = (((s + α).choose s : ℕ) : ℝ) := by
  simp only [assocLaguerrePoly, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro u _ hu; simp [zero_pow hu]
  · intro h; exact (h (Finset.mem_range.mpr (Nat.succ_pos s))).elim

/-- Exact `s`-th coefficient of `L_s^α(x)` is `(-1)^s / s! ≠ 0`, so `L_s^α` is a nonzero
polynomial of degree at most `s` with only finitely many real roots (Lemma 1 algebraic core). -/
public theorem assocLaguerrePoly_coeff_top_ne_zero (α s : ℕ) :
    (assocLaguerrePoly α s).coeff s = (-1 : ℝ) ^ s / (s.factorial : ℝ) ∧
    assocLaguerrePoly α s ≠ 0 := by
  have hcoeff : (assocLaguerrePoly α s).coeff s = (-1 : ℝ) ^ s / (s.factorial : ℝ) := by
    simp only [assocLaguerrePoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single s]
    · simp
    · intro u _ hus; simp [Ne.symm hus]
    · intro h; exact (h (Finset.mem_range.mpr (Nat.lt_succ_self s))).elim
  refine ⟨hcoeff, ?_⟩
  intro h0
  rw [h0, Polynomial.coeff_zero] at hcoeff
  have hnum : (-1 : ℝ) ^ s ≠ 0 := pow_ne_zero s (by norm_num)
  have hden : (s.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
  exact (div_ne_zero hnum hden) hcoeff.symm

/-! ## Section 2: Infinite upper-triangular matrices, Lemma 2, Corollary 1 & Lemma 3 -/

/-- Predicate for an infinite matrix `A : ℕ → ℕ → ℂ` to be upper triangular (`A m n = 0` for `n < m`). -/
public def InfUpper (A : ℕ → ℕ → ℂ) : Prop :=
  ∀ m n : ℕ, n < m → A m n = 0

/-- Infinite identity matrix `δ_{m n}`. -/
public def infId (m n : ℕ) : ℂ := if m = n then 1 else 0

/-- Product of two infinite upper-triangular matrices (Sec. 3, p. 4 of arXiv:0910.3571v1):
`(A * B)_{m, n} = ∑_{k=m}^n A_{m, k} B_{k, n}` for `m ≤ n`, and `0` for `n < m`. -/
public def infMul (A B : ℕ → ℕ → ℂ) (m n : ℕ) : ℂ :=
  ∑ k ∈ Finset.Icc m n, A m k * B k n

/-- `infMul A B` is upper triangular (empty sum when `n < m`). -/
public theorem infMul_upper (A B : ℕ → ℕ → ℂ) : InfUpper (infMul A B) := by
  intro m n h
  simp [infMul, Finset.Icc_eq_empty (not_le.mpr h)]

/-- Associativity of `infMul` on infinite upper-triangular matrices. -/
public theorem infMul_assoc (A B C : ℕ → ℕ → ℂ) :
    infMul (infMul A B) C = infMul A (infMul B C) := by
  funext m n
  simp only [infMul]
  by_cases hmn : m ≤ n
  · trans ∑ k ∈ Finset.Icc m n, ∑ j ∈ Finset.Icc m n,
        if j ≤ k then A m j * B j k * C k n else 0
    · refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.sum_mul]
      have hsub : Finset.Icc m k ⊆ Finset.Icc m n :=
        Finset.Icc_subset_Icc_right (Finset.mem_Icc.mp hk).2
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
        simp [hjk]
      · intro j hj hnot
        have hjk : ¬(j ≤ k) := fun h => hnot (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, h⟩)
        simp [hjk]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mul_sum]
      have hsub : Finset.Icc j n ⊆ Finset.Icc m n :=
        Finset.Icc_subset_Icc_left (Finset.mem_Icc.mp hj).1
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hjk : j ≤ k := (Finset.mem_Icc.mp hk).1
        simp only [hjk, ↓reduceIte]; ring
      · intro k hk hnot
        have hjk : ¬(j ≤ k) := fun h => hnot (Finset.mem_Icc.mpr ⟨h, (Finset.mem_Icc.mp hk).2⟩)
        simp [hjk]
  · simp [Finset.Icc_eq_empty hmn]

/-- Left and right identity laws for `infId` on infinite upper-triangular matrices. -/
public theorem infMul_id_left {A : ℕ → ℕ → ℂ} (hA : InfUpper A) :
    infMul infId A = A := by
  funext m n
  by_cases hmn : m ≤ n
  · simp only [infMul, infId]
    rw [Finset.sum_eq_single m]
    · simp
    · intro k _ hkm; simp [Ne.symm hkm]
    · intro h; exact (h (Finset.mem_Icc.mpr ⟨le_rfl, hmn⟩)).elim
  · rw [infMul_upper infId A m n (not_le.mp hmn), hA m n (not_le.mp hmn)]

public theorem infMul_id_right {A : ℕ → ℕ → ℂ} (hA : InfUpper A) :
    infMul A infId = A := by
  funext m n
  by_cases hmn : m ≤ n
  · simp only [infMul, infId]
    rw [Finset.sum_eq_single n]
    · simp
    · intro k _ hkn; simp [hkn]
    · intro h; exact (h (Finset.mem_Icc.mpr ⟨hmn, le_rfl⟩)).elim
  · rw [infMul_upper A infId m n (not_le.mp hmn), hA m n (not_le.mp hmn)]

/-- Recursive formal inverse of an infinite upper-triangular matrix `A` with nonzero diagonal
(Lemma 2 & Corollary 1, pp. 4–5 of arXiv:0910.3571v1), defined by strong recursion on lag `n - m`. -/
public noncomputable def infInvAux (A : ℕ → ℕ → ℂ) : ℕ → ℕ → ℂ
  | 0, m => (A m m)⁻¹
  | l + 1, m =>
    -(A m m)⁻¹ *
      ∑ j ∈ Finset.range (l + 1), A m (m + j + 1) * infInvAux A (l - j) (m + j + 1)

/-- The infinite upper-triangular inverse matrix `B = infInv A`. -/
public noncomputable def infInv (A : ℕ → ℕ → ℂ) (m n : ℕ) : ℂ :=
  if m ≤ n then infInvAux A (n - m) m else 0

/-- **Infinite Lemma 2 & Corollary 1 (pp. 4–5 of arXiv:0910.3571v1)**:
every infinite upper-triangular matrix `A` with nonzero diagonal entries has a unique two-sided
upper-triangular formal inverse `B = infInv A`: `infMul A B = infId` and `infMul B A = infId`. -/
public theorem infInv_two_sided_inverse {A : ℕ → ℕ → ℂ} (hA : InfUpper A)
    (hdiag : ∀ m : ℕ, A m m ≠ 0) :
    InfUpper (infInv A) ∧
    infMul A (infInv A) = infId ∧
    infMul (infInv A) A = infId ∧
    ∀ B : ℕ → ℕ → ℂ, InfUpper B → infMul A B = infId → B = infInv A := by
  have hU : InfUpper (infInv A) := fun m n h => by simp [infInv, not_le.mpr h]
  have hright : infMul A (infInv A) = infId := by
    funext m n
    by_cases hmn : m ≤ n
    · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hmn
      cases l with
      | zero =>
        simp only [add_zero, infMul, Finset.Icc_self, Finset.sum_singleton, infInv, le_refl,
          ↓reduceIte, Nat.sub_self, infInvAux, infId, mul_inv_cancel₀ (hdiag m)]
      | succ l =>
        have hne : m ≠ m + (l + 1) := by omega
        simp only [infId, hne, ↓reduceIte, infMul]
        have hsplit : Finset.Icc m (m + (l + 1)) = insert m (Finset.Icc (m + 1) (m + l + 1)) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp)]
        have hhead : A m m * infInv A m (m + (l + 1)) =
            -(∑ j ∈ Finset.range (l + 1),
              A m (m + j + 1) * infInvAux A (l - j) (m + j + 1)) := by
          have hle : m ≤ m + (l + 1) := by omega
          have hsub : m + (l + 1) - m = l + 1 := by omega
          simp only [infInv, hle, ↓reduceIte, hsub, infInvAux]
          rw [neg_mul, mul_neg, ← mul_assoc, mul_inv_cancel₀ (hdiag m), one_mul]
        have htail :
            ∑ k ∈ Finset.Icc (m + 1) (m + l + 1), A m k * infInv A k (m + (l + 1)) =
            ∑ j ∈ Finset.range (l + 1),
              A m (m + j + 1) * infInvAux A (l - j) (m + j + 1) := by
          refine Finset.sum_bij (fun k _ => k - (m + 1)) ?_ ?_ ?_ ?_
          · intro k hk; simp only [Finset.mem_Icc] at hk; exact Finset.mem_range.mpr (by omega)
          · intro a ha b hb hab
            simp only [Finset.mem_Icc] at ha hb; omega
          · intro j hj
            simp only [Finset.mem_range] at hj
            exact ⟨m + j + 1, Finset.mem_Icc.mpr (by omega), by omega⟩
          · intro k hk
            simp only [Finset.mem_Icc] at hk
            have hk_eq : m + (k - (m + 1)) + 1 = k := by omega
            have hle : k ≤ m + (l + 1) := by omega
            have hlag : m + (l + 1) - k = l - (k - (m + 1)) := by omega
            simp only [infInv, hle, ↓reduceIte, hk_eq, hlag]
        rw [hhead, htail, neg_add_cancel]
    · simp [infMul_upper A (infInv A) m n (not_le.mp hmn), infId, show m ≠ n by omega]
  -- Left inverse follows by taking the right inverse of B := infInv A (whose diagonal is (A m m)⁻¹ ≠ 0)
  have hBdiag : ∀ m : ℕ, infInv A m m ≠ 0 := fun m => by
    simp only [infInv, le_refl, ↓reduceIte, Nat.sub_self, infInvAux]
    exact inv_ne_zero (hdiag m)
  have hB_right : infMul (infInv A) (infInv (infInv A)) = infId := by
    funext m n
    by_cases hmn : m ≤ n
    · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hmn
      cases l with
      | zero =>
        simp only [add_zero, infMul, Finset.Icc_self, Finset.sum_singleton, infInv, le_refl,
          ↓reduceIte, Nat.sub_self, infInvAux, infId, mul_inv_cancel₀ (inv_ne_zero (hdiag m))]
      | succ l =>
        have hne : m ≠ m + (l + 1) := by omega
        simp only [infId, hne, ↓reduceIte, infMul]
        have hsplit : Finset.Icc m (m + (l + 1)) = insert m (Finset.Icc (m + 1) (m + l + 1)) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp)]
        have hhead : infInv A m m * infInv (infInv A) m (m + (l + 1)) =
            -(∑ j ∈ Finset.range (l + 1),
              infInv A m (m + j + 1) * infInvAux (infInv A) (l - j) (m + j + 1)) := by
          have hle : m ≤ m + (l + 1) := by omega
          have hsub : m + (l + 1) - m = l + 1 := by omega
          simp only [infInv, le_refl, hle, ↓reduceIte, Nat.sub_self, hsub, infInvAux]
          rw [neg_mul, mul_neg, ← mul_assoc, mul_inv_cancel₀ (inv_ne_zero (hdiag m)), one_mul]
        have htail :
            ∑ k ∈ Finset.Icc (m + 1) (m + l + 1), infInv A m k * infInv (infInv A) k (m + (l + 1)) =
            ∑ j ∈ Finset.range (l + 1),
              infInv A m (m + j + 1) * infInvAux (infInv A) (l - j) (m + j + 1) := by
          refine Finset.sum_bij (fun k _ => k - (m + 1)) ?_ ?_ ?_ ?_
          · intro k hk; simp only [Finset.mem_Icc] at hk; exact Finset.mem_range.mpr (by omega)
          · intro a ha b hb hab; simp only [Finset.mem_Icc] at ha hb; omega
          · intro j hj
            simp only [Finset.mem_range] at hj
            exact ⟨m + j + 1, Finset.mem_Icc.mpr (by omega), by omega⟩
          · intro k hk
            simp only [Finset.mem_Icc] at hk
            have hk_eq : m + (k - (m + 1)) + 1 = k := by omega
            have hle : k ≤ m + (l + 1) := by omega
            have hlag : m + (l + 1) - k = l - (k - (m + 1)) := by omega
            simp only [infInv, hle, ↓reduceIte, hk_eq, hlag]
        rw [hhead, htail, neg_add_cancel]
    · simp [infMul_upper (infInv A) (infInv (infInv A)) m n (not_le.mp hmn), infId,
        show m ≠ n by omega]
  have hC_eq_A : infInv (infInv A) = A := by
    have hU2 : InfUpper (infInv (infInv A)) := fun m n h => by simp [infInv, not_le.mpr h]
    calc
      infInv (infInv A) = infMul infId (infInv (infInv A)) := (infMul_id_left hU2).symm
      _ = infMul (infMul A (infInv A)) (infInv (infInv A)) := by rw [hright]
      _ = infMul A (infMul (infInv A) (infInv (infInv A))) := infMul_assoc _ _ _
      _ = infMul A infId := by rw [hB_right]
      _ = A := infMul_id_right hA
  have hleft : infMul (infInv A) A = infId := by
    conv_lhs => rhs; rw [← hC_eq_A]
    exact hB_right
  refine ⟨hU, hright, hleft, ?_⟩
  intro B hBU hAB
  calc
    B = infMul infId B := (infMul_id_left hBU).symm
    _ = infMul (infMul (infInv A) A) B := by rw [hleft]
    _ = infMul (infInv A) (infMul A B) := infMul_assoc _ _ _
    _ = infMul (infInv A) infId := by rw [hAB]
    _ = infInv A := infMul_id_right hU

/-- Infinite upper-triangular Toeplitz matrix generated by a symbol `a : ℕ → ℂ`:
`A_{m, n} = a (n - m)` for `m ≤ n`, and `0` otherwise (Lemma 3, p. 6). -/
public def infToeplitz (a : ℕ → ℂ) (m n : ℕ) : ℂ :=
  if m ≤ n then a (n - m) else 0

/-- **Lemma 3(a) of arXiv:0910.3571v1 (p. 6)**:
the unique formal inverse of an infinite upper-triangular Toeplitz matrix `A = infToeplitz a`
(`a 0 ≠ 0`) is again Toeplitz, determined by the unique symbol `b u = (infInv (infToeplitz a)) 0 u`. -/
public theorem lemma3a_toeplitz_inverse {a : ℕ → ℂ} (ha0 : a 0 ≠ 0) :
    let A := infToeplitz a
    let b : ℕ → ℂ := fun u => infInv A 0 u
    infInv A = infToeplitz b ∧
    infMul A (infToeplitz b) = infId ∧
    infMul (infToeplitz b) A = infId := by
  have hA : InfUpper (infToeplitz a) := fun m n h => by simp [infToeplitz, not_le.mpr h]
  have hAd : ∀ m, infToeplitz a m m ≠ 0 := fun m => by simpa [infToeplitz] using ha0
  have hshift : ∀ u m : ℕ, infInvAux (infToeplitz a) u m = infInvAux (infToeplitz a) u 0 := by
    intro u
    induction u using Nat.strong_induction_on with
    | h u ih =>
      intro m
      cases u with
      | zero => simp [infInvAux, infToeplitz]
      | succ l =>
        simp only [infInvAux, infToeplitz, le_refl, ↓reduceIte, Nat.sub_self]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        have hlt : l - j < l + 1 := by omega
        have hle1 : m ≤ m + j + 1 := by omega
        have hle2 : 0 ≤ 0 + j + 1 := by omega
        have hsub1 : m + j + 1 - m = j + 1 := by omega
        have hsub2 : 0 + j + 1 - 0 = j + 1 := by omega
        simp only [hle1, hle2, ↓reduceIte, hsub1, hsub2]
        rw [ih (l - j) hlt (m + j + 1), ih (l - j) hlt (0 + j + 1)]
  have heq : infInv (infToeplitz a) = infToeplitz (fun u => infInv (infToeplitz a) 0 u) := by
    funext m n
    by_cases hmn : m ≤ n
    · simp only [infInv, infToeplitz, hmn, ↓reduceIte, Nat.zero_le, Nat.sub_zero]
      exact hshift (n - m) m
    · simp [infInv, infToeplitz, hmn]
  obtain ⟨_, hr, hl, _⟩ := infInv_two_sided_inverse hA hAd
  refine ⟨heq, ?_, ?_⟩
  · simpa only [← heq] using hr
  · simpa only [← heq] using hl

/-- **Remark 1(a) Exact Partial-Sum Remainder Identity (pp. 7–8 of arXiv:0910.3571v1)**:
for any banded Toeplitz symbol `a` (`l ≥ 1`, `a j = 0` for `j > l`) and its formal Toeplitz
inverse `b` (`infMul (infToeplitz b) (infToeplitz a) = infId`), for any infinite sequence
`c : ℕ → ℂ` with `d s = ∑_{j=0}^l a_j c_{s+j}`, every `n : ℕ` and every `k ≥ l`:
`∑_{s=0}^k b_s d_{n+s} = c_n + ∑_{n'=1}^l ∑_{s=n'}^l b_{n'+k-s} a_s c_{n'+n+k}`! -/
public theorem remark1a_partial_sum_remainder {l : ℕ} (hl : 1 ≤ l)
    {a b : ℕ → ℂ} (hband : ∀ j, l < j → a j = 0)
    (hinv : infMul (infToeplitz b) (infToeplitz a) = infId)
    (c : ℕ → ℂ) (n k : ℕ) (hk : l ≤ k) :
    let d : ℕ → ℂ := fun s => ∑ j ∈ Finset.range (l + 1), a j * c (s + j)
    (∑ s ∈ Finset.range (k + 1), b s * d (n + s)) =
      c n +
        ∑ n' ∈ Finset.Icc 1 l, ∑ s ∈ Finset.Icc n' l,
          b (n' + k - s) * a s * c (n' + n + k) := by
  have hba : ∀ m : ℕ, (∑ s ∈ Finset.range (m + 1), b s * a (m - s)) = if m = 0 then 1 else 0 := by
    intro m
    have h := congrFun (congrFun hinv 0) m
    simp only [infMul, infToeplitz, infId] at h
    have heq : (∑ s ∈ Finset.Icc 0 m, (if 0 ≤ s then b (s - 0) else 0) *
        (if s ≤ m then a (m - s) else 0)) = ∑ s ∈ Finset.range (m + 1), b s * a (m - s) := by
      have hIcc : Finset.Icc 0 m = Finset.range (m + 1) := by ext x; simp
      rw [hIcc]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hsm : s ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      simp [hsm]
    rw [heq] at h
    simpa [eq_comm] using h
  -- Rewrite the LHS double sum as ∑_{m=0}^{k+l} (∑_{s=0}^k [s ≤ m] b_s a_{m-s}) c_{n+m}
  have hlhs :
      ∑ s ∈ Finset.range (k + 1), b s * (∑ j ∈ Finset.range (l + 1), a j * c (n + s + j)) =
      ∑ m ∈ Finset.range (k + l + 1),
        (∑ s ∈ Finset.range (k + 1), if s ≤ m then b s * a (m - s) else 0) * c (n + m) := by
    trans ∑ s ∈ Finset.range (k + 1), ∑ m ∈ Finset.range (k + l + 1),
        (if s ≤ m then b s * a (m - s) else 0) * c (n + m)
    · refine Finset.sum_congr rfl fun s hs => ?_
      have hsk : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      rw [Finset.mul_sum]
      trans ∑ m ∈ Finset.Icc s (s + l), b s * a (m - s) * c (n + m)
      · refine Finset.sum_bij (fun j _ => s + j) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_range] at hj; exact Finset.mem_Icc.mpr (by omega)
        · intro j₁ _ j₂ _ h; omega
        · intro m hm; simp only [Finset.mem_Icc] at hm
          exact ⟨m - s, Finset.mem_range.mpr (by omega), by omega⟩
        · intro j _; simp only [Nat.add_sub_cancel_left, Nat.add_assoc]; ring
      · have hsub : Finset.Icc s (s + l) ⊆ Finset.range (k + l + 1) := by
          intro m hm; simp only [Finset.mem_Icc] at hm; exact Finset.mem_range.mpr (by omega)
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun m hm => ?_
          simp only [Finset.mem_Icc] at hm; simp [hm.1]
        · intro m hm hnot
          simp only [Finset.mem_Icc, not_and_or, not_le] at hnot
          rcases hnot with h1 | h2
          · simp [not_le.mpr h1]
          · by_cases hsm : s ≤ m
            · simp only [hsm, ↓reduceIte, hband (m - s) (by omega), mul_zero, zero_mul]
            · simp [hsm]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => (Finset.sum_mul _ _ _).symm
  dsimp only
  rw [hlhs]
  -- Split m ∈ [0, k + l] into m ∈ [0, k] (which collapses to c n) and m ∈ [k + 1, k + l]
  have hsplit :
      ∑ m ∈ Finset.range (k + l + 1),
        (∑ s ∈ Finset.range (k + 1), if s ≤ m then b s * a (m - s) else 0) * c (n + m) =
      (∑ m ∈ Finset.range (k + 1),
        (∑ s ∈ Finset.range (k + 1), if s ≤ m then b s * a (m - s) else 0) * c (n + m)) +
      (∑ m ∈ Finset.Icc (k + 1) (k + l),
        (∑ s ∈ Finset.range (k + 1), if s ≤ m then b s * a (m - s) else 0) * c (n + m)) := by
    have hdisj : Disjoint (Finset.range (k + 1)) (Finset.Icc (k + 1) (k + l)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2; simp only [Finset.mem_range, Finset.mem_Icc] at hx1 hx2; omega
    have hunion : Finset.range (k + 1) ∪ Finset.Icc (k + 1) (k + l) = Finset.range (k + l + 1) := by
      ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]; omega
    rw [← Finset.sum_union hdisj, hunion]
  rw [hsplit]
  have hmain :
      ∑ m ∈ Finset.range (k + 1),
        (∑ s ∈ Finset.range (k + 1), if s ≤ m then b s * a (m - s) else 0) * c (n + m) = c n := by
    have hinner : ∀ m ∈ Finset.range (k + 1),
        (∑ s ∈ Finset.range (k + 1), if s ≤ m then b s * a (m - s) else 0) =
        if m = 0 then 1 else 0 := by
      intro m hm
      have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [← hba m]
      have hsub : Finset.range (m + 1) ⊆ Finset.range (k + 1) := Finset.range_mono (by omega)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun s hs => ?_
        have hsm : s ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        simp [hsm]
      · intro s hs hnot
        have hsm : ¬(s ≤ m) := fun h => hnot (Finset.mem_range.mpr (by omega))
        simp [hsm]
    rw [Finset.sum_congr rfl fun m hm => by rw [hinner m hm]]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro m _ hm; simp [hm]
    · intro h; exact (h (Finset.mem_range.mpr (Nat.succ_pos k))).elim
  rw [hmain]
  congr 1
  -- Re-index outer sum m = k + n' (n' ∈ Icc 1 l) and inner sum j = m - s ∈ Icc n' l
  refine Finset.sum_bij (fun m _ => m - k) ?_ ?_ ?_ ?_
  · intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
  · intro m₁ hm₁ m₂ hm₂ h; simp only [Finset.mem_Icc] at hm₁ hm₂; omega
  · intro n' hn'; simp only [Finset.mem_Icc] at hn'
    exact ⟨k + n', Finset.mem_Icc.mpr (by omega), by omega⟩
  · intro m hm
    simp only [Finset.mem_Icc] at hm
    have hnm : n + m = m - k + n + k := by omega
    rw [hnm, Finset.sum_mul]
    have hsub : Finset.Icc (m - l) k ⊆ Finset.range (k + 1) := by
      intro s hs; simp only [Finset.mem_Icc] at hs; exact Finset.mem_range.mpr (by omega)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_bij (fun s _ => m - s) ?_ ?_ ?_ ?_
      · intro s hs; simp only [Finset.mem_Icc] at hs ⊢; omega
      · intro s₁ hs₁ s₂ hs₂ h; simp only [Finset.mem_Icc] at hs₁ hs₂; omega
      · intro j hj; simp only [Finset.mem_Icc] at hj
        exact ⟨m - j, Finset.mem_Icc.mpr (by omega), by omega⟩
      · intro s hs
        simp only [Finset.mem_Icc] at hs
        have hsm : s ≤ m := by omega
        have hs_eq : m - k + k - (m - s) = s := by omega
        simp only [hsm, ↓reduceIte, hs_eq]
    · intro s hs hnot
      simp only [Finset.mem_range] at hs
      have hsm : s ≤ m := by omega
      have hgt : l < m - s := by
        simp only [Finset.mem_Icc, not_and_or, not_le] at hnot
        rcases hnot with h1 | h2 <;> omega
      simp only [hsm, ↓reduceIte, hband (m - s) hgt, mul_zero, zero_mul]

/-- **Lemma 3(b) of arXiv:0910.3571v1 (p. 6)**:
if `lim_{m→∞} a_j b_{m - n - j} c_m = 0` for all `j = 1, …, l`, then the infinite inverse
Toeplitz series converges to `c_n`: `lim_{k→∞} ∑_{s=0}^k b_s d_{n+s} = c_n`. -/
public theorem lemma3b_infinite_toeplitz_inversion {l : ℕ} (hl : 1 ≤ l)
    {a b : ℕ → ℂ} (hband : ∀ j, l < j → a j = 0)
    (hinv : infMul (infToeplitz b) (infToeplitz a) = infId)
    (c : ℕ → ℂ) (n : ℕ)
    (hlim : ∀ j ∈ Finset.Icc 1 l,
      Tendsto (fun m : ℕ => a j * b (m - n - j) * c m) atTop (𝓝 0)) :
    let d : ℕ → ℂ := fun s => ∑ j ∈ Finset.range (l + 1), a j * c (s + j)
    Tendsto (fun k : ℕ => ∑ s ∈ Finset.range (k + 1), b s * d (n + s)) atTop (𝓝 (c n)) := by
  have hrem_zero :
      Tendsto (fun k : ℕ =>
        ∑ n' ∈ Finset.Icc 1 l, ∑ s ∈ Finset.Icc n' l, b (n' + k - s) * a s * c (n' + n + k))
        atTop (𝓝 0) := by
    have houter : (0 : ℂ) = ∑ _n' ∈ Finset.Icc 1 l, ∑ _s ∈ Finset.Icc _n' l, (0 : ℂ) := by simp
    rw [houter]
    refine tendsto_finsetSum _ fun n' hn' => tendsto_finsetSum _ fun s hs => ?_
    have hs_mem : s ∈ Finset.Icc 1 l := by
      simp only [Finset.mem_Icc] at hn' hs ⊢; omega
    have hshift : Tendsto (fun k : ℕ => a s * b ((n' + n + k) - n - s) * c (n' + n + k))
        atTop (𝓝 0) :=
      (hlim s hs_mem).comp (Filter.tendsto_atTop.mpr fun N =>
        Filter.eventually_atTop.mpr ⟨N, fun k hk => by omega⟩)
    refine hshift.congr fun k => ?_
    have hidx : n' + n + k - n - s = n' + k - s := by omega
    rw [hidx]; ring
  have hsum : Tendsto (fun k : ℕ =>
      c n + ∑ n' ∈ Finset.Icc 1 l, ∑ s ∈ Finset.Icc n' l,
        b (n' + k - s) * a s * c (n' + n + k)) atTop (𝓝 (c n)) := by
    simpa using tendsto_const_nhds.add hrem_zero
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop l] with k hk
  exact (remark1a_partial_sum_remainder hl hband hinv c n k hk).symm

/-- **Remark 1(b) (p. 8 of arXiv:0910.3571v1)** at `l = 1`:
the remainder has a single term `R^n_k = a₁ b_k c_{n + k + 1}`, so the limit condition
`a₁ b_k c_{n + k + 1} → 0` is BOTH necessary and sufficient for `∑_{s=0}^k b_s d_{n+s} → c_n`! -/
public theorem remark1b_iff_l_eq_one {a b : ℕ → ℂ} (hband : ∀ j, 1 < j → a j = 0)
    (hinv : infMul (infToeplitz b) (infToeplitz a) = infId) (c : ℕ → ℂ) (n : ℕ) :
    let d : ℕ → ℂ := fun s => ∑ j ∈ Finset.range 2, a j * c (s + j)
    Tendsto (fun k : ℕ => ∑ s ∈ Finset.range (k + 1), b s * d (n + s)) atTop (𝓝 (c n)) ↔
      Tendsto (fun k : ℕ => a 1 * b k * c (n + k + 1)) atTop (𝓝 0) := by
  have heq : ∀ᶠ k : ℕ in atTop,
      (∑ s ∈ Finset.range (k + 1), b s * (∑ j ∈ Finset.range 2, a j * c (n + s + j))) =
      c n + a 1 * b k * c (n + k + 1) := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    have h := remark1a_partial_sum_remainder (l := 1) le_rfl hband hinv c n k hk
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, mul_comm, mul_left_comm] using h
  constructor
  · intro ht
    have hsub : Tendsto (fun k : ℕ =>
        (∑ s ∈ Finset.range (k + 1), b s * (∑ j ∈ Finset.range 2, a j * c (n + s + j))) - c n)
        atTop (𝓝 0) := by
      simpa [sub_self] using ht.sub (tendsto_const_nhds (x := c n))
    refine hsub.congr' (heq.mono fun k hk => ?_)
    rw [hk]; ring
  · intro ht
    have hadd : Tendsto (fun k : ℕ => c n + a 1 * b k * c (n + k + 1)) atTop (𝓝 (c n)) := by
      simpa using tendsto_const_nhds.add ht
    exact hadd.congr' (heq.mono fun k hk => hk.symm)

/-! ## Section 3: Binomial Toeplitz inverse, Eq. (6) → Eq. (7) Reconstruction & Remark 2 -/

/-- Sec. 4.2 (p. 11): banded binomial Toeplitz symbol `a^l_u = (-1)^u C(l, u)` (`u ≤ l`), `0` else. -/
public def aBinom (l u : ℕ) : ℂ :=
  if u ≤ l then (-1 : ℂ) ^ u * (l.choose u : ℂ) else 0

/-- Sec. 4.2 (p. 11): inverse multiset-binomial symbol `b^l_u = C(u + l - 1, l - 1)` (`l ≥ 1`). -/
public def bBinom (l u : ℕ) : ℂ :=
  (((u + l - 1).choose (l - 1) : ℕ) : ℂ)

private theorem aBinom_succ_conv (l m : ℕ) :
    ∑ s ∈ Finset.range (m + 1), aBinom l s * aBinom 1 (m - s) = aBinom (l + 1) m := by
  cases m with
  | zero => simp [aBinom]
  | succ m =>
    have h1 : ∀ s ∈ Finset.range (m + 2),
        aBinom l s * aBinom 1 (m + 1 - s) =
        (if s = m + 1 then aBinom l (m + 1) else 0) +
        (if s = m then -aBinom l m else 0) := by
      intro s hs
      have hsm : s ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      by_cases h1 : s = m + 1
      · subst h1; simp [aBinom]
      · by_cases h2 : s = m
        · subst h2; simp [aBinom]
        · have hgt : ¬(m + 1 - s ≤ 1) := by omega
          simp [aBinom, h1, h2, hgt]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
    have hs1 : ∑ s ∈ Finset.range (m + 2), (if s = m + 1 then aBinom l (m + 1) else 0) =
        aBinom l (m + 1) := by
      rw [Finset.sum_ite_eq']; simp
    have hs2 : ∑ s ∈ Finset.range (m + 2), (if s = m then -aBinom l m else 0) =
        -aBinom l m := by
      rw [Finset.sum_ite_eq']; simp
    rw [hs1, hs2]
    simp only [aBinom]
    by_cases hm : m + 1 ≤ l
    · have hm1 : m ≤ l := by omega
      have hm2 : m + 1 ≤ l + 1 := by omega
      simp only [hm, hm1, hm2, ↓reduceIte, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
      ring
    · by_cases hm2 : m + 1 = l + 1
      · have hml : m = l := by omega
        subst hml
        simp only [Nat.not_succ_le_self, le_refl, ↓reduceIte,
          Nat.choose_self, Nat.cast_one, mul_one, pow_succ]
        ring
      · have hml1 : ¬(m ≤ l) := by omega
        have hml2 : ¬(m + 1 ≤ l + 1) := by omega
        simp [hm, hml1, hml2]

private theorem bBinom_succ_conv (l m : ℕ) (hl : 1 ≤ l) :
    ∑ s ∈ Finset.range (m + 1), bBinom l s * bBinom 1 (m - s) = bBinom (l + 1) m := by
  have hb1 : ∀ k, bBinom 1 k = 1 := fun k => by simp [bBinom]
  simp_rw [hb1, mul_one]
  simp only [bBinom, Nat.add_sub_cancel]
  induction m with
  | zero => simp [Nat.choose_self]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have hsub : m + 1 + l - 1 = m + l := by omega
    rw [hsub]
    have hchoose : (m + l).choose l + (m + l).choose (l - 1) = (m + 1 + l).choose l := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hl
      simp only [Nat.add_sub_cancel]
      rw [show m + 1 + (k + 1) = (m + (k + 1)) + 1 by omega, Nat.choose_succ_succ, add_comm]
    exact_mod_cast hchoose

/-- **Sec. 4.2 Exact Binomial Formal Inverse (pp. 11–12 of arXiv:0910.3571v1)**:
for every `l ≥ 1`, the infinite upper-triangular Toeplitz matrices `(a^l_{sn})` and `(b^l_{ns})`
are two-sided formal inverses of each other. -/
public theorem binom_toeplitz_formal_inverse {l : ℕ} (hl : 1 ≤ l) :
    infMul (infToeplitz (aBinom l)) (infToeplitz (bBinom l)) = infId ∧
    infMul (infToeplitz (bBinom l)) (infToeplitz (aBinom l)) = infId := by
  have hmul_toep : ∀ (f g : ℕ → ℂ),
      infMul (infToeplitz f) (infToeplitz g) =
        infToeplitz (fun m => ∑ s ∈ Finset.range (m + 1), f s * g (m - s)) := by
    intro f g
    funext m n
    by_cases hmn : m ≤ n
    · simp only [infMul, infToeplitz, hmn, ↓reduceIte]
      refine Finset.sum_bij (fun k _ => k - m) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Icc] at hk; exact Finset.mem_range.mpr (by omega)
      · intro k₁ hk₁ k₂ hk₂ h; simp only [Finset.mem_Icc] at hk₁ hk₂; omega
      · intro s hs; simp only [Finset.mem_range] at hs
        exact ⟨m + s, Finset.mem_Icc.mpr (by omega), by omega⟩
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        have h1 : m ≤ k := hk.1
        have h2 : k ≤ n := hk.2
        have h3 : n - m - (k - m) = n - k := by omega
        simp only [h1, h2, ↓reduceIte, h3]
    · simp only [infToeplitz, hmn, ↓reduceIte]
      exact infMul_upper _ _ m n (not_le.mp hmn)
  have hbase : infMul (infToeplitz (aBinom 1)) (infToeplitz (bBinom 1)) = infId := by
    rw [hmul_toep]
    funext m n
    by_cases hmn : m ≤ n
    · simp only [infToeplitz, infId, hmn, ↓reduceIte]
      by_cases heq : m = n
      · subst heq; simp [aBinom, bBinom]
      · have hpos : 1 ≤ n - m := by omega
        have hneq : ¬(m = n) := heq
        simp only [hneq, ↓reduceIte]
        have hsplit : ∑ s ∈ Finset.range (n - m + 1), aBinom 1 s * bBinom 1 (n - m - s) =
            ∑ s ∈ Finset.range 2, aBinom 1 s * bBinom 1 (n - m - s) := by
          refine (Finset.sum_subset (Finset.range_mono (by omega)) ?_).symm
          intro s _ hnot
          have hgt : ¬(s ≤ 1) := by simp only [Finset.mem_range] at hnot; omega
          simp [aBinom, hgt]
        rw [hsplit, Finset.sum_range_succ, Finset.sum_range_one]
        simp [aBinom, bBinom]
    · simp [infToeplitz, infId, hmn, show m ≠ n by omega]
  have hright : ∀ k : ℕ, 1 ≤ k → infMul (infToeplitz (aBinom k)) (infToeplitz (bBinom k)) = infId := by
    intro k hk
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
    induction r with
    | zero => simpa using hbase
    | succ r ih =>
      have ha_step : infToeplitz (aBinom (r + 1 + 1)) =
          infMul (infToeplitz (aBinom (r + 1))) (infToeplitz (aBinom 1)) := by
        rw [hmul_toep]; congr 1; funext m; exact (aBinom_succ_conv (r + 1) m).symm
      have hb_step : infToeplitz (bBinom (r + 1 + 1)) =
          infMul (infToeplitz (bBinom 1)) (infToeplitz (bBinom (r + 1))) := by
        rw [hmul_toep]; congr 1; funext m
        have hcomm : ∑ s ∈ Finset.range (m + 1), bBinom 1 s * bBinom (r + 1) (m - s) =
            ∑ s ∈ Finset.range (m + 1), bBinom (r + 1) s * bBinom 1 (m - s) := by
          refine Finset.sum_bij (fun s _ => m - s) ?_ ?_ ?_ ?_
          · intro s hs; simp only [Finset.mem_range] at hs ⊢; omega
          · intro a ha b hb h; simp only [Finset.mem_range] at ha hb; omega
          · intro s hs; simp only [Finset.mem_range] at hs
            exact ⟨m - s, Finset.mem_range.mpr (by omega), by omega⟩
          · intro s hs; simp only [Finset.mem_range] at hs
            rw [Nat.sub_sub_self (by omega), mul_comm]
        rw [hcomm, bBinom_succ_conv (r + 1) m (by omega)]
      have hU_a1 : InfUpper (infToeplitz (aBinom (r + 1))) := fun m n h => by
        simp [infToeplitz, not_le.mpr h]
      calc
        infMul (infToeplitz (aBinom (r + 1 + 1))) (infToeplitz (bBinom (r + 1 + 1)))
          = infMul (infMul (infToeplitz (aBinom (r + 1))) (infToeplitz (aBinom 1)))
              (infMul (infToeplitz (bBinom 1)) (infToeplitz (bBinom (r + 1)))) := by
              rw [ha_step, hb_step]
        _ = infMul (infToeplitz (aBinom (r + 1)))
              (infMul (infMul (infToeplitz (aBinom 1)) (infToeplitz (bBinom 1)))
                (infToeplitz (bBinom (r + 1)))) := by
              rw [infMul_assoc, ← infMul_assoc (infToeplitz (aBinom 1))]
        _ = infMul (infToeplitz (aBinom (r + 1))) (infToeplitz (bBinom (r + 1))) := by
              rw [hbase, infMul_id_left (fun m n h => by simp [infToeplitz, not_le.mpr h])]
        _ = infId := ih (by omega)
  have hA : InfUpper (infToeplitz (aBinom l)) := fun m n h => by simp [infToeplitz, not_le.mpr h]
  have hB : InfUpper (infToeplitz (bBinom l)) := fun m n h => by simp [infToeplitz, not_le.mpr h]
  have hAd : ∀ m, infToeplitz (aBinom l) m m ≠ 0 := fun m => by simp [infToeplitz, aBinom]
  obtain ⟨_, hr, hl', huniq⟩ := infInv_two_sided_inverse hA hAd
  have hBeq : infToeplitz (bBinom l) = infInv (infToeplitz (aBinom l)) :=
    huniq (infToeplitz (bBinom l)) hB (hright l hl)
  exact ⟨hright l hl, by rw [hBeq]; exact hl'⟩

/-- **Sec. 4.2 Factorial-Binomial Growth Bound (p. 12 of arXiv:0910.3571v1)**:
for `l ≥ 1`, `1 ≤ k ≤ l`, and `m ≥ l`:
`((m! / (m - l)!)^(1/2) / l!) * C(m + l - k - 1, l - 1) ≤ 2^(l - 1) * m^(3l/2 - 1)`. -/
public theorem sec42_growth_bound {l k m : ℕ} (hl : 1 ≤ l) (hk1 : 1 ≤ k) (hkl : k ≤ l)
    (hm : l ≤ m) :
    (Real.sqrt ((m.factorial : ℝ) / ((m - l).factorial : ℝ)) / (l.factorial : ℝ)) *
        (((m + l - k - 1).choose (l - 1) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (l - 1) * (m : ℝ) ^ (3 * (l : ℝ) / 2 - 1) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Step 1: m! / (m - l)! = ∏_{j < l} (m - j) ≤ m^l
  have hfac_le : (m.factorial : ℝ) / ((m - l).factorial : ℝ) ≤ (m : ℝ) ^ l := by
    have hnat : m.factorial ≤ (m - l).factorial * m ^ l := by
      have hgen : ∀ k : ℕ, k ≤ m → m.factorial ≤ (m - k).factorial * m ^ k := by
        intro k
        induction k with
        | zero => intro _; simp
        | succ k ih =>
          intro hkm
          have h1 : m - k = (m - (k + 1)) + 1 := by omega
          have hstep := ih (by omega)
          calc
            m.factorial ≤ (m - k).factorial * m ^ k := hstep
            _ = ((m - (k + 1)) + 1).factorial * m ^ k := by rw [h1]
            _ = (m - (k + 1) + 1) * (m - (k + 1)).factorial * m ^ k := by rw [Nat.factorial_succ]
            _ ≤ m * (m - (k + 1)).factorial * m ^ k := by gcongr; omega
            _ = (m - (k + 1)).factorial * m ^ (k + 1) := by rw [pow_succ]; ring
      exact hgen l hm
    have hden : (0 : ℝ) < ((m - l).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    rw [div_le_iff₀ hden]
    exact_mod_cast (by simpa [mul_comm] using hnat : m.factorial ≤ m ^ l * (m - l).factorial)
  have hsqrt_le : Real.sqrt ((m.factorial : ℝ) / ((m - l).factorial : ℝ)) ≤
      (m : ℝ) ^ ((l : ℝ) / 2) := by
    calc
      Real.sqrt ((m.factorial : ℝ) / ((m - l).factorial : ℝ))
        ≤ Real.sqrt ((m : ℝ) ^ l) := Real.sqrt_le_sqrt hfac_le
      _ = ((m : ℝ) ^ l) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow _
      _ = (m : ℝ) ^ ((l : ℝ) / 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hm_pos)]; congr 1; ring
  -- Step 2: C(m + l - k - 1, l - 1) ≤ (m + l - k - 1)^(l - 1) ≤ (2m)^(l - 1)
  have hchoose_le : (((m + l - k - 1).choose (l - 1) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (l - 1) * (m : ℝ) ^ (l - 1) := by
    have h1 : (m + l - k - 1).choose (l - 1) ≤ (m + l - k - 1) ^ (l - 1) := by
      calc
        (m + l - k - 1).choose (l - 1)
          = (m + l - k - 1).descFactorial (l - 1) / (l - 1).factorial :=
              Nat.choose_eq_descFactorial_div_factorial _ _
        _ ≤ (m + l - k - 1).descFactorial (l - 1) := Nat.div_le_self _ _
        _ ≤ (m + l - k - 1) ^ (l - 1) := Nat.descFactorial_le_pow _ _
    have h2 : m + l - k - 1 ≤ 2 * m := by omega
    have h3 : (m + l - k - 1).choose (l - 1) ≤ (2 * m) ^ (l - 1) :=
      h1.trans (Nat.pow_le_pow_left h2 _)
    have h3r : (((m + l - k - 1).choose (l - 1) : ℕ) : ℝ) ≤ ((2 * m : ℕ) : ℝ) ^ (l - 1) := by
      exact_mod_cast h3
    simpa [Nat.cast_mul, mul_pow] using h3r
  -- Step 3: 1 / l! ≤ 1 and combine powers of m
  have hlfac_ge1 : (1 : ℝ) ≤ (l.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos l
  have hdiv_le : Real.sqrt ((m.factorial : ℝ) / ((m - l).factorial : ℝ)) / (l.factorial : ℝ) ≤
      (m : ℝ) ^ ((l : ℝ) / 2) :=
    (div_le_self (Real.sqrt_nonneg _) hlfac_ge1).trans hsqrt_le
  have hpow_comb : (m : ℝ) ^ ((l : ℝ) / 2) * (m : ℝ) ^ (l - 1) =
      (m : ℝ) ^ (3 * (l : ℝ) / 2 - 1) := by
    rw [← Real.rpow_natCast (m : ℝ) (l - 1), ← Real.rpow_add hm_pos, Nat.cast_sub hl, Nat.cast_one]
    congr 1; ring
  calc
    (Real.sqrt ((m.factorial : ℝ) / ((m - l).factorial : ℝ)) / (l.factorial : ℝ)) *
        (((m + l - k - 1).choose (l - 1) : ℕ) : ℝ)
      ≤ (m : ℝ) ^ ((l : ℝ) / 2) * ((2 : ℝ) ^ (l - 1) * (m : ℝ) ^ (l - 1)) :=
        mul_le_mul hdiv_le hchoose_le (Nat.cast_nonneg _) (by positivity)
    _ = (2 : ℝ) ^ (l - 1) * ((m : ℝ) ^ ((l : ℝ) / 2) * (m : ℝ) ^ (l - 1)) := by ring
    _ = (2 : ℝ) ^ (l - 1) * (m : ℝ) ^ (3 * (l : ℝ) / 2 - 1) := by rw [hpow_comb]

/-- **Sec. 4.2 Main Reconstruction Theorem Eq. (7) (pp. 11–12 of arXiv:0910.3571v1)**:
for any `l ≥ 1` and any infinite density matrix `ρ : ℕ → ℕ → ℂ` satisfying the decay condition
Eq. (6) `lim_{m→∞} m^{3l/2 - 1} |ρ_{m, m-l}| = 0`, the infinite reconstruction series Eq. (7)
converges to `ρ_{n + l, n}` for EVERY `n : ℕ`! -/
public theorem reconstruction_formula_eq7 {l : ℕ} (hl : 1 ≤ l)
    (ρ : ℕ → ℕ → ℂ)
    (hdecay : Tendsto (fun m : ℕ => (m : ℝ) ^ (3 * (l : ℝ) / 2 - 1) * ‖ρ m (m - l)‖)
      atTop (𝓝 0))
    (n : ℕ) :
    let c : ℕ → ℂ := fun m =>
      if l ≤ m then
        ((-1 : ℂ) ^ l / (l.factorial : ℂ)) *
          ((Real.sqrt ((m.factorial : ℝ) / ((m - l).factorial : ℝ)) : ℝ) : ℂ) * ρ m (m - l)
      else 0
    let d : ℕ → ℂ := fun s => ∑ j ∈ Finset.range (l + 1), aBinom l j * c (s + j)
    Tendsto (fun K : ℕ =>
      (-1 : ℂ) ^ l * (l.factorial : ℂ) *
        ((Real.sqrt ((n.factorial : ℝ) / ((n + l).factorial : ℝ)) : ℝ) : ℂ) *
        ∑ s ∈ Finset.range (K + 1), bBinom l s * d (n + l + s))
      atTop (𝓝 (ρ (n + l) n)) := by
  let c : ℕ → ℂ := fun m =>
    if l ≤ m then
      ((-1 : ℂ) ^ l / (l.factorial : ℂ)) *
        ((Real.sqrt ((m.factorial : ℝ) / ((m - l).factorial : ℝ)) : ℝ) : ℂ) * ρ m (m - l)
    else 0
  have hband : ∀ j, l < j → aBinom l j = 0 := fun j hj => by simp [aBinom, not_le.mpr hj]
  have hinv := (binom_toeplitz_formal_inverse hl).2
  have hlim : ∀ j ∈ Finset.Icc 1 l,
      Tendsto (fun m : ℕ => aBinom l j * bBinom l (m - (n + l) - j) * c m) atTop (𝓝 0) := by
    intro j hj
    simp only [Finset.mem_Icc] at hj
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hupper : Tendsto (fun m : ℕ =>
        ‖aBinom l j‖ * ((2 : ℝ) ^ (l - 1) * ((m : ℝ) ^ (3 * (l : ℝ) / 2 - 1) * ‖ρ m (m - l)‖)))
        atTop (𝓝 0) := by
      simpa using ((hdecay.const_mul ((2 : ℝ) ^ (l - 1))).const_mul ‖aBinom l j‖)
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hupper
    filter_upwards [eventually_ge_atTop (n + l + j)] with m hm
    have hml : l ≤ m := by omega
    have hsub_le : m - (n + l) - j ≤ m - j := by omega
    have hb_mono : (((m - (n + l) - j + l - 1).choose (l - 1) : ℕ) : ℝ) ≤
        (((m + l - j - 1).choose (l - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_le_choose (l - 1) (by omega)
    have hnorm_c : ‖c m‖ =
        (Real.sqrt ((m.factorial : ℝ) / ((m - l).factorial : ℝ)) / (l.factorial : ℝ)) *
          ‖ρ m (m - l)‖ := by
      simp only [c, hml, ↓reduceIte, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow,
        Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      ring
    have hnorm_b : ‖bBinom l (m - (n + l) - j)‖ =
        (((m - (n + l) - j + l - 1).choose (l - 1) : ℕ) : ℝ) := by
      simp [bBinom]
    rw [norm_mul, norm_mul, hnorm_b, hnorm_c]
    have hgb := sec42_growth_bound hl hj.1 hj.2 hml
    calc
      ‖aBinom l j‖ * (((m - (n + l) - j + l - 1).choose (l - 1) : ℕ) : ℝ) *
          (Real.sqrt ((m.factorial : ℝ) / ((m - l).factorial : ℝ)) / (l.factorial : ℝ) *
            ‖ρ m (m - l)‖)
        ≤ ‖aBinom l j‖ * (((m + l - j - 1).choose (l - 1) : ℕ) : ℝ) *
            (Real.sqrt ((m.factorial : ℝ) / ((m - l).factorial : ℝ)) / (l.factorial : ℝ) *
              ‖ρ m (m - l)‖) := by
            gcongr
      _ = ‖aBinom l j‖ *
            ((Real.sqrt ((m.factorial : ℝ) / ((m - l).factorial : ℝ)) / (l.factorial : ℝ)) *
              (((m + l - j - 1).choose (l - 1) : ℕ) : ℝ)) * ‖ρ m (m - l)‖ := by ring
      _ ≤ ‖aBinom l j‖ * ((2 : ℝ) ^ (l - 1) * (m : ℝ) ^ (3 * (l : ℝ) / 2 - 1)) * ‖ρ m (m - l)‖ := by
            gcongr
      _ = ‖aBinom l j‖ * ((2 : ℝ) ^ (l - 1) * ((m : ℝ) ^ (3 * (l : ℝ) / 2 - 1) * ‖ρ m (m - l)‖)) := by
            ring
  have hconv := lemma3b_infinite_toeplitz_inversion hl hband hinv c (n + l) hlim
  have hscale :
      (-1 : ℂ) ^ l * (l.factorial : ℂ) *
        ((Real.sqrt ((n.factorial : ℝ) / ((n + l).factorial : ℝ)) : ℝ) : ℂ) * c (n + l) =
      ρ (n + l) n := by
    have hle : l ≤ n + l := Nat.le_add_left l n
    simp only [c, hle, ↓reduceIte, Nat.add_sub_cancel]
    have hsign : (-1 : ℂ) ^ l * (-1 : ℂ) ^ l = 1 := by
      rw [← mul_pow]; norm_num
    have hfac : (l.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
    have hsqrt_prod :
        Real.sqrt ((n.factorial : ℝ) / ((n + l).factorial : ℝ)) *
          Real.sqrt (((n + l).factorial : ℝ) / (n.factorial : ℝ)) = 1 := by
      rw [← Real.sqrt_mul (by positivity)]
      have h1 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have h2 : ((n + l).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + l))
      rw [show (n.factorial : ℝ) / ((n + l).factorial : ℝ) *
          (((n + l).factorial : ℝ) / (n.factorial : ℝ)) = 1 by field_simp [h1, h2],
        Real.sqrt_one]
    have hsqrt_c :
        ((Real.sqrt ((n.factorial : ℝ) / ((n + l).factorial : ℝ)) : ℝ) : ℂ) *
          ((Real.sqrt (((n + l).factorial : ℝ) / (n.factorial : ℝ)) : ℝ) : ℂ) = 1 := by
      exact_mod_cast hsqrt_prod
    calc
      (-1 : ℂ) ^ l * (l.factorial : ℂ) *
          ((Real.sqrt ((n.factorial : ℝ) / ((n + l).factorial : ℝ)) : ℝ) : ℂ) *
          ((-1 : ℂ) ^ l / (l.factorial : ℂ) *
            ((Real.sqrt (((n + l).factorial : ℝ) / (n.factorial : ℝ)) : ℝ) : ℂ) *
            ρ (n + l) n)
        = ((-1 : ℂ) ^ l * (-1 : ℂ) ^ l) * ((l.factorial : ℂ) / (l.factorial : ℂ)) *
            (((Real.sqrt ((n.factorial : ℝ) / ((n + l).factorial : ℝ)) : ℝ) : ℂ) *
              ((Real.sqrt (((n + l).factorial : ℝ) / (n.factorial : ℝ)) : ℝ) : ℂ)) *
            ρ (n + l) n := by ring
      _ = ρ (n + l) n := by rw [hsign, div_self hfac, hsqrt_c]; ring
  simpa only [hscale] using hconv.const_mul
    ((-1 : ℂ) ^ l * (l.factorial : ℂ) *
      ((Real.sqrt ((n.factorial : ℝ) / ((n + l).factorial : ℝ)) : ℝ) : ℂ))

/-- **Remark 2 (pp. 12–13 of arXiv:0910.3571v1)**:
for the pure state `|ψ⟩ = (√6 / π) ∑_{n≥1} (1/n) |n⟩`, `|ρ_{m, m-l}| = (6 / π²) / (m (m - l))`;
whenever `l ≥ 2`, the decay ratio `m^{3l/2 - 1} / (m (m - l)) ≥ 1` for all `m > l` (and in fact
`≥ m^{3(l-2)/2}`), so it does not tend to `0` and condition Eq. (6) fails for all `l ≥ 2`. -/
public theorem remark2_harmonic_state_fails_eq6 {l : ℕ} (hl : 2 ≤ l) :
    (∀ m : ℕ, l < m →
      (1 : ℝ) ≤ (m : ℝ) ^ (3 * (l : ℝ) / 2 - 1) / ((m : ℝ) * ((m : ℝ) - (l : ℝ)))) ∧
    ¬ Tendsto (fun m : ℕ =>
      (m : ℝ) ^ (3 * (l : ℝ) / 2 - 1) / ((m : ℝ) * ((m : ℝ) - (l : ℝ)))) atTop (𝓝 0) := by
  have hge1 : ∀ m : ℕ, l < m →
      (1 : ℝ) ≤ (m : ℝ) ^ (3 * (l : ℝ) / 2 - 1) / ((m : ℝ) * ((m : ℝ) - (l : ℝ))) := by
    intro m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hml_pos : (0 : ℝ) < (m : ℝ) - (l : ℝ) := by
      have : (l : ℝ) < (m : ℝ) := by exact_mod_cast hm
      linarith
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    have hl2 : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
    have hden_le : (m : ℝ) * ((m : ℝ) - (l : ℝ)) ≤ (m : ℝ) ^ (2 : ℝ) := by
      rw [Real.rpow_two]
      nlinarith [show (0 : ℝ) ≤ (l : ℝ) by positivity]
    have hnum_ge : (m : ℝ) ^ (2 : ℝ) ≤ (m : ℝ) ^ (3 * (l : ℝ) / 2 - 1) :=
      Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith)
    rw [one_le_div (mul_pos hm_pos hml_pos)]
    exact hden_le.trans hnum_ge
  refine ⟨hge1, ?_⟩
  intro hlim
  have hle : (1 : ℝ) ≤ 0 := ge_of_tendsto hlim (by
    filter_upwards [eventually_gt_atTop l] with m hm
    exact hge1 m hm)
  norm_num at hle

/-! ## Section 4: Lemma 4 Maclaurin coefficients & Example 1 exact inversion (pp. 13–17) -/

/-- **Lemma 4(a) of arXiv:0910.3571v1 (p. 13)**:
the `k`-th Maclaurin coefficient `(1/k!) d^k/dλ^k [(1 - λ)^p λ^q]|_{λ=0}` equals
`(-1)^{k - q} C(p, k - q)` when `q ≤ k ≤ p + q` and `0` otherwise. -/
public theorem lemma4a_maclaurin_coeff (p q k : ℕ) :
    ((1 - Polynomial.X : Polynomial ℝ) ^ p * Polynomial.X ^ q).coeff k =
      if q ≤ k ∧ k ≤ p + q then (-1 : ℝ) ^ (k - q) * (p.choose (k - q) : ℝ) else 0 := by
  rw [Polynomial.coeff_mul_X_pow']
  by_cases hqk : q ≤ k
  · simp only [hqk, ↓reduceIte, true_and]
    rw [sub_eq_add_neg, add_pow]
    have hterm : ∀ m : ℕ,
        (1 : Polynomial ℝ) ^ m * (-Polynomial.X : Polynomial ℝ) ^ (p - m) * (p.choose m : Polynomial ℝ) =
        Polynomial.C ((-1 : ℝ) ^ (p - m) * (p.choose m : ℝ)) * Polynomial.X ^ (p - m) := by
      intro m
      rw [one_pow, one_mul, neg_eq_neg_one_mul, mul_pow]
      have h1 : (-1 : Polynomial ℝ) ^ (p - m) = Polynomial.C ((-1 : ℝ) ^ (p - m)) := by
        rw [map_pow, map_neg, map_one]
      have h2 : (p.choose m : Polynomial ℝ) = Polynomial.C (p.choose m : ℝ) := by simp
      rw [h1, h2, map_mul]; ring
    have hsum : (∑ m ∈ Finset.range (p + 1),
        (1 : Polynomial ℝ) ^ m * (-Polynomial.X : Polynomial ℝ) ^ (p - m) * (p.choose m : Polynomial ℝ)) =
      ∑ m ∈ Finset.range (p + 1),
        Polynomial.C ((-1 : ℝ) ^ (p - m) * (p.choose m : ℝ)) * Polynomial.X ^ (p - m) :=
      Finset.sum_congr rfl fun m _ => hterm m
    rw [hsum]
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hkp : k - q ≤ p
    · have hkp' : k ≤ p + q := by omega
      simp only [hkp', ↓reduceIte]
      rw [Finset.sum_eq_single (p - (k - q))]
      · have hsub : p - (p - (k - q)) = k - q := by omega
        rw [hsub, Nat.choose_symm hkp]; simp
      · intro m hm hne
        have hmp : m ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        have hne' : ¬(k - q = p - m) := by omega
        simp [hne']
      · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim
    · have hkp' : ¬(k ≤ p + q) := by omega
      simp only [hkp', ↓reduceIte]
      refine Finset.sum_eq_zero fun m hm => ?_
      have hmp : m ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hne : ¬(k - q = p - m) := by omega
      simp [hne]
  · simp [hqk]

/-- **Example 1 of arXiv:0910.3571v1 (pp. 16–17, Eq. 13)**:
for `s = 1, h = 0` (`A^{1,0}_{pp} = p + 1`, `A^{1,0}_{p,p+1} = -(2p+2)`, `A^{1,0}_{p,p+2} = p + 2`),
the `3 × 3` leading block and its inverse `B^{1,0}` satisfy `A^{1,0} B^{1,0} = I` and Eq. (13)
recovers `(ρ_{00}, ρ_{11}, ρ_{22}) = (α₀, α₁, α₂)` exactly. -/
public theorem example1_exact_reconstruction_eq13 (α₀ α₁ α₂ : ℝ) :
    let A : Matrix (Fin 3) (Fin 3) ℝ := !![1, -2, 2; 0, 2, -4; 0, 0, 3]
    let B : Matrix (Fin 3) (Fin 3) ℝ := !![1, 1, 2 / 3; 0, 1 / 2, 2 / 3; 0, 0, 1 / 3]
    let d : Fin 3 → ℝ := ![α₀ - 2 * α₁ + 2 * α₂, 2 * α₁ - 4 * α₂, 3 * α₂]
    A * B = 1 ∧ B * A = 1 ∧ Matrix.mulVec B d = ![α₀, α₁, α₂] := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

end

end QatlibQuantumMeasurement.Papers.DispPhoton09
