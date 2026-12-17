module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import QatlibQuantumMeasurement.Papers.NgTrine12.Radius

@[expose] public section

set_option autoImplicit false

open scoped BigOperators ComplexOrder Matrix
open MeasureTheory

/-!
# Minimax Mean Estimator for the Trine (`NgTrine12`)

Complete formalization of all analytical results and confirmed errata of Hui Khoon Ng,
Kia Tan Benjamin Phuah, and Berthold-Georg Englert, *Minimax mean estimator for the trine*,
arXiv:1207.0183v1.
-/

namespace QatlibQuantumMeasurement.Papers.NgTrine12

/-! ### Part 1: Classical `K`-Sided Die (Sec. 2, Eqs. 1–2, 11–18) -/

/-- Outcome count `n_k(c)` of face `k` in a length-`N` data sequence `c : Fin N → Fin K`. -/
public def clickCount {N K : ℕ} (c : Fin N → Fin K) (k : Fin K) : ℕ :=
  (Finset.univ.filter fun i : Fin N => c i = k).card

/-- Multinomial sequence likelihood `L(c | p) = ∏_i p(c_i)` (Eq. 3). -/
public def seqLik {N K : ℕ} (p : Fin K → ℝ) (c : Fin N → Fin K) : ℝ :=
  ∏ i : Fin N, p (c i)

/-- Repaired classical Dirichlet moment `M_β(n) = 2 ∏_k Γ(n_k + β) / Γ(N + Kβ)`
(repaired Eq. 12; cf. `erratum_e001_classical_moment_gamma_denom`). -/
public noncomputable def classicalMoment {K : ℕ} (β : ℝ) (n : Fin K → ℕ) : ℝ :=
  2 * (∏ k : Fin K, Real.Gamma ((n k : ℝ) + β)) /
    Real.Gamma (((∑ k : Fin K, n k : ℕ) : ℝ) + (K : ℝ) * β)

/-- Classical mean estimator `(p̂_k)_{ME}^{(β)} = (n_k + β) / (N + Kβ)` (Eq. 13). -/
public noncomputable def classicalMeanEst {N K : ℕ} (β : ℝ) (c : Fin N → Fin K) (k : Fin K) : ℝ :=
  ((clickCount c k : ℝ) + β) / ((N : ℝ) + (K : ℝ) * β)

/-- Mean squared error `MSE(p, p̂) = ∑_{D_N} L(D_N | p) ∑_k (p_k - p̂_k(D_N))²` (Eq. 15). -/
public def classicalMSE {N K : ℕ} (p : Fin K → ℝ) (est : (Fin N → Fin K) → (Fin K → ℝ)) : ℝ :=
  ∑ c : Fin N → Fin K, seqLik p c * ∑ k : Fin K, (p k - est c k) ^ 2

private lemma multinomial_moments {K : ℕ} (p : Fin K → ℝ) (hp_sum : ∑ k : Fin K, p k = 1) :
    ∀ (N : ℕ),
      (∑ c : Fin N → Fin K, seqLik p c = 1) ∧
      (∀ k : Fin K, ∑ c : Fin N → Fin K, seqLik p c * (clickCount c k : ℝ) = (N : ℝ) * p k) ∧
      (∀ k : Fin K, ∑ c : Fin N → Fin K, seqLik p c * (clickCount c k : ℝ) ^ 2 =
        (N : ℝ) * p k * (1 - p k) + ((N : ℝ) * p k) ^ 2) := by
  intro N
  induction N with
  | zero =>
    refine ⟨by simp [seqLik], fun k => by simp [clickCount], fun k => by simp [clickCount]⟩
  | succ N ih =>
    rcases ih with ⟨h0, h1, h2⟩
    have hsplit : ∀ (f : (Fin (N + 1) → Fin K) → ℝ),
        ∑ c : Fin (N + 1) → Fin K, f c =
          ∑ a : Fin K, ∑ c : Fin N → Fin K, f (Fin.cons (α := fun _ => Fin K) a c) := by
      intro f
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (N + 1) => Fin K)).symm _ _ fun c => ?_
      simp
    have hlik : ∀ (a : Fin K) (c : Fin N → Fin K),
        seqLik p (Fin.cons (α := fun _ => Fin K) a c) = p a * seqLik p c := fun a c => by
      simp [seqLik, Fin.prod_univ_succ]
    have hcnt : ∀ (a k : Fin K) (c : Fin N → Fin K),
        (clickCount (Fin.cons (α := fun _ => Fin K) a c) k : ℝ) =
          (if a = k then (1 : ℝ) else 0) + (clickCount c k : ℝ) := by
      intro a k c
      unfold clickCount
      have hcard : (Finset.univ.filter fun i : Fin (N + 1) => Fin.cons (α := fun _ => Fin K) a c i = k).card =
          (if a = k then 1 else 0) + (Finset.univ.filter fun i : Fin N => c i = k).card := by
        rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
        rfl
      have hcast : (((if a = k then (1 : ℕ) else 0) : ℕ) : ℝ) = if a = k then (1 : ℝ) else 0 := by
        split_ifs <;> simp
      rw [hcard, Nat.cast_add, hcast]
    refine ⟨?_, ?_, ?_⟩
    · rw [hsplit]
      simp_rw [hlik, ← Finset.mul_sum, h0, mul_one]
      exact hp_sum
    · intro k
      rw [hsplit]
      have hstep : ∀ a : Fin K,
          ∑ c : Fin N → Fin K, seqLik p (Fin.cons (α := fun _ => Fin K) a c) *
              (clickCount (Fin.cons (α := fun _ => Fin K) a c) k : ℝ) =
            p a * ((if a = k then (1 : ℝ) else 0) + (N : ℝ) * p k) := fun a => by
        have hrew : ∀ c : Fin N → Fin K,
            seqLik p (Fin.cons (α := fun _ => Fin K) a c) *
                (clickCount (Fin.cons (α := fun _ => Fin K) a c) k : ℝ) =
              p a * (seqLik p c * (if a = k then (1 : ℝ) else 0) +
                     seqLik p c * (clickCount c k : ℝ)) := fun c => by
          rw [hlik, hcnt]; ring
        simp_rw [hrew, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, h0, one_mul, h1 k]
      simp_rw [hstep, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hp_sum, one_mul]
      have hind : ∑ a : Fin K, p a * (if a = k then (1 : ℝ) else 0) = p k := by
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hind]
      push_cast
      ring
    · intro k
      rw [hsplit]
      have hstep : ∀ a : Fin K,
          ∑ c : Fin N → Fin K, seqLik p (Fin.cons (α := fun _ => Fin K) a c) *
              (clickCount (Fin.cons (α := fun _ => Fin K) a c) k : ℝ) ^ 2 =
            p a * ((if a = k then (1 : ℝ) else 0) +
              2 * (if a = k then (1 : ℝ) else 0) * ((N : ℝ) * p k) +
              ((N : ℝ) * p k * (1 - p k) + ((N : ℝ) * p k) ^ 2)) := fun a => by
        have hsq : ∀ c : Fin N → Fin K,
            seqLik p (Fin.cons (α := fun _ => Fin K) a c) *
                (clickCount (Fin.cons (α := fun _ => Fin K) a c) k : ℝ) ^ 2 =
              p a * ((if a = k then (1 : ℝ) else 0) * seqLik p c +
                2 * (if a = k then (1 : ℝ) else 0) * (seqLik p c * (clickCount c k : ℝ)) +
                seqLik p c * (clickCount c k : ℝ) ^ 2) := fun c => by
          rw [hlik, hcnt]
          by_cases hak : a = k <;> simp [hak] <;> ring
        simp_rw [hsq, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, h0, mul_one,
          h1 k, h2 k]
      simp_rw [hstep, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hp_sum, one_mul]
      have hind1 : ∑ a : Fin K, p a * (if a = k then (1 : ℝ) else 0) = p k := by
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hind2 : ∑ a : Fin K, p a * (2 * (if a = k then (1 : ℝ) else 0) * ((N : ℝ) * p k)) =
          2 * (N : ℝ) * p k ^ 2 := by
        have hterm : ∀ a : Fin K, p a * (2 * (if a = k then (1 : ℝ) else 0) * ((N : ℝ) * p k)) =
            if a = k then 2 * (N : ℝ) * p k ^ 2 else 0 := fun a => by
          split_ifs with h
          · subst h; ring
          · ring
        simp_rw [hterm]
        simp
      rw [hind1, hind2]
      push_cast
      ring

/-- **Sec. 2 (Eqs. 1–2, 11, repaired 12, 13–18 — Classical `K`-Sided Die & Minimax Optimality)**:
For any `K ≥ 1` and `N ≥ 1`:
1. **Dual frame (Eqs. 1–2)**: `Π_k = Λ_k = |k⟩⟨k|` satisfy `∑ Π_k = 1`, `Tr(Π_k Λ_l) = δ_{kl}`,
   and `ρ(p) = ∑ p_k Λ_k` satisfies `Tr(ρ(p) Π_k) = p_k`;
2. **Moment ratio & convex-combination form (Eqs. 11, repaired 12, 13–14)**: for all `β > 0`,
   `classicalMoment β (update n k (n k + 1)) / classicalMoment β n = (n_k + β)/(N + Kβ) =
   (1/K) a_N^{(β)} + (n_k/N) b_N^{(β)}`, and `∑_k (p̂_k)_{ME}^{(β)} = 1`;
3. **Exact multinomial MSE (Eq. 16)**: on the simplex `∑ p_k = 1`,
   `classicalMSE p (classicalMeanEst β) = ((β² K² - N) ∑ p_k² + (N - β² K)) / (N + Kβ)²`;
4. **Minimax optimality over `β > 0` (Eqs. 17–18)**: for `2 ≤ K` and `1 ≤ N`, `1/K ≤ ∑ p_k² ≤ 1`
   on the simplex, `β* = √N / K` gives constant risk `(K - 1) / (K (√N + 1)²)`, and every `β > 0`
   has worst-case MSE `max(MSE(uniform, β), MSE(vertex, β)) ≥ (K - 1)/(K (√N + 1)²)` with equality
   iff `β = √N / K`;
5. **Constant-risk Bayes minimaxity (p. 7)**: if a prior-weighted average of `MSE(·, est)` is
   minimized by an estimator `est*` of constant risk `C`, then `sup_p MSE(p, est) ≥ C` for EVERY
   estimator `est`. -/
public theorem classicalDie_frame_and_minimax_sec2 {K N : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N) :
    let E : Fin K → Matrix (Fin K) (Fin K) ℂ := fun k => Matrix.single k k 1
    (∑ k : Fin K, E k = 1) ∧
    (∀ k l : Fin K, (E k * E l).trace = if k = l then 1 else 0) ∧
    (∀ (p : Fin K → ℝ) (k : Fin K), ((∑ j : Fin K, (p j : ℂ) • E j) * E k).trace.re = p k) ∧
    (∀ {β : ℝ} (n : Fin K → ℕ), 0 < β → ∑ j : Fin K, n j = N →
      let aN := 1 / (1 + (N : ℝ) / (β * (K : ℝ)))
      let bN := 1 / (1 + β * (K : ℝ) / (N : ℝ))
      (∀ k : Fin K,
        classicalMoment β (Function.update n k (n k + 1)) / classicalMoment β n =
          ((n k : ℝ) + β) / ((N : ℝ) + (K : ℝ) * β) ∧
        ((n k : ℝ) + β) / ((N : ℝ) + (K : ℝ) * β) =
          (1 / (K : ℝ)) * aN + ((n k : ℝ) / (N : ℝ)) * bN) ∧
      (∑ k : Fin K, ((n k : ℝ) + β) / ((N : ℝ) + (K : ℝ) * β) = 1)) ∧
    (∀ (p : Fin K → ℝ) (β : ℝ), ∑ k : Fin K, p k = 1 → 0 < β →
      classicalMSE (N := N) p (classicalMeanEst β) =
        ((β ^ 2 * (K : ℝ) ^ 2 - (N : ℝ)) * (∑ k : Fin K, p k ^ 2) + ((N : ℝ) - β ^ 2 * (K : ℝ))) /
          ((N : ℝ) + (K : ℝ) * β) ^ 2) ∧
    (∀ p : Fin K → ℝ, (∀ k, 0 ≤ p k) → ∑ k : Fin K, p k = 1 →
      1 / (K : ℝ) ≤ ∑ k : Fin K, p k ^ 2 ∧ ∑ k : Fin K, p k ^ 2 ≤ 1) ∧
    (∀ (p : Fin K → ℝ), ∑ k : Fin K, p k = 1 →
      classicalMSE (N := N) p (classicalMeanEst (Real.sqrt (N : ℝ) / (K : ℝ))) =
        ((K : ℝ) - 1) / ((K : ℝ) * (Real.sqrt (N : ℝ) + 1) ^ 2)) ∧
    (2 ≤ K → ∀ {β : ℝ}, 0 < β →
      let unif : Fin K → ℝ := fun _ => 1 / (K : ℝ)
      let vtx : Fin K → ℝ := fun k => if k.val = 0 then 1 else 0
      let C := ((K : ℝ) - 1) / ((K : ℝ) * (Real.sqrt (N : ℝ) + 1) ^ 2)
      C ≤ max (classicalMSE (N := N) unif (classicalMeanEst β))
              (classicalMSE (N := N) vtx (classicalMeanEst β)) ∧
      (max (classicalMSE (N := N) unif (classicalMeanEst β))
           (classicalMSE (N := N) vtx (classicalMeanEst β)) = C ↔
        β = Real.sqrt (N : ℝ) / (K : ℝ))) ∧
    (∀ {m : ℕ} (w : Fin m → ℝ) (pts : Fin m → Fin K → ℝ)
      (est : (Fin N → Fin K) → (Fin K → ℝ)) (C : ℝ),
      (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
      C ≤ ∑ i : Fin m, w i * classicalMSE (N := N) (pts i) est →
      ∃ i : Fin m, C ≤ classicalMSE (N := N) (pts i) est) := by
  intro E
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hE_sum : ∑ k : Fin K, E k = 1 := by
    ext i j
    simp only [Matrix.sum_apply, E, Matrix.single_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ => ?_
      have : ¬(k = i ∧ k = j) := fun ⟨h1, h2⟩ => hij (h1.symm.trans h2)
      simp [this]
  have hE_orth : ∀ k l : Fin K, (E k * E l).trace = if k = l then 1 else 0 := by
    intro k l
    have hmul : E k * E l = if k = l then E k else 0 := by
      ext i j
      simp only [Matrix.mul_apply, E, Matrix.single_apply]
      split_ifs with hkl
      · subst hkl
        by_cases hki : k = i
        · subst hki
          by_cases hkj : k = j
          · subst hkj; simp
          · simp [hkj]
        · simp [hki]
      · simp only [Matrix.zero_apply]
        refine Finset.sum_eq_zero fun r _ => ?_
        by_cases h1 : k = r
        · subst h1; simp [Ne.symm hkl]
        · simp [h1]
    rw [hmul]
    split_ifs
    · simp [Matrix.trace, E]
    · simp
  have hBorn : ∀ (p : Fin K → ℝ) (k : Fin K),
      ((∑ j : Fin K, (p j : ℂ) • E j) * E k).trace.re = p k := by
    intro p k
    rw [Matrix.sum_mul, Matrix.trace_sum]
    simp_rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, hE_orth, mul_ite, mul_one, mul_zero]
    simp
  have hMomRatio : ∀ {β : ℝ} (n : Fin K → ℕ), 0 < β → ∑ j : Fin K, n j = N →
      let aN := 1 / (1 + (N : ℝ) / (β * (K : ℝ)))
      let bN := 1 / (1 + β * (K : ℝ) / (N : ℝ))
      (∀ k : Fin K,
        classicalMoment β (Function.update n k (n k + 1)) / classicalMoment β n =
          ((n k : ℝ) + β) / ((N : ℝ) + (K : ℝ) * β) ∧
        ((n k : ℝ) + β) / ((N : ℝ) + (K : ℝ) * β) =
          (1 / (K : ℝ)) * aN + ((n k : ℝ) / (N : ℝ)) * bN) ∧
      (∑ k : Fin K, ((n k : ℝ) + β) / ((N : ℝ) + (K : ℝ) * β) = 1) := by
    intro β n hβ hsum aN bN
    have hden_pos : 0 < (N : ℝ) + (K : ℝ) * β := by positivity
    refine ⟨fun k => ⟨?_, ?_⟩, ?_⟩
    · unfold classicalMoment
      have hsum_upd : ∑ j : Fin K, Function.update n k (n k + 1) j = N + 1 := by
        have h1 := Finset.add_sum_erase Finset.univ (Function.update n k (n k + 1)) (Finset.mem_univ k)
        have h2 := Finset.add_sum_erase Finset.univ n (Finset.mem_univ k)
        have heq : ∑ x ∈ Finset.univ.erase k, Function.update n k (n k + 1) x =
            ∑ x ∈ Finset.univ.erase k, n x :=
          Finset.sum_congr rfl fun x hx => Function.update_of_ne (Finset.ne_of_mem_erase hx) _ _
        rw [Function.update_self, heq] at h1
        omega
      have hprod_upd : ∏ j : Fin K, Real.Gamma (((Function.update n k (n k + 1) j : ℕ) : ℝ) + β) =
          ((n k : ℝ) + β) * ∏ j : Fin K, Real.Gamma ((n j : ℝ) + β) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
            ← Finset.mul_prod_erase Finset.univ (fun j => Real.Gamma ((n j : ℝ) + β)) (Finset.mem_univ k)]
        have heq : ∏ x ∈ Finset.univ.erase k, Real.Gamma (((Function.update n k (n k + 1) x : ℕ) : ℝ) + β) =
            ∏ x ∈ Finset.univ.erase k, Real.Gamma ((n x : ℝ) + β) :=
          Finset.prod_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
        rw [Function.update_self, Nat.cast_add, Nat.cast_one, add_right_comm,
            Real.Gamma_add_one (by positivity), heq, mul_assoc]
      have hgam_den : Real.Gamma (((N + 1 : ℕ) : ℝ) + (K : ℝ) * β) =
          ((N : ℝ) + (K : ℝ) * β) * Real.Gamma ((N : ℝ) + (K : ℝ) * β) := by
        rw [Nat.cast_add, Nat.cast_one, add_right_comm, Real.Gamma_add_one hden_pos.ne']
      have hprod_pos : 0 < ∏ j : Fin K, Real.Gamma ((n j : ℝ) + β) :=
        Finset.prod_pos fun j _ => Real.Gamma_pos_of_pos (by positivity)
      have hgam_pos : 0 < Real.Gamma ((N : ℝ) + (K : ℝ) * β) := Real.Gamma_pos_of_pos hden_pos
      rw [hsum_upd, hsum, hprod_upd, hgam_den]
      field_simp [hprod_pos.ne', hgam_pos.ne', hden_pos.ne']
    · dsimp only [aN, bN]
      have hβK : 0 < β * (K : ℝ) := mul_pos hβ hKpos
      have h1 : 1 + (N : ℝ) / (β * (K : ℝ)) ≠ 0 := by positivity
      have h2 : 1 + β * (K : ℝ) / (N : ℝ) ≠ 0 := by positivity
      field_simp [hKpos.ne', hNpos.ne', hβK.ne', hden_pos.ne', h1, h2]
      ring
    · rw [← Finset.sum_div, Finset.sum_add_distrib, ← Nat.cast_sum, hsum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_self hden_pos.ne']
  have hMSE : ∀ (p : Fin K → ℝ) (β : ℝ), ∑ k : Fin K, p k = 1 → 0 < β →
      classicalMSE (N := N) p (classicalMeanEst β) =
        ((β ^ 2 * (K : ℝ) ^ 2 - (N : ℝ)) * (∑ k : Fin K, p k ^ 2) + ((N : ℝ) - β ^ 2 * (K : ℝ))) /
          ((N : ℝ) + (K : ℝ) * β) ^ 2 := by
    intro p β hp_sum hβ
    have hden_pos : 0 < (N : ℝ) + (K : ℝ) * β := by positivity
    rcases multinomial_moments p hp_sum N with ⟨hm0, hm1, hm2⟩
    unfold classicalMSE classicalMeanEst
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm : ∀ k : Fin K,
        ∑ c : Fin N → Fin K, seqLik p c * (p k - ((clickCount c k : ℝ) + β) / ((N : ℝ) + (K : ℝ) * β)) ^ 2 =
          ((β ^ 2 * (K : ℝ) ^ 2 - (N : ℝ)) * p k ^ 2 + ((N : ℝ) - 2 * β ^ 2 * (K : ℝ)) * p k + β ^ 2) /
            ((N : ℝ) + (K : ℝ) * β) ^ 2 := by
      intro k
      set D := (N : ℝ) + (K : ℝ) * β
      have hexp : ∀ c : Fin N → Fin K,
          seqLik p c * (p k - ((clickCount c k : ℝ) + β) / D) ^ 2 =
            ((p k * D - β) ^ 2 * seqLik p c -
             2 * (p k * D - β) * (seqLik p c * (clickCount c k : ℝ)) +
             seqLik p c * (clickCount c k : ℝ) ^ 2) / D ^ 2 := fun c => by
        field_simp [hden_pos.ne']; ring
      simp_rw [hexp, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, hm0, hm1 k, hm2 k]
      congr 1
      dsimp only [D]
      ring
    simp_rw [hterm, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, hp_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    congr 1
    ring
  have hSimplexSq : ∀ p : Fin K → ℝ, (∀ k, 0 ≤ p k) → ∑ k : Fin K, p k = 1 →
      1 / (K : ℝ) ≤ ∑ k : Fin K, p k ^ 2 ∧ ∑ k : Fin K, p k ^ 2 ≤ 1 := by
    intro p hp_nn hp_sum
    refine ⟨?_, ?_⟩
    · have hcs : 0 ≤ ∑ k : Fin K, (p k - 1 / (K : ℝ)) ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
      have hexp : ∑ k : Fin K, (p k - 1 / (K : ℝ)) ^ 2 = ∑ k : Fin K, p k ^ 2 - 1 / (K : ℝ) := by
        have h1 : ∀ k : Fin K, (p k - 1 / (K : ℝ)) ^ 2 =
            p k ^ 2 - (2 / (K : ℝ)) * p k + (1 / (K : ℝ)) ^ 2 := fun k => by ring
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hp_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hKpos.ne']; ring
      linarith
    · have hle : ∀ k : Fin K, p k ≤ 1 := fun k =>
        (Finset.single_le_sum (fun j _ => hp_nn j) (Finset.mem_univ k)).trans_eq hp_sum
      calc ∑ k : Fin K, p k ^ 2
          ≤ ∑ k : Fin K, p k := Finset.sum_le_sum fun k _ => by nlinarith [hp_nn k, hle k]
        _ = 1 := hp_sum
  have hConstRisk : ∀ p : Fin K → ℝ, ∑ k : Fin K, p k = 1 →
      classicalMSE (N := N) p (classicalMeanEst (Real.sqrt (N : ℝ) / (K : ℝ))) =
        ((K : ℝ) - 1) / ((K : ℝ) * (Real.sqrt (N : ℝ) + 1) ^ 2) := by
    intro p hp_sum
    have hβ_pos : 0 < Real.sqrt (N : ℝ) / (K : ℝ) := div_pos (Real.sqrt_pos.mpr hNpos) hKpos
    rw [hMSE p _ hp_sum hβ_pos]
    have hsq : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt hNpos.le
    have h1 : (Real.sqrt (N : ℝ) / (K : ℝ)) ^ 2 * (K : ℝ) ^ 2 - (N : ℝ) = 0 := by
      field_simp [hKpos.ne']; linarith
    have hden1 : (N : ℝ) + (K : ℝ) * (Real.sqrt (N : ℝ) / (K : ℝ)) =
        Real.sqrt (N : ℝ) * (Real.sqrt (N : ℝ) + 1) := by
      field_simp [hKpos.ne']; linarith
    have hnum : (N : ℝ) - (Real.sqrt (N : ℝ) / (K : ℝ)) ^ 2 * (K : ℝ) =
        (N : ℝ) * ((K : ℝ) - 1) / (K : ℝ) := by
      field_simp [hKpos.ne']; nlinarith [hsq]
    rw [h1, zero_mul, zero_add, hden1, hnum]
    have hs_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
    have hs1_pos : 0 < Real.sqrt (N : ℝ) + 1 := by positivity
    field_simp [hKpos.ne', hs_pos.ne', hs1_pos.ne']
    nlinarith [hsq]
  have hMinimaxβ : 2 ≤ K → ∀ {β : ℝ}, 0 < β →
      let unif : Fin K → ℝ := fun _ => 1 / (K : ℝ)
      let vtx : Fin K → ℝ := fun k => if k.val = 0 then 1 else 0
      let C := ((K : ℝ) - 1) / ((K : ℝ) * (Real.sqrt (N : ℝ) + 1) ^ 2)
      C ≤ max (classicalMSE (N := N) unif (classicalMeanEst β))
              (classicalMSE (N := N) vtx (classicalMeanEst β)) ∧
      (max (classicalMSE (N := N) unif (classicalMeanEst β))
           (classicalMSE (N := N) vtx (classicalMeanEst β)) = C ↔
        β = Real.sqrt (N : ℝ) / (K : ℝ)) := by
    intro hK2 β hβ unif vtx C
    have hKge2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK2
    have hKm1_pos : (0 : ℝ) < (K : ℝ) - 1 := by linarith
    have hsum_u : ∑ k : Fin K, unif k = 1 := by
      simp only [unif, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hKpos.ne']
    have hsq_u : ∑ k : Fin K, unif k ^ 2 = 1 / (K : ℝ) := by
      simp only [unif, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hKpos.ne']
    have hsum_v : ∑ k : Fin K, vtx k = 1 := by
      have h0 : (⟨0, by omega⟩ : Fin K) ∈ Finset.univ := Finset.mem_univ _
      rw [← Finset.add_sum_erase Finset.univ vtx h0]
      have hrest : ∑ x ∈ Finset.univ.erase ⟨0, by omega⟩, vtx x = 0 :=
        Finset.sum_eq_zero fun x hx => by
          have hne : x ≠ ⟨0, by omega⟩ := Finset.ne_of_mem_erase hx
          have hv : x.val ≠ 0 := fun h => hne (Fin.ext h)
          simp [vtx, hv]
      simp [vtx, hrest]
    have hsq_v : ∑ k : Fin K, vtx k ^ 2 = 1 := by
      have heq : ∀ k : Fin K, vtx k ^ 2 = vtx k := fun k => by dsimp only [vtx]; split_ifs <;> norm_num
      simp_rw [heq]; exact hsum_v
    have hMu : classicalMSE (N := N) unif (classicalMeanEst β) =
        ((N : ℝ) * ((K : ℝ) - 1) / (K : ℝ)) / ((N : ℝ) + (K : ℝ) * β) ^ 2 := by
      rw [hMSE unif β hsum_u hβ, hsq_u]
      congr 1; field_simp [hKpos.ne']; ring
    have hMv : classicalMSE (N := N) vtx (classicalMeanEst β) =
        (β ^ 2 * (K : ℝ) * ((K : ℝ) - 1)) / ((N : ℝ) + (K : ℝ) * β) ^ 2 := by
      rw [hMSE vtx β hsum_v hβ, hsq_v]
      congr 1; ring
    set s := Real.sqrt (N : ℝ)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hNpos
    have hsq : s ^ 2 = (N : ℝ) := Real.sq_sqrt hNpos.le
    have hD_pos : 0 < (N : ℝ) + (K : ℝ) * β := by positivity
    have hS1_pos : 0 < s + 1 := by positivity
    -- Compare Mu and Mv with C directly!
    have hMu_diff : classicalMSE (N := N) unif (classicalMeanEst β) - C =
        ((K : ℝ) - 1) / (K : ℝ) * (s - (K : ℝ) * β) * (2 * s ^ 2 + s + (K : ℝ) * β) /
          (((N : ℝ) + (K : ℝ) * β) ^ 2 * (s + 1) ^ 2) := by
      rw [hMu]; dsimp only [C]
      change (N : ℝ) * ((K : ℝ) - 1) / (K : ℝ) / ((N : ℝ) + (K : ℝ) * β) ^ 2 -
          ((K : ℝ) - 1) / ((K : ℝ) * (s + 1) ^ 2) = _
      field_simp [hKpos.ne', hD_pos.ne', hS1_pos.ne']
      rw [← hsq]; ring
    have hMv_diff : classicalMSE (N := N) vtx (classicalMeanEst β) - C =
        ((K : ℝ) - 1) / (K : ℝ) * s * ((K : ℝ) * β - s) * ((K : ℝ) * β * (s + 2) + s ^ 2) /
          (((N : ℝ) + (K : ℝ) * β) ^ 2 * (s + 1) ^ 2) := by
      rw [hMv]; dsimp only [C]
      change β ^ 2 * (K : ℝ) * ((K : ℝ) - 1) / ((N : ℝ) + (K : ℝ) * β) ^ 2 -
          ((K : ℝ) - 1) / ((K : ℝ) * (s + 1) ^ 2) = _
      field_simp [hKpos.ne', hD_pos.ne', hS1_pos.ne']
      rw [← hsq]; ring
    have hfac1 : 0 < ((K : ℝ) - 1) / (K : ℝ) := div_pos hKm1_pos hKpos
    have hden_all : 0 < ((N : ℝ) + (K : ℝ) * β) ^ 2 * (s + 1) ^ 2 := by positivity
    have hpos_u : 0 < 2 * s ^ 2 + s + (K : ℝ) * β := by positivity
    have hpos_v : 0 < (K : ℝ) * β * (s + 2) + s ^ 2 := by positivity
    have hge : C ≤ max (classicalMSE (N := N) unif (classicalMeanEst β))
                       (classicalMSE (N := N) vtx (classicalMeanEst β)) := by
      rcases le_total ((K : ℝ) * β) s with hle | hge'
      · refine le_trans ?_ (le_max_left _ _)
        have hnn : 0 ≤ classicalMSE (N := N) unif (classicalMeanEst β) - C := by
          rw [hMu_diff]
          exact div_nonneg (mul_nonneg (mul_nonneg hfac1.le (by linarith)) hpos_u.le) hden_all.le
        linarith
      · refine le_trans ?_ (le_max_right _ _)
        have hnn : 0 ≤ classicalMSE (N := N) vtx (classicalMeanEst β) - C := by
          rw [hMv_diff]
          exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hfac1.le hs_pos.le) (by linarith)) hpos_v.le) hden_all.le
        linarith
    refine ⟨hge, ⟨fun heq => ?_, fun hβeq => ?_⟩⟩
    · by_contra hne
      have hne' : (K : ℝ) * β ≠ s := fun h => hne (by field_simp [hKpos.ne']; linarith)
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · have hstrict : 0 < classicalMSE (N := N) unif (classicalMeanEst β) - C := by
          rw [hMu_diff]
          exact div_pos (mul_pos (mul_pos hfac1 (by linarith)) hpos_u) hden_all
        have := le_max_left (classicalMSE (N := N) unif (classicalMeanEst β))
                            (classicalMSE (N := N) vtx (classicalMeanEst β))
        linarith
      · have hstrict : 0 < classicalMSE (N := N) vtx (classicalMeanEst β) - C := by
          rw [hMv_diff]
          exact div_pos (mul_pos (mul_pos (mul_pos hfac1 hs_pos) (by linarith)) hpos_v) hden_all
        have := le_max_right (classicalMSE (N := N) unif (classicalMeanEst β))
                             (classicalMSE (N := N) vtx (classicalMeanEst β))
        linarith
    · rw [hβeq, hConstRisk unif hsum_u, hConstRisk vtx hsum_v, max_self]
  have hBayesMinimax : ∀ {m : ℕ} (w : Fin m → ℝ) (pts : Fin m → Fin K → ℝ)
      (est : (Fin N → Fin K) → (Fin K → ℝ)) (C : ℝ),
      (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
      C ≤ ∑ i : Fin m, w i * classicalMSE (N := N) (pts i) est →
      ∃ i : Fin m, C ≤ classicalMSE (N := N) (pts i) est := by
    intro m w pts est C hw hsum havg
    by_contra hall
    push Not at hall
    have hlt : ∑ i : Fin m, w i * classicalMSE (N := N) (pts i) est < ∑ i : Fin m, w i * C := by
      have hne_zero : ∃ i : Fin m, 0 < w i := by
        by_contra h0
        push Not at h0
        have hzero : ∑ i : Fin m, w i = 0 := Finset.sum_eq_zero fun i _ => le_antisymm (h0 i) (hw i)
        linarith
      rcases hne_zero with ⟨i0, hi0⟩
      exact Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (hall i).le (hw i))
        ⟨i0, Finset.mem_univ i0, mul_lt_mul_of_pos_left (hall i0) hi0⟩
    rw [← Finset.sum_mul, hsum, one_mul] at hlt
    linarith
  exact ⟨hE_sum, hE_orth, hBorn, hMomRatio, hMSE, hSimplexSq, hConstRisk, hMinimaxβ, hBayesMinimax⟩

/-! ### Part 2: Trine Measurement, Dual Frame, Physicality Disk & HS Distance (Sec. 3.1, Eqs. 19–25, 45) -/

/-- Trine orientation angle `φ_k = φ_0 + 2π k / 3` (Eq. 19). -/
public noncomputable def trineAngle (φ0 : ℝ) (k : Fin 3) : ℝ :=
  φ0 + 2 * Real.pi * (k : ℕ) / 3

/-- Pure trine state projector `|ψ_k⟩⟨ψ_k| = (1/2)(I + σ_z cos φ_k + σ_x sin φ_k)` (Eq. 19). -/
public noncomputable def trineProj (φ0 : ℝ) (k : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  let c : ℂ := ((Real.cos (trineAngle φ0 k) : ℝ) : ℂ)
  let s : ℂ := ((Real.sin (trineAngle φ0 k) : ℝ) : ℂ)
  ((1 / 2 : ℝ) : ℂ) • !![1 + c, s; s, 1 - c]

/-- Trine POVM outcome `Π_k = (2/3) |ψ_k⟩⟨ψ_k|` (Eq. 21). -/
public noncomputable def trinePOVM (φ0 : ℝ) (k : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((2 / 3 : ℝ) : ℂ) • trineProj φ0 k

/-- Trine dual-frame operator `Λ_k = 2 |ψ_k⟩⟨ψ_k| - (1/2) I` (Eq. 24). -/
public noncomputable def trineDual (φ0 : ℝ) (k : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((2 : ℝ) : ℂ) • trineProj φ0 k - ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)

/-- Qubit state in the `x-z` Bloch plane `ρ(r, φ) = (1/2)(I + r(σ_z cos φ + σ_x sin φ))` (Eq. 23). -/
public noncomputable def planeState (r φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let c : ℂ := ((r * Real.cos φ : ℝ) : ℂ)
  let s : ℂ := ((r * Real.sin φ : ℝ) : ℂ)
  ((1 / 2 : ℝ) : ℂ) • !![1 + c, s; s, 1 - c]

private lemma cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  ring

private lemma sin_two_pi_div_three : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]

private lemma cos_four_pi_div_three : Real.cos (4 * Real.pi / 3) = -1 / 2 := by
  rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi, Real.cos_pi_div_three]
  ring

private lemma sin_four_pi_div_three : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
  rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_three]

private lemma trine_trig_sums (φ0 : ℝ) :
    (∑ k : Fin 3, Real.cos (trineAngle φ0 k) = 0) ∧
    (∑ k : Fin 3, Real.sin (trineAngle φ0 k) = 0) ∧
    (∑ k : Fin 3, Real.cos (trineAngle φ0 k) ^ 2 = 3 / 2) ∧
    (∑ k : Fin 3, Real.sin (trineAngle φ0 k) ^ 2 = 3 / 2) ∧
    (∑ k : Fin 3, Real.cos (trineAngle φ0 k) * Real.sin (trineAngle φ0 k) = 0) := by
  have hc0 : Real.cos (trineAngle φ0 0) = Real.cos φ0 := by simp [trineAngle]
  have hs0 : Real.sin (trineAngle φ0 0) = Real.sin φ0 := by simp [trineAngle]
  have hc1 : Real.cos (trineAngle φ0 1) = -(1 / 2) * Real.cos φ0 - (Real.sqrt 3 / 2) * Real.sin φ0 := by
    have : trineAngle φ0 1 = φ0 + 2 * Real.pi / 3 := by simp [trineAngle]
    rw [this, Real.cos_add, cos_two_pi_div_three, sin_two_pi_div_three]; ring
  have hs1 : Real.sin (trineAngle φ0 1) = -(1 / 2) * Real.sin φ0 + (Real.sqrt 3 / 2) * Real.cos φ0 := by
    have : trineAngle φ0 1 = φ0 + 2 * Real.pi / 3 := by simp [trineAngle]
    rw [this, Real.sin_add, cos_two_pi_div_three, sin_two_pi_div_three]; ring
  have hc2 : Real.cos (trineAngle φ0 2) = -(1 / 2) * Real.cos φ0 + (Real.sqrt 3 / 2) * Real.sin φ0 := by
    have : trineAngle φ0 2 = φ0 + 4 * Real.pi / 3 := by simp [trineAngle]; ring
    rw [this, Real.cos_add, cos_four_pi_div_three, sin_four_pi_div_three]; ring
  have hs2 : Real.sin (trineAngle φ0 2) = -(1 / 2) * Real.sin φ0 - (Real.sqrt 3 / 2) * Real.cos φ0 := by
    have : trineAngle φ0 2 = φ0 + 4 * Real.pi / 3 := by simp [trineAngle]; ring
    rw [this, Real.sin_add, cos_four_pi_div_three, sin_four_pi_div_three]; ring
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpyth : Real.cos φ0 ^ 2 + Real.sin φ0 ^ 2 = 1 := Real.cos_sq_add_sin_sq φ0
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [Fin.sum_univ_three, hc0, hc1, hc2]; ring
  · simp only [Fin.sum_univ_three, hs0, hs1, hs2]; ring
  · simp only [Fin.sum_univ_three, hc0, hc1, hc2]
    linear_combination (1 / 2) * (Real.sin φ0 ^ 2) * hsq3 + (3 / 2) * hpyth
  · simp only [Fin.sum_univ_three, hs0, hs1, hs2]
    linear_combination (1 / 2) * (Real.cos φ0 ^ 2) * hsq3 + (3 / 2) * hpyth
  · simp only [Fin.sum_univ_three, hc0, hs0, hc1, hs1, hc2, hs2]
    linear_combination (-(1 / 2) * Real.cos φ0 * Real.sin φ0) * hsq3

private lemma hermitian_2x2_psd_iff (x z : ℝ) :
    (((1 / 2 : ℝ) : ℂ) • !![((1 + z : ℝ) : ℂ), ((x : ℝ) : ℂ); ((x : ℝ) : ℂ), ((1 - z : ℝ) : ℂ)]).PosSemidef ↔
      x ^ 2 + z ^ 2 ≤ 1 := by
  set M : Matrix (Fin 2) (Fin 2) ℂ :=
    ((1 / 2 : ℝ) : ℂ) • !![((1 + z : ℝ) : ℂ), ((x : ℝ) : ℂ); ((x : ℝ) : ℂ), ((1 - z : ℝ) : ℂ)]
  have hH : M.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M]
  have hquad : ∀ v : Fin 2 → ℂ,
      star v ⬝ᵥ M.mulVec v =
        ((((1 + z) / 2 * Complex.normSq (v 0) + (1 - z) / 2 * Complex.normSq (v 1) +
           x * ((star (v 0) * v 1).re) : ℝ) : ℂ)) := by
    intro v
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, M, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, Pi.star_apply,
      Complex.star_def]
    apply Complex.ext
    · simp [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im,
        Complex.conj_re, Complex.conj_im, Complex.normSq_apply]; ring
    · simp [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im,
        Complex.conj_re, Complex.conj_im]; ring
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · intro ⟨_, hpsd⟩
    by_cases h1z : 1 + z = 0
    · have hx0 : x = 0 := by
        by_contra hne
        have hv4 := hpsd ![-(((x ^ 2 + 1) / x : ℝ) : ℂ), 1]
        rw [hquad] at hv4
        have hre := (Complex.nonneg_iff.mp hv4).1
        simp only [Complex.ofReal_re, Matrix.cons_val_zero, Matrix.cons_val_one,
          Complex.normSq_neg, Complex.normSq_ofReal, Complex.normSq_one, Complex.star_def,
          map_neg, Complex.conj_ofReal, mul_one, Complex.neg_re] at hre
        have hcalc : x * -((x ^ 2 + 1) / x) = -(x ^ 2 + 1) := by field_simp [hne]
        rw [h1z, hcalc] at hre
        nlinarith [sq_pos_of_ne_zero hne]
      rw [hx0]; nlinarith
    · have h1z_nn : 0 ≤ 1 + z := by
        have hv := hpsd ![1, 0]
        rw [hquad] at hv
        have hre := (Complex.nonneg_iff.mp hv).1
        simp only [Complex.ofReal_re, Matrix.cons_val_zero, Matrix.cons_val_one,
          Complex.normSq_one, Complex.normSq_zero, mul_zero, add_zero, Complex.zero_re] at hre
        linarith
      have h1z_pos : 0 < 1 + z := lt_of_le_of_ne h1z_nn (Ne.symm h1z)
      have hv := hpsd ![-((x : ℝ) : ℂ), ((1 + z : ℝ) : ℂ)]
      rw [hquad] at hv
      have hre := (Complex.nonneg_iff.mp hv).1
      simp only [Complex.ofReal_re, Matrix.cons_val_zero, Matrix.cons_val_one,
        Complex.normSq_neg, Complex.normSq_ofReal, Complex.star_def, map_neg, Complex.conj_ofReal,
        neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero] at hre
      have hfac : (1 + z) / 2 * (x * x) + (1 - z) / 2 * ((1 + z) * (1 + z)) + x * -(x * (1 + z)) =
          (1 + z) / 2 * (1 - (x ^ 2 + z ^ 2)) := by ring
      rw [hfac] at hre
      nlinarith
  · intro hdisk
    refine ⟨hH, fun v => ?_⟩
    rw [hquad]
    refine Complex.nonneg_iff.mpr ⟨?_, by simp⟩
    simp only [Complex.ofReal_re]
    have hcs : ((star (v 0) * v 1).re) ^ 2 ≤ Complex.normSq (v 0) * Complex.normSq (v 1) := by
      simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
      nlinarith [sq_nonneg ((v 0).re * (v 1).im - (v 0).im * (v 1).re)]
    have ha : 0 ≤ (1 + z) / 2 := by nlinarith [sq_nonneg x]
    have hb : 0 ≤ (1 - z) / 2 := by nlinarith [sq_nonneg x]
    have hab : (1 + z) / 2 * ((1 - z) / 2) ≥ (x / 2) ^ 2 := by nlinarith
    have hprod_ge : ((1 + z) / 2 * Complex.normSq (v 0) + (1 - z) / 2 * Complex.normSq (v 1)) ^ 2 ≥
        (x * (star (v 0) * v 1).re) ^ 2 := by
      have h1 : 4 * ((1 + z) / 2 * Complex.normSq (v 0)) * ((1 - z) / 2 * Complex.normSq (v 1)) ≤
          ((1 + z) / 2 * Complex.normSq (v 0) + (1 - z) / 2 * Complex.normSq (v 1)) ^ 2 := by
        nlinarith [sq_nonneg ((1 + z) / 2 * Complex.normSq (v 0) - (1 - z) / 2 * Complex.normSq (v 1))]
      have h2 : (x * (star (v 0) * v 1).re) ^ 2 = x ^ 2 * ((star (v 0) * v 1).re) ^ 2 := by ring
      have h3 : x ^ 2 * ((star (v 0) * v 1).re) ^ 2 ≤ x ^ 2 * (Complex.normSq (v 0) * Complex.normSq (v 1)) :=
        mul_le_mul_of_nonneg_left hcs (sq_nonneg x)
      have h4 : x ^ 2 * (Complex.normSq (v 0) * Complex.normSq (v 1)) ≤
          4 * ((1 + z) / 2 * Complex.normSq (v 0)) * ((1 - z) / 2 * Complex.normSq (v 1)) := by
        have hnn : 0 ≤ Complex.normSq (v 0) * Complex.normSq (v 1) :=
          mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
        nlinarith
      linarith
    have hsum_nn : 0 ≤ (1 + z) / 2 * Complex.normSq (v 0) + (1 - z) / 2 * Complex.normSq (v 1) :=
      add_nonneg (mul_nonneg ha (Complex.normSq_nonneg _)) (mul_nonneg hb (Complex.normSq_nonneg _))
    nlinarith [sq_nonneg ((1 + z) / 2 * Complex.normSq (v 0) + (1 - z) / 2 * Complex.normSq (v 1) +
      x * (star (v 0) * v 1).re)]

/-- **Sec. 3.1 & Eq. (45) (Trine Dual Frame, Physicality Disk, Hilbert–Schmidt Distance & Determinant)**:
For every reference angle `φ0 : ℝ`:
1. `trineProj φ0 k` is a rank-1 PSD projector of trace 1, with overlap
   `Tr(|ψ_k⟩⟨ψ_k| |ψ_l⟩⟨ψ_l|) = (3/4) δ_{kl} + 1/4` (Eq. 20a) and `∑_k Π_k = 1` (Eqs. 20b–21);
2. `Tr(Π_k Λ_l) = δ_{kl}` (Eq. 24), and for `ρ = planeState r φ` and
   `p_k = (1 + r cos(φ - φ_k))/3`, Born's rule gives `Tr(ρ Π_k) = p_k` (Eq. 22),
   `ρ = ∑ p_k Λ_k` (Eq. 24), and `∑ p_k² = (1/3)(1 + r²/2) ∈ [1/3, 1/2]` for `0 ≤ r ≤ 1` (Eq. 25);
3. **Exact physicality equivalence (Fig. 1, p. 9)**: for any `p : Fin 3 → ℝ` with `∑ p_k = 1`,
   `ρ(p) = ∑ p_k Λ_k` is PSD iff `∑ p_k² ≤ 1/2` (which also forces `0 ≤ p_k ≤ 2/3` for all `k`);
4. **Hilbert–Schmidt proportionality (p. 7)**: for any `p, q : Fin 3 → ℝ` with `∑ p = ∑ q`,
   `Tr((ρ(p) - ρ(q))²) = 3 ∑_k (p_k - q_k)²`;
5. **Determinant comparison (Eq. 45, p. 16)**:
   `det(planeState r φ) = (1 - r²)/4 = (3/2)(1/2 - ∑ p_k²)`, differing from `∏ p_k` (at `r = 0`:
   `1/4 ≠ 1/27`). -/
public theorem trine_frame_physicality_and_hs_sec31 (φ0 : ℝ) :
    (∀ k : Fin 3, (trineProj φ0 k).PosSemidef ∧ (trineProj φ0 k).trace = 1 ∧
      trineProj φ0 k * trineProj φ0 k = trineProj φ0 k) ∧
    (∀ k l : Fin 3, (trineProj φ0 k * trineProj φ0 l).trace.re = if k = l then 1 else 1 / 4) ∧
    (∑ k : Fin 3, trinePOVM φ0 k = 1) ∧
    (∀ k l : Fin 3, (trinePOVM φ0 k * trineDual φ0 l).trace.re = if k = l then 1 else 0) ∧
    (∀ (r φ : ℝ),
      let p : Fin 3 → ℝ := fun k => (1 + r * Real.cos (φ - trineAngle φ0 k)) / 3
      (∀ k, (planeState r φ * trinePOVM φ0 k).trace.re = p k) ∧
      planeState r φ = ∑ k : Fin 3, (p k : ℂ) • trineDual φ0 k ∧
      ∑ k : Fin 3, p k ^ 2 = (1 / 3 : ℝ) * (1 + r ^ 2 / 2) ∧
      (0 ≤ r → r ≤ 1 → 1 / 3 ≤ ∑ k : Fin 3, p k ^ 2 ∧ ∑ k : Fin 3, p k ^ 2 ≤ 1 / 2) ∧
      (planeState r φ).det = (((1 - r ^ 2) / 4 : ℝ) : ℂ) ∧
      (1 - r ^ 2) / 4 = (3 / 2 : ℝ) * (1 / 2 - ∑ k : Fin 3, p k ^ 2)) ∧
    (∀ p : Fin 3 → ℝ, ∑ k : Fin 3, p k = 1 →
      ((∑ k : Fin 3, (p k : ℂ) • trineDual φ0 k).PosSemidef ↔ ∑ k : Fin 3, p k ^ 2 ≤ 1 / 2) ∧
      (∑ k : Fin 3, p k ^ 2 ≤ 1 / 2 → ∀ k, 0 ≤ p k ∧ p k ≤ 2 / 3)) ∧
    (∀ p q : Fin 3 → ℝ, ∑ k : Fin 3, p k = ∑ k : Fin 3, q k →
      (((∑ k : Fin 3, (p k : ℂ) • trineDual φ0 k) - (∑ k : Fin 3, (q k : ℂ) • trineDual φ0 k)) ^ 2).trace.re =
        3 * ∑ k : Fin 3, (p k - q k) ^ 2) ∧
    ((planeState 0 0).det.re = 1 / 4 ∧ ∏ k : Fin 3, ((1 + (0 : ℝ) * Real.cos (0 - trineAngle φ0 k)) / 3) = 1 / 27 ∧
      (1 / 4 : ℝ) ≠ 1 / 27) := by
  rcases trine_trig_sums φ0 with ⟨hSc, hSs, hSc2, hSs2, hScs⟩
  have hProj' : ∀ k : Fin 3, (trineProj φ0 k).PosSemidef ∧ (trineProj φ0 k).trace = 1 ∧
      trineProj φ0 k * trineProj φ0 k = trineProj φ0 k := by
    intro k
    have hpyth := Real.cos_sq_add_sin_sq (trineAngle φ0 k)
    refine ⟨?_, ?_, ?_⟩
    · have heq : trineProj φ0 k = ((1 / 2 : ℝ) : ℂ) •
          !![((1 + Real.cos (trineAngle φ0 k) : ℝ) : ℂ), ((Real.sin (trineAngle φ0 k) : ℝ) : ℂ);
             ((Real.sin (trineAngle φ0 k) : ℝ) : ℂ), ((1 - Real.cos (trineAngle φ0 k) : ℝ) : ℂ)] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [trineProj]
      rw [heq, hermitian_2x2_psd_iff]
      linarith
    · simp [trineProj, Matrix.trace, Fin.sum_univ_two]
      ring
    · have hpythC : ((Real.cos (trineAngle φ0 k) : ℝ) : ℂ) ^ 2 +
          ((Real.sin (trineAngle φ0 k) : ℝ) : ℂ) ^ 2 = 1 := by exact_mod_cast hpyth
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [trineProj, Matrix.mul_apply, Fin.sum_univ_two, -Complex.ofReal_cos, -Complex.ofReal_sin]
      · linear_combination (1 / 4 : ℂ) * hpythC
      · ring
      · ring
      · linear_combination (1 / 4 : ℂ) * hpythC
  have hOverlap : ∀ k l : Fin 3,
      (trineProj φ0 k * trineProj φ0 l).trace.re = if k = l then 1 else 1 / 4 := by
    intro k l
    have htr : (trineProj φ0 k * trineProj φ0 l).trace.re =
        (1 + Real.cos (trineAngle φ0 k - trineAngle φ0 l)) / 2 := by
      simp [trineProj, Matrix.trace, Fin.sum_univ_two,
        -Complex.ofReal_cos, -Complex.ofReal_sin]
      rw [Real.cos_sub]
      ring
    rw [htr]
    fin_cases k <;> fin_cases l <;> simp only [trineAngle, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, ↓reduceIte]
    · norm_num
    · rw [show φ0 + 2 * Real.pi * 0 / 3 - (φ0 + 2 * Real.pi * 1 / 3) = -(2 * Real.pi / 3) by ring,
          Real.cos_neg, cos_two_pi_div_three]; norm_num
    · rw [show φ0 + 2 * Real.pi * 0 / 3 - (φ0 + 2 * Real.pi * 2 / 3) = -(4 * Real.pi / 3) by ring,
          Real.cos_neg, cos_four_pi_div_three]; norm_num
    · rw [show φ0 + 2 * Real.pi * 1 / 3 - (φ0 + 2 * Real.pi * 0 / 3) = 2 * Real.pi / 3 by ring,
          cos_two_pi_div_three]; norm_num
    · norm_num
    · rw [show φ0 + 2 * Real.pi * 1 / 3 - (φ0 + 2 * Real.pi * 2 / 3) = -(2 * Real.pi / 3) by ring,
          Real.cos_neg, cos_two_pi_div_three]; norm_num
    · rw [show φ0 + 2 * Real.pi * 2 / 3 - (φ0 + 2 * Real.pi * 0 / 3) = 4 * Real.pi / 3 by ring,
          cos_four_pi_div_three]; norm_num
    · rw [show φ0 + 2 * Real.pi * 2 / 3 - (φ0 + 2 * Real.pi * 1 / 3) = 2 * Real.pi / 3 by ring,
          cos_two_pi_div_three]; norm_num
    · norm_num
  have hPOVM_sum : ∑ k : Fin 3, trinePOVM φ0 k = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [trinePOVM, trineProj, Fin.sum_univ_three, -Complex.ofReal_cos, -Complex.ofReal_sin]
    · have hScC : ∑ k : Fin 3, ((Real.cos (trineAngle φ0 k) : ℝ) : ℂ) = 0 := by exact_mod_cast hSc
      simp only [Fin.sum_univ_three] at hScC
      linear_combination (1 / 3 : ℂ) * hScC
    · have hSsC : ∑ k : Fin 3, ((Real.sin (trineAngle φ0 k) : ℝ) : ℂ) = 0 := by exact_mod_cast hSs
      simp only [Fin.sum_univ_three] at hSsC
      linear_combination (1 / 3 : ℂ) * hSsC
    · have hSsC : ∑ k : Fin 3, ((Real.sin (trineAngle φ0 k) : ℝ) : ℂ) = 0 := by exact_mod_cast hSs
      simp only [Fin.sum_univ_three] at hSsC
      linear_combination (1 / 3 : ℂ) * hSsC
    · have hScC : ∑ k : Fin 3, ((Real.cos (trineAngle φ0 k) : ℝ) : ℂ) = 0 := by exact_mod_cast hSc
      simp only [Fin.sum_univ_three] at hScC
      linear_combination -(1 / 3 : ℂ) * hScC
  have hDualOrth : ∀ k l : Fin 3, (trinePOVM φ0 k * trineDual φ0 l).trace.re = if k = l then 1 else 0 := by
    intro k l
    unfold trinePOVM trineDual
    rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, Matrix.trace_smul,
        (hProj' k).2.1]
    simp only [smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      mul_one, hOverlap k l]
    split_ifs <;> norm_num
  have hLinearBloch : ∀ (p : Fin 3 → ℝ),
      ∑ k : Fin 3, (p k : ℂ) • trineDual φ0 k =
        ((1 / 2 : ℝ) : ℂ) •
          !![((∑ k : Fin 3, p k + 2 * ∑ k : Fin 3, p k * Real.cos (trineAngle φ0 k) : ℝ) : ℂ),
             ((2 * ∑ k : Fin 3, p k * Real.sin (trineAngle φ0 k) : ℝ) : ℂ);
             ((2 * ∑ k : Fin 3, p k * Real.sin (trineAngle φ0 k) : ℝ) : ℂ),
             ((∑ k : Fin 3, p k - 2 * ∑ k : Fin 3, p k * Real.cos (trineAngle φ0 k) : ℝ) : ℂ)] := by
    intro p
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.sum_apply, trineDual, trineProj, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.of_apply, Matrix.one_apply, smul_eq_mul, Fin.sum_univ_three] <;>
      push_cast <;> ring
  have hBlochNormSq : ∀ (p : Fin 3 → ℝ),
      (2 * ∑ k : Fin 3, p k * Real.cos (trineAngle φ0 k)) ^ 2 +
      (2 * ∑ k : Fin 3, p k * Real.sin (trineAngle φ0 k)) ^ 2 =
        6 * ∑ k : Fin 3, p k ^ 2 - 2 * (∑ k : Fin 3, p k) ^ 2 := by
    intro p
    have hdot : ∀ k l : Fin 3,
        Real.cos (trineAngle φ0 k) * Real.cos (trineAngle φ0 l) +
        Real.sin (trineAngle φ0 k) * Real.sin (trineAngle φ0 l) = if k = l then 1 else -1 / 2 := by
      intro k l
      rw [← Real.cos_sub]
      fin_cases k <;> fin_cases l <;> simp only [trineAngle, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, ↓reduceIte]
      · norm_num
      · rw [show φ0 + 2 * Real.pi * 0 / 3 - (φ0 + 2 * Real.pi * 1 / 3) = -(2 * Real.pi / 3) by ring,
            Real.cos_neg, cos_two_pi_div_three]; norm_num
      · rw [show φ0 + 2 * Real.pi * 0 / 3 - (φ0 + 2 * Real.pi * 2 / 3) = -(4 * Real.pi / 3) by ring,
            Real.cos_neg, cos_four_pi_div_three]; norm_num
      · rw [show φ0 + 2 * Real.pi * 1 / 3 - (φ0 + 2 * Real.pi * 0 / 3) = 2 * Real.pi / 3 by ring,
            cos_two_pi_div_three]; norm_num
      · norm_num
      · rw [show φ0 + 2 * Real.pi * 1 / 3 - (φ0 + 2 * Real.pi * 2 / 3) = -(2 * Real.pi / 3) by ring,
            Real.cos_neg, cos_two_pi_div_three]; norm_num
      · rw [show φ0 + 2 * Real.pi * 2 / 3 - (φ0 + 2 * Real.pi * 0 / 3) = 4 * Real.pi / 3 by ring,
            cos_four_pi_div_three]; norm_num
      · rw [show φ0 + 2 * Real.pi * 2 / 3 - (φ0 + 2 * Real.pi * 1 / 3) = 2 * Real.pi / 3 by ring,
            cos_two_pi_div_three]; norm_num
      · norm_num
    have hexp : (∑ k : Fin 3, p k * Real.cos (trineAngle φ0 k)) ^ 2 +
        (∑ k : Fin 3, p k * Real.sin (trineAngle φ0 k)) ^ 2 =
        ∑ k : Fin 3, ∑ l : Fin 3, p k * p l *
          (Real.cos (trineAngle φ0 k) * Real.cos (trineAngle φ0 l) +
           Real.sin (trineAngle φ0 k) * Real.sin (trineAngle φ0 l)) := by
      simp only [Fin.sum_univ_three]; ring
    rw [show (2 * ∑ k : Fin 3, p k * Real.cos (trineAngle φ0 k)) ^ 2 +
        (2 * ∑ k : Fin 3, p k * Real.sin (trineAngle φ0 k)) ^ 2 =
        4 * ((∑ k : Fin 3, p k * Real.cos (trineAngle φ0 k)) ^ 2 +
             (∑ k : Fin 3, p k * Real.sin (trineAngle φ0 k)) ^ 2) by ring, hexp]
    simp_rw [hdot]
    simp only [Fin.sum_univ_three, ↓reduceIte]
    norm_num
    ring
  have hPlane : ∀ (r φ : ℝ),
      let p : Fin 3 → ℝ := fun k => (1 + r * Real.cos (φ - trineAngle φ0 k)) / 3
      (∀ k, (planeState r φ * trinePOVM φ0 k).trace.re = p k) ∧
      planeState r φ = ∑ k : Fin 3, (p k : ℂ) • trineDual φ0 k ∧
      ∑ k : Fin 3, p k ^ 2 = (1 / 3 : ℝ) * (1 + r ^ 2 / 2) ∧
      (0 ≤ r → r ≤ 1 → 1 / 3 ≤ ∑ k : Fin 3, p k ^ 2 ∧ ∑ k : Fin 3, p k ^ 2 ≤ 1 / 2) ∧
      (planeState r φ).det = (((1 - r ^ 2) / 4 : ℝ) : ℂ) ∧
      (1 - r ^ 2) / 4 = (3 / 2 : ℝ) * (1 / 2 - ∑ k : Fin 3, p k ^ 2) := by
    intro r φ p
    have hBornP : ∀ k : Fin 3, (planeState r φ * trinePOVM φ0 k).trace.re = p k := fun k => by
      dsimp only [p, planeState, trinePOVM, trineProj]
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
        Matrix.trace_smul]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, Complex.mul_re, Complex.add_re,
        Complex.sub_re, Complex.mul_im, Complex.add_im, Complex.sub_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.one_re, Complex.one_im]
      rw [Real.cos_sub]
      ring
    have hsum_p : ∑ k : Fin 3, p k = 1 := by
      have hexp : ∀ k : Fin 3, p k =
          1 / 3 + (r * Real.cos φ / 3) * Real.cos (trineAngle φ0 k) +
          (r * Real.sin φ / 3) * Real.sin (trineAngle φ0 k) := fun k => by
        dsimp only [p]; rw [Real.cos_sub]; ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hSc, hSs]
      norm_num [Fin.sum_univ_three]
    have hsum_pc : 2 * ∑ k : Fin 3, p k * Real.cos (trineAngle φ0 k) = r * Real.cos φ := by
      have hexp : ∀ k : Fin 3, p k * Real.cos (trineAngle φ0 k) =
          (1 / 3) * Real.cos (trineAngle φ0 k) +
          (r * Real.cos φ / 3) * Real.cos (trineAngle φ0 k) ^ 2 +
          (r * Real.sin φ / 3) * (Real.cos (trineAngle φ0 k) * Real.sin (trineAngle φ0 k)) := fun k => by
        dsimp only [p]; rw [Real.cos_sub]; ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hSc, hSc2, hScs]
      ring
    have hsum_ps : 2 * ∑ k : Fin 3, p k * Real.sin (trineAngle φ0 k) = r * Real.sin φ := by
      have hexp : ∀ k : Fin 3, p k * Real.sin (trineAngle φ0 k) =
          (1 / 3) * Real.sin (trineAngle φ0 k) +
          (r * Real.cos φ / 3) * (Real.cos (trineAngle φ0 k) * Real.sin (trineAngle φ0 k)) +
          (r * Real.sin φ / 3) * Real.sin (trineAngle φ0 k) ^ 2 := fun k => by
        dsimp only [p]; rw [Real.cos_sub]; ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hSs, hScs, hSs2]
      ring
    have hRecon : planeState r φ = ∑ k : Fin 3, (p k : ℂ) • trineDual φ0 k := by
      rw [hLinearBloch p, hsum_p, hsum_pc, hsum_ps]
      ext i j; fin_cases i <;> fin_cases j <;> simp [planeState]
    have hSq : ∑ k : Fin 3, p k ^ 2 = (1 / 3 : ℝ) * (1 + r ^ 2 / 2) := by
      have h1 := hBlochNormSq p
      rw [hsum_p, hsum_pc, hsum_ps] at h1
      have hpyth := Real.cos_sq_add_sin_sq φ
      nlinarith
    have hDet : (planeState r φ).det = (((1 - r ^ 2) / 4 : ℝ) : ℂ) := by
      simp only [planeState, Matrix.det_fin_two, Matrix.smul_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, Complex.ofReal_sub,
        Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_one,
        Complex.ofReal_ofNat]
      have hpythC : ((Real.cos φ : ℝ) : ℂ) ^ 2 + ((Real.sin φ : ℝ) : ℂ) ^ 2 = 1 := by
        exact_mod_cast Real.cos_sq_add_sin_sq φ
      linear_combination -((r : ℂ) ^ 2 / 4) * hpythC
    refine ⟨hBornP, hRecon, hSq, fun hr0 hr1 => by rw [hSq]; constructor <;> nlinarith, hDet, ?_⟩
    rw [hSq]; ring
  have hPhys : ∀ p : Fin 3 → ℝ, ∑ k : Fin 3, p k = 1 →
      ((∑ k : Fin 3, (p k : ℂ) • trineDual φ0 k).PosSemidef ↔ ∑ k : Fin 3, p k ^ 2 ≤ 1 / 2) ∧
      (∑ k : Fin 3, p k ^ 2 ≤ 1 / 2 → ∀ k, 0 ≤ p k ∧ p k ≤ 2 / 3) := by
    intro p hp_sum
    refine ⟨?_, ?_⟩
    · rw [hLinearBloch p, hp_sum, hermitian_2x2_psd_iff]
      have h1 := hBlochNormSq p
      rw [hp_sum] at h1
      constructor <;> intro h <;> linarith
    · intro hsq k
      simp only [Fin.sum_univ_three] at hp_sum hsq
      fin_cases k
      · have hcs : (p 1 + p 2) ^ 2 ≤ 2 * (p 1 ^ 2 + p 2 ^ 2) := by nlinarith [sq_nonneg (p 1 - p 2)]
        have hq : 3 * p 0 ^ 2 - 2 * p 0 ≤ 0 := by nlinarith [hcs]
        change 0 ≤ p 0 ∧ p 0 ≤ 2 / 3
        exact ⟨by by_contra h; push Not at h; nlinarith [hq], by by_contra h; push Not at h; nlinarith [hq]⟩
      · have hcs : (p 0 + p 2) ^ 2 ≤ 2 * (p 0 ^ 2 + p 2 ^ 2) := by nlinarith [sq_nonneg (p 0 - p 2)]
        have hq : 3 * p 1 ^ 2 - 2 * p 1 ≤ 0 := by nlinarith [hcs]
        change 0 ≤ p 1 ∧ p 1 ≤ 2 / 3
        exact ⟨by by_contra h; push Not at h; nlinarith [hq], by by_contra h; push Not at h; nlinarith [hq]⟩
      · have hcs : (p 0 + p 1) ^ 2 ≤ 2 * (p 0 ^ 2 + p 1 ^ 2) := by nlinarith [sq_nonneg (p 0 - p 1)]
        have hq : 3 * p 2 ^ 2 - 2 * p 2 ≤ 0 := by nlinarith [hcs]
        change 0 ≤ p 2 ∧ p 2 ≤ 2 / 3
        exact ⟨by by_contra h; push Not at h; nlinarith [hq], by by_contra h; push Not at h; nlinarith [hq]⟩
  have hHS : ∀ p q : Fin 3 → ℝ, ∑ k : Fin 3, p k = ∑ k : Fin 3, q k →
      (((∑ k : Fin 3, (p k : ℂ) • trineDual φ0 k) - (∑ k : Fin 3, (q k : ℂ) • trineDual φ0 k)) ^ 2).trace.re =
        3 * ∑ k : Fin 3, (p k - q k) ^ 2 := by
    intro p q heq
    set d : Fin 3 → ℝ := fun k => p k - q k
    have hd_sum : ∑ k : Fin 3, d k = 0 := by
      simp only [d, Finset.sum_sub_distrib, heq, sub_self]
    have hdiff : (∑ k : Fin 3, (p k : ℂ) • trineDual φ0 k) - (∑ k : Fin 3, (q k : ℂ) • trineDual φ0 k) =
        ∑ k : Fin 3, (d k : ℂ) • trineDual φ0 k := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [d, sub_smul]
    rw [hdiff, hLinearBloch d, hd_sum]
    set z := 2 * ∑ k : Fin 3, d k * Real.cos (trineAngle φ0 k)
    set x := 2 * ∑ k : Fin 3, d k * Real.sin (trineAngle φ0 k)
    have htr : (((((1 / 2 : ℝ) : ℂ) • !![((0 + z : ℝ) : ℂ), ((x : ℝ) : ℂ);
        ((x : ℝ) : ℂ), ((0 - z : ℝ) : ℂ)]) ^ 2).trace.re) = (x ^ 2 + z ^ 2) / 2 := by
      rw [sq]
      simp [Matrix.trace, Fin.sum_univ_two]
      ring
    rw [htr]
    have hnorm := hBlochNormSq d
    rw [hd_sum] at hnorm
    linarith
  have hDetDiff : (planeState 0 0).det.re = 1 / 4 ∧
      ∏ k : Fin 3, ((1 + (0 : ℝ) * Real.cos (0 - trineAngle φ0 k)) / 3) = 1 / 27 ∧
      (1 / 4 : ℝ) ≠ 1 / 27 := by
    refine ⟨?_, ?_, by norm_num⟩
    · rw [(hPlane 0 0).2.2.2.2.1]; norm_num
    · simp; norm_num
  exact ⟨hProj', hOverlap, hPOVM_sum, hDualOrth, hPlane, hPhys, hHS, hDetDiff⟩

/-! ### Part 3: Trine Moments, Cubic Identity, Symmetries & Recurrences (Sec. 3.2, Eqs. 28–39) -/

/-- Polar trine probability `p_k(r, φ) = (1 + r cos(φ - 2π k / 3)) / 3` at `φ_0 = 0` (Eq. 22). -/
public noncomputable def trineP (r φ : ℝ) (k : Fin 3) : ℝ :=
  (1 + r * Real.cos (φ - 2 * Real.pi * (k : ℕ) / 3)) / 3

/-- Trine moment `M_β(n_1, n_2, n_3)` for real `β` (corrected Eq. 29 / Eq. 28). -/
public noncomputable def trineM (β : ℝ) (n1 n2 n3 : ℕ) : ℝ :=
  2 * ∫ r in (0 : ℝ)..1, r *
    ((1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi),
      trineP r φ 0 ^ ((n1 : ℝ) + β - 1) *
      trineP r φ 1 ^ ((n2 : ℝ) + β - 1) *
      trineP r φ 2 ^ ((n3 : ℝ) + β - 1))

/-- Integer-power `β = 1` trine moment `M(n_1, n_2, n_3) ≡ M_1(n_1, n_2, n_3)` (Eq. 34). -/
public noncomputable def trineM1 (n1 n2 n3 : ℕ) : ℝ :=
  2 * ∫ r in (0 : ℝ)..1, r *
    ((1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi),
      trineP r φ 0 ^ n1 * trineP r φ 1 ^ n2 * trineP r φ 2 ^ n3)

/-- Boundary (`r = 1`) surface moment `L(n_1, n_2, n_3)` (Eq. 36). -/
public noncomputable def trineL (n1 n2 n3 : ℕ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi),
    trineP 1 φ 0 ^ n1 * trineP 1 φ 1 ^ n2 * trineP 1 φ 2 ^ n3

private lemma trineP_sum (r φ : ℝ) : trineP r φ 0 + trineP r φ 1 + trineP r φ 2 = 1 := by
  have h1 : Real.cos (φ - 2 * Real.pi / 3) = -(1 / 2) * Real.cos φ + (Real.sqrt 3 / 2) * Real.sin φ := by
    rw [Real.cos_sub, cos_two_pi_div_three, sin_two_pi_div_three]; ring
  have h2 : Real.cos (φ - 4 * Real.pi / 3) = -(1 / 2) * Real.cos φ - (Real.sqrt 3 / 2) * Real.sin φ := by
    rw [Real.cos_sub, cos_four_pi_div_three, sin_four_pi_div_three]; ring
  have hp0 : trineP r φ 0 = (1 + r * Real.cos φ) / 3 := by simp [trineP]
  have hp1 : trineP r φ 1 = (1 + r * Real.cos (φ - 2 * Real.pi / 3)) / 3 := by simp [trineP]
  have hp2 : trineP r φ 2 = (1 + r * Real.cos (φ - 4 * Real.pi / 3)) / 3 := by
    simp only [trineP, Fin.val_two, Nat.cast_ofNat]
    rw [show φ - 2 * Real.pi * 2 / 3 = φ - 4 * Real.pi / 3 by ring]
  rw [hp0, hp1, hp2, h1, h2]
  ring

private lemma trineP_nonneg {r φ : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (k : Fin 3) :
    0 ≤ trineP r φ k := by
  unfold trineP
  have hcos : -1 ≤ Real.cos (φ - 2 * Real.pi * (k : ℕ) / 3) := Real.neg_one_le_cos _
  nlinarith

private lemma trineP_pos {r φ : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (k : Fin 3) :
    0 < trineP r φ k := by
  unfold trineP
  have hcos : -1 ≤ Real.cos (φ - 2 * Real.pi * (k : ℕ) / 3) := Real.neg_one_le_cos _
  nlinarith

private lemma trineP_shift (r φ : ℝ) :
    trineP r (φ + 2 * Real.pi / 3) 0 = trineP r φ 2 ∧
    trineP r (φ + 2 * Real.pi / 3) 1 = trineP r φ 0 ∧
    trineP r (φ + 2 * Real.pi / 3) 2 = trineP r φ 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [trineP, Fin.val_zero, Fin.val_two, Nat.cast_zero, Nat.cast_ofNat, mul_zero,
      zero_div, sub_zero]
    rw [show φ + 2 * Real.pi / 3 = (φ - 2 * Real.pi * 2 / 3) + 2 * Real.pi by ring,
        Real.cos_add_two_pi]
  · simp only [trineP, Fin.val_one, Fin.val_zero, Nat.cast_one, Nat.cast_zero, mul_one,
      mul_zero, zero_div, sub_zero]
    rw [show φ + 2 * Real.pi / 3 - 2 * Real.pi / 3 = φ by ring]
  · simp only [trineP, Fin.val_two, Fin.val_one, Nat.cast_ofNat, Nat.cast_one, mul_one]
    rw [show φ + 2 * Real.pi / 3 - 2 * Real.pi * 2 / 3 = φ - 2 * Real.pi / 3 by ring]

private lemma trineP_neg (r φ : ℝ) :
    trineP r (-φ) 0 = trineP r φ 0 ∧
    trineP r (-φ) 1 = trineP r φ 2 ∧
    trineP r (-φ) 2 = trineP r φ 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [trineP, Real.cos_neg]
  · simp only [trineP, Fin.val_one, Fin.val_two, Nat.cast_one, Nat.cast_ofNat, mul_one]
    rw [show -φ - 2 * Real.pi / 3 = -(φ - 2 * Real.pi * 2 / 3) - 2 * Real.pi by ring,
        Real.cos_sub_two_pi, Real.cos_neg]
  · simp only [trineP, Fin.val_two, Fin.val_one, Nat.cast_ofNat, Nat.cast_one, mul_one]
    rw [show -φ - 2 * Real.pi * 2 / 3 = -(φ - 2 * Real.pi / 3) - 2 * Real.pi by ring,
        Real.cos_sub_two_pi, Real.cos_neg]

private lemma periodic_two_pi_integral_shift (f : ℝ → ℝ)
    (hf : Function.Periodic f (2 * Real.pi)) (c : ℝ) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), f (φ + c) = ∫ φ in (0 : ℝ)..(2 * Real.pi), f φ := by
  rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm (2 * Real.pi) c]
  simpa using hf.intervalIntegral_add_eq c 0

private lemma periodic_two_pi_integral_neg (f : ℝ → ℝ)
    (hf : Function.Periodic f (2 * Real.pi)) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), f (-φ) = ∫ φ in (0 : ℝ)..(2 * Real.pi), f φ := by
  have h1 : ∫ φ in (0 : ℝ)..(2 * Real.pi), f (-φ) = ∫ φ in (-2 * Real.pi)..(0 : ℝ), f φ := by
    rw [intervalIntegral.integral_comp_neg]; simp
  rw [h1]
  have h2 := hf.intervalIntegral_add_eq (-2 * Real.pi) 0
  simpa [neg_add_cancel] using h2

private lemma trineP_cubic_eq32 (r φ : ℝ) :
    trineP r φ 0 * trineP r φ 1 * trineP r φ 2 =
      (1 / 27 : ℝ) * (1 - (3 / 4 : ℝ) * r ^ 2 + (1 / 4 : ℝ) * r ^ 3 * Real.cos (3 * φ)) := by
  have h1 : Real.cos (φ - 2 * Real.pi / 3) = -(1 / 2) * Real.cos φ + (Real.sqrt 3 / 2) * Real.sin φ := by
    rw [Real.cos_sub, cos_two_pi_div_three, sin_two_pi_div_three]; ring
  have h2 : Real.cos (φ - 4 * Real.pi / 3) = -(1 / 2) * Real.cos φ - (Real.sqrt 3 / 2) * Real.sin φ := by
    rw [Real.cos_sub, cos_four_pi_div_three, sin_four_pi_div_three]; ring
  have hp0 : trineP r φ 0 = (1 + r * Real.cos φ) / 3 := by simp [trineP]
  have hp1 : trineP r φ 1 = (1 + r * Real.cos (φ - 2 * Real.pi / 3)) / 3 := by simp [trineP]
  have hp2 : trineP r φ 2 = (1 + r * Real.cos (φ - 4 * Real.pi / 3)) / 3 := by
    simp only [trineP, Fin.val_two, Nat.cast_ofNat]
    rw [show φ - 2 * Real.pi * 2 / 3 = φ - 4 * Real.pi / 3 by ring]
  have hcos3 : Real.cos (3 * φ) = 4 * Real.cos φ ^ 3 - 3 * Real.cos φ := Real.cos_three_mul φ
  have hpyth : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [hp0, hp1, hp2, h1, h2, hcos3]
  linear_combination (-(1 / 108) * r ^ 2 * (1 + r * Real.cos φ) * Real.sin φ ^ 2) * hsq3 +
    (-(1 / 36) * r ^ 2 * (1 + r * Real.cos φ)) * hpyth

private lemma trineP_periodic (r : ℝ) (k : Fin 3) (φ : ℝ) :
    trineP r (φ + 2 * Real.pi) k = trineP r φ k := by
  unfold trineP
  rw [show φ + 2 * Real.pi - 2 * Real.pi * (k : ℕ) / 3 =
      (φ - 2 * Real.pi * (k : ℕ) / 3) + 2 * Real.pi by ring, Real.cos_add_two_pi]

private lemma trineL_perm (n1 n2 n3 : ℕ) :
    trineL n1 n2 n3 = trineL n2 n3 n1 ∧
    trineL n1 n2 n3 = trineL n3 n1 n2 ∧
    trineL n1 n2 n3 = trineL n1 n3 n2 ∧
    trineL n1 n2 n3 = trineL n2 n1 n3 ∧
    trineL n1 n2 n3 = trineL n3 n2 n1 := by
  have hcyc : ∀ a b c : ℕ, trineL a b c = trineL b c a := fun a b c => by
    unfold trineL
    congr 1
    let f : ℝ → ℝ := fun φ => trineP 1 φ 0 ^ a * trineP 1 φ 1 ^ b * trineP 1 φ 2 ^ c
    have hf : Function.Periodic f (2 * Real.pi) := fun φ => by
      dsimp only [f]; rw [trineP_periodic 1 0 φ, trineP_periodic 1 1 φ, trineP_periodic 1 2 φ]
    rw [← periodic_two_pi_integral_shift f hf (2 * Real.pi / 3)]
    refine intervalIntegral.integral_congr fun φ _ => ?_
    simp only [f, (trineP_shift 1 φ).1, (trineP_shift 1 φ).2.1, (trineP_shift 1 φ).2.2]
    ring
  have hswap23 : ∀ a b c : ℕ, trineL a b c = trineL a c b := fun a b c => by
    unfold trineL
    congr 1
    let f : ℝ → ℝ := fun φ => trineP 1 φ 0 ^ a * trineP 1 φ 1 ^ b * trineP 1 φ 2 ^ c
    have hf : Function.Periodic f (2 * Real.pi) := fun φ => by
      dsimp only [f]; rw [trineP_periodic 1 0 φ, trineP_periodic 1 1 φ, trineP_periodic 1 2 φ]
    rw [← periodic_two_pi_integral_neg f hf]
    refine intervalIntegral.integral_congr fun φ _ => ?_
    simp only [f, (trineP_neg 1 φ).1, (trineP_neg 1 φ).2.1, (trineP_neg 1 φ).2.2]
    ring
  have h12 : trineL n1 n2 n3 = trineL n2 n1 n3 :=
    (hcyc n1 n2 n3).trans (hswap23 n2 n3 n1)
  have h13 : trineL n1 n2 n3 = trineL n3 n2 n1 :=
    ((hcyc n1 n2 n3).trans (hcyc n2 n3 n1)).trans (hswap23 n3 n1 n2)
  exact ⟨hcyc n1 n2 n3, (hcyc n1 n2 n3).trans (hcyc n2 n3 n1), hswap23 n1 n2 n3, h12, h13⟩

private lemma trineM_perm (β : ℝ) (n1 n2 n3 : ℕ) :
    trineM β n1 n2 n3 = trineM β n2 n3 n1 ∧
    trineM β n1 n2 n3 = trineM β n3 n1 n2 ∧
    trineM β n1 n2 n3 = trineM β n1 n3 n2 ∧
    trineM β n1 n2 n3 = trineM β n2 n1 n3 ∧
    trineM β n1 n2 n3 = trineM β n3 n2 n1 := by
  have hcyc : ∀ a b c : ℕ, trineM β a b c = trineM β b c a := fun a b c => by
    unfold trineM
    congr 1
    refine intervalIntegral.integral_congr fun r _ => ?_
    congr 2
    let f : ℝ → ℝ := fun φ =>
      trineP r φ 0 ^ ((a : ℝ) + β - 1) * trineP r φ 1 ^ ((b : ℝ) + β - 1) * trineP r φ 2 ^ ((c : ℝ) + β - 1)
    have hf : Function.Periodic f (2 * Real.pi) := fun φ => by
      dsimp only [f]; rw [trineP_periodic r 0 φ, trineP_periodic r 1 φ, trineP_periodic r 2 φ]
    rw [← periodic_two_pi_integral_shift f hf (2 * Real.pi / 3)]
    refine intervalIntegral.integral_congr fun φ _ => ?_
    simp only [f, (trineP_shift r φ).1, (trineP_shift r φ).2.1, (trineP_shift r φ).2.2]
    ring
  have hswap23 : ∀ a b c : ℕ, trineM β a b c = trineM β a c b := fun a b c => by
    unfold trineM
    congr 1
    refine intervalIntegral.integral_congr fun r _ => ?_
    congr 2
    let f : ℝ → ℝ := fun φ =>
      trineP r φ 0 ^ ((a : ℝ) + β - 1) * trineP r φ 1 ^ ((b : ℝ) + β - 1) * trineP r φ 2 ^ ((c : ℝ) + β - 1)
    have hf : Function.Periodic f (2 * Real.pi) := fun φ => by
      dsimp only [f]; rw [trineP_periodic r 0 φ, trineP_periodic r 1 φ, trineP_periodic r 2 φ]
    rw [← periodic_two_pi_integral_neg f hf]
    refine intervalIntegral.integral_congr fun φ _ => ?_
    simp only [f, (trineP_neg r φ).1, (trineP_neg r φ).2.1, (trineP_neg r φ).2.2]
    ring
  have h12 : trineM β n1 n2 n3 = trineM β n2 n1 n3 :=
    (hcyc n1 n2 n3).trans (hswap23 n2 n3 n1)
  have h13 : trineM β n1 n2 n3 = trineM β n3 n2 n1 :=
    ((hcyc n1 n2 n3).trans (hcyc n2 n3 n1)).trans (hswap23 n3 n1 n2)
  exact ⟨hcyc n1 n2 n3, (hcyc n1 n2 n3).trans (hcyc n2 n3 n1), hswap23 n1 n2 n3, h12, h13⟩

private lemma trineM1_eq_trineM (n1 n2 n3 : ℕ) : trineM 1 n1 n2 n3 = trineM1 n1 n2 n3 := by
  unfold trineM trineM1
  congr 1
  refine intervalIntegral.integral_congr fun r _ => ?_
  congr 2
  refine intervalIntegral.integral_congr fun φ _ => ?_
  simp only [add_sub_cancel_right, Real.rpow_natCast]

private lemma intervalIntegral_swap_continuous {f : ℝ → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    ∫ x in a..b, ∫ y in c..d, f x y = ∫ y in c..d, ∫ x in a..b, f x y := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  simp_rw [intervalIntegral.integral_of_le hcd, intervalIntegral.integral_of_le hab]
  have hint : Integrable (Function.uncurry f)
      ((volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioc c d))) := by
    rw [Measure.prod_restrict]
    exact (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  exact MeasureTheory.integral_integral_swap hint

private lemma trineM1_radial_recurrence (n1 n2 n3 : ℕ) :
    ((n1 + n2 + n3 + 2 : ℝ) * trineM1 n1 n2 n3 - 2 * trineL n1 n2 n3) =
      (1 / 3 : ℝ) * ((n1 : ℝ) * trineM1 (n1 - 1) n2 n3 +
                     (n2 : ℝ) * trineM1 n1 (n2 - 1) n3 +
                     (n3 : ℝ) * trineM1 n1 n2 (n3 - 1)) := by
  have h1d : ∀ φ : ℝ,
      trineP 1 φ 0 ^ n1 * trineP 1 φ 1 ^ n2 * trineP 1 φ 2 ^ n3 =
        ∫ r in (0 : ℝ)..1,
          ((n1 + n2 + n3 + 2 : ℝ) * (r * (trineP r φ 0 ^ n1 * trineP r φ 1 ^ n2 * trineP r φ 2 ^ n3)) -
           (1 / 3 : ℝ) * (r * ((n1 : ℝ) * (trineP r φ 0 ^ (n1 - 1) * trineP r φ 1 ^ n2 * trineP r φ 2 ^ n3) +
                               (n2 : ℝ) * (trineP r φ 0 ^ n1 * trineP r φ 1 ^ (n2 - 1) * trineP r φ 2 ^ n3) +
                               (n3 : ℝ) * (trineP r φ 0 ^ n1 * trineP r φ 1 ^ n2 * trineP r φ 2 ^ (n3 - 1))))) := by
    intro φ
    let F : ℝ → ℝ := fun r => r ^ 2 * (trineP r φ 0 ^ n1 * trineP r φ 1 ^ n2 * trineP r φ 2 ^ n3)
    have hderiv_p : ∀ (k : Fin 3) (r : ℝ),
        HasDerivAt (fun t => trineP t φ k) (Real.cos (φ - 2 * Real.pi * (k : ℕ) / 3) / 3) r := fun k r => by
      unfold trineP
      have h1 : HasDerivAt (fun t : ℝ => (1 + t * Real.cos (φ - 2 * Real.pi * (k : ℕ) / 3)) / 3)
          ((0 + 1 * Real.cos (φ - 2 * Real.pi * (k : ℕ) / 3)) / 3) r :=
        ((hasDerivAt_const r (1 : ℝ)).add ((hasDerivAt_id r).mul_const _)).div_const 3
      simpa using h1
    have hrp : ∀ (k : Fin 3) (r : ℝ),
        r * (Real.cos (φ - 2 * Real.pi * (k : ℕ) / 3) / 3) = trineP r φ k - 1 / 3 := fun k r => by
      unfold trineP; ring
    have hderiv_F : ∀ r : ℝ, HasDerivAt F
        ((n1 + n2 + n3 + 2 : ℝ) * (r * (trineP r φ 0 ^ n1 * trineP r φ 1 ^ n2 * trineP r φ 2 ^ n3)) -
         (1 / 3 : ℝ) * (r * ((n1 : ℝ) * (trineP r φ 0 ^ (n1 - 1) * trineP r φ 1 ^ n2 * trineP r φ 2 ^ n3) +
                             (n2 : ℝ) * (trineP r φ 0 ^ n1 * trineP r φ 1 ^ (n2 - 1) * trineP r φ 2 ^ n3) +
                             (n3 : ℝ) * (trineP r φ 0 ^ n1 * trineP r φ 1 ^ n2 * trineP r φ 2 ^ (n3 - 1))))) r := by
      intro r
      have hd_r2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * r) r := by
        simpa using (hasDerivAt_pow 2 r)
      have hd0 := (hderiv_p 0 r).pow n1
      have hd1 := (hderiv_p 1 r).pow n2
      have hd2 := (hderiv_p 2 r).pow n3
      have hdF := hd_r2.mul ((hd0.mul hd1).mul hd2)
      have hterm : ∀ (k : Fin 3) (m : ℕ),
          (m : ℝ) * (r * (Real.cos (φ - 2 * Real.pi * (k : ℕ) / 3) / 3)) * trineP r φ k ^ (m - 1) =
            (m : ℝ) * trineP r φ k ^ m - (1 / 3 : ℝ) * (m : ℝ) * trineP r φ k ^ (m - 1) := fun k m => by
        cases m with
        | zero => simp
        | succ q => rw [hrp k r]; simp only [Nat.add_sub_cancel, pow_succ]; ring
      have h0' := congrArg (fun x => r * x * (trineP r φ 1 ^ n2 * trineP r φ 2 ^ n3)) (hterm 0 n1)
      have h1' := congrArg (fun x => r * x * (trineP r φ 0 ^ n1 * trineP r φ 2 ^ n3)) (hterm 1 n2)
      have h2' := congrArg (fun x => r * x * (trineP r φ 0 ^ n1 * trineP r φ 1 ^ n2)) (hterm 2 n3)
      convert hdF using 1
      change _ = 2 * r * (trineP r φ 0 ^ n1 * trineP r φ 1 ^ n2 * trineP r φ 2 ^ n3) +
        r ^ 2 * ((↑n1 * trineP r φ 0 ^ (n1 - 1) * (Real.cos (φ - 2 * Real.pi * ↑(0 : Fin 3) / 3) / 3) *
            trineP r φ 1 ^ n2 + trineP r φ 0 ^ n1 * (↑n2 * trineP r φ 1 ^ (n2 - 1) *
            (Real.cos (φ - 2 * Real.pi * ↑(1 : Fin 3) / 3) / 3))) * trineP r φ 2 ^ n3 +
          trineP r φ 0 ^ n1 * trineP r φ 1 ^ n2 * (↑n3 * trineP r φ 2 ^ (n3 - 1) *
            (Real.cos (φ - 2 * Real.pi * ↑(2 : Fin 3) / 3) / 3)))
      linarith
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hderiv_F r)
      ((by unfold trineP; fun_prop : Continuous _).intervalIntegrable 0 1)
    have hF1 : F 1 = trineP 1 φ 0 ^ n1 * trineP 1 φ 1 ^ n2 * trineP 1 φ 2 ^ n3 := by simp [F]
    have hF0 : F 0 = 0 := by simp [F]
    linarith
  have hswap : ∀ a b c : ℕ,
      (1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ∫ r in (0 : ℝ)..1, r * (trineP r φ 0 ^ a * trineP r φ 1 ^ b * trineP r φ 2 ^ c) =
      (1 / 2 : ℝ) * trineM1 a b c := by
    intro a b c
    unfold trineM1
    have hcont : Continuous (Function.uncurry fun φ r : ℝ =>
        r * (trineP r φ 0 ^ a * trineP r φ 1 ^ b * trineP r φ 2 ^ c)) := by
      change Continuous fun p : ℝ × ℝ => p.2 * (trineP p.2 p.1 0 ^ a * trineP p.2 p.1 1 ^ b * trineP p.2 p.1 2 ^ c)
      unfold trineP; fun_prop
    rw [intervalIntegral_swap_continuous hcont (by positivity) zero_le_one]
    simp_rw [intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_const_mul]
    ring_nf
  have havg : trineL n1 n2 n3 =
      (n1 + n2 + n3 + 2 : ℝ) * ((1 / 2 : ℝ) * trineM1 n1 n2 n3) -
      (1 / 3 : ℝ) * ((n1 : ℝ) * ((1 / 2 : ℝ) * trineM1 (n1 - 1) n2 n3) +
                     (n2 : ℝ) * ((1 / 2 : ℝ) * trineM1 n1 (n2 - 1) n3) +
                     (n3 : ℝ) * ((1 / 2 : ℝ) * trineM1 n1 n2 (n3 - 1))) := by
    unfold trineL
    have hint_r : ∀ (a b c : ℕ) (φ : ℝ),
        IntervalIntegrable (fun r => r * (trineP r φ 0 ^ a * trineP r φ 1 ^ b * trineP r φ 2 ^ c)) volume 0 1 :=
      fun a b c φ => (by unfold trineP; fun_prop : Continuous _).intervalIntegrable 0 1
    have hint_φ : ∀ (a b c : ℕ),
        IntervalIntegrable (fun φ => ∫ r in (0 : ℝ)..1,
          r * (trineP r φ 0 ^ a * trineP r φ 1 ^ b * trineP r φ 2 ^ c)) volume 0 (2 * Real.pi) := fun a b c => by
      have hcont : Continuous (fun φ => ∫ r in (0 : ℝ)..1,
          r * (trineP r φ 0 ^ a * trineP r φ 1 ^ b * trineP r φ 2 ^ c)) := by
        refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
        unfold trineP; fun_prop
      exact hcont.intervalIntegrable 0 (2 * Real.pi)
    have hstep1 : ∀ φ : ℝ,
        trineP 1 φ 0 ^ n1 * trineP 1 φ 1 ^ n2 * trineP 1 φ 2 ^ n3 =
          (n1 + n2 + n3 + 2 : ℝ) * (∫ r in (0 : ℝ)..1, r * (trineP r φ 0 ^ n1 * trineP r φ 1 ^ n2 * trineP r φ 2 ^ n3)) -
          (1 / 3 : ℝ) * ((n1 : ℝ) * (∫ r in (0 : ℝ)..1, r * (trineP r φ 0 ^ (n1 - 1) * trineP r φ 1 ^ n2 * trineP r φ 2 ^ n3)) +
                         (n2 : ℝ) * (∫ r in (0 : ℝ)..1, r * (trineP r φ 0 ^ n1 * trineP r φ 1 ^ (n2 - 1) * trineP r φ 2 ^ n3)) +
                         (n3 : ℝ) * (∫ r in (0 : ℝ)..1, r * (trineP r φ 0 ^ n1 * trineP r φ 1 ^ n2 * trineP r φ 2 ^ (n3 - 1)))) := by
      intro φ
      rw [h1d φ]
      have hsub := intervalIntegral.integral_sub
        ((hint_r n1 n2 n3 φ).const_mul (n1 + n2 + n3 + 2 : ℝ))
        ((((hint_r (n1 - 1) n2 n3 φ).const_mul (n1 : ℝ)).add
          ((hint_r n1 (n2 - 1) n3 φ).const_mul (n2 : ℝ))).add
          ((hint_r n1 n2 (n3 - 1) φ).const_mul (n3 : ℝ)) |>.const_mul (1 / 3 : ℝ))
      have heq : (fun r => (n1 + n2 + n3 + 2 : ℝ) * (r * (trineP r φ 0 ^ n1 * trineP r φ 1 ^ n2 * trineP r φ 2 ^ n3)) -
          (1 / 3 : ℝ) * (r * ((n1 : ℝ) * (trineP r φ 0 ^ (n1 - 1) * trineP r φ 1 ^ n2 * trineP r φ 2 ^ n3) +
            (n2 : ℝ) * (trineP r φ 0 ^ n1 * trineP r φ 1 ^ (n2 - 1) * trineP r φ 2 ^ n3) +
            (n3 : ℝ) * (trineP r φ 0 ^ n1 * trineP r φ 1 ^ n2 * trineP r φ 2 ^ (n3 - 1))))) =
          (fun r => (n1 + n2 + n3 + 2 : ℝ) * (r * (trineP r φ 0 ^ n1 * trineP r φ 1 ^ n2 * trineP r φ 2 ^ n3)) -
          (1 / 3 : ℝ) * ((n1 : ℝ) * (r * (trineP r φ 0 ^ (n1 - 1) * trineP r φ 1 ^ n2 * trineP r φ 2 ^ n3)) +
            (n2 : ℝ) * (r * (trineP r φ 0 ^ n1 * trineP r φ 1 ^ (n2 - 1) * trineP r φ 2 ^ n3)) +
            (n3 : ℝ) * (r * (trineP r φ 0 ^ n1 * trineP r φ 1 ^ n2 * trineP r φ 2 ^ (n3 - 1))))) := by
        ext r; ring
      rw [heq, hsub, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_add
            (((hint_r (n1 - 1) n2 n3 φ).const_mul _).add ((hint_r n1 (n2 - 1) n3 φ).const_mul _))
            ((hint_r n1 n2 (n3 - 1) φ).const_mul _),
          intervalIntegral.integral_add
            ((hint_r (n1 - 1) n2 n3 φ).const_mul _)
            ((hint_r n1 (n2 - 1) n3 φ).const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul]
    simp_rw [hstep1]
    rw [intervalIntegral.integral_sub
          ((hint_φ n1 n2 n3).const_mul _)
          ((((hint_φ (n1 - 1) n2 n3).const_mul _).add ((hint_φ n1 (n2 - 1) n3).const_mul _)).add
            ((hint_φ n1 n2 (n3 - 1)).const_mul _) |>.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add
          (((hint_φ (n1 - 1) n2 n3).const_mul _).add ((hint_φ n1 (n2 - 1) n3).const_mul _))
          ((hint_φ n1 n2 (n3 - 1)).const_mul _),
        intervalIntegral.integral_add
          ((hint_φ (n1 - 1) n2 n3).const_mul _)
          ((hint_φ n1 (n2 - 1) n3).const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
    have h0 := hswap n1 n2 n3
    have h1 := hswap (n1 - 1) n2 n3
    have h2 := hswap n1 (n2 - 1) n3
    have h3 := hswap n1 n2 (n3 - 1)
    linear_combination (n1 + n2 + n3 + 2 : ℝ) * h0 - (1 / 3 : ℝ) * (n1 : ℝ) * h1 -
      (1 / 3 : ℝ) * (n2 : ℝ) * h2 - (1 / 3 : ℝ) * (n3 : ℝ) * h3
  linarith

private lemma trineL_angular_recurrence (n1 n2 n3 : ℕ) :
    3 * (n1 + n2 + n3 + 1 : ℝ) * trineL (n1 + 1) n2 n3 =
      (n1 + n2 + n3 + 1 + n1 : ℝ) * trineL n1 n2 n3 +
      (n2 : ℝ) * trineL (n1 + 1) (n2 - 1) n3 +
      (n3 : ℝ) * trineL (n1 + 1) n2 (n3 - 1) -
      (1 / 2 : ℝ) * (n2 : ℝ) * trineL n1 (n2 - 1) n3 -
      (1 / 2 : ℝ) * (n3 : ℝ) * trineL n1 n2 (n3 - 1) := by
  let G : ℝ → ℝ := fun φ => Real.sin φ * (trineP 1 φ 0 ^ n1 * trineP 1 φ 1 ^ n2 * trineP 1 φ 2 ^ n3)
  have hderiv_p : ∀ (k : Fin 3) (φ : ℝ),
      HasDerivAt (fun t => trineP 1 t k) (-Real.sin (φ - 2 * Real.pi * (k : ℕ) / 3) / 3) φ := fun k φ => by
    unfold trineP
    have hsub : HasDerivAt (fun t : ℝ => t - 2 * Real.pi * (k : ℕ) / 3) 1 φ := (hasDerivAt_id φ).sub_const _
    have hc : HasDerivAt (fun t : ℝ => Real.cos (t - 2 * Real.pi * (k : ℕ) / 3))
        (-Real.sin (φ - 2 * Real.pi * (k : ℕ) / 3)) φ := by
      have h := (Real.hasDerivAt_cos (φ - 2 * Real.pi * (k : ℕ) / 3)).comp φ hsub
      simpa [Function.comp_def] using h
    have h1 := ((hasDerivAt_const φ (1 : ℝ)).add (hc.const_mul 1)).div_const 3
    simpa using h1
  have hsin_p0 : ∀ φ : ℝ, Real.sin φ * (-Real.sin (φ - 2 * Real.pi * ((0 : Fin 3) : ℕ) / 3) / 3) =
      (3 * trineP 1 φ 0 - 2) * trineP 1 φ 0 := fun φ => by
    have hp0 : trineP 1 φ 0 = (1 + Real.cos φ) / 3 := by simp [trineP]
    rw [hp0]; simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_div, sub_zero]
    have hpyth := Real.cos_sq_add_sin_sq φ
    linear_combination -(1 / 3 : ℝ) * hpyth
  have hsin_p1 : ∀ φ : ℝ, Real.sin φ * (-Real.sin (φ - 2 * Real.pi * ((1 : Fin 3) : ℕ) / 3) / 3) =
      (3 * trineP 1 φ 0 - 1) * trineP 1 φ 1 - trineP 1 φ 0 + 1 / 2 := fun φ => by
    have hp0 : trineP 1 φ 0 = (1 + Real.cos φ) / 3 := by simp [trineP]
    have hp1 : trineP 1 φ 1 = (1 + Real.cos (φ - 2 * Real.pi / 3)) / 3 := by simp [trineP]
    rw [hp0, hp1]; simp only [Fin.val_one, Nat.cast_one, mul_one]
    rw [Real.sin_sub, Real.cos_sub, cos_two_pi_div_three, sin_two_pi_div_three]
    have hpyth := Real.cos_sq_add_sin_sq φ
    linear_combination (1 / 6 : ℝ) * hpyth
  have hsin_p2 : ∀ φ : ℝ, Real.sin φ * (-Real.sin (φ - 2 * Real.pi * ((2 : Fin 3) : ℕ) / 3) / 3) =
      (3 * trineP 1 φ 0 - 1) * trineP 1 φ 2 - trineP 1 φ 0 + 1 / 2 := fun φ => by
    have hp0 : trineP 1 φ 0 = (1 + Real.cos φ) / 3 := by simp [trineP]
    have hp2 : trineP 1 φ 2 = (1 + Real.cos (φ - 4 * Real.pi / 3)) / 3 := by
      simp only [trineP, Fin.val_two, Nat.cast_ofNat, one_mul]
      rw [show φ - 2 * Real.pi * 2 / 3 = φ - 4 * Real.pi / 3 by ring]
    rw [hp0, hp2]
    rw [show φ - 2 * Real.pi * ((2 : Fin 3) : ℕ) / 3 = φ - 4 * Real.pi / 3 by norm_num; ring]
    rw [Real.sin_sub, Real.cos_sub, cos_four_pi_div_three, sin_four_pi_div_three]
    have hpyth := Real.cos_sq_add_sin_sq φ
    linear_combination (1 / 6 : ℝ) * hpyth
  have hderiv_G : ∀ φ : ℝ, HasDerivAt G
      (3 * (n1 + n2 + n3 + 1 : ℝ) * (trineP 1 φ 0 ^ (n1 + 1) * trineP 1 φ 1 ^ n2 * trineP 1 φ 2 ^ n3) -
       (n1 + n2 + n3 + 1 + n1 : ℝ) * (trineP 1 φ 0 ^ n1 * trineP 1 φ 1 ^ n2 * trineP 1 φ 2 ^ n3) -
       (n2 : ℝ) * (trineP 1 φ 0 ^ (n1 + 1) * trineP 1 φ 1 ^ (n2 - 1) * trineP 1 φ 2 ^ n3) -
       (n3 : ℝ) * (trineP 1 φ 0 ^ (n1 + 1) * trineP 1 φ 1 ^ n2 * trineP 1 φ 2 ^ (n3 - 1)) +
       (1 / 2 : ℝ) * (n2 : ℝ) * (trineP 1 φ 0 ^ n1 * trineP 1 φ 1 ^ (n2 - 1) * trineP 1 φ 2 ^ n3) +
       (1 / 2 : ℝ) * (n3 : ℝ) * (trineP 1 φ 0 ^ n1 * trineP 1 φ 1 ^ n2 * trineP 1 φ 2 ^ (n3 - 1))) φ := by
    intro φ
    have hd0 := (hderiv_p 0 φ).pow n1
    have hd1 := (hderiv_p 1 φ).pow n2
    have hd2 := (hderiv_p 2 φ).pow n3
    have hdG := (Real.hasDerivAt_sin φ).mul ((hd0.mul hd1).mul hd2)
    have hcos : Real.cos φ = 3 * trineP 1 φ 0 - 1 := by simp [trineP]; ring
    have ht0 : (n1 : ℝ) * trineP 1 φ 0 ^ (n1 - 1) *
        (Real.sin φ * (-Real.sin (φ - 2 * Real.pi * ((0 : Fin 3) : ℕ) / 3) / 3)) =
        (n1 : ℝ) * (3 * trineP 1 φ 0 ^ (n1 + 1) - 2 * trineP 1 φ 0 ^ n1) := by
      cases n1 with
      | zero => simp
      | succ m => rw [hsin_p0 φ]; simp only [Nat.add_sub_cancel, pow_succ]; ring
    have ht1 : (n2 : ℝ) * trineP 1 φ 1 ^ (n2 - 1) *
        (Real.sin φ * (-Real.sin (φ - 2 * Real.pi * ((1 : Fin 3) : ℕ) / 3) / 3)) =
        (n2 : ℝ) * ((3 * trineP 1 φ 0 - 1) * trineP 1 φ 1 ^ n2 -
          (trineP 1 φ 0 - 1 / 2) * trineP 1 φ 1 ^ (n2 - 1)) := by
      cases n2 with
      | zero => simp
      | succ m => rw [hsin_p1 φ]; simp only [Nat.add_sub_cancel, pow_succ]; ring
    have ht2 : (n3 : ℝ) * trineP 1 φ 2 ^ (n3 - 1) *
        (Real.sin φ * (-Real.sin (φ - 2 * Real.pi * ((2 : Fin 3) : ℕ) / 3) / 3)) =
        (n3 : ℝ) * ((3 * trineP 1 φ 0 - 1) * trineP 1 φ 2 ^ n3 -
          (trineP 1 φ 0 - 1 / 2) * trineP 1 φ 2 ^ (n3 - 1)) := by
      cases n3 with
      | zero => simp
      | succ m => rw [hsin_p2 φ]; simp only [Nat.add_sub_cancel, pow_succ]; ring
    convert hdG using 1
    change _ = Real.cos φ * (trineP 1 φ 0 ^ n1 * trineP 1 φ 1 ^ n2 * trineP 1 φ 2 ^ n3) +
      Real.sin φ * ((↑n1 * trineP 1 φ 0 ^ (n1 - 1) * (-Real.sin (φ - 2 * Real.pi * ↑(0 : Fin 3) / 3) / 3) *
        trineP 1 φ 1 ^ n2 + trineP 1 φ 0 ^ n1 * (↑n2 * trineP 1 φ 1 ^ (n2 - 1) *
        (-Real.sin (φ - 2 * Real.pi * ↑(1 : Fin 3) / 3) / 3))) * trineP 1 φ 2 ^ n3 +
        trineP 1 φ 0 ^ n1 * trineP 1 φ 1 ^ n2 * (↑n3 * trineP 1 φ 2 ^ (n3 - 1) *
        (-Real.sin (φ - 2 * Real.pi * ↑(2 : Fin 3) / 3) / 3)))
    have h0' := congrArg (fun x => x * (trineP 1 φ 1 ^ n2 * trineP 1 φ 2 ^ n3)) ht0
    have h1' := congrArg (fun x => x * (trineP 1 φ 0 ^ n1 * trineP 1 φ 2 ^ n3)) ht1
    have h2' := congrArg (fun x => x * (trineP 1 φ 0 ^ n1 * trineP 1 φ 1 ^ n2)) ht2
    have hpow : trineP 1 φ 0 ^ (n1 + 1) = trineP 1 φ 0 ^ n1 * trineP 1 φ 0 := pow_succ _ _
    rw [hcos]
    linear_combination -h0' - h1' - h2' +
      (3 * (n1 + n2 + n3 + 1 : ℝ) * trineP 1 φ 1 ^ n2 * trineP 1 φ 2 ^ n3 -
       (n2 : ℝ) * trineP 1 φ 1 ^ (n2 - 1) * trineP 1 φ 2 ^ n3 -
       (n3 : ℝ) * trineP 1 φ 1 ^ n2 * trineP 1 φ 2 ^ (n3 - 1)) * hpow
  have hint_mono : ∀ a b c : ℕ,
      IntervalIntegrable (fun φ => trineP 1 φ 0 ^ a * trineP 1 φ 1 ^ b * trineP 1 φ 2 ^ c)
        volume 0 (2 * Real.pi) := fun a b c =>
    (by unfold trineP; fun_prop : Continuous _).intervalIntegrable 0 (2 * Real.pi)
  have hI0 := hint_mono (n1 + 1) n2 n3 |>.const_mul (3 * (n1 + n2 + n3 + 1 : ℝ))
  have hI1 := hint_mono n1 n2 n3 |>.const_mul (n1 + n2 + n3 + 1 + n1 : ℝ)
  have hI2 := hint_mono (n1 + 1) (n2 - 1) n3 |>.const_mul (n2 : ℝ)
  have hI3 := hint_mono (n1 + 1) n2 (n3 - 1) |>.const_mul (n3 : ℝ)
  have hI4 := hint_mono n1 (n2 - 1) n3 |>.const_mul ((1 / 2 : ℝ) * (n2 : ℝ))
  have hI5 := hint_mono n1 n2 (n3 - 1) |>.const_mul ((1 / 2 : ℝ) * (n3 : ℝ))
  have hint_all := ((((hI0.sub hI1).sub hI2).sub hI3).add hI4).add hI5
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun φ _ => hderiv_G φ) hint_all
  have hG0 : G 0 = 0 := by simp [G]
  have hG2pi : G (2 * Real.pi) = 0 := by simp [G, Real.sin_two_pi]
  rw [hG2pi, hG0, sub_zero] at hftc
  have hzero : (1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi),
      (3 * (n1 + n2 + n3 + 1 : ℝ) * (trineP 1 φ 0 ^ (n1 + 1) * trineP 1 φ 1 ^ n2 * trineP 1 φ 2 ^ n3) -
       (n1 + n2 + n3 + 1 + n1 : ℝ) * (trineP 1 φ 0 ^ n1 * trineP 1 φ 1 ^ n2 * trineP 1 φ 2 ^ n3) -
       (n2 : ℝ) * (trineP 1 φ 0 ^ (n1 + 1) * trineP 1 φ 1 ^ (n2 - 1) * trineP 1 φ 2 ^ n3) -
       (n3 : ℝ) * (trineP 1 φ 0 ^ (n1 + 1) * trineP 1 φ 1 ^ n2 * trineP 1 φ 2 ^ (n3 - 1)) +
       (1 / 2 : ℝ) * (n2 : ℝ) * (trineP 1 φ 0 ^ n1 * trineP 1 φ 1 ^ (n2 - 1) * trineP 1 φ 2 ^ n3) +
       (1 / 2 : ℝ) * (n3 : ℝ) * (trineP 1 φ 0 ^ n1 * trineP 1 φ 1 ^ n2 * trineP 1 φ 2 ^ (n3 - 1))) = 0 := by
    rw [hftc, mul_zero]
  rw [intervalIntegral.integral_add ((((hI0.sub hI1).sub hI2).sub hI3).add hI4) hI5,
      intervalIntegral.integral_add (((hI0.sub hI1).sub hI2).sub hI3) hI4,
      intervalIntegral.integral_sub ((hI0.sub hI1).sub hI2) hI3,
      intervalIntegral.integral_sub (hI0.sub hI1) hI2,
      intervalIntegral.integral_sub hI0 hI1,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hzero
  unfold trineL
  linarith

/-- **Sec. 3.2 (Eqs. 28–39 — Trine Moments, Cubic Identity, Symmetries & Exact Recurrences)**:
1. **Cubic identity (Eq. 32)**: `p_1 p_2 p_3 = (1/27)(1 - (3/4) r² + (1/4) r³ cos(3φ))`;
2. **Initial values & integer shift (Eqs. 33–34)**: `M_1(0,0,0) = L(0,0,0) = 1` and
   `M_{k+1}(n_1, n_2, n_3) = M_1(n_1 + k, n_2 + k, n_3 + k)` for all `k ∈ ℕ`;
3. **Full `S_3` permutation symmetry (Eq. 30)** for `M_β` (every `β : ℝ`) and `L`;
4. **Sum rule (Eq. 31)**: `M_1(n_1+1,n_2,n_3) + M_1(n_1,n_2+1,n_3) + M_1(n_1,n_2,n_3+1) = M_1(n_1,n_2,n_3)`
   and identically for `L`;
5. **Radial divergence recurrence (Eq. 37)**:
   `(N + 2) M_1(n_1, n_2, n_3) - 2 L(n_1, n_2, n_3) =
    (1/3)(n_1 M_1(n_1-1, n_2, n_3) + n_2 M_1(n_1, n_2-1, n_3) + n_3 M_1(n_1, n_2, n_3-1))`;
6. **Angular surface recurrence (Eq. 39)**:
   `3(N + 1) L(n_1+1, n_2, n_3) = (N + 1 + n_1) L(n_1, n_2, n_3) + n_2 L(n_1+1, n_2-1, n_3) +
    n_3 L(n_1+1, n_2, n_3-1) - (1/2) n_2 L(n_1, n_2-1, n_3) - (1/2) n_3 L(n_1, n_2, n_3-1)`. -/
public theorem trine_moments_symmetry_and_recurrences_sec32 :
    (∀ r φ : ℝ, trineP r φ 0 * trineP r φ 1 * trineP r φ 2 =
      (1 / 27 : ℝ) * (1 - (3 / 4 : ℝ) * r ^ 2 + (1 / 4 : ℝ) * r ^ 3 * Real.cos (3 * φ))) ∧
    (trineM1 0 0 0 = 1 ∧ trineL 0 0 0 = 1) ∧
    (∀ (k n1 n2 n3 : ℕ), trineM ((k : ℝ) + 1) n1 n2 n3 = trineM1 (n1 + k) (n2 + k) (n3 + k)) ∧
    (∀ (β : ℝ) (n1 n2 n3 : ℕ),
      trineM β n1 n2 n3 = trineM β n2 n3 n1 ∧ trineM β n1 n2 n3 = trineM β n3 n1 n2 ∧
      trineM β n1 n2 n3 = trineM β n1 n3 n2 ∧ trineM β n1 n2 n3 = trineM β n2 n1 n3 ∧
      trineM β n1 n2 n3 = trineM β n3 n2 n1) ∧
    (∀ (n1 n2 n3 : ℕ),
      trineL n1 n2 n3 = trineL n2 n3 n1 ∧ trineL n1 n2 n3 = trineL n3 n1 n2 ∧
      trineL n1 n2 n3 = trineL n1 n3 n2 ∧ trineL n1 n2 n3 = trineL n2 n1 n3 ∧
      trineL n1 n2 n3 = trineL n3 n2 n1) ∧
    (∀ (n1 n2 n3 : ℕ),
      trineM1 (n1 + 1) n2 n3 + trineM1 n1 (n2 + 1) n3 + trineM1 n1 n2 (n3 + 1) = trineM1 n1 n2 n3 ∧
      trineL (n1 + 1) n2 n3 + trineL n1 (n2 + 1) n3 + trineL n1 n2 (n3 + 1) = trineL n1 n2 n3) ∧
    (∀ (n1 n2 n3 : ℕ),
      ((n1 + n2 + n3 + 2 : ℝ) * trineM1 n1 n2 n3 - 2 * trineL n1 n2 n3) =
        (1 / 3 : ℝ) * ((n1 : ℝ) * trineM1 (n1 - 1) n2 n3 +
                       (n2 : ℝ) * trineM1 n1 (n2 - 1) n3 +
                       (n3 : ℝ) * trineM1 n1 n2 (n3 - 1))) ∧
    (∀ (n1 n2 n3 : ℕ),
      3 * (n1 + n2 + n3 + 1 : ℝ) * trineL (n1 + 1) n2 n3 =
        (n1 + n2 + n3 + 1 + n1 : ℝ) * trineL n1 n2 n3 +
        (n2 : ℝ) * trineL (n1 + 1) (n2 - 1) n3 +
        (n3 : ℝ) * trineL (n1 + 1) n2 (n3 - 1) -
        (1 / 2 : ℝ) * (n2 : ℝ) * trineL n1 (n2 - 1) n3 -
        (1 / 2 : ℝ) * (n3 : ℝ) * trineL n1 n2 (n3 - 1)) := by
  have hL0 : trineL 0 0 0 = 1 := by
    unfold trineL
    simp only [pow_zero, mul_one, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    field_simp [Real.pi_pos.ne']
  have hM0 : trineM1 0 0 0 = 1 := by
    unfold trineM1
    have hinner : ∀ r : ℝ, (1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi),
        trineP r φ 0 ^ 0 * trineP r φ 1 ^ 0 * trineP r φ 2 ^ 0 = 1 := fun r => by
      simp only [pow_zero, mul_one, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      field_simp [Real.pi_pos.ne']
    simp_rw [hinner, mul_one]
    rw [integral_id]
    norm_num
  have hshift : ∀ (k n1 n2 n3 : ℕ), trineM ((k : ℝ) + 1) n1 n2 n3 = trineM1 (n1 + k) (n2 + k) (n3 + k) := by
    intro k n1 n2 n3
    unfold trineM trineM1
    congr 1
    refine intervalIntegral.integral_congr fun r _ => ?_
    congr 2
    refine intervalIntegral.integral_congr fun φ _ => ?_
    have heq : ∀ n : ℕ, (n : ℝ) + ((k : ℝ) + 1) - 1 = ((n + k : ℕ) : ℝ) := fun n => by push_cast; ring
    simp only [heq, Real.rpow_natCast]
  have hsum : ∀ (n1 n2 n3 : ℕ),
      trineM1 (n1 + 1) n2 n3 + trineM1 n1 (n2 + 1) n3 + trineM1 n1 n2 (n3 + 1) = trineM1 n1 n2 n3 ∧
      trineL (n1 + 1) n2 n3 + trineL n1 (n2 + 1) n3 + trineL n1 n2 (n3 + 1) = trineL n1 n2 n3 := by
    intro n1 n2 n3
    have hint_φ : ∀ (r : ℝ) (a b c : ℕ),
        IntervalIntegrable (fun φ => trineP r φ 0 ^ a * trineP r φ 1 ^ b * trineP r φ 2 ^ c)
          volume 0 (2 * Real.pi) := fun r a b c =>
      (by unfold trineP; fun_prop : Continuous _).intervalIntegrable 0 (2 * Real.pi)
    have hinner : ∀ r : ℝ,
        ((1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi),
            trineP r φ 0 ^ (n1 + 1) * trineP r φ 1 ^ n2 * trineP r φ 2 ^ n3) +
        ((1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi),
            trineP r φ 0 ^ n1 * trineP r φ 1 ^ (n2 + 1) * trineP r φ 2 ^ n3) +
        ((1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi),
            trineP r φ 0 ^ n1 * trineP r φ 1 ^ n2 * trineP r φ 2 ^ (n3 + 1)) =
        (1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi),
            trineP r φ 0 ^ n1 * trineP r φ 1 ^ n2 * trineP r φ 2 ^ n3 := fun r => by
      rw [← mul_add, ← mul_add, ← intervalIntegral.integral_add (hint_φ r (n1 + 1) n2 n3) (hint_φ r n1 (n2 + 1) n3),
          ← intervalIntegral.integral_add ((hint_φ r (n1 + 1) n2 n3).add (hint_φ r n1 (n2 + 1) n3))
              (hint_φ r n1 n2 (n3 + 1))]
      congr 1
      refine intervalIntegral.integral_congr fun φ _ => ?_
      have hs := trineP_sum r φ
      have h0 : trineP r φ 0 ^ (n1 + 1) = trineP r φ 0 ^ n1 * trineP r φ 0 := pow_succ _ _
      have h1 : trineP r φ 1 ^ (n2 + 1) = trineP r φ 1 ^ n2 * trineP r φ 1 := pow_succ _ _
      have h2 : trineP r φ 2 ^ (n3 + 1) = trineP r φ 2 ^ n3 * trineP r φ 2 := pow_succ _ _
      rw [h0, h1, h2]
      linear_combination (trineP r φ 0 ^ n1 * trineP r φ 1 ^ n2 * trineP r φ 2 ^ n3) * hs
    refine ⟨?_, hinner 1⟩
    unfold trineM1
    have hint_r : ∀ a b c : ℕ,
        IntervalIntegrable (fun r => r * ((1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi),
          trineP r φ 0 ^ a * trineP r φ 1 ^ b * trineP r φ 2 ^ c)) volume 0 1 := fun a b c => by
      have hcont : Continuous (fun r => r * ((1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi),
          trineP r φ 0 ^ a * trineP r φ 1 ^ b * trineP r φ 2 ^ c)) := by
        refine continuous_id.mul (continuous_const.mul ?_)
        refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 (2 * Real.pi)
        unfold trineP; fun_prop
      exact hcont.intervalIntegrable 0 1
    rw [← mul_add, ← mul_add,
        ← intervalIntegral.integral_add (hint_r (n1 + 1) n2 n3) (hint_r n1 (n2 + 1) n3),
        ← intervalIntegral.integral_add ((hint_r (n1 + 1) n2 n3).add (hint_r n1 (n2 + 1) n3))
            (hint_r n1 n2 (n3 + 1))]
    congr 1
    refine intervalIntegral.integral_congr fun r _ => ?_
    rw [← mul_add, ← mul_add, hinner r]
  exact ⟨trineP_cubic_eq32, ⟨hM0, hL0⟩, hshift, trineM_perm, trineL_perm, hsum,
         trineM1_radial_recurrence, trineL_angular_recurrence⟩

/-! ### Part 4: Closed-Form Moment Identities (Eq. 40) & Analytic `M_0(0,0,0) = 12 π √3` (Eq. 41) -/

private lemma periodic_three_mul_integral (g : ℝ → ℝ) (hg : Function.Periodic g (2 * Real.pi))
    (hint : ∀ a b : ℝ, IntervalIntegrable g volume a b) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), g (3 * φ) = ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ := by
  have hcomp : ∫ φ in (0 : ℝ)..(2 * Real.pi), g (3 * φ) =
      (3 : ℝ)⁻¹ * ∫ θ in (0 : ℝ)..(6 * Real.pi), g θ := by
    have h := intervalIntegral.integral_comp_mul_left (f := g) (a := (0 : ℝ)) (b := 2 * Real.pi) (c := (3 : ℝ))
    rw [mul_zero, show (3 : ℝ) * (2 * Real.pi) = 6 * Real.pi by ring, smul_eq_mul] at h
    exact h (by norm_num)
  have h1 : ∫ θ in (0 : ℝ)..(6 * Real.pi), g θ =
      (∫ θ in (0 : ℝ)..(2 * Real.pi), g θ) +
      (∫ θ in (2 * Real.pi)..(4 * Real.pi), g θ) +
      (∫ θ in (4 * Real.pi)..(6 * Real.pi), g θ) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hint 0 (2 * Real.pi)) (hint (2 * Real.pi) (4 * Real.pi)),
        intervalIntegral.integral_add_adjacent_intervals (hint 0 (4 * Real.pi)) (hint (4 * Real.pi) (6 * Real.pi))]
  have h2 : ∫ θ in (2 * Real.pi)..(4 * Real.pi), g θ = ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ := by
    simpa [show (2 * Real.pi : ℝ) + 2 * Real.pi = 4 * Real.pi by ring] using
      hg.intervalIntegral_add_eq (2 * Real.pi) 0
  have h3 : ∫ θ in (4 * Real.pi)..(6 * Real.pi), g θ = ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ := by
    simpa [show (4 * Real.pi : ℝ) + 2 * Real.pi = 6 * Real.pi by ring] using
      hg.intervalIntegral_add_eq (4 * Real.pi) 0
  rw [hcomp, h1, h2, h3]
  ring

private lemma inv_a_add_b_cos_integral {a b : ℝ} (hb : 0 ≤ b) (hba : b < a) :
    (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), (a + b * Real.cos θ)⁻¹ =
      1 / Real.sqrt (a ^ 2 - b ^ 2) := by
  have ha_pos : 0 < a := by linarith
  have hab_pos : 0 < a + b := by linarith
  have hsub_pos : 0 < a - b := by linarith
  have hsq_pos : 0 < a ^ 2 - b ^ 2 := by nlinarith
  have hsqrt_pos : 0 < Real.sqrt (a ^ 2 - b ^ 2) := Real.sqrt_pos.mpr hsq_pos
  have hden_pos : ∀ θ : ℝ, 0 < a + b * Real.cos θ := fun θ => by
    have hc : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
    nlinarith
  have hcont_inv : Continuous (fun θ : ℝ => (a + b * Real.cos θ)⁻¹) :=
    Continuous.inv₀ (by fun_prop) fun θ => (hden_pos θ).ne'
  set c : ℝ := Real.sqrt ((a - b) / (a + b))
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos hsub_pos hab_pos)
  have hc_sq : c ^ 2 = (a - b) / (a + b) := Real.sq_sqrt (div_pos hsub_pos hab_pos).le
  have hc_mul : c * (a + b) = Real.sqrt (a ^ 2 - b ^ 2) := by
    have h1 : (c * (a + b)) ^ 2 = a ^ 2 - b ^ 2 := by
      rw [mul_pow, hc_sq]; field_simp [hab_pos.ne']; ring
    have h2 : 0 ≤ c * (a + b) := by positivity
    rw [← h1, Real.sqrt_sq h2]
  let G : ℝ → ℝ := fun θ => (2 / Real.sqrt (a ^ 2 - b ^ 2)) * Real.arctan (c * Real.tan (θ / 2))
  have hderiv_G : ∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi, HasDerivAt G (a + b * Real.cos θ)⁻¹ θ := by
    intro θ hθ
    have hhalf : θ / 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩
    have hcos_pos : 0 < Real.cos (θ / 2) := Real.cos_pos_of_mem_Ioo hhalf
    have hd_half : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) θ := by
      simpa using (hasDerivAt_id θ).div_const 2
    have hd_tan : HasDerivAt (fun t : ℝ => Real.tan (t / 2)) ((1 / Real.cos (θ / 2) ^ 2) * (1 / 2)) θ := by
      have h := (Real.hasDerivAt_tan hcos_pos.ne').comp θ hd_half
      simpa [Function.comp_def] using h
    have hd_arg : HasDerivAt (fun t : ℝ => c * Real.tan (t / 2)) (c * ((1 / Real.cos (θ / 2) ^ 2) * (1 / 2))) θ :=
      hd_tan.const_mul c
    have hd_at : HasDerivAt (fun t : ℝ => Real.arctan (c * Real.tan (t / 2)))
        ((1 / (1 + (c * Real.tan (θ / 2)) ^ 2)) * (c * ((1 / Real.cos (θ / 2) ^ 2) * (1 / 2)))) θ := by
      have h := (Real.hasDerivAt_arctan (c * Real.tan (θ / 2))).comp θ hd_arg
      simpa [Function.comp_def] using h
    have hd_G := hd_at.const_mul (2 / Real.sqrt (a ^ 2 - b ^ 2))
    convert hd_G using 1
    have htan_eq : Real.tan (θ / 2) = Real.sin (θ / 2) / Real.cos (θ / 2) := Real.tan_eq_sin_div_cos _
    have hpyth : Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq (θ / 2)
    have hcos_dbl : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
      have h := Real.cos_two_mul (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h
      linarith
    have hdenom_eq : (a + b) * (Real.cos (θ / 2) ^ 2 + c ^ 2 * Real.sin (θ / 2) ^ 2) = a + b * Real.cos θ := by
      rw [hc_sq]
      field_simp [hab_pos.ne']
      rw [hcos_dbl]
      linear_combination a * hpyth
    have hden1_pos : 0 < Real.cos (θ / 2) ^ 2 + c ^ 2 * Real.sin (θ / 2) ^ 2 := by
      have := mul_pos hcos_pos hcos_pos; positivity
    have hden2_pos : 0 < 1 + (c * Real.tan (θ / 2)) ^ 2 := by positivity
    rw [htan_eq, ← hc_mul]
    field_simp [hcos_pos.ne', hc_pos.ne', hab_pos.ne', (hden_pos θ).ne', hden1_pos.ne', hden2_pos.ne']
    rw [← hdenom_eq]
  have hG0 : Filter.Tendsto G (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hcont0 : ContinuousAt G 0 := by
      unfold G
      have htan0 : ContinuousAt (fun θ : ℝ => Real.tan (θ / 2)) 0 :=
        (Real.continuousAt_tan.mpr (by simp)).comp (continuous_id.div_const 2).continuousAt
      exact ((Real.continuous_arctan.continuousAt.comp (htan0.const_mul c)).const_mul _)
    have hval0 : G 0 = 0 := by simp [G]
    have h := hcont0.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    rwa [hval0] at h
  have hGpi : Filter.Tendsto G (nhdsWithin Real.pi (Set.Iio Real.pi))
      (nhds (Real.pi / Real.sqrt (a ^ 2 - b ^ 2))) := by
    have hhalf_tend : Filter.Tendsto (fun θ : ℝ => θ / 2)
        (nhdsWithin Real.pi (Set.Iio Real.pi)) (nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2))) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · exact ((continuous_id.div_const 2).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with θ hθ
        change θ / 2 < Real.pi / 2; linarith [Set.mem_Iio.mp hθ]
    have htan_top : Filter.Tendsto (fun θ : ℝ => Real.tan (θ / 2))
        (nhdsWithin Real.pi (Set.Iio Real.pi)) Filter.atTop :=
      Real.tendsto_tan_pi_div_two.comp hhalf_tend
    have hmul_top : Filter.Tendsto (fun θ : ℝ => c * Real.tan (θ / 2))
        (nhdsWithin Real.pi (Set.Iio Real.pi)) Filter.atTop :=
      Filter.Tendsto.const_mul_atTop hc_pos htan_top
    have hat_tend : Filter.Tendsto (fun θ : ℝ => Real.arctan (c * Real.tan (θ / 2)))
        (nhdsWithin Real.pi (Set.Iio Real.pi)) (nhds (Real.pi / 2)) :=
      (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hmul_top
    have hG_tend := hat_tend.const_mul (2 / Real.sqrt (a ^ 2 - b ^ 2))
    convert hG_tend using 2
    field_simp [hsqrt_pos.ne']
  have hhalf_int : ∫ θ in (0 : ℝ)..Real.pi, (a + b * Real.cos θ)⁻¹ = Real.pi / Real.sqrt (a ^ 2 - b ^ 2) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto Real.pi_pos hderiv_G
      (hcont_inv.intervalIntegrable 0 Real.pi) hG0 hGpi
    linarith
  have hsecond : ∫ θ in Real.pi..(2 * Real.pi), (a + b * Real.cos θ)⁻¹ =
      ∫ θ in (0 : ℝ)..Real.pi, (a + b * Real.cos θ)⁻¹ := by
    have h := intervalIntegral.integral_comp_sub_left (fun θ : ℝ => (a + b * Real.cos θ)⁻¹) (2 * Real.pi)
      (a := (0 : ℝ)) (b := Real.pi)
    have hcos_sub : ∀ θ : ℝ, Real.cos (2 * Real.pi - θ) = Real.cos θ := fun θ => by
      rw [Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi]; ring
    simp only [hcos_sub, sub_zero, show 2 * Real.pi - Real.pi = Real.pi by ring] at h
    exact h.symm
  have hfull : ∫ θ in (0 : ℝ)..(2 * Real.pi), (a + b * Real.cos θ)⁻¹ =
      2 * (Real.pi / Real.sqrt (a ^ 2 - b ^ 2)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcont_inv.intervalIntegrable 0 Real.pi) (hcont_inv.intervalIntegrable Real.pi (2 * Real.pi)),
        hsecond, hhalf_int]
    ring
  rw [hfull]
  field_simp [Real.pi_pos.ne', hsqrt_pos.ne']

/-- **Sec. 3.2 (Eqs. 40 & 41 — All Five Special Closed-Form Moments & Analytic `M_0(0,0,0) = 12 π √3`)**:
1. `L(n, 0, 0) = (1/6)^n (2n)! / (n!)²`;
2. `M_1(n, 0, 0) = 2 (1/3)^n (n! / (n+2)!) [1 + ∑_{k=1}^n (1/2)^k ((2k)! / (k!)²) (k + 1)]`;
3. `L(n, 1, 0) = (1/6)^{n+1} ((2n)! / (n!)²) (n + 2)/(n + 1)`;
4. `L(n, 2, 0) = (1/6)^{n+2} ((2n)! / (n!)²) (1 + 2(4n + 5)/((n + 1)(n + 2)))`;
5. `L(n, n, n) = 2 (1/216)^n (2n - 1)! / ((n - 1)! n!)` for all `n ≥ 1`;
6. **Analytic integral (Eq. 41)**: `M_0(0, 0, 0) = 12 π √3`. -/
public theorem trine_closed_forms_eq40_and_eq41 :
    (∀ n : ℕ, trineL n 0 0 = (1 / 6 : ℝ) ^ n * (Nat.factorial (2 * n) : ℝ) / ((Nat.factorial n : ℝ) ^ 2)) ∧
    (∀ n : ℕ, trineM1 n 0 0 =
      2 * (1 / 3 : ℝ) ^ n * ((Nat.factorial n : ℝ) / (Nat.factorial (n + 2) : ℝ)) *
        (1 + ∑ k ∈ Finset.Icc 1 n,
          (1 / 2 : ℝ) ^ k * ((Nat.factorial (2 * k) : ℝ) / ((Nat.factorial k : ℝ) ^ 2)) * ((k : ℝ) + 1))) ∧
    (∀ n : ℕ, trineL n 1 0 =
      (1 / 6 : ℝ) ^ (n + 1) * ((Nat.factorial (2 * n) : ℝ) / ((Nat.factorial n : ℝ) ^ 2)) *
        (((n : ℝ) + 2) / ((n : ℝ) + 1))) ∧
    (∀ n : ℕ, trineL n 2 0 =
      (1 / 6 : ℝ) ^ (n + 2) * ((Nat.factorial (2 * n) : ℝ) / ((Nat.factorial n : ℝ) ^ 2)) *
        (1 + 2 * (4 * (n : ℝ) + 5) / (((n : ℝ) + 1) * ((n : ℝ) + 2)))) ∧
    (∀ n : ℕ, 1 ≤ n → trineL n n n =
      2 * (1 / 216 : ℝ) ^ n * (Nat.factorial (2 * n - 1) : ℝ) /
        ((Nat.factorial (n - 1) : ℝ) * (Nat.factorial n : ℝ))) ∧
    (trineM 0 0 0 0 = 12 * Real.pi * Real.sqrt 3) := by
  have hfac_pos : ∀ k : ℕ, (0 : ℝ) < (Nat.factorial k : ℝ) := fun k =>
    Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hL00 : trineL 0 0 0 = 1 := trine_moments_symmetry_and_recurrences_sec32.2.1.2
  have hM00 : trineM1 0 0 0 = 1 := trine_moments_symmetry_and_recurrences_sec32.2.1.1
  have hLn00 : ∀ n : ℕ, trineL n 0 0 =
      (1 / 6 : ℝ) ^ n * (Nat.factorial (2 * n) : ℝ) / ((Nat.factorial n : ℝ) ^ 2) := by
    intro n
    induction n with
    | zero => simp [hL00]
    | succ n ih =>
      have hrec := trineL_angular_recurrence n 0 0
      simp only [Nat.cast_zero, add_zero, zero_mul] at hrec
      have hfac2 : (Nat.factorial (2 * (n + 1)) : ℝ) = (2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1) * (Nat.factorial (2 * n) : ℝ) := by
        rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
        push_cast; ring
      have hfac1 : (Nat.factorial (n + 1) : ℝ) = ((n : ℝ) + 1) * (Nat.factorial n : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hEq : trineL (n + 1) 0 0 = (2 * (n : ℝ) + 1) / (3 * ((n : ℝ) + 1)) * trineL n 0 0 := by
        have : 3 * ((n : ℝ) + 1) ≠ 0 := by positivity
        field_simp [this]; linarith
      rw [hEq, ih, hfac2, hfac1, pow_succ]
      field_simp [hn1_pos.ne', (hfac_pos n).ne']
      ring
  have hMn00 : ∀ n : ℕ, trineM1 n 0 0 =
      2 * (1 / 3 : ℝ) ^ n * ((Nat.factorial n : ℝ) / (Nat.factorial (n + 2) : ℝ)) *
        (1 + ∑ k ∈ Finset.Icc 1 n,
          (1 / 2 : ℝ) ^ k * ((Nat.factorial (2 * k) : ℝ) / ((Nat.factorial k : ℝ) ^ 2)) * ((k : ℝ) + 1)) := by
    intro n
    induction n with
    | zero => simp [hM00]
    | succ n ih =>
      have hrec := trineM1_radial_recurrence (n + 1) 0 0
      simp only [Nat.cast_zero, add_zero, zero_mul, Nat.add_sub_cancel] at hrec
      have hsum_succ : ∑ k ∈ Finset.Icc 1 (n + 1),
            (1 / 2 : ℝ) ^ k * ((Nat.factorial (2 * k) : ℝ) / ((Nat.factorial k : ℝ) ^ 2)) * ((k : ℝ) + 1) =
          (∑ k ∈ Finset.Icc 1 n,
            (1 / 2 : ℝ) ^ k * ((Nat.factorial (2 * k) : ℝ) / ((Nat.factorial k : ℝ) ^ 2)) * ((k : ℝ) + 1)) +
          (1 / 2 : ℝ) ^ (n + 1) * ((Nat.factorial (2 * (n + 1)) : ℝ) / ((Nat.factorial (n + 1) : ℝ) ^ 2)) *
            (((n + 1 : ℕ) : ℝ) + 1) := by
        have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), add_comm]
      have hfac_n1 : (Nat.factorial (n + 1) : ℝ) = ((n : ℝ) + 1) * (Nat.factorial n : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hfac_n3 : (Nat.factorial (n + 1 + 2) : ℝ) = ((n : ℝ) + 3) * (Nat.factorial (n + 2) : ℝ) := by
        rw [show n + 1 + 2 = (n + 2) + 1 by omega, Nat.factorial_succ]; push_cast; ring
      have hfac_n2 : (Nat.factorial (n + 2) : ℝ) = ((n : ℝ) + 2) * (Nat.factorial (n + 1) : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hEq : trineM1 (n + 1) 0 0 =
          ((n + 1 : ℕ) : ℝ) / (3 * (((n + 1 : ℕ) : ℝ) + 2)) * trineM1 n 0 0 +
          2 / (((n + 1 : ℕ) : ℝ) + 2) * trineL (n + 1) 0 0 := by
        have hd : (((n + 1 : ℕ) : ℝ) + 2) ≠ 0 := by positivity
        field_simp [hd]; linarith
      rw [hEq, ih, hLn00 (n + 1), hsum_succ, hfac_n3, hfac_n2, hfac_n1]
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
      have hn3 : (n : ℝ) + 3 ≠ 0 := by positivity
      have hpow6 : (1 / 6 : ℝ) ^ (n + 1) = (1 / 3 : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ (n + 1) := by
        rw [← mul_pow]; norm_num
      rw [hpow6, pow_succ (1 / 3 : ℝ) n]
      push_cast
      field_simp [hn1, hn2, hn3, (hfac_pos n).ne']
      ring
  have hLn10 : ∀ n : ℕ, trineL n 1 0 =
      (1 / 6 : ℝ) ^ (n + 1) * ((Nat.factorial (2 * n) : ℝ) / ((Nat.factorial n : ℝ) ^ 2)) *
        (((n : ℝ) + 2) / ((n : ℝ) + 1)) := by
    intro n
    have hsum := (trine_moments_symmetry_and_recurrences_sec32.2.2.2.2.2.1 n 0 0).2
    have hsym : trineL n 0 1 = trineL n 1 0 := (trineL_perm n 0 1).2.2.1
    rw [hsym] at hsum
    have h2 : trineL n 1 0 = (trineL n 0 0 - trineL (n + 1) 0 0) / 2 := by linarith
    rw [h2, hLn00 n, hLn00 (n + 1)]
    have hfac2 : (Nat.factorial (2 * (n + 1)) : ℝ) = (2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1) * (Nat.factorial (2 * n) : ℝ) := by
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have hfac1 : (Nat.factorial (n + 1) : ℝ) = ((n : ℝ) + 1) * (Nat.factorial n : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [hfac2, hfac1, pow_succ (1 / 6 : ℝ) n]
    field_simp [hn1, (hfac_pos n).ne']
    ring
  have hLn20 : ∀ n : ℕ, trineL n 2 0 =
      (1 / 6 : ℝ) ^ (n + 2) * ((Nat.factorial (2 * n) : ℝ) / ((Nat.factorial n : ℝ) ^ 2)) *
        (1 + 2 * (4 * (n : ℝ) + 5) / (((n : ℝ) + 1) * ((n : ℝ) + 2))) := by
    intro n
    induction n with
    | zero =>
      have h0 : trineL 0 2 0 = trineL 2 0 0 := (trineL_perm 0 2 0).2.2.2.1
      rw [h0, hLn00 2]; norm_num [Nat.factorial]
    | succ n ih =>
      -- Use angular recurrence at (1, n+1, 0): 3(n+3) L(2, n+1, 0) = (n+4) L(1, n+1, 0) + (n+1) L(2, n, 0) - (1/2)(n+1) L(1, n, 0)
      have hrec := trineL_angular_recurrence 1 (n + 1) 0
      simp only [Nat.cast_one, Nat.cast_zero, add_zero, zero_mul, Nat.add_sub_cancel] at hrec
      have hp1 : trineL (1 + 1) (n + 1) 0 = trineL (n + 1) 2 0 := (trineL_perm 2 (n + 1) 0).2.2.2.1
      have hp2 : trineL 1 (n + 1) 0 = trineL (n + 1) 1 0 := (trineL_perm 1 (n + 1) 0).2.2.2.1
      have hp3 : trineL (1 + 1) n 0 = trineL n 2 0 := (trineL_perm 2 n 0).2.2.2.1
      have hp4 : trineL 1 n 0 = trineL n 1 0 := (trineL_perm 1 n 0).2.2.2.1
      rw [hp1, hp2, hp3, hp4] at hrec
      have hfac2 : (Nat.factorial (2 * (n + 1)) : ℝ) = (2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1) * (Nat.factorial (2 * n) : ℝ) := by
        rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
        push_cast; ring
      have hfac1 : (Nat.factorial (n + 1) : ℝ) = ((n : ℝ) + 1) * (Nat.factorial n : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
      have hn3 : (n : ℝ) + 3 ≠ 0 := by positivity
      have hEq : trineL (n + 1) 2 0 =
          (((((n + 1 : ℕ) : ℝ) + 3) * trineL (n + 1) 1 0 + ((n + 1 : ℕ) : ℝ) * trineL n 2 0 -
            (1 / 2 : ℝ) * ((n + 1 : ℕ) : ℝ) * trineL n 1 0) / (3 * (((n + 1 : ℕ) : ℝ) + 2))) := by
        have hd : 3 * (((n + 1 : ℕ) : ℝ) + 2) ≠ 0 := by positivity
        field_simp [hd]; linarith
      rw [hEq, hLn10 (n + 1), ih, hLn10 n, hfac2, hfac1]
      rw [show (1 / 6 : ℝ) ^ (n + 1 + 2) = (1 / 6 : ℝ) ^ (n + 1) * (1 / 6 : ℝ) ^ 2 by rw [← pow_add],
          show (1 / 6 : ℝ) ^ (n + 1 + 1) = (1 / 6 : ℝ) ^ (n + 1) * (1 / 6 : ℝ) by rw [← pow_succ]]
      push_cast
      field_simp [hn1, hn2, hn3, (hfac_pos n).ne']
      ring
  have hLnnn : ∀ n : ℕ, 1 ≤ n → trineL n n n =
      2 * (1 / 216 : ℝ) ^ n * (Nat.factorial (2 * n - 1) : ℝ) /
        ((Nat.factorial (n - 1) : ℝ) * (Nat.factorial n : ℝ)) := by
    intro n hn
    have hEq36 : trineL n n n = (1 / 36 : ℝ) ^ n * trineL n 0 0 := by
      unfold trineL
      have hintg : ∀ a b : ℝ, IntervalIntegrable (fun θ => trineP 1 θ 0 ^ n) volume a b := fun a b =>
        (by unfold trineP; fun_prop : Continuous _).intervalIntegrable a b
      have hper : Function.Periodic (fun θ => trineP 1 θ 0 ^ n) (2 * Real.pi) := fun θ => by
        dsimp only; rw [trineP_periodic 1 0 θ]
      have hrew : ∀ φ : ℝ, trineP 1 φ 0 ^ n * trineP 1 φ 1 ^ n * trineP 1 φ 2 ^ n =
          (1 / 36 : ℝ) ^ n * trineP 1 (3 * φ) 0 ^ n := fun φ => by
        rw [← mul_pow, ← mul_pow, trineP_cubic_eq32 1 φ]
        have hp3 : trineP 1 (3 * φ) 0 = (1 + Real.cos (3 * φ)) / 3 := by simp [trineP]
        rw [hp3, ← mul_pow]; congr 1; ring
      simp_rw [hrew, intervalIntegral.integral_const_mul,
        periodic_three_mul_integral (fun θ => trineP 1 θ 0 ^ n) hper hintg]
      have htriv : ∀ φ : ℝ, trineP 1 φ 0 ^ n * trineP 1 φ 1 ^ 0 * trineP 1 φ 2 ^ 0 = trineP 1 φ 0 ^ n :=
        fun φ => by simp
      simp_rw [htriv]; ring
    rw [hEq36, hLn00 n]
    cases n with
    | zero => omega
    | succ m =>
      have h2m : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      have hsub1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      have hsub2 : m + 1 - 1 = m := by omega
      rw [hsub1, hsub2, h2m, Nat.factorial_succ (2 * m + 1), Nat.factorial_succ m]
      have hpow : (1 / 36 : ℝ) ^ (m + 1) * (1 / 6 : ℝ) ^ (m + 1) = (1 / 216 : ℝ) ^ (m + 1) := by
        rw [← mul_pow]; norm_num
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      have hfm : (Nat.factorial m : ℝ) ≠ 0 := (hfac_pos m).ne'
      push_cast
      rw [← mul_div_assoc, ← mul_assoc, hpow]
      field_simp [hm1, hfm]
      ring
  have hM0_val : trineM 0 0 0 0 = 12 * Real.pi * Real.sqrt 3 := by
    unfold trineM
    have hinner_eq : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
        r * ((1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi),
          trineP r φ 0 ^ ((0 : ℝ) + 0 - 1) * trineP r φ 1 ^ ((0 : ℝ) + 0 - 1) *
          trineP r φ 2 ^ ((0 : ℝ) + 0 - 1)) =
        108 * r / ((4 - r ^ 2) * Real.sqrt (1 - r ^ 2)) := by
      intro r hr
      set a : ℝ := 1 - (3 / 4 : ℝ) * r ^ 2
      set b : ℝ := (1 / 4 : ℝ) * r ^ 3
      have hb_nn : 0 ≤ b := mul_nonneg (by norm_num) (pow_nonneg hr.1.le 3)
      have hba : b < a := by
        dsimp only [a, b]
        have hr0 : 0 < r := hr.1
        have hr1 : r < 1 := hr.2
        have hfac : (1 - r) * (r ^ 2 + 4 * r + 4) = 4 - 3 * r ^ 2 - r ^ 3 := by ring
        have hpos : 0 < (1 - r) * (r ^ 2 + 4 * r + 4) := mul_pos (by linarith) (by positivity)
        linarith
      have hsq_eq : a ^ 2 - b ^ 2 = (1 - r ^ 2) * (4 - r ^ 2) ^ 2 / 16 := by dsimp only [a, b]; ring
      have hsqrt_eq : Real.sqrt (a ^ 2 - b ^ 2) = (4 - r ^ 2) * Real.sqrt (1 - r ^ 2) / 4 := by
        rw [hsq_eq, Real.sqrt_div (by nlinarith [hr.1, hr.2]),
            Real.sqrt_mul (by nlinarith [hr.1, hr.2]),
            Real.sqrt_sq (by nlinarith [hr.1, hr.2] : (0 : ℝ) ≤ 4 - r ^ 2),
            show Real.sqrt 16 = 4 by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        ring
      have hrew : ∀ φ : ℝ,
          trineP r φ 0 ^ ((0 : ℝ) + 0 - 1) * trineP r φ 1 ^ ((0 : ℝ) + 0 - 1) *
            trineP r φ 2 ^ ((0 : ℝ) + 0 - 1) =
          27 * (a + b * Real.cos (3 * φ))⁻¹ := fun φ => by
        simp only [add_zero, zero_sub, Real.rpow_neg_one]
        rw [← mul_inv, ← mul_inv, trineP_cubic_eq32 r φ]
        have hden_ne : a + b * Real.cos (3 * φ) ≠ 0 := by
          have hc := Real.neg_one_le_cos (3 * φ); nlinarith
        dsimp only [a, b] at hden_ne ⊢
        field_simp [hden_ne]
      have hden_pos : ∀ θ : ℝ, 0 < a + b * Real.cos θ := fun θ => by
        have hc := Real.neg_one_le_cos θ; nlinarith
      have hcont : Continuous (fun θ : ℝ => (a + b * Real.cos θ)⁻¹) :=
        Continuous.inv₀ (by fun_prop) fun θ => (hden_pos θ).ne'
      have hper : Function.Periodic (fun θ : ℝ => (a + b * Real.cos θ)⁻¹) (2 * Real.pi) := fun θ => by
        simp [Real.cos_add_two_pi]
      simp_rw [hrew, intervalIntegral.integral_const_mul,
        periodic_three_mul_integral _ hper (fun u v => hcont.intervalIntegrable u v)]
      have hint_val := inv_a_add_b_cos_integral hb_nn hba
      have hcomb : (1 / (2 * Real.pi)) * (27 * ∫ θ in (0 : ℝ)..(2 * Real.pi), (a + b * Real.cos θ)⁻¹) =
          27 * ((1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), (a + b * Real.cos θ)⁻¹) := by ring
      rw [hcomb, hint_val, hsqrt_eq]
      have h4r : 0 < 4 - r ^ 2 := by nlinarith [hr.1, hr.2]
      have h1r : 0 < Real.sqrt (1 - r ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hr.1, hr.2])
      field_simp [h4r.ne', h1r.ne']
      ring
    have hae : Set.EqOn (fun r => r * ((1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi),
          trineP r φ 0 ^ ((0 : ℝ) + 0 - 1) * trineP r φ 1 ^ ((0 : ℝ) + 0 - 1) *
          trineP r φ 2 ^ ((0 : ℝ) + 0 - 1)))
        (fun r => 108 * r / ((4 - r ^ 2) * Real.sqrt (1 - r ^ 2))) (Set.Ioo 0 1) := hinner_eq
    have hcongr : ∫ r in (0 : ℝ)..1,
          r * ((1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi),
            trineP r φ 0 ^ ((0 : ℝ) + 0 - 1) * trineP r φ 1 ^ ((0 : ℝ) + 0 - 1) *
            trineP r φ 2 ^ ((0 : ℝ) + 0 - 1)) =
        ∫ r in (0 : ℝ)..1, 108 * r / ((4 - r ^ 2) * Real.sqrt (1 - r ^ 2)) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hsub : ∀ᵐ r ∂volume, r ∈ Set.uIoc (0 : ℝ) 1 → r ∈ Set.Ioo (0 : ℝ) 1 := by
        have hne1 : ∀ᵐ r ∂volume, r ≠ (1 : ℝ) := by
          rw [ae_iff]; simp
        filter_upwards [hne1] with r hr1 hmem
        rw [Set.uIoc_of_le zero_le_one] at hmem
        exact ⟨hmem.1, lt_of_le_of_ne hmem.2 hr1⟩
      filter_upwards [hsub] with r hr hmem
      exact hae (hr hmem)
    simp only [Nat.cast_zero]
    rw [hcongr]
    let F : ℝ → ℝ := fun r => -(108 / Real.sqrt 3) * Real.arctan (Real.sqrt (1 - r ^ 2) / Real.sqrt 3)
    have hcontF : ContinuousOn F (Set.Icc 0 1) := by
      unfold F
      exact (Continuous.continuousOn (by fun_prop))
    have hderivF : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt F (108 * r / ((4 - r ^ 2) * Real.sqrt (1 - r ^ 2))) r := by
      intro r hr
      have h1r_pos : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
      have hs1r_pos : 0 < Real.sqrt (1 - r ^ 2) := Real.sqrt_pos.mpr h1r_pos
      have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      have h4r_pos : 0 < 4 - r ^ 2 := by nlinarith [hr.1, hr.2]
      have hd_poly : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-2 * r) r := by
        have h := (hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_pow 2 r)
        have h' : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (0 - (2 : ℕ) * r ^ (2 - 1)) r := h
        convert h' using 1; ring
      have hd_sq : HasDerivAt (fun t : ℝ => Real.sqrt (1 - t ^ 2))
          ((-2 * r) / (2 * Real.sqrt (1 - r ^ 2))) r := by
        have h := HasDerivAt.rpow_const (p := (1 / 2 : ℝ)) hd_poly (Or.inl h1r_pos.ne')
        have heq_fn : (fun t : ℝ => (1 - t ^ 2) ^ (1 / 2 : ℝ)) = (fun t : ℝ => Real.sqrt (1 - t ^ 2)) := by
          ext t; exact (Real.sqrt_eq_rpow _).symm
        rw [heq_fn] at h
        convert h using 1
        rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg h1r_pos.le,
            ← Real.sqrt_eq_rpow]
        field_simp [hs1r_pos.ne']
      have hd_arg : HasDerivAt (fun t : ℝ => Real.sqrt (1 - t ^ 2) / Real.sqrt 3)
          (((-2 * r) / (2 * Real.sqrt (1 - r ^ 2))) / Real.sqrt 3) r :=
        hd_sq.div_const (Real.sqrt 3)
      have hd_at : HasDerivAt (fun t : ℝ => Real.arctan (Real.sqrt (1 - t ^ 2) / Real.sqrt 3))
          ((1 / (1 + (Real.sqrt (1 - r ^ 2) / Real.sqrt 3) ^ 2)) *
            (((-2 * r) / (2 * Real.sqrt (1 - r ^ 2))) / Real.sqrt 3)) r := by
        have h := (Real.hasDerivAt_arctan (Real.sqrt (1 - r ^ 2) / Real.sqrt 3)).comp r hd_arg
        simpa [Function.comp_def] using h
      have hdF := hd_at.const_mul (-(108 / Real.sqrt 3))
      convert hdF using 1
      have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hsq1r : Real.sqrt (1 - r ^ 2) ^ 2 = 1 - r ^ 2 := Real.sq_sqrt h1r_pos.le
      have h1_arg : 1 + (Real.sqrt (1 - r ^ 2) / Real.sqrt 3) ^ 2 = (4 - r ^ 2) / 3 := by
        rw [div_pow, hsq3, hsq1r]; ring
      rw [h1_arg]
      field_simp [hs3_pos.ne', hs1r_pos.ne', h4r_pos.ne']
      rw [hsq3]
    have hnonneg : ∀ r ∈ Set.Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1),
        0 ≤ 108 * r / ((4 - r ^ 2) * Real.sqrt (1 - r ^ 2)) := by
      intro r hr
      simp only [min_eq_left zero_le_one, max_eq_right zero_le_one] at hr
      have h4r : 0 < 4 - r ^ 2 := by nlinarith [hr.1, hr.2]
      have h1r : 0 < Real.sqrt (1 - r ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hr.1, hr.2])
      exact div_nonneg (mul_nonneg (by norm_num) hr.1.le) (mul_nonneg h4r.le h1r.le)
    have hintF : IntervalIntegrable (fun r => 108 * r / ((4 - r ^ 2) * Real.sqrt (1 - r ^ 2))) volume 0 1 := by
      refine intervalIntegral.intervalIntegrable_deriv_of_nonneg (g := F) ?_ ?_ hnonneg
      · rwa [Set.uIcc_of_le zero_le_one]
      · simpa [min_eq_left zero_le_one, max_eq_right zero_le_one] using hderivF
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcontF hderivF hintF
    rw [hftc]
    have hF1 : F 1 = 0 := by simp [F]
    have hF0 : F 0 = -(6 * Real.pi * Real.sqrt 3) := by
      dsimp only [F]
      rw [show (1 : ℝ) - 0 ^ 2 = 1 by norm_num, Real.sqrt_one, one_div, Real.arctan_inv_sqrt_three]
      have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      field_simp [hs3_pos.ne']
      nlinarith [hsq3]
    rw [hF1, hF0]
    ring
  exact ⟨hLn00, hMn00, hLn10, hLn20, hLnnn, hM0_val⟩

/-! ### Part 5: Automatic Physicality of the Trine Mean Estimator & Large-`N` Asymptotic (Eq. 43) -/

private lemma trine_weight_continuous (e0 e1 e2 : ℝ) (h0 : 0 ≤ e0) (h1 : 0 ≤ e1) (h2 : 0 ≤ e2) :
    Continuous fun p : ℝ × ℝ =>
      trineP p.1 p.2 0 ^ e0 * trineP p.1 p.2 1 ^ e1 * trineP p.1 p.2 2 ^ e2 := by
  have hp : ∀ k : Fin 3, Continuous fun p : ℝ × ℝ => trineP p.1 p.2 k := fun k => by
    unfold trineP; fun_prop
  exact (((hp 0).rpow_const fun _ => Or.inr h0).mul ((hp 1).rpow_const fun _ => Or.inr h1)).mul
    ((hp 2).rpow_const fun _ => Or.inr h2)

private lemma trineP_sum_sq (r φ : ℝ) :
    trineP r φ 0 ^ 2 + trineP r φ 1 ^ 2 + trineP r φ 2 ^ 2 = (1 / 3 : ℝ) * (1 + r ^ 2 / 2) := by
  have h1 : Real.cos (φ - 2 * Real.pi / 3) = -(1 / 2) * Real.cos φ + (Real.sqrt 3 / 2) * Real.sin φ := by
    rw [Real.cos_sub, cos_two_pi_div_three, sin_two_pi_div_three]; ring
  have h2 : Real.cos (φ - 4 * Real.pi / 3) = -(1 / 2) * Real.cos φ - (Real.sqrt 3 / 2) * Real.sin φ := by
    rw [Real.cos_sub, cos_four_pi_div_three, sin_four_pi_div_three]; ring
  have hp0 : trineP r φ 0 = (1 + r * Real.cos φ) / 3 := by simp [trineP]
  have hp1 : trineP r φ 1 = (1 + r * Real.cos (φ - 2 * Real.pi / 3)) / 3 := by simp [trineP]
  have hp2 : trineP r φ 2 = (1 + r * Real.cos (φ - 4 * Real.pi / 3)) / 3 := by
    simp only [trineP, Fin.val_two, Nat.cast_ofNat]
    rw [show φ - 2 * Real.pi * 2 / 3 = φ - 4 * Real.pi / 3 by ring]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpyth : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
  rw [hp0, hp1, hp2, h1, h2]
  linear_combination (1 / 18 : ℝ) * r ^ 2 * Real.sin φ ^ 2 * hsq3 + (1 / 6 : ℝ) * r ^ 2 * hpyth

private lemma trine_integral_pos_of_nonneg {f : ℝ → ℝ → ℝ}
    (hf_cont : Continuous (Function.uncurry f))
    (hf_nn : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), 0 ≤ f r φ)
    {r1 r2 φ1 φ2 c : ℝ} (hr0 : 0 < r1) (hr12 : r1 < r2) (hr2 : r2 ≤ 1)
    (hφ0 : 0 ≤ φ1) (hφ12 : φ1 < φ2) (hφ2 : φ2 ≤ 2 * Real.pi) (hc : 0 < c)
    (hlow : ∀ r ∈ Set.Icc r1 r2, ∀ φ ∈ Set.Icc φ1 φ2, c ≤ f r φ) :
    2 * r1 * (r2 - r1) * ((φ2 - φ1) / (2 * Real.pi)) * c ≤
      2 * ∫ r in (0 : ℝ)..1, r * ((1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi), f r φ) := by
  have hint_φ : ∀ r a b : ℝ, IntervalIntegrable (fun φ => f r φ) volume a b := fun r a b =>
    (hf_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b
  have hcont_g : Continuous fun r => r * ((1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi), f r φ) := by
    refine continuous_id.mul (continuous_const.mul ?_)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf_cont 0 (2 * Real.pi)
  have hg_nn : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      0 ≤ r * ((1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi), f r φ) := fun r hr =>
    mul_nonneg hr.1 (mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg (by positivity) fun φ hφ => hf_nn r hr φ hφ))
  have hg_low : ∀ r ∈ Set.Icc r1 r2,
      r1 * ((φ2 - φ1) / (2 * Real.pi)) * c ≤
        r * ((1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi), f r φ) := by
    intro r hr
    have hr_mem : r ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hsplit1 : ∫ φ in (0 : ℝ)..(2 * Real.pi), f r φ =
        (∫ φ in (0 : ℝ)..φ1, f r φ) + (∫ φ in φ1..φ2, f r φ) + (∫ φ in φ2..(2 * Real.pi), f r φ) := by
      rw [intervalIntegral.integral_add_adjacent_intervals (hint_φ r 0 φ1) (hint_φ r φ1 φ2),
          intervalIntegral.integral_add_adjacent_intervals (hint_φ r 0 φ2) (hint_φ r φ2 (2 * Real.pi))]
    have hseg1 : 0 ≤ ∫ φ in (0 : ℝ)..φ1, f r φ :=
      intervalIntegral.integral_nonneg hφ0 fun φ hφ =>
        hf_nn r hr_mem φ ⟨hφ.1, by linarith [hφ.2]⟩
    have hseg3 : 0 ≤ ∫ φ in φ2..(2 * Real.pi), f r φ :=
      intervalIntegral.integral_nonneg hφ2 fun φ hφ =>
        hf_nn r hr_mem φ ⟨by linarith [hφ.1], hφ.2⟩
    have hseg2 : (φ2 - φ1) * c ≤ ∫ φ in φ1..φ2, f r φ := by
      have hconst : ∫ _φ in φ1..φ2, c = (φ2 - φ1) * c := by
        simp only [intervalIntegral.integral_const, smul_eq_mul]
      rw [← hconst]
      exact intervalIntegral.integral_mono_on hφ12.le intervalIntegrable_const (hint_φ r φ1 φ2)
        fun φ hφ => hlow r hr φ hφ
    have htot : (φ2 - φ1) * c ≤ ∫ φ in (0 : ℝ)..(2 * Real.pi), f r φ := by linarith
    have hpi : 0 < 1 / (2 * Real.pi) := by positivity
    calc r1 * ((φ2 - φ1) / (2 * Real.pi)) * c
        = r1 * ((1 / (2 * Real.pi)) * ((φ2 - φ1) * c)) := by ring
      _ ≤ r * ((1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi), f r φ) :=
          mul_le_mul hr.1 (mul_le_mul_of_nonneg_left htot hpi.le)
            (mul_nonneg hpi.le (mul_nonneg (by linarith) hc.le)) (by linarith [hr.1])
  have hsplit_r : ∫ r in (0 : ℝ)..1, r * ((1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi), f r φ) =
      (∫ r in (0 : ℝ)..r1, r * ((1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi), f r φ)) +
      (∫ r in r1..r2, r * ((1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi), f r φ)) +
      (∫ r in r2..1, r * ((1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi), f r φ)) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hcont_g.intervalIntegrable 0 r1)
          (hcont_g.intervalIntegrable r1 r2),
        intervalIntegral.integral_add_adjacent_intervals (hcont_g.intervalIntegrable 0 r2)
          (hcont_g.intervalIntegrable r2 1)]
  have hr_seg1 : 0 ≤ ∫ r in (0 : ℝ)..r1, r * ((1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi), f r φ) :=
    intervalIntegral.integral_nonneg hr0.le fun r hr => hg_nn r ⟨hr.1, by linarith [hr.2]⟩
  have hr_seg3 : 0 ≤ ∫ r in r2..1, r * ((1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi), f r φ) :=
    intervalIntegral.integral_nonneg hr2 fun r hr => hg_nn r ⟨by linarith [hr.1], hr.2⟩
  have hr_seg2 : (r2 - r1) * (r1 * ((φ2 - φ1) / (2 * Real.pi)) * c) ≤
      ∫ r in r1..r2, r * ((1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi), f r φ) := by
    have hconst : ∫ _r in r1..r2, (r1 * ((φ2 - φ1) / (2 * Real.pi)) * c) =
        (r2 - r1) * (r1 * ((φ2 - φ1) / (2 * Real.pi)) * c) := by
      simp only [intervalIntegral.integral_const, smul_eq_mul]
    rw [← hconst]
    exact intervalIntegral.integral_mono_on hr12.le intervalIntegrable_const
      (hcont_g.intervalIntegrable r1 r2) hg_low
  linarith

/-- **Sec. 3.2 (Eqs. 7, 11, 26–28 — Automatic Physicality of the Trine Mean Estimator)**:
Whenever the weight exponents `e_k = n_k + β - 1` are nonnegative (in particular for EVERY `β ≥ 1`
and all counts `(n1, n2, n3)`, and for EVERY `β ≥ 0` whenever `n1, n2, n3 ≥ 1`):
1. `0 < trineM β n1 n2 n3`;
2. The trine mean estimator probabilities
   `p̂_k = M_β(n + e_k) / M_β(n)` satisfy `0 < p̂_k`, `∑_k p̂_k = 1`, and `∑_k p̂_k² ≤ 1/2`;
3. For every orientation `φ0 : ℝ`, `ρ̂_{ME}^{(β)} = ∑_k p̂_k Λ_k` is a physical qubit density
   matrix (`PosSemidef` and `trace = 1`). -/
public theorem trine_mean_estimator_physical_sec32 {β : ℝ} {n1 n2 n3 : ℕ}
    (h0 : 0 ≤ (n1 : ℝ) + β - 1) (h1 : 0 ≤ (n2 : ℝ) + β - 1) (h2 : 0 ≤ (n3 : ℝ) + β - 1) :
    let M := trineM β n1 n2 n3
    let pHat : Fin 3 → ℝ :=
      ![trineM β (n1 + 1) n2 n3 / M, trineM β n1 (n2 + 1) n3 / M, trineM β n1 n2 (n3 + 1) / M]
    0 < M ∧
    (∀ k : Fin 3, 0 < pHat k) ∧
    (∑ k : Fin 3, pHat k = 1) ∧
    (∑ k : Fin 3, pHat k ^ 2 ≤ 1 / 2) ∧
    (∀ φ0 : ℝ, (∑ k : Fin 3, (pHat k : ℂ) • trineDual φ0 k).PosSemidef ∧
      (∑ k : Fin 3, (pHat k : ℂ) • trineDual φ0 k).trace = 1) := by
  intro M pHat
  have hpos_gen : ∀ (a b c : ℕ), 0 ≤ (a : ℝ) + β - 1 → 0 ≤ (b : ℝ) + β - 1 → 0 ≤ (c : ℝ) + β - 1 →
      0 < trineM β a b c := by
    intro a b c ha hb hc
    unfold trineM
    let f : ℝ → ℝ → ℝ := fun r φ =>
      trineP r φ 0 ^ ((a : ℝ) + β - 1) * trineP r φ 1 ^ ((b : ℝ) + β - 1) * trineP r φ 2 ^ ((c : ℝ) + β - 1)
    have hcont : Continuous (Function.uncurry f) := trine_weight_continuous _ _ _ ha hb hc
    have hnn : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), 0 ≤ f r φ := fun r hr φ _ =>
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (trineP_nonneg hr.1 hr.2 0) _)
        (Real.rpow_nonneg (trineP_nonneg hr.1 hr.2 1) _))
        (Real.rpow_nonneg (trineP_nonneg hr.1 hr.2 2) _)
    set c0 : ℝ := (1 / 6 : ℝ) ^ ((a : ℝ) + β - 1) * (1 / 6 : ℝ) ^ ((b : ℝ) + β - 1) * (1 / 6 : ℝ) ^ ((c : ℝ) + β - 1)
    have hc0 : 0 < c0 := by dsimp only [c0]; positivity
    have hlow : ∀ r ∈ Set.Icc (1 / 4 : ℝ) (1 / 2 : ℝ), ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), c0 ≤ f r φ := by
      intro r hr φ _
      have hp_ge : ∀ k : Fin 3, (1 / 6 : ℝ) ≤ trineP r φ k := fun k => by
        unfold trineP
        have hcos := Real.neg_one_le_cos (φ - 2 * Real.pi * (k : ℕ) / 3)
        nlinarith [hr.1, hr.2]
      exact mul_le_mul
        (mul_le_mul (Real.rpow_le_rpow (by norm_num) (hp_ge 0) ha)
          (Real.rpow_le_rpow (by norm_num) (hp_ge 1) hb) (by positivity)
          (Real.rpow_nonneg (by linarith [hp_ge 0]) _))
        (Real.rpow_le_rpow (by norm_num) (hp_ge 2) hc) (by positivity)
        (mul_nonneg (Real.rpow_nonneg (by linarith [hp_ge 0]) _)
          (Real.rpow_nonneg (by linarith [hp_ge 1]) _))
    have hbd := trine_integral_pos_of_nonneg hcont hnn (r1 := 1 / 4) (r2 := 1 / 2)
      (φ1 := 0) (φ2 := 2 * Real.pi) (c := c0) (by norm_num) (by norm_num) (by norm_num)
      le_rfl (by positivity) le_rfl hc0 hlow
    have hpos_lhs : 0 < 2 * (1 / 4 : ℝ) * (1 / 2 - 1 / 4) * ((2 * Real.pi - 0) / (2 * Real.pi)) * c0 := by
      rw [sub_zero, div_self (by positivity : (2 * Real.pi : ℝ) ≠ 0)]; positivity
    exact lt_of_lt_of_le hpos_lhs hbd
  have hM_pos : 0 < M := hpos_gen n1 n2 n3 h0 h1 h2
  have hM0_pos : 0 < trineM β (n1 + 1) n2 n3 := hpos_gen (n1 + 1) n2 n3 (by push_cast; linarith) h1 h2
  have hM1_pos : 0 < trineM β n1 (n2 + 1) n3 := hpos_gen n1 (n2 + 1) n3 h0 (by push_cast; linarith) h2
  have hM2_pos : 0 < trineM β n1 n2 (n3 + 1) := hpos_gen n1 n2 (n3 + 1) h0 h1 (by push_cast; linarith)
  have hpHat_pos : ∀ k : Fin 3, 0 < pHat k := fun k => by
    fin_cases k
    · exact div_pos hM0_pos hM_pos
    · exact div_pos hM1_pos hM_pos
    · exact div_pos hM2_pos hM_pos
  -- Common weight W(r, φ) = p0^{n1+β-1} p1^{n2+β-1} p2^{n3+β-1}
  let W : ℝ → ℝ → ℝ := fun r φ =>
    trineP r φ 0 ^ ((n1 : ℝ) + β - 1) * trineP r φ 1 ^ ((n2 : ℝ) + β - 1) * trineP r φ 2 ^ ((n3 : ℝ) + β - 1)
  have hW_cont : Continuous (Function.uncurry W) := trine_weight_continuous _ _ _ h0 h1 h2
  have hW_nn : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ φ : ℝ, 0 ≤ W r φ := fun r hr φ =>
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (trineP_nonneg hr.1 hr.2 0) _)
      (Real.rpow_nonneg (trineP_nonneg hr.1 hr.2 1) _))
      (Real.rpow_nonneg (trineP_nonneg hr.1 hr.2 2) _)
  -- Helper linear functional I(g) = 2 ∫_0^1 r dr (1/2π) ∫_0^{2π} dφ W(r,φ) * g(r,φ)
  let I : (ℝ → ℝ → ℝ) → ℝ := fun g =>
    2 * ∫ r in (0 : ℝ)..1, r * ((1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi), W r φ * g r φ)
  have hI_add : ∀ g1 g2 : ℝ → ℝ → ℝ, Continuous (Function.uncurry g1) → Continuous (Function.uncurry g2) →
      I (fun r φ => g1 r φ + g2 r φ) = I g1 + I g2 := by
    intro g1 g2 hg1 hg2
    have hWg1 : Continuous (Function.uncurry fun r φ => W r φ * g1 r φ) := hW_cont.mul hg1
    have hWg2 : Continuous (Function.uncurry fun r φ => W r φ * g2 r φ) := hW_cont.mul hg2
    have hφ1 : ∀ r : ℝ, IntervalIntegrable (fun φ => W r φ * g1 r φ) volume 0 (2 * Real.pi) := fun r =>
      (hWg1.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 (2 * Real.pi)
    have hφ2 : ∀ r : ℝ, IntervalIntegrable (fun φ => W r φ * g2 r φ) volume 0 (2 * Real.pi) := fun r =>
      (hWg2.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 (2 * Real.pi)
    have hr1 : IntervalIntegrable (fun r => r * ((1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi), W r φ * g1 r φ))
        volume 0 1 :=
      (continuous_id.mul (continuous_const.mul
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hWg1 0 (2 * Real.pi)))).intervalIntegrable 0 1
    have hr2 : IntervalIntegrable (fun r => r * ((1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi), W r φ * g2 r φ))
        volume 0 1 :=
      (continuous_id.mul (continuous_const.mul
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hWg2 0 (2 * Real.pi)))).intervalIntegrable 0 1
    dsimp only [I]
    have hstep : ∀ r : ℝ,
        r * ((1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi), W r φ * (g1 r φ + g2 r φ)) =
        r * ((1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi), W r φ * g1 r φ) +
        r * ((1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi), W r φ * g2 r φ) := fun r => by
      have hmul : (fun φ => W r φ * (g1 r φ + g2 r φ)) = fun φ => W r φ * g1 r φ + W r φ * g2 r φ := by
        ext φ; ring
      rw [hmul, intervalIntegral.integral_add (hφ1 r) (hφ2 r)]; ring
    simp_rw [hstep, intervalIntegral.integral_add hr1 hr2, mul_add]
  have hI_const_mul : ∀ (c : ℝ) (g : ℝ → ℝ → ℝ), I (fun r φ => c * g r φ) = c * I g := by
    intro c g
    dsimp only [I]
    have h1 : ∀ r : ℝ,
        r * ((1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi), W r φ * (c * g r φ)) =
        c * (r * ((1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi), W r φ * g r φ)) := fun r => by
      have h2 : (fun φ => W r φ * (c * g r φ)) = fun φ => c * (W r φ * g r φ) := by ext φ; ring
      rw [h2, intervalIntegral.integral_const_mul]; ring
    simp_rw [h1, intervalIntegral.integral_const_mul]; ring
  have hI_mono : ∀ g1 g2 : ℝ → ℝ → ℝ, Continuous (Function.uncurry g1) → Continuous (Function.uncurry g2) →
      (∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), g1 r φ ≤ g2 r φ) →
      I g1 ≤ I g2 := by
    intro g1 g2 hg1 hg2 hle
    have hWg1 : Continuous (Function.uncurry fun r φ => W r φ * g1 r φ) := hW_cont.mul hg1
    have hWg2 : Continuous (Function.uncurry fun r φ => W r φ * g2 r φ) := hW_cont.mul hg2
    have hφ1 : ∀ r : ℝ, IntervalIntegrable (fun φ => W r φ * g1 r φ) volume 0 (2 * Real.pi) := fun r =>
      (hWg1.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 (2 * Real.pi)
    have hφ2 : ∀ r : ℝ, IntervalIntegrable (fun φ => W r φ * g2 r φ) volume 0 (2 * Real.pi) := fun r =>
      (hWg2.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 (2 * Real.pi)
    have hr1 : IntervalIntegrable (fun r => r * ((1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi), W r φ * g1 r φ))
        volume 0 1 :=
      (continuous_id.mul (continuous_const.mul
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hWg1 0 (2 * Real.pi)))).intervalIntegrable 0 1
    have hr2 : IntervalIntegrable (fun r => r * ((1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi), W r φ * g2 r φ))
        volume 0 1 :=
      (continuous_id.mul (continuous_const.mul
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hWg2 0 (2 * Real.pi)))).intervalIntegrable 0 1
    dsimp only [I]
    refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on zero_le_one hr1 hr2 fun r hr => ?_) (by norm_num)
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) hr.1
    exact intervalIntegral.integral_mono_on (by positivity) (hφ1 r) (hφ2 r) fun φ hφ =>
      mul_le_mul_of_nonneg_left (hle r hr φ hφ) (hW_nn r hr φ)
  have hI_one : I (fun _ _ => 1) = M := by simp [I, M, trineM, W]
  have hI_zero : I (fun _ _ => 0) = 0 := by simp [I]
  have hI_pk : ∀ k : Fin 3, I (fun r φ => trineP r φ k) = pHat k * M := by
    intro k
    have hrpow_succ : ∀ {x e : ℝ}, 0 ≤ x → 0 ≤ e → x ^ (e + 1) = x ^ e * x := fun {x e} hx he => by
      by_cases hx0 : x = 0
      · subst hx0
        rw [Real.zero_rpow (by linarith), mul_zero]
      · rw [Real.rpow_add (lt_of_le_of_ne hx (Ne.symm hx0)), Real.rpow_one]
    fin_cases k
    · change I (fun r φ => trineP r φ 0) = trineM β (n1 + 1) n2 n3 / M * M
      rw [div_mul_cancel₀ _ hM_pos.ne']
      dsimp only [I, trineM, W]
      congr 1; refine intervalIntegral.integral_congr fun r hr => ?_
      rw [Set.uIcc_of_le zero_le_one] at hr
      congr 2; refine intervalIntegral.integral_congr fun φ _ => ?_
      have he : ((n1 + 1 : ℕ) : ℝ) + β - 1 = ((n1 : ℝ) + β - 1) + 1 := by push_cast; ring
      rw [he, hrpow_succ (trineP_nonneg hr.1 hr.2 0) h0]; ring
    · change I (fun r φ => trineP r φ 1) = trineM β n1 (n2 + 1) n3 / M * M
      rw [div_mul_cancel₀ _ hM_pos.ne']
      dsimp only [I, trineM, W]
      congr 1; refine intervalIntegral.integral_congr fun r hr => ?_
      rw [Set.uIcc_of_le zero_le_one] at hr
      congr 2; refine intervalIntegral.integral_congr fun φ _ => ?_
      have he : ((n2 + 1 : ℕ) : ℝ) + β - 1 = ((n2 : ℝ) + β - 1) + 1 := by push_cast; ring
      rw [he, hrpow_succ (trineP_nonneg hr.1 hr.2 1) h1]; ring
    · change I (fun r φ => trineP r φ 2) = trineM β n1 n2 (n3 + 1) / M * M
      rw [div_mul_cancel₀ _ hM_pos.ne']
      dsimp only [I, trineM, W]
      congr 1; refine intervalIntegral.integral_congr fun r hr => ?_
      rw [Set.uIcc_of_le zero_le_one] at hr
      congr 2; refine intervalIntegral.integral_congr fun φ _ => ?_
      have he : ((n3 + 1 : ℕ) : ℝ) + β - 1 = ((n3 : ℝ) + β - 1) + 1 := by push_cast; ring
      rw [he, hrpow_succ (trineP_nonneg hr.1 hr.2 2) h2]; ring
  have hcont_p : ∀ k : Fin 3, Continuous (Function.uncurry fun r φ => trineP r φ k) := fun k => by
    change Continuous fun p : ℝ × ℝ => trineP p.1 p.2 k; unfold trineP; fun_prop
  have hsum_pHat : ∑ k : Fin 3, pHat k = 1 := by
    have hcont_01 : Continuous (Function.uncurry fun r φ => trineP r φ 0 + trineP r φ 1) :=
      (hcont_p 0).add (hcont_p 1)
    have hsum_I : I (fun r φ => trineP r φ 0) + I (fun r φ => trineP r φ 1) + I (fun r φ => trineP r φ 2) = M := by
      rw [← hI_add _ _ (hcont_p 0) (hcont_p 1),
          ← hI_add _ _ hcont_01 (hcont_p 2)]
      have heq : (fun r φ => trineP r φ 0 + trineP r φ 1 + trineP r φ 2) = fun _ _ => 1 := by
        ext r φ; exact trineP_sum r φ
      rw [heq, hI_one]
    rw [hI_pk 0, hI_pk 1, hI_pk 2] at hsum_I
    simp only [Fin.sum_univ_three]
    have : (pHat 0 + pHat 1 + pHat 2) * M = 1 * M := by linarith
    exact mul_right_cancel₀ hM_pos.ne' this
  have hcont_p_sq : ∀ k : Fin 3, Continuous (Function.uncurry fun r φ => trineP r φ k ^ 2) := fun k =>
    (hcont_p k).pow 2
  have hjensen : ∀ k : Fin 3, pHat k ^ 2 * M ≤ I (fun r φ => trineP r φ k ^ 2) := by
    intro k
    set t := pHat k
    have hcont_sq : Continuous (Function.uncurry fun r φ => (trineP r φ k - t) ^ 2) :=
      ((hcont_p k).sub continuous_const).pow 2
    have hcont_lin : Continuous (Function.uncurry fun r φ => (-2 * t) * trineP r φ k) :=
      continuous_const.mul (hcont_p k)
    have hcont_aff : Continuous (Function.uncurry fun r φ => (-2 * t) * trineP r φ k + t ^ 2 * (1 : ℝ)) :=
      hcont_lin.add continuous_const
    have hnn : 0 ≤ I (fun r φ => (trineP r φ k - t) ^ 2) := by
      rw [← hI_zero]
      exact hI_mono _ _ continuous_const hcont_sq fun r _ φ _ => sq_nonneg _
    have hexp : (fun r φ => (trineP r φ k - t) ^ 2) =
        fun r φ => trineP r φ k ^ 2 + ((-2 * t) * trineP r φ k + t ^ 2 * (1 : ℝ)) := by
      ext r φ; ring
    rw [hexp, hI_add _ _ (hcont_p_sq k) hcont_aff,
        hI_add _ _ hcont_lin continuous_const,
        hI_const_mul (-2 * t), hI_const_mul (t ^ 2), hI_pk k, hI_one] at hnn
    dsimp only [t] at hnn ⊢
    linarith
  have hsq_pHat : ∑ k : Fin 3, pHat k ^ 2 ≤ 1 / 2 := by
    have hcont_sq01 : Continuous (Function.uncurry fun r φ => trineP r φ 0 ^ 2 + trineP r φ 1 ^ 2) :=
      (hcont_p_sq 0).add (hcont_p_sq 1)
    have hcont_sq012 : Continuous (Function.uncurry fun r φ =>
        trineP r φ 0 ^ 2 + trineP r φ 1 ^ 2 + trineP r φ 2 ^ 2) :=
      hcont_sq01.add (hcont_p_sq 2)
    have hsum_sq_I : I (fun r φ => trineP r φ 0 ^ 2) + I (fun r φ => trineP r φ 1 ^ 2) +
        I (fun r φ => trineP r φ 2 ^ 2) ≤ (1 / 2 : ℝ) * M := by
      rw [← hI_add _ _ (hcont_p_sq 0) (hcont_p_sq 1),
          ← hI_add _ _ hcont_sq01 (hcont_p_sq 2),
          ← hI_one, ← hI_const_mul (1 / 2 : ℝ)]
      refine hI_mono _ _ hcont_sq012 continuous_const fun r hr φ _ => ?_
      rw [trineP_sum_sq r φ]; nlinarith [hr.1, hr.2]
    have h1 := hjensen 0
    have h2 := hjensen 1
    have h3 := hjensen 2
    simp only [Fin.sum_univ_three]
    have hmul : (pHat 0 ^ 2 + pHat 1 ^ 2 + pHat 2 ^ 2) * M ≤ (1 / 2 : ℝ) * M := by linarith
    exact le_of_mul_le_mul_right hmul hM_pos
  have hphys_op : ∀ φ0 : ℝ, (∑ k : Fin 3, (pHat k : ℂ) • trineDual φ0 k).PosSemidef ∧
      (∑ k : Fin 3, (pHat k : ℂ) • trineDual φ0 k).trace = 1 := by
    intro φ0
    refine ⟨((trine_frame_physicality_and_hs_sec31 φ0).2.2.2.2.2.1 pHat hsum_pHat).1.mpr hsq_pHat, ?_⟩
    rw [Matrix.trace_sum]
    have htr_dual : ∀ k : Fin 3, (trineDual φ0 k).trace = 1 := fun k => by
      unfold trineDual
      rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
          (trine_frame_physicality_and_hs_sec31 φ0).1 k |>.2.1, Matrix.trace_one, Fintype.card_fin]
      simp only [smul_eq_mul, Nat.cast_ofNat]
      push_cast; ring
    simp_rw [Matrix.trace_smul, smul_eq_mul, htr_dual, mul_one]
    exact_mod_cast hsum_pHat
  exact ⟨hM_pos, hpHat_pos, hsum_pHat, hsq_pHat, hphys_op⟩

private lemma gamma_ratio_gautschi {x s : ℝ} (hx : 1 < x) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (x - 1) ^ s ≤ Real.Gamma (x + s) / Real.Gamma x ∧
    Real.Gamma (x + s) / Real.Gamma x ≤ x ^ s := by
  have hx_pos : 0 < x := by linarith
  have hxs_pos : 0 < x + s := by linarith
  have hxm1_pos : 0 < x - 1 := by linarith
  have hxsm1_pos : 0 < x + s - 1 := by linarith
  have hGx : 0 < Real.Gamma x := Real.Gamma_pos_of_pos hx_pos
  have hGxs : 0 < Real.Gamma (x + s) := Real.Gamma_pos_of_pos hxs_pos
  have hGx1 : Real.Gamma (x + 1) = x * Real.Gamma x := Real.Gamma_add_one hx_pos.ne'
  have hGxsm1 : Real.Gamma (x + s) = (x + s - 1) * Real.Gamma (x + s - 1) := by
    have h := Real.Gamma_add_one hxsm1_pos.ne'
    rwa [sub_add_cancel] at h
  have hconv := Real.convexOn_log_Gamma
  refine ⟨?_, ?_⟩
  · have hstep := hconv.2 (Set.mem_Ioi.mpr hxsm1_pos) (Set.mem_Ioi.mpr hxs_pos) hs0
      (sub_nonneg.mpr hs1) (add_sub_cancel s 1)
    simp only [Function.comp_apply, smul_eq_mul] at hstep
    have hcomb : s * (x + s - 1) + (1 - s) * (x + s) = x := by ring
    rw [hcomb] at hstep
    have hlog_rel : Real.log (Real.Gamma (x + s - 1)) = Real.log (Real.Gamma (x + s)) - Real.log (x + s - 1) := by
      have hG := Real.Gamma_pos_of_pos hxsm1_pos
      rw [hGxsm1, Real.log_mul hxsm1_pos.ne' hG.ne']; ring
    rw [hlog_rel] at hstep
    have hineq : s * Real.log (x + s - 1) ≤ Real.log (Real.Gamma (x + s) / Real.Gamma x) := by
      rw [Real.log_div hGxs.ne' hGx.ne']; linarith
    have hexp := Real.exp_le_exp.mpr hineq
    rw [Real.exp_log (div_pos hGxs hGx), show s * Real.log (x + s - 1) = Real.log (x + s - 1) * s by ring,
        ← Real.rpow_def_of_pos hxsm1_pos] at hexp
    exact (Real.rpow_le_rpow hxm1_pos.le (by linarith) hs0).trans hexp
  · have hstep := hconv.2 (Set.mem_Ioi.mpr hx_pos) (Set.mem_Ioi.mpr (by linarith : 0 < x + 1))
      (sub_nonneg.mpr hs1) hs0 (sub_add_cancel 1 s)
    simp only [Function.comp_apply, smul_eq_mul] at hstep
    have hcomb : (1 - s) * x + s * (x + 1) = x + s := by ring
    rw [hcomb, hGx1, Real.log_mul hx_pos.ne' hGx.ne'] at hstep
    have hineq : Real.log (Real.Gamma (x + s) / Real.Gamma x) ≤ s * Real.log x := by
      rw [Real.log_div hGxs.ne' hGx.ne']; linarith
    have hexp := Real.exp_le_exp.mpr hineq
    rw [Real.exp_log (div_pos hGxs hGx), show s * Real.log x = Real.log x * s by ring,
        ← Real.rpow_def_of_pos hx_pos] at hexp
    exact hexp

private lemma gamma_ratio_tendsto {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    {u : ℕ → ℝ} (hu : Filter.Tendsto u Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun m => Real.Gamma (u m + s) / (Real.Gamma (u m) * (u m) ^ s)) Filter.atTop (nhds 1) := by
  have hlo : Filter.Tendsto (fun m => ((u m - 1) / u m) ^ s) Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto (fun m => 1 - (u m)⁻¹) Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp hu)
    have h2 : Filter.Tendsto (fun m => (u m - 1) / u m) Filter.atTop (nhds 1) := by
      refine h1.congr' ?_
      filter_upwards [hu.eventually_gt_atTop 1] with m hm
      field_simp [(by linarith : (0 : ℝ) < u m).ne']
    have h3 := (Real.continuous_rpow_const hs0).continuousAt.tendsto.comp h2
    simpa [Function.comp_def, Real.one_rpow] using h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [hu.eventually_gt_atTop 1] with m hm
    have hu_pos : 0 < u m := by linarith
    have hup_pos : 0 < (u m) ^ s := Real.rpow_pos_of_pos hu_pos s
    have hga := (gamma_ratio_gautschi hm hs0 hs1).1
    rw [Real.div_rpow (by linarith : 0 ≤ u m - 1) hu_pos.le, div_le_iff₀ hup_pos]
    calc (u m - 1) ^ s ≤ Real.Gamma (u m + s) / Real.Gamma (u m) := hga
      _ = Real.Gamma (u m + s) / (Real.Gamma (u m) * (u m) ^ s) * (u m) ^ s := by
          field_simp [hup_pos.ne', (Real.Gamma_pos_of_pos hu_pos).ne']
  · filter_upwards [hu.eventually_gt_atTop 1] with m hm
    have hu_pos : 0 < u m := by linarith
    have hup_pos : 0 < (u m) ^ s := Real.rpow_pos_of_pos hu_pos s
    have hga := (gamma_ratio_gautschi hm hs0 hs1).2
    rw [div_le_one (mul_pos (Real.Gamma_pos_of_pos hu_pos) hup_pos)]
    have := (div_le_iff₀ (Real.Gamma_pos_of_pos hu_pos)).mp hga
    linarith

private lemma interior_trine_polar {α : Fin 3 → ℝ} (hsum : ∑ k : Fin 3, α k = 1)
    (hsq : ∑ k : Fin 3, α k ^ 2 < 1 / 2) :
    ∃ r φ : ℝ, 0 ≤ r ∧ r < 1 ∧ 0 ≤ φ ∧ φ < 2 * Real.pi ∧ ∀ k : Fin 3, trineP r φ k = α k := by
  simp only [Fin.sum_univ_three] at hsum hsq
  set z : ℝ := 3 * α 0 - 1
  set x : ℝ := Real.sqrt 3 * (α 1 - α 2)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hnorm_sq : z ^ 2 + x ^ 2 = 6 * (α 0 ^ 2 + α 1 ^ 2 + α 2 ^ 2) - 2 := by
    dsimp only [z, x]
    have h1 : (3 * α 0 - (α 0 + α 1 + α 2)) ^ 2 + 3 * (α 1 - α 2) ^ 2 =
        6 * (α 0 ^ 2 + α 1 ^ 2 + α 2 ^ 2) - 2 * (α 0 + α 1 + α 2) ^ 2 := by ring
    rw [hsum] at h1
    linear_combination (α 1 - α 2) ^ 2 * hsq3 + h1
  set r : ℝ := Real.sqrt (z ^ 2 + x ^ 2)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr1 : r < 1 := by
    have hlt : z ^ 2 + x ^ 2 < 1 := by linarith
    calc r = Real.sqrt (z ^ 2 + x ^ 2) := rfl
      _ < Real.sqrt 1 := Real.sqrt_lt_sqrt (by positivity) hlt
      _ = 1 := Real.sqrt_one
  have hex : ∃ φ0 : ℝ, r * Real.cos φ0 = z ∧ r * Real.sin φ0 = x := by
    by_cases hr_eq : r = 0
    · have hzx : z ^ 2 + x ^ 2 = 0 := by
        have h := Real.sq_sqrt (by positivity : 0 ≤ z ^ 2 + x ^ 2)
        dsimp only [r] at hr_eq; rw [hr_eq] at h; linarith
      have hz0 : z = 0 := by nlinarith [sq_nonneg z, sq_nonneg x]
      have hx0 : x = 0 := by nlinarith [sq_nonneg z, sq_nonneg x]
      exact ⟨0, by simp [hr_eq, hz0], by simp [hr_eq, hx0]⟩
    · let w : ℂ := ⟨z, x⟩
      have hw_norm : ‖w‖ = r := by
        rw [Complex.norm_def, Complex.normSq_apply]
        simp only [w, ← sq]; rfl
      have hw_ne : w ≠ 0 := fun h => hr_eq (by rw [← hw_norm, h, norm_zero])
      refine ⟨Complex.arg w, ?_, ?_⟩
      · rw [Complex.cos_arg hw_ne, hw_norm]; field_simp [hr_eq]; rfl
      · rw [Complex.sin_arg, hw_norm]; field_simp [hr_eq]; rfl
  rcases hex with ⟨φ0, hrc, hrs⟩
  set k : ℤ := ⌊φ0 / (2 * Real.pi)⌋
  set φ : ℝ := φ0 - (k : ℝ) * (2 * Real.pi)
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hφ0 : 0 ≤ φ := by
    dsimp only [φ, k]
    have h := Int.floor_le (φ0 / (2 * Real.pi))
    have hmul := mul_le_mul_of_nonneg_right h h2pi.le
    rw [div_mul_cancel₀ _ h2pi.ne'] at hmul
    linarith
  have hφ2pi : φ < 2 * Real.pi := by
    dsimp only [φ, k]
    have h := Int.lt_floor_add_one (φ0 / (2 * Real.pi))
    have hmul := mul_lt_mul_of_pos_right h h2pi
    rw [div_mul_cancel₀ _ h2pi.ne'] at hmul
    linarith
  have hcos_eq : Real.cos φ = Real.cos φ0 := by
    have : φ0 = φ + (k : ℤ) * (2 * Real.pi) := by dsimp only [φ]; ring
    rw [this, Real.cos_add_int_mul_two_pi]
  have hsin_eq : Real.sin φ = Real.sin φ0 := by
    have : φ0 = φ + (k : ℤ) * (2 * Real.pi) := by dsimp only [φ]; ring
    rw [this, Real.sin_add_int_mul_two_pi]
  refine ⟨r, φ, hr0, hr1, hφ0, hφ2pi, fun j => ?_⟩
  have hrc' : r * Real.cos φ = z := by rw [hcos_eq]; exact hrc
  have hrs' : r * Real.sin φ = x := by rw [hsin_eq]; exact hrs
  fin_cases j
  · change trineP r φ 0 = α 0
    simp only [trineP, Fin.val_zero, Nat.cast_zero, mul_zero, zero_div, sub_zero, hrc']
    dsimp only [z]; ring
  · change trineP r φ 1 = α 1
    simp only [trineP, Fin.val_one, Nat.cast_one, mul_one]
    rw [Real.cos_sub, cos_two_pi_div_three, sin_two_pi_div_three]
    have hcomb : 1 + r * (Real.cos φ * (-1 / 2) + Real.sin φ * (Real.sqrt 3 / 2)) =
        1 - (1 / 2) * (r * Real.cos φ) + (Real.sqrt 3 / 2) * (r * Real.sin φ) := by ring
    rw [hcomb, hrc', hrs']; dsimp only [z, x]
    linear_combination (1 / 6 : ℝ) * (α 1 - α 2) * hsq3 - (1 / 2 : ℝ) * hsum
  · change trineP r φ 2 = α 2
    simp only [trineP, Fin.val_two, Nat.cast_ofNat]
    rw [show φ - 2 * Real.pi * 2 / 3 = φ - 4 * Real.pi / 3 by ring,
        Real.cos_sub, cos_four_pi_div_three, sin_four_pi_div_three]
    have hcomb : 1 + r * (Real.cos φ * (-1 / 2) + Real.sin φ * -(Real.sqrt 3 / 2)) =
        1 - (1 / 2) * (r * Real.cos φ) - (Real.sqrt 3 / 2) * (r * Real.sin φ) := by ring
    rw [hcomb, hrc', hrs']; dsimp only [z, x]
    linear_combination -(1 / 6 : ℝ) * (α 1 - α 2) * hsq3 - (1 / 2 : ℝ) * hsum

private lemma trineP_le_one {r φ : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (k : Fin 3) :
    trineP r φ k ≤ 1 := by
  unfold trineP
  have := Real.cos_le_one (φ - 2 * Real.pi * (k : ℕ) / 3)
  nlinarith

private lemma trine_weighted_diff_le {β b : ℝ} {n0 n1 n2 : ℕ}
    (hb : 0 ≤ b) (hs0 : 0 ≤ β - b) (h0 : 1 ≤ (n0 : ℝ)) (h1 : 1 ≤ (n1 : ℝ)) (h2 : 1 ≤ (n2 : ℝ))
    {hStar c1 c2 : ℝ} (_hc1 : 0 ≤ c1) (_hc2 : 0 ≤ c2)
    (hpt : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      |(trineP r φ 0 ^ ((n0 : ℝ) + b - 1) * trineP r φ 1 ^ ((n1 : ℝ) + b - 1) *
          trineP r φ 2 ^ ((n2 : ℝ) + b - 1)) *
        (trineP r φ 0 * trineP r φ 1 * trineP r φ 2) ^ (β - b) -
        hStar * (trineP r φ 0 ^ ((n0 : ℝ) + b - 1) * trineP r φ 1 ^ ((n1 : ℝ) + b - 1) *
          trineP r φ 2 ^ ((n2 : ℝ) + b - 1))| ≤
      c1 * (trineP r φ 0 ^ ((n0 : ℝ) + b - 1) * trineP r φ 1 ^ ((n1 : ℝ) + b - 1) *
          trineP r φ 2 ^ ((n2 : ℝ) + b - 1)) + c2) :
    |trineM β n0 n1 n2 - hStar * trineM b n0 n1 n2| ≤ c1 * trineM b n0 n1 n2 + c2 := by
  set s : ℝ := β - b
  let Wb : ℝ → ℝ → ℝ := fun r φ =>
    trineP r φ 0 ^ ((n0 : ℝ) + b - 1) * trineP r φ 1 ^ ((n1 : ℝ) + b - 1) *
    trineP r φ 2 ^ ((n2 : ℝ) + b - 1)
  let hFn : ℝ × ℝ → ℝ := fun x => (trineP x.1 x.2 0 * trineP x.1 x.2 1 * trineP x.1 x.2 2) ^ s
  have hp_cont : ∀ k : Fin 3, Continuous fun x : ℝ × ℝ => trineP x.1 x.2 k := fun k => by
    unfold trineP; fun_prop
  have hh_cont : Continuous hFn :=
    (((hp_cont 0).mul (hp_cont 1)).mul (hp_cont 2)).rpow_const fun _ => Or.inr hs0
  have hWb_cont : Continuous (Function.uncurry Wb) :=
    trine_weight_continuous _ _ _ (by linarith) (by linarith) (by linarith)
  have hfact : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ φ : ℝ,
      trineP r φ 0 ^ ((n0 : ℝ) + β - 1) * trineP r φ 1 ^ ((n1 : ℝ) + β - 1) *
        trineP r φ 2 ^ ((n2 : ℝ) + β - 1) = Wb r φ * hFn (r, φ) := by
    intro r hr φ
    dsimp only [Wb, hFn]
    rw [Real.mul_rpow (mul_nonneg (trineP_nonneg hr.1 hr.2 0) (trineP_nonneg hr.1 hr.2 1))
          (trineP_nonneg hr.1 hr.2 2),
        Real.mul_rpow (trineP_nonneg hr.1 hr.2 0) (trineP_nonneg hr.1 hr.2 1)]
    have hrp : ∀ (k : Fin 3) (e : ℝ), 0 ≤ e →
        trineP r φ k ^ (e + s) = trineP r φ k ^ e * trineP r φ k ^ s := fun k e he => by
      by_cases hp0 : trineP r φ k = 0
      · by_cases hs_zero : s = 0
        · rw [hs_zero, add_zero, Real.rpow_zero, mul_one]
        · have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs_zero)
          rw [hp0, Real.zero_rpow (by linarith), Real.zero_rpow hs_zero, mul_zero]
      · exact Real.rpow_add (lt_of_le_of_ne (trineP_nonneg hr.1 hr.2 k) (Ne.symm hp0)) e s
    have he0 : (n0 : ℝ) + β - 1 = ((n0 : ℝ) + b - 1) + s := by dsimp only [s]; ring
    have he1 : (n1 : ℝ) + β - 1 = ((n1 : ℝ) + b - 1) + s := by dsimp only [s]; ring
    have he2 : (n2 : ℝ) + β - 1 = ((n2 : ℝ) + b - 1) + s := by dsimp only [s]; ring
    rw [he0, he1, he2, hrp 0 _ (by linarith), hrp 1 _ (by linarith), hrp 2 _ (by linarith)]
    ring
  have hMβ_eq : trineM β n0 n1 n2 =
      2 * ∫ r in (0 : ℝ)..1, r * ((1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi), Wb r φ * hFn (r, φ)) := by
    unfold trineM; congr 1
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [Set.uIcc_of_le zero_le_one] at hr
    congr 2; refine intervalIntegral.integral_congr fun φ _ => hfact r hr φ
  have hMb_eq : trineM b n0 n1 n2 =
      2 * ∫ r in (0 : ℝ)..1, r * ((1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi), Wb r φ) := rfl
  have hcont_h : Continuous (Function.uncurry fun r φ => Wb r φ * hFn (r, φ)) := hWb_cont.mul hh_cont
  have hcont_abs : Continuous (Function.uncurry fun r φ => |Wb r φ * hFn (r, φ) - hStar * Wb r φ|) :=
    (hcont_h.sub (continuous_const.mul hWb_cont)).abs
  have hφ_h : ∀ r : ℝ, IntervalIntegrable (fun φ => Wb r φ * hFn (r, φ)) volume 0 (2 * Real.pi) := fun r =>
    (hcont_h.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 (2 * Real.pi)
  have hφ_b : ∀ r : ℝ, IntervalIntegrable (fun φ => Wb r φ) volume 0 (2 * Real.pi) := fun r =>
    (hWb_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 (2 * Real.pi)
  have hr_h : IntervalIntegrable (fun r => r * ((1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi), Wb r φ * hFn (r, φ)))
      volume 0 1 :=
    (continuous_id.mul (continuous_const.mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont_h 0 (2 * Real.pi)))).intervalIntegrable 0 1
  have hr_b : IntervalIntegrable (fun r => r * ((1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi), Wb r φ))
      volume 0 1 :=
    (continuous_id.mul (continuous_const.mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hWb_cont 0 (2 * Real.pi)))).intervalIntegrable 0 1
  have hdiff_eq : trineM β n0 n1 n2 - hStar * trineM b n0 n1 n2 =
      2 * ∫ r in (0 : ℝ)..1, r * ((1 / (2 * Real.pi)) *
        ∫ φ in (0 : ℝ)..(2 * Real.pi), (Wb r φ * hFn (r, φ) - hStar * Wb r φ)) := by
    rw [hMβ_eq, hMb_eq]
    have hinner : ∀ r : ℝ,
        r * ((1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi), (Wb r φ * hFn (r, φ) - hStar * Wb r φ)) =
        r * ((1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi), Wb r φ * hFn (r, φ)) -
        hStar * (r * ((1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi), Wb r φ)) := fun r => by
      rw [intervalIntegral.integral_sub (hφ_h r) ((hφ_b r).const_mul hStar),
          intervalIntegral.integral_const_mul]
      ring
    simp_rw [hinner]
    rw [intervalIntegral.integral_sub hr_h (hr_b.const_mul hStar),
        intervalIntegral.integral_const_mul]
    ring
  rw [hdiff_eq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hstep1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume) (a := (0 : ℝ)) (b := 1) zero_le_one
    (f := fun r => r * ((1 / (2 * Real.pi)) *
      ∫ φ in (0 : ℝ)..(2 * Real.pi), (Wb r φ * hFn (r, φ) - hStar * Wb r φ)))
  have hr_lin : IntervalIntegrable (fun r : ℝ => c2 * r) volume 0 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 1
  have hstep2 : ∫ r in (0 : ℝ)..1, |r * ((1 / (2 * Real.pi)) *
        ∫ φ in (0 : ℝ)..(2 * Real.pi), (Wb r φ * hFn (r, φ) - hStar * Wb r φ))| ≤
      ∫ r in (0 : ℝ)..1, (c1 * (r * ((1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi), Wb r φ)) + c2 * r) := by
    have habs_int : IntervalIntegrable (fun r => |r * ((1 / (2 * Real.pi)) *
        ∫ φ in (0 : ℝ)..(2 * Real.pi), (Wb r φ * hFn (r, φ) - hStar * Wb r φ))|) volume 0 1 :=
      (continuous_id.mul (continuous_const.mul
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (hcont_h.sub (continuous_const.mul hWb_cont)) 0 (2 * Real.pi)))).abs.intervalIntegrable 0 1
    refine intervalIntegral.integral_mono_on zero_le_one habs_int
      ((hr_b.const_mul c1).add hr_lin) fun r hr => ?_
    rw [abs_mul, abs_of_nonneg hr.1, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.pi))]
    have hφ_sub : IntervalIntegrable (fun φ => |Wb r φ * hFn (r, φ) - hStar * Wb r φ|) volume 0 (2 * Real.pi) :=
      (hcont_abs.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 (2 * Real.pi)
    have hin : |∫ φ in (0 : ℝ)..(2 * Real.pi), (Wb r φ * hFn (r, φ) - hStar * Wb r φ)| ≤
        c1 * (∫ φ in (0 : ℝ)..(2 * Real.pi), Wb r φ) + (2 * Real.pi) * c2 := by
      calc |∫ φ in (0 : ℝ)..(2 * Real.pi), (Wb r φ * hFn (r, φ) - hStar * Wb r φ)|
          ≤ ∫ φ in (0 : ℝ)..(2 * Real.pi), |Wb r φ * hFn (r, φ) - hStar * Wb r φ| :=
            intervalIntegral.abs_integral_le_integral_abs (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
        _ ≤ ∫ φ in (0 : ℝ)..(2 * Real.pi), (c1 * Wb r φ + c2) :=
            intervalIntegral.integral_mono_on (by positivity) hφ_sub
              (((hφ_b r).const_mul c1).add intervalIntegrable_const) fun φ hφ => hpt r hr φ hφ
        _ = c1 * (∫ φ in (0 : ℝ)..(2 * Real.pi), Wb r φ) + (2 * Real.pi) * c2 := by
            rw [intervalIntegral.integral_add ((hφ_b r).const_mul c1) intervalIntegrable_const,
                intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    calc r * ((1 / (2 * Real.pi)) * |∫ φ in (0 : ℝ)..(2 * Real.pi), (Wb r φ * hFn (r, φ) - hStar * Wb r φ)|)
        ≤ r * ((1 / (2 * Real.pi)) * (c1 * (∫ φ in (0 : ℝ)..(2 * Real.pi), Wb r φ) + (2 * Real.pi) * c2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hin (by positivity)) hr.1
      _ = c1 * (r * ((1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi), Wb r φ)) + c2 * r := by
          field_simp [Real.pi_pos.ne']
  rw [intervalIntegral.integral_add (hr_b.const_mul c1) hr_lin,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_id] at hstep2
  rw [hMb_eq]
  linarith

private lemma eq43_classical_dirichlet {β : ℝ} (hβ : 0 ≤ β) :
    let b : ℝ := (⌊β⌋ : ℝ)
    ∀ (α : Fin 3 → ℝ), (∀ k, 0 < α k) → ∑ k : Fin 3, α k = 1 →
      ∀ (n : ℕ → Fin 3 → ℕ),
        Filter.Tendsto (fun m => ((∑ k : Fin 3, n m k : ℕ) : ℝ)) Filter.atTop Filter.atTop →
        (∀ k : Fin 3, Filter.Tendsto (fun m => (n m k : ℝ) / ((∑ j : Fin 3, n m j : ℕ) : ℝ))
          Filter.atTop (nhds (α k))) →
        Filter.Tendsto (fun m => classicalMoment β (n m) / classicalMoment b (n m)) Filter.atTop
          (nhds ((α 0 * α 1 * α 2) ^ (β - b))) := by
  intro b α hα_pos _hα_sum n hN_top hfreq
  set s : ℝ := β - b
  have hb_nn : 0 ≤ b := by
    have h0z : (0 : ℤ) ≤ ⌊β⌋ := Int.floor_nonneg.mpr hβ
    dsimp only [b]; exact_mod_cast h0z
  have hs0 : 0 ≤ s := sub_nonneg.mpr (Int.floor_le β)
  have hs1 : s < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one β)
  let N : ℕ → ℝ := fun m => ((∑ k : Fin 3, n m k : ℕ) : ℝ)
  have hnk_top : ∀ k : Fin 3, Filter.Tendsto (fun m => (n m k : ℝ) + b) Filter.atTop Filter.atTop := by
    intro k
    have hmul : Filter.Tendsto (fun m => ((n m k : ℝ) / N m) * N m) Filter.atTop Filter.atTop :=
      Filter.Tendsto.pos_mul_atTop (hα_pos k) (hfreq k) hN_top
    have hnk : Filter.Tendsto (fun m => (n m k : ℝ)) Filter.atTop Filter.atTop := by
      refine hmul.congr' ?_
      filter_upwards [hN_top.eventually_gt_atTop 0] with m hm
      exact div_mul_cancel₀ _ hm.ne'
    exact hnk.atTop_add tendsto_const_nhds
  have hNb_top : Filter.Tendsto (fun m => N m + 3 * b) Filter.atTop Filter.atTop :=
    hN_top.atTop_add tendsto_const_nhds
  have hG_num : ∀ k : Fin 3,
      Filter.Tendsto (fun m => Real.Gamma ((n m k : ℝ) + β) /
        (Real.Gamma ((n m k : ℝ) + b) * ((n m k : ℝ) + b) ^ s)) Filter.atTop (nhds 1) := by
    intro k
    have h := gamma_ratio_tendsto hs0 hs1.le (hnk_top k)
    exact h.congr fun m => by rw [show (n m k : ℝ) + b + s = (n m k : ℝ) + β by dsimp only [s]; ring]
  have hG_den : Filter.Tendsto (fun m => Real.Gamma (N m + 3 * β) /
      (Real.Gamma (N m + 3 * b) * (N m + 3 * b) ^ (3 * s))) Filter.atTop (nhds 1) := by
    have h1 := gamma_ratio_tendsto hs0 hs1.le hNb_top
    have h2 := gamma_ratio_tendsto hs0 hs1.le (hNb_top.atTop_add (tendsto_const_nhds (x := s)))
    have h3 := gamma_ratio_tendsto hs0 hs1.le (hNb_top.atTop_add (tendsto_const_nhds (x := 2 * s)))
    have hr1 : Filter.Tendsto (fun m => ((N m + 3 * b + s) / (N m + 3 * b)) ^ s) Filter.atTop (nhds 1) := by
      have ht : Filter.Tendsto (fun m => 1 + s * (N m + 3 * b)⁻¹) Filter.atTop (nhds 1) := by
        simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hNb_top))
      have ht' : Filter.Tendsto (fun m => (N m + 3 * b + s) / (N m + 3 * b)) Filter.atTop (nhds 1) := by
        refine ht.congr' ?_
        filter_upwards [hNb_top.eventually_gt_atTop 0] with m hm
        field_simp [hm.ne']
      simpa [Function.comp_def, Real.one_rpow] using
        (Real.continuous_rpow_const hs0).continuousAt.tendsto.comp ht'
    have hr2 : Filter.Tendsto (fun m => ((N m + 3 * b + 2 * s) / (N m + 3 * b)) ^ s) Filter.atTop (nhds 1) := by
      have ht : Filter.Tendsto (fun m => 1 + (2 * s) * (N m + 3 * b)⁻¹) Filter.atTop (nhds 1) := by
        simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hNb_top))
      have ht' : Filter.Tendsto (fun m => (N m + 3 * b + 2 * s) / (N m + 3 * b)) Filter.atTop (nhds 1) := by
        refine ht.congr' ?_
        filter_upwards [hNb_top.eventually_gt_atTop 0] with m hm
        field_simp [hm.ne']
      simpa [Function.comp_def, Real.one_rpow] using
        (Real.continuous_rpow_const hs0).continuousAt.tendsto.comp ht'
    have hprod := ((((h1.mul h2).mul h3).mul hr1).mul hr2)
    simp only [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [hNb_top.eventually_gt_atTop 1] with m hm
    set Y : ℝ := N m + 3 * b
    have hy0 : 0 < Y := by dsimp only [Y]; linarith
    have hy1 : 0 < Y + s := by linarith
    have hy2 : 0 < Y + 2 * s := by linarith
    have hG0 := (Real.Gamma_pos_of_pos hy0).ne'
    have hG1 := (Real.Gamma_pos_of_pos hy1).ne'
    have hG2 := (Real.Gamma_pos_of_pos hy2).ne'
    have hp0 := (Real.rpow_pos_of_pos hy0 s).ne'
    have hp1 := (Real.rpow_pos_of_pos hy1 s).ne'
    have hp2 := (Real.rpow_pos_of_pos hy2 s).ne'
    have h3s : Y ^ (3 * s) = Y ^ s * Y ^ s * Y ^ s := by
      rw [← Real.rpow_add hy0, ← Real.rpow_add hy0]; congr 1; ring
    have hβ3 : N m + 3 * β = Y + 2 * s + s := by dsimp only [Y, s]; ring
    have hs2 : Y + s + s = Y + 2 * s := by ring
    change Real.Gamma (Y + s) / (Real.Gamma Y * Y ^ s) *
        (Real.Gamma (Y + s + s) / (Real.Gamma (Y + s) * (Y + s) ^ s)) *
        (Real.Gamma (Y + 2 * s + s) / (Real.Gamma (Y + 2 * s) * (Y + 2 * s) ^ s)) *
        ((Y + s) / Y) ^ s * ((Y + 2 * s) / Y) ^ s =
      Real.Gamma (N m + 3 * β) / (Real.Gamma Y * Y ^ (3 * s))
    rw [Real.div_rpow hy1.le hy0.le, Real.div_rpow hy2.le hy0.le, h3s, hβ3, hs2]
    field_simp [hG0, hG1, hG2, hp0, hp1, hp2]
  have hpow_ratio : ∀ k : Fin 3,
      Filter.Tendsto (fun m => (((n m k : ℝ) + b) / (N m + 3 * b)) ^ s) Filter.atTop (nhds ((α k) ^ s)) := by
    intro k
    have hdiv : Filter.Tendsto (fun m => ((n m k : ℝ) / N m + b * (N m)⁻¹) / (1 + (3 * b) * (N m)⁻¹))
        Filter.atTop (nhds (α k)) := by
      have hnum : Filter.Tendsto (fun m => (n m k : ℝ) / N m + b * (N m)⁻¹) Filter.atTop (nhds (α k + b * 0)) :=
        (hfreq k).add ((tendsto_const_nhds (x := b)).mul (tendsto_inv_atTop_zero.comp hN_top))
      have hden : Filter.Tendsto (fun m => 1 + (3 * b) * (N m)⁻¹) Filter.atTop (nhds (1 + (3 * b) * 0)) :=
        (tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_const_nhds (x := 3 * b)).mul (tendsto_inv_atTop_zero.comp hN_top))
      have hq : Filter.Tendsto (fun m => ((n m k : ℝ) / N m + b * (N m)⁻¹) / (1 + (3 * b) * (N m)⁻¹))
          Filter.atTop (nhds ((α k + b * 0) / (1 + (3 * b) * 0))) := hnum.div hden (by norm_num)
      simpa using hq
    have hdiv' : Filter.Tendsto (fun m => ((n m k : ℝ) + b) / (N m + 3 * b)) Filter.atTop (nhds (α k)) := by
      refine hdiv.congr' ?_
      filter_upwards [hN_top.eventually_gt_atTop 0] with m hm
      have hNm : N m ≠ 0 := hm.ne'
      have hd : N m + 3 * b ≠ 0 := by linarith
      field_simp [hNm, hd]
    simpa [Function.comp_def] using (Real.continuous_rpow_const hs0).continuousAt.tendsto.comp hdiv'
  have hmain : Filter.Tendsto (fun m =>
      ((Real.Gamma ((n m 0 : ℝ) + β) / (Real.Gamma ((n m 0 : ℝ) + b) * ((n m 0 : ℝ) + b) ^ s)) *
       (Real.Gamma ((n m 1 : ℝ) + β) / (Real.Gamma ((n m 1 : ℝ) + b) * ((n m 1 : ℝ) + b) ^ s)) *
       (Real.Gamma ((n m 2 : ℝ) + β) / (Real.Gamma ((n m 2 : ℝ) + b) * ((n m 2 : ℝ) + b) ^ s)) /
       (Real.Gamma (N m + 3 * β) / (Real.Gamma (N m + 3 * b) * (N m + 3 * b) ^ (3 * s)))) *
      ((((n m 0 : ℝ) + b) / (N m + 3 * b)) ^ s * (((n m 1 : ℝ) + b) / (N m + 3 * b)) ^ s *
       (((n m 2 : ℝ) + b) / (N m + 3 * b)) ^ s))
      Filter.atTop (nhds ((α 0 * α 1 * α 2) ^ s)) := by
    have h1 := ((((hG_num 0).mul (hG_num 1)).mul (hG_num 2)).div hG_den one_ne_zero).mul
      (((hpow_ratio 0).mul (hpow_ratio 1)).mul (hpow_ratio 2))
    have hlim : (1 * 1 * 1 / 1) * (α 0 ^ s * α 1 ^ s * α 2 ^ s) = (α 0 * α 1 * α 2) ^ s := by
      rw [Real.mul_rpow (mul_pos (hα_pos 0) (hα_pos 1)).le (hα_pos 2).le,
          Real.mul_rpow (hα_pos 0).le (hα_pos 1).le]; ring
    rwa [hlim] at h1
  refine hmain.congr' ?_
  filter_upwards [(hnk_top 0).eventually_gt_atTop 1, (hnk_top 1).eventually_gt_atTop 1,
    (hnk_top 2).eventually_gt_atTop 1, hNb_top.eventually_gt_atTop 1] with m h0 h1 h2 hNb
  unfold classicalMoment
  simp only [Fin.prod_univ_three, Nat.cast_ofNat]
  set X0 : ℝ := (n m 0 : ℝ) + b
  set X1 : ℝ := (n m 1 : ℝ) + b
  set X2 : ℝ := (n m 2 : ℝ) + b
  set Y : ℝ := N m + 3 * b
  have h0' : 0 < X0 := by dsimp only [X0]; linarith
  have h1' : 0 < X1 := by dsimp only [X1]; linarith
  have h2' : 0 < X2 := by dsimp only [X2]; linarith
  have hN' : 0 < Y := by dsimp only [Y]; linarith
  have hNβ : 0 < N m + 3 * β := by dsimp only [Y, s] at hN' hs0; linarith
  have h3s : Y ^ (3 * s) = Y ^ s * Y ^ s * Y ^ s := by
    rw [← Real.rpow_add hN', ← Real.rpow_add hN']; congr 1; ring
  have hG0 := (Real.Gamma_pos_of_pos h0').ne'
  have hG1 := (Real.Gamma_pos_of_pos h1').ne'
  have hG2 := (Real.Gamma_pos_of_pos h2').ne'
  have hGN := (Real.Gamma_pos_of_pos hN').ne'
  have hGNβ := (Real.Gamma_pos_of_pos hNβ).ne'
  have hp0 := (Real.rpow_pos_of_pos h0' s).ne'
  have hp1 := (Real.rpow_pos_of_pos h1' s).ne'
  have hp2 := (Real.rpow_pos_of_pos h2' s).ne'
  have hpN := (Real.rpow_pos_of_pos hN' s).ne'
  change (Real.Gamma ((n m 0 : ℝ) + β) / (Real.Gamma X0 * X0 ^ s) *
      (Real.Gamma ((n m 1 : ℝ) + β) / (Real.Gamma X1 * X1 ^ s)) *
      (Real.Gamma ((n m 2 : ℝ) + β) / (Real.Gamma X2 * X2 ^ s)) /
      (Real.Gamma (N m + 3 * β) / (Real.Gamma Y * Y ^ (3 * s)))) *
    ((X0 / Y) ^ s * (X1 / Y) ^ s * (X2 / Y) ^ s) =
    (2 * (Real.Gamma ((n m 0 : ℝ) + β) * Real.Gamma ((n m 1 : ℝ) + β) * Real.Gamma ((n m 2 : ℝ) + β)) /
      Real.Gamma (N m + 3 * β)) /
    (2 * (Real.Gamma X0 * Real.Gamma X1 * Real.Gamma X2) / Real.Gamma Y)
  rw [Real.div_rpow h0'.le hN'.le, Real.div_rpow h1'.le hN'.le, Real.div_rpow h2'.le hN'.le, h3s]
  field_simp [hG0, hG1, hG2, hGN, hGNβ, hp0, hp1, hp2, hpN]

private lemma eq43_quantum_trine {β : ℝ} (hβ : 0 ≤ β) :
    let b : ℝ := (⌊β⌋ : ℝ)
    ∀ (α : Fin 3 → ℝ), (∀ k, 0 < α k) → ∑ k : Fin 3, α k = 1 → ∑ k : Fin 3, α k ^ 2 < 1 / 2 →
      ∀ (n : ℕ → Fin 3 → ℕ),
        Filter.Tendsto (fun m => ((∑ k : Fin 3, n m k : ℕ) : ℝ)) Filter.atTop Filter.atTop →
        (∀ k : Fin 3, Filter.Tendsto (fun m => (n m k : ℝ) / ((∑ j : Fin 3, n m j : ℕ) : ℝ))
          Filter.atTop (nhds (α k))) →
        Filter.Tendsto (fun m => trineM β (n m 0) (n m 1) (n m 2) / trineM b (n m 0) (n m 1) (n m 2))
          Filter.atTop (nhds ((α 0 * α 1 * α 2) ^ (β - b)))  := by
    intro b α hα_pos hα_sum hα_sq n hN_top hfreq
    set s : ℝ := β - b
    have hb_nn : 0 ≤ b := by
      have h0z : (0 : ℤ) ≤ ⌊β⌋ := Int.floor_nonneg.mpr hβ
      dsimp only [b]; exact_mod_cast h0z
    have hs0 : 0 ≤ s := sub_nonneg.mpr (Int.floor_le β)
    have _hs1 : s < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one β)
    let N : ℕ → ℝ := fun m => ((∑ k : Fin 3, n m k : ℕ) : ℝ)
    set hStar : ℝ := (α 0 * α 1 * α 2) ^ s
    set gStar : ℝ := α 0 ^ α 0 * α 1 ^ α 1 * α 2 ^ α 2
    have hgStar_pos : 0 < gStar := by
      dsimp only [gStar]
      exact mul_pos (mul_pos (Real.rpow_pos_of_pos (hα_pos 0) _) (Real.rpow_pos_of_pos (hα_pos 1) _))
        (Real.rpow_pos_of_pos (hα_pos 2) _)
    let hFn : ℝ × ℝ → ℝ := fun x => (trineP x.1 x.2 0 * trineP x.1 x.2 1 * trineP x.1 x.2 2) ^ s
    let gFn : ℝ × ℝ → ℝ := fun x =>
      trineP x.1 x.2 0 ^ α 0 * trineP x.1 x.2 1 ^ α 1 * trineP x.1 x.2 2 ^ α 2
    have hp_cont : ∀ k : Fin 3, Continuous fun x : ℝ × ℝ => trineP x.1 x.2 k := fun k => by
      unfold trineP; fun_prop
    have hh_cont : Continuous hFn := (((hp_cont 0).mul (hp_cont 1)).mul (hp_cont 2)).rpow_const fun _ => Or.inr hs0
    have hg_cont : Continuous gFn :=
      trine_weight_continuous (α 0) (α 1) (α 2) (hα_pos 0).le (hα_pos 1).le (hα_pos 2).le
    have hg_strict : ∀ x ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi),
        (∃ k : Fin 3, trineP x.1 x.2 k ≠ α k) → gFn x < gStar := by
      intro x hx hne
      by_cases hzero : trineP x.1 x.2 0 = 0 ∨ trineP x.1 x.2 1 = 0 ∨ trineP x.1 x.2 2 = 0
      · have hg0 : gFn x = 0 := by
          dsimp only [gFn]
          rcases hzero with h0 | h1 | h2
          · rw [h0, Real.zero_rpow (hα_pos 0).ne', zero_mul, zero_mul]
          · rw [h1, Real.zero_rpow (hα_pos 1).ne', mul_zero, zero_mul]
          · rw [h2, Real.zero_rpow (hα_pos 2).ne', mul_zero]
        rw [hg0]; exact hgStar_pos
      · push Not at hzero
        have hp_pos : ∀ k : Fin 3, 0 < trineP x.1 x.2 k := by
          intro k
          fin_cases k
          · change 0 < trineP x.1 x.2 0
            exact lt_of_le_of_ne (trineP_nonneg hx.1.1 hx.1.2 0) (Ne.symm hzero.1)
          · change 0 < trineP x.1 x.2 1
            exact lt_of_le_of_ne (trineP_nonneg hx.1.1 hx.1.2 1) (Ne.symm hzero.2.1)
          · change 0 < trineP x.1 x.2 2
            exact lt_of_le_of_ne (trineP_nonneg hx.1.1 hx.1.2 2) (Ne.symm hzero.2.2)
        have hle_k : ∀ k : Fin 3, α k * Real.log (trineP x.1 x.2 k / α k) ≤ trineP x.1 x.2 k - α k := fun k => by
          have h1 := Real.log_le_sub_one_of_pos (div_pos (hp_pos k) (hα_pos k))
          have h2 := mul_le_mul_of_nonneg_left h1 (hα_pos k).le
          have h3 : α k * (trineP x.1 x.2 k / α k - 1) = trineP x.1 x.2 k - α k := by
            field_simp [(hα_pos k).ne']
          linarith
        rcases hne with ⟨k0, hk0⟩
        have hlt_k0 : α k0 * Real.log (trineP x.1 x.2 k0 / α k0) < trineP x.1 x.2 k0 - α k0 := by
          have hne1 : trineP x.1 x.2 k0 / α k0 ≠ 1 := fun h => hk0 ((div_eq_one_iff_eq (hα_pos k0).ne').mp h)
          have h1 := Real.log_lt_sub_one_of_pos (div_pos (hp_pos k0) (hα_pos k0)) hne1
          have h2 := mul_lt_mul_of_pos_left h1 (hα_pos k0)
          have h3 : α k0 * (trineP x.1 x.2 k0 / α k0 - 1) = trineP x.1 x.2 k0 - α k0 := by
            field_simp [(hα_pos k0).ne']
          linarith
        have hsum_lt : ∑ k : Fin 3, α k * Real.log (trineP x.1 x.2 k / α k) <
            ∑ k : Fin 3, (trineP x.1 x.2 k - α k) :=
          Finset.sum_lt_sum (fun k _ => hle_k k) ⟨k0, Finset.mem_univ k0, hlt_k0⟩
        have hsum_zero : ∑ k : Fin 3, (trineP x.1 x.2 k - α k) = 0 := by
          rw [Finset.sum_sub_distrib, hα_sum]
          simp only [Fin.sum_univ_three, trineP_sum, sub_self]
        rw [hsum_zero] at hsum_lt
        have hlog_eq : Real.log (gFn x / gStar) = ∑ k : Fin 3, α k * Real.log (trineP x.1 x.2 k / α k) := by
          have hgx_pos : 0 < gFn x :=
            mul_pos (mul_pos (Real.rpow_pos_of_pos (hp_pos 0) _) (Real.rpow_pos_of_pos (hp_pos 1) _))
              (Real.rpow_pos_of_pos (hp_pos 2) _)
          have hdiv_eq : gFn x / gStar =
              (trineP x.1 x.2 0 / α 0) ^ α 0 * (trineP x.1 x.2 1 / α 1) ^ α 1 * (trineP x.1 x.2 2 / α 2) ^ α 2 := by
            dsimp only [gFn, gStar]
            rw [Real.div_rpow (hp_pos 0).le (hα_pos 0).le, Real.div_rpow (hp_pos 1).le (hα_pos 1).le,
                Real.div_rpow (hp_pos 2).le (hα_pos 2).le]
            ring
          rw [hdiv_eq, Real.log_mul (mul_pos (Real.rpow_pos_of_pos (div_pos (hp_pos 0) (hα_pos 0)) _)
                (Real.rpow_pos_of_pos (div_pos (hp_pos 1) (hα_pos 1)) _)).ne'
                (Real.rpow_pos_of_pos (div_pos (hp_pos 2) (hα_pos 2)) _).ne',
              Real.log_mul (Real.rpow_pos_of_pos (div_pos (hp_pos 0) (hα_pos 0)) _).ne'
                (Real.rpow_pos_of_pos (div_pos (hp_pos 1) (hα_pos 1)) _).ne',
              Real.log_rpow (div_pos (hp_pos 0) (hα_pos 0)),
              Real.log_rpow (div_pos (hp_pos 1) (hα_pos 1)),
              Real.log_rpow (div_pos (hp_pos 2) (hα_pos 2))]
          simp only [Fin.sum_univ_three]
        have hlt_log : Real.log (gFn x / gStar) < 0 := hlog_eq ▸ hsum_lt
        have hgx_pos : 0 < gFn x :=
          mul_pos (mul_pos (Real.rpow_pos_of_pos (hp_pos 0) _) (Real.rpow_pos_of_pos (hp_pos 1) _))
            (Real.rpow_pos_of_pos (hp_pos 2) _)
        have hexp := Real.exp_lt_exp.mpr hlt_log
        rw [Real.exp_log (div_pos hgx_pos hgStar_pos), Real.exp_zero, div_lt_one hgStar_pos] at hexp
        exact hexp
    -- Use ε-δ criterion for Tendsto
    rw [Metric.tendsto_atTop]
    intro ε hε
    let D : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)
    let K : Set (ℝ × ℝ) := {x ∈ D | ε / 2 ≤ |hFn x - hStar|}
    have hD_comp : IsCompact D := isCompact_Icc.prod isCompact_Icc
    have hK_closed : IsClosed K :=
      hD_comp.isClosed.inter (isClosed_le continuous_const (hh_cont.sub continuous_const).abs)
    have hK_comp : IsCompact K := hD_comp.of_isClosed_subset hK_closed fun _ hx => hx.1
    -- Helper: eventually n m k ≥ 1 for all k, and (n m k - 1)/(N m - 3) → α k
    have hnk_top : ∀ k : Fin 3, Filter.Tendsto (fun m => (n m k : ℝ)) Filter.atTop Filter.atTop := fun k => by
      have hmul := Filter.Tendsto.pos_mul_atTop (hα_pos k) (hfreq k) hN_top
      refine hmul.congr' ?_
      filter_upwards [hN_top.eventually_gt_atTop 0] with m hm
      exact div_mul_cancel₀ _ hm.ne'
    have hshift_freq : ∀ k : Fin 3,
        Filter.Tendsto (fun m => (((n m k : ℝ) - 1) / (N m - 3))) Filter.atTop (nhds (α k)) := fun k => by
      have h1 : Filter.Tendsto (fun m => ((n m k : ℝ) / N m - (N m)⁻¹) / (1 - 3 * (N m)⁻¹))
          Filter.atTop (nhds (α k)) := by
        have hnum : Filter.Tendsto (fun m => (n m k : ℝ) / N m - (N m)⁻¹) Filter.atTop (nhds (α k - 0)) :=
          (hfreq k).sub (tendsto_inv_atTop_zero.comp hN_top)
        have hden : Filter.Tendsto (fun m => 1 - 3 * (N m)⁻¹) Filter.atTop (nhds (1 - 3 * 0)) :=
          (tendsto_const_nhds (x := (1 : ℝ))).sub
            ((tendsto_const_nhds (x := (3 : ℝ))).mul (tendsto_inv_atTop_zero.comp hN_top))
        have hq : Filter.Tendsto (fun m => ((n m k : ℝ) / N m - (N m)⁻¹) / (1 - 3 * (N m)⁻¹))
            Filter.atTop (nhds ((α k - 0) / (1 - 3 * 0))) := hnum.div hden (by norm_num)
        simpa using hq
      refine h1.congr' ?_
      filter_upwards [hN_top.eventually_gt_atTop 3] with m hm
      have hd : N m - 3 ≠ 0 := by linarith
      field_simp [(by linarith : (0 : ℝ) < N m).ne', hd]
    -- Show |trineM β - hStar * trineM b| ≤ (ε/2) * trineM b + tail bound
    by_cases hK_empty : K = ∅
    · -- Every point in D has |hFn x - hStar| < ε / 2!
      have hev : ∀ᶠ m in Filter.atTop,
          dist (trineM β (n m 0) (n m 1) (n m 2) / trineM b (n m 0) (n m 1) (n m 2)) hStar < ε := by
        filter_upwards [(hnk_top 0).eventually_ge_atTop 1, (hnk_top 1).eventually_ge_atTop 1,
          (hnk_top 2).eventually_ge_atTop 1] with m h0 h1 h2
        have hMb_pos : 0 < trineM b (n m 0) (n m 1) (n m 2) :=
          (trine_mean_estimator_physical_sec32 (β := b) (by linarith) (by linarith) (by linarith)).1
        have hdiff_le : |trineM β (n m 0) (n m 1) (n m 2) - hStar * trineM b (n m 0) (n m 1) (n m 2)| ≤
            (ε / 2) * trineM b (n m 0) (n m 1) (n m 2) + 0 := by
          refine trine_weighted_diff_le hb_nn hs0 h0 h1 h2 (by positivity) le_rfl fun r hr φ hφ => ?_
          have hWb_nn : 0 ≤ trineP r φ 0 ^ ((n m 0 : ℝ) + b - 1) * trineP r φ 1 ^ ((n m 1 : ℝ) + b - 1) *
              trineP r φ 2 ^ ((n m 2 : ℝ) + b - 1) :=
            mul_nonneg (mul_nonneg (Real.rpow_nonneg (trineP_nonneg hr.1 hr.2 0) _)
              (Real.rpow_nonneg (trineP_nonneg hr.1 hr.2 1) _))
              (Real.rpow_nonneg (trineP_nonneg hr.1 hr.2 2) _)
          have hnotK : (r, φ) ∉ K := by rw [hK_empty]; exact Set.notMem_empty _
          have hlt : |hFn (r, φ) - hStar| < ε / 2 := by
            by_contra hge; push Not at hge
            exact hnotK ⟨⟨hr, hφ⟩, hge⟩
          dsimp only [hFn, s] at hlt ⊢
          rw [show (trineP r φ 0 ^ ((n m 0 : ℝ) + b - 1) * trineP r φ 1 ^ ((n m 1 : ℝ) + b - 1) *
                trineP r φ 2 ^ ((n m 2 : ℝ) + b - 1)) *
                (trineP r φ 0 * trineP r φ 1 * trineP r φ 2) ^ (β - b) -
              hStar * (trineP r φ 0 ^ ((n m 0 : ℝ) + b - 1) * trineP r φ 1 ^ ((n m 1 : ℝ) + b - 1) *
                trineP r φ 2 ^ ((n m 2 : ℝ) + b - 1)) =
              (trineP r φ 0 ^ ((n m 0 : ℝ) + b - 1) * trineP r φ 1 ^ ((n m 1 : ℝ) + b - 1) *
                trineP r φ 2 ^ ((n m 2 : ℝ) + b - 1)) *
                ((trineP r φ 0 * trineP r φ 1 * trineP r φ 2) ^ (β - b) - hStar) by ring,
              abs_mul, abs_of_nonneg hWb_nn]
          have hmul_le := mul_le_mul_of_nonneg_left hlt.le hWb_nn
          linarith
        rw [add_zero] at hdiff_le
        rw [Real.dist_eq, show trineM β (n m 0) (n m 1) (n m 2) / trineM b (n m 0) (n m 1) (n m 2) - hStar =
            (trineM β (n m 0) (n m 1) (n m 2) - hStar * trineM b (n m 0) (n m 1) (n m 2)) /
              trineM b (n m 0) (n m 1) (n m 2) by field_simp [hMb_pos.ne'],
            abs_div, abs_of_pos hMb_pos, div_lt_iff₀ hMb_pos]
        exact hdiff_le.trans_lt (mul_lt_mul_of_pos_right (by linarith) hMb_pos)
      exact Filter.eventually_atTop.mp hev
    · -- Main case: K is nonempty compact subset of D, so max_K gFn < gStar strictly!
      have hK_ne : K.Nonempty := Set.nonempty_iff_ne_empty.mpr hK_empty
      rcases hK_comp.exists_isMaxOn hK_ne hg_cont.continuousOn with ⟨xM, hxM_mem, hxM_max⟩
      have hM_lt : gFn xM < gStar := by
        refine hg_strict xM hxM_mem.1 ?_
        by_contra hall; push Not at hall
        have hEq : hFn xM = hStar := by dsimp only [hFn, hStar]; rw [hall 0, hall 1, hall 2]
        have := hxM_mem.2; rw [hEq, sub_self, abs_zero] at this; linarith
      set M_max : ℝ := gFn xM
      have hM_nn : 0 ≤ M_max := by
        dsimp only [M_max, gFn]
        exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (trineP_nonneg hxM_mem.1.1.1 hxM_mem.1.1.2 0) _)
          (Real.rpow_nonneg (trineP_nonneg hxM_mem.1.1.1 hxM_mem.1.1.2 1) _))
          (Real.rpow_nonneg (trineP_nonneg hxM_mem.1.1.1 hxM_mem.1.1.2 2) _)
      set M_hi : ℝ := (2 * M_max + gStar) / 3
      set M_lo : ℝ := (M_max + 2 * gStar) / 3
      set M_mid : ℝ := (M_max + 5 * gStar) / 6
      have hM_hi_pos : 0 < M_hi := by dsimp only [M_hi]; linarith
      have hM_lo_pos : 0 < M_lo := by dsimp only [M_lo]; linarith
      have hM_lt_hi : M_max < M_hi := by dsimp only [M_hi]; linarith
      have hhi_lt_lo : M_hi < M_lo := by dsimp only [M_hi, M_lo]; linarith
      have hlo_lt_mid : M_lo < M_mid := by dsimp only [M_lo, M_mid]; linarith
      have hmid_lt_star : M_mid < gStar := by dsimp only [M_mid]; linarith
      -- Find interior point (r*, φ*) with trineP r* φ* = α and a positive-area box B ⊂ (0,1)×(0,2π)
      rcases interior_trine_polar hα_sum hα_sq with ⟨rS, φS, hrS0, hrS1, hφS0, hφS2pi, htrineS⟩
      set αMin : ℝ := min (α 0) (min (α 1) (α 2))
      have hαMin_pos : 0 < αMin := lt_min (hα_pos 0) (lt_min (hα_pos 1) (hα_pos 2))
      let U : Set (ℝ × ℝ) := {x | M_mid < gFn x ∧ αMin / 2 < trineP x.1 x.2 0 ∧
        αMin / 2 < trineP x.1 x.2 1 ∧ αMin / 2 < trineP x.1 x.2 2}
      have hU_open : IsOpen U :=
        (isOpen_lt continuous_const hg_cont).inter
          ((isOpen_lt continuous_const (hp_cont 0)).inter
            ((isOpen_lt continuous_const (hp_cont 1)).inter (isOpen_lt continuous_const (hp_cont 2))))
      have hU_mem : (rS, φS) ∈ U := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · have : gFn (rS, φS) = gStar := by dsimp only [gFn, gStar]; rw [htrineS 0, htrineS 1, htrineS 2]
          linarith
        · rw [htrineS 0]; have : αMin ≤ α 0 := min_le_left _ _; linarith
        · rw [htrineS 1]; have : αMin ≤ α 1 := (min_le_right _ _).trans (min_le_left _ _); linarith
        · rw [htrineS 2]; have : αMin ≤ α 2 := (min_le_right _ _).trans (min_le_right _ _); linarith
      rcases Metric.isOpen_iff.mp hU_open (rS, φS) hU_mem with ⟨η, hη_pos, hball⟩
      set ρ : ℝ := min ((1 - rS) / 2) (min ((2 * Real.pi - φS) / 2) (η / 2))
      have hρ_pos : 0 < ρ := lt_min (by linarith) (lt_min (by linarith) (by linarith))
      set r1 : ℝ := rS + ρ / 2
      set r2 : ℝ := rS + ρ
      set φ1 : ℝ := φS + ρ / 2
      set φ2 : ℝ := φS + ρ
      have hr1_pos : 0 < r1 := by dsimp only [r1]; linarith
      have hr12 : r1 < r2 := by dsimp only [r1, r2]; linarith
      have hr2_le : r2 ≤ 1 := by
        have : ρ ≤ (1 - rS) / 2 := min_le_left _ _
        dsimp only [r2]; linarith
      have hφ1_nn : 0 ≤ φ1 := by dsimp only [φ1]; linarith
      have hφ12 : φ1 < φ2 := by dsimp only [φ1, φ2]; linarith
      have hφ2_le : φ2 ≤ 2 * Real.pi := by
        have : ρ ≤ (2 * Real.pi - φS) / 2 := (min_le_right _ _).trans (min_le_left _ _)
        dsimp only [φ2]; linarith
      have hbox_U : ∀ r ∈ Set.Icc r1 r2, ∀ φ ∈ Set.Icc φ1 φ2, (r, φ) ∈ U := by
        intro r hr φ hφ
        refine hball ?_
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        have hρ_η : ρ ≤ η / 2 := (min_le_right _ _).trans (min_le_right _ _)
        dsimp only [r1, r2] at hr
        dsimp only [φ1, φ2] at hφ
        constructor
        · rw [Real.dist_eq, abs_lt]; dsimp only; constructor <;> linarith [hr.1, hr.2]
        · rw [Real.dist_eq, abs_lt]; dsimp only; constructor <;> linarith [hφ.1, hφ.2]
      -- Pick small threshold γ ∈ (0, 1) so min_k p_k < γ forces ∏ p_k^{q_k} ≤ M_hi
      -- Choose γ = min (1/2) (M_hi ^ (2 / αMin)) > 0; then for q_k ≥ αMin / 2 and p_k ≤ 1, p_k < γ ⇒ ∏ p_j^{q_j} ≤ γ^{αMin/2} ≤ M_hi!
      set γ : ℝ := min (1 / 2 : ℝ) (M_hi ^ (2 / αMin))
      have hγ_pos : 0 < γ := lt_min (by norm_num) (Real.rpow_pos_of_pos hM_hi_pos _)
      have hγ_le_half : γ ≤ 1 / 2 := min_le_left _ _
      have hγ_lt1 : γ < 1 := by linarith
      have hγ_pow : γ ^ (αMin / 2) ≤ M_hi := by
        have h1 : γ ≤ M_hi ^ (2 / αMin) := min_le_right _ _
        calc γ ^ (αMin / 2) ≤ (M_hi ^ (2 / αMin)) ^ (αMin / 2) :=
              Real.rpow_le_rpow hγ_pos.le h1 (by positivity)
          _ = M_hi ^ ((2 / αMin) * (αMin / 2)) := (Real.rpow_mul hM_hi_pos.le _ _).symm
          _ = M_hi := by rw [show (2 / αMin) * (αMin / 2) = 1 by field_simp [hαMin_pos.ne'], Real.rpow_one]
      -- Choose tolerance δ_freq > 0 so |q_k - α_k| < δ_freq guarantees:
      -- (1) q_k ≥ αMin / 2
      -- (2) on K with all p_k ≥ γ: ∏ p_k^{q_k} ≤ gFn(x) * γ^{-3 δ_freq} ≤ M_hi
      -- (3) on B (where all p_k ≥ αMin/2): ∏ p_k^{q_k} ≥ gFn(x) * (αMin/2)^{3 δ_freq} ≥ M_lo
      have hlogγ_neg : Real.log γ < 0 := Real.log_neg hγ_pos hγ_lt1
      set cB_p : ℝ := min (1 / 2 : ℝ) (αMin / 2)
      have hcB_p_pos : 0 < cB_p := lt_min (by norm_num) (by positivity)
      have hcB_p_lt1 : cB_p < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have hlogcB_neg : Real.log cB_p < 0 := Real.log_neg hcB_p_pos hcB_p_lt1
      have hhi_gap : 0 < M_hi - M_max := by linarith
      -- Find δ_hi > 0 such that γ ^ (-3 * δ_hi) * M_max ≤ M_hi (if M_max = 0 trivial; take M_max_pos = max M_max (M_hi/2))
      set M_ref : ℝ := max M_max (M_hi / 2)
      have hM_ref_pos : 0 < M_ref := lt_of_lt_of_le (by positivity) (le_max_right _ _)
      have hM_ref_lt : M_ref < M_hi := max_lt hM_lt_hi (by linarith)
      have hlog_hi : 0 < Real.log (M_hi / M_ref) := Real.log_pos (by rw [one_lt_div hM_ref_pos]; exact hM_ref_lt)
      have hlog_lo : 0 < Real.log (M_mid / M_lo) := Real.log_pos (by rw [one_lt_div hM_lo_pos]; exact hlo_lt_mid)
      set δ_f : ℝ := min (αMin / 2)
        (min (Real.log (M_hi / M_ref) / (3 * (-Real.log γ)))
             (Real.log (M_mid / M_lo) / (3 * (-Real.log cB_p))))
      have hδ_f_pos : 0 < δ_f :=
        lt_min (by positivity) (lt_min (div_pos hlog_hi (by linarith)) (div_pos hlog_lo (by linarith)))
      -- Geometric ratio M_hi / M_lo < 1 gives (M_hi / M_lo) ^ (N - 3) → 0
      set c_box_wt : ℝ := 2 * r1 * (r2 - r1) * ((φ2 - φ1) / (2 * Real.pi)) * (cB_p ^ (3 * b))
      have hc_box_pos : 0 < c_box_wt := by
        dsimp only [c_box_wt]
        have h1 : 0 < r2 - r1 := by linarith
        have h2 : 0 < (φ2 - φ1) / (2 * Real.pi) := div_pos (by linarith) (by positivity)
        have h3 : 0 < cB_p ^ (3 * b) := Real.rpow_pos_of_pos hcB_p_pos _
        positivity
      have hgeom : Filter.Tendsto (fun m => (2 / c_box_wt) * (M_hi / M_lo) ^ (N m - 3)) Filter.atTop (nhds 0) := by
        have hratio_lt1 : M_hi / M_lo < 1 := (div_lt_one hM_lo_pos).mpr hhi_lt_lo
        have hratio_pos : 0 < M_hi / M_lo := div_pos hM_hi_pos hM_lo_pos
        have hlog_neg : Real.log (M_hi / M_lo) < 0 := Real.log_neg hratio_pos hratio_lt1
        have hN3_top : Filter.Tendsto (fun m => N m - 3) Filter.atTop Filter.atTop :=
          hN_top.atTop_add tendsto_const_nhds
        have hpos_mul : Filter.Tendsto (fun m => (-Real.log (M_hi / M_lo)) * (N m - 3)) Filter.atTop Filter.atTop :=
          Filter.Tendsto.const_mul_atTop (by linarith) hN3_top
        have hmul_bot : Filter.Tendsto (fun m => Real.log (M_hi / M_lo) * (N m - 3)) Filter.atTop Filter.atBot :=
          (Filter.tendsto_neg_atTop_atBot.comp hpos_mul).congr fun m => by dsimp only [Function.comp_def]; ring
        have hexp_zero : Filter.Tendsto (fun m => Real.exp (Real.log (M_hi / M_lo) * (N m - 3))) Filter.atTop (nhds 0) :=
          Real.tendsto_exp_atBot.comp hmul_bot
        have hrpow_zero : Filter.Tendsto (fun m => (M_hi / M_lo) ^ (N m - 3)) Filter.atTop (nhds 0) :=
          hexp_zero.congr fun m => (Real.rpow_def_of_pos hratio_pos _).symm
        simpa using hrpow_zero.const_mul (2 / c_box_wt)
      have hev : ∀ᶠ m in Filter.atTop,
          dist (trineM β (n m 0) (n m 1) (n m 2) / trineM b (n m 0) (n m 1) (n m 2)) hStar < ε := by
        filter_upwards [(hnk_top 0).eventually_ge_atTop 1, (hnk_top 1).eventually_ge_atTop 1,
          (hnk_top 2).eventually_ge_atTop 1, hN_top.eventually_gt_atTop 4,
          (Metric.tendsto_atTop.mp (hshift_freq 0) δ_f hδ_f_pos |> fun ⟨M0, hM0⟩ =>
            Filter.eventually_atTop.mpr ⟨M0, hM0⟩),
          (Metric.tendsto_atTop.mp (hshift_freq 1) δ_f hδ_f_pos |> fun ⟨M1, hM1⟩ =>
            Filter.eventually_atTop.mpr ⟨M1, hM1⟩),
          (Metric.tendsto_atTop.mp (hshift_freq 2) δ_f hδ_f_pos |> fun ⟨M2, hM2⟩ =>
            Filter.eventually_atTop.mpr ⟨M2, hM2⟩),
          hgeom.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 2))]
          with m h0 h1 h2 hN4 hq0 hq1 hq2 hgeom_lt
        set N3 : ℝ := N m - 3
        have hN3_pos : 0 < N3 := by dsimp only [N3]; linarith
        let q : Fin 3 → ℝ := fun k => ((n m k : ℝ) - 1) / N3
        have hq_dist : ∀ k : Fin 3, |q k - α k| < δ_f := fun k => by
          fin_cases k
          · simpa [Real.dist_eq, q, N3] using hq0
          · simpa [Real.dist_eq, q, N3] using hq1
          · simpa [Real.dist_eq, q, N3] using hq2
        have hq_ge : ∀ k : Fin 3, αMin / 2 ≤ q k := fun k => by
          have h1 := (abs_lt.mp (hq_dist k)).1
          have h2 : δ_f ≤ αMin / 2 := min_le_left _ _
          have h3 : αMin ≤ α k := by
            fin_cases k
            · exact min_le_left _ _
            · exact (min_le_right _ _).trans (min_le_left _ _)
            · exact (min_le_right _ _).trans (min_le_right _ _)
          linarith
        have hq_nn : ∀ k : Fin 3, 0 ≤ q k := fun k => le_trans (by positivity) (hq_ge k)
        have hMb_pos : 0 < trineM b (n m 0) (n m 1) (n m 2) :=
          (trine_mean_estimator_physical_sec32 (β := b) (by linarith) (by linarith) (by linarith)).1
        -- Define Wb(r, φ) = p0^{n0+b-1} p1^{n1+b-1} p2^{n2+b-1}
        let Wb : ℝ → ℝ → ℝ := fun r φ =>
          trineP r φ 0 ^ ((n m 0 : ℝ) + b - 1) * trineP r φ 1 ^ ((n m 1 : ℝ) + b - 1) *
          trineP r φ 2 ^ ((n m 2 : ℝ) + b - 1)
        have hWb_cont : Continuous (Function.uncurry Wb) :=
          trine_weight_continuous _ _ _ (by linarith) (by linarith) (by linarith)
        have hWb_nn : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ φ : ℝ, 0 ≤ Wb r φ := fun r hr φ =>
          mul_nonneg (mul_nonneg (Real.rpow_nonneg (trineP_nonneg hr.1 hr.2 0) _)
            (Real.rpow_nonneg (trineP_nonneg hr.1 hr.2 1) _))
            (Real.rpow_nonneg (trineP_nonneg hr.1 hr.2 2) _)
        -- Helper: split Wb(r,φ) = (p0^{q0} p1^{q1} p2^{q2})^N3 * (p0 p1 p2)^b
        have hWb_split : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ φ : ℝ,
            Wb r φ = (trineP r φ 0 ^ q 0 * trineP r φ 1 ^ q 1 * trineP r φ 2 ^ q 2) ^ N3 *
              (trineP r φ 0 ^ b * trineP r φ 1 ^ b * trineP r φ 2 ^ b) := by
          intro r hr φ
          dsimp only [Wb]
          have hp_nn : ∀ k : Fin 3, 0 ≤ trineP r φ k := fun k => trineP_nonneg hr.1 hr.2 k
          rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg (hp_nn 0) _) (Real.rpow_nonneg (hp_nn 1) _))
                (Real.rpow_nonneg (hp_nn 2) _),
              Real.mul_rpow (Real.rpow_nonneg (hp_nn 0) _) (Real.rpow_nonneg (hp_nn 1) _),
              ← Real.rpow_mul (hp_nn 0), ← Real.rpow_mul (hp_nn 1), ← Real.rpow_mul (hp_nn 2)]
          have hqN : ∀ k : Fin 3, q k * N3 = (n m k : ℝ) - 1 := fun k =>
            div_mul_cancel₀ _ hN3_pos.ne'
          rw [hqN 0, hqN 1, hqN 2]
          have hrp_add : ∀ (k : Fin 3) (hk : 1 ≤ (n m k : ℝ)),
              trineP r φ k ^ ((n m k : ℝ) + b - 1) = trineP r φ k ^ ((n m k : ℝ) - 1) * trineP r φ k ^ b := by
            intro k hk
            by_cases hp0 : trineP r φ k = 0
            · by_cases hb0 : b = 0
              · rw [hb0, add_zero, Real.rpow_zero, mul_one]
              · have hb_pos : 0 < b := lt_of_le_of_ne hb_nn (Ne.symm hb0)
                rw [hp0, Real.zero_rpow (by linarith), Real.zero_rpow hb0, mul_zero]
            · rw [show (n m k : ℝ) + b - 1 = ((n m k : ℝ) - 1) + b by ring,
                  Real.rpow_add (lt_of_le_of_ne (hp_nn k) (Ne.symm hp0))]
          rw [hrp_add 0 h0, hrp_add 1 h1, hrp_add 2 h2]; ring
        -- Upper bound on Wb on K: Wb(r,φ) ≤ M_hi ^ N3
        have hWb_K_le : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
            (r, φ) ∈ K → Wb r φ ≤ M_hi ^ N3 := by
          intro r hr φ hφ hKmem
          have hp_nn : ∀ k : Fin 3, 0 ≤ trineP r φ k := fun k => trineP_nonneg hr.1 hr.2 k
          have hp_le1 : ∀ k : Fin 3, trineP r φ k ≤ 1 := fun k => trineP_le_one hr.1 hr.2 k
          have hbase_le : trineP r φ 0 ^ q 0 * trineP r φ 1 ^ q 1 * trineP r φ 2 ^ q 2 ≤ M_hi := by
            by_cases hsmall : trineP r φ 0 < γ ∨ trineP r φ 1 < γ ∨ trineP r φ 2 < γ
            · have hle1_pow : ∀ k : Fin 3, trineP r φ k ^ q k ≤ 1 := fun k =>
                Real.rpow_le_one (hp_nn k) (hp_le1 k) (hq_nn k)
              rcases hsmall with hs0' | hs1' | hs2'
              · calc trineP r φ 0 ^ q 0 * trineP r φ 1 ^ q 1 * trineP r φ 2 ^ q 2
                    ≤ trineP r φ 0 ^ q 0 * 1 * 1 := by
                      exact mul_le_mul (mul_le_mul_of_nonneg_left (hle1_pow 1) (Real.rpow_nonneg (hp_nn 0) _))
                        (hle1_pow 2) (Real.rpow_nonneg (hp_nn 2) _)
                        (mul_nonneg (Real.rpow_nonneg (hp_nn 0) _) zero_le_one)
                  _ = trineP r φ 0 ^ q 0 := by ring
                  _ ≤ γ ^ q 0 := Real.rpow_le_rpow (hp_nn 0) hs0'.le (hq_nn 0)
                  _ ≤ γ ^ (αMin / 2) := Real.rpow_le_rpow_of_exponent_ge hγ_pos hγ_lt1.le (hq_ge 0)
                  _ ≤ M_hi := hγ_pow
              · calc trineP r φ 0 ^ q 0 * trineP r φ 1 ^ q 1 * trineP r φ 2 ^ q 2
                    ≤ 1 * trineP r φ 1 ^ q 1 * 1 := by
                      exact mul_le_mul (mul_le_mul_of_nonneg_right (hle1_pow 0) (Real.rpow_nonneg (hp_nn 1) _))
                        (hle1_pow 2) (Real.rpow_nonneg (hp_nn 2) _)
                        (mul_nonneg zero_le_one (Real.rpow_nonneg (hp_nn 1) _))
                  _ = trineP r φ 1 ^ q 1 := by ring
                  _ ≤ γ ^ q 1 := Real.rpow_le_rpow (hp_nn 1) hs1'.le (hq_nn 1)
                  _ ≤ γ ^ (αMin / 2) := Real.rpow_le_rpow_of_exponent_ge hγ_pos hγ_lt1.le (hq_ge 1)
                  _ ≤ M_hi := hγ_pow
              · calc trineP r φ 0 ^ q 0 * trineP r φ 1 ^ q 1 * trineP r φ 2 ^ q 2
                    ≤ 1 * 1 * trineP r φ 2 ^ q 2 := by
                      exact mul_le_mul_of_nonneg_right
                        (mul_le_mul (hle1_pow 0) (hle1_pow 1) (Real.rpow_nonneg (hp_nn 1) _) zero_le_one)
                        (Real.rpow_nonneg (hp_nn 2) _)
                  _ = trineP r φ 2 ^ q 2 := by ring
                  _ ≤ γ ^ q 2 := Real.rpow_le_rpow (hp_nn 2) hs2'.le (hq_nn 2)
                  _ ≤ γ ^ (αMin / 2) := Real.rpow_le_rpow_of_exponent_ge hγ_pos hγ_lt1.le (hq_ge 2)
                  _ ≤ M_hi := hγ_pow
            · push Not at hsmall
              have hp_geγ : ∀ k : Fin 3, γ ≤ trineP r φ k := fun k => by
                fin_cases k; exact hsmall.1; exact hsmall.2.1; exact hsmall.2.2
              have hp_pos : ∀ k : Fin 3, 0 < trineP r φ k := fun k => lt_of_lt_of_le hγ_pos (hp_geγ k)
              have hratio_k : ∀ k : Fin 3, trineP r φ k ^ q k ≤ trineP r φ k ^ α k * γ ^ (-δ_f) := fun k => by
                have hdiff : q k - α k ≥ -δ_f := by linarith [(abs_lt.mp (hq_dist k)).1]
                have h1 : trineP r φ k ^ q k = trineP r φ k ^ α k * trineP r φ k ^ (q k - α k) := by
                  rw [← Real.rpow_add (hp_pos k)]; congr 1; ring
                have h2 : trineP r φ k ^ (q k - α k) ≤ trineP r φ k ^ (-δ_f) :=
                  Real.rpow_le_rpow_of_exponent_ge (hp_pos k) (hp_le1 k) hdiff
                have h3 : trineP r φ k ^ (-δ_f) ≤ γ ^ (-δ_f) := by
                  rw [Real.rpow_neg (hp_pos k).le, Real.rpow_neg hγ_pos.le]
                  exact inv_anti₀ (Real.rpow_pos_of_pos hγ_pos _) (Real.rpow_le_rpow hγ_pos.le (hp_geγ k) hδ_f_pos.le)
                rw [h1]
                exact mul_le_mul_of_nonneg_left (h2.trans h3) (Real.rpow_nonneg (hp_nn k) _)
              have hg_le : gFn (r, φ) ≤ M_ref := (hxM_max hKmem).trans (le_max_left _ _)
              have hfac_le : γ ^ (-δ_f) * γ ^ (-δ_f) * γ ^ (-δ_f) ≤ M_hi / M_ref := by
                rw [← Real.rpow_add hγ_pos, ← Real.rpow_add hγ_pos,
                    show -δ_f + -δ_f + -δ_f = -(3 * δ_f) by ring,
                    Real.rpow_def_of_pos hγ_pos, ← Real.exp_log (div_pos hM_hi_pos hM_ref_pos)]
                apply Real.exp_le_exp.mpr
                have hδ_hi : δ_f ≤ Real.log (M_hi / M_ref) / (3 * (-Real.log γ)) :=
                  (min_le_right _ _).trans (min_le_left _ _)
                have hmul := mul_le_mul_of_nonneg_right hδ_hi (by linarith : 0 ≤ 3 * (-Real.log γ))
                rw [div_mul_cancel₀ _ (by linarith : 3 * (-Real.log γ) ≠ 0)] at hmul
                linarith
              calc trineP r φ 0 ^ q 0 * trineP r φ 1 ^ q 1 * trineP r φ 2 ^ q 2
                  ≤ (trineP r φ 0 ^ α 0 * γ ^ (-δ_f)) * (trineP r φ 1 ^ α 1 * γ ^ (-δ_f)) *
                      (trineP r φ 2 ^ α 2 * γ ^ (-δ_f)) :=
                    mul_le_mul
                      (mul_le_mul (hratio_k 0) (hratio_k 1) (Real.rpow_nonneg (hp_nn 1) _)
                        (mul_nonneg (Real.rpow_nonneg (hp_nn 0) _) (Real.rpow_nonneg hγ_pos.le _)))
                      (hratio_k 2) (Real.rpow_nonneg (hp_nn 2) _)
                      (mul_nonneg (mul_nonneg (Real.rpow_nonneg (hp_nn 0) _) (Real.rpow_nonneg hγ_pos.le _))
                        (mul_nonneg (Real.rpow_nonneg (hp_nn 1) _) (Real.rpow_nonneg hγ_pos.le _)))
                _ = gFn (r, φ) * (γ ^ (-δ_f) * γ ^ (-δ_f) * γ ^ (-δ_f)) := by dsimp only [gFn]; ring
                _ ≤ M_ref * (M_hi / M_ref) :=
                    mul_le_mul hg_le hfac_le (by positivity) hM_ref_pos.le
                _ = M_hi := mul_div_cancel₀ _ hM_ref_pos.ne'
          rw [hWb_split r hr φ]
          have hb_le1 : trineP r φ 0 ^ b * trineP r φ 1 ^ b * trineP r φ 2 ^ b ≤ 1 := by
            have h1 : ∀ k : Fin 3, trineP r φ k ^ b ≤ 1 := fun k => Real.rpow_le_one (hp_nn k) (hp_le1 k) hb_nn
            exact (mul_le_mul (mul_le_mul (h1 0) (h1 1) (Real.rpow_nonneg (hp_nn 1) _) zero_le_one) (h1 2)
              (Real.rpow_nonneg (hp_nn 2) _) (by norm_num)).trans_eq (by ring)
          have hprod_q_nn : 0 ≤ trineP r φ 0 ^ q 0 * trineP r φ 1 ^ q 1 * trineP r φ 2 ^ q 2 :=
            mul_nonneg (mul_nonneg (Real.rpow_nonneg (hp_nn 0) _) (Real.rpow_nonneg (hp_nn 1) _))
              (Real.rpow_nonneg (hp_nn 2) _)
          have hpow_le : (trineP r φ 0 ^ q 0 * trineP r φ 1 ^ q 1 * trineP r φ 2 ^ q 2) ^ N3 ≤ M_hi ^ N3 :=
            Real.rpow_le_rpow hprod_q_nn hbase_le hN3_pos.le
          have hb_nn_prod : 0 ≤ trineP r φ 0 ^ b * trineP r φ 1 ^ b * trineP r φ 2 ^ b :=
            mul_nonneg (mul_nonneg (Real.rpow_nonneg (hp_nn 0) _) (Real.rpow_nonneg (hp_nn 1) _))
              (Real.rpow_nonneg (hp_nn 2) _)
          exact (mul_le_mul hpow_le hb_le1 hb_nn_prod (Real.rpow_nonneg hM_hi_pos.le _)).trans_eq (mul_one _)
        -- Lower bound on trineM b via positive-area box B: trineM b ≥ c_box_wt * M_lo ^ N3
        have hMb_low : c_box_wt * M_lo ^ N3 ≤ trineM b (n m 0) (n m 1) (n m 2) := by
          have hbox_low : ∀ r ∈ Set.Icc r1 r2, ∀ φ ∈ Set.Icc φ1 φ2,
              cB_p ^ (3 * b) * M_lo ^ N3 ≤ Wb r φ := by
            intro r hr φ hφ
            have hrD : r ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hr.1], by linarith [hr.2]⟩
            have hU := hbox_U r hr φ hφ
            have hp_ge : ∀ k : Fin 3, cB_p ≤ trineP r φ k := fun k => by
              have hle : cB_p ≤ αMin / 2 := min_le_right _ _
              fin_cases k
              · change cB_p ≤ trineP r φ 0; linarith [hU.2.1]
              · change cB_p ≤ trineP r φ 1; linarith [hU.2.2.1]
              · change cB_p ≤ trineP r φ 2; linarith [hU.2.2.2]
            have hp_pos : ∀ k : Fin 3, 0 < trineP r φ k := fun k => lt_of_lt_of_le hcB_p_pos (hp_ge k)
            have hp_le1 : ∀ k : Fin 3, trineP r φ k ≤ 1 := fun k => trineP_le_one hrD.1 hrD.2 k
            have hbase_ge : M_lo ≤ trineP r φ 0 ^ q 0 * trineP r φ 1 ^ q 1 * trineP r φ 2 ^ q 2 := by
              have hratio_k : ∀ k : Fin 3, trineP r φ k ^ α k * cB_p ^ δ_f ≤ trineP r φ k ^ q k := fun k => by
                have hdiff : q k - α k ≤ δ_f := by linarith [(abs_lt.mp (hq_dist k)).2]
                have h1 : trineP r φ k ^ q k = trineP r φ k ^ α k * trineP r φ k ^ (q k - α k) := by
                  rw [← Real.rpow_add (hp_pos k)]; congr 1; ring
                have h2 : trineP r φ k ^ δ_f ≤ trineP r φ k ^ (q k - α k) :=
                  Real.rpow_le_rpow_of_exponent_ge (hp_pos k) (hp_le1 k) hdiff
                have h3 : cB_p ^ δ_f ≤ trineP r φ k ^ δ_f :=
                  Real.rpow_le_rpow hcB_p_pos.le (hp_ge k) hδ_f_pos.le
                rw [h1]
                exact mul_le_mul_of_nonneg_left (h3.trans h2) (Real.rpow_nonneg (hp_pos k).le _)
              have hfac_ge : M_lo / M_mid ≤ cB_p ^ δ_f * cB_p ^ δ_f * cB_p ^ δ_f := by
                rw [← Real.rpow_add hcB_p_pos, ← Real.rpow_add hcB_p_pos,
                    show δ_f + δ_f + δ_f = 3 * δ_f by ring,
                    Real.rpow_def_of_pos hcB_p_pos, ← Real.exp_log (div_pos hM_lo_pos (by linarith : 0 < M_mid))]
                apply Real.exp_le_exp.mpr
                have hδ_lo : δ_f ≤ Real.log (M_mid / M_lo) / (3 * (-Real.log cB_p)) :=
                  (min_le_right _ _).trans (min_le_right _ _)
                have hmul := mul_le_mul_of_nonneg_right hδ_lo (by linarith : 0 ≤ 3 * (-Real.log cB_p))
                rw [div_mul_cancel₀ _ (by linarith : 3 * (-Real.log cB_p) ≠ 0),
                    Real.log_div (by linarith : 0 < M_mid).ne' hM_lo_pos.ne'] at hmul
                rw [Real.log_div hM_lo_pos.ne' (by linarith : 0 < M_mid).ne']
                linarith
              calc M_lo = M_mid * (M_lo / M_mid) := (mul_div_cancel₀ _ (by linarith : (0 : ℝ) < M_mid).ne').symm
                _ ≤ gFn (r, φ) * (cB_p ^ δ_f * cB_p ^ δ_f * cB_p ^ δ_f) :=
                    mul_le_mul hU.1.le hfac_ge (div_pos hM_lo_pos (by linarith)).le (by linarith [hU.1])
                _ = (trineP r φ 0 ^ α 0 * cB_p ^ δ_f) * (trineP r φ 1 ^ α 1 * cB_p ^ δ_f) *
                      (trineP r φ 2 ^ α 2 * cB_p ^ δ_f) := by dsimp only [gFn]; ring
                _ ≤ trineP r φ 0 ^ q 0 * trineP r φ 1 ^ q 1 * trineP r φ 2 ^ q 2 :=
                    mul_le_mul
                      (mul_le_mul (hratio_k 0) (hratio_k 1)
                        (mul_nonneg (Real.rpow_nonneg (hp_pos 1).le _) (Real.rpow_nonneg hcB_p_pos.le _))
                        (Real.rpow_nonneg (hp_pos 0).le _))
                      (hratio_k 2)
                      (mul_nonneg (Real.rpow_nonneg (hp_pos 2).le _) (Real.rpow_nonneg hcB_p_pos.le _))
                      (mul_nonneg (Real.rpow_nonneg (hp_pos 0).le _) (Real.rpow_nonneg (hp_pos 1).le _))
            have hb_ge : cB_p ^ (3 * b) ≤ trineP r φ 0 ^ b * trineP r φ 1 ^ b * trineP r φ 2 ^ b := by
              rw [show (3 * b : ℝ) = b + b + b by ring, Real.rpow_add hcB_p_pos, Real.rpow_add hcB_p_pos]
              exact mul_le_mul
                (mul_le_mul (Real.rpow_le_rpow hcB_p_pos.le (hp_ge 0) hb_nn)
                  (Real.rpow_le_rpow hcB_p_pos.le (hp_ge 1) hb_nn)
                  (Real.rpow_nonneg hcB_p_pos.le _) (Real.rpow_nonneg (hp_pos 0).le _))
                (Real.rpow_le_rpow hcB_p_pos.le (hp_ge 2) hb_nn)
                (Real.rpow_nonneg hcB_p_pos.le _)
                (mul_nonneg (Real.rpow_nonneg (hp_pos 0).le _) (Real.rpow_nonneg (hp_pos 1).le _))
            rw [hWb_split r hrD φ, mul_comm (cB_p ^ (3 * b))]
            exact mul_le_mul (Real.rpow_le_rpow hM_lo_pos.le hbase_ge hN3_pos.le) hb_ge
              (Real.rpow_nonneg hcB_p_pos.le _)
              (Real.rpow_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (hp_pos 0).le _)
                (Real.rpow_nonneg (hp_pos 1).le _)) (Real.rpow_nonneg (hp_pos 2).le _)) _)
          have hlow := trine_integral_pos_of_nonneg hWb_cont (fun r hr φ _ => hWb_nn r hr φ)
            hr1_pos hr12 hr2_le hφ1_nn hφ12 hφ2_le (mul_pos (Real.rpow_pos_of_pos hcB_p_pos _) (Real.rpow_pos_of_pos hM_lo_pos _))
            hbox_low
          dsimp only [c_box_wt]
          unfold trineM
          linarith
        -- Pointwise error bound everywhere on D: |Wb * hFn - hStar * Wb| ≤ (ε/2) * Wb + 2 * M_hi ^ N3
        have hh_le1 : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ φ : ℝ, 0 ≤ hFn (r, φ) ∧ hFn (r, φ) ≤ 1 := fun r hr φ => by
          have hp_nn : ∀ k : Fin 3, 0 ≤ trineP r φ k := fun k => trineP_nonneg hr.1 hr.2 k
          have hp_le1 : ∀ k : Fin 3, trineP r φ k ≤ 1 := fun k => trineP_le_one hr.1 hr.2 k
          have hprod_le1 : trineP r φ 0 * trineP r φ 1 * trineP r φ 2 ≤ 1 :=
            (mul_le_mul (mul_le_mul (hp_le1 0) (hp_le1 1) (hp_nn 1) zero_le_one) (hp_le1 2)
              (hp_nn 2) (by norm_num)).trans_eq (by ring)
          exact ⟨Real.rpow_nonneg (mul_nonneg (mul_nonneg (hp_nn 0) (hp_nn 1)) (hp_nn 2)) _,
            Real.rpow_le_one (mul_nonneg (mul_nonneg (hp_nn 0) (hp_nn 1)) (hp_nn 2)) hprod_le1 hs0⟩
        have hhStar_le1 : 0 ≤ hStar ∧ hStar ≤ 1 := by
          have hα_le1 : ∀ k : Fin 3, α k ≤ 1 := fun k =>
            (Finset.single_le_sum (fun j _ => (hα_pos j).le) (Finset.mem_univ k)).trans_eq hα_sum
          have hprod_le1 : α 0 * α 1 * α 2 ≤ 1 :=
            (mul_le_mul (mul_le_mul (hα_le1 0) (hα_le1 1) (hα_pos 1).le zero_le_one) (hα_le1 2)
              (hα_pos 2).le (by norm_num)).trans_eq (by ring)
          exact ⟨Real.rpow_nonneg (mul_nonneg (mul_nonneg (hα_pos 0).le (hα_pos 1).le) (hα_pos 2).le) _,
            Real.rpow_le_one (mul_nonneg (mul_nonneg (hα_pos 0).le (hα_pos 1).le) (hα_pos 2).le) hprod_le1 hs0⟩
        have hbound_pt : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
            |Wb r φ * hFn (r, φ) - hStar * Wb r φ| ≤ (ε / 2) * Wb r φ + 2 * M_hi ^ N3 := by
          intro r hr φ hφ
          rw [show Wb r φ * hFn (r, φ) - hStar * Wb r φ = Wb r φ * (hFn (r, φ) - hStar) by ring,
              abs_mul, abs_of_nonneg (hWb_nn r hr φ)]
          by_cases hmemK : (r, φ) ∈ K
          · have hdiff2 : |hFn (r, φ) - hStar| ≤ 2 := by
              rw [abs_le]; constructor <;> linarith [(hh_le1 r hr φ).1, (hh_le1 r hr φ).2, hhStar_le1.1, hhStar_le1.2]
            have h1 : Wb r φ * |hFn (r, φ) - hStar| ≤ M_hi ^ N3 * 2 :=
              mul_le_mul (hWb_K_le r hr φ hφ hmemK) hdiff2 (abs_nonneg _) (Real.rpow_nonneg hM_hi_pos.le _)
            linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ ε / 2) (hWb_nn r hr φ)]
          · have hlt : |hFn (r, φ) - hStar| < ε / 2 := by
              by_contra hge; push Not at hge; exact hmemK ⟨⟨hr, hφ⟩, hge⟩
            have hmul_le := mul_le_mul_of_nonneg_left hlt.le (hWb_nn r hr φ)
            have htail_nn : 0 ≤ 2 * M_hi ^ N3 := by positivity
            linarith
        have hdiff_le : |trineM β (n m 0) (n m 1) (n m 2) - hStar * trineM b (n m 0) (n m 1) (n m 2)| ≤
            (ε / 2) * trineM b (n m 0) (n m 1) (n m 2) + 2 * M_hi ^ N3 :=
          trine_weighted_diff_le hb_nn hs0 h0 h1 h2 (by positivity) (by positivity) hbound_pt
        have htail_le : 2 * M_hi ^ N3 / trineM b (n m 0) (n m 1) (n m 2) < ε / 2 := by
          have h1 : 2 * M_hi ^ N3 / trineM b (n m 0) (n m 1) (n m 2) ≤
              2 * M_hi ^ N3 / (c_box_wt * M_lo ^ N3) :=
            div_le_div_of_nonneg_left (by positivity) (mul_pos hc_box_pos (Real.rpow_pos_of_pos hM_lo_pos _)) hMb_low
          have h2 : 2 * M_hi ^ N3 / (c_box_wt * M_lo ^ N3) = (2 / c_box_wt) * (M_hi / M_lo) ^ N3 := by
            rw [Real.div_rpow hM_hi_pos.le hM_lo_pos.le]
            field_simp [hc_box_pos.ne', (Real.rpow_pos_of_pos hM_lo_pos _).ne']
          linarith [hgeom_lt]
        rw [Real.dist_eq, show trineM β (n m 0) (n m 1) (n m 2) / trineM b (n m 0) (n m 1) (n m 2) - hStar =
            (trineM β (n m 0) (n m 1) (n m 2) - hStar * trineM b (n m 0) (n m 1) (n m 2)) /
              trineM b (n m 0) (n m 1) (n m 2) by field_simp [hMb_pos.ne'],
            abs_div, abs_of_pos hMb_pos]
        have hdiv_le : |trineM β (n m 0) (n m 1) (n m 2) - hStar * trineM b (n m 0) (n m 1) (n m 2)| /
            trineM b (n m 0) (n m 1) (n m 2) ≤
            ε / 2 + 2 * M_hi ^ N3 / trineM b (n m 0) (n m 1) (n m 2) := by
          rw [div_le_iff₀ hMb_pos, add_mul, div_mul_cancel₀ _ hMb_pos.ne']
          exact hdiff_le
        linarith
      exact Filter.eventually_atTop.mp hev

/-- **Sec. 3.2 (Eq. 43 — Rigorous Large-`N` Exponential Asymptotic for Classical Dirichlet and
Quantum Trine Moments)**:
For EVERY real `β ≥ 0` (letting `b := (⌊β⌋ : ℝ)` so `0 ≤ β - b < 1`):
1. **Classical Dirichlet moments (Eq. 43 via Bohr–Mollerup log-convexity of `Γ`)**:
   for every strictly positive probability vector `α : Fin 3 → ℝ` (`∑ α = 1`) and every count
   sequence `n : ℕ → Fin 3 → ℕ` with `N m = ∑ k, n m k → ∞` and `(n m k : ℝ) / N m → α k`,
   `classicalMoment β (n m) / classicalMoment b (n m) → (α 0 * α 1 * α 2) ^ (β - b)`;
2. **Actual Quantum Trine Moments on the Bloch Disk (Eq. 43)**:
   whenever additionally `∑ k, α k ^ 2 < 1/2` (strictly inside the quantum trine disk), the exact
   trine integral ratio converges to the same limit:
   `trineM β (n m 0) (n m 1) (n m 2) / trineM b (n m 0) (n m 1) (n m 2) → (α 0 * α 1 * α 2) ^ (β - b)`. -/
public theorem eq43_largeN_exponential_interpolation {β : ℝ} (hβ : 0 ≤ β) :
    let b : ℝ := (⌊β⌋ : ℝ)
    (∀ (α : Fin 3 → ℝ), (∀ k, 0 < α k) → ∑ k : Fin 3, α k = 1 →
      ∀ (n : ℕ → Fin 3 → ℕ),
        Filter.Tendsto (fun m => ((∑ k : Fin 3, n m k : ℕ) : ℝ)) Filter.atTop Filter.atTop →
        (∀ k : Fin 3, Filter.Tendsto (fun m => (n m k : ℝ) / ((∑ j : Fin 3, n m j : ℕ) : ℝ))
          Filter.atTop (nhds (α k))) →
        Filter.Tendsto (fun m => classicalMoment β (n m) / classicalMoment b (n m)) Filter.atTop
          (nhds ((α 0 * α 1 * α 2) ^ (β - b)))) ∧
    (∀ (α : Fin 3 → ℝ), (∀ k, 0 < α k) → ∑ k : Fin 3, α k = 1 → ∑ k : Fin 3, α k ^ 2 < 1 / 2 →
      ∀ (n : ℕ → Fin 3 → ℕ),
        Filter.Tendsto (fun m => ((∑ k : Fin 3, n m k : ℕ) : ℝ)) Filter.atTop Filter.atTop →
        (∀ k : Fin 3, Filter.Tendsto (fun m => (n m k : ℝ) / ((∑ j : Fin 3, n m j : ℕ) : ℝ))
          Filter.atTop (nhds (α k))) →
        Filter.Tendsto (fun m => trineM β (n m 0) (n m 1) (n m 2) / trineM b (n m 0) (n m 1) (n m 2))
          Filter.atTop (nhds ((α 0 * α 1 * α 2) ^ (β - b)))) :=
  ⟨eq43_classical_dirichlet hβ, eq43_quantum_trine hβ⟩

/-! ### Part 6: Confirmed Errata `e001`–`e002` -/

/-- **Confirmed Erratum `e001` (Sec. 2.2, Eq. 12, p. 6)**:
Eq. (12) prints `M_β(n_1, ..., n_K) = 2 ∏_k Γ(n_k + β) / Γ(N + K(β - 1))`, replacing the true
Dirichlet denominator `Γ(N + Kβ)` by `Γ(N + K(β - 1))`.
1. At `K = 3, N = 1, β = 1, n = (1, 0, 0)`, the printed formula gives `2 Γ(2)Γ(1)Γ(1)/Γ(1) = 2`,
   whereas the true classical Dirichlet integral is `2 Γ(2)Γ(1)Γ(1)/Γ(4) = 1/3 ≠ 2`;
2. Plugging printed Eq. (12) into Eq. (11) produces `(n_k + β)/(N + K(β - 1))`, whose sum over
   `k` equals `(N + Kβ)/(N + K(β - 1)) > 1` for every `K ≥ 1, β > 1`, contradicting Eq. (13)
   and probability normalization `∑ p̂_k = 1`. -/
public theorem erratum_e001_classical_moment_gamma_denom :
    let printedM12 : ∀ {K : ℕ}, ℝ → (Fin K → ℕ) → ℝ := fun {K} β n =>
      2 * (∏ k : Fin K, Real.Gamma ((n k : ℝ) + β)) /
        Real.Gamma (((∑ k : Fin K, n k : ℕ) : ℝ) + (K : ℝ) * (β - 1))
    (printedM12 (K := 3) 1 ![1, 0, 0] = 2 ∧
     classicalMoment (K := 3) 1 ![1, 0, 0] = 1 / 3 ∧
     (2 : ℝ) ≠ 1 / 3) ∧
    (∀ {K : ℕ}, 1 ≤ K → ∀ {β : ℝ}, 1 < β → ∀ (n : Fin K → ℕ),
      let N := ∑ k : Fin K, n k
      (∀ k : Fin K, printedM12 β (Function.update n k (n k + 1)) / printedM12 β n =
        ((n k : ℝ) + β) / ((N : ℝ) + (K : ℝ) * (β - 1))) ∧
      (∑ k : Fin K, ((n k : ℝ) + β) / ((N : ℝ) + (K : ℝ) * (β - 1)) =
        ((N : ℝ) + (K : ℝ) * β) / ((N : ℝ) + (K : ℝ) * (β - 1))) ∧
      (1 < ((N : ℝ) + (K : ℝ) * β) / ((N : ℝ) + (K : ℝ) * (β - 1)))) := by
  intro printedM12
  refine ⟨⟨?_, ?_, by norm_num⟩, ?_⟩
  · dsimp only [printedM12]
    simp only [Fin.prod_univ_three, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Nat.cast_one, Nat.cast_zero,
      sub_self, mul_zero, add_zero, zero_add]
    have hG2 : Real.Gamma 2 = 1 := by
      rw [show (2 : ℝ) = (1 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num
    rw [show (1 : ℝ) + 1 = 2 by norm_num, hG2, Real.Gamma_one]; norm_num
  · unfold classicalMoment
    simp only [Fin.prod_univ_three, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Nat.cast_one, Nat.cast_zero,
      Nat.cast_ofNat, add_zero, zero_add]
    have hG2 : Real.Gamma 2 = 1 := by
      rw [show (2 : ℝ) = (1 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num
    have hG4 : Real.Gamma 4 = 6 := by
      rw [show (4 : ℝ) = (3 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num [Nat.factorial]
    rw [show (1 : ℝ) + 1 = 2 by norm_num, show (1 : ℝ) + 3 * 1 = 4 by norm_num, hG2, Real.Gamma_one, hG4]
    norm_num
  · intro K hK β hβ n N
    have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
    have hden_pos : 0 < (N : ℝ) + (K : ℝ) * (β - 1) := by
      have : 0 < β - 1 := by linarith
      positivity
    refine ⟨fun k => ?_, ?_, ?_⟩
    · dsimp only [printedM12]
      have hsum_upd : ∑ j : Fin K, Function.update n k (n k + 1) j = N + 1 := by
        have h1 := Finset.add_sum_erase Finset.univ (Function.update n k (n k + 1)) (Finset.mem_univ k)
        have h2 := Finset.add_sum_erase Finset.univ n (Finset.mem_univ k)
        have heq : ∑ x ∈ Finset.univ.erase k, Function.update n k (n k + 1) x =
            ∑ x ∈ Finset.univ.erase k, n x :=
          Finset.sum_congr rfl fun x hx => Function.update_of_ne (Finset.ne_of_mem_erase hx) _ _
        rw [Function.update_self, heq] at h1
        dsimp only [N]; omega
      have hprod_upd : ∏ j : Fin K, Real.Gamma (((Function.update n k (n k + 1) j : ℕ) : ℝ) + β) =
          ((n k : ℝ) + β) * ∏ j : Fin K, Real.Gamma ((n j : ℝ) + β) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
            ← Finset.mul_prod_erase Finset.univ (fun j => Real.Gamma ((n j : ℝ) + β)) (Finset.mem_univ k)]
        have heq : ∏ x ∈ Finset.univ.erase k, Real.Gamma (((Function.update n k (n k + 1) x : ℕ) : ℝ) + β) =
            ∏ x ∈ Finset.univ.erase k, Real.Gamma ((n x : ℝ) + β) :=
          Finset.prod_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
        rw [Function.update_self, Nat.cast_add, Nat.cast_one, add_right_comm,
            Real.Gamma_add_one (by linarith [Nat.cast_nonneg (α := ℝ) (n k)]), heq, mul_assoc]
      have hgam_den : Real.Gamma (((N + 1 : ℕ) : ℝ) + (K : ℝ) * (β - 1)) =
          ((N : ℝ) + (K : ℝ) * (β - 1)) * Real.Gamma ((N : ℝ) + (K : ℝ) * (β - 1)) := by
        rw [Nat.cast_add, Nat.cast_one, add_right_comm, Real.Gamma_add_one hden_pos.ne']
      have hprod_pos : 0 < ∏ j : Fin K, Real.Gamma ((n j : ℝ) + β) :=
        Finset.prod_pos fun j _ => Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) (n j)])
      have hgam_pos : 0 < Real.Gamma ((N : ℝ) + (K : ℝ) * (β - 1)) := Real.Gamma_pos_of_pos hden_pos
      rw [hsum_upd, hprod_upd, hgam_den]
      change (2 * (((n k : ℝ) + β) * ∏ j, Real.Gamma ((n j : ℝ) + β)) /
          (((N : ℝ) + (K : ℝ) * (β - 1)) * Real.Gamma ((N : ℝ) + (K : ℝ) * (β - 1)))) /
        (2 * (∏ j, Real.Gamma ((n j : ℝ) + β)) / Real.Gamma ((N : ℝ) + (K : ℝ) * (β - 1))) = _
      field_simp [hprod_pos.ne', hgam_pos.ne', hden_pos.ne']
    · rw [← Finset.sum_div, Finset.sum_add_distrib, ← Nat.cast_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    · rw [one_lt_div hden_pos]; linarith

/-- **Confirmed Erratum `e002` (Sec. 3.2, Eq. 29, p. 11)**:
Eq. (29) writes the polar trine moment with a constant prefactor `2 / 27` in front of
`∫_0^1 dr r ∫_0^{2π} (dφ / 2π) ∏_{k=1}^3 [1 + r cos(φ - φ_k)]^{n_k + β - 1}`, instead of
`2 / 3^{N + 3(β - 1)}`. At `β = 1, n_1 = n_2 = n_3 = 0`, printed Eq. (29) evaluates to `1 / 27`,
contradicting the normalization `M_1(0, 0, 0) = 1` stated on pp. 10–11 (Eq. 34). -/
public theorem erratum_e002_polar_moment_prefactor :
    ((2 / 27 : ℝ) * ∫ r in (0 : ℝ)..1, r *
      ((1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi),
        (1 + r * Real.cos φ) ^ ((0 : ℝ) + 1 - 1) *
        (1 + r * Real.cos (φ - 2 * Real.pi / 3)) ^ ((0 : ℝ) + 1 - 1) *
        (1 + r * Real.cos (φ - 4 * Real.pi / 3)) ^ ((0 : ℝ) + 1 - 1))) = 1 / 27 ∧
    trineM 1 0 0 0 = 1 ∧
    (1 / 27 : ℝ) ≠ 1 := by
  refine ⟨?_, ?_, by norm_num⟩
  · simp only [add_sub_cancel_right, Real.rpow_zero, mul_one, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul]
    have h1 : (1 / (2 * Real.pi)) * (2 * Real.pi) = 1 := by field_simp [Real.pi_pos.ne']
    simp_rw [h1, mul_one, integral_id]
    norm_num
  · rw [trineM1_eq_trineM]
    exact trine_moments_symmetry_and_recurrences_sec32.2.1.1

end QatlibQuantumMeasurement.Papers.NgTrine12

