module

public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import QatlibQuantumMeasurement.Papers.EntSecant13.BosonicW

@[expose] public section

/-!
# Exact symmetric rank `L` of the bosonic W monomial (`EntSecant13`)

Section 7.1.3 of Sawicki–Tsanov (arXiv:1302.4459v1) asserts that the bosonic W-type monomial
`v₁ vₙ^(L-1)` has border rank two and exact symmetric (Veronese) rank `L` (citing Carlini–
Catalisano–Geramita, Theorem 5.4). Together with `BosonicW`, this module completes the exact
rank assertion for every `L = 3 + k` and single-particle dimension `n ≥ 2`:

1. **Upper bound (`bosonW_rankAtMost`)**: an explicit `L`-term Veronese decomposition using
   the `L`-th roots of unity `ζ^j`, summing `L⁻¹ ζ⁻ʲ (e₀ + ζʲ e₁)^L = bosonW`.
2. **Lower bound (`bosonW_not_rankAtMost_pred`)**: an elementary polynomial evaluation argument
   ruling out every `(L - 1)`-term Veronese decomposition by matching the binary excitation
   coordinates `m = 0, 1, ..., L`.
-/

namespace QatlibQuantumMeasurement.Papers.EntSecant13

open scoped BigOperators
open Polynomial

/-- Evaluation of `bosonW` on binary coordinate strings supported in `{e₀, e₁}`: it equals `1`
if and only if exactly one particle is in state `e₁`, and `0` otherwise. -/
private theorem bosonW_apply_binary {k n : ℕ} (hn : 2 ≤ n) (x : Fin (3 + k) → Fin n)
    (hbin : ∀ i : Fin (3 + k), x i = Fin.castLE hn 0 ∨ x i = Fin.castLE hn 1) :
    bosonW hn x =
      if (Finset.univ.filter (fun i : Fin (3 + k) => x i = Fin.castLE hn 1)).card = 1
      then 1 else 0 := by
  let e0 : Fin n := Fin.castLE hn 0
  let e1 : Fin n := Fin.castLE hn 1
  have he01 : e0 ≠ e1 := by
    intro h
    have hv := congrArg Fin.val h
    simp [e0, e1] at hv
  let S := Finset.univ.filter (fun i : Fin (3 + k) => x i = e1)
  rw [bosonW_apply]
  by_cases hcard : S.card = 1
  · rw [ite_eq_left hcard]
    rcases Finset.card_eq_one.mp hcard with ⟨i0, hi0⟩
    have hxi0 : x i0 = e1 := by
      have hm : i0 ∈ S := by rw [hi0]; simp
      exact (Finset.mem_filter.mp hm).2
    have hxother : ∀ i : Fin (3 + k), i ≠ i0 → x i = e0 := by
      intro i hi
      rcases hbin i with h0 | h1
      · exact h0
      · exfalso
        have hm : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩
        rw [hi0, Finset.mem_singleton] at hm
        exact hi hm
    rw [Finset.sum_eq_single i0]
    · apply Finset.prod_eq_one
      intro i _
      by_cases hi : i = i0
      · subst hi; simp [basisVectorN, hxi0, e1]
      · simp [hi, basisVectorN, hxother i hi, e0]
    · intro j _ hj
      apply Finset.prod_eq_zero (Finset.mem_univ i0)
      have hne : i0 ≠ j := Ne.symm hj
      simp [hne, basisVectorN, hxi0, he01.symm, e0]
    · intro h
      exact absurd (Finset.mem_univ i0) h
  · rw [ite_eq_right hcard]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hxj : x j = e1
    · have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hxj⟩
      have hex : ∃ i ∈ S, i ≠ j := by
        by_contra hall
        push Not at hall
        apply hcard
        have hSeq : S = {j} := by
          ext i
          simp only [Finset.mem_singleton]
          exact ⟨fun hi => hall i hi, fun hi => hi ▸ hjS⟩
        rw [hSeq, Finset.card_singleton]
      rcases hex with ⟨i, hiS, hij⟩
      have hxi : x i = e1 := (Finset.mem_filter.mp hiS).2
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [hij, basisVectorN, hxi, he01.symm, e0]
    · apply Finset.prod_eq_zero (Finset.mem_univ j)
      simp [basisVectorN, hxj, e1]

/-- **Upper bound for exact bosonic rank:** for every `L = 3 + k` and `n ≥ 2`, `bosonW` is a sum
of `3 + k` Veronese generators built from the `(3 + k)`-th roots of unity. -/
public theorem bosonW_rankAtMost {k n : ℕ} (hn : 2 ≤ n) :
    RankAtMost (bosonCone (3 + k) n) (3 + k) (bosonW hn) := by
  let L : ℕ := 3 + k
  have hL0 : L ≠ 0 := by omega
  have hL1 : 1 < L := by omega
  let e0 : Fin n := Fin.castLE hn 0
  let e1 : Fin n := Fin.castLE hn 1
  have he01 : e0 ≠ e1 := by
    intro h
    have hv := congrArg Fin.val h
    simp [e0, e1] at hv
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (L : ℂ))
  have hζ : IsPrimitiveRoot ζ L := Complex.isPrimitiveRoot_exp L hL0
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hL0
  let f : Fin L → BosonTensor L n := fun j =>
    ((L : ℂ)⁻¹ * (ζ ^ j.val)⁻¹) •
      bosonPower (fun z => basisVectorN e0 z + (ζ ^ j.val) * basisVectorN e1 z)
  refine ⟨f, ?_, ?_⟩
  · intro j
    exact ⟨(L : ℂ)⁻¹ * (ζ ^ j.val)⁻¹,
      fun z => basisVectorN e0 z + (ζ ^ j.val) * basisVectorN e1 z, rfl⟩
  · funext x
    simp only [Finset.sum_apply, f, Pi.smul_apply, smul_eq_mul, bosonPower]
    by_cases hbin : ∀ i : Fin L, x i = e0 ∨ x i = e1
    · rw [bosonW_apply_binary hn x hbin]
      let S := Finset.univ.filter (fun i : Fin L => x i = e1)
      let r : ℕ := S.card
      have hrle : r ≤ L := by
        simpa [L, r] using Finset.card_le_univ S
      have hprod (j : Fin L) :
          (∏ i : Fin L, (basisVectorN e0 (x i) + ζ ^ j.val * basisVectorN e1 (x i))) =
            (ζ ^ j.val) ^ r := by
        have hfac (i : Fin L) :
            basisVectorN e0 (x i) + ζ ^ j.val * basisVectorN e1 (x i) =
              if x i = e1 then ζ ^ j.val else 1 := by
          rcases hbin i with h0 | h1
          · simp [h0, basisVectorN, he01]
          · simp [h1, basisVectorN, he01.symm]
        simp_rw [hfac]
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
      simp_rw [hprod]
      have hpull :
          ∑ j : Fin L, (L : ℂ)⁻¹ * (ζ ^ j.val)⁻¹ * (ζ ^ j.val) ^ r =
            (L : ℂ)⁻¹ * ∑ j ∈ Finset.range L, (ζ ^ j)⁻¹ * (ζ ^ j) ^ r := by
        rw [← Fin.sum_univ_eq_sum_range (fun j => (ζ ^ j)⁻¹ * (ζ ^ j) ^ r), Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      rw [hpull]
      change (L : ℂ)⁻¹ * ∑ j ∈ Finset.range L, (ζ ^ j)⁻¹ * (ζ ^ j) ^ r =
        if r = 1 then 1 else 0
      by_cases hr1 : r = 1
      · rw [hr1]
        simp only [pow_one, ↓reduceIte]
        have h1 : ∀ j ∈ Finset.range L, (ζ ^ j)⁻¹ * ζ ^ j = 1 := fun j _ =>
          inv_mul_cancel₀ (pow_ne_zero j hζ0)
        rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hL0)
      · rw [ite_eq_right hr1]
        have hsum0 : ∑ j ∈ Finset.range L, (ζ ^ j)⁻¹ * (ζ ^ j) ^ r = 0 := by
          cases hr : r with
          | zero =>
            have hrew : ∀ j ∈ Finset.range L, (ζ ^ j)⁻¹ * (ζ ^ j) ^ 0 = (ζ⁻¹) ^ j := by
              intro j _
              rw [pow_zero, mul_one, inv_pow]
            rw [Finset.sum_congr rfl hrew]
            have hne1 : ζ⁻¹ ≠ 1 := by
              intro h
              apply hζ.ne_one hL1
              have := congrArg Inv.inv h
              simpa using this
            rw [geom_sum_eq hne1 L, inv_pow, hζ.pow_eq_one, inv_one, sub_self, zero_div]
          | succ m =>
            have hm0 : m ≠ 0 := by omega
            have hmlt : m < L := by omega
            have hrew : ∀ j ∈ Finset.range L,
                (ζ ^ j)⁻¹ * (ζ ^ j) ^ (m + 1) = (ζ ^ m) ^ j := by
              intro j _
              rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero j hζ0), one_mul,
                ← pow_mul, ← pow_mul, mul_comm]
            rw [Finset.sum_congr rfl hrew]
            have hne1 : ζ ^ m ≠ 1 := hζ.pow_ne_one_of_pos_of_lt hm0 hmlt
            rw [geom_sum_eq hne1 L, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow,
              sub_self, zero_div]
        rw [hsum0, mul_zero]
    · push Not at hbin
      rcases hbin with ⟨i0, hi00, hi01⟩
      have hlhs : ∑ j : Fin L, (L : ℂ)⁻¹ * (ζ ^ j.val)⁻¹ *
          ∏ i : Fin L, (basisVectorN e0 (x i) + ζ ^ j.val * basisVectorN e1 (x i)) = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        have hp0 : ∏ i : Fin L, (basisVectorN e0 (x i) + ζ ^ j.val * basisVectorN e1 (x i)) = 0 := by
          apply Finset.prod_eq_zero (Finset.mem_univ i0)
          simp [basisVectorN, hi00, hi01]
        rw [hp0, mul_zero]
      have hrhs : bosonW hn x = 0 := by
        rw [bosonW_apply]
        apply Finset.sum_eq_zero
        intro j _
        apply Finset.prod_eq_zero (Finset.mem_univ i0)
        by_cases h : i0 = j <;> simp [h, basisVectorN, hi00, hi01, e0, e1]
      rw [hlhs, hrhs]

/-- Moment-to-polynomial identity: if weighted powers `∑ j ∈ A, w j * (lam j)^m` equal `δ_{m, 1}`
for every `m ≤ D` (with `1 ≤ D`), then `∑ j ∈ A, w j * P.eval (lam j) = P.coeff 1` for every
polynomial `P` of degree at most `D`. -/
private theorem sum_eval_eq_coeff_one {ι : Type*} (A : Finset ι) (w lam : ι → ℂ) (D : ℕ)
    (hD : 1 ≤ D)
    (hmom : ∀ m : ℕ, m ≤ D → ∑ j ∈ A, w j * (lam j) ^ m = if m = 1 then 1 else 0)
    (P : ℂ[X]) (hdeg : P.natDegree ≤ D) :
    ∑ j ∈ A, w j * P.eval (lam j) = P.coeff 1 := by
  have hlt : P.natDegree < D + 1 := Nat.lt_succ_of_le hdeg
  have heval (j : ι) :
      w j * P.eval (lam j) = ∑ m ∈ Finset.range (D + 1), P.coeff m * (w j * (lam j) ^ m) := by
    rw [Polynomial.eval_eq_sum_range' hlt, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    ring
  simp_rw [heval]
  rw [Finset.sum_comm]
  have hterm (m : ℕ) (hm : m ∈ Finset.range (D + 1)) :
      ∑ j ∈ A, P.coeff m * (w j * (lam j) ^ m) = if m = 1 then P.coeff 1 else 0 := by
    rw [← Finset.mul_sum, hmom m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))]
    split_ifs with hm1
    · subst hm1; ring
    · ring
  rw [Finset.sum_congr rfl hterm]
  rw [Finset.sum_eq_single 1]
  · simp
  · intro m _ hm1; simp [hm1]
  · intro h1
    exact absurd (Finset.mem_range.mpr (by omega)) h1

/-- **Lower bound for exact bosonic rank:** for every `L = 3 + k` and `n ≥ 2`, `bosonW` admits no
`(2 + k)`-term Veronese decomposition. -/
public theorem bosonW_not_rankAtMost_pred {k n : ℕ} (hn : 2 ≤ n) :
    ¬ RankAtMost (bosonCone (3 + k) n) (2 + k) (bosonW hn) := by
  rintro ⟨f, hf, hsum⟩
  let e0 : Fin n := Fin.castLE hn 0
  let e1 : Fin n := Fin.castLE hn 1
  have he01 : e0 ≠ e1 := by
    intro h
    have hv := congrArg Fin.val h
    simp [e0, e1] at hv
  choose c a hfa using hf
  let xM : ℕ → Fin (3 + k) → Fin n := fun m i => if i.val < m then e1 else e0
  have hxM_card (m : ℕ) (hm : m ≤ 3 + k) :
      (Finset.univ.filter (fun i : Fin (3 + k) => xM m i = e1)).card = m := by
    have hfilt : Finset.univ.filter (fun i : Fin (3 + k) => xM m i = e1) =
        Finset.univ.filter (fun i : Fin (3 + k) => i.val < m) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, xM]
      by_cases hi : i.val < m
      · simp [hi]
      · simp [hi, he01]
    rw [hfilt]
    have hbij : (Finset.univ.filter (fun i : Fin (3 + k) => i.val < m)).card =
        (Finset.univ : Finset (Fin m)).card := by
      refine Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro i₁ _ i₂ _ heq
        exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) heq)
      · intro j _
        exact ⟨Fin.castLE hm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  have hxM_bosonW (m : ℕ) (hm : m ≤ 3 + k) :
      bosonW hn (xM m) = if m = 1 then 1 else 0 := by
    have hbin : ∀ i : Fin (3 + k), xM m i = e0 ∨ xM m i = e1 := by
      intro i
      by_cases hi : i.val < m
      · right; simp [xM, hi]
      · left; simp [xM, hi]
    rw [bosonW_apply_binary hn (xM m) hbin]
    have hc := hxM_card m hm
    simpa [e1] using congrArg (fun t => if t = 1 then (1 : ℂ) else 0) hc
  have hxM_power (j : Fin (2 + k)) (m : ℕ) (hm : m ≤ 3 + k) :
      bosonPower (L := 3 + k) (a j) (xM m) = (a j e0) ^ (3 + k - m) * (a j e1) ^ m := by
    unfold bosonPower
    have hrew : ∀ i : Fin (3 + k), a j (xM m i) = if i.val < m then a j e1 else a j e0 := by
      intro i
      by_cases hi : i.val < m <;> simp [xM, hi]
    simp_rw [hrew]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    have hc1 : (Finset.univ.filter (fun i : Fin (3 + k) => i.val < m)).card = m := by
      have h := hxM_card m hm
      have hfilt : Finset.univ.filter (fun i : Fin (3 + k) => xM m i = e1) =
          Finset.univ.filter (fun i : Fin (3 + k) => i.val < m) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, xM]
        by_cases hi : i.val < m
        · simp [hi]
        · simp [hi, he01]
      rwa [hfilt] at h
    have hc2 : (Finset.univ.filter (fun i : Fin (3 + k) => ¬ i.val < m)).card = 3 + k - m := by
      have hcompl : Finset.univ.filter (fun i : Fin (3 + k) => ¬ i.val < m) =
          (Finset.univ.filter (fun i : Fin (3 + k) => i.val < m))ᶜ := by
        ext i; simp
      rw [hcompl, Finset.card_compl, hc1, Fintype.card_fin]
    rw [hc1, hc2, mul_comm]
  have hraw (m : ℕ) (hm : m ≤ 3 + k) :
      ∑ j : Fin (2 + k), c j * ((a j e0) ^ (3 + k - m) * (a j e1) ^ m) =
        if m = 1 then 1 else 0 := by
    have hval := congr_fun hsum (xM m)
    rw [hxM_bosonW m hm] at hval
    rw [← hval, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [hfa j, Pi.smul_apply, smul_eq_mul, hxM_power j m hm]
  let A : Finset (Fin (2 + k)) := Finset.univ.filter (fun j => a j e0 ≠ 0)
  let w : Fin (2 + k) → ℂ := fun j => c j * (a j e0) ^ (3 + k)
  let lam : Fin (2 + k) → ℂ := fun j => a j e1 / a j e0
  have hterm_eq (j : Fin (2 + k)) (hj : j ∈ A) (m : ℕ) (hm : m ≤ 3 + k) :
      c j * ((a j e0) ^ (3 + k - m) * (a j e1) ^ m) = w j * (lam j) ^ m := by
    have ha0 : a j e0 ≠ 0 := (Finset.mem_filter.mp hj).2
    dsimp [w, lam]
    rw [div_pow]
    have hsplit : (a j e0) ^ (3 + k) = (a j e0) ^ (3 + k - m) * (a j e0) ^ m := by
      rw [← pow_add, Nat.sub_add_cancel hm]
    rw [hsplit]
    field_simp [ha0]
  have hmom_lt (m : ℕ) (hm : m ≤ 2 + k) :
      ∑ j ∈ A, w j * (lam j) ^ m = if m = 1 then 1 else 0 := by
    have hm3 : m ≤ 3 + k := by omega
    rw [← hraw m hm3]
    symm
    have hsub : ∑ j : Fin (2 + k), c j * ((a j e0) ^ (3 + k - m) * (a j e1) ^ m) =
        ∑ j ∈ A, c j * ((a j e0) ^ (3 + k - m) * (a j e1) ^ m) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro j _ hjA
      have ha0 : a j e0 = 0 := by
        by_contra hne
        exact hjA (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
      have hpos : 3 + k - m ≠ 0 := by omega
      rw [ha0, zero_pow hpos, zero_mul, mul_zero]
    rw [hsub]
    apply Finset.sum_congr rfl
    intro j hj
    exact hterm_eq j hj m hm3
  let S : Finset ℂ := A.image lam
  let S' : Finset ℂ := S.erase 0
  let R : ℂ[X] := ∏ μ ∈ S', (Polynomial.X - Polynomial.C μ)
  let Q : ℂ[X] := Polynomial.X * R
  have hQ_eval_zero : ∀ j ∈ A, Q.eval (lam j) = 0 := by
    intro j hj
    dsimp [Q, R]
    rw [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_prod]
    by_cases h0 : lam j = 0
    · rw [h0, zero_mul]
    · have hmem : lam j ∈ S' :=
        Finset.mem_erase.mpr ⟨h0, Finset.mem_image.mpr ⟨j, hj, rfl⟩⟩
      have hp0 : ∏ μ ∈ S', (Polynomial.X - Polynomial.C μ).eval (lam j) = 0 := by
        apply Finset.prod_eq_zero hmem
        simp
      rw [hp0, mul_zero]
  have hQ_coeff1_ne : Q.coeff 1 ≠ 0 := by
    have hc1 : Q.coeff 1 = R.eval 0 := by
      dsimp [Q]
      rw [Polynomial.coeff_X_mul, Polynomial.coeff_zero_eq_eval_zero]
    rw [hc1]
    dsimp [R]
    rw [Polynomial.eval_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro μ hμ
    have hμ0 : μ ≠ 0 := (Finset.mem_erase.mp hμ).1
    simp [hμ0]
  have hQ_deg : Q.natDegree ≤ 1 + S'.card := by
    have hRdeg : R.natDegree ≤ S'.card := by
      have h1 : R.natDegree ≤ ∑ μ ∈ S', (Polynomial.X - Polynomial.C μ).natDegree :=
        Polynomial.natDegree_prod_le S' (fun μ => Polynomial.X - Polynomial.C μ)
      have h2 : ∑ μ ∈ S', (Polynomial.X - Polynomial.C μ).natDegree ≤ ∑ _μ ∈ S', 1 :=
        Finset.sum_le_sum fun μ _ => Polynomial.natDegree_X_sub_C_le μ
      have h3 : (∑ _μ ∈ S', (1 : ℕ)) = S'.card := by simp
      omega
    calc
      Q.natDegree ≤ Polynomial.X.natDegree + R.natDegree := Polynomial.natDegree_mul_le
      _ ≤ 1 + S'.card := by
        rw [Polynomial.natDegree_X]
        exact Nat.add_le_add_left hRdeg 1
  have hsumQ0 : ∑ j ∈ A, w j * Q.eval (lam j) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [hQ_eval_zero j hj, mul_zero]
  by_cases hsmall : 1 + S'.card ≤ 2 + k
  · have hEq := sum_eval_eq_coeff_one A w lam (2 + k) (by omega) hmom_lt Q (le_trans hQ_deg hsmall)
    rw [hsumQ0] at hEq
    exact hQ_coeff1_ne hEq.symm
  · have hS'_le_S : S'.card ≤ S.card := Finset.card_erase_le
    have hS_le_A : S.card ≤ A.card := Finset.card_image_le
    have hA_le : A.card ≤ 2 + k := by
      simpa using Finset.card_le_univ A
    have hA_card : A.card = 2 + k := by omega
    have hA_univ : A = Finset.univ := by
      apply Finset.eq_univ_of_card
      simpa using hA_card
    have hmom_all (m : ℕ) (hm : m ≤ 3 + k) :
        ∑ j ∈ A, w j * (lam j) ^ m = if m = 1 then 1 else 0 := by
      rw [← hraw m hm, hA_univ]
      apply Finset.sum_congr rfl
      intro j _
      exact (hterm_eq j (by rw [hA_univ]; exact Finset.mem_univ j) m hm).symm
    have hQ_deg_full : Q.natDegree ≤ 3 + k := by omega
    have hEq := sum_eval_eq_coeff_one A w lam (3 + k) (by omega) hmom_all Q hQ_deg_full
    rw [hsumQ0] at hEq
    exact hQ_coeff1_ne hEq.symm

/-- **Exact bosonic W symmetric rank `L`:** for every `L = 3 + k` and `n ≥ 2`, the bosonic W
monomial has Veronese rank at most `3 + k` and no `(2 + k)`-term Veronese decomposition. -/
public theorem bosonW_rank_exact {k n : ℕ} (hn : 2 ≤ n) :
    RankAtMost (bosonCone (3 + k) n) (3 + k) (bosonW hn) ∧
    ¬ RankAtMost (bosonCone (3 + k) n) (2 + k) (bosonW hn) :=
  ⟨bosonW_rankAtMost hn, bosonW_not_rankAtMost_pred hn⟩

end QatlibQuantumMeasurement.Papers.EntSecant13
