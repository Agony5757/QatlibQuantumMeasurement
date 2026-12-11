module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.SymmProj03

open Matrix

/-!
# Symmetric sets of projectors

Formalisation of the Weyl-pair material of Sec. 3.3.1 (Eq. (3.3), Theorems 3.1-3.2,
pp. 4-5) and of Theorem A.1 (Eqs. (A.1)-(A.4), p. 6) of A. Yu. Vlasov,
"On Symmetric Sets of Projectors for Reconstruction of a Density Matrix",
arXiv:quant-ph/0302064v1.

The Weyl pair of Eq. (3.3) is realised on the cyclic index set `ZMod n`: `shift n` is
the cyclic shift `U` and `clock n ζ` is `V = diag(1, ζ, …, ζ^{n-1})` with
`ζ = exp(2πi/n)`.
-/

/-! ## The Weyl pair, Eq. (3.3) -/

/-- `ζ = exp(2πi/n)`, the primitive `n`-th root of unity of Eq. (3.3) of
quant-ph/0302064v1. -/
public noncomputable def zeta (n : ℕ) : ℂ :=
  Complex.exp (((2 * Real.pi / (n : ℝ)) : ℝ) * Complex.I)

/-- The defining periodicity `ζ^n = 1` of `ζ = exp(2πi/n)`, i.e. of Eq. (3.3) of
quant-ph/0302064v1. -/
public theorem zeta_pow_card {n : ℕ} (hn : 0 < n) : zeta n ^ n = 1 := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have harg : (n : ℂ) * (((2 * Real.pi / (n : ℝ)) : ℝ) * Complex.I)
      = 2 * (Real.pi : ℂ) * Complex.I := by
    push_cast
    field_simp
  rw [zeta, ← Complex.exp_nat_mul, harg, Complex.exp_two_pi_mul_I]

/-- The cyclic shift matrix `U` of the Weyl pair, Eq. (3.3) of quant-ph/0302064v1:
the `(i, j)` entry equals `1` when `j = i + 1` (cyclically) and `0` otherwise. -/
public def shift (n : ℕ) : Matrix (ZMod n) (ZMod n) ℂ :=
  Matrix.of fun i j => if j = i + 1 then 1 else 0

/-- The clock matrix `V = diag(1, ζ, …, ζ^{n-1})` of the Weyl pair, Eq. (3.3) of
quant-ph/0302064v1. -/
public def clock (n : ℕ) (ζ : ℂ) : Matrix (ZMod n) (ZMod n) ℂ :=
  Matrix.diagonal fun i => ζ ^ (i.val)

/-- The matrix form of `U |k⟩ = |k - 1⟩` in Eq. (3.3): left multiplication by the
cyclic shift matrix translates the rows of a matrix. -/
public lemma shift_mul_apply {n : ℕ} [NeZero n] (M : Matrix (ZMod n) (ZMod n) ℂ)
    (i j : ZMod n) : (shift n * M) i j = M (i + 1) j := by
  rw [Matrix.mul_apply]
  trans (shift n) i (i + 1) * M (i + 1) j
  · exact Finset.sum_eq_single (i + 1) (fun b _ hb => by simp [shift, hb])
      (fun h => by simp at h)
  · simp [shift]

/-- Powers of the cyclic shift act by translation: `(U^k M) i j = M (i + k) j`, the
iterated form of Eq. (3.3) of quant-ph/0302064v1. -/
public lemma shift_pow_mul_apply {n : ℕ} [NeZero n] (k : ℕ) :
    ∀ (M : Matrix (ZMod n) (ZMod n) ℂ) (i j : ZMod n),
      ((shift n) ^ k * M) i j = M (i + k) j := by
  induction k with
  | zero =>
    intro M i j
    simp
  | succ k ih =>
    intro M i j
    rw [pow_succ, Matrix.mul_assoc, ih, shift_mul_apply, add_assoc]
    simp

/-- `U` is unitary, `U†U = I`, for the cyclic shift matrix of Eq. (3.3) of
quant-ph/0302064v1. -/
public theorem shift_conjTranspose_mul_self {n : ℕ} [NeZero n] :
    (shift n)ᴴ * shift n = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm : ∀ k : ZMod n, (shift n)ᴴ i k * (shift n) k j
      = (if i = k + 1 then (1 : ℂ) else 0) * (if j = k + 1 then 1 else 0) := by
    intro k
    simp only [Matrix.conjTranspose_apply, shift, Matrix.of_apply]
    by_cases h : i = k + 1 <;> simp [h]
  simp only [hterm]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)]
    trans ((if i = (i - 1) + 1 then (1 : ℂ) else 0) * (if i = (i - 1) + 1 then 1 else 0))
    · exact Finset.sum_eq_single (i - 1) (fun b _ hb => by
        have hb' : ¬ (i = b + 1) := by
          intro hc
          exact hb (by rw [eq_sub_iff_add_eq]; exact hc.symm)
        simp [hb']) (fun h => by simp at h)
    · rw [sub_add_cancel]
      simp
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hij)]
    trans (0 : ℂ)
    · refine Finset.sum_eq_zero ?_
      intro b _
      by_cases hb : i = b + 1
      · have hb' : ¬ (j = b + 1) := fun hc => hij (hb.trans hc.symm)
        simp [hb, hb']
      · simp [hb]
    · rfl

/-- `U^n = 1`: the `n`-th power of the cyclic shift matrix is the identity — the
periodicity used in the proof of Theorem 3.1 of quant-ph/0302064v1 (Eq. (3.3)). -/
public theorem shift_pow_card {n : ℕ} [NeZero n] : (shift n) ^ n = 1 := by
  ext i j
  rw [← Matrix.mul_one ((shift n) ^ n), shift_pow_mul_apply]
  have hn0 : ((n : ℕ) : ZMod n) = 0 := ZMod.natCast_self n
  rw [hn0, add_zero]

/-- `V` is unitary, `V†V = I`, for the clock matrix of Eq. (3.3) of
quant-ph/0302064v1, assuming the diagonal entries have unit modulus. -/
public theorem clock_conjTranspose_mul_self {n : ℕ} [NeZero n] {ζ : ℂ}
    (hζ : star ζ * ζ = 1) : (clock n ζ)ᴴ * clock n ζ = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, clock, Matrix.diagonal_apply,
    Matrix.one_apply]
  trans star (if i = i then ζ ^ i.val else 0) * (if i = j then ζ ^ i.val else 0)
  · exact Finset.sum_eq_single i (fun k _ hk => by
      have hk' : k ≠ i := hk
      simp [hk']) (fun h => by simp at h)
  · by_cases hij : i = j
    · subst hij
      simp only [ite_true]
      rw [star_pow, ← mul_pow, hζ, one_pow]
    · simp [hij]

/-- `V^n = 1`: the `n`-th power of the clock matrix is the identity when `ζ^n = 1`,
the periodicity used in the proof of Theorem 3.1 of quant-ph/0302064v1 (Eq. (3.3)). -/
public theorem clock_pow_card {n : ℕ} [NeZero n] {ζ : ℂ} (hζ : ζ ^ n = 1) :
    (clock n ζ) ^ n = 1 := by
  have hp : ∀ k : ℕ, (clock n ζ) ^ k
      = Matrix.diagonal (fun i : ZMod n => (ζ ^ (i.val)) ^ k) := by
    intro k
    induction k with
    | zero =>
      ext i j
      simp [Matrix.one_apply, Matrix.diagonal_apply]
    | succ k ih =>
      rw [pow_succ, ih, clock, Matrix.diagonal_mul_diagonal]
      ext i j
      simp [Matrix.diagonal_apply, pow_succ]
  rw [hp n]
  have h1 : (fun i : ZMod n => (ζ ^ (i.val)) ^ n) = fun _ => (1 : ℂ) := by
    funext i
    rw [← pow_mul, Nat.mul_comm, pow_mul, hζ, one_pow]
  rw [h1]
  exact Matrix.diagonal_one

/-- Reduction of exponents of a root of unity modulo `n`, the arithmetic underlying
Eq. (3.3) and the proof of Theorem 3.1 of quant-ph/0302064v1. -/
public lemma pow_mod_of_pow_eq_one {ζ : ℂ} {n : ℕ} (hζ : ζ ^ n = 1) (a : ℕ) :
    ζ ^ a = ζ ^ (a % n) := by
  calc ζ ^ a = ζ ^ (a % n + n * (a / n)) := by rw [Nat.mod_add_div]
    _ = ζ ^ (a % n) * ζ ^ (n * (a / n)) := by rw [pow_add]
    _ = ζ ^ (a % n) * (ζ ^ n) ^ (a / n) := by rw [pow_mul]
    _ = ζ ^ (a % n) * 1 := by rw [hζ, one_pow]
    _ = ζ ^ (a % n) := by rw [mul_one]

/-- The clock diagonal advances by the factor `ζ` under the cyclic shift of the
index, the key step of the Weyl commutation relation of Eq. (3.3). -/
public lemma clock_step {n : ℕ} [NeZero n] {ζ : ℂ} (hζ : ζ ^ n = 1) (i : ZMod n) :
    ζ ^ ((i + 1).val) = ζ * ζ ^ (i.val) := by
  have hm : (i + 1).val = (i.val + 1) % n := by
    have h2 : ((i + 1).val : ZMod n) = ((i.val + 1 : ℕ) : ZMod n) := by
      rw [ZMod.natCast_zmod_val]
      push_cast
      rw [ZMod.natCast_zmod_val]
    have h3 := congrArg ZMod.val h2
    rw [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt (ZMod.val_lt (i + 1))] at h3
    exact h3
  rw [hm, ← pow_mod_of_pow_eq_one hζ (i.val + 1), pow_succ']

/-- The Weyl–Heisenberg commutation relation `U V = ζ V U` of Eq. (3.3), as used in
the proof of Theorem 3.1 of quant-ph/0302064v1 (p. 4). -/
public theorem weyl_commutation {n : ℕ} [NeZero n] {ζ : ℂ} (hζ : ζ ^ n = 1) :
    shift n * clock n ζ = ζ • (clock n ζ * shift n) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.smul_apply]
  have hleft : (∑ k : ZMod n, (shift n) i k * (clock n ζ) k j)
      = (if i + 1 = j then ζ ^ ((i + 1).val) else 0) := by
    trans (shift n) i (i + 1) * (clock n ζ) (i + 1) j
    · exact Finset.sum_eq_single (i + 1) (fun b _ hb => by simp [shift, hb])
        (fun h => by simp at h)
    · simp [clock, shift, Matrix.diagonal_apply]
  have hright : (∑ k : ZMod n, (clock n ζ) i k * (shift n) k j)
      = ζ ^ (i.val) * (if j = i + 1 then 1 else 0) := by
    trans (clock n ζ) i i * (shift n) i j
    · exact Finset.sum_eq_single i (fun b _ hb => by
        simp [clock, hb.symm])
        (fun h => by simp at h)
    · simp [clock, shift]
  rw [hleft, hright, smul_eq_mul]
  by_cases h : i + 1 = j
  · subst h
    simp [clock_step hζ i]
  · have h' : j ≠ i + 1 := Ne.symm h
    simp [h, h']

/-- Powers of the shift commute with the clock matrix up to the phase `ζ^m`, the
form of Eq. (3.3) used for the monomials `U^m V̂^l` in the proof of Theorem 3.1 of
quant-ph/0302064v1. -/
public lemma shift_pow_mul_clock {n : ℕ} [NeZero n] {ζ : ℂ} (hζ : ζ ^ n = 1) (m : ℕ) :
    (shift n) ^ m * clock n ζ = ζ ^ m • (clock n ζ * (shift n) ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc (shift n) ^ (m + 1) * clock n ζ
        = ((shift n) ^ m * shift n) * clock n ζ := by rw [pow_succ]
      _ = (shift n) ^ m * (shift n * clock n ζ) := by rw [Matrix.mul_assoc]
      _ = (shift n) ^ m * (ζ • (clock n ζ * shift n)) := by rw [weyl_commutation hζ]
      _ = ζ • ((shift n) ^ m * (clock n ζ * shift n)) := by rw [Matrix.mul_smul]
      _ = ζ • (((shift n) ^ m * clock n ζ) * shift n) := by rw [Matrix.mul_assoc]
      _ = ζ • ((ζ ^ m • (clock n ζ * (shift n) ^ m)) * shift n) := by rw [ih]
      _ = ζ • (ζ ^ m • ((clock n ζ * (shift n) ^ m) * shift n)) := by rw [Matrix.smul_mul]
      _ = (ζ * ζ ^ m) • ((clock n ζ * (shift n) ^ m) * shift n) := by rw [smul_smul]
      _ = (ζ * ζ ^ m) • (clock n ζ * ((shift n) ^ m * shift n)) := by rw [Matrix.mul_assoc]
      _ = (ζ * ζ ^ m) • (clock n ζ * (shift n) ^ (m + 1)) := by rw [pow_succ]
      _ = ζ ^ (m + 1) • (clock n ζ * (shift n) ^ (m + 1)) := by rw [← pow_succ']

/-- The power form `U^m V^l = ζ^{m l} V^l U^m` of the Weyl commutation relation,
Eq. (3.3) of quant-ph/0302064v1 (used for `Û^k V̂^l` in the proof of Theorem 3.1). -/
public theorem weyl_commutation_pow {n : ℕ} [NeZero n] {ζ : ℂ} (hζ : ζ ^ n = 1)
    (m l : ℕ) :
    (shift n) ^ m * (clock n ζ) ^ l
      = ζ ^ (m * l) • ((clock n ζ) ^ l * (shift n) ^ m) := by
  induction l with
  | zero => simp
  | succ l ih =>
    calc (shift n) ^ m * (clock n ζ) ^ (l + 1)
        = (shift n) ^ m * ((clock n ζ) ^ l * clock n ζ) := by rw [pow_succ]
      _ = ((shift n) ^ m * (clock n ζ) ^ l) * clock n ζ := by rw [Matrix.mul_assoc]
      _ = (ζ ^ (m * l) • ((clock n ζ) ^ l * (shift n) ^ m)) * clock n ζ := by rw [ih]
      _ = ζ ^ (m * l) • (((clock n ζ) ^ l * (shift n) ^ m) * clock n ζ) := by
            rw [Matrix.smul_mul]
      _ = ζ ^ (m * l) • ((clock n ζ) ^ l * ((shift n) ^ m * clock n ζ)) := by
            rw [Matrix.mul_assoc]
      _ = ζ ^ (m * l) • ((clock n ζ) ^ l * (ζ ^ m • (clock n ζ * (shift n) ^ m))) := by
            rw [shift_pow_mul_clock hζ m]
      _ = ζ ^ (m * l) • (ζ ^ m • ((clock n ζ) ^ l * (clock n ζ * (shift n) ^ m))) := by
            rw [Matrix.mul_smul]
      _ = (ζ ^ (m * l) * ζ ^ m) • ((clock n ζ) ^ l * (clock n ζ * (shift n) ^ m)) := by
            rw [smul_smul]
      _ = (ζ ^ (m * l) * ζ ^ m) • (((clock n ζ) ^ l * clock n ζ) * (shift n) ^ m) := by
            rw [Matrix.mul_assoc]
      _ = (ζ ^ (m * l) * ζ ^ m) • ((clock n ζ) ^ (l + 1) * (shift n) ^ m) := by
            rw [pow_succ]
      _ = ζ ^ (m * (l + 1)) • ((clock n ζ) ^ (l + 1) * (shift n) ^ m) := by
            rw [← pow_add, show m * l + m = m * (l + 1) by ring]

/-- Unit-modulus identity `star (zeta n) * zeta n = 1` for `ζ = exp(2πi/n)` of Eq. (3.3) of
quant-ph/0302064v1. -/
public theorem zeta_conj_mul_self (n : ℕ) : star (zeta n) * zeta n = 1 := by
  unfold zeta
  rw [Complex.star_def, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]

/-- Unitarity `V† V = I` for the concrete clock matrix with `ζ = exp(2πi/n)`, Eq. (3.3) of
quant-ph/0302064v1. -/
public theorem clock_zeta_conjTranspose_mul_self {n : ℕ} [NeZero n] :
    (clock n (zeta n))ᴴ * clock n (zeta n) = 1 :=
  clock_conjTranspose_mul_self (zeta_conj_mul_self n)

/-- The Weyl commutation relation `U V = ζ V U` for the concrete root of unity
`ζ = exp(2πi/n)` of Eq. (3.3) of quant-ph/0302064v1. -/
public theorem weyl_commutation_zeta {n : ℕ} [NeZero n] (hn : 0 < n) :
    shift n * clock n (zeta n) = zeta n • (clock n (zeta n) * shift n) :=
  weyl_commutation (zeta_pow_card hn)

/-- `V^n = 1` for the concrete clock matrix with `ζ = exp(2πi/n)`, Eq. (3.3) of
quant-ph/0302064v1. -/
public theorem clock_zeta_pow_card {n : ℕ} [NeZero n] (hn : 0 < n) :
    (clock n (zeta n)) ^ n = 1 :=
  clock_pow_card (zeta_pow_card hn)

/-! ## Theorem A.1: the ZHSL–BCJLPS decomposition, Eqs. (A.1)-(A.4) -/

/-- Theorem A.1 (Eqs. (A.1)-(A.4) of quant-ph/0302064v1). If a matrix `ρ` is a real
linear combination `ρ = ∑ⱼ cⱼ P̂ⱼ` of the projectors `P̂ⱼ` of a complete set
(`∑ⱼ P̂ⱼ = 1`, Eq. (A.3)) with `∑ⱼ cⱼ = 1` (the normalisation `Tr ρ̂ = 1`), then
`ρ = α ρ_s - β 1` with `α > 0`, `β ≥ 0` (Eq. (A.1)) and `ρ_s = ∑ⱼ wⱼ P̂ⱼ` a convex
combination of the projectors (`wⱼ ≥ 0`, `∑ⱼ wⱼ = 1`, Eq. (A.4)). -/
public theorem appendix_A1_decomposition {d : ℕ} {ι : Type*} [Fintype ι]
    (P : ι → Matrix (Fin d) (Fin d) ℂ) (c : ι → ℝ) (ρ : Matrix (Fin d) (Fin d) ℂ)
    (hsum : ∑ j, P j = (1 : Matrix (Fin d) (Fin d) ℂ))
    (hcoef : ∑ j, c j = 1)
    (hρ : ρ = ∑ j, (c j : ℂ) • P j) :
    ∃ (α β : ℝ) (w : ι → ℝ),
      0 < α ∧ 0 ≤ β ∧ (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧
        ρ = (α : ℂ) • (∑ j, (w j : ℂ) • P j) - (β : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  classical
  set β : ℝ := ∑ j, max (-(c j)) 0 with hβdef
  have hβ : 0 ≤ β := Finset.sum_nonneg fun j _ => le_max_right _ _
  have hcβ : ∀ j, 0 ≤ c j + β := by
    intro j
    have h1 : max (-(c j)) 0 ≤ β := by
      rw [hβdef]
      exact Finset.single_le_sum (f := fun i => max (-(c i)) 0)
        (fun i _ => le_max_right _ _) (Finset.mem_univ j)
    have h2 : -(c j) ≤ max (-(c j)) 0 := le_max_left _ _
    linarith
  set α : ℝ := ∑ j, (c j + β) with hαdef
  have hαeq : α = 1 + (Fintype.card ι : ℝ) * β := by
    rw [hαdef, Finset.sum_add_distrib, hcoef, Finset.sum_const, Finset.card_univ]
    simp [nsmul_eq_mul]
  have hα : 0 < α := by
    rw [hαeq]
    have hcard : (0 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
    nlinarith
  refine ⟨α, β, fun j => (c j + β) / α, hα, hβ, ?_, ?_, ?_⟩
  · intro j
    exact div_nonneg (hcβ j) hα.le
  · simp only [div_eq_mul_inv]
    rw [← Finset.sum_mul, hαdef, mul_inv_cancel₀ hα.ne']
  · have hαℂ : (α : ℂ) ≠ 0 := by
      simpa using Complex.ofReal_injective.ne_iff.mpr hα.ne'
    have hkey : (∑ j, ((c j + β : ℝ) : ℂ) • P j)
        = ρ + (β : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
      have h1 : ∀ j, ((c j + β : ℝ) : ℂ) = (c j : ℂ) + (β : ℂ) := by
        intro j
        push_cast
        ring
      simp only [h1, add_smul, Finset.sum_add_distrib]
      rw [hρ, ← hsum, ← Finset.smul_sum]
    have hsmul : (α : ℂ) • (∑ j, (((c j + β) / α : ℝ) : ℂ) • P j)
        = ∑ j, ((c j + β : ℝ) : ℂ) • P j := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [smul_smul]
      congr 1
      push_cast
      field_simp
    rw [hsmul, hkey]
    simp

end QatlibQuantumMeasurement.Papers.SymmProj03
