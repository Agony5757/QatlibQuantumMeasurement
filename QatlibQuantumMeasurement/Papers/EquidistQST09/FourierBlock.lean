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
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Quantum tomography via equidistant states

Formalization of Sec. III, Eqs. (9), (12), (13), (14), and Sec. IV, Eqs. (15)–(16),
pp. 2–3, of C. Paiva-Sánchez, E. Burgos-Inostroza, O. Jiménez, and A. Delgado,
*Quantum tomography via equidistant states*, fixed edition `0910.5943v1`.

Main results:

* `equidistProb`: the Born probability formula Eq. (13)
  `P_j^s = (1/N) ∑_{p,q ∈ ZMod N} ω^{(p-q) j} √(λ_{p-s} λ_{q-s}) ρ_{q,p}` with
  `ω = exp(2πi/N)`;
* `sum_equidistProb_eq`: Eq. (9) / Eq. (12) completeness normalization
  `∑_{s,j} P_j^s = N Tr(ρ)` whenever `∑_k λ_k = N`;
* `fourierBlock_eq`: Eqs. (15)–(16) Fourier block decoupling
  `∑_j ω^{-r j} P_j^s = ∑_q √(λ_{q+r-s} λ_{q-s}) ρ_{q, q+r}`;
* `even_halfPeriod_obstruction`: Eq. (14) even-dimensional (`N = 2m`, `m ≥ 1`)
  informational incompleteness obstruction — any purely imaginary Hermitian perturbation
  supported on the half-period off-diagonal `p - q = m` (`ρ_{q, q+m} = i c`,
  `ρ_{q+m, q} = -i c`) is traceless, Hermitian, nonzero for `c ≠ 0`, and yields identically
  zero change in all `N²` equidistant measurement probabilities `P_j^s`.
-/

namespace QatlibQuantumMeasurement.Papers.EquidistQST09

open Matrix

/-- The primitive `N`-th root of unity `ω = exp(2πi/N)` entering Eqs. (13)–(16) of
`0910.5943v1` (pp. 2–3). -/
public noncomputable def omega (N : ℕ) : ℂ :=
  Complex.exp (((2 * Real.pi / (N : ℝ)) : ℝ) * Complex.I)

/-- Periodicity `ω^N = 1` for `N > 0` (`0910.5943v1`, Eq. (13), p. 2). -/
public theorem omega_pow_card {N : ℕ} (hN : 0 < N) : omega N ^ N = 1 := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have harg : (N : ℂ) * (((2 * Real.pi / (N : ℝ)) : ℝ) * Complex.I) =
      2 * (Real.pi : ℂ) * Complex.I := by
    push_cast
    field_simp
  rw [omega, ← Complex.exp_nat_mul, harg, Complex.exp_two_pi_mul_I]

/-- Unit-root power reduction modulo `N`: `ω^a = ω^(a % N)` for `N > 0`. -/
public theorem omega_pow_mod {N : ℕ} (hN : 0 < N) (a : ℕ) :
    omega N ^ a = omega N ^ (a % N) := by
  calc omega N ^ a = omega N ^ (a % N + N * (a / N)) := by rw [Nat.mod_add_div]
    _ = omega N ^ (a % N) * omega N ^ (N * (a / N)) := by rw [pow_add]
    _ = omega N ^ (a % N) * (omega N ^ N) ^ (a / N) := by rw [pow_mul]
    _ = omega N ^ (a % N) * 1 := by rw [omega_pow_card hN, one_pow]
    _ = omega N ^ (a % N) := by rw [mul_one]

/-- Discrete character `ω^{a · b}` on `ZMod N`, using canonical representatives `.val`. -/
public noncomputable def charVal (N : ℕ) (a b : ZMod N) : ℂ :=
  omega N ^ (a.val * b.val)

/-- Multiplicativity of the discrete Fourier character on `ZMod N` for `N > 0`:
`charVal N (a + b) c = charVal N a c * charVal N b c`. -/
public theorem charVal_add_left {N : ℕ} [NeZero N] (a b c : ZMod N) :
    charVal N (a + b) c = charVal N a c * charVal N b c := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  unfold charVal
  rw [← pow_add, ← add_mul, omega_pow_mod hN ((a + b).val * c.val),
    omega_pow_mod hN ((a.val + b.val) * c.val)]
  congr 1
  have hmod : (a + b).val = (a.val + b.val) % N := ZMod.val_add a b
  rw [hmod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

/-- Character orthogonality on `ZMod N`: `∑_{j : ZMod N} ω^{a · j} = N` if `a = 0` and `0`
otherwise (`0910.5943v1`, Eqs. (9), (12), (15)–(16), pp. 2–3). -/
public theorem sum_charVal {N : ℕ} [NeZero N] (a : ZMod N) :
    (∑ j : ZMod N, charVal N a j) = if a = 0 then (N : ℂ) else 0 := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  by_cases ha : a = 0
  · subst ha
    simp [charVal, ZMod.val_zero, Finset.sum_const, Finset.card_univ, ZMod.card]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h ha)]
    have hshift : (∑ j : ZMod N, charVal N a j) =
        charVal N a 1 * ∑ j : ZMod N, charVal N a j := by
      rw [Finset.mul_sum]
      refine (Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) (fun j => charVal N a j)).symm.trans ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      change charVal N a (j + 1) = charVal N a 1 * charVal N a j
      have hcomm : charVal N a (j + 1) = charVal N (j + 1) a := by
        simp [charVal, mul_comm]
      have hcomm1 : charVal N a 1 = charVal N 1 a := by simp [charVal, mul_comm]
      have hcommj : charVal N a j = charVal N j a := by simp [charVal, mul_comm]
      rw [hcomm, charVal_add_left, ← hcommj, ← hcomm1, mul_comm]
    have hne1 : charVal N a 1 ≠ 1 := by
      unfold charVal omega
      have hpos : 0 < a.val := Nat.pos_of_ne_zero (fun hv => ha (by
        have h := ZMod.natCast_zmod_val a
        rw [hv, Nat.cast_zero] at h
        exact h.symm))
      have hlt : a.val < N := ZMod.val_lt a
      have hNge2 : 2 ≤ N := by omega
      have h1eq : (1 : ZMod N).val = 1 := by
        have hcast : ((1 : ℕ) : ZMod N) = (1 : ZMod N) := Nat.cast_one
        rw [← hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      rw [h1eq, mul_one, ← Complex.exp_nat_mul]
      intro hexp
      rw [Complex.exp_eq_one_iff] at hexp
      rcases hexp with ⟨k, hk⟩
      have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
      have hreal : ((a.val : ℝ) * (2 * Real.pi / (N : ℝ))) = (k : ℝ) * (2 * Real.pi) := by
        have h1 : ((((a.val : ℝ) * (2 * Real.pi / (N : ℝ))) : ℝ) : ℂ) * Complex.I =
            ((((k : ℝ) * (2 * Real.pi)) : ℝ) : ℂ) * Complex.I := by
          have hk' : ((a.val : ℂ) * ((2 * (Real.pi : ℂ) / (N : ℂ)) * Complex.I)) =
              (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
            simpa using hk
          push_cast
          linear_combination hk'
        exact Complex.ofReal_injective (mul_right_cancel₀ hI h1)
      have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      have hNreal : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      have hk_eq : (a.val : ℝ) = (k : ℝ) * (N : ℝ) := by
        have hdiv : (a.val : ℝ) / (N : ℝ) = (k : ℝ) := by
          have : (a.val : ℝ) / (N : ℝ) * (2 * Real.pi) = (k : ℝ) * (2 * Real.pi) := by
            linarith [show (a.val : ℝ) * (2 * Real.pi / (N : ℝ)) =
              (a.val : ℝ) / (N : ℝ) * (2 * Real.pi) by ring]
          exact mul_right_cancel₀ hpi this
        exact (div_eq_iff hNreal).mp hdiv
      have hk_pos : (0 : ℝ) < (k : ℝ) := by
        have ha_pos : (0 : ℝ) < (a.val : ℝ) := Nat.cast_pos.mpr hpos
        have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
        nlinarith
      have hk_lt : (k : ℝ) < 1 := by
        have ha_lt : (a.val : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hlt
        have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
        nlinarith
      have hk_int_pos : (0 : ℤ) < k := Int.cast_pos.mp hk_pos
      have hk_int_lt : k < (1 : ℤ) := by
        exact_mod_cast hk_lt
      omega
    have hzero : (1 - charVal N a 1) * ∑ j : ZMod N, charVal N a j = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr (Ne.symm hne1))

/-- Equidistant-state measurement probability `P_j^s` of Eq. (13) of `0910.5943v1` (p. 2),
with nonnegative spectral weights `w k = √λ_k` (so `w k ^ 2 = λ_k`). -/
public noncomputable def equidistProb {N : ℕ} [NeZero N] (w : ZMod N → ℝ)
    (ρ : Matrix (ZMod N) (ZMod N) ℂ) (s j : ZMod N) : ℂ :=
  ((N : ℂ)⁻¹) * ∑ p : ZMod N, ∑ q : ZMod N,
    charVal N (p - q) j * ((w (p - s) * w (q - s) : ℝ) : ℂ) * ρ q p

/-- Eq. (13) linearity in `ρ`: the equidistant-state probability map is additive in the
matrix argument `ρ`. -/
public theorem equidistProb_add {N : ℕ} [NeZero N] (w : ZMod N → ℝ)
    (ρ Δ : Matrix (ZMod N) (ZMod N) ℂ) (s j : ZMod N) :
    equidistProb w (ρ + Δ) s j = equidistProb w ρ s j + equidistProb w Δ s j := by
  unfold equidistProb
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp [Matrix.add_apply, mul_add]

/-- Eqs. (9) and (12) of `0910.5943v1` (p. 2): summing `P_j^s` over all `j` isolates the
diagonal terms `∑_p λ_{p-s} ρ_{p,p}`; summing further over `s` yields `N Tr(ρ)` whenever
`∑_k λ_k = N` (Eq. (5)). -/
public theorem sum_equidistProb_eq {N : ℕ} [NeZero N] (w : ZMod N → ℝ)
    (hnorm : (∑ k : ZMod N, w k ^ 2) = (N : ℝ))
    (ρ : Matrix (ZMod N) (ZMod N) ℂ) :
    (∑ s : ZMod N, ∑ j : ZMod N, equidistProb w ρ s j) = (N : ℂ) * ρ.trace := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hinner : ∀ s : ZMod N, (∑ j : ZMod N, equidistProb w ρ s j) =
      ∑ p : ZMod N, ((w (p - s) ^ 2 : ℝ) : ℂ) * ρ p p := by
    intro s
    unfold equidistProb
    rw [← Finset.mul_sum]
    have hswap : (∑ j : ZMod N, ∑ p : ZMod N, ∑ q : ZMod N,
        charVal N (p - q) j * ((w (p - s) * w (q - s) : ℝ) : ℂ) * ρ q p) =
        ∑ p : ZMod N, ∑ q : ZMod N,
          (∑ j : ZMod N, charVal N (p - q) j) *
            (((w (p - s) * w (q - s) : ℝ) : ℂ) * ρ q p) := by
      calc ∑ j : ZMod N, ∑ p : ZMod N, ∑ q : ZMod N,
            charVal N (p - q) j * ((w (p - s) * w (q - s) : ℝ) : ℂ) * ρ q p
          = ∑ p : ZMod N, ∑ j : ZMod N, ∑ q : ZMod N,
              charVal N (p - q) j * ((w (p - s) * w (q - s) : ℝ) : ℂ) * ρ q p :=
            Finset.sum_comm
        _ = ∑ p : ZMod N, ∑ q : ZMod N, ∑ j : ZMod N,
              charVal N (p - q) j * (((w (p - s) * w (q - s) : ℝ) : ℂ) * ρ q p) := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ p : ZMod N, ∑ q : ZMod N,
              (∑ j : ZMod N, charVal N (p - q) j) *
                (((w (p - s) * w (q - s) : ℝ) : ℂ) * ρ q p) := by
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
            rw [← Finset.sum_mul]
    rw [hswap]
    have hdiag : (∑ p : ZMod N, ∑ q : ZMod N,
        (∑ j : ZMod N, charVal N (p - q) j) *
          (((w (p - s) * w (q - s) : ℝ) : ℂ) * ρ q p)) =
        (N : ℂ) * ∑ p : ZMod N, ((w (p - s) ^ 2 : ℝ) : ℂ) * ρ p p := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      trans (∑ j : ZMod N, charVal N (p - p) j) *
          (((w (p - s) * w (p - s) : ℝ) : ℂ) * ρ p p)
      · refine Finset.sum_eq_single p ?_ (fun h => by simp at h)
        intro q _ hqp
        have hne : p - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hqp)
        rw [sum_charVal (p - q), ite_eq_right_iff.mpr (fun h => absurd h hne), zero_mul]
      · rw [sub_self, sum_charVal 0]
        simp only [ite_true]
        push_cast
        ring
    rw [hdiag]
    field_simp
  simp only [hinner]
  rw [Finset.sum_comm]
  have hsum_s : ∀ p : ZMod N, (∑ s : ZMod N, ((w (p - s) ^ 2 : ℝ) : ℂ)) = (N : ℂ) := by
    intro p
    have heq : (∑ s : ZMod N, w (p - s) ^ 2) = ∑ k : ZMod N, w k ^ 2 := by
      refine Equiv.sum_comp (Equiv.subLeft p) (fun k => w k ^ 2)
    have hc : (∑ s : ZMod N, ((w (p - s) ^ 2 : ℝ) : ℂ)) = ((∑ s : ZMod N, w (p - s) ^ 2 : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hc, heq, hnorm]
    norm_cast
  calc ∑ p : ZMod N, ∑ s : ZMod N, ((w (p - s) ^ 2 : ℝ) : ℂ) * ρ p p
      = ∑ p : ZMod N, (∑ s : ZMod N, ((w (p - s) ^ 2 : ℝ) : ℂ)) * ρ p p := by
        refine Finset.sum_congr rfl fun p _ => by rw [← Finset.sum_mul]
    _ = ∑ p : ZMod N, (N : ℂ) * ρ p p := by
        refine Finset.sum_congr rfl fun p _ => by rw [hsum_s p]
    _ = (N : ℂ) * ρ.trace := by
        rw [← Finset.mul_sum]
        rfl

/-- Fourier-transformed probability block `P̃_r^s = ∑_j ω^{-r j} P_j^s` of Eqs. (15)–(16)
of `0910.5943v1` (p. 3), written with `-r` in `ZMod N`. -/
public noncomputable def fourierBlock {N : ℕ} [NeZero N] (w : ZMod N → ℝ)
    (ρ : Matrix (ZMod N) (ZMod N) ℂ) (r s : ZMod N) : ℂ :=
  ∑ j : ZMod N, charVal N (-r) j * equidistProb w ρ s j

/-- Eqs. (15)–(16) of `0910.5943v1` (p. 3): discrete Fourier transformation over `j`
decouples the equidistant-state linear system into diagonal-offset blocks
`P̃_r^s = ∑_q √(λ_{q+r-s} λ_{q-s}) ρ_{q, q+r}`. -/
public theorem fourierBlock_eq {N : ℕ} [NeZero N] (w : ZMod N → ℝ)
    (ρ : Matrix (ZMod N) (ZMod N) ℂ) (r s : ZMod N) :
    fourierBlock w ρ r s =
      ∑ q : ZMod N, ((w (q + r - s) * w (q - s) : ℝ) : ℂ) * ρ q (q + r) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  unfold fourierBlock equidistProb
  have hpull : (∑ j : ZMod N, charVal N (-r) j *
      ((N : ℂ)⁻¹ * ∑ p : ZMod N, ∑ q : ZMod N,
        charVal N (p - q) j * ((w (p - s) * w (q - s) : ℝ) : ℂ) * ρ q p)) =
      (N : ℂ)⁻¹ * ∑ q : ZMod N, ∑ p : ZMod N,
        (∑ j : ZMod N, charVal N (p - q - r) j) *
          (((w (p - s) * w (q - s) : ℝ) : ℂ) * ρ q p) := by
    calc ∑ j : ZMod N, charVal N (-r) j *
          ((N : ℂ)⁻¹ * ∑ p : ZMod N, ∑ q : ZMod N,
            charVal N (p - q) j * ((w (p - s) * w (q - s) : ℝ) : ℂ) * ρ q p)
        = (N : ℂ)⁻¹ * ∑ j : ZMod N, ∑ p : ZMod N, ∑ q : ZMod N,
            charVal N (p - q - r) j * (((w (p - s) * w (q - s) : ℝ) : ℂ) * ρ q p) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [mul_left_comm, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          have hch : charVal N (-r) j * charVal N (p - q) j = charVal N (p - q - r) j := by
            rw [mul_comm, ← charVal_add_left]
            congr 1
            ring
          calc charVal N (-r) j * (charVal N (p - q) j * ((w (p - s) * w (q - s) : ℝ) : ℂ) * ρ q p)
              = (charVal N (-r) j * charVal N (p - q) j) *
                  (((w (p - s) * w (q - s) : ℝ) : ℂ) * ρ q p) := by ring
            _ = charVal N (p - q - r) j * (((w (p - s) * w (q - s) : ℝ) : ℂ) * ρ q p) := by
                rw [hch]
      _ = (N : ℂ)⁻¹ * ∑ q : ZMod N, ∑ p : ZMod N,
            (∑ j : ZMod N, charVal N (p - q - r) j) *
              (((w (p - s) * w (q - s) : ℝ) : ℂ) * ρ q p) := by
          congr 1
          rw [Finset.sum_comm]
          have h1 : ∀ p : ZMod N,
              (∑ j : ZMod N, ∑ q : ZMod N,
                charVal N (p - q - r) j * (((w (p - s) * w (q - s) : ℝ) : ℂ) * ρ q p)) =
              ∑ q : ZMod N, (∑ j : ZMod N, charVal N (p - q - r) j) *
                (((w (p - s) * w (q - s) : ℝ) : ℂ) * ρ q p) := fun p => by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q _ => by rw [← Finset.sum_mul]
          simp only [h1]
          exact Finset.sum_comm
  rw [hpull]
  have hcollapse : (∑ q : ZMod N, ∑ p : ZMod N,
      (∑ j : ZMod N, charVal N (p - q - r) j) *
        (((w (p - s) * w (q - s) : ℝ) : ℂ) * ρ q p)) =
      (N : ℂ) * ∑ q : ZMod N, ((w (q + r - s) * w (q - s) : ℝ) : ℂ) * ρ q (q + r) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    trans (∑ j : ZMod N, charVal N ((q + r) - q - r) j) *
        (((w (q + r - s) * w (q - s) : ℝ) : ℂ) * ρ q (q + r))
    · refine Finset.sum_eq_single (q + r) ?_ (fun h => by simp at h)
      intro p _ hp
      have hne : p - q - r ≠ 0 := by
        intro hc
        apply hp
        linear_combination hc
      rw [sum_charVal (p - q - r), ite_eq_right_iff.mpr (fun h => absurd h hne), zero_mul]
    · have h0 : (q + r) - q - r = 0 := by ring
      rw [h0, sum_charVal 0]
      simp only [ite_true]
  rw [hcollapse]
  field_simp

/-- Half-period phase in even dimension `N = 2m`: `ω^{m · j} = (-1)^j ∈ ℝ`, which makes the
sine coefficient in Eq. (14) of `0910.5943v1` (pp. 2–3) vanish identically. -/
public theorem charVal_halfPeriod_eq_neg_one_pow {m : ℕ} (hm : 0 < m) (j : ZMod (2 * m)) :
    charVal (2 * m) (m : ZMod (2 * m)) j = (-1 : ℂ) ^ j.val := by
  have : NeZero (2 * m) := ⟨by omega⟩
  have hlt : m < 2 * m := by omega
  have hmval : (m : ZMod (2 * m)).val = m := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  unfold charVal omega
  rw [hmval, pow_mul, ← Complex.exp_nat_mul]
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have harg : (m : ℂ) * (((2 * Real.pi / ((2 * m : ℕ) : ℝ)) : ℝ) * Complex.I) =
      (Real.pi : ℂ) * Complex.I := by
    push_cast
    field_simp
  rw [harg, Complex.exp_pi_mul_I]

/-- Purely imaginary Hermitian perturbation supported on the half-period off-diagonal pair
`(0, m)` and `(m, 0)` in even dimension `N = 2m`: `Δ_{0,m} = i c`, `Δ_{m,0} = -i c`. -/
public def halfPeriodPerturb (m : ℕ) (c : ℝ) : Matrix (ZMod (2 * m)) (ZMod (2 * m)) ℂ :=
  Matrix.of fun q p =>
    if q = 0 ∧ p = (m : ZMod (2 * m)) then (c : ℂ) * Complex.I
    else if q = (m : ZMod (2 * m)) ∧ p = 0 then -((c : ℂ) * Complex.I)
    else 0

/-- The half-period perturbation is Hermitian: `Δ† = Δ` (`0910.5943v1`, Eq. (14), pp. 2–3). -/
public theorem halfPeriodPerturb_isHermitian {m : ℕ} (hm : 0 < m) (c : ℝ) :
    (halfPeriodPerturb m c)ᴴ = halfPeriodPerturb m c := by
  have hm_ne : (m : ZMod (2 * m)) ≠ 0 := by
    intro h
    have h1 := congrArg ZMod.val h
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at h1
    omega
  ext q p
  simp only [Matrix.conjTranspose_apply, halfPeriodPerturb, Matrix.of_apply]
  by_cases h1 : q = 0 ∧ p = (m : ZMod (2 * m))
  · rcases h1 with ⟨rfl, rfl⟩
    simp [hm_ne]
  · by_cases h2 : q = (m : ZMod (2 * m)) ∧ p = 0
    · rcases h2 with ⟨rfl, rfl⟩
      simp [hm_ne, hm_ne.symm]
    · have h1' : ¬ (p = 0 ∧ q = (m : ZMod (2 * m))) := fun ⟨hp, hq⟩ => h2 ⟨hq, hp⟩
      have h2' : ¬ (p = (m : ZMod (2 * m)) ∧ q = 0) := fun ⟨hp, hq⟩ => h1 ⟨hq, hp⟩
      simp [h1, h2, h1', h2']

/-- The half-period perturbation is traceless: `Tr(Δ) = 0` (`0910.5943v1`, Eq. (14), pp. 2–3). -/
public theorem halfPeriodPerturb_trace {m : ℕ} [NeZero (2 * m)] (hm : 0 < m) (c : ℝ) :
    (halfPeriodPerturb m c).trace = 0 := by
  have hm_ne : (m : ZMod (2 * m)) ≠ 0 := by
    intro h
    have h1 := congrArg ZMod.val h
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at h1
    omega
  simp only [Matrix.trace, Matrix.diag, halfPeriodPerturb, Matrix.of_apply]
  refine Finset.sum_eq_zero fun q _ => ?_
  by_cases hq : q = 0
  · subst hq
    simp [hm_ne.symm]
  · simp [hq]

/-- Even-dimensional obstruction of Sec. III, Eq. (14) of `0910.5943v1` (pp. 2–3):
for every even dimension `N = 2m` (`m ≥ 1`), every real `c`, and every equidistant weight
profile `w`, the purely imaginary half-period perturbation `Δ = halfPeriodPerturb m c`
gives identically zero equidistant-state measurement signal `P_j^s(Δ) = 0`, so
`P_j^s(ρ + Δ) = P_j^s(ρ)` for all `s, j ∈ ZMod (2m)`. -/
public theorem even_halfPeriod_unobservable {m : ℕ} [NeZero (2 * m)] (hm : 0 < m)
    (w : ZMod (2 * m) → ℝ) (c : ℝ) (s j : ZMod (2 * m)) :
    equidistProb w (halfPeriodPerturb m c) s j = 0 := by
  have hm_ne : (m : ZMod (2 * m)) ≠ 0 := by
    intro h
    have h1 := congrArg ZMod.val h
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at h1
    omega
  have hnegm : (-(m : ZMod (2 * m))) = (m : ZMod (2 * m)) := by
    have hsum : (m : ZMod (2 * m)) + (m : ZMod (2 * m)) = 0 := by
      have h2m : ((2 * m : ℕ) : ZMod (2 * m)) = 0 := ZMod.natCast_self (2 * m)
      simpa [two_mul, Nat.cast_add] using h2m
    exact eq_of_sub_eq_zero (by linear_combination -hsum)
  unfold equidistProb
  suffices hsum : (∑ p : ZMod (2 * m), ∑ q : ZMod (2 * m),
      charVal (2 * m) (p - q) j * ((w (p - s) * w (q - s) : ℝ) : ℂ) *
        halfPeriodPerturb m c q p) = 0 by
    rw [hsum, mul_zero]
  have hinner : ∀ p : ZMod (2 * m),
      (∑ q : ZMod (2 * m), charVal (2 * m) (p - q) j *
        ((w (p - s) * w (q - s) : ℝ) : ℂ) * halfPeriodPerturb m c q p) =
      if p = (m : ZMod (2 * m)) then
        charVal (2 * m) (m : ZMod (2 * m)) j *
          ((w ((m : ZMod (2 * m)) - s) * w (0 - s) : ℝ) : ℂ) * ((c : ℂ) * Complex.I)
      else if p = 0 then
        charVal (2 * m) (-(m : ZMod (2 * m))) j *
          ((w (0 - s) * w ((m : ZMod (2 * m)) - s) : ℝ) : ℂ) * (-((c : ℂ) * Complex.I))
      else 0 := by
    intro p
    by_cases hp1 : p = (m : ZMod (2 * m))
    · subst hp1
      simp only [ite_true]
      trans charVal (2 * m) ((m : ZMod (2 * m)) - 0) j *
          ((w ((m : ZMod (2 * m)) - s) * w (0 - s) : ℝ) : ℂ) *
            halfPeriodPerturb m c 0 (m : ZMod (2 * m))
      · refine Finset.sum_eq_single 0 ?_ (fun h => by simp at h)
        intro q _ hq0
        simp [halfPeriodPerturb, hq0, hm_ne]
      · simp [halfPeriodPerturb]
    · simp only [hp1, ite_false]
      by_cases hp2 : p = 0
      · subst hp2
        simp only [ite_true]
        trans charVal (2 * m) (0 - (m : ZMod (2 * m))) j *
            ((w (0 - s) * w ((m : ZMod (2 * m)) - s) : ℝ) : ℂ) *
              halfPeriodPerturb m c (m : ZMod (2 * m)) 0
        · refine Finset.sum_eq_single (m : ZMod (2 * m)) ?_ (fun h => by simp at h)
          intro q _ hqm
          simp [halfPeriodPerturb, hqm, hm_ne.symm]
        · simp [halfPeriodPerturb, hm_ne]
      · simp only [hp2, ite_false]
        refine Finset.sum_eq_zero fun q _ => ?_
        simp [halfPeriodPerturb, hp1, hp2]
  simp only [hinner]
  have htwo : ∀ f : ZMod (2 * m) → ℂ,
      (∀ p, p ≠ (m : ZMod (2 * m)) → p ≠ 0 → f p = 0) →
      (∑ p : ZMod (2 * m), f p) = f (m : ZMod (2 * m)) + f 0 := by
    intro f hf
    have hsub : ∑ p : ZMod (2 * m), f p =
        ∑ p ∈ ({(m : ZMod (2 * m)), 0} : Finset (ZMod (2 * m))), f p := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro p _ hp
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
      exact hf p hp.1 hp.2
    rw [hsub, Finset.sum_pair hm_ne]
  rw [htwo _ (fun p h1 h2 => by simp [h1, h2])]
  simp only [ite_true, hm_ne.symm, ite_false, hnegm]
  push_cast
  ring

/-- Informational incompleteness in even dimension `N = 2m` (Sec. III, Eq. (14) of
`0910.5943v1`, pp. 2–3): for any matrix `ρ` and any `c ≠ 0`, `ρ + halfPeriodPerturb m c ≠ ρ`
yet all equidistant measurement probabilities coincide:
`equidistProb w (ρ + Δ) s j = equidistProb w ρ s j`. -/
public theorem even_not_informationally_complete {m : ℕ} [NeZero (2 * m)] (hm : 0 < m)
    (w : ZMod (2 * m) → ℝ) (ρ : Matrix (ZMod (2 * m)) (ZMod (2 * m)) ℂ)
    (c : ℝ) (hc : c ≠ 0) :
    ρ + halfPeriodPerturb m c ≠ ρ ∧
      ∀ s j : ZMod (2 * m), equidistProb w (ρ + halfPeriodPerturb m c) s j = equidistProb w ρ s j := by
  constructor
  · intro heq
    have h0 : halfPeriodPerturb m c 0 (m : ZMod (2 * m)) = 0 := by
      have h1 := congrFun (congrFun heq 0) (m : ZMod (2 * m))
      simp only [Matrix.add_apply] at h1
      linear_combination h1
    simp only [halfPeriodPerturb, Matrix.of_apply, and_self, ite_true] at h0
    have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
    exact mul_ne_zero hc' hI h0
  · intro s j
    rw [equidistProb_add, even_halfPeriod_unobservable hm w c s j, add_zero]

end QatlibQuantumMeasurement.Papers.EquidistQST09

end
