module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Sequential measurement tomography in Fourier-conjugated bases

Formalization of the finite-dimensional Fourier-conjugate-basis core of
Antonio Di Lorenzo, *Quantum state tomography from sequential measurement of two
variables in a single setup* (arXiv:1303.7154v1), Eqs. (1), (3), (4), and
(14)–(17).

For any finite dimension `d ≥ 1`:

* `fourierPhase d k = exp (2 π i k / d)` satisfies the discrete Dirichlet-kernel
  orthogonality identity `(1 / d) ∑_{b : Fin d} exp (2 π i b k / d) = δ_{d ∣ k}`;
* the `d × d` Fourier-conjugate basis matrix `U_{a,b} = (1 / √d) exp (2 π i a b / d)`
  of Eq. (14) is unitary (`U† U = 1` and `U U† = 1`);
* the discrete Moyal quasicharacteristic transform of Eq. (1) is inverted
  exactly by Eq. (4);
* for `n, a ∈ [1 - d, d - 1]` with `n ≠ 0`, the alias involution
  `n̄ = n - sgn(n) d` is involutive and `d ∣ (n - a)` holds if and only if
  `a = n` or `a = n̄` (the two-term collapse of Eq. (16)), whereas for `n = 0`
  only `a = 0` survives (Eq. (17));
* the resulting `2 × 2` linear system of Eq. (3) is uniquely inverted whenever
  its probe determinant and readout smearing factors are nonzero.
-/

namespace QatlibQuantumMeasurement.Papers.SeqFourier13

@[expose] public section

noncomputable section

/-- Primitive `d`-th root of unity `ω^k = exp (2 π i k / d)` for an integer
frequency `k : ℤ`. -/
public def fourierPhase (d : ℕ) (k : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (d : ℂ))

/-- Eq. (14): the unitary `d × d` discrete Fourier transform matrix
`U_{a,b} = (1 / √d) exp (2 π i a b / d)` connecting Fourier-conjugated bases. -/
public def fourierMatrix (d : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun a b => ((Real.sqrt (d : ℝ) : ℂ)⁻¹) * fourierPhase d ((a.1 : ℤ) * (b.1 : ℤ))

/-- Eq. (1): discrete Moyal quasicharacteristic transform in the first variable
at frequency `nA : Fin d`. -/
public def moyalTransform {d : ℕ} (f : Fin d → ℂ) (nA : Fin d) : ℂ :=
  ∑ k : Fin d, fourierPhase d ((nA.1 : ℤ) * (k.1 : ℤ)) * f k

/-- Eq. (4): inverse discrete Fourier transform recovering the density-matrix
elements from the Moyal quasicharacteristic function. -/
public def invMoyalTransform {d : ℕ} (M : Fin d → ℂ) (k : Fin d) : ℂ :=
  ((d : ℂ)⁻¹) * ∑ nA : Fin d, fourierPhase d (-((nA.1 : ℤ) * (k.1 : ℤ))) * M nA

/-- Alias partner `n̄ = n - sgn(n) d` on `[1 - d, d - 1] \ {0}` in Eq. (3) and
Eq. (16) of 1303.7154v1. -/
public def aliasPartner (d : ℕ) (n : ℤ) : ℤ :=
  if 0 < n then n - (d : ℤ) else n + (d : ℤ)

private theorem fourierPhase_add (d : ℕ) (j k : ℤ) :
    fourierPhase d (j + k) = fourierPhase d j * fourierPhase d k := by
  unfold fourierPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem fourierPhase_nat_mul (d : ℕ) (n : ℕ) (k : ℤ) :
    fourierPhase d ((n : ℤ) * k) = (fourierPhase d k) ^ n := by
  induction n with
  | zero =>
      simp [fourierPhase]
  | succ n ih =>
      have h : (((n + 1 : ℕ) : ℤ) * k) = ((n : ℤ) * k) + k := by push_cast; ring
      rw [h, fourierPhase_add, ih, pow_succ]

private theorem fourierPhase_eq_one_iff {d : ℕ} (hd : 0 < d) (k : ℤ) :
    fourierPhase d k = 1 ↔ (d : ℤ) ∣ k := by
  unfold fourierPhase
  rw [Complex.exp_eq_one_iff]
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hd)
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have h1 : (2 * Real.pi * Complex.I) * (k : ℂ) =
        (2 * Real.pi * Complex.I) * ((d : ℂ) * (m : ℂ)) := by
      have hmul := congrArg (fun z : ℂ => z * (d : ℂ)) hm
      have hdiv : 2 * Real.pi * Complex.I * (k : ℂ) / (d : ℂ) * (d : ℂ) =
          2 * Real.pi * Complex.I * (k : ℂ) := div_mul_cancel₀ _ hdC
      rw [hdiv] at hmul
      linear_combination hmul
    have h2 : (k : ℂ) = (d : ℂ) * (m : ℂ) := mul_left_cancel₀ h2piI h1
    exact_mod_cast h2
  · rintro ⟨m, rfl⟩
    refine ⟨m, ?_⟩
    push_cast
    field_simp [hdC]

/-- Discrete Dirichlet-kernel / root-of-unity orthogonality identity behind
Eqs. (4), (15), and (16) of 1303.7154v1:
`(1 / d) ∑_{b : Fin d} exp (2 π i b k / d) = 1` if `d ∣ k` and `0` otherwise. -/
public theorem dirichlet_sum {d : ℕ} (hd : 0 < d) (k : ℤ) :
    ((d : ℂ)⁻¹) * ∑ b : Fin d, fourierPhase d ((b.1 : ℤ) * k) =
      if (d : ℤ) ∣ k then 1 else 0 := by
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hd)
  split_ifs with hdiv
  · have h1 : fourierPhase d k = 1 := (fourierPhase_eq_one_iff hd k).mpr hdiv
    have hterm : ∀ b : Fin d, fourierPhase d ((b.1 : ℤ) * k) = 1 := by
      intro b
      rw [fourierPhase_nat_mul, h1, one_pow]
    simp [Finset.sum_congr rfl (fun b _ => hterm b), inv_mul_cancel₀ hdC]
  · have hne : fourierPhase d k ≠ 1 := fun h => hdiv ((fourierPhase_eq_one_iff hd k).mp h)
    have hsum_eq : ∑ b : Fin d, fourierPhase d ((b.1 : ℤ) * k) =
        ∑ b ∈ Finset.range d, (fourierPhase d k) ^ b := by
      rw [Fin.sum_univ_eq_sum_range (fun n => fourierPhase d ((n : ℤ) * k))]
      exact Finset.sum_congr rfl fun n _ => fourierPhase_nat_mul d n k
    have hpow : (fourierPhase d k) ^ d = 1 := by
      rw [← fourierPhase_nat_mul]
      exact (fourierPhase_eq_one_iff hd _).mpr ⟨k, rfl⟩
    have hgeom : (fourierPhase d k - 1) * ∑ b ∈ Finset.range d, (fourierPhase d k) ^ b = 0 := by
      rw [mul_comm, geom_sum_mul, hpow, sub_self]
    have hzero : ∑ b ∈ Finset.range d, (fourierPhase d k) ^ b = 0 :=
      (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hne)
    rw [hsum_eq, hzero, mul_zero]

/-- Specialization of `dirichlet_sum` to indices `a, c : Fin d`:
`(1 / d) ∑_{b : Fin d} exp (2 π i b (a - c) / d) = δ_{ac}`. -/
public theorem dirichlet_fin {d : ℕ} (hd : 0 < d) (a c : Fin d) :
    ((d : ℂ)⁻¹) * ∑ b : Fin d, fourierPhase d ((b.1 : ℤ) * ((a.1 : ℤ) - (c.1 : ℤ))) =
      if a = c then 1 else 0 := by
  rw [dirichlet_sum hd]
  have hiff : (d : ℤ) ∣ ((a.1 : ℤ) - (c.1 : ℤ)) ↔ a = c := by
    constructor
    · rintro ⟨m, hm⟩
      have ha : (a.1 : ℤ) < (d : ℤ) := by exact_mod_cast a.2
      have hc : (c.1 : ℤ) < (d : ℤ) := by exact_mod_cast c.2
      have ha0 : (0 : ℤ) ≤ (a.1 : ℤ) := Int.natCast_nonneg _
      have hc0 : (0 : ℤ) ≤ (c.1 : ℤ) := Int.natCast_nonneg _
      have hm0 : m = 0 := by nlinarith
      rw [hm0, mul_zero] at hm
      have heq : (a.1 : ℤ) = (c.1 : ℤ) := by linarith
      exact Fin.ext (by exact_mod_cast heq)
    · rintro rfl
      simp
  simp [hiff]

private theorem star_fourierPhase (d : ℕ) (k : ℤ) :
    starRingEnd ℂ (fourierPhase d k) = fourierPhase d (-k) := by
  unfold fourierPhase
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    map_intCast, map_natCast, Int.cast_neg]
  ring

/-- Eq. (14): left unitarity `U† U = 1` of the Fourier-conjugate basis matrix. -/
public theorem fourierMatrix_conjTranspose_mul {d : ℕ} (hd : 0 < d) :
    (fourierMatrix d).conjTranspose * fourierMatrix d = 1 := by
  ext a c
  have hsqrt : ((Real.sqrt (d : ℝ) : ℂ)⁻¹) * ((Real.sqrt (d : ℝ) : ℂ)⁻¹) = ((d : ℂ)⁻¹) := by
    have h : ((Real.sqrt (d : ℝ))⁻¹ * (Real.sqrt (d : ℝ))⁻¹ : ℝ) = ((d : ℝ)⁻¹) := by
      rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg d)]
    have hC : (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) =
        (((d : ℝ)⁻¹ : ℝ) : ℂ) := by exact_mod_cast h
    simpa [Complex.ofReal_inv, Complex.ofReal_natCast] using hC
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, fourierMatrix, Matrix.of_apply,
    Matrix.one_apply, Complex.star_def, map_mul, map_inv₀, Complex.conj_ofReal,
    star_fourierPhase]
  have hterm : ∀ b : Fin d,
      (↑√↑d)⁻¹ * fourierPhase d (-((b.1 : ℤ) * (a.1 : ℤ))) *
        ((↑√↑d)⁻¹ * fourierPhase d ((b.1 : ℤ) * (c.1 : ℤ))) =
      ((d : ℂ)⁻¹) * fourierPhase d ((b.1 : ℤ) * ((c.1 : ℤ) - (a.1 : ℤ))) := by
    intro b
    calc (↑√↑d)⁻¹ * fourierPhase d (-((b.1 : ℤ) * (a.1 : ℤ))) *
            ((↑√↑d)⁻¹ * fourierPhase d ((b.1 : ℤ) * (c.1 : ℤ)))
        = ((↑√↑d)⁻¹ * (↑√↑d)⁻¹) *
            (fourierPhase d (-((b.1 : ℤ) * (a.1 : ℤ))) * fourierPhase d ((b.1 : ℤ) * (c.1 : ℤ))) := by
            ring
      _ = ((d : ℂ)⁻¹) * fourierPhase d (-((b.1 : ℤ) * (a.1 : ℤ)) + (b.1 : ℤ) * (c.1 : ℤ)) := by
            rw [hsqrt, ← fourierPhase_add]
      _ = ((d : ℂ)⁻¹) * fourierPhase d ((b.1 : ℤ) * ((c.1 : ℤ) - (a.1 : ℤ))) := by
            congr 2
            ring
  rw [Finset.sum_congr rfl (fun b _ => hterm b), ← Finset.mul_sum, dirichlet_fin hd c a]
  simp [eq_comm]

/-- Eq. (14): right unitarity `U U† = 1` of the Fourier-conjugate basis matrix. -/
public theorem fourierMatrix_mul_conjTranspose {d : ℕ} (hd : 0 < d) :
    fourierMatrix d * (fourierMatrix d).conjTranspose = 1 := by
  have hsymm : (fourierMatrix d).transpose = fourierMatrix d := by
    ext a b
    simp [fourierMatrix, mul_comm]
  have hsymmH : (fourierMatrix d).conjTranspose.transpose = (fourierMatrix d).conjTranspose := by
    ext a b
    simp [fourierMatrix, Matrix.conjTranspose_apply, mul_comm]
  have hleft := fourierMatrix_conjTranspose_mul hd
  have ht := congrArg Matrix.transpose hleft
  rw [Matrix.transpose_mul, Matrix.transpose_one, hsymm, hsymmH] at ht
  exact ht

/-- Eq. (4) inverts Eq. (1): exact discrete Fourier recovery of the density
matrix from its Moyal quasicharacteristic function. -/
public theorem invMoyalTransform_moyalTransform {d : ℕ} (hd : 0 < d)
    (f : Fin d → ℂ) (k : Fin d) :
    invMoyalTransform (moyalTransform f) k = f k := by
  unfold invMoyalTransform moyalTransform
  have hexp :
      ∑ nA : Fin d, fourierPhase d (-((nA.1 : ℤ) * (k.1 : ℤ))) *
        ∑ j : Fin d, fourierPhase d ((nA.1 : ℤ) * (j.1 : ℤ)) * f j =
      ∑ j : Fin d, (∑ nA : Fin d, fourierPhase d ((nA.1 : ℤ) * ((j.1 : ℤ) - (k.1 : ℤ)))) * f j := by
    calc ∑ nA : Fin d, fourierPhase d (-((nA.1 : ℤ) * (k.1 : ℤ))) *
            ∑ j : Fin d, fourierPhase d ((nA.1 : ℤ) * (j.1 : ℤ)) * f j
        = ∑ nA : Fin d, ∑ j : Fin d,
            fourierPhase d (-((nA.1 : ℤ) * (k.1 : ℤ))) *
              (fourierPhase d ((nA.1 : ℤ) * (j.1 : ℤ)) * f j) := by
            refine Finset.sum_congr rfl fun nA _ => Finset.mul_sum _ _ _
      _ = ∑ j : Fin d, ∑ nA : Fin d,
            fourierPhase d ((nA.1 : ℤ) * ((j.1 : ℤ) - (k.1 : ℤ))) * f j := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun nA _ => ?_
            rw [← mul_assoc, ← fourierPhase_add]
            congr 2
            ring
      _ = ∑ j : Fin d, (∑ nA : Fin d, fourierPhase d ((nA.1 : ℤ) * ((j.1 : ℤ) - (k.1 : ℤ)))) * f j := by
            refine Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
  rw [hexp, Finset.mul_sum]
  have hterm : ∀ j : Fin d,
      ((d : ℂ)⁻¹) * ((∑ nA : Fin d, fourierPhase d ((nA.1 : ℤ) * ((j.1 : ℤ) - (k.1 : ℤ)))) * f j) =
      if j = k then f j else 0 := by
    intro j
    rw [← mul_assoc, dirichlet_fin hd j k]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl (fun j _ => hterm j)]
  simp

/-- Eq. (3) involution property `φ̄̄_B = φ_B`: on `[1 - d, d - 1] \ {0}`, the
alias map `n ↦ n - sgn(n) d` is an involution. -/
public theorem aliasPartner_involutive {d : ℕ} {n : ℤ}
    (hlo : 1 - (d : ℤ) ≤ n) (hhi : n ≤ (d : ℤ) - 1) :
    aliasPartner d (aliasPartner d n) = n := by
  unfold aliasPartner
  split_ifs with h1 h2 h3
  · linarith
  · ring
  · ring
  · linarith

/-- Eq. (16) two-term alias collapse: for `n, a ∈ [1 - d, d - 1]` with `n ≠ 0`,
`d ∣ (n - a)` holds if and only if `a = n` or `a = aliasPartner d n`. -/
public theorem dvd_sub_iff_eq_or_aliasPartner {d : ℕ} (hd : 0 < d) {n a : ℤ}
    (hn_lo : 1 - (d : ℤ) ≤ n) (hn_hi : n ≤ (d : ℤ) - 1)
    (ha_lo : 1 - (d : ℤ) ≤ a) (ha_hi : a ≤ (d : ℤ) - 1) :
    (d : ℤ) ∣ (n - a) ↔ a = n ∨ a = aliasPartner d n := by
  have hdZ : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd
  constructor
  · rintro ⟨m, hm⟩
    have hm_bound : -1 ≤ m ∧ m ≤ 1 := by
      constructor <;> nlinarith
    have hm_cases : m = -1 ∨ m = 0 ∨ m = 1 := by omega
    rcases hm_cases with rfl | rfl | rfl
    · right
      unfold aliasPartner
      split_ifs with hpos
      · linarith
      · linarith
    · left
      linarith
    · right
      unfold aliasPartner
      split_ifs with hpos
      · linarith
      · linarith
  · rintro (rfl | rfl)
    · simp
    · unfold aliasPartner
      split_ifs
      · exact ⟨1, by ring⟩
      · exact ⟨-1, by ring⟩

/-- Eq. (17) single-term collapse at `φ_B = 0`: for `a ∈ [1 - d, d - 1]`,
`d ∣ (-a)` holds if and only if `a = 0`. -/
public theorem dvd_neg_iff_eq_zero {d : ℕ} (hd : 0 < d) {a : ℤ}
    (ha_lo : 1 - (d : ℤ) ≤ a) (ha_hi : a ≤ (d : ℤ) - 1) :
    (d : ℤ) ∣ (-a) ↔ a = 0 := by
  have hdZ : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd
  constructor
  · rintro ⟨m, hm⟩
    have hm0 : m = 0 := by nlinarith
    rw [hm0, mul_zero] at hm
    linarith
  · rintro rfl
    simp

/-- Closed-form `2 × 2` inversion of Eq. (3) of 1303.7154v1: from the measured
characteristic values `Z₁ = z₁ (a₁₁ x + a₁₂ y)` and `Z₂ = z₂ (a₂₁ x + a₂₂ y)`
at `(φ_A, φ_B)` and `(φ_A, φ̄_B)`, the two unknown Moyal values `x, y` are
uniquely recovered whenever `z₁ ≠ 0`, `z₂ ≠ 0`, and `a₁₁ a₂₂ - a₁₂ a₂₁ ≠ 0`. -/
public theorem invert_characteristic_pair {z₁ z₂ a₁₁ a₁₂ a₂₁ a₂₂ x y Z₁ Z₂ : ℂ}
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hdet : a₁₁ * a₂₂ - a₁₂ * a₂₁ ≠ 0)
    (h1 : Z₁ = z₁ * (a₁₁ * x + a₁₂ * y))
    (h2 : Z₂ = z₂ * (a₂₁ * x + a₂₂ * y)) :
    x = (a₂₂ * (Z₁ / z₁) - a₁₂ * (Z₂ / z₂)) / (a₁₁ * a₂₂ - a₁₂ * a₂₁) ∧
    y = (-a₂₁ * (Z₁ / z₁) + a₁₁ * (Z₂ / z₂)) / (a₁₁ * a₂₂ - a₁₂ * a₂₁) := by
  have h1' : Z₁ / z₁ = a₁₁ * x + a₁₂ * y := by
    rw [h1, mul_div_cancel_left₀ _ hz₁]
  have h2' : Z₂ / z₂ = a₂₁ * x + a₂₂ * y := by
    rw [h2, mul_div_cancel_left₀ _ hz₂]
  rw [h1', h2']
  constructor
  · rw [eq_div_iff hdet]
    ring
  · rw [eq_div_iff hdet]
    ring

end

end

end QatlibQuantumMeasurement.Papers.SeqFourier13
