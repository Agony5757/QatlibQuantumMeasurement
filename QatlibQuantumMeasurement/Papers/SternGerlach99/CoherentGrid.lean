module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.RingTheory.RootsOfUnity.Complex

@[expose] public section

/-!
# Coherent Stern–Gerlach sampling on circles

The angular selection identity in Eq. (12) of quant-ph/9903067v1 uses
zero-based samples on each circle. For integer spin the unshifted blocks
have a transposed Vandermonde factorization at the radii in Eq. (18).
-/

open scoped Matrix

namespace QatlibQuantumMeasurement.Papers.SternGerlach99

variable {n : ℕ}

/-- The row of the coefficient at column `k` in Fourier mode `m`, as in Eq. (15). -/
def cyclicRow (m k : Fin n) : Fin n :=
  if h : k.val + m.val < n then
    ⟨k.val + m.val, h⟩
  else
    ⟨k.val + m.val - n, by have hk := k.isLt; have hm := m.isLt; omega⟩

/-- The radial power in both branches of Eq. (13). -/
def radialPower (m k : Fin n) : ℕ := k.val + (cyclicRow m k).val

/-- The phase contributed by the wrapped branch of Eq. (12), for an angle
offset whose unit-complex representative is `η`. -/
noncomputable def wrapPhase (η : ℂ) (m k : Fin n) : ℂ :=
  if k.val + m.val < n then 1 else η ^ n

/-- Samples on the unit circle, with `η` giving the offset and `ω` the spacing. -/
def angularSample (ω η : ℂ) (j : Fin n) : ℂ := η * ω ^ j.val

private theorem row_cast (m k : Fin n) :
    ((cyclicRow m k).val : ℤ) =
      if k.val + m.val < n then (k.val : ℤ) + m.val else (k.val : ℤ) + m.val - n := by
  by_cases hs : k.val + m.val < n
  · rw [cyclicRow, dite_eq_left hs, ite_eq_left hs]
    exact Nat.cast_add _ _
  · have hle : n ≤ k.val + m.val := Nat.le_of_not_gt hs
    rw [cyclicRow, dite_eq_right hs, ite_eq_right hs]
    change ((k.val + m.val - n : ℕ) : ℤ) = _
    rw [Nat.cast_sub hle, Nat.cast_add]

private theorem row_difference_eq_zero {a b : Fin n}
    (h : (n : ℤ) ∣ (a.val : ℤ) - b.val) : a = b := by
  have ha := a.isLt
  have hb := b.isLt
  have habs : |(a.val : ℤ) - b.val| < (n : ℤ) :=
    abs_lt.mpr ⟨by omega, by omega⟩
  have hz := Int.eq_zero_of_dvd_of_nonneg_of_lt (abs_nonneg _) habs ((dvd_abs _ _).mpr h)
  apply Fin.ext
  exact_mod_cast (sub_eq_zero.mp (abs_eq_zero.mp hz))

private theorem angle_divisible_iff (m k l : Fin n) :
    (n : ℤ) ∣ ((m.val : ℤ) + k.val - l.val) ↔ l = cyclicRow m k := by
  have hk := k.isLt
  have hm := m.isLt
  by_cases hs : k.val + m.val < n
  · have hrow : ((cyclicRow m k).val : ℤ) = (m.val : ℤ) + k.val := by
      rw [row_cast, ite_eq_left hs, add_comm]
    rw [← hrow]
    constructor
    · intro h
      exact (row_difference_eq_zero h).symm
    · rintro rfl
      simp
  · have hrow : ((cyclicRow m k).val : ℤ) = (m.val : ℤ) + k.val - n := by
      rw [row_cast, ite_eq_right hs, add_comm (k.val : ℤ)]
    constructor
    · intro h
      have hdiff : (n : ℤ) ∣ ((cyclicRow m k).val : ℤ) - l.val := by
        convert dvd_sub h (dvd_refl (n : ℤ)) using 1
        omega
      exact (row_difference_eq_zero hdiff).symm
    · rintro rfl
      have heq : (m.val : ℤ) + k.val - (cyclicRow m k).val = n := by omega
      rw [heq]

private theorem sum_root_pow (ω : ℂ) (hω : IsPrimitiveRoot ω n) (e : ℤ) :
    ∑ j : Fin n, (ω ^ e) ^ j.val = if (n : ℤ) ∣ e then (n : ℂ) else 0 := by
  by_cases hd : (n : ℤ) ∣ e
  · simp [(hω.zpow_eq_one_iff_dvd e).mpr hd, hd]
  · rw [ite_eq_right hd, Fin.sum_univ_eq_sum_range]
    have hw : ω ^ e ≠ 1 := fun h => hd ((hω.zpow_eq_one_iff_dvd e).mp h)
    have hn : (ω ^ e) ^ n = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hω.pow_eq_one,
        one_zpow]
    have hprod := geom_sum_mul (ω ^ e) n
    rw [hn, sub_self] at hprod
    exact (mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr hw)

/-- Equation (12). At the selected cyclic row the angular average is one on
the direct branch and `ηⁿ` on the wrapped branch. All other rows vanish. -/
theorem angularAverage (ω η : ℂ) (hω : IsPrimitiveRoot ω n) (m k l : Fin n) :
    (n : ℂ)⁻¹ * (∑ j : Fin n,
      (angularSample ω η j) ^ ((m.val : ℤ) + k.val - l.val)) =
      if l = cyclicRow m k then wrapPhase η m k else 0 := by
  let e : ℤ := (m.val : ℤ) + k.val - l.val
  change (n : ℂ)⁻¹ * (∑ j : Fin n, (angularSample ω η j) ^ e) = _
  have hterm (j : Fin n) :
      (angularSample ω η j) ^ e = η ^ e * (ω ^ e) ^ j.val := by
    rw [angularSample, mul_zpow, ← zpow_natCast ω j.val, ← zpow_mul, zpow_mul',
      zpow_natCast]
  simp_rw [hterm]
  rw [← Finset.mul_sum, sum_root_pow ω hω e]
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt m.isLt))
  by_cases hl : l = cyclicRow m k
  · have hd : (n : ℤ) ∣ e := (angle_divisible_iff m k l).mpr hl
    rw [ite_eq_left hd, ite_eq_left hl]
    rw [mul_left_comm, inv_mul_cancel₀ hn, mul_one]
    subst l
    have hk := k.isLt
    have hm := m.isLt
    by_cases hs : k.val + m.val < n
    · have he : e = 0 := by
        dsimp [e]
        rw [row_cast, ite_eq_left hs]
        omega
      simp [he, wrapPhase, hs]
    · have he : e = n := by
        dsimp [e]
        rw [row_cast, ite_eq_right hs]
        omega
      simp [he, wrapPhase, hs]
  · have hd : ¬ (n : ℤ) ∣ e := fun h => hl ((angle_divisible_iff m k l).mp h)
    simp [hd, hl]

/-- The matrix of Eq. (13) for a radius and a phase offset on each circle. -/
noncomputable def radialBlock (radius : Fin n → ℝ) (offset : Fin n → ℂ)
    (m : Fin n) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun q k => ((radius q : ℝ) : ℂ) ^ radialPower m k * wrapPhase (offset q) m k

/-- Equation (9) for the supplied rescaled coefficient matrix and a stereographic point. -/
def coherentData (ρ : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) : ℂ :=
  ∑ k : Fin n, ∑ l : Fin n, star z ^ l.val * z ^ k.val * ρ l k

/-- The angular transform of a circle's samples, Eq. (14). -/
noncomputable def fourierMode (ω η : ℂ) (samples : Fin n → ℂ) (m : Fin n) : ℂ :=
  (n : ℂ)⁻¹ * ∑ j : Fin n, angularSample ω η j ^ m.val * samples j

/-- The reordered coefficient vector in Eq. (15). -/
def modeCoefficients (ρ : Matrix (Fin n) (Fin n) ℂ) (m : Fin n) : Fin n → ℂ :=
  fun k => ρ (cyclicRow m k) k

private theorem coherentMonomial (R : ℝ) (x : ℂ) (hx : ‖x‖ = 1) (k l : ℕ) :
    star ((R : ℂ) * x) ^ l * ((R : ℂ) * x) ^ k =
      (R : ℂ) ^ (k + l) * x ^ ((k : ℤ) - l) := by
  have hn : x ≠ 0 := by
    intro he
    simp [he] at hx
  have hstar : star ((R : ℂ) * x) = (R : ℂ) * x⁻¹ := by
    rw [Complex.star_def, map_mul, Complex.conj_ofReal, Complex.inv_eq_conj hx]
  rw [hstar, mul_pow, mul_pow, pow_add, zpow_natCast_sub_natCast₀ hn,
    div_eq_mul_inv, inv_pow]
  ring

/-- Equations (9)–(17). The Fourier transform of the rescaled samples equals
the physical-radius block applied to the corresponding reordered coefficients. -/
theorem fourierMode_coherentData (radius : Fin n → ℝ) (offset : Fin n → ℂ)
    (ω : ℂ) (hω : IsPrimitiveRoot ω n) (hunit : ∀ q, ‖offset q‖ = 1)
    (ρ : Matrix (Fin n) (Fin n) ℂ) (m q : Fin n) :
    fourierMode ω (offset q)
      (fun j => coherentData ρ ((radius q : ℂ) * angularSample ω (offset q) j)) m =
      (radialBlock radius offset m).mulVec (modeCoefficients ρ m) q := by
  let x (j : Fin n) := angularSample ω (offset q) j
  have hn := Nat.ne_of_gt (Nat.zero_lt_of_lt m.isLt)
  have hunitx (j : Fin n) : ‖x j‖ = 1 := by
    simp [x, angularSample, norm_pow, hunit q, hω.norm'_eq_one hn]
  have hne (j : Fin n) : x j ≠ 0 := by
    intro he
    have h := hunitx j
    simp [he] at h
  have hpow (j : Fin n) (k l : Fin n) :
      x j ^ m.val * x j ^ ((k.val : ℤ) - l.val) =
        x j ^ ((m.val : ℤ) + k.val - l.val) := by
    rw [← zpow_natCast (x j) m.val, ← zpow_add₀ (hne j)]
    congr 1
    ring
  let weight (k l : Fin n) := (radius q : ℂ) ^ (k.val + l.val) * ρ l k
  calc
    _ = ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          (n : ℂ)⁻¹ * (weight k l * x j ^ ((m.val : ℤ) + k.val - l.val)) := by
      change (n : ℂ)⁻¹ * (∑ j, x j ^ m.val * coherentData ρ ((radius q : ℂ) * x j)) = _
      simp only [coherentData, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      rw [coherentMonomial _ _ (hunitx j), ← hpow j k l]
      unfold weight
      ring
    _ = ∑ k : Fin n, ∑ l : Fin n, weight k l *
          ((n : ℂ)⁻¹ * ∑ j : Fin n, x j ^ ((m.val : ℤ) + k.val - l.val)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    _ = _ := by
      simp only [x, angularAverage ω (offset q) hω, Matrix.mulVec, dotProduct, radialBlock,
        Matrix.of_apply, modeCoefficients]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp_rw [mul_ite, mul_zero]
      simp [weight, radialPower, mul_assoc, mul_comm]

/-- Equation (18) at integer spin, with `q = 0,…,2s`. -/
noncomputable def integerRadius (s : ℕ) (r : ℝ) (q : Fin (2 * s + 1)) : ℝ :=
  r ^ ((s : ℤ) - q.val)

/-- The actual unshifted integer-spin block, with the radii in Eq. (18). -/
noncomputable def integerBlock (s : ℕ) (r : ℝ) (m : Fin (2 * s + 1)) :
    Matrix (Fin (2 * s + 1)) (Fin (2 * s + 1)) ℂ :=
  radialBlock (integerRadius s r) (fun _ => 1) m

/-- The nodes of Eq. (19) are distinct in every mode at integer spin.
The direct and wrapped exponent lists have opposite parity. -/
theorem radialPower_injective (s : ℕ) (m : Fin (2 * s + 1)) :
    Function.Injective (radialPower m) := by
  intro a b hab
  have ha := a.isLt
  have hb := b.isLt
  have hm := m.isLt
  apply Fin.ext
  by_cases hsa : a.val + m.val < 2 * s + 1 <;>
    by_cases hsb : b.val + m.val < 2 * s + 1 <;>
    simp only [radialPower, cyclicRow, hsa, hsb, dite_true, dite_false] at hab <;> omega

private noncomputable def node (r : ℝ) (m k : Fin n) : ℂ :=
  (r : ℂ) ^ radialPower m k

private theorem node_ne_zero {r : ℝ} (hr : 0 < r) (m k : Fin n) :
    node r m k ≠ 0 :=
  pow_ne_zero _ (by exact_mod_cast hr.ne')

private theorem integerBlock_factor (s : ℕ) {r : ℝ} (hr : 0 < r) (m : Fin (2 * s + 1)) :
    integerBlock s r m =
      (Matrix.vandermonde fun k => (node r m k)⁻¹)ᵀ *
        Matrix.diagonal (fun k => node r m k ^ s) := by
  ext q k
  rw [Matrix.mul_diagonal]
  change ((integerRadius s r q : ℝ) : ℂ) ^ radialPower m k * wrapPhase 1 m k =
    ((node r m k)⁻¹) ^ q.val * node r m k ^ s
  have hrpow : ((integerRadius s r q : ℝ) : ℂ) = (r : ℂ) ^ ((s : ℤ) - q.val) := by
    unfold integerRadius
    norm_cast
  have hp : wrapPhase 1 m k = 1 := by
    unfold wrapPhase
    split_ifs <;> simp
  rw [hrpow, hp, mul_one, ← zpow_natCast, ← zpow_mul, zpow_mul',
    zpow_natCast, ← node, zpow_natCast_sub_natCast₀ (node_ne_zero hr m k), div_eq_mul_inv,
    inv_pow, mul_comm]

/-- Equations (18)–(21). Each actual unshifted geometric-radius block for
integer spin has nonzero determinant when `r > 0` and `r ≠ 1`. -/
theorem integerBlock_det_ne_zero (s : ℕ) {r : ℝ} (hr : 0 < r) (hr1 : r ≠ 1)
    (m : Fin (2 * s + 1)) : (integerBlock s r m).det ≠ 0 := by
  have hnodes : Function.Injective (node r m) := by
    intro a b h
    apply radialPower_injective s m
    apply pow_right_injective₀ hr hr1
    change (r : ℂ) ^ radialPower m a = (r : ℂ) ^ radialPower m b at h
    exact_mod_cast h
  rw [integerBlock_factor s hr m, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]
  exact mul_ne_zero (Matrix.det_vandermonde_ne_zero_iff.mpr (inv_injective.comp hnodes))
    (Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (node_ne_zero hr m k))

/-- Explicit inverse recovery of the coefficient vector from the Fourier block data. -/
theorem integerBlock_recover (s : ℕ) {r : ℝ} (hr : 0 < r) (hr1 : r ≠ 1)
    (m : Fin (2 * s + 1)) (v : Fin (2 * s + 1) → ℂ) :
    ((integerBlock s r m)⁻¹).mulVec ((integerBlock s r m).mulVec v) = v := by
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr
    (integerBlock_det_ne_zero s hr hr1 m)), Matrix.one_mulVec]

/-- The sampled table for the unshifted geometric integer-spin grid. -/
noncomputable def integerGridData (s : ℕ) (r : ℝ) (ω : ℂ)
    (ρ : Matrix (Fin (2 * s + 1)) (Fin (2 * s + 1)) ℂ) (q j : Fin (2 * s + 1)) : ℂ :=
  coherentData ρ ((integerRadius s r q : ℂ) * angularSample ω 1 j)

/-- Apply the source Fourier transform to the supplied rescaled sample table
and invert the integer-spin block to recover its complete mode vector. -/
theorem integerGrid_recoverMode (s : ℕ) {r : ℝ} (hr : 0 < r) (hr1 : r ≠ 1)
    (ω : ℂ) (hω : IsPrimitiveRoot ω (2 * s + 1))
    (ρ : Matrix (Fin (2 * s + 1)) (Fin (2 * s + 1)) ℂ) (m : Fin (2 * s + 1)) :
    ((integerBlock s r m)⁻¹).mulVec
      (fun q => fourierMode ω 1 (integerGridData s r ω ρ q) m) = modeCoefficients ρ m := by
  have hf : (fun q => fourierMode ω 1 (integerGridData s r ω ρ q) m) =
      (integerBlock s r m).mulVec (modeCoefficients ρ m) := by
    funext q
    exact fourierMode_coherentData (integerRadius s r) (fun _ => 1) ω hω (by simp) ρ m q
  rw [hf, integerBlock_recover s hr hr1]

private theorem cyclicRow_surjective (k : Fin n) : Function.Surjective (cyclicRow · k) := by
  intro l
  have hk := k.isLt
  have hl := l.isLt
  by_cases h : k.val ≤ l.val
  · let m : Fin n := ⟨l.val - k.val, by omega⟩
    have hsum : k.val + m.val < n := by change k.val + (l.val - k.val) < n; omega
    refine ⟨m, Fin.ext ?_⟩
    change (cyclicRow m k).val = l.val
    rw [cyclicRow, dite_eq_left hsum]
    change k.val + (l.val - k.val) = l.val
    omega
  · let m : Fin n := ⟨n + l.val - k.val, by omega⟩
    have hsum : ¬k.val + m.val < n := by change ¬k.val + (n + l.val - k.val) < n; omega
    refine ⟨m, Fin.ext ?_⟩
    change (cyclicRow m k).val = l.val
    rw [cyclicRow, dite_eq_right hsum]
    change k.val + (n + l.val - k.val) - n = l.val
    omega

/-- Exact identifiability of the rescaled coefficient matrix from the
`(2s+1)²` samples of the integer-spin grid. -/
theorem integerGrid_injective (s : ℕ) {r : ℝ} (hr : 0 < r) (hr1 : r ≠ 1)
    (ω : ℂ) (hω : IsPrimitiveRoot ω (2 * s + 1)) :
    Function.Injective (integerGridData s r ω) := by
  intro ρ σ h
  ext l k
  obtain ⟨m, hm⟩ := cyclicRow_surjective k l
  have hρ := integerGrid_recoverMode s hr hr1 ω hω ρ m
  have hσ := integerGrid_recoverMode s hr hr1 ω hω σ m
  rw [h] at hρ
  have he := congrFun (hρ.symm.trans hσ) k
  simpa only [modeCoefficients, hm] using he

end QatlibQuantumMeasurement.Papers.SternGerlach99
