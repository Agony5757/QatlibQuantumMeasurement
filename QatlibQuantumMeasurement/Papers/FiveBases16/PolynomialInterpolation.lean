module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Order.Compact
public import QatlibQuantumMeasurement.Papers.FiveBases16.FiveBases

/-!
# Carmeli–Heinosaari–Kech–Schultz–Toigo (2016), arXiv:1604.02970v1:
# Polynomial Interpolation, Explicit Chebyshev Five-Basis Construction, Stability, and Recovery

This module completes the remaining formalization targets (`c002`) of
*Efficient Pure State Quantum Tomography from Five Orthonormal Bases* (`1604.02970v1`):

1. **General orthogonal-polynomial Theorem 1** (`theorem1_poly_interpolation`):
   eliminates the `StatisticsSeparate` hypothesis of `FiveBases.lean` via degree-`2d - 2`
   polynomial root counting on `2d - 1` distinct real nodes, backward block induction
   using the phase condition `sin(j α) ≠ 0`, and positivity on 3-index test vectors.
2. **Explicit Chebyshev second-kind five orthonormal bases** (`chebyshevFiveBases`):
   constructs `B⁰, B¹, B², B³, B⁴` from `U_k` with `α = π / d`, proves exact orthonormality
   of all five bases (`chebyshevFiveBases_isAdmissible`), exact `5 * d` measurement outcomes,
   and unconditional pure-state determination (`chebyshevFiveBases_determines_pure_states`).
3. **Stability and Stable Recovery (Theorems 2, 3, and 4)**:
   proves compactness of the repaired unit-sphere cone `K = {X ∈ H(d)₁ : λ₂(X) ≤ 0}`,
   existence of the positive stability constant `c_Q = min_{X ∈ K} ‖M_Q(X)‖`,
   stability under perturbations `‖M_Q - M_{Q'}‖ < c_Q`, and the recovery bound
   `‖Y* - σ‖ ≤ (2 / c_Q) ε` for both Eq. (3) and Eq. (4).
4. **Source Erratum (`e001`)**:
   refutes the proof of Theorem 2 (p. 3), which asserts `K = φ⁻¹([0, +∞)^d) ∩ H(d)₁`;
   for every `d ≥ 2`, the negative-definite matrix `-(1 / √d) I_d` lies in `K` yet has
   `λ₁ < 0 ∉ [0, +∞)`.
-/

namespace QatlibQuantumMeasurement.Papers.FiveBases16

open scoped BigOperators
open Polynomial

/-! ## Helper lemmas bridging `cconj`, `Complex.conj`, and `qform` -/

private theorem cconj_eq_star (z : ℂ) : cconj z = starRingEnd ℂ z := by
  apply Complex.ext <;> simp [cconj]

@[simp] private theorem cconj_zero' : cconj (0 : ℂ) = 0 := by
  rw [cconj_eq_star, map_zero]

@[simp] private theorem cconj_one' : cconj (1 : ℂ) = 1 := by
  rw [cconj_eq_star, map_one]

@[simp] private theorem cconj_add' (x y : ℂ) : cconj (x + y) = cconj x + cconj y := by
  simp only [cconj_eq_star, map_add]

@[simp] private theorem cconj_neg' (x : ℂ) : cconj (-x) = -cconj x := by
  simp only [cconj_eq_star, map_neg]

@[simp] private theorem cconj_sub' (x y : ℂ) : cconj (x - y) = cconj x - cconj y := by
  simp only [cconj_eq_star, map_sub]

@[simp] private theorem cconj_mul' (x y : ℂ) : cconj (x * y) = cconj x * cconj y := by
  simp only [cconj_eq_star, map_mul]

@[simp] private theorem cconj_cconj' (x : ℂ) : cconj (cconj x) = x := by
  simp only [cconj_eq_star, starRingEnd_self_apply]

@[simp] private theorem cconj_ofReal (r : ℝ) : cconj (Complex.ofReal r) = Complex.ofReal r := by
  rw [cconj_eq_star, Complex.conj_ofReal]

private theorem nsq_eq_normSq (z : ℂ) : nsq z = Complex.normSq z := by
  rw [nsq, Complex.normSq_apply]
  ring

private theorem nsq_nonneg' (z : ℂ) : 0 ≤ nsq z := by
  rw [nsq_eq_normSq]
  exact Complex.normSq_nonneg z

private theorem nsq_eq_zero_iff (z : ℂ) : nsq z = 0 ↔ z = 0 := by
  rw [nsq_eq_normSq, Complex.normSq_eq_zero]

private theorem nsq_pos_of_ne_zero {z : ℂ} (hz : z ≠ 0) : 0 < nsq z := by
  rw [nsq_eq_normSq]
  exact Complex.normSq_pos.mpr hz

private theorem nsq_cconj' (z : ℂ) : nsq (cconj z) = nsq z := by
  simp [nsq, cconj]

private theorem nsq_neg' (z : ℂ) : nsq (-z) = nsq z := by
  simp [nsq]

private theorem nsq_ofReal_mul (r : ℝ) (z : ℂ) : nsq (Complex.ofReal r * z) = r ^ 2 * nsq z := by
  rw [nsq_eq_normSq, nsq_eq_normSq, map_mul, Complex.normSq_ofReal]
  ring

private theorem cconj_mul_self (z : ℂ) : cconj z * z = Complex.ofReal (nsq z) := by
  apply Complex.ext
  · rw [Complex.ofReal_re, nsq, Complex.mul_re]; simp [cconj]; ring
  · rw [Complex.ofReal_im, Complex.mul_im]; simp [cconj]; ring

private theorem mul_cconj_self (z : ℂ) : z * cconj z = Complex.ofReal (nsq z) := by
  rw [mul_comm, cconj_mul_self]

private theorem cconj_exp_I_mul (θ : ℝ) :
    cconj (Complex.exp (Complex.I * Complex.ofReal θ)) =
      Complex.exp (Complex.I * Complex.ofReal (-θ)) := by
  rw [cconj_eq_star, ← Complex.exp_conj]
  congr 1
  simp [mul_comm]

private theorem IsHermitian.sub' {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : IsHermitian A) (hB : IsHermitian B) : IsHermitian (A - B) := by
  intro i j
  show A j i - B j i = cconj (A i j - B i j)
  rw [cconj_sub', hA i j, hB i j]

private theorem IsHermitian.diag_im_zero {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : IsHermitian A) (k : Fin d) : (A k k).im = 0 := by
  have h := congrArg Complex.im (hA k k)
  simp [cconj] at h
  linarith

private theorem isHermitian_iff_mathlib {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    IsHermitian A ↔ A.IsHermitian := by
  constructor
  · intro h
    ext i j
    simp only [Matrix.conjTranspose_apply]
    rw [show star (A j i) = cconj (A j i) from (cconj_eq_star _).symm]
    exact (h j i).symm
  · intro h i j
    rw [cconj_eq_star]
    have hij := congrFun (congrFun h j) i
    simpa [Matrix.conjTranspose_apply] using hij.symm

private theorem qform_eq_re_dotProduct {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (x : Fin d → ℂ) :
    qform A x = (star x ⬝ᵥ A.mulVec x).re := by
  simp only [qform, dotProduct, Matrix.mulVec, Pi.star_apply, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show star (x i) = cconj (x i) from (cconj_eq_star _).symm]
  congr 1
  ring

/-- If a PSD Hermitian matrix `ρ` has zero `(k, k)` diagonal entry, then its entire
`k`-th row and `k`-th column vanish. -/
private theorem psd_row_col_zero_of_diag_zero {d : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : IsPosSemidef ρ) {k : Fin d} (hk : ρ k k = 0) (l : Fin d) :
    ρ k l = 0 ∧ ρ l k = 0 := by
  by_cases hkl : k = l
  · subst hkl; exact ⟨hk, hk⟩
  · suffices h : ρ k l = 0 by
      refine ⟨h, ?_⟩
      rw [hρ.1 k l, h, cconj_zero']
    by_contra hne
    have hpos : 0 < nsq (ρ k l) := nsq_pos_of_ne_zero hne
    set c : ℝ := (ρ l l).re + 1
    have hll_nonneg : 0 ≤ (ρ l l).re := by
      have h0 := hρ.2 (stdBasis l)
      rwa [qform_stdBasis] at h0
    have hc_pos : 0 < c := by linarith
    set z : ℂ := Complex.ofReal (-c / nsq (ρ k l)) * ρ k l
    set x : Fin d → ℂ := fun i => if i = k then z else if i = l then 1 else 0
    have hq := hρ.2 x
    have hkl' : l ≠ k := Ne.symm hkl
    have hq_eval : qform ρ x =
        (cconj z * ρ k l).re + (ρ l k * z).re + (ρ l l).re := by
      unfold qform
      have hsum_i : ∀ f : Fin d → ℝ, (∀ i, i ≠ k → i ≠ l → f i = 0) →
          ∑ i : Fin d, f i = f k + f l := by
        intro f hf
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
        have hl_mem : l ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hkl', Finset.mem_univ l⟩
        rw [← Finset.add_sum_erase _ _ hl_mem]
        have hzero : ∑ i ∈ (Finset.univ.erase k).erase l, f i = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          have h1 : i ≠ l := (Finset.mem_erase.mp hi).1
          have h2 : i ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          exact hf i h2 h1
        linarith
      rw [hsum_i]
      · rw [hsum_i, hsum_i]
        · simp only [x, hkl', ↓reduceIte, hk, mul_zero, zero_mul, cconj_one', one_mul, mul_one,
            Complex.zero_re, zero_add]
          ring
        · intro j hjk hjl
          simp [x, hjk, hjl]
        · intro j hjk hjl
          simp [x, hjk, hjl]
      · intro i hik hil
        refine Finset.sum_eq_zero fun j _ => ?_
        simp [x, hik, hil]
    have hterm1 : (cconj z * ρ k l).re = -c := by
      have hz_conj : cconj z = Complex.ofReal (-c / nsq (ρ k l)) * cconj (ρ k l) := by
        simp only [z, cconj_mul', cconj_ofReal]
      rw [hz_conj, mul_assoc, cconj_mul_self, ← Complex.ofReal_mul, Complex.ofReal_re]
      have hne0 : nsq (ρ k l) ≠ 0 := ne_of_gt hpos
      field_simp [hne0]
    have hterm2 : (ρ l k * z).re = -c := by
      rw [hρ.1 k l]
      simp only [z]
      have hrew : cconj (ρ k l) * (Complex.ofReal (-c / nsq (ρ k l)) * ρ k l) =
          Complex.ofReal (-c / nsq (ρ k l)) * (cconj (ρ k l) * ρ k l) := by ring
      rw [hrew, cconj_mul_self, ← Complex.ofReal_mul, Complex.ofReal_re]
      have hne0 : nsq (ρ k l) ≠ 0 := ne_of_gt hpos
      field_simp [hne0]
    rw [hq_eval, hterm1, hterm2] at hq
    linarith

/-- Key 3-index positivity step of the backward induction in Theorem 1 (p. 2):
if `ρ` is PSD, `t = ρ - |ψ⟩⟨ψ|` vanishes on `{r, k, n}²` except possibly `(r, k)` and `(k, r)`,
and `ψ n ≠ 0`, then `t r k = 0`. -/
private theorem entry_zero_of_psd_three_index {d : ℕ}
    {ψ : Fin d → ℂ} {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : IsPosSemidef ρ) {r k n : Fin d}
    (hrk : r ≠ k) (hrn : r ≠ n) (hkn : k ≠ n)
    (hψn : ψ n ≠ 0)
    (hdiag : ∀ i : Fin d, ρ i i = pureState ψ i i)
    (hrn_eq : ρ r n = pureState ψ r n)
    (hkn_eq : ρ k n = pureState ψ k n) :
    ρ r k = pureState ψ r k := by
  set t : Matrix (Fin d) (Fin d) ℂ := ρ - pureState ψ
  have ht_herm : IsHermitian t := IsHermitian.sub' hρ.1 (pureState_hermitian ψ)
  have ht_rr : t r r = 0 := by simp [t, hdiag r]
  have ht_kk : t k k = 0 := by simp [t, hdiag k]
  have ht_nn : t n n = 0 := by simp [t, hdiag n]
  have ht_rn : t r n = 0 := by simp [t, hrn_eq]
  have ht_kn : t k n = 0 := by simp [t, hkn_eq]
  have ht_nr : t n r = 0 := by rw [ht_herm r n, ht_rn, cconj_zero']
  have ht_nk : t n k = 0 := by rw [ht_herm k n, ht_kn, cconj_zero']
  set z : ℂ := -t r k
  set w : Fin d → ℂ := fun i =>
    if i = r then cconj (ψ n) * z
    else if i = k then cconj (ψ n)
    else if i = n then -(cconj (ψ r) * z + cconj (ψ k))
    else 0
  have hsum3 : ∀ f : Fin d → ℝ, (∀ i, i ≠ r → i ≠ k → i ≠ n → f i = 0) →
      ∑ i : Fin d, f i = f r + f k + f n := by
    intro f hf
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
    have hk_mem : k ∈ Finset.univ.erase r := Finset.mem_erase.mpr ⟨Ne.symm hrk, Finset.mem_univ k⟩
    rw [← Finset.add_sum_erase _ _ hk_mem]
    have hn_mem : n ∈ (Finset.univ.erase r).erase k :=
      Finset.mem_erase.mpr ⟨Ne.symm hkn, Finset.mem_erase.mpr ⟨Ne.symm hrn, Finset.mem_univ n⟩⟩
    rw [← Finset.add_sum_erase _ _ hn_mem]
    have hzero : ∑ i ∈ ((Finset.univ.erase r).erase k).erase n, f i = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have h1 := Finset.mem_erase.mp hi
      have h2 := Finset.mem_erase.mp h1.2
      have h3 := Finset.mem_erase.mp h2.2
      exact hf i h3.1 h2.1 h1.1
    linarith
  have hsum3C : ∀ f : Fin d → ℂ, (∀ i, i ≠ r → i ≠ k → i ≠ n → f i = 0) →
      ∑ i : Fin d, f i = f r + f k + f n := by
    intro f hf
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
    have hk_mem : k ∈ Finset.univ.erase r := Finset.mem_erase.mpr ⟨Ne.symm hrk, Finset.mem_univ k⟩
    rw [← Finset.add_sum_erase _ _ hk_mem]
    have hn_mem : n ∈ (Finset.univ.erase r).erase k :=
      Finset.mem_erase.mpr ⟨Ne.symm hkn, Finset.mem_erase.mpr ⟨Ne.symm hrn, Finset.mem_univ n⟩⟩
    rw [← Finset.add_sum_erase _ _ hn_mem]
    have hzero : ∑ i ∈ ((Finset.univ.erase r).erase k).erase n, f i = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have h1 := Finset.mem_erase.mp hi
      have h2 := Finset.mem_erase.mp h1.2
      have h3 := Finset.mem_erase.mp h2.2
      exact hf i h3.1 h2.1 h1.1
    rw [hzero, add_zero, add_assoc]
  have hkr : k ≠ r := Ne.symm hrk
  have hnr : n ≠ r := Ne.symm hrn
  have hnk : n ≠ k := Ne.symm hkn
  have hw_orth : vdot w ψ = 0 := by
    unfold vdot
    rw [hsum3C]
    · simp only [w, hkr, hnr, hnk, ↓reduceIte, cconj_mul', cconj_neg', cconj_add', cconj_cconj']
      ring
    · intro i hir hik hin
      simp [w, hir, hik, hin]
  have hq_pure : qform (pureState ψ) w = 0 := by
    rw [qform_pureState, hw_orth]
    simp [nsq]
  have hq_t : qform t w = -2 * nsq (ψ n) * nsq (t r k) := by
    unfold qform
    rw [hsum3]
    · rw [hsum3, hsum3, hsum3]
      · simp only [w, hkr, hnr, hnk, ↓reduceIte, ht_rr, ht_kk, ht_nn, ht_rn, ht_kn, ht_nr, ht_nk,
          mul_zero, zero_mul, Complex.zero_re, add_zero, zero_add]
        have h1 : (cconj (cconj (ψ n) * z) * t r k * cconj (ψ n)).re =
            -(nsq (ψ n) * nsq (t r k)) := by
          rw [cconj_mul', cconj_cconj']
          have hrew : ψ n * cconj z * t r k * cconj (ψ n) =
              (ψ n * cconj (ψ n)) * (cconj z * t r k) := by ring
          rw [hrew, mul_cconj_self]
          simp only [z, cconj_neg', neg_mul, cconj_mul_self, ← Complex.ofReal_neg,
            ← Complex.ofReal_mul, Complex.ofReal_re]
          ring
        have h2 : (cconj (cconj (ψ n)) * t k r * (cconj (ψ n) * z)).re =
            -(nsq (ψ n) * nsq (t r k)) := by
          rw [cconj_cconj', ht_herm r k]
          have hrew : ψ n * cconj (t r k) * (cconj (ψ n) * z) =
              (ψ n * cconj (ψ n)) * (cconj (t r k) * z) := by ring
          rw [hrew, mul_cconj_self]
          simp only [z, mul_neg, cconj_mul_self, ← Complex.ofReal_neg,
            ← Complex.ofReal_mul, Complex.ofReal_re]
        rw [h1, h2]
        ring
      · intro j hjr hjk hjn; simp [w, hjr, hjk, hjn]
      · intro j hjr hjk hjn; simp [w, hjr, hjk, hjn]
      · intro j hjr hjk hjn; simp [w, hjr, hjk, hjn]
    · intro i hir hik hin
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [w, hir, hik, hin]
  have hnonneg : 0 ≤ qform ρ w := hρ.2 w
  have hsub : qform t w = qform ρ w - qform (pureState ψ) w := qform_sub ρ (pureState ψ) w
  have hle : 0 ≤ -2 * nsq (ψ n) * nsq (t r k) := by linarith
  have hpos_n : 0 < nsq (ψ n) := nsq_pos_of_ne_zero hψn
  have hnsq_nonneg : 0 ≤ nsq (t r k) := nsq_nonneg' (t r k)
  have hnsq_zero : nsq (t r k) = 0 := by nlinarith
  have ht_zero : t r k = 0 := (nsq_eq_zero_iff _).mp hnsq_zero
  exact sub_eq_zero.mp ht_zero

/-! ## General Orthogonal-Polynomial Proof of Theorem 1 -/

private theorem qform_real_poly {d : ℕ} (t : Matrix (Fin d) (Fin d) ℂ)
    (p : Fin d → ℝ[X]) (z : ℝ) :
    qform t (fun k => Complex.ofReal ((p k).eval z)) =
      (∑ k : Fin d, ∑ l : Fin d, C (t k l).re * (p k * p l)).eval z := by
  simp only [qform, eval_finsetSum, eval_mul, eval_C, cconj_ofReal]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  have hrew : Complex.ofReal ((p k).eval z) * t k l * Complex.ofReal ((p l).eval z) =
      Complex.ofReal ((p k).eval z * (p l).eval z) * t k l := by
    rw [Complex.ofReal_mul]; ring
  rw [hrew, Complex.re_ofReal_mul]
  ring

private theorem qform_phase_poly {d : ℕ} (t : Matrix (Fin d) (Fin d) ℂ)
    (p : Fin d → ℝ[X]) (α z : ℝ) :
    qform t (fun k =>
        Complex.exp (Complex.I * Complex.ofReal ((k.val : ℝ) * α)) *
          Complex.ofReal ((p k).eval z)) =
      (∑ k : Fin d, ∑ l : Fin d,
        C (Complex.exp (Complex.I * Complex.ofReal (((l.val : ℝ) - (k.val : ℝ)) * α)) * t k l).re *
          (p k * p l)).eval z := by
  simp only [qform, eval_finsetSum, eval_mul, eval_C]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [cconj_mul', cconj_ofReal, cconj_exp_I_mul]
  have hexp :
      Complex.exp (Complex.I * Complex.ofReal (-((k.val : ℝ) * α))) *
        Complex.exp (Complex.I * Complex.ofReal ((l.val : ℝ) * α)) =
      Complex.exp (Complex.I * Complex.ofReal (((l.val : ℝ) - (k.val : ℝ)) * α)) := by
    rw [← Complex.exp_add]
    congr 1
    rw [← mul_add, ← Complex.ofReal_add]
    congr 2
    ring
  have hrew :
      Complex.exp (Complex.I * Complex.ofReal (-((k.val : ℝ) * α))) *
          Complex.ofReal ((p k).eval z) * t k l *
        (Complex.exp (Complex.I * Complex.ofReal ((l.val : ℝ) * α)) *
          Complex.ofReal ((p l).eval z)) =
      Complex.ofReal ((p k).eval z * (p l).eval z) *
        (Complex.exp (Complex.I * Complex.ofReal (((l.val : ℝ) - (k.val : ℝ)) * α)) * t k l) := by
    calc
      Complex.exp (Complex.I * Complex.ofReal (-((k.val : ℝ) * α))) *
          Complex.ofReal ((p k).eval z) * t k l *
        (Complex.exp (Complex.I * Complex.ofReal ((l.val : ℝ) * α)) *
          Complex.ofReal ((p l).eval z))
        = (Complex.ofReal ((p k).eval z) * Complex.ofReal ((p l).eval z)) *
          ((Complex.exp (Complex.I * Complex.ofReal (-((k.val : ℝ) * α))) *
            Complex.exp (Complex.I * Complex.ofReal ((l.val : ℝ) * α))) * t k l) := by ring
      _ = Complex.ofReal ((p k).eval z * (p l).eval z) *
          (Complex.exp (Complex.I * Complex.ofReal (((l.val : ℝ) - (k.val : ℝ)) * α)) * t k l) := by
          rw [hexp, ← Complex.ofReal_mul]
  rw [hrew, Complex.re_ofReal_mul]
  ring

private theorem poly_eq_zero_of_eval_zero_on_inj {N : ℕ} (P : ℝ[X])
    (hdeg : P.natDegree < N) (pts : Fin N → ℝ) (hinj : Function.Injective pts)
    (heval : ∀ m : Fin N, P.eval (pts m) = 0) : P = 0 := by
  by_contra hne
  have hcard : (Finset.univ.image pts).card = N := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hsub : (Finset.univ.image pts).val ⊆ P.roots := by
    intro x hx
    rw [Finset.mem_val, Finset.mem_image] at hx
    rcases hx with ⟨m, -, rfl⟩
    exact (mem_roots hne).mpr (heval m)
  have hle : N ≤ P.roots.card := by
    calc
      N = (Finset.univ.image pts).card := hcard.symm
      _ = (Finset.univ.image pts).val.card := rfl
      _ ≤ P.roots.card := Multiset.card_le_card ((Multiset.le_iff_subset (Finset.nodup _)).mpr hsub)
  have hroots : P.roots.card ≤ P.natDegree := card_roots' P
  omega

/-- **Theorem 1 (general polynomial-interpolation proof, pp. 2–3, Eqs. (1)–(2))**:
For any real polynomial basis `p₀, …, p_{d-1}` with `deg p_k = k`, any `2d - 1` distinct real
nodes, and any phase `α` with `e^{i j α} ∉ ℝ` (`sin(j α) ≠ 0` for `1 ≤ j ≤ d - 1`),
if a density matrix `ρ` matches a pure state `|ψ⟩⟨ψ|` on the computational basis and on the
unnormalized real and phase-shifted polynomial vectors at all `2d - 1` nodes, then `ρ = |ψ⟩⟨ψ|`. -/
public theorem theorem1_poly_interpolation {d : ℕ} (hd : 1 ≤ d)
    (p : Fin d → ℝ[X]) (hdeg : ∀ k : Fin d, (p k).natDegree = k.val)
    (hlead : ∀ k : Fin d, (p k).leadingCoeff ≠ 0)
    (pts : Fin (2 * d - 1) → ℝ) (hinj : Function.Injective pts)
    (α : ℝ) (hα : ∀ j : ℕ, 1 ≤ j → j < d → Real.sin ((j : ℝ) * α) ≠ 0)
    (ψ : Fin d → ℂ) (hψ : IsUnitVector ψ)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : IsDensityMatrix ρ)
    (hB0 : ∀ k : Fin d, (ρ k k).re = nsq (ψ k))
    (hEq1 : ∀ m : Fin (2 * d - 1),
      qform ρ (fun k => Complex.ofReal ((p k).eval (pts m))) =
        qform (pureState ψ) (fun k => Complex.ofReal ((p k).eval (pts m))))
    (hEq2 : ∀ m : Fin (2 * d - 1),
      qform ρ (fun k =>
          Complex.exp (Complex.I * Complex.ofReal ((k.val : ℝ) * α)) *
            Complex.ofReal ((p k).eval (pts m))) =
        qform (pureState ψ) (fun k =>
          Complex.exp (Complex.I * Complex.ofReal ((k.val : ℝ) * α)) *
            Complex.ofReal ((p k).eval (pts m)))) :
    ρ = pureState ψ := by
  set t : Matrix (Fin d) (Fin d) ℂ := ρ - pureState ψ
  have ht_herm : IsHermitian t := IsHermitian.sub' hρ.1.1 (pureState_hermitian ψ)
  have hdiag : ∀ k : Fin d, ρ k k = pureState ψ k k := by
    intro k
    apply Complex.ext
    · rw [hB0 k]
      simp only [pureState]
      have := congrArg Complex.re (mul_cconj_self (ψ k))
      simpa using this.symm
    · rw [IsHermitian.diag_im_zero hρ.1.1 k, IsHermitian.diag_im_zero (pureState_hermitian ψ) k]
  have ht_diag : ∀ k : Fin d, t k k = 0 := fun k => by simp [t, hdiag k]
  -- Find the largest index `n` with `ψ n ≠ 0`.
  set S : Finset (Fin d) := Finset.univ.filter (fun k => ψ k ≠ 0)
  have hS_nonempty : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hall : ∀ k : Fin d, ψ k = 0 := by
      intro k
      by_contra hne
      have : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩
      rw [hempty] at this
      exact Finset.notMem_empty k this
    have hsum : ∑ k : Fin d, nsq (ψ k) = 0 := by
      refine Finset.sum_eq_zero fun k _ => by simp [hall k, nsq]
    unfold IsUnitVector at hψ
    linarith
  set n : Fin d := S.max' hS_nonempty
  have hψn : ψ n ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S hS_nonempty)).2
  have hψ_gt : ∀ k : Fin d, n < k → ψ k = 0 := by
    intro k hnk
    by_contra hne
    have hmem : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩
    have hle : k ≤ n := Finset.le_max' S k hmem
    exact not_lt.mpr hle hnk
  have ht_gt : ∀ k l : Fin d, n < k ∨ n < l → t k l = 0 := by
    intro k l hkl
    rcases hkl with hnk | hnl
    · have hψk : ψ k = 0 := hψ_gt k hnk
      have hρkk : ρ k k = 0 := by rw [hdiag k]; simp [pureState, hψk]
      have hρkl : ρ k l = 0 := (psd_row_col_zero_of_diag_zero hρ.1 hρkk l).1
      simp [t, hρkl, pureState, hψk]
    · have hψl : ψ l = 0 := hψ_gt l hnl
      have hρll : ρ l l = 0 := by rw [hdiag l]; simp [pureState, hψl]
      have hρkl : ρ k l = 0 := (psd_row_col_zero_of_diag_zero hρ.1 hρll k).2
      simp [t, hρkl, pureState, hψl]
  -- Build the two polynomials `P₁` and `P₂` from Eqs. (1) and (2).
  set P₁ : ℝ[X] := ∑ k : Fin d, ∑ l : Fin d, C (t k l).re * (p k * p l)
  set P₂ : ℝ[X] := ∑ k : Fin d, ∑ l : Fin d,
    C (Complex.exp (Complex.I * Complex.ofReal (((l.val : ℝ) - (k.val : ℝ)) * α)) * t k l).re *
      (p k * p l)
  have hdeg_term : ∀ (c : Fin d → Fin d → ℝ),
      (∑ k : Fin d, ∑ l : Fin d, C (c k l) * (p k * p l)).natDegree < 2 * d - 1 := by
    intro c
    have hle : (∑ k : Fin d, ∑ l : Fin d, C (c k l) * (p k * p l)).natDegree ≤ 2 * d - 2 := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun l _ => ?_
      calc
        (C (c k l) * (p k * p l)).natDegree
          ≤ (C (c k l)).natDegree + (p k * p l).natDegree := Polynomial.natDegree_mul_le
        _ ≤ 0 + ((p k).natDegree + (p l).natDegree) := by
          rw [Polynomial.natDegree_C]
          exact Nat.add_le_add_left Polynomial.natDegree_mul_le 0
        _ = k.val + l.val := by rw [zero_add, hdeg k, hdeg l]
        _ ≤ 2 * d - 2 := by omega
    omega
  have hP₁_zero : P₁ = 0 := by
    refine poly_eq_zero_of_eval_zero_on_inj P₁ (hdeg_term _) pts hinj fun m => ?_
    rw [← qform_real_poly t p (pts m), qform_sub, hEq1 m, sub_self]
  have hP₂_zero : P₂ = 0 := by
    refine poly_eq_zero_of_eval_zero_on_inj P₂ (hdeg_term _) pts hinj fun m => ?_
    rw [← qform_phase_poly t p α (pts m), qform_sub, hEq2 m, sub_self]
  -- Backward induction on the bottom-right block `{i : n - m ≤ i}`.
  have hind : ∀ m : ℕ, m ≤ n.val →
      ∀ k l : Fin d, n.val - m ≤ k.val → n.val - m ≤ l.val → t k l = 0 := by
    intro m
    induction m with
    | zero =>
      intro _ k l hk hl
      simp only [Nat.sub_zero] at hk hl
      by_cases hkn : k = n
      · by_cases hln : l = n
        · subst hkn; subst hln; exact ht_diag n
        · exact ht_gt k l (Or.inr (lt_of_le_of_ne (show n ≤ l from hl) (Ne.symm hln)))
      · exact ht_gt k l (Or.inl (lt_of_le_of_ne (show n ≤ k from hk) (Ne.symm hkn)))
    | succ m ih =>
      intro hm
      have hih := ih (Nat.le_of_succ_le hm)
      set r : Fin d := ⟨n.val - (m + 1), by omega⟩
      have hr_lt_n : r < n := by
        show r.val < n.val; dsimp [r]; omega
      have hblock : ∀ k l : Fin d, r < k → r < l → t k l = 0 := by
        intro k l hk hl
        exact hih k l (by show n.val - m ≤ k.val; have : r.val < k.val := hk; dsimp [r] at this; omega)
          (by show n.val - m ≤ l.val; have : r.val < l.val := hl; dsimp [r] at this; omega)
      -- Helper extracting the `(n + r)`-th coefficient of a weighted sum `∑ c_{k,l} p_k p_l`.
      have hcoeff_top : ∀ (c : Fin d → Fin d → ℝ),
          (∀ k l : Fin d, t k l = 0 → c k l = 0) →
          (∑ k : Fin d, ∑ l : Fin d, C (c k l) * (p k * p l)).coeff (n.val + r.val) =
            (c n r + c r n) * ((p n).leadingCoeff * (p r).leadingCoeff) := by
        intro c hc
        rw [Polynomial.finsetSum_coeff]
        have hinner : ∀ k : Fin d,
            (∑ l : Fin d, C (c k l) * (p k * p l)).coeff (n.val + r.val) =
              ∑ l : Fin d, c k l * (p k * p l).coeff (n.val + r.val) := by
          intro k
          rw [Polynomial.finsetSum_coeff]
          refine Finset.sum_congr rfl fun l _ => by rw [Polynomial.coeff_C_mul]
        simp_rw [hinner]
        have hzero_pair : ∀ k l : Fin d, ¬((k = n ∧ l = r) ∨ (k = r ∧ l = n)) →
            c k l * (p k * p l).coeff (n.val + r.val) = 0 := by
          intro k l hnot
          by_cases ht0 : t k l = 0
          · rw [hc k l ht0, zero_mul]
          · have hkle : k.val ≤ n.val := by
              by_contra hgt
              exact ht0 (ht_gt k l (Or.inl (Nat.lt_of_not_ge hgt)))
            have hlle : l.val ≤ n.val := by
              by_contra hgt
              exact ht0 (ht_gt k l (Or.inr (Nat.lt_of_not_ge hgt)))
            have hnot_both : ¬(r.val < k.val ∧ r.val < l.val) := by
              rintro ⟨hk, hl⟩
              exact ht0 (hblock k l hk hl)
            have hlt : k.val + l.val < n.val + r.val := by
              by_contra hge
              have heq : k.val + l.val = n.val + r.val := by omega
              rcases le_or_gt k.val r.val with hkr | hkr
              · have hke : k.val = r.val := by omega
                have hle : l.val = n.val := by omega
                exact hnot (Or.inr ⟨Fin.ext hke, Fin.ext hle⟩)
              · have hlr : l.val ≤ r.val := by omega
                have hle : l.val = r.val := by omega
                have hke : k.val = n.val := by omega
                exact hnot (Or.inl ⟨Fin.ext hke, Fin.ext hle⟩)
            have hdeg_lt : (p k * p l).natDegree < n.val + r.val := by
              calc
                (p k * p l).natDegree ≤ (p k).natDegree + (p l).natDegree :=
                  Polynomial.natDegree_mul_le
                _ = k.val + l.val := by rw [hdeg k, hdeg l]
                _ < n.val + r.val := hlt
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_lt, mul_zero]
        have hnr_ne : n ≠ r := ne_of_gt hr_lt_n
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ n)]
        have hr_mem : r ∈ Finset.univ.erase n := Finset.mem_erase.mpr ⟨Ne.symm hnr_ne, Finset.mem_univ r⟩
        rw [← Finset.add_sum_erase _ _ hr_mem]
        have hrest_k : ∑ k ∈ (Finset.univ.erase n).erase r,
            ∑ l : Fin d, c k l * (p k * p l).coeff (n.val + r.val) = 0 := by
          refine Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun l _ => ?_
          have h1 := Finset.mem_erase.mp hk
          have h2 := Finset.mem_erase.mp h1.2
          exact hzero_pair k l (by rintro (⟨hkn, _⟩ | ⟨hkr, _⟩); exact h2.1 hkn; exact h1.1 hkr)
        have hkn_sum : ∑ l : Fin d, c n l * (p n * p l).coeff (n.val + r.val) =
            c n r * (p n * p r).coeff (n.val + r.val) := by
          rw [Finset.sum_eq_single r]
          · intro l _ hlr
            exact hzero_pair n l (by rintro (⟨_, h⟩ | ⟨h, _⟩); exact hlr h; exact hnr_ne h)
          · intro hr'; exact (hr' (Finset.mem_univ r)).elim
        have hkr_sum : ∑ l : Fin d, c r l * (p r * p l).coeff (n.val + r.val) =
            c r n * (p r * p n).coeff (n.val + r.val) := by
          rw [Finset.sum_eq_single n]
          · intro l _ hln
            exact hzero_pair r l (by rintro (⟨h, _⟩ | ⟨_, h⟩); exact hnr_ne.symm h; exact hln h)
          · intro hn'; exact (hn' (Finset.mem_univ n)).elim
        have hpn_ne : p n ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp (hlead n)
        have hpr_ne : p r ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp (hlead r)
        have hdeg_nr : (p n * p r).natDegree = n.val + r.val := by
          rw [Polynomial.natDegree_mul hpn_ne hpr_ne, hdeg n, hdeg r]
        have hlead_prod : (p n * p r).coeff (n.val + r.val) =
            (p n).leadingCoeff * (p r).leadingCoeff := by
          rw [← hdeg_nr, Polynomial.coeff_natDegree, Polynomial.leadingCoeff_mul]
        rw [hrest_k, add_zero, hkn_sum, hkr_sum, mul_comm (p r) (p n), hlead_prod]
        ring
      -- Step A: `t n r = 0` from top coefficients of `P₁` and `P₂`.
      have hre_zero : (t n r).re = 0 := by
        have h0 : P₁.coeff (n.val + r.val) = 0 := by rw [hP₁_zero]; simp
        rw [hcoeff_top (fun k l => (t k l).re) (fun k l h => by rw [h]; simp)] at h0
        have hsym : (t r n).re = (t n r).re := by rw [ht_herm n r]; simp [cconj]
        rw [hsym] at h0
        have hprod_ne : (p n).leadingCoeff * (p r).leadingCoeff ≠ 0 :=
          mul_ne_zero (hlead n) (hlead r)
        have h2 : (t n r).re + (t n r).re = 0 := (mul_eq_zero.mp h0).resolve_right hprod_ne
        linarith
      have hphase_re_zero :
          (Complex.exp (Complex.I * Complex.ofReal (((r.val : ℝ) - (n.val : ℝ)) * α)) * t n r).re = 0 := by
        have h0 : P₂.coeff (n.val + r.val) = 0 := by rw [hP₂_zero]; simp
        rw [hcoeff_top
          (fun k l => (Complex.exp (Complex.I * Complex.ofReal (((l.val : ℝ) - (k.val : ℝ)) * α)) * t k l).re)
          (fun k l h => by rw [h, mul_zero]; simp)] at h0
        have hconj_eq :
            (Complex.exp (Complex.I * Complex.ofReal (((n.val : ℝ) - (r.val : ℝ)) * α)) * t r n).re =
              (Complex.exp (Complex.I * Complex.ofReal (((r.val : ℝ) - (n.val : ℝ)) * α)) * t n r).re := by
          have he : Complex.exp (Complex.I * Complex.ofReal (((n.val : ℝ) - (r.val : ℝ)) * α)) =
              cconj (Complex.exp (Complex.I * Complex.ofReal (((r.val : ℝ) - (n.val : ℝ)) * α))) := by
            rw [cconj_exp_I_mul]
            congr 2; ring
          rw [he, ht_herm n r]
          simp [cconj, Complex.mul_re]
        rw [hconj_eq] at h0
        have hprod_ne : (p n).leadingCoeff * (p r).leadingCoeff ≠ 0 :=
          mul_ne_zero (hlead n) (hlead r)
        have h2 := (mul_eq_zero.mp h0).resolve_right hprod_ne
        linarith
      have him_zero : (t n r).im = 0 := by
        have hcalc :
            (Complex.exp (Complex.I * Complex.ofReal (((r.val : ℝ) - (n.val : ℝ)) * α)) * t n r).re =
              Real.sin ((((n.val - r.val : ℕ) : ℝ) * α)) * (t n r).im := by
          have hθ : (((r.val : ℝ) - (n.val : ℝ)) * α) = -(((n.val - r.val : ℕ) : ℝ) * α) := by
            have hrn_le : r.val ≤ n.val := le_of_lt hr_lt_n
            rw [Nat.cast_sub hrn_le]; ring
          rw [mul_comm Complex.I, Complex.exp_mul_I, Complex.mul_re]
          simp only [Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re,
            Complex.sin_ofReal_re, Complex.I_re, mul_zero, Complex.sin_ofReal_im,
            Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
            Complex.cos_ofReal_im, Complex.mul_im, zero_add, hre_zero, zero_sub]
          rw [hθ, Real.sin_neg]
          ring
        rw [hcalc] at hphase_re_zero
        have hsin_ne : Real.sin (((n.val - r.val : ℕ) : ℝ) * α) ≠ 0 :=
          hα (n.val - r.val) (by have : r.val < n.val := hr_lt_n; omega)
            (by have : n.val < d := n.isLt; omega)
        exact (mul_eq_zero.mp hphase_re_zero).resolve_left hsin_ne
      have ht_nr : t n r = 0 := Complex.ext hre_zero him_zero
      have ht_rn : t r n = 0 := by rw [ht_herm n r, ht_nr, cconj_zero']
      -- Step B: `t r k = 0` for all `r < k < n` via the 3-index PSD vector.
      have ht_rk : ∀ k : Fin d, r < k → t r k = 0 := by
        intro k hrk
        by_cases hkn : n < k
        · exact ht_gt r k (Or.inr hkn)
        · by_cases hkeq : k = n
          · subst hkeq; exact ht_rn
          · have hk_lt_n : k < n := lt_of_le_of_ne (not_lt.mp hkn) hkeq
            have hρrn : ρ r n = pureState ψ r n := sub_eq_zero.mp ht_rn
            have hρkn : ρ k n = pureState ψ k n := sub_eq_zero.mp (hblock k n hrk hr_lt_n)
            have hρrk := entry_zero_of_psd_three_index hρ.1 (ne_of_lt hrk) (ne_of_lt hr_lt_n)
              (ne_of_lt hk_lt_n) hψn hdiag hρrn hρkn
            simp [t, hρrk]
      -- Combine to cover the full block `{i : r ≤ i}`.
      intro k l hk hl
      have hrk : r.val ≤ k.val := hk
      have hrl : r.val ≤ l.val := hl
      by_cases hk_eq : k = r
      · subst hk_eq
        by_cases hl_eq : l = r
        · subst hl_eq; exact ht_diag r
        · exact ht_rk l (lt_of_le_of_ne (show r ≤ l from hrl) (Ne.symm hl_eq))
      · have hk_gt : r < k := lt_of_le_of_ne (show r ≤ k from hrk) (Ne.symm hk_eq)
        by_cases hl_eq : l = r
        · subst hl_eq
          rw [ht_herm r k, ht_rk k hk_gt, cconj_zero']
        · exact hblock k l hk_gt (lt_of_le_of_ne (show r ≤ l from hrl) (Ne.symm hl_eq))
  have hall_zero := hind n.val (le_refl _)
  ext i j
  have hij : t i j = 0 := hall_zero i j (by simp) (by simp)
  exact sub_eq_zero.mp hij

/-! ## Explicit Chebyshev Second-Kind Five Orthonormal Bases -/

/-- Exact trigonometric identity for Chebyshev polynomials of the second kind (p. 2):
`U_k(cos θ) * sin θ = sin ((k + 1) θ)`. -/
public theorem chebyshevU_eval_cos_mul_sin (k : ℕ) (θ : ℝ) :
    (Chebyshev.U ℝ k).eval (Real.cos θ) * Real.sin θ = Real.sin (((k + 1 : ℕ) : ℝ) * θ) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 =>
      simp only [Nat.cast_zero, Chebyshev.U_zero, eval_one, one_mul, zero_add, Nat.cast_one]
    | 1 =>
      simp only [Nat.cast_one, Chebyshev.U_one, eval_mul, eval_ofNat, eval_X]
      have h2 : ((1 + 1 : ℕ) : ℝ) * θ = θ + θ := by push_cast; ring
      rw [h2, Real.sin_add]
      ring
    | m + 2 =>
      have hrec : Chebyshev.U ℝ ((m + 2 : ℕ) : ℤ) =
          2 * X * Chebyshev.U ℝ ((m + 1 : ℕ) : ℤ) - Chebyshev.U ℝ (m : ℤ) := by
        have h := Chebyshev.U_add_two ℝ (m : ℤ)
        push_cast
        exact h
      rw [hrec]
      simp only [eval_sub, eval_mul, eval_ofNat, eval_X]
      have ih1 := ih (m + 1) (by omega)
      have ih0 := ih m (by omega)
      have htrig :
          2 * Real.cos θ * Real.sin (((m + 1 + 1 : ℕ) : ℝ) * θ) -
            Real.sin (((m + 1 : ℕ) : ℝ) * θ) =
          Real.sin (((m + 2 + 1 : ℕ) : ℝ) * θ) := by
        have hA : (((m + 2 + 1 : ℕ) : ℝ) * θ) = (((m + 1 + 1 : ℕ) : ℝ) * θ) + θ := by
          push_cast; ring
        have hB : (((m + 1 : ℕ) : ℝ) * θ) = (((m + 1 + 1 : ℕ) : ℝ) * θ) - θ := by
          push_cast; ring
        rw [hA, hB, Real.sin_add, Real.sin_sub]
        ring
      calc
        (2 * Real.cos θ * (Chebyshev.U ℝ (m + 1 : ℕ)).eval (Real.cos θ) -
            (Chebyshev.U ℝ (m : ℕ)).eval (Real.cos θ)) * Real.sin θ
          = 2 * Real.cos θ * ((Chebyshev.U ℝ (m + 1 : ℕ)).eval (Real.cos θ) * Real.sin θ) -
            (Chebyshev.U ℝ (m : ℕ)).eval (Real.cos θ) * Real.sin θ := by ring
        _ = 2 * Real.cos θ * Real.sin (((m + 1 + 1 : ℕ) : ℝ) * θ) -
            Real.sin (((m + 1 : ℕ) : ℝ) * θ) := by rw [ih1, ih0]
        _ = Real.sin (((m + 2 + 1 : ℕ) : ℝ) * θ) := htrig

/-- Complex exponential geometric sum over a full period `2 M` of roots of unity. -/
private theorem sum_cexp_period_zero {M : ℕ} (hM : 1 ≤ M) {r : ℤ}
    (hr : ¬((2 * M : ℤ) ∣ r)) :
    ∑ k ∈ Finset.range (2 * M),
      Complex.exp (Complex.I * Complex.ofReal ((k : ℝ) * (r : ℝ) * Real.pi / (M : ℝ))) = 0 := by
  set ω : ℂ := Complex.exp (Complex.I * Complex.ofReal ((r : ℝ) * Real.pi / (M : ℝ)))
  have hterm : ∀ k : ℕ,
      Complex.exp (Complex.I * Complex.ofReal ((k : ℝ) * (r : ℝ) * Real.pi / (M : ℝ))) = ω ^ k := by
    intro k
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast; ring
  simp_rw [hterm]
  have hM0_R : (M : ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
  have hω_pow : ω ^ (2 * M) = 1 := by
    rw [← Complex.exp_nat_mul]
    have harg : ((2 * M : ℕ) : ℂ) * (Complex.I * Complex.ofReal ((r : ℝ) * Real.pi / (M : ℝ))) =
        (r : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      have hreal : ((2 * M : ℕ) : ℝ) * ((r : ℝ) * Real.pi / (M : ℝ)) = (r : ℝ) * (2 * Real.pi) := by
        push_cast; field_simp [hM0_R]
      calc
        ((2 * M : ℕ) : ℂ) * (Complex.I * Complex.ofReal ((r : ℝ) * Real.pi / (M : ℝ)))
          = Complex.ofReal (((2 * M : ℕ) : ℝ) * ((r : ℝ) * Real.pi / (M : ℝ))) * Complex.I := by
            rw [Complex.ofReal_mul]; push_cast; ring
        _ = Complex.ofReal ((r : ℝ) * (2 * Real.pi)) * Complex.I := by rw [hreal]
        _ = (r : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by push_cast; ring
    rw [harg]
    exact Complex.exp_int_mul_two_pi_mul_I r
  have hω_ne : ω ≠ 1 := by
    intro h1
    rw [Complex.exp_eq_one_iff] at h1
    rcases h1 with ⟨n, hn⟩
    have him := congrArg Complex.im hn
    have hlhs : (Complex.I * Complex.ofReal ((r : ℝ) * Real.pi / (M : ℝ))).im =
        (r : ℝ) * Real.pi / (M : ℝ) := by
      simp [Complex.mul_im]
    have hrhs : ((n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)).im = (n : ℝ) * (2 * Real.pi) := by
      have hrew : (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
          Complex.ofReal ((n : ℝ) * (2 * Real.pi)) * Complex.I := by push_cast; ring
      rw [hrew]; simp [Complex.mul_im]
    rw [hlhs, hrhs] at him
    have hreq : (r : ℝ) = (((2 * M : ℤ) * n : ℤ) : ℝ) := by
      have h1 : (r : ℝ) * Real.pi = (n : ℝ) * (2 * Real.pi) * (M : ℝ) :=
        (div_eq_iff hM0_R).mp him
      have hpi : 0 < Real.pi := Real.pi_pos
      push_cast
      nlinarith
    have hrz : r = (2 * M : ℤ) * n := by exact_mod_cast hreq
    exact hr ⟨n, hrz⟩
  have hgeom := geom_sum_mul ω (2 * M)
  rw [hω_pow, sub_self] at hgeom
  exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hω_ne)

/-- Discrete sine orthogonality (DST-I): for any `N` and `j, m ∈ Fin N`,
`∑_{k=0}^{N-1} sin((k+1)(j+1)π/(N+1)) sin((k+1)(m+1)π/(N+1)) = (N+1)/2 * δ_{j,m}`. -/
public theorem discrete_sine_orthogonality {N : ℕ} (j m : Fin N) :
    ∑ k : Fin N,
      Real.sin (((k.val + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ)) *
      Real.sin (((k.val + 1 : ℕ) : ℝ) * ((m.val + 1 : ℕ) : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ)) =
      if j = m then ((N + 1 : ℕ) : ℝ) / 2 else 0 := by
  set M : ℕ := N + 1
  have hM : 1 ≤ M := Nat.succ_le_succ (Nat.zero_le N)
  set a : ℕ := j.val + 1
  set b : ℕ := m.val + 1
  have ha_ge : 1 ≤ a := Nat.succ_le_succ (Nat.zero_le _)
  have ha_lt : a < M := Nat.succ_lt_succ j.isLt
  have hb_ge : 1 ≤ b := Nat.succ_le_succ (Nat.zero_le _)
  have hb_lt : b < M := Nat.succ_lt_succ m.isLt
  set f : ℕ → ℝ := fun k =>
    Real.sin ((k : ℝ) * (a : ℝ) * Real.pi / (M : ℝ)) *
    Real.sin ((k : ℝ) * (b : ℝ) * Real.pi / (M : ℝ))
  have hf_zero : f 0 = 0 := by simp [f]
  have hf_M : f M = 0 := by
    dsimp [f]
    have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
    have h1 : (M : ℝ) * (a : ℝ) * Real.pi / (M : ℝ) = (a : ℝ) * Real.pi := by field_simp [hM0]
    rw [h1, Real.sin_nat_mul_pi, zero_mul]
  have hf_refl : ∀ k : ℕ, k ≤ 2 * M → f (2 * M - k) = f k := by
    intro k hk
    dsimp [f]
    have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
    have hstep : ∀ c : ℕ,
        Real.sin (((2 * M - k : ℕ) : ℝ) * (c : ℝ) * Real.pi / (M : ℝ)) =
          -Real.sin ((k : ℝ) * (c : ℝ) * Real.pi / (M : ℝ)) := by
      intro c
      rw [Nat.cast_sub hk]
      have harg : (((2 * M : ℕ) : ℝ) - (k : ℝ)) * (c : ℝ) * Real.pi / (M : ℝ) =
          ((2 * c : ℕ) : ℝ) * Real.pi - (k : ℝ) * (c : ℝ) * Real.pi / (M : ℝ) := by
        push_cast; field_simp [hM0]
      rw [harg, Real.sin_sub, Real.sin_nat_mul_pi, zero_mul, zero_sub]
      have hcos : Real.cos (((2 * c : ℕ) : ℝ) * Real.pi) = 1 := by
        have : (((2 * c : ℕ) : ℝ) * Real.pi) = (c : ℝ) * (2 * Real.pi) := by push_cast; ring
        rw [this, Real.cos_nat_mul_two_pi]
      rw [hcos, one_mul]
    rw [hstep a, hstep b, neg_mul_neg]
  have hdouble : ∑ k ∈ Finset.range (2 * M), f k = 2 * ∑ k : Fin N, f (k.val + 1) := by
    have hsplit : ∑ k ∈ Finset.range (2 * M), f k =
        ∑ k ∈ Finset.range M, f k + ∑ k ∈ Finset.range M, f (M + k) := by
      have : 2 * M = M + M := by omega
      rw [this, Finset.sum_range_add]
    have hleft : ∑ k ∈ Finset.range M, f k = ∑ k : Fin N, f (k.val + 1) := by
      rw [show M = N + 1 from rfl, Finset.sum_range_succ', hf_zero, add_zero,
        ← Fin.sum_univ_eq_sum_range (fun k => f (k + 1)) N]
    have hright : ∑ k ∈ Finset.range M, f (M + k) = ∑ k : Fin N, f (k.val + 1) := by
      rw [show M = N + 1 from rfl, Finset.sum_range_succ', add_zero, hf_M, add_zero]
      have hrev : ∑ k ∈ Finset.range N, f (M + (k + 1)) = ∑ k ∈ Finset.range N, f (N - k) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkN : k < N := Finset.mem_range.mp hk
        have h1 : M + (k + 1) = 2 * M - (N - k) := by omega
        rw [h1, hf_refl (N - k) (by omega)]
      rw [hrev]
      have hflip : ∑ k ∈ Finset.range N, f (N - k) = ∑ k ∈ Finset.range N, f (k + 1) := by
        have hrefl := Finset.sum_range_reflect (fun k => f (k + 1)) N
        rw [← hrefl]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkN : k < N := Finset.mem_range.mp hk
        congr 1; omega
      rw [hflip, ← Fin.sum_univ_eq_sum_range (fun k => f (k + 1)) N]
    linarith
  have hfull_C : ∑ k ∈ Finset.range (2 * M), Complex.ofReal (f k) =
      if j = m then (M : ℂ) else 0 := by
    have hsin_prod : ∀ k : ℕ, Complex.ofReal (f k) =
        (-(1 / 4 : ℂ)) * (
          Complex.exp (Complex.I * Complex.ofReal ((k : ℝ) * (((a : ℤ) + (b : ℤ) : ℤ) : ℝ) * Real.pi / (M : ℝ))) -
          Complex.exp (Complex.I * Complex.ofReal ((k : ℝ) * (((a : ℤ) - (b : ℤ) : ℤ) : ℝ) * Real.pi / (M : ℝ))) -
          Complex.exp (Complex.I * Complex.ofReal ((k : ℝ) * (((b : ℤ) - (a : ℤ) : ℤ) : ℝ) * Real.pi / (M : ℝ))) +
          Complex.exp (Complex.I * Complex.ofReal ((k : ℝ) * ((-((a : ℤ) + (b : ℤ)) : ℤ) : ℝ) * Real.pi / (M : ℝ)))) := by
      intro k
      dsimp [f]
      set θ₁ : ℝ := (k : ℝ) * (a : ℝ) * Real.pi / (M : ℝ)
      set θ₂ : ℝ := (k : ℝ) * (b : ℝ) * Real.pi / (M : ℝ)
      rw [Complex.ofReal_mul, Complex.ofReal_sin, Complex.ofReal_sin, Complex.sin, Complex.sin]
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      have h1 : Complex.exp (Complex.ofReal θ₁ * Complex.I) * Complex.exp (Complex.ofReal θ₂ * Complex.I) =
          Complex.exp (Complex.I * Complex.ofReal ((k : ℝ) * (((a : ℤ) + (b : ℤ) : ℤ) : ℝ) * Real.pi / (M : ℝ))) := by
        rw [← Complex.exp_add]; congr 1; simp only [θ₁, θ₂]; push_cast; ring
      have h2 : Complex.exp (Complex.ofReal θ₁ * Complex.I) * Complex.exp (-(Complex.ofReal θ₂ * Complex.I)) =
          Complex.exp (Complex.I * Complex.ofReal ((k : ℝ) * (((a : ℤ) - (b : ℤ) : ℤ) : ℝ) * Real.pi / (M : ℝ))) := by
        rw [← Complex.exp_add]; congr 1; simp only [θ₁, θ₂]; push_cast; ring
      have h3 : Complex.exp (-(Complex.ofReal θ₁ * Complex.I)) * Complex.exp (Complex.ofReal θ₂ * Complex.I) =
          Complex.exp (Complex.I * Complex.ofReal ((k : ℝ) * (((b : ℤ) - (a : ℤ) : ℤ) : ℝ) * Real.pi / (M : ℝ))) := by
        rw [← Complex.exp_add]; congr 1; simp only [θ₁, θ₂]; push_cast; ring
      have h4 : Complex.exp (-(Complex.ofReal θ₁ * Complex.I)) * Complex.exp (-(Complex.ofReal θ₂ * Complex.I)) =
          Complex.exp (Complex.I * Complex.ofReal ((k : ℝ) * ((-((a : ℤ) + (b : ℤ)) : ℤ) : ℝ) * Real.pi / (M : ℝ))) := by
        rw [← Complex.exp_add]; congr 1; simp only [θ₁, θ₂]; push_cast; ring
      rw [← h1, ← h2, ← h3, ← h4]
      simp only [neg_mul]
      linear_combination
        ((Complex.exp (-(Complex.ofReal θ₁ * Complex.I)) - Complex.exp (Complex.ofReal θ₁ * Complex.I)) *
          (Complex.exp (-(Complex.ofReal θ₂ * Complex.I)) - Complex.exp (Complex.ofReal θ₂ * Complex.I)) / 4) * hI2
    simp_rw [hsin_prod, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hndiv_plus : ¬((2 * M : ℤ) ∣ ((a : ℤ) + (b : ℤ))) := by
      rintro ⟨q, hq⟩
      have hpos_sum : (1 : ℤ) ≤ (a : ℤ) + (b : ℤ) := by omega
      have hlt_sum : (a : ℤ) + (b : ℤ) < 2 * (M : ℤ) := by omega
      have hq_pos : 0 < q := by nlinarith
      have hq_lt : q < 1 := by nlinarith
      omega
    have hndiv_minus : ¬((2 * M : ℤ) ∣ -((a : ℤ) + (b : ℤ))) := by
      rintro ⟨q, hq⟩
      exact hndiv_plus ⟨-q, by linarith⟩
    rw [sum_cexp_period_zero hM hndiv_plus, sum_cexp_period_zero hM hndiv_minus]
    by_cases hjm : j = m
    · subst hjm
      have hab : (a : ℤ) = (b : ℤ) := rfl
      simp only [hab, sub_self, Int.cast_zero, mul_zero, zero_mul, zero_div, Complex.ofReal_zero,
        Complex.exp_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        ↓reduceIte]
      push_cast; ring
    · have hne_ab : (a : ℤ) ≠ (b : ℤ) := by
        intro h; apply hjm; apply Fin.ext; omega
      have hndiv1 : ¬((2 * M : ℤ) ∣ ((a : ℤ) - (b : ℤ))) := by
        rintro ⟨q, hq⟩
        have hlt1 : (a : ℤ) - (b : ℤ) < 2 * (M : ℤ) := by omega
        have hlt2 : -(2 * (M : ℤ)) < (a : ℤ) - (b : ℤ) := by omega
        have hq0 : q = 0 := by
          rcases lt_trichotomy q 0 with hqn | hqz | hqp
          · have : q ≤ -1 := by omega
            nlinarith
          · exact hqz
          · have : 1 ≤ q := by omega
            nlinarith
        subst hq0; simp at hq; exact hne_ab (sub_eq_zero.mp hq)
      have hndiv2 : ¬((2 * M : ℤ) ∣ ((b : ℤ) - (a : ℤ))) := by
        rintro ⟨q, hq⟩
        exact hndiv1 ⟨-q, by linarith⟩
      rw [sum_cexp_period_zero hM hndiv1, sum_cexp_period_zero hM hndiv2]
      simp [hjm]
  have hfull_R : ∑ k ∈ Finset.range (2 * M), f k = if j = m then (M : ℝ) else 0 := by
    have hre := congrArg Complex.re hfull_C
    rw [Complex.re_sum] at hre
    simp only [Complex.ofReal_re] at hre
    split_ifs at hre ⊢
    · simpa using hre
    · simpa using hre
  have hres : ∑ k : Fin N, f (k.val + 1) = if j = m then (M : ℝ) / 2 else 0 := by
    split_ifs at hfull_R ⊢ <;> linarith
  exact hres

/-- The explicit Chebyshev second-kind five orthonormal bases `B⁰, …, B⁴` of 1604.02970v1 (pp. 2–3),
with phase `α = π / d`. -/
public noncomputable def chebyshevFiveBases (d : ℕ) (_hd : 2 ≤ d) : FiveBases d where
  B := fun ℓ =>
    if ℓ = 0 then
      fun i j => if i = j then 1 else 0
    else if ℓ = 1 then
      fun k j =>
        Complex.ofReal (Real.sqrt (2 / ((d + 1 : ℕ) : ℝ)) *
          Real.sin (((k.val + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) * Real.pi / ((d + 1 : ℕ) : ℝ)))
    else if ℓ = 2 then
      fun k j =>
        Complex.exp (Complex.I * Complex.ofReal ((k.val : ℝ) * (Real.pi / (d : ℝ)))) *
        Complex.ofReal (Real.sqrt (2 / ((d + 1 : ℕ) : ℝ)) *
          Real.sin (((k.val + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) * Real.pi / ((d + 1 : ℕ) : ℝ)))
    else if ℓ = 3 then
      fun k j =>
        if j.val < d - 1 then
          if k.val < d - 1 then
            Complex.ofReal (Real.sqrt (2 / (d : ℝ)) *
              Real.sin (((k.val + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) * Real.pi / (d : ℝ)))
          else 0
        else
          if k.val = d - 1 then 1 else 0
    else
      fun k j =>
        if j.val < d - 1 then
          if k.val < d - 1 then
            Complex.exp (Complex.I * Complex.ofReal ((k.val : ℝ) * (Real.pi / (d : ℝ)))) *
            Complex.ofReal (Real.sqrt (2 / (d : ℝ)) *
              Real.sin (((k.val + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) * Real.pi / (d : ℝ)))
          else 0
        else
          if k.val = d - 1 then 1 else 0

private theorem phase_cancel (θ : ℝ) :
    cconj (Complex.exp (Complex.I * Complex.ofReal θ)) *
      Complex.exp (Complex.I * Complex.ofReal θ) = 1 := by
  rw [cconj_exp_I_mul, ← Complex.exp_add]
  have h0 : Complex.I * Complex.ofReal (-θ) + Complex.I * Complex.ofReal θ = 0 := by
    rw [← mul_add, ← Complex.ofReal_add, neg_add_cancel, Complex.ofReal_zero, mul_zero]
  rw [h0, Complex.exp_zero]

private theorem chebyshevFiveBases_B0 {d : ℕ} (hd : 2 ≤ d) (i j : Fin d) :
    (chebyshevFiveBases d hd).B 0 i j = if i = j then 1 else 0 := rfl

private theorem chebyshevFiveBases_B1 {d : ℕ} (hd : 2 ≤ d) (k j : Fin d) :
    (chebyshevFiveBases d hd).B 1 k j =
      Complex.ofReal (Real.sqrt (2 / ((d + 1 : ℕ) : ℝ)) *
        Real.sin (((k.val + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) * Real.pi / ((d + 1 : ℕ) : ℝ))) := rfl

private theorem chebyshevFiveBases_B2 {d : ℕ} (hd : 2 ≤ d) (k j : Fin d) :
    (chebyshevFiveBases d hd).B 2 k j =
      Complex.exp (Complex.I * Complex.ofReal ((k.val : ℝ) * (Real.pi / (d : ℝ)))) *
      Complex.ofReal (Real.sqrt (2 / ((d + 1 : ℕ) : ℝ)) *
        Real.sin (((k.val + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) * Real.pi / ((d + 1 : ℕ) : ℝ))) := rfl

private theorem chebyshevFiveBases_B3 {d : ℕ} (hd : 2 ≤ d) (k j : Fin d) :
    (chebyshevFiveBases d hd).B 3 k j =
      if j.val < d - 1 then
        if k.val < d - 1 then
          Complex.ofReal (Real.sqrt (2 / (d : ℝ)) *
            Real.sin (((k.val + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) * Real.pi / (d : ℝ)))
        else 0
      else
        if k.val = d - 1 then 1 else 0 := rfl

private theorem chebyshevFiveBases_B4 {d : ℕ} (hd : 2 ≤ d) (k j : Fin d) :
    (chebyshevFiveBases d hd).B 4 k j =
      if j.val < d - 1 then
        if k.val < d - 1 then
          Complex.exp (Complex.I * Complex.ofReal ((k.val : ℝ) * (Real.pi / (d : ℝ)))) *
          Complex.ofReal (Real.sqrt (2 / (d : ℝ)) *
            Real.sin (((k.val + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) * Real.pi / (d : ℝ)))
        else 0
      else
        if k.val = d - 1 then 1 else 0 := rfl

/-- All five explicit Chebyshev bases `B⁰, …, B⁴` are exact orthonormal bases in `ℂ^d`. -/
public theorem chebyshevFiveBases_isAdmissible {d : ℕ} (hd : 2 ≤ d) :
    FiveBases.IsAdmissible (chebyshevFiveBases d hd) := by
  refine ⟨fun i j => chebyshevFiveBases_B0 hd i j, fun ℓ => ?_⟩
  fin_cases ℓ
  · -- B⁰: computational basis
    intro i j
    unfold vdot
    change ∑ k : Fin d, cconj ((chebyshevFiveBases d hd).B 0 k i) * (chebyshevFiveBases d hd).B 0 k j = _
    simp_rw [chebyshevFiveBases_B0]
    rw [Finset.sum_eq_single i]
    · by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    · intro k _ hki; simp [hki]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  · -- B¹: Chebyshev DST-I basis
    intro i j
    unfold vdot
    have hfactor : ∀ k : Fin d,
        cconj ((chebyshevFiveBases d hd).B 1 k i) * (chebyshevFiveBases d hd).B 1 k j =
        Complex.ofReal ((2 / ((d + 1 : ℕ) : ℝ)) *
          (Real.sin (((k.val + 1 : ℕ) : ℝ) * ((i.val + 1 : ℕ) : ℝ) * Real.pi / ((d + 1 : ℕ) : ℝ)) *
           Real.sin (((k.val + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) * Real.pi / ((d + 1 : ℕ) : ℝ)))) := by
      intro k
      rw [chebyshevFiveBases_B1, chebyshevFiveBases_B1, cconj_ofReal, ← Complex.ofReal_mul]
      congr 1
      have hsq : Real.sqrt (2 / ((d + 1 : ℕ) : ℝ)) * Real.sqrt (2 / ((d + 1 : ℕ) : ℝ)) =
          2 / ((d + 1 : ℕ) : ℝ) := Real.mul_self_sqrt (by positivity)
      calc
        Real.sqrt (2 / ((d + 1 : ℕ) : ℝ)) *
            Real.sin (((k.val + 1 : ℕ) : ℝ) * ((i.val + 1 : ℕ) : ℝ) * Real.pi / ((d + 1 : ℕ) : ℝ)) *
          (Real.sqrt (2 / ((d + 1 : ℕ) : ℝ)) *
            Real.sin (((k.val + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) * Real.pi / ((d + 1 : ℕ) : ℝ)))
          = (Real.sqrt (2 / ((d + 1 : ℕ) : ℝ)) * Real.sqrt (2 / ((d + 1 : ℕ) : ℝ))) *
            (Real.sin (((k.val + 1 : ℕ) : ℝ) * ((i.val + 1 : ℕ) : ℝ) * Real.pi / ((d + 1 : ℕ) : ℝ)) *
             Real.sin (((k.val + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) * Real.pi / ((d + 1 : ℕ) : ℝ))) := by ring
        _ = _ := by rw [hsq]
    change ∑ k : Fin d, cconj ((chebyshevFiveBases d hd).B 1 k i) * (chebyshevFiveBases d hd).B 1 k j = _
    simp_rw [hfactor]
    rw [← Complex.ofReal_sum, ← Finset.mul_sum, discrete_sine_orthogonality i j]
    by_cases hij : i = j
    · subst hij
      have hne : ((d + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      simp only [↓reduceIte]
      have : (2 / ((d + 1 : ℕ) : ℝ)) * (((d + 1 : ℕ) : ℝ) / 2) = 1 := by field_simp [hne]
      rw [this, Complex.ofReal_one]
    · simp [hij]
  · -- B²: phase-shifted DST-I basis
    intro i j
    unfold vdot
    have hfactor : ∀ k : Fin d,
        cconj ((chebyshevFiveBases d hd).B 2 k i) * (chebyshevFiveBases d hd).B 2 k j =
        Complex.ofReal ((2 / ((d + 1 : ℕ) : ℝ)) *
          (Real.sin (((k.val + 1 : ℕ) : ℝ) * ((i.val + 1 : ℕ) : ℝ) * Real.pi / ((d + 1 : ℕ) : ℝ)) *
           Real.sin (((k.val + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) * Real.pi / ((d + 1 : ℕ) : ℝ)))) := by
      intro k
      rw [chebyshevFiveBases_B2, chebyshevFiveBases_B2, cconj_mul', cconj_ofReal]
      have hrew :
          cconj (Complex.exp (Complex.I * Complex.ofReal ((k.val : ℝ) * (Real.pi / (d : ℝ))))) *
              Complex.ofReal (Real.sqrt (2 / ((d + 1 : ℕ) : ℝ)) *
                Real.sin (((k.val + 1 : ℕ) : ℝ) * ((i.val + 1 : ℕ) : ℝ) * Real.pi / ((d + 1 : ℕ) : ℝ))) *
            (Complex.exp (Complex.I * Complex.ofReal ((k.val : ℝ) * (Real.pi / (d : ℝ)))) *
              Complex.ofReal (Real.sqrt (2 / ((d + 1 : ℕ) : ℝ)) *
                Real.sin (((k.val + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) * Real.pi / ((d + 1 : ℕ) : ℝ)))) =
          (cconj (Complex.exp (Complex.I * Complex.ofReal ((k.val : ℝ) * (Real.pi / (d : ℝ))))) *
              Complex.exp (Complex.I * Complex.ofReal ((k.val : ℝ) * (Real.pi / (d : ℝ))))) *
            (Complex.ofReal (Real.sqrt (2 / ((d + 1 : ℕ) : ℝ)) *
                Real.sin (((k.val + 1 : ℕ) : ℝ) * ((i.val + 1 : ℕ) : ℝ) * Real.pi / ((d + 1 : ℕ) : ℝ))) *
              Complex.ofReal (Real.sqrt (2 / ((d + 1 : ℕ) : ℝ)) *
                Real.sin (((k.val + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) * Real.pi / ((d + 1 : ℕ) : ℝ)))) := by
        ring
      rw [hrew, phase_cancel, one_mul, ← Complex.ofReal_mul]
      congr 1
      have hsq : Real.sqrt (2 / ((d + 1 : ℕ) : ℝ)) * Real.sqrt (2 / ((d + 1 : ℕ) : ℝ)) =
          2 / ((d + 1 : ℕ) : ℝ) := Real.mul_self_sqrt (by positivity)
      calc
        Real.sqrt (2 / ((d + 1 : ℕ) : ℝ)) *
            Real.sin (((k.val + 1 : ℕ) : ℝ) * ((i.val + 1 : ℕ) : ℝ) * Real.pi / ((d + 1 : ℕ) : ℝ)) *
          (Real.sqrt (2 / ((d + 1 : ℕ) : ℝ)) *
            Real.sin (((k.val + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) * Real.pi / ((d + 1 : ℕ) : ℝ)))
          = (Real.sqrt (2 / ((d + 1 : ℕ) : ℝ)) * Real.sqrt (2 / ((d + 1 : ℕ) : ℝ))) *
            (Real.sin (((k.val + 1 : ℕ) : ℝ) * ((i.val + 1 : ℕ) : ℝ) * Real.pi / ((d + 1 : ℕ) : ℝ)) *
             Real.sin (((k.val + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) * Real.pi / ((d + 1 : ℕ) : ℝ))) := by ring
        _ = _ := by rw [hsq]
    change ∑ k : Fin d, cconj ((chebyshevFiveBases d hd).B 2 k i) * (chebyshevFiveBases d hd).B 2 k j = _
    simp_rw [hfactor]
    rw [← Complex.ofReal_sum, ← Finset.mul_sum, discrete_sine_orthogonality i j]
    by_cases hij : i = j
    · subst hij
      have hne : ((d + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      simp only [↓reduceIte]
      have : (2 / ((d + 1 : ℕ) : ℝ)) * (((d + 1 : ℕ) : ℝ) / 2) = 1 := by field_simp [hne]
      rw [this, Complex.ofReal_one]
    · simp [hij]
  · -- B³: (d - 1)-dim DST-I plus `e_{d-1}`
    intro i j
    unfold vdot
    change ∑ k : Fin d, cconj ((chebyshevFiveBases d hd).B 3 k i) * (chebyshevFiveBases d hd).B 3 k j = _
    simp_rw [chebyshevFiveBases_B3]
    by_cases hi : i.val < d - 1 <;> by_cases hj : j.val < d - 1
    · simp only [hi, hj, ↓reduceIte]
      set i' : Fin (d - 1) := ⟨i.val, hi⟩
      set j' : Fin (d - 1) := ⟨j.val, hj⟩
      have hsum_eq :
          ∑ k : Fin d,
            cconj (if k.val < d - 1 then
              Complex.ofReal (Real.sqrt (2 / (d : ℝ)) *
                Real.sin (((k.val + 1 : ℕ) : ℝ) * ((i.val + 1 : ℕ) : ℝ) * Real.pi / (d : ℝ)))
              else 0) *
            (if k.val < d - 1 then
              Complex.ofReal (Real.sqrt (2 / (d : ℝ)) *
                Real.sin (((k.val + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) * Real.pi / (d : ℝ)))
              else 0) =
          ∑ k : Fin (d - 1),
            Complex.ofReal ((2 / (d : ℝ)) *
              (Real.sin (((k.val + 1 : ℕ) : ℝ) * ((i'.val + 1 : ℕ) : ℝ) * Real.pi / ((d - 1 + 1 : ℕ) : ℝ)) *
               Real.sin (((k.val + 1 : ℕ) : ℝ) * ((j'.val + 1 : ℕ) : ℝ) * Real.pi / ((d - 1 + 1 : ℕ) : ℝ)))) := by
        have hd1 : d - 1 + 1 = d := by omega
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨d - 1, by omega⟩ : Fin d))]
        have hlast : ¬((⟨d - 1, by omega⟩ : Fin d).val < d - 1) := by simp
        simp only [hlast, ↓reduceIte, cconj_zero', zero_mul, zero_add]
        refine Finset.sum_bij (fun (k : Fin d) hk => ⟨k.val, by
            have hne := (Finset.mem_erase.mp hk).1
            have : k.val ≠ d - 1 := fun h => hne (Fin.ext h)
            omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ h => Fin.ext (Fin.mk.inj h))
          (fun b _ => ⟨⟨b.val, by omega⟩,
            Finset.mem_erase.mpr ⟨fun h => by have hb := b.isLt; have hv := Fin.mk.inj h; omega, Finset.mem_univ _⟩,
            Fin.ext rfl⟩)
          (fun k hk => ?_)
        have hklt : k.val < d - 1 := by
          have hne := (Finset.mem_erase.mp hk).1
          have : k.val ≠ d - 1 := fun h => hne (Fin.ext h)
          omega
        simp only [hklt, ↓reduceIte, hd1, i', j']
        rw [cconj_ofReal, ← Complex.ofReal_mul]
        congr 1
        have hsq : Real.sqrt (2 / (d : ℝ)) * Real.sqrt (2 / (d : ℝ)) = 2 / (d : ℝ) :=
          Real.mul_self_sqrt (by positivity)
        calc
          Real.sqrt (2 / (d : ℝ)) * Real.sin (((k.val + 1 : ℕ) : ℝ) * ((i.val + 1 : ℕ) : ℝ) * Real.pi / (d : ℝ)) *
            (Real.sqrt (2 / (d : ℝ)) * Real.sin (((k.val + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) * Real.pi / (d : ℝ)))
            = (Real.sqrt (2 / (d : ℝ)) * Real.sqrt (2 / (d : ℝ))) *
              (Real.sin (((k.val + 1 : ℕ) : ℝ) * ((i.val + 1 : ℕ) : ℝ) * Real.pi / (d : ℝ)) *
               Real.sin (((k.val + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) * Real.pi / (d : ℝ))) := by ring
          _ = _ := by rw [hsq]
      rw [hsum_eq, ← Complex.ofReal_sum, ← Finset.mul_sum, discrete_sine_orthogonality i' j']
      have hd1 : ((d - 1 + 1 : ℕ) : ℝ) = (d : ℝ) := by congr 1; omega
      have hiff : i' = j' ↔ i = j := ⟨fun h => Fin.ext (Fin.mk.inj h), fun h => by subst h; rfl⟩
      by_cases hij : i = j
      · have hij' : i' = j' := hiff.mpr hij
        simp only [hij, hij', ↓reduceIte, hd1]
        have hd0 : (d : ℝ) ≠ 0 := by positivity
        have : (2 / (d : ℝ)) * ((d : ℝ) / 2) = 1 := by field_simp [hd0]
        rw [this, Complex.ofReal_one]
      · have hij' : i' ≠ j' := mt hiff.mp hij
        simp [hij, hij']
    · simp only [hi, hj, ↓reduceIte]
      have hij : i ≠ j := fun h => by subst h; exact hj hi
      simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : k.val < d - 1
      · have hk' : k.val ≠ d - 1 := ne_of_lt hk
        simp [hk, hk']
      · simp [hk]
    · simp only [hi, hj, ↓reduceIte]
      have hij : i ≠ j := fun h => by subst h; exact hi hj
      simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : k.val < d - 1
      · have hk' : k.val ≠ d - 1 := ne_of_lt hk
        simp [hk, hk']
      · simp [hk]
    · simp only [hi, hj, ↓reduceIte]
      have hij : i = j := Fin.ext (by omega)
      simp only [hij, ↓reduceIte]
      rw [Finset.sum_eq_single (⟨d - 1, by omega⟩ : Fin d)]
      · simp
      · intro k _ hk
        have hk' : k.val ≠ d - 1 := fun h => hk (Fin.ext h)
        simp [hk']
      · intro h; exact (h (Finset.mem_univ _)).elim
  · -- B⁴: phase-shifted (d - 1)-dim DST-I plus `e_{d-1}`
    intro i j
    unfold vdot
    change ∑ k : Fin d, cconj ((chebyshevFiveBases d hd).B 4 k i) * (chebyshevFiveBases d hd).B 4 k j = _
    simp_rw [chebyshevFiveBases_B4]
    by_cases hi : i.val < d - 1 <;> by_cases hj : j.val < d - 1
    · simp only [hi, hj, ↓reduceIte]
      set i' : Fin (d - 1) := ⟨i.val, hi⟩
      set j' : Fin (d - 1) := ⟨j.val, hj⟩
      have hsum_eq :
          ∑ k : Fin d,
            cconj (if k.val < d - 1 then
              Complex.exp (Complex.I * Complex.ofReal ((k.val : ℝ) * (Real.pi / (d : ℝ)))) *
              Complex.ofReal (Real.sqrt (2 / (d : ℝ)) *
                Real.sin (((k.val + 1 : ℕ) : ℝ) * ((i.val + 1 : ℕ) : ℝ) * Real.pi / (d : ℝ)))
              else 0) *
            (if k.val < d - 1 then
              Complex.exp (Complex.I * Complex.ofReal ((k.val : ℝ) * (Real.pi / (d : ℝ)))) *
              Complex.ofReal (Real.sqrt (2 / (d : ℝ)) *
                Real.sin (((k.val + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) * Real.pi / (d : ℝ)))
              else 0) =
          ∑ k : Fin (d - 1),
            Complex.ofReal ((2 / (d : ℝ)) *
              (Real.sin (((k.val + 1 : ℕ) : ℝ) * ((i'.val + 1 : ℕ) : ℝ) * Real.pi / ((d - 1 + 1 : ℕ) : ℝ)) *
               Real.sin (((k.val + 1 : ℕ) : ℝ) * ((j'.val + 1 : ℕ) : ℝ) * Real.pi / ((d - 1 + 1 : ℕ) : ℝ)))) := by
        have hd1 : d - 1 + 1 = d := by omega
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨d - 1, by omega⟩ : Fin d))]
        have hlast : ¬((⟨d - 1, by omega⟩ : Fin d).val < d - 1) := by simp
        simp only [hlast, ↓reduceIte, cconj_zero', zero_mul, zero_add]
        refine Finset.sum_bij (fun (k : Fin d) hk => ⟨k.val, by
            have hne := (Finset.mem_erase.mp hk).1
            have : k.val ≠ d - 1 := fun h => hne (Fin.ext h)
            omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ h => Fin.ext (Fin.mk.inj h))
          (fun b _ => ⟨⟨b.val, by omega⟩,
            Finset.mem_erase.mpr ⟨fun h => by have hb := b.isLt; have hv := Fin.mk.inj h; omega, Finset.mem_univ _⟩,
            Fin.ext rfl⟩)
          (fun k hk => ?_)
        have hklt : k.val < d - 1 := by
          have hne := (Finset.mem_erase.mp hk).1
          have : k.val ≠ d - 1 := fun h => hne (Fin.ext h)
          omega
        simp only [hklt, ↓reduceIte, hd1, i', j']
        rw [cconj_mul', cconj_ofReal]
        have hrew :
            cconj (Complex.exp (Complex.I * Complex.ofReal ((k.val : ℝ) * (Real.pi / (d : ℝ))))) *
                Complex.ofReal (Real.sqrt (2 / (d : ℝ)) *
                  Real.sin (((k.val + 1 : ℕ) : ℝ) * ((i.val + 1 : ℕ) : ℝ) * Real.pi / (d : ℝ))) *
              (Complex.exp (Complex.I * Complex.ofReal ((k.val : ℝ) * (Real.pi / (d : ℝ)))) *
                Complex.ofReal (Real.sqrt (2 / (d : ℝ)) *
                  Real.sin (((k.val + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) * Real.pi / (d : ℝ)))) =
            (cconj (Complex.exp (Complex.I * Complex.ofReal ((k.val : ℝ) * (Real.pi / (d : ℝ))))) *
                Complex.exp (Complex.I * Complex.ofReal ((k.val : ℝ) * (Real.pi / (d : ℝ))))) *
              (Complex.ofReal (Real.sqrt (2 / (d : ℝ)) *
                  Real.sin (((k.val + 1 : ℕ) : ℝ) * ((i.val + 1 : ℕ) : ℝ) * Real.pi / (d : ℝ))) *
                Complex.ofReal (Real.sqrt (2 / (d : ℝ)) *
                  Real.sin (((k.val + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) * Real.pi / (d : ℝ)))) := by
          ring
        rw [hrew, phase_cancel, one_mul, ← Complex.ofReal_mul]
        congr 1
        have hsq : Real.sqrt (2 / (d : ℝ)) * Real.sqrt (2 / (d : ℝ)) = 2 / (d : ℝ) :=
          Real.mul_self_sqrt (by positivity)
        calc
          Real.sqrt (2 / (d : ℝ)) * Real.sin (((k.val + 1 : ℕ) : ℝ) * ((i.val + 1 : ℕ) : ℝ) * Real.pi / (d : ℝ)) *
            (Real.sqrt (2 / (d : ℝ)) * Real.sin (((k.val + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) * Real.pi / (d : ℝ)))
            = (Real.sqrt (2 / (d : ℝ)) * Real.sqrt (2 / (d : ℝ))) *
              (Real.sin (((k.val + 1 : ℕ) : ℝ) * ((i.val + 1 : ℕ) : ℝ) * Real.pi / (d : ℝ)) *
               Real.sin (((k.val + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) * Real.pi / (d : ℝ))) := by ring
          _ = _ := by rw [hsq]
      rw [hsum_eq, ← Complex.ofReal_sum, ← Finset.mul_sum, discrete_sine_orthogonality i' j']
      have hd1 : ((d - 1 + 1 : ℕ) : ℝ) = (d : ℝ) := by congr 1; omega
      have hiff : i' = j' ↔ i = j := ⟨fun h => Fin.ext (Fin.mk.inj h), fun h => by subst h; rfl⟩
      by_cases hij : i = j
      · have hij' : i' = j' := hiff.mpr hij
        simp only [hij, hij', ↓reduceIte, hd1]
        have hd0 : (d : ℝ) ≠ 0 := by positivity
        have : (2 / (d : ℝ)) * ((d : ℝ) / 2) = 1 := by field_simp [hd0]
        rw [this, Complex.ofReal_one]
      · have hij' : i' ≠ j' := mt hiff.mp hij
        simp [hij, hij']
    · simp only [hi, hj, ↓reduceIte]
      have hij : i ≠ j := fun h => by subst h; exact hj hi
      simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : k.val < d - 1
      · have hk' : k.val ≠ d - 1 := ne_of_lt hk
        simp [hk, hk']
      · simp [hk]
    · simp only [hi, hj, ↓reduceIte]
      have hij : i ≠ j := fun h => by subst h; exact hi hj
      simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : k.val < d - 1
      · have hk' : k.val ≠ d - 1 := ne_of_lt hk
        simp [hk, hk']
      · simp [hk]
    · simp only [hi, hj, ↓reduceIte]
      have hij : i = j := Fin.ext (by omega)
      simp only [hij, ↓reduceIte]
      rw [Finset.sum_eq_single (⟨d - 1, by omega⟩ : Fin d)]
      · simp
      · intro k _ hk
        have hk' : k.val ≠ d - 1 := fun h => hk (Fin.ext h)
        simp [hk']
      · intro h; exact (h (Finset.mem_univ _)).elim

private theorem qform_smul_real {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (c : ℝ) (x : Fin d → ℂ) :
    qform A (fun k => Complex.ofReal c * x k) = c ^ 2 * qform A x := by
  simp only [qform, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [cconj_mul', cconj_ofReal]
  have hrew : Complex.ofReal c * cconj (x i) * A i j * (Complex.ofReal c * x j) =
      Complex.ofReal (c ^ 2) * (cconj (x i) * A i j * x j) := by
    rw [Complex.ofReal_pow]; ring
  rw [hrew, Complex.re_ofReal_mul]

/-- **Unconditional Theorem 1 for the explicit Chebyshev five bases (pp. 2–3)**:
for every `d ≥ 2`, the five explicit orthonormal bases `chebyshevFiveBases d hd` (totaling `5 d`
rank-1 outcomes) determine EVERY pure state `|ψ⟩⟨ψ|` among ALL density matrices `ρ`, with no
external `StatisticsSeparate` assumption. -/
public theorem chebyshevFiveBases_determines_pure_states {d : ℕ} (hd : 2 ≤ d)
    (ψ : Fin d → ℂ) (hψ : IsUnitVector ψ)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : IsDensityMatrix ρ)
    (hstat : ∀ ℓ : Fin 5, ∀ j : Fin d,
      basisStat ((chebyshevFiveBases d hd).B ℓ) ρ j =
        basisStat ((chebyshevFiveBases d hd).B ℓ) (pureState ψ) j) :
    ρ = pureState ψ := by
  set p : Fin d → ℝ[X] := fun k => Chebyshev.U ℝ k.val
  have hdeg : ∀ k : Fin d, (p k).natDegree = k.val := fun k => Chebyshev.natDegree_U_natCast ℝ k.val
  have hlead : ∀ k : Fin d, (p k).leadingCoeff ≠ 0 := by
    intro k
    rw [Chebyshev.leadingCoeff_U_natCast ℝ k.val]
    positivity
  set pts : Fin (2 * d - 1) → ℝ := fun m =>
    if m.val < d then Real.cos (((m.val + 1 : ℕ) : ℝ) * Real.pi / ((d + 1 : ℕ) : ℝ))
    else Real.cos (((m.val - d + 1 : ℕ) : ℝ) * Real.pi / (d : ℝ))
  have hinj : Function.Injective pts := by
    intro a b hab
    have hcos_inj : ∀ θ₁ θ₂ : ℝ, 0 < θ₁ → θ₁ < Real.pi → 0 < θ₂ → θ₂ < Real.pi →
        Real.cos θ₁ = Real.cos θ₂ → θ₁ = θ₂ := by
      intro θ₁ θ₂ h1l h1u h2l h2u hceq
      exact Real.strictAntiOn_cos.injOn ⟨le_of_lt h1l, le_of_lt h1u⟩
        ⟨le_of_lt h2l, le_of_lt h2u⟩ hceq
    have hpi : 0 < Real.pi := Real.pi_pos
    have hangle1 : ∀ k : ℕ, k < d →
        0 < ((k + 1 : ℕ) : ℝ) * Real.pi / ((d + 1 : ℕ) : ℝ) ∧
        ((k + 1 : ℕ) : ℝ) * Real.pi / ((d + 1 : ℕ) : ℝ) < Real.pi := by
      intro k hk
      refine ⟨by positivity, ?_⟩
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < ((d + 1 : ℕ) : ℝ))]
      have : ((k + 1 : ℕ) : ℝ) < ((d + 1 : ℕ) : ℝ) := by exact_mod_cast (show k + 1 < d + 1 by omega)
      nlinarith
    have hangle2 : ∀ k : ℕ, k < d - 1 →
        0 < ((k + 1 : ℕ) : ℝ) * Real.pi / (d : ℝ) ∧
        ((k + 1 : ℕ) : ℝ) * Real.pi / (d : ℝ) < Real.pi := by
      intro k hk
      refine ⟨by positivity, ?_⟩
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (d : ℝ))]
      have : ((k + 1 : ℕ) : ℝ) < (d : ℝ) := by exact_mod_cast (show k + 1 < d by omega)
      nlinarith
    by_cases ha : a.val < d <;> by_cases hb : b.val < d
    · simp only [pts, ha, hb, ↓reduceIte] at hab
      have hθ := hcos_inj _ _ (hangle1 a.val ha).1 (hangle1 a.val ha).2
        (hangle1 b.val hb).1 (hangle1 b.val hb).2 hab
      have hne : Real.pi / ((d + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hcast : ((a.val + 1 : ℕ) : ℝ) = ((b.val + 1 : ℕ) : ℝ) := by
        have h1 : ((a.val + 1 : ℕ) : ℝ) * (Real.pi / ((d + 1 : ℕ) : ℝ)) =
            ((b.val + 1 : ℕ) : ℝ) * (Real.pi / ((d + 1 : ℕ) : ℝ)) := by
          linarith [mul_div_assoc ((a.val + 1 : ℕ) : ℝ) Real.pi ((d + 1 : ℕ) : ℝ),
            mul_div_assoc ((b.val + 1 : ℕ) : ℝ) Real.pi ((d + 1 : ℕ) : ℝ)]
        exact mul_right_cancel₀ hne h1
      have hnat : a.val + 1 = b.val + 1 := by exact_mod_cast hcast
      exact Fin.ext (by omega)
    · simp only [pts, ha, hb, ↓reduceIte] at hab
      have hb_isLt : b.val < 2 * d - 1 := b.isLt
      have hblt : b.val - d < d - 1 := by omega
      have hθ := hcos_inj _ _ (hangle1 a.val ha).1 (hangle1 a.val ha).2
        (hangle2 (b.val - d) hblt).1 (hangle2 (b.val - d) hblt).2 hab
      have hcross : ((a.val + 1 : ℕ) : ℝ) * (d : ℝ) =
          ((b.val - d + 1 : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ) := by
        have hd0 : (d : ℝ) ≠ 0 := by positivity
        have hd10 : ((d + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have h1 : ((a.val + 1 : ℕ) : ℝ) / ((d + 1 : ℕ) : ℝ) = ((b.val - d + 1 : ℕ) : ℝ) / (d : ℝ) := by
          have : ((a.val + 1 : ℕ) : ℝ) / ((d + 1 : ℕ) : ℝ) * Real.pi =
              ((b.val - d + 1 : ℕ) : ℝ) / (d : ℝ) * Real.pi := by
            linarith [div_mul_eq_mul_div ((a.val + 1 : ℕ) : ℝ) ((d + 1 : ℕ) : ℝ) Real.pi,
              div_mul_eq_mul_div ((b.val - d + 1 : ℕ) : ℝ) (d : ℝ) Real.pi]
          exact mul_right_cancel₀ Real.pi_ne_zero this
        rw [div_eq_div_iff hd10 hd0] at h1
        exact h1
      have hnat : (a.val + 1) * d = (b.val - d + 1) * (d + 1) := by exact_mod_cast hcross
      have hstep : (b.val - d + 1) * (d + 1) = (b.val - d + 1) * d + (b.val - d + 1) := by ring
      have hge : b.val - d + 1 ≤ a.val + 1 := by nlinarith
      have hdiv : d ∣ (b.val - d + 1) := by
        refine ⟨a.val + 1 - (b.val - d + 1), ?_⟩
        rw [Nat.mul_sub_left_distrib, mul_comm d (a.val + 1), mul_comm d (b.val - d + 1)]
        omega
      have hle : d ≤ b.val - d + 1 := Nat.le_of_dvd (by omega) hdiv
      omega
    · simp only [pts, ha, hb, ↓reduceIte] at hab
      have ha_isLt : a.val < 2 * d - 1 := a.isLt
      have halt : a.val - d < d - 1 := by omega
      have hθ := hcos_inj _ _ (hangle2 (a.val - d) halt).1 (hangle2 (a.val - d) halt).2
        (hangle1 b.val hb).1 (hangle1 b.val hb).2 hab
      have hcross : ((a.val - d + 1 : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ) =
          ((b.val + 1 : ℕ) : ℝ) * (d : ℝ) := by
        have hd0 : (d : ℝ) ≠ 0 := by positivity
        have hd10 : ((d + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have h1 : ((a.val - d + 1 : ℕ) : ℝ) / (d : ℝ) = ((b.val + 1 : ℕ) : ℝ) / ((d + 1 : ℕ) : ℝ) := by
          have : ((a.val - d + 1 : ℕ) : ℝ) / (d : ℝ) * Real.pi =
              ((b.val + 1 : ℕ) : ℝ) / ((d + 1 : ℕ) : ℝ) * Real.pi := by
            linarith [div_mul_eq_mul_div ((a.val - d + 1 : ℕ) : ℝ) (d : ℝ) Real.pi,
              div_mul_eq_mul_div ((b.val + 1 : ℕ) : ℝ) ((d + 1 : ℕ) : ℝ) Real.pi]
          exact mul_right_cancel₀ Real.pi_ne_zero this
        rw [div_eq_div_iff hd0 hd10] at h1
        exact h1
      have hnat : (a.val - d + 1) * (d + 1) = (b.val + 1) * d := by exact_mod_cast hcross
      have hstep : (a.val - d + 1) * (d + 1) = (a.val - d + 1) * d + (a.val - d + 1) := by ring
      have hge : a.val - d + 1 ≤ b.val + 1 := by nlinarith
      have hdiv : d ∣ (a.val - d + 1) := by
        refine ⟨b.val + 1 - (a.val - d + 1), ?_⟩
        rw [Nat.mul_sub_left_distrib, mul_comm d (b.val + 1), mul_comm d (a.val - d + 1)]
        omega
      have hle : d ≤ a.val - d + 1 := Nat.le_of_dvd (by omega) hdiv
      omega
    · simp only [pts, ha, hb, ↓reduceIte] at hab
      have halt : a.val - d < d - 1 := by omega
      have hblt : b.val - d < d - 1 := by omega
      have hθ := hcos_inj _ _ (hangle2 (a.val - d) halt).1 (hangle2 (a.val - d) halt).2
        (hangle2 (b.val - d) hblt).1 (hangle2 (b.val - d) hblt).2 hab
      have hne : Real.pi / (d : ℝ) ≠ 0 := by positivity
      have hcast : ((a.val - d + 1 : ℕ) : ℝ) = ((b.val - d + 1 : ℕ) : ℝ) := by
        have h1 : ((a.val - d + 1 : ℕ) : ℝ) * (Real.pi / (d : ℝ)) =
            ((b.val - d + 1 : ℕ) : ℝ) * (Real.pi / (d : ℝ)) := by
          linarith [mul_div_assoc ((a.val - d + 1 : ℕ) : ℝ) Real.pi (d : ℝ),
            mul_div_assoc ((b.val - d + 1 : ℕ) : ℝ) Real.pi (d : ℝ)]
        exact mul_right_cancel₀ hne h1
      have hnat : a.val - d + 1 = b.val - d + 1 := by exact_mod_cast hcast
      exact Fin.ext (by omega)
  set α : ℝ := Real.pi / (d : ℝ)
  have hα : ∀ j : ℕ, 1 ≤ j → j < d → Real.sin ((j : ℝ) * α) ≠ 0 := by
    intro j hj1 hjd
    refine ne_of_gt (Real.sin_pos_of_pos_of_lt_pi ?_ ?_)
    · have : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
      positivity
    · rw [show (j : ℝ) * α = (j : ℝ) * Real.pi / (d : ℝ) by dsimp [α]; ring]
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (d : ℝ))]
      have : (j : ℝ) < (d : ℝ) := by exact_mod_cast hjd
      nlinarith [Real.pi_pos]
  have hB0 : ∀ k : Fin d, (ρ k k).re = nsq (ψ k) := by
    intro k
    have h := hstat 0 k
    have hid : ∀ i j : Fin d, (chebyshevFiveBases d hd).B 0 i j = if i = j then 1 else 0 :=
      fun _ _ => rfl
    rw [basisStat_of_identity hid ρ k, basisStat_of_identity hid (pureState ψ) k] at h
    rw [h]
    simp only [pureState]
    have := congrArg Complex.re (mul_cconj_self (ψ k))
    simpa using this
  have hEq1 : ∀ m : Fin (2 * d - 1),
      qform ρ (fun k => Complex.ofReal ((p k).eval (pts m))) =
        qform (pureState ψ) (fun k => Complex.ofReal ((p k).eval (pts m))) := by
    intro m
    by_cases hm : m.val < d
    · set j : Fin d := ⟨m.val, hm⟩
      set θ : ℝ := ((j.val + 1 : ℕ) : ℝ) * Real.pi / ((d + 1 : ℕ) : ℝ)
      set c : ℝ := Real.sqrt (2 / ((d + 1 : ℕ) : ℝ)) * Real.sin θ
      have hsin_pos : 0 < Real.sin θ := by
        refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
        dsimp [θ]
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < ((d + 1 : ℕ) : ℝ))]
        have : ((j.val + 1 : ℕ) : ℝ) < ((d + 1 : ℕ) : ℝ) := by exact_mod_cast (show j.val + 1 < d + 1 by omega)
        nlinarith [Real.pi_pos]
      have hc_ne : c ≠ 0 := mul_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (by positivity))) (ne_of_gt hsin_pos)
      have hvec : (fun k : Fin d => (chebyshevFiveBases d hd).B 1 k j) =
          (fun k : Fin d => Complex.ofReal c * Complex.ofReal ((p k).eval (pts m))) := by
        funext k
        simp only [chebyshevFiveBases, show (1 : Fin 5) ≠ 0 by decide, pts, hm, ↓reduceIte, ← Complex.ofReal_mul]
        congr 1
        have hU := chebyshevU_eval_cos_mul_sin k.val θ
        have harg : (((k.val + 1 : ℕ) : ℝ) * θ) =
            ((k.val + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) * Real.pi / ((d + 1 : ℕ) : ℝ) := by
          dsimp [θ]; ring
        rw [harg] at hU
        calc
          Real.sqrt (2 / ((d + 1 : ℕ) : ℝ)) *
              Real.sin (((k.val + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) * Real.pi / ((d + 1 : ℕ) : ℝ))
            = Real.sqrt (2 / ((d + 1 : ℕ) : ℝ)) * ((Chebyshev.U ℝ k.val).eval (Real.cos θ) * Real.sin θ) := by
              rw [hU]
          _ = c * (p k).eval (Real.cos θ) := by dsimp [c, p]; ring
      have h := hstat 1 j
      unfold basisStat at h
      rw [hvec, qform_smul_real, qform_smul_real] at h
      exact mul_left_cancel₀ (pow_ne_zero 2 hc_ne) h
    · set j : Fin d := ⟨m.val - d, by omega⟩
      have hj : j.val < d - 1 := by dsimp [j]; omega
      set θ : ℝ := ((j.val + 1 : ℕ) : ℝ) * Real.pi / (d : ℝ)
      set c : ℝ := Real.sqrt (2 / (d : ℝ)) * Real.sin θ
      have hsin_pos : 0 < Real.sin θ := by
        refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
        dsimp [θ]
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (d : ℝ))]
        have : ((j.val + 1 : ℕ) : ℝ) < (d : ℝ) := by exact_mod_cast (show j.val + 1 < d by omega)
        nlinarith [Real.pi_pos]
      have hc_ne : c ≠ 0 := mul_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (by positivity))) (ne_of_gt hsin_pos)
      have hvec : (fun k : Fin d => (chebyshevFiveBases d hd).B 3 k j) =
          (fun k : Fin d => Complex.ofReal c * Complex.ofReal ((p k).eval (pts m))) := by
        funext k
        simp only [chebyshevFiveBases, show (3 : Fin 5) ≠ 0 by decide,
          show (3 : Fin 5) ≠ 1 by decide, show (3 : Fin 5) ≠ 2 by decide, hj, pts, hm, ↓reduceIte]
        by_cases hk : k.val < d - 1
        · simp only [hk, ↓reduceIte, ← Complex.ofReal_mul]
          congr 1
          have hU := chebyshevU_eval_cos_mul_sin k.val θ
          have harg : (((k.val + 1 : ℕ) : ℝ) * θ) =
              ((k.val + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) * Real.pi / (d : ℝ) := by
            dsimp [θ]; ring
          rw [harg] at hU
          calc
            Real.sqrt (2 / (d : ℝ)) *
                Real.sin (((k.val + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) * Real.pi / (d : ℝ))
              = Real.sqrt (2 / (d : ℝ)) * ((Chebyshev.U ℝ k.val).eval (Real.cos θ) * Real.sin θ) := by
                rw [hU]
            _ = c * (p k).eval (Real.cos θ) := by dsimp [c, p]; ring
        · simp only [hk, ↓reduceIte]
          have hkd : k.val + 1 = d := by omega
          have hU := chebyshevU_eval_cos_mul_sin k.val θ
          have harg : (((k.val + 1 : ℕ) : ℝ) * θ) = ((j.val + 1 : ℕ) : ℝ) * Real.pi := by
            rw [hkd]; dsimp [θ]
            have hd0 : (d : ℝ) ≠ 0 := by positivity
            field_simp [hd0]
          rw [harg, Real.sin_nat_mul_pi] at hU
          have hU0 : (p k).eval (Real.cos θ) = 0 :=
            (mul_eq_zero.mp hU).resolve_right (ne_of_gt hsin_pos)
          change (0 : ℂ) = Complex.ofReal c * Complex.ofReal ((p k).eval (Real.cos θ))
          rw [hU0, Complex.ofReal_zero, mul_zero]
      have h := hstat 3 j
      unfold basisStat at h
      rw [hvec, qform_smul_real, qform_smul_real] at h
      exact mul_left_cancel₀ (pow_ne_zero 2 hc_ne) h
  have hEq2 : ∀ m : Fin (2 * d - 1),
      qform ρ (fun k =>
          Complex.exp (Complex.I * Complex.ofReal ((k.val : ℝ) * α)) *
            Complex.ofReal ((p k).eval (pts m))) =
        qform (pureState ψ) (fun k =>
          Complex.exp (Complex.I * Complex.ofReal ((k.val : ℝ) * α)) *
            Complex.ofReal ((p k).eval (pts m))) := by
    intro m
    by_cases hm : m.val < d
    · set j : Fin d := ⟨m.val, hm⟩
      set θ : ℝ := ((j.val + 1 : ℕ) : ℝ) * Real.pi / ((d + 1 : ℕ) : ℝ)
      set c : ℝ := Real.sqrt (2 / ((d + 1 : ℕ) : ℝ)) * Real.sin θ
      have hsin_pos : 0 < Real.sin θ := by
        refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
        dsimp [θ]
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < ((d + 1 : ℕ) : ℝ))]
        have : ((j.val + 1 : ℕ) : ℝ) < ((d + 1 : ℕ) : ℝ) := by exact_mod_cast (show j.val + 1 < d + 1 by omega)
        nlinarith [Real.pi_pos]
      have hc_ne : c ≠ 0 := mul_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (by positivity))) (ne_of_gt hsin_pos)
      have hvec : (fun k : Fin d => (chebyshevFiveBases d hd).B 2 k j) =
          (fun k : Fin d => Complex.ofReal c *
            (Complex.exp (Complex.I * Complex.ofReal ((k.val : ℝ) * α)) *
              Complex.ofReal ((p k).eval (pts m)))) := by
        funext k
        rw [chebyshevFiveBases_B2]
        have hpts_eq : pts m = Real.cos θ := by simp [pts, hm, θ, j]
        rw [hpts_eq]
        have hU := chebyshevU_eval_cos_mul_sin k.val θ
        have harg : (((k.val + 1 : ℕ) : ℝ) * θ) =
            ((k.val + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) * Real.pi / ((d + 1 : ℕ) : ℝ) := by
          dsimp [θ]; ring
        rw [harg] at hU
        have hval :
            Real.sqrt (2 / ((d + 1 : ℕ) : ℝ)) *
              Real.sin (((k.val + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) * Real.pi / ((d + 1 : ℕ) : ℝ)) =
            c * (p k).eval (Real.cos θ) := by
          rw [← hU]; dsimp [c, p]; ring
        rw [hval, show Complex.ofReal (c * (p k).eval (Real.cos θ)) =
            Complex.ofReal c * Complex.ofReal ((p k).eval (Real.cos θ)) from Complex.ofReal_mul _ _]
        dsimp [α]; ring
      have h := hstat 2 j
      unfold basisStat at h
      rw [hvec, qform_smul_real, qform_smul_real] at h
      exact mul_left_cancel₀ (pow_ne_zero 2 hc_ne) h
    · set j : Fin d := ⟨m.val - d, by omega⟩
      have hj : j.val < d - 1 := by dsimp [j]; omega
      set θ : ℝ := ((j.val + 1 : ℕ) : ℝ) * Real.pi / (d : ℝ)
      set c : ℝ := Real.sqrt (2 / (d : ℝ)) * Real.sin θ
      have hsin_pos : 0 < Real.sin θ := by
        refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
        dsimp [θ]
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (d : ℝ))]
        have : ((j.val + 1 : ℕ) : ℝ) < (d : ℝ) := by exact_mod_cast (show j.val + 1 < d by omega)
        nlinarith [Real.pi_pos]
      have hc_ne : c ≠ 0 := mul_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (by positivity))) (ne_of_gt hsin_pos)
      have hvec : (fun k : Fin d => (chebyshevFiveBases d hd).B 4 k j) =
          (fun k : Fin d => Complex.ofReal c *
            (Complex.exp (Complex.I * Complex.ofReal ((k.val : ℝ) * α)) *
              Complex.ofReal ((p k).eval (pts m)))) := by
        funext k
        rw [chebyshevFiveBases_B4]
        have hpts_eq : pts m = Real.cos θ := by simp [pts, hm, θ, j]
        rw [hpts_eq]
        simp only [hj, ↓reduceIte]
        by_cases hk : k.val < d - 1
        · simp only [hk, ↓reduceIte]
          have hU := chebyshevU_eval_cos_mul_sin k.val θ
          have harg : (((k.val + 1 : ℕ) : ℝ) * θ) =
              ((k.val + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) * Real.pi / (d : ℝ) := by
            dsimp [θ]; ring
          rw [harg] at hU
          have hval :
              Real.sqrt (2 / (d : ℝ)) *
                Real.sin (((k.val + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) * Real.pi / (d : ℝ)) =
              c * (p k).eval (Real.cos θ) := by
            rw [← hU]; dsimp [c, p]; ring
          rw [hval, show Complex.ofReal (c * (p k).eval (Real.cos θ)) =
              Complex.ofReal c * Complex.ofReal ((p k).eval (Real.cos θ)) from Complex.ofReal_mul _ _]
          dsimp [α]; ring
        · simp only [hk, ↓reduceIte]
          have hkd : k.val + 1 = d := by omega
          have hU := chebyshevU_eval_cos_mul_sin k.val θ
          have harg : (((k.val + 1 : ℕ) : ℝ) * θ) = ((j.val + 1 : ℕ) : ℝ) * Real.pi := by
            rw [hkd]; dsimp [θ]
            have hd0 : (d : ℝ) ≠ 0 := by positivity
            field_simp [hd0]
          rw [harg, Real.sin_nat_mul_pi] at hU
          have hU0 : (p k).eval (Real.cos θ) = 0 :=
            (mul_eq_zero.mp hU).resolve_right (ne_of_gt hsin_pos)
          rw [hU0, Complex.ofReal_zero, mul_zero, mul_zero]
      have h := hstat 4 j
      unfold basisStat at h
      rw [hvec, qform_smul_real, qform_smul_real] at h
      exact mul_left_cancel₀ (pow_ne_zero 2 hc_ne) h
  exact theorem1_poly_interpolation (by omega) p hdeg hlead pts hinj α hα ψ hψ ρ hρ hB0 hEq1 hEq2

/-- Total number of projective measurement outcomes across the five Chebyshev bases is `5 * d`. -/
public theorem chebyshevFiveBases_outcome_count (d : ℕ) :
    Fintype.card (Fin 5 × Fin d) = 5 * d := by
  simp

/-! ## Repaired Theorem 2 (Stability) and Theorems 3 & 4 (Stable Recovery I & II) -/

/-- The Frobenius norm squared `‖X‖_F² = ∑_{i,j} |X_{ij}|²` on `d × d` complex matrices. -/
public def frobNormSq {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, nsq (X i j)

/-- The Frobenius norm `‖X‖_F = √(∑_{i,j} |X_{ij}|²)`. -/
public noncomputable def frobNorm {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  Real.sqrt (frobNormSq X)

/-- The ℓ₂ norm of a measurement outcome array `M_Q(X) ∈ ℝ^{l × m}`. -/
public noncomputable def statNorm {l m : ℕ} (y : Fin l → Fin m → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin l, ∑ j : Fin m, (y i j) ^ 2)

/-- Equivalent spectral/variational characterization of `λ₂(X) ≤ 0`:
every two-dimensional subspace spanned by orthonormal `u₁, u₂` contains a unit-coefficient
vector on which the Hermitian quadratic form of `X` is nonpositive. -/
public def AtMostOnePosEig {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∀ u₁ u₂ : Fin d → ℂ, IsUnitVector u₁ → IsUnitVector u₂ → vdot u₁ u₂ = 0 →
    ∃ a b : ℂ, nsq a + nsq b = 1 ∧ qform X (fun i => a * u₁ i + b * u₂ i) ≤ 0

/-- The repaired unit-sphere cone `K = {X ∈ H(d) : λ₂(X) ≤ 0, ‖X‖_F = 1}` of Theorem 2 (p. 3). -/
public def StabilityCone (d : ℕ) : Set (Matrix (Fin d) (Fin d) ℂ) :=
  {X | IsHermitian X ∧ AtMostOnePosEig X ∧ frobNormSq X = 1}

private theorem frobNormSq_nonneg {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) : 0 ≤ frobNormSq X :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => nsq_nonneg' (X i j)

private theorem frobNormSq_eq_zero_iff {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) :
    frobNormSq X = 0 ↔ X = 0 := by
  constructor
  · intro h
    ext i j
    have hi : ∑ j' : Fin d, nsq (X i j') = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i' _ =>
        Finset.sum_nonneg fun j' _ => nsq_nonneg' (X i' j')).mp h i (Finset.mem_univ i)
    have hij : nsq (X i j) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j' _ => nsq_nonneg' (X i j')).mp hi j (Finset.mem_univ j)
    exact (nsq_eq_zero_iff _).mp hij
  · rintro rfl
    simp [frobNormSq, nsq]

private theorem frobNorm_pos_of_ne_zero {d : ℕ} {X : Matrix (Fin d) (Fin d) ℂ} (hX : X ≠ 0) :
    0 < frobNorm X :=
  Real.sqrt_pos.mpr (lt_of_le_of_ne (frobNormSq_nonneg X)
    (Ne.symm (mt (frobNormSq_eq_zero_iff X).mp hX)))

private theorem frobNormSq_real_smul {d : ℕ} (c : ℝ) (X : Matrix (Fin d) (Fin d) ℂ) :
    frobNormSq (Complex.ofReal c • X) = c ^ 2 * frobNormSq X := by
  simp only [frobNormSq, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact nsq_ofReal_mul c (X i j)

private theorem qform_real_smul_mat {d : ℕ} (c : ℝ) (X : Matrix (Fin d) (Fin d) ℂ) (x : Fin d → ℂ) :
    qform (Complex.ofReal c • X) x = c * qform X x := by
  simp only [qform, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hrew : cconj (x i) * (Complex.ofReal c * X i j) * x j =
      Complex.ofReal c * (cconj (x i) * X i j * x j) := by ring
  rw [hrew, Complex.re_ofReal_mul]

private theorem stat_real_smul {d l m : ℕ} (Q : MeasurementScheme d l m) (c : ℝ)
    (X : Matrix (Fin d) (Fin d) ℂ) (i : Fin l) (j : Fin m) :
    Q.stat (Complex.ofReal c • X) i j = c * Q.stat X i j := by
  simp only [MeasurementScheme.stat, inner, Matrix.smul_apply, smul_eq_mul, Complex.re_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have hrew : Complex.ofReal c * X a b * Q.povm i j b a =
      Complex.ofReal c * (X a b * Q.povm i j b a) := by ring
  rw [hrew, Complex.re_ofReal_mul]

private theorem statNorm_smul {l m : ℕ} (c : ℝ) (hc : 0 ≤ c) (y : Fin l → Fin m → ℝ) :
    statNorm (fun i j => c * y i j) = c * statNorm y := by
  unfold statNorm
  have hsq : ∑ i : Fin l, ∑ j : Fin m, (c * y i j) ^ 2 =
      c ^ 2 * ∑ i : Fin l, ∑ j : Fin m, (y i j) ^ 2 := by
    simp only [mul_pow, Finset.mul_sum]
  rw [hsq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

private theorem statNorm_add_le {l m : ℕ} (x y : Fin l → Fin m → ℝ) :
    statNorm (fun i j => x i j + y i j) ≤ statNorm x + statNorm y := by
  set Sx := ∑ i : Fin l, ∑ j : Fin m, (x i j) ^ 2
  set Sy := ∑ i : Fin l, ∑ j : Fin m, (y i j) ^ 2
  set Sxy := ∑ i : Fin l, ∑ j : Fin m, x i j * y i j
  have hSx : 0 ≤ Sx := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hSy : 0 ≤ Sy := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcs : Sxy ^ 2 ≤ Sx * Sy := by
    have hflat : ∀ (f : Fin l × Fin m → ℝ), ∑ p : Fin l × Fin m, f p = ∑ i : Fin l, ∑ j : Fin m, f (i, j) :=
      fun f => Fintype.sum_prod_type f
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin l × Fin m))
      (fun p => x p.1 p.2) (fun p => y p.1 p.2)
    simpa only [hflat] using h1
  have hSxy_le : Sxy ≤ Real.sqrt Sx * Real.sqrt Sy := by
    rw [← Real.sqrt_mul hSx]
    exact Real.le_sqrt_of_sq_le hcs
  have hexp : ∑ i : Fin l, ∑ j : Fin m, (x i j + y i j) ^ 2 = Sx + 2 * Sxy + Sy := by
    have h1 : ∀ i : Fin l, ∑ j : Fin m, (x i j + y i j) ^ 2 =
        ∑ j : Fin m, (x i j) ^ 2 + 2 * ∑ j : Fin m, x i j * y i j + ∑ j : Fin m, (y i j) ^ 2 := by
      intro i
      simp only [add_sq, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1; congr 1
      refine Finset.sum_congr rfl fun j _ => by ring
    simp only [h1, Finset.sum_add_distrib, ← Finset.mul_sum, Sx, Sy, Sxy]
  unfold statNorm
  rw [hexp]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hsq_rhs : (Real.sqrt Sx + Real.sqrt Sy) ^ 2 = Sx + 2 * (Real.sqrt Sx * Real.sqrt Sy) + Sy := by
    nlinarith [Real.sq_sqrt hSx, Real.sq_sqrt hSy]
  linarith

private theorem statNorm_sub_comm {l m : ℕ} (x y : Fin l → Fin m → ℝ) :
    statNorm (fun i j => x i j - y i j) = statNorm (fun i j => y i j - x i j) := by
  unfold statNorm
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Helper: given any two vectors `u₁, u₂` and any target `v`, find unit-norm `(a, b) ∈ ℂ²`
making `a u₁ + b u₂` orthogonal to `v`. -/
private theorem exists_unit_orth_comb {d : ℕ} (u₁ u₂ v : Fin d → ℂ) :
    ∃ a b : ℂ, nsq a + nsq b = 1 ∧ vdot (fun k => a * u₁ k + b * u₂ k) v = 0 := by
  set α₁ : ℂ := vdot u₁ v
  set α₂ : ℂ := vdot u₂ v
  by_cases hα : α₁ = 0 ∧ α₂ = 0
  · refine ⟨1, 0, by simp [nsq], ?_⟩
    simp only [one_mul, zero_mul, add_zero]
    exact hα.1
  · set s : ℝ := Real.sqrt (nsq α₁ + nsq α₂)
    have hs_pos : 0 < s := by
      refine Real.sqrt_pos.mpr ?_
      by_cases h1 : α₁ = 0
      · have h2 : α₂ ≠ 0 := fun h => hα ⟨h1, h⟩
        linarith [nsq_pos_of_ne_zero h2, nsq_nonneg' α₁]
      · linarith [nsq_pos_of_ne_zero h1, nsq_nonneg' α₂]
    set a : ℂ := Complex.ofReal (1 / s) * cconj α₂
    set b : ℂ := -(Complex.ofReal (1 / s) * cconj α₁)
    refine ⟨a, b, ?_, ?_⟩
    · rw [nsq_neg', nsq_ofReal_mul, nsq_ofReal_mul, nsq_cconj', nsq_cconj']
      have hsq : s ^ 2 = nsq α₁ + nsq α₂ :=
        Real.sq_sqrt (by linarith [nsq_nonneg' α₁, nsq_nonneg' α₂])
      have hs0 : s ≠ 0 := ne_of_gt hs_pos
      field_simp [hs0]
      linarith
    · have hlin : vdot (fun k => a * u₁ k + b * u₂ k) v = cconj a * α₁ + cconj b * α₂ := by
        simp only [vdot, α₁, α₂, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [cconj_add', cconj_mul']
        ring
      rw [hlin]
      simp only [a, b, cconj_neg', cconj_mul', cconj_ofReal, cconj_cconj']
      ring

/-- Equivalence between `AtMostOnePosEig X` and the sorted-eigenvalue condition `λ₂(X) ≤ 0`
for any Hermitian `d × d` matrix (`d ≥ 2`). -/
public theorem atMostOnePosEig_iff_second_eigenvalue_nonpos {d : ℕ} (hd : 2 ≤ d)
    (X : Matrix (Fin d) (Fin d) ℂ) (hX : X.IsHermitian) :
    AtMostOnePosEig X ↔ hX.eigenvalues₀ ⟨1, by simp; omega⟩ ≤ 0 := by
  set e : Fin (Fintype.card (Fin d)) ≃ Fin d := Fintype.equivOfCardEq (Fintype.card_fin _)
  set k₀ : Fin (Fintype.card (Fin d)) := ⟨0, by simp; omega⟩
  set k₁ : Fin (Fintype.card (Fin d)) := ⟨1, by simp; omega⟩
  constructor
  · intro hAt
    by_contra hpos
    push Not at hpos
    set i₀ : Fin d := e k₀
    set i₁ : Fin d := e k₁
    have hi_ne : i₀ ≠ i₁ := fun heq => by
      have hval := congrArg Fin.val (e.injective heq)
      simp [k₀, k₁] at hval
    set u₁ : Fin d → ℂ := ⇑(hX.eigenvectorBasis i₀)
    set u₂ : Fin d → ℂ := ⇑(hX.eigenvectorBasis i₁)
    have horth := hX.eigenvectorBasis.orthonormal
    have hvdot_inner : ∀ a b : Fin d,
        vdot (⇑(hX.eigenvectorBasis a)) (⇑(hX.eigenvectorBasis b)) =
          @Inner.inner ℂ _ _ (hX.eigenvectorBasis a) (hX.eigenvectorBasis b) := by
      intro a b
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [vdot, dotProduct, Pi.star_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show star (hX.eigenvectorBasis a k) = cconj (hX.eigenvectorBasis a k) from (cconj_eq_star _).symm,
        mul_comm]
    have hu1 : IsUnitVector u₁ := by
      have h1 : @Inner.inner ℂ _ _ (hX.eigenvectorBasis i₀) (hX.eigenvectorBasis i₀) = 1 := by
        rw [orthonormal_iff_ite.mp horth]; simp
      have h2 := congrArg Complex.re (hvdot_inner i₀ i₀)
      rw [h1, Complex.one_re] at h2
      simp only [vdot, Complex.re_sum] at h2
      have hterm : ∀ k, (cconj (u₁ k) * u₁ k).re = nsq (u₁ k) := fun k => by
        rw [cconj_mul_self, Complex.ofReal_re]
      simp only [u₁, hterm] at h2 ⊢
      exact h2
    have hu2 : IsUnitVector u₂ := by
      have h1 : @Inner.inner ℂ _ _ (hX.eigenvectorBasis i₁) (hX.eigenvectorBasis i₁) = 1 := by
        rw [orthonormal_iff_ite.mp horth]; simp
      have h2 := congrArg Complex.re (hvdot_inner i₁ i₁)
      rw [h1, Complex.one_re] at h2
      simp only [vdot, Complex.re_sum] at h2
      have hterm : ∀ k, (cconj (u₂ k) * u₂ k).re = nsq (u₂ k) := fun k => by
        rw [cconj_mul_self, Complex.ofReal_re]
      simp only [u₂, hterm] at h2 ⊢
      exact h2
    have hu12 : vdot u₁ u₂ = 0 := by
      rw [hvdot_inner i₀ i₁, orthonormal_iff_ite.mp horth]
      simp [hi_ne]
    rcases hAt u₁ u₂ hu1 hu2 hu12 with ⟨a, b, hab, hqle⟩
    have hev0 : hX.eigenvalues i₀ = hX.eigenvalues₀ k₀ := by
      simp [Matrix.IsHermitian.eigenvalues, i₀, e]
    have hev1 : hX.eigenvalues i₁ = hX.eigenvalues₀ k₁ := by
      simp [Matrix.IsHermitian.eigenvalues, i₁, e]
    have hlam0_ge : hX.eigenvalues₀ k₁ ≤ hX.eigenvalues₀ k₀ :=
      hX.eigenvalues₀_antitone (show k₀ ≤ k₁ by simp [k₀, k₁])
    have hlam0_pos : 0 < hX.eigenvalues i₀ := by linarith
    have hlam1_pos : 0 < hX.eigenvalues i₁ := by linarith
    have hmulVec : X.mulVec (fun k => a * u₁ k + b * u₂ k) =
        fun k => (Complex.ofReal (hX.eigenvalues i₀) * a) * u₁ k +
          (Complex.ofReal (hX.eigenvalues i₁) * b) * u₂ k := by
      have hlin : (fun k => a * u₁ k + b * u₂ k) = a • u₁ + b • u₂ := rfl
      rw [hlin, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        hX.mulVec_eigenvectorBasis i₀, hX.mulVec_eigenvectorBasis i₁]
      funext k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
      ring
    have hq_calc : qform X (fun k => a * u₁ k + b * u₂ k) =
        hX.eigenvalues i₀ * nsq a + hX.eigenvalues i₁ * nsq b := by
      rw [qform_eq_re_dotProduct, hmulVec]
      have hdot :
          star (fun k => a * u₁ k + b * u₂ k) ⬝ᵥ
            (fun k => (Complex.ofReal (hX.eigenvalues i₀) * a) * u₁ k +
              (Complex.ofReal (hX.eigenvalues i₁) * b) * u₂ k) =
          Complex.ofReal (hX.eigenvalues i₀) * Complex.ofReal (nsq a) * vdot u₁ u₁ +
          Complex.ofReal (hX.eigenvalues i₁) * (cconj a * b) * vdot u₁ u₂ +
          Complex.ofReal (hX.eigenvalues i₀) * (cconj b * a) * vdot u₂ u₁ +
          Complex.ofReal (hX.eigenvalues i₁) * Complex.ofReal (nsq b) * vdot u₂ u₂ := by
        simp only [dotProduct, Pi.star_apply, vdot, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [show star (a * u₁ k + b * u₂ k) = cconj (a * u₁ k + b * u₂ k) from (cconj_eq_star _).symm,
          cconj_add', cconj_mul', cconj_mul', ← cconj_mul_self a, ← cconj_mul_self b]
        ring
      have hv11 : vdot u₁ u₁ = 1 := by
        rw [hvdot_inner i₀ i₀, orthonormal_iff_ite.mp horth]; simp
      have hv22 : vdot u₂ u₂ = 1 := by
        rw [hvdot_inner i₁ i₁, orthonormal_iff_ite.mp horth]; simp
      have hv21 : vdot u₂ u₁ = 0 := by
        rw [hvdot_inner i₁ i₀, orthonormal_iff_ite.mp horth]; simp [Ne.symm hi_ne]
      rw [hdot, hv11, hv22, hu12, hv21]
      simp
    have hna : 0 ≤ nsq a := nsq_nonneg' a
    have hnb : 0 ≤ nsq b := nsq_nonneg' b
    rw [hq_calc] at hqle
    nlinarith
  · intro hle2 u₁ u₂ _ _ _
    set i₀ : Fin d := e k₀
    set v₀ : Fin d → ℂ := ⇑(hX.eigenvectorBasis i₀)
    rcases exists_unit_orth_comb u₁ u₂ v₀ with ⟨a, b, hab, horth0⟩
    refine ⟨a, b, hab, ?_⟩
    set w : Fin d → ℂ := fun k => a * u₁ k + b * u₂ k
    set wE : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 w
    have hcoeff0 : @Inner.inner ℂ _ _ (hX.eigenvectorBasis i₀) wE = 0 := by
      have h1 : @Inner.inner ℂ _ _ wE (hX.eigenvectorBasis i₀) = 0 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        have heq : dotProduct (⇑(hX.eigenvectorBasis i₀)) (star ⇑wE) = vdot w v₀ := by
          simp only [dotProduct, vdot, Pi.star_apply, wE, v₀]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [show star (w k) = cconj (w k) from (cconj_eq_star _).symm, mul_comm]
        rw [heq, horth0]
      rw [← inner_conj_symm, h1, map_zero]
    have hq_eig : qform X w =
        ∑ i : Fin d, hX.eigenvalues i * nsq (@Inner.inner ℂ _ _ (hX.eigenvectorBasis i) wE) := by
      have hdecomp : wE = ∑ i : Fin d, (@Inner.inner ℂ _ _ (hX.eigenvectorBasis i) wE) • hX.eigenvectorBasis i :=
        (hX.eigenvectorBasis.sum_repr' wE).symm
      have hw_eq : w = ∑ i : Fin d, (@Inner.inner ℂ _ _ (hX.eigenvectorBasis i) wE) • (⇑(hX.eigenvectorBasis i)) := by
        funext k
        have hk := congrFun (congrArg WithLp.ofLp hdecomp) k
        simpa [wE] using hk
      have hXw : X.mulVec w =
          ∑ i : Fin d, (Complex.ofReal (hX.eigenvalues i) * @Inner.inner ℂ _ _ (hX.eigenvectorBasis i) wE) •
            (⇑(hX.eigenvectorBasis i)) := by
        rw [hw_eq, Matrix.mulVec_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.mulVec_smul, hX.mulVec_eigenvectorBasis i]
        funext k
        simp only [Pi.smul_apply, smul_eq_mul, Complex.real_smul]; ring
      rw [qform_eq_re_dotProduct, hXw]
      have hdot_sum : star w ⬝ᵥ (∑ i : Fin d,
          (Complex.ofReal (hX.eigenvalues i) * @Inner.inner ℂ _ _ (hX.eigenvectorBasis i) wE) •
            (⇑(hX.eigenvectorBasis i))) =
          ∑ i : Fin d, (Complex.ofReal (hX.eigenvalues i) * @Inner.inner ℂ _ _ (hX.eigenvectorBasis i) wE) *
            (star w ⬝ᵥ ⇑(hX.eigenvectorBasis i)) := by
        simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
      rw [hdot_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hinner_i : star w ⬝ᵥ ⇑(hX.eigenvectorBasis i) =
          cconj (@Inner.inner ℂ _ _ (hX.eigenvectorBasis i) wE) := by
        rw [cconj_eq_star, inner_conj_symm, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      rw [hinner_i, mul_assoc, mul_cconj_self, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hq_eig]
    refine Finset.sum_nonpos fun i _ => ?_
    by_cases hi0 : i = i₀
    · subst hi0; rw [hcoeff0]; simp [nsq]
    · have hidx_ge : k₁ ≤ e.symm i := by
        have hne0 : e.symm i ≠ k₀ := fun h0 => hi0 (e.symm.injective (by simp [i₀, h0]))
        have hval0 : (e.symm i).val ≠ 0 := fun h => hne0 (Fin.ext h)
        show 1 ≤ (e.symm i).val
        omega
      have hev_le : hX.eigenvalues i ≤ 0 := le_trans (hX.eigenvalues₀_antitone hidx_ge) hle2
      exact mul_nonpos_of_nonpos_of_nonneg hev_le (nsq_nonneg' _)

/-- Every difference `|ψ⟩⟨ψ| - ρ` (with `ρ ≥ 0`, not necessarily normalized) satisfies
`AtMostOnePosEig`. -/
public theorem pure_minus_psd_atMostOnePosEig {d : ℕ}
    (ψ : Fin d → ℂ) (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : IsPosSemidef ρ) :
    AtMostOnePosEig (pureState ψ - ρ) := by
  intro u₁ u₂ _ _ _
  rcases exists_unit_orth_comb u₁ u₂ ψ with ⟨a, b, hab, horth⟩
  refine ⟨a, b, hab, ?_⟩
  rw [qform_sub, qform_pureState, horth]
  have hρw : 0 ≤ qform ρ (fun k => a * u₁ k + b * u₂ k) := hρ.2 _
  simp [nsq]
  linarith

/-- Compactness of the repaired stability cone `K = {X ∈ H(d)₁ : λ₂(X) ≤ 0}` (repaired Theorem 2, p. 3). -/
public theorem isCompact_stabilityCone (d : ℕ) : IsCompact (StabilityCone d) := by
  have hsub : StabilityCone d ⊆ Set.pi Set.univ fun _ : Fin d =>
      Set.pi Set.univ fun _ : Fin d => Metric.closedBall (0 : ℂ) 1 := by
    intro X hX i _ j _
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnsq_le : nsq (X i j) ≤ 1 := by
      have h1 : nsq (X i j) ≤ ∑ j' : Fin d, nsq (X i j') :=
        Finset.single_le_sum (f := fun j' => nsq (X i j'))
          (fun j' _ => nsq_nonneg' (X i j')) (Finset.mem_univ j)
      have h2 : ∑ j' : Fin d, nsq (X i j') ≤ frobNormSq X :=
        Finset.single_le_sum (f := fun i' => ∑ j' : Fin d, nsq (X i' j'))
          (fun i' _ => Finset.sum_nonneg fun j' _ => nsq_nonneg' (X i' j')) (Finset.mem_univ i)
      linarith [hX.2.2]
    have hnorm_sq : ‖X i j‖ ^ 2 ≤ 1 := by
      rw [← Complex.normSq_eq_norm_sq, ← nsq_eq_normSq]; exact hnsq_le
    nlinarith [norm_nonneg (X i j)]
  have hbox_compact : IsCompact (Set.pi Set.univ fun _ : Fin d =>
      Set.pi Set.univ fun _ : Fin d => Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 1
  refine hbox_compact.of_isClosed_subset ?_ hsub
  have hcont_cconj : Continuous cconj := by
    have : cconj = starRingEnd ℂ := funext cconj_eq_star
    rw [this]; exact Complex.continuous_conj
  have hcont_nsq : Continuous nsq := by
    have : nsq = fun z => z.re ^ 2 + z.im ^ 2 := rfl
    rw [this]; fun_prop
  have hclosed_herm : IsClosed {X : Matrix (Fin d) (Fin d) ℂ | IsHermitian X} := by
    have heq : {X : Matrix (Fin d) (Fin d) ℂ | IsHermitian X} =
        ⋂ i : Fin d, ⋂ j : Fin d, {X | X j i = cconj (X i j)} := by
      ext X; simp [IsHermitian]
    rw [heq]
    refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq ?_ ?_
    · exact (continuous_apply i).comp (continuous_apply j)
    · exact hcont_cconj.comp ((continuous_apply j).comp (continuous_apply i))
  have hclosed_norm : IsClosed {X : Matrix (Fin d) (Fin d) ℂ | frobNormSq X = 1} := by
    refine isClosed_eq ?_ continuous_const
    unfold frobNormSq
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    exact hcont_nsq.comp ((continuous_apply j).comp (continuous_apply i))
  have hclosed_eig : IsClosed {X : Matrix (Fin d) (Fin d) ℂ | AtMostOnePosEig X} := by
    have heq : {X : Matrix (Fin d) (Fin d) ℂ | AtMostOnePosEig X} =
        ⋂ (u₁ : Fin d → ℂ), ⋂ (u₂ : Fin d → ℂ),
        ⋂ (_ : IsUnitVector u₁), ⋂ (_ : IsUnitVector u₂), ⋂ (_ : vdot u₁ u₂ = 0),
          {X | ∃ p : ℂ × ℂ, p ∈ {q : ℂ × ℂ | nsq q.1 + nsq q.2 = 1} ∧
            qform X (fun i => p.1 * u₁ i + p.2 * u₂ i) ≤ 0} := by
      ext X
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, AtMostOnePosEig, Prod.exists]
    rw [heq]
    refine isClosed_iInter fun u₁ => isClosed_iInter fun u₂ =>
      isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
    set S3 : Set (ℂ × ℂ) := {q : ℂ × ℂ | nsq q.1 + nsq q.2 = 1}
    have hS3_compact : IsCompact S3 := by
      have hS3_sub : S3 ⊆ Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1 := by
        intro q hq
        have hq_eq : nsq q.1 + nsq q.2 = 1 := hq
        have h1 : 0 ≤ nsq q.1 := nsq_nonneg' q.1
        have h2 : 0 ≤ nsq q.2 := nsq_nonneg' q.2
        refine ⟨?_, ?_⟩
        · rw [Metric.mem_closedBall, dist_zero_right]
          have : ‖q.1‖ ^ 2 ≤ 1 := by rw [← Complex.normSq_eq_norm_sq, ← nsq_eq_normSq]; linarith
          nlinarith [norm_nonneg q.1]
        · rw [Metric.mem_closedBall, dist_zero_right]
          have : ‖q.2‖ ^ 2 ≤ 1 := by rw [← Complex.normSq_eq_norm_sq, ← nsq_eq_normSq]; linarith
          nlinarith [norm_nonneg q.2]
      refine ((isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) 1)).of_isClosed_subset ?_ hS3_sub
      exact isClosed_eq ((hcont_nsq.comp continuous_fst).add (hcont_nsq.comp continuous_snd)) continuous_const
    have : CompactSpace S3 := isCompact_iff_compactSpace.mp hS3_compact
    let g : Matrix (Fin d) (Fin d) ℂ × S3 → Matrix (Fin d) (Fin d) ℂ := Prod.fst
    have hg_closed : IsClosedMap g := isClosedMap_fst_of_compactSpace
    let evalF : Matrix (Fin d) (Fin d) ℂ × S3 → ℝ :=
      fun p => qform p.1 (fun i => p.2.1.1 * u₁ i + p.2.1.2 * u₂ i)
    have hcont_F : Continuous evalF := by
      unfold evalF qform
      refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
      refine Complex.continuous_re.comp ?_
      have hp2 : Continuous (fun p : Matrix (Fin d) (Fin d) ℂ × S3 => (p.2 : ℂ × ℂ)) :=
        continuous_subtype_val.comp continuous_snd
      have hcoord : ∀ k : Fin d, Continuous (fun p : Matrix (Fin d) (Fin d) ℂ × S3 =>
          p.2.1.1 * u₁ k + p.2.1.2 * u₂ k) := fun k =>
        ((continuous_fst.comp hp2).mul continuous_const).add
          ((continuous_snd.comp hp2).mul continuous_const)
      have hentry : Continuous (fun p : Matrix (Fin d) (Fin d) ℂ × S3 => p.1 i j) := by
        fun_prop
      exact ((hcont_cconj.comp (hcoord i)).mul hentry).mul (hcoord j)
    let F : Set (Matrix (Fin d) (Fin d) ℂ × S3) := {p | evalF p ≤ 0}
    have hF_closed : IsClosed F := isClosed_le hcont_F continuous_const
    have himg : g '' F = {X | ∃ p : ℂ × ℂ, p ∈ S3 ∧ qform X (fun i => p.1 * u₁ i + p.2 * u₂ i) ≤ 0} := by
      ext X
      simp only [Set.mem_image, F, evalF, g, Set.mem_ofPred_eq, Prod.exists, Subtype.exists]
      constructor
      · rintro ⟨Y, a, b, hab, hle, rfl⟩; exact ⟨a, b, hab, hle⟩
      · rintro ⟨a, b, hab, hle⟩; exact ⟨X, a, b, hab, hle, rfl⟩
    rw [← himg]
    exact hg_closed F hF_closed
  exact hclosed_herm.inter (hclosed_eig.inter hclosed_norm)

/-- **Repaired Theorem 2 (Stability, p. 3)**:
If a measurement scheme `Q` has no nonzero kernel element in the stability cone `K = {X ∈ H(d)₁ : λ₂(X) ≤ 0}`,
then `c_Q := min_{X ∈ K} ‖M_Q(X)‖₂ > 0` exists, and every scheme `Q'` with
`∀ X ∈ K, ‖M_Q(X) - M_{Q'}(X)‖₂ < c_Q` determines every pure state among all states. -/
public theorem theorem2_stability {d l m : ℕ} (hd : 1 ≤ d)
    (Q : MeasurementScheme d l m)
    (hker : ∀ X ∈ StabilityCone d, statNorm (Q.stat X) ≠ 0) :
    ∃ cQ : ℝ, 0 < cQ ∧
      (∀ X ∈ StabilityCone d, cQ ≤ statNorm (Q.stat X)) ∧
      (∀ Q' : MeasurementScheme d l m,
        (∀ X ∈ StabilityCone d, statNorm (fun i j => Q.stat X i j - Q'.stat X i j) < cQ) →
        DeterminesPureStates Q') := by
  have hK_nonempty : (StabilityCone d).Nonempty := by
    set X₀ : Matrix (Fin d) (Fin d) ℂ := fun i j => if i = ⟨0, hd⟩ ∧ j = ⟨0, hd⟩ then 1 else 0
    refine ⟨X₀, ?_, ?_, ?_⟩
    · intro i j
      by_cases hi : i = ⟨0, hd⟩ <;> by_cases hj : j = ⟨0, hd⟩ <;> simp [X₀, hi, hj]
    · have hX0_eq : X₀ = pureState (stdBasis ⟨0, hd⟩) - 0 := by
        ext i j
        by_cases hi : i = ⟨0, hd⟩ <;> by_cases hj : j = ⟨0, hd⟩ <;>
          simp [X₀, pureState, stdBasis, hi, hj]
      rw [hX0_eq]
      exact pure_minus_psd_atMostOnePosEig (stdBasis ⟨0, hd⟩) 0
        ⟨fun _ _ => by simp, fun _ => by simp [qform]⟩
    · unfold frobNormSq
      rw [Finset.sum_eq_single (⟨0, hd⟩ : Fin d)]
      · rw [Finset.sum_eq_single (⟨0, hd⟩ : Fin d)]
        · simp [X₀, nsq]
        · intro j _ hj; simp [X₀, hj, nsq]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro i _ hi
        refine Finset.sum_eq_zero fun j _ => by simp [X₀, hi, nsq]
      · intro h; exact (h (Finset.mem_univ _)).elim
  have hcont_stat : Continuous (fun X : Matrix (Fin d) (Fin d) ℂ => statNorm (Q.stat X)) := by
    unfold statNorm MeasurementScheme.stat inner
    refine Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_)
    refine (continuous_pow 2).comp (Complex.continuous_re.comp ?_)
    refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => ?_
    have hentry : Continuous (fun X : Matrix (Fin d) (Fin d) ℂ => X a b) :=
      (continuous_apply b).comp (continuous_apply a)
    exact hentry.mul continuous_const
  rcases (isCompact_stabilityCone d).exists_isMinOn hK_nonempty hcont_stat.continuousOn with
    ⟨Xmin, hXmin_mem, hXmin_min⟩
  set cQ : ℝ := statNorm (Q.stat Xmin)
  have hcQ_pos : 0 < cQ := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm (hker Xmin hXmin_mem))
  refine ⟨cQ, hcQ_pos, fun X hX => hXmin_min hX, ?_⟩
  intro Q' hclose ψ ρ _ hρ hstat_eq
  by_contra hne
  set Δ : Matrix (Fin d) (Fin d) ℂ := pureState ψ - ρ
  have hΔ_ne : Δ ≠ 0 := fun h => hne (sub_eq_zero.mp h).symm
  have hfn_pos : 0 < frobNorm Δ := frobNorm_pos_of_ne_zero hΔ_ne
  set X : Matrix (Fin d) (Fin d) ℂ := Complex.ofReal (1 / frobNorm Δ) • Δ
  have hX_mem : X ∈ StabilityCone d := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      simp only [X, Matrix.smul_apply, smul_eq_mul]
      have hΔh : IsHermitian Δ := IsHermitian.sub' (pureState_hermitian ψ) hρ.1.1
      rw [cconj_mul', cconj_ofReal, hΔh i j]
    · intro u₁ u₂ hu1 hu2 hu12
      rcases pure_minus_psd_atMostOnePosEig ψ ρ hρ.1 u₁ u₂ hu1 hu2 hu12 with ⟨a, b, hab, hle⟩
      refine ⟨a, b, hab, ?_⟩
      rw [qform_real_smul_mat]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
    · rw [frobNormSq_real_smul]
      have hsq : frobNorm Δ ^ 2 = frobNormSq Δ := Real.sq_sqrt (frobNormSq_nonneg Δ)
      have hne0 : frobNorm Δ ≠ 0 := ne_of_gt hfn_pos
      field_simp [hne0]
      exact hsq.symm
  have hQ'_zero : ∀ i j, Q'.stat X i j = 0 := by
    intro i j
    rw [stat_real_smul]
    have hΔstat : Q'.stat Δ i j = 0 := by
      rw [MeasurementScheme.stat_sub, hstat_eq i j, sub_self]
    rw [hΔstat, mul_zero]
  have hdiff_eq : (fun i j => Q.stat X i j - Q'.stat X i j) = Q.stat X := by
    funext i j; rw [hQ'_zero i j, sub_zero]
  have hlt := hclose X hX_mem
  rw [hdiff_eq] at hlt
  have hge : cQ ≤ statNorm (Q.stat X) := hXmin_min hX_mem
  linarith

/-- **Theorems 3 & 4 (Stable Recovery I & II, p. 4 & p. 6, Eqs. (3)–(5))**:
Let `cQ > 0` satisfy `cQ ≤ ‖M_Q(X)‖₂` for all `X ∈ K = StabilityCone d`.
For any pure state `σ = |ψ⟩⟨ψ|`, any noisy data `y` with `‖M_Q(σ) - y‖₂ ≤ ε`, and ANY
positive semidefinite matrix `Y ≥ 0` satisfying `‖M_Q(Y) - y‖₂ ≤ ε` (which holds both for
any feasible/optimal solution of Eq. (3) and for any least-squares minimizer of Eq. (4) since
`‖M_Q(Y*) - y‖₂ ≤ ‖M_Q(σ) - y‖₂ ≤ ε`), we have `‖Y - σ‖_F ≤ (2 / cQ) * ε`. -/
public theorem theorems3_4_stable_recovery {d l m : ℕ}
    (Q : MeasurementScheme d l m) {cQ ε : ℝ} (hcQ : 0 < cQ)
    (hbound : ∀ X ∈ StabilityCone d, cQ ≤ statNorm (Q.stat X))
    (ψ : Fin d → ℂ) (Y : Matrix (Fin d) (Fin d) ℂ) (hY : IsPosSemidef Y)
    (y : Fin l → Fin m → ℝ)
    (hnoise : statNorm (fun i j => Q.stat (pureState ψ) i j - y i j) ≤ ε)
    (hYfit : statNorm (fun i j => Q.stat Y i j - y i j) ≤ ε) :
    frobNorm (Y - pureState ψ) ≤ (2 / cQ) * ε := by
  set Δ : Matrix (Fin d) (Fin d) ℂ := pureState ψ - Y
  have hfn_symm : frobNorm (Y - pureState ψ) = frobNorm Δ := by
    unfold frobNorm frobNormSq
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hneg : (Y - pureState ψ) i j = -Δ i j := by simp [Δ]
    rw [hneg, nsq_neg']
  rw [hfn_symm]
  have hε_nonneg : 0 ≤ ε := le_trans (Real.sqrt_nonneg _) hnoise
  by_cases hΔ : Δ = 0
  · rw [hΔ]
    have h0 : frobNorm (0 : Matrix (Fin d) (Fin d) ℂ) = 0 := by
      simp [frobNorm, frobNormSq, nsq]
    rw [h0]
    positivity
  · have hfn_pos : 0 < frobNorm Δ := frobNorm_pos_of_ne_zero hΔ
    set X : Matrix (Fin d) (Fin d) ℂ := Complex.ofReal (1 / frobNorm Δ) • Δ
    have hX_mem : X ∈ StabilityCone d := by
      refine ⟨?_, ?_, ?_⟩
      · intro i j
        simp only [X, Matrix.smul_apply, smul_eq_mul]
        have hΔh : IsHermitian Δ := IsHermitian.sub' (pureState_hermitian ψ) hY.1
        rw [cconj_mul', cconj_ofReal, hΔh i j]
      · intro u₁ u₂ hu1 hu2 hu12
        rcases pure_minus_psd_atMostOnePosEig ψ Y hY u₁ u₂ hu1 hu2 hu12 with ⟨a, b, hab, hle⟩
        refine ⟨a, b, hab, ?_⟩
        rw [qform_real_smul_mat]
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
      · rw [frobNormSq_real_smul]
        have hsq : frobNorm Δ ^ 2 = frobNormSq Δ := Real.sq_sqrt (frobNormSq_nonneg Δ)
        have hne0 : frobNorm Δ ≠ 0 := ne_of_gt hfn_pos
        field_simp [hne0]
        exact hsq.symm
    have hstat_X : statNorm (Q.stat X) = (1 / frobNorm Δ) * statNorm (Q.stat Δ) := by
      have hfun : Q.stat X = fun i j => (1 / frobNorm Δ) * Q.stat Δ i j := by
        funext i j; exact stat_real_smul Q (1 / frobNorm Δ) Δ i j
      rw [hfun]
      exact statNorm_smul (1 / frobNorm Δ) (by positivity) (Q.stat Δ)
    have htri : statNorm (Q.stat Δ) ≤ 2 * ε := by
      have hdecomp : Q.stat Δ = fun i j =>
          (Q.stat (pureState ψ) i j - y i j) + (y i j - Q.stat Y i j) := by
        funext i j
        rw [MeasurementScheme.stat_sub]; ring
      rw [hdecomp]
      have hle := statNorm_add_le (fun i j => Q.stat (pureState ψ) i j - y i j)
        (fun i j => y i j - Q.stat Y i j)
      rw [statNorm_sub_comm y (Q.stat Y)] at hle
      linarith
    have hcQ_le : cQ ≤ (1 / frobNorm Δ) * statNorm (Q.stat Δ) := by
      rw [← hstat_X]; exact hbound X hX_mem
    have hmul : cQ * frobNorm Δ ≤ statNorm (Q.stat Δ) := by
      have h1 := mul_le_mul_of_nonneg_right hcQ_le (le_of_lt hfn_pos)
      have hne0 : frobNorm Δ ≠ 0 := ne_of_gt hfn_pos
      have h2 : (1 / frobNorm Δ) * statNorm (Q.stat Δ) * frobNorm Δ = statNorm (Q.stat Δ) := by
        field_simp [hne0]
      linarith
    have hfinal : cQ * frobNorm Δ ≤ 2 * ε := le_trans hmul htri
    rw [div_mul_eq_mul_div, le_div_iff₀ hcQ]
    linarith

/-! ## Source Erratum (`e001`): Proof of Theorem 2 (p. 3) Preimage Inclusion Failure -/

/-- **Erratum `e001` (PDF p. 3, Proof of Theorem 2)**:
The proof defines `K := {X ∈ H(d) : λ₂(X) ≤ 0, ‖X‖ = 1}`, `φ(X) := (λ₁(X), -λ₂(X), …, -λ_d(X))`,
and `L := [0, +∞)^d`, and asserts `K = φ⁻¹(L) ∩ H(d)₁`.
For every `d ≥ 2`, the negative-definite unit-Frobenius-norm matrix `X = -(1 / √d) I_d` lies in
`K` (`λ₂(X) = -1 / √d < 0`), yet its largest eigenvalue satisfies `λ₁(X) = -1 / √d < 0 ∉ [0, +∞)`,
so `X ∉ φ⁻¹(L)`. Thus `φ⁻¹(L) ∩ H(d)₁ ⊊ K`. -/
public theorem erratum_thm2_phi_preimage_strict_subset {d : ℕ} (hd : 2 ≤ d) :
    ∃ (X : Matrix (Fin d) (Fin d) ℂ) (hX : X.IsHermitian),
      X ∈ StabilityCone d ∧
      hX.eigenvalues₀ ⟨1, by simp; omega⟩ < 0 ∧
      hX.eigenvalues₀ ⟨0, by simp; omega⟩ < 0 := by
  set c : ℝ := -(1 / Real.sqrt (d : ℝ))
  set X : Matrix (Fin d) (Fin d) ℂ := Complex.ofReal c • (1 : Matrix (Fin d) (Fin d) ℂ)
  have hc_neg : c < 0 := by
    dsimp [c]
    have : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have : 0 < 1 / Real.sqrt (d : ℝ) := by positivity
    linarith
  have hX_herm : IsHermitian X := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp only [X, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, cconj_ofReal]
    · simp only [X, Matrix.smul_apply, Matrix.one_apply_ne hij,
        Matrix.one_apply_ne (Ne.symm hij), smul_eq_mul, mul_zero, cconj_zero']
  have hX_mh : X.IsHermitian := (isHermitian_iff_mathlib X).mp hX_herm
  have hX_norm : frobNormSq X = 1 := by
    unfold frobNormSq
    have hdiag : ∀ i : Fin d, ∑ j : Fin d, nsq (X i j) = 1 / (d : ℝ) := by
      intro i
      rw [Finset.sum_eq_single i]
      · simp only [X, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, nsq,
          Complex.ofReal_re, Complex.ofReal_im, zero_pow (by norm_num : 2 ≠ 0), add_zero]
        dsimp [c]
        have hd0 : (0 : ℝ) ≤ (d : ℝ) := by positivity
        rw [neg_sq, div_pow, one_pow, Real.sq_sqrt hd0]
      · intro j _ hji
        simp [X, Matrix.one_apply_ne (Ne.symm hji), nsq]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    simp only [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hd0 : (d : ℝ) ≠ 0 := by positivity
    field_simp [hd0]
  set e : Fin (Fintype.card (Fin d)) ≃ Fin d := Fintype.equivOfCardEq (Fintype.card_fin _)
  have heig_all : ∀ k : Fin (Fintype.card (Fin d)), hX_mh.eigenvalues₀ k = c := by
    intro k
    set i : Fin d := e k
    have h1 : hX_mh.eigenvalues i = hX_mh.eigenvalues₀ k := by
      simp [Matrix.IsHermitian.eigenvalues, i, e]
    rw [← h1, hX_mh.eigenvalues_eq i]
    have hmv : X.mulVec ⇑(hX_mh.eigenvectorBasis i) =
        Complex.ofReal c • ⇑(hX_mh.eigenvectorBasis i) := by
      simp [X, Matrix.smul_mulVec]
    rw [hmv, dotProduct_smul, smul_eq_mul]
    have hunit : star ⇑(hX_mh.eigenvectorBasis i) ⬝ᵥ ⇑(hX_mh.eigenvectorBasis i) = 1 := by
      rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
        orthonormal_iff_ite.mp hX_mh.eigenvectorBasis.orthonormal]
      simp
    rw [hunit, mul_one]
    simp
  have hlam0 : hX_mh.eigenvalues₀ ⟨0, by simp; omega⟩ < 0 := by rw [heig_all]; exact hc_neg
  have hlam1 : hX_mh.eigenvalues₀ ⟨1, by simp; omega⟩ < 0 := by rw [heig_all]; exact hc_neg
  have hAt : AtMostOnePosEig X :=
    (atMostOnePosEig_iff_second_eigenvalue_nonpos hd X hX_mh).mpr (le_of_lt hlam1)
  exact ⟨X, hX_mh, ⟨hX_herm, hAt, hX_norm⟩, hlam1, hlam0⟩

end QatlibQuantumMeasurement.Papers.FiveBases16
