module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Iterative Maximum-Likelihood Reconstruction in Quantum Homodyne Tomography

Formalization of A. I. Lvovsky,
*Iterative maximum-likelihood reconstruction in quantum homodyne tomography*,
arXiv:quant-ph/0311097v1 (2003), J. Opt. B: Quantum Semiclass. Opt. **6**, S556 (2004).

## Contents
1. **Unbinned Iterative Maximum-Likelihood Reconstruction (`c001`, Eqs. (1)–(10))**:
   - Equivalence of the binned multinomial likelihood `∏ pr_j^{f_j}` (Eq. (1)) with the unbinned
     continuous-data log-likelihood `∑_{i=1}^N ln Tr[ρ Π_i]` (Eq. (9)) when each bin has count `0`
     or `1`;
   - Exact properties of the iteration operator `R(ρ) = ∑_i (f_i / p_i) Π_i` (Eqs. (2), (10)):
     Hermiticity, positive semidefiniteness, and the trace identity `Re(Tr[R(ρ) ρ]) = ∑_i f_i`;
   - Positivity and unit-trace preservation of the symmetrized update `ρ' = R ρ R / Tr[R ρ R]`
     (Eq. (5)), fixed-point implication `R ρ = ρ → R ρ R = ρ` (Eqs. (3)–(4)), universal
     ascent-direction theorem `Re(Tr[R(ρ) ρ']) ≥ Re(Tr[R(ρ) ρ])` via Cauchy–Schwarz, and the
     rigorous KKT global-optimality theorem (`R(ρ₀) ≤ I ∧ Re(Tr[R(ρ₀) ρ₀]) = 1` implies global
     maximum of `ln L(ρ)` over all density matrices, repairing the faulty `f_j ∝ p_j` /
     `R(ρ₀) ∝ I` claim on p. 2);
   - Exact Gaussian orthonormality of the repaired Eq. (8) Fock–quadrature wavefunctions
     `ψ_m(x) = (2/π)^{1/4} (H_m(√2 x) / √(2^m m!)) exp(-x²)` for `m = 0, 1, 2`.
2. **Detector Inefficiency via Generalized Bernoulli POVM (`c002`, Eqs. (11)–(13))**:
   - Exact generalized Bernoulli channel `⟨m|ρ|n⟩ = ∑_k B_{m+k, m}(η) B_{n+k, n}(η) ⟨m+k|ρ₀|n+k⟩`
     with `B_{n+k, n}(η) = √(C(n+k, n) η^n (1 - η)^k)` (Eq. (11)), Kraus representation
     `ρ = ∑_k A_k ρ₀ A_k†` (complete positivity), exact binomial trace preservation
     `Tr[ρ] = Tr[ρ₀]`, exact Hilbert–Schmidt duality `Tr[Π ρ] = Tr[ρ₀ E]` giving the loss-corrected
     POVM element `E` (Eqs. (12)–(13)), positivity `E ≥ 0`, and completeness `∑_k A_k† I A_k = I`.
3. **Confirmed Source Errata Witnesses (`e001`–`e002`, strictly separated)**:
   - `e001` (PDF p. 2, prose between Eqs. (2) and (3)): refutes the claim that at the ML optimum
     `ρ₀`, `f_j ∝ p_j` and `R(ρ₀) ∝ I`, using a single-qubit Z/X POVM with boundary data
     `f_0 = f_+ = 1/2, f_1 = f_- = 0`;
   - `e002` (PDF p. 3, Eq. (8)): refutes the printed Hermite–Gauss overlap formula
     `(2/π)^{1/4} (H_n(x) / √(n!)) exp(-q²)` (index/variable mismatch and missing `√2` / `2^n`),
     proving non-orthogonality (`-1/√2 ≠ 0`) and non-normalization (`3/2 ≠ 1`) at `n = 2`.
-/

namespace QatlibQuantumMeasurement.Papers.LvovskyMLE03

open scoped Matrix BigOperators ComplexOrder
open MeasureTheory

/-! ### Private Gaussian-moment helper for `exp(-2 x²)` -/

private theorem gauss2_integrable_pow' (k : ℕ) :
    Integrable (fun x : ℝ => x ^ k * Real.exp (-(2 * x ^ 2))) volume := by
  have h1 : Integrable (fun x : ℝ => Real.exp (-(x ^ 2))) volume := by
    simpa [neg_mul] using integrable_exp_neg_mul_sq (show (0 : ℝ) < (1 : ℝ) by norm_num)
  refine (h1.const_mul (1 + (k : ℝ) ^ k)).mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
  have hsplit : Real.exp (-(2 * x ^ 2)) = Real.exp (-(x ^ 2)) * Real.exp (-(x ^ 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hsplit, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (Real.exp_pos _))
  have hexp_ge : |x| ^ k ≤ (1 + (k : ℝ) ^ k) * Real.exp (x ^ 2) := by
    by_cases hx : |x| ≤ 1
    · have hpow : |x| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg x) hx
      have he : (1 : ℝ) ≤ Real.exp (x ^ 2) := Real.one_le_exp (sq_nonneg x)
      have hkk : (0 : ℝ) ≤ (k : ℝ) ^ k := pow_nonneg (Nat.cast_nonneg k) k
      nlinarith
    · push Not at hx
      by_cases hk : k = 0
      · subst hk; simp; linarith [Real.one_le_exp (sq_nonneg x)]
      · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
        have hstep : x ^ 2 / (k : ℝ) ≤ Real.exp (x ^ 2 / (k : ℝ)) := by
          linarith [Real.add_one_le_exp (x ^ 2 / (k : ℝ))]
        have hpow_le : (x ^ 2 / (k : ℝ)) ^ k ≤ (Real.exp (x ^ 2 / (k : ℝ))) ^ k :=
          pow_le_pow_left₀ (by positivity) hstep k
        rw [div_pow, ← Real.exp_nat_mul, mul_div_cancel₀ _ (ne_of_gt hk_pos),
          div_le_iff₀ (pow_pos hk_pos k)] at hpow_le
        have hx2k : |x| ^ k ≤ (x ^ 2) ^ k := by
          rw [← sq_abs]
          refine pow_le_pow_left₀ (abs_nonneg x) ?_ k
          nlinarith
        have he_pos : 0 ≤ Real.exp (x ^ 2) := le_of_lt (Real.exp_pos _)
        nlinarith
  have hcancel : Real.exp (x ^ 2) * Real.exp (-(x ^ 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hmul := mul_le_mul_of_nonneg_right hexp_ge (le_of_lt (Real.exp_pos (-(x ^ 2))))
  rw [mul_assoc, hcancel, mul_one] at hmul
  exact hmul

private theorem gauss2_moments :
    (∫ x : ℝ, Real.exp (-(2 * x ^ 2))) = Real.sqrt (Real.pi / 2) ∧
    (∫ x : ℝ, x * Real.exp (-(2 * x ^ 2))) = 0 ∧
    (∫ x : ℝ, x ^ 2 * Real.exp (-(2 * x ^ 2))) = Real.sqrt (Real.pi / 2) / 4 ∧
    (∫ x : ℝ, x ^ 3 * Real.exp (-(2 * x ^ 2))) = 0 ∧
    (∫ x : ℝ, x ^ 4 * Real.exp (-(2 * x ^ 2))) = 3 * Real.sqrt (Real.pi / 2) / 16 := by
  have hint : ∀ k : ℕ, Integrable (fun x : ℝ => x ^ k * Real.exp (-(2 * x ^ 2))) volume :=
    gauss2_integrable_pow'
  have hint0 : Integrable (fun x : ℝ => Real.exp (-(2 * x ^ 2))) volume := by
    simpa [pow_zero, one_mul] using hint 0
  have hI0 : (∫ x : ℝ, Real.exp (-(2 * x ^ 2))) = Real.sqrt (Real.pi / 2) := by
    simpa [neg_mul] using integral_gaussian (2 : ℝ)
  have hexp_deriv : ∀ x : ℝ,
      HasDerivAt (fun t : ℝ => Real.exp (-(2 * t ^ 2))) (-(4 * x) * Real.exp (-(2 * x ^ 2))) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => -(2 * t ^ 2)) (-(4 * x)) x := by
      have hp := ((hasDerivAt_pow 2 x).const_mul (2 : ℝ)).neg
      convert hp using 1; ring
    simpa [mul_comm] using h1.exp
  have hI1 : (∫ x : ℝ, x * Real.exp (-(2 * x ^ 2))) = 0 := by
    have h0 := integral_eq_zero_of_hasDerivAt_of_integrable hexp_deriv
      (by
        have h := (hint 1).const_mul (-4 : ℝ)
        convert h using 1; ext x; ring)
      hint0
    have heq : (fun x : ℝ => -(4 * x) * Real.exp (-(2 * x ^ 2))) =
        fun x => (-4 : ℝ) * (x * Real.exp (-(2 * x ^ 2))) := by ext x; ring
    rw [heq, integral_const_mul] at h0
    linarith
  have hint1' : Integrable (fun x : ℝ => x * Real.exp (-(2 * x ^ 2))) volume := by
    simpa [pow_one] using hint 1
  have hI2 : (∫ x : ℝ, x ^ 2 * Real.exp (-(2 * x ^ 2))) = Real.sqrt (Real.pi / 2) / 4 := by
    have hd : ∀ x : ℝ, HasDerivAt (fun t : ℝ => t * Real.exp (-(2 * t ^ 2)))
        (Real.exp (-(2 * x ^ 2)) - 4 * (x ^ 2 * Real.exp (-(2 * x ^ 2)))) x := by
      intro x
      have hm := (hasDerivAt_id' x).mul (hexp_deriv x)
      convert hm using 1; ring
    have h0 := integral_eq_zero_of_hasDerivAt_of_integrable hd
      (hint0.sub ((hint 2).const_mul 4)) hint1'
    rw [integral_sub hint0 ((hint 2).const_mul 4), integral_const_mul, hI0] at h0
    linarith
  have hI3 : (∫ x : ℝ, x ^ 3 * Real.exp (-(2 * x ^ 2))) = 0 := by
    have hd : ∀ x : ℝ, HasDerivAt (fun t : ℝ => t ^ 2 * Real.exp (-(2 * t ^ 2)))
        (2 * (x * Real.exp (-(2 * x ^ 2))) - 4 * (x ^ 3 * Real.exp (-(2 * x ^ 2)))) x := by
      intro x
      have hm := (hasDerivAt_pow 2 x).mul (hexp_deriv x)
      convert hm using 1; ring
    have h0 := integral_eq_zero_of_hasDerivAt_of_integrable hd
      ((hint1'.const_mul 2).sub ((hint 3).const_mul 4)) (hint 2)
    rw [integral_sub (hint1'.const_mul 2) ((hint 3).const_mul 4), integral_const_mul,
      integral_const_mul, hI1] at h0
    linarith
  have hI4 : (∫ x : ℝ, x ^ 4 * Real.exp (-(2 * x ^ 2))) = 3 * Real.sqrt (Real.pi / 2) / 16 := by
    have hd : ∀ x : ℝ, HasDerivAt (fun t : ℝ => t ^ 3 * Real.exp (-(2 * t ^ 2)))
        (3 * (x ^ 2 * Real.exp (-(2 * x ^ 2))) - 4 * (x ^ 4 * Real.exp (-(2 * x ^ 2)))) x := by
      intro x
      have hm := (hasDerivAt_pow 3 x).mul (hexp_deriv x)
      convert hm using 1; ring
    have h0 := integral_eq_zero_of_hasDerivAt_of_integrable hd
      (((hint 2).const_mul 3).sub ((hint 4).const_mul 4)) (hint 3)
    rw [integral_sub ((hint 2).const_mul 3) ((hint 4).const_mul 4), integral_const_mul,
      integral_const_mul, hI2] at h0
    linarith
  exact ⟨hI0, hI1, hI2, hI3, hI4⟩

/-! ### Section 1: Iteration Operator, Unbinned Likelihood, Positivity, Ascent & KKT Optimality (`c001`) -/

/-- Exact trace of a product of two complex positive semidefinite matrices has nonnegative real
part. -/
public theorem posSemidef_re_trace_mul_nonneg {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  have hA_spec := hA.isHermitian
  let U : Matrix (Fin d) (Fin d) ℂ := hA_spec.eigenvectorUnitary
  let ev : Fin d → ℝ := hA_spec.eigenvalues
  have hev_nn : ∀ i, 0 ≤ ev i := hA.eigenvalues_nonneg
  have hA_eq : A = U * Matrix.diagonal (RCLike.ofReal ∘ ev) * Uᴴ := by
    simpa [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hA_spec.spectral_theorem
  have hcyc : (A * B).trace = (Matrix.diagonal (RCLike.ofReal ∘ ev) * (Uᴴ * B * U)).trace := by
    rw [hA_eq]
    calc
      (U * Matrix.diagonal (RCLike.ofReal ∘ ev) * Uᴴ * B).trace
          = (U * (Matrix.diagonal (RCLike.ofReal ∘ ev) * Uᴴ * B)).trace := by
              simp only [Matrix.mul_assoc]
      _ = (Matrix.diagonal (RCLike.ofReal ∘ ev) * Uᴴ * B * U).trace :=
            Matrix.trace_mul_comm _ _
      _ = (Matrix.diagonal (RCLike.ofReal ∘ ev) * (Uᴴ * B * U)).trace := by
            simp only [Matrix.mul_assoc]
  rw [hcyc]
  have hdiag_tr : (Matrix.diagonal (RCLike.ofReal ∘ ev) * (Uᴴ * B * U)).trace =
      ∑ i : Fin d, (ev i : ℂ) * (Uᴴ * B * U) i i := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal]
  rw [hdiag_tr, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  have hB_diag : 0 ≤ ((Uᴴ * B * U) i i).re := by
    let v : Fin d → ℂ := fun j => U j i
    have hv := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hB).2 v
    have hval : (Uᴴ * B * U) i i = star v ⬝ᵥ B *ᵥ v := by
      simp only [v, dotProduct, Matrix.mul_apply, Matrix.mulVec, Matrix.conjTranspose_apply,
        Pi.star_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    rw [hval]
    exact (Complex.le_def.mp hv).1
  have hre : ((ev i : ℂ) * (Uᴴ * B * U) i i).re = ev i * ((Uᴴ * B * U) i i).re := by
    simp [Complex.mul_re]
  rw [hre]
  exact mul_nonneg (hev_nn i) hB_diag

/-- For a complex positive semidefinite matrix `M` and any matrix `K`, `K * M * Kᴴ` is positive
semidefinite. -/
public theorem posSemidef_conj {d : ℕ} {M K : Matrix (Fin d) (Fin d) ℂ}
    (hM : M.PosSemidef) :
    (K * M * Kᴴ).PosSemidef := by
  simpa using hM.mul_mul_conjTranspose_same K

/-- The discrete-data / unbinned iteration operator `R(ρ) = ∑_i (f_i / Re(Tr[P_i ρ])) • P_i`
of Eqs. (2) and (10) in Lvovsky (2003). -/
public noncomputable def iterOp {d m : ℕ} (P : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (f : Fin m → ℝ) (ρ : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  ∑ i : Fin m, ((f i / (P i * ρ).trace.re : ℝ) : ℂ) • P i

/-- Eqs. (1) and (9) of Lvovsky (2003): when each measurement bin contains at most one event
(`f_i ∈ {0, 1}`), the logarithm of the binned likelihood `∏_i p_i^{f_i}` equals the unbinned
log-likelihood `∑_{i : f_i = 1} ln p_i`. -/
public theorem unbinned_logLik_eq_binned_unit_freq {m : ℕ} (p : Fin m → ℝ) (f : Fin m → ℕ)
    (hp : ∀ i, 0 < p i) (hf : ∀ i, f i = 0 ∨ f i = 1) :
    Real.log (∏ i : Fin m, (p i) ^ (f i)) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin m => f i = 1), Real.log (p i) := by
  rw [Real.log_prod (fun i _ => ne_of_gt (pow_pos (hp i) (f i)))]
  calc
    ∑ i : Fin m, Real.log ((p i) ^ (f i))
        = ∑ i : Fin m, if f i = 1 then Real.log (p i) else 0 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rcases hf i with h0 | h1
            · simp [h0]
            · simp [h1]
    _ = ∑ i ∈ Finset.univ.filter (fun i : Fin m => f i = 1), Real.log (p i) := by
          rw [Finset.sum_filter]

/-- Eqs. (2) and (10) of Lvovsky (2003): for positive semidefinite POVM elements `P_i`,
nonnegative frequencies `f_i`, and positive outcome probabilities `p_i = Re(Tr[P_i ρ]) > 0`,
the iteration operator `R(ρ)` is positive semidefinite (hence Hermitian) and satisfies the exact
trace identity `Re(Tr[R(ρ) ρ]) = ∑_i f_i`. -/
public theorem iterOp_posSemidef_and_trace {d m : ℕ}
    (P : Fin m → Matrix (Fin d) (Fin d) ℂ) (f : Fin m → ℝ) (ρ : Matrix (Fin d) (Fin d) ℂ)
    (hP : ∀ i, (P i).PosSemidef) (hf : ∀ i, 0 ≤ f i)
    (hp : ∀ i, 0 < (P i * ρ).trace.re) :
    (iterOp P f ρ).PosSemidef ∧
    (iterOp P f ρ * ρ).trace.re = ∑ i : Fin m, f i := by
  constructor
  · unfold iterOp
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        (hP i).isHermitian.eq]
    · intro x
      have hmul : (∑ i : Fin m, ((f i / (P i * ρ).trace.re : ℝ) : ℂ) • P i) *ᵥ x =
          ∑ i : Fin m, ((f i / (P i * ρ).trace.re : ℝ) : ℂ) • (P i *ᵥ x) := by
        ext r
        simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
      rw [hmul, dotProduct_sum]
      refine Finset.sum_nonneg fun i _ => ?_
      rw [dotProduct_smul, smul_eq_mul]
      have hcoeff : 0 ≤ f i / (P i * ρ).trace.re := div_nonneg (hf i) (le_of_lt (hp i))
      have hquad := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hP i)).2 x
      have hcast : (0 : ℂ) ≤ ((f i / (P i * ρ).trace.re : ℝ) : ℂ) := by
        rw [Complex.le_def]; exact ⟨hcoeff, rfl⟩
      exact mul_nonneg hcast hquad
  · unfold iterOp
    rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    exact div_mul_cancel₀ (f i) (ne_of_gt (hp i))

/-- Eqs. (3)–(5) of Lvovsky (2003):
(1) The symmetrized update `ρ' = (R ρ R) / Re(Tr[R ρ R])` preserves positive semidefiniteness and
    unit trace whenever `R` is Hermitian, `ρ ≥ 0`, and `Re(Tr[R ρ R]) > 0`;
(2) Any fixed point of Eq. (3) (`R ρ = ρ`) is automatically a fixed point of Eq. (4)
    (`R ρ R = ρ`);
(3) Universal ascent direction: whenever `R, ρ ≥ 0` with `Re(Tr[R ρ]) = 1` and `Z = Re(Tr[R ρ R]) > 0`,
    we have `1 ≤ Z` and `1 ≤ Re(Tr[R ρ'])` (Cauchy–Schwarz on the eigenbasis of `R`), so stepping
    toward `ρ'` never decreases the log-likelihood. -/
public theorem ml_update_positivity_fixedPoint_and_ascent {d : ℕ}
    {R ρ : Matrix (Fin d) (Fin d) ℂ}
    (hR : R.PosSemidef) (hρ : ρ.PosSemidef)
    (hTrρ : ρ.trace = 1) (hTrRρ : (R * ρ).trace.re = 1)
    (hZ : 0 < (R * ρ * R).trace.re) :
    let Z := (R * ρ * R).trace.re
    let ρ' := ((1 / Z : ℝ) : ℂ) • (R * ρ * R)
    ρ'.PosSemidef ∧
    ρ'.trace = 1 ∧
    (R * ρ = ρ → R * ρ * R = ρ) ∧
    1 ≤ Z ∧
    1 ≤ (R * ρ').trace.re := by
  intro Z ρ'
  have hR_herm : Rᴴ = R := hR.isHermitian.eq
  have hRρR_psd : (R * ρ * R).PosSemidef := by
    have h := posSemidef_conj (K := R) hρ
    rwa [hR_herm] at h
  have hRρR_tr_im : (R * ρ * R).trace.im = 0 := by
    have h := hRρR_psd.isHermitian
    have htr : (R * ρ * R).trace = star (R * ρ * R).trace := by
      rw [← Matrix.trace_conjTranspose, h.eq]
    simpa [Complex.star_def, Complex.conj_eq_iff_im] using htr.symm
  have hRρR_tr_eq : (R * ρ * R).trace = (Z : ℂ) := Complex.ext rfl (by simpa [Z] using hRρR_tr_im)
  have hρ'_psd : ρ'.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def,
        Complex.conj_ofReal, hRρR_psd.isHermitian.eq]
    · intro x
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      have hcast : (0 : ℂ) ≤ ((1 / Z : ℝ) : ℂ) := by
        rw [Complex.le_def]; exact ⟨div_nonneg zero_le_one (le_of_lt hZ), rfl⟩
      exact mul_nonneg hcast ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hRρR_psd).2 x)
  have hρ'_tr : ρ'.trace = 1 := by
    dsimp only [ρ']
    rw [Matrix.trace_smul, smul_eq_mul, hRρR_tr_eq, ← Complex.ofReal_mul, one_div_mul_cancel (ne_of_gt hZ),
      Complex.ofReal_one]
  have hfix : R * ρ = ρ → R * ρ * R = ρ := by
    intro hfp
    have hfp2 : ρ * R = ρ := by
      calc
        ρ * R = ρᴴ * Rᴴ := by rw [hρ.isHermitian.eq, hR_herm]
        _ = (R * ρ)ᴴ := (Matrix.conjTranspose_mul R ρ).symm
        _ = ρᴴ := by rw [hfp]
        _ = ρ := hρ.isHermitian.eq
    rw [hfp, hfp2]
  let U : Matrix (Fin d) (Fin d) ℂ := hR.isHermitian.eigenvectorUnitary
  let ev : Fin d → ℝ := hR.isHermitian.eigenvalues
  have hev_nn : ∀ i, 0 ≤ ev i := hR.eigenvalues_nonneg
  have hR_spec : R = U * Matrix.diagonal (RCLike.ofReal ∘ ev) * Uᴴ := by
    simpa [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hR.isHermitian.spectral_theorem
  let w : Fin d → ℝ := fun i => ((Uᴴ * ρ * U) i i).re
  have hw_nn : ∀ i, 0 ≤ w i := by
    intro i
    let v : Fin d → ℂ := fun j => U j i
    have hv := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hρ).2 v
    have hval : (Uᴴ * ρ * U) i i = star v ⬝ᵥ ρ *ᵥ v := by
      simp only [v, dotProduct, Matrix.mul_apply, Matrix.mulVec, Matrix.conjTranspose_apply,
        Pi.star_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    dsimp only [w]
    rw [hval]
    exact (Complex.le_def.mp hv).1
  have hw_sum : ∑ i : Fin d, w i = 1 := by
    have htr_u : (Uᴴ * ρ * U).trace = 1 := by
      have hU : U * Uᴴ = 1 := by
        simpa [U, Matrix.star_eq_conjTranspose] using
          Unitary.coe_mul_star_self hR.isHermitian.eigenvectorUnitary
      calc
        (Uᴴ * ρ * U).trace = (U * (Uᴴ * ρ)).trace := by
          rw [Matrix.trace_mul_comm]
        _ = ((U * Uᴴ) * ρ).trace := by simp only [Matrix.mul_assoc]
        _ = ρ.trace := by rw [hU, Matrix.one_mul]
        _ = 1 := hTrρ
    have hre := congrArg Complex.re htr_u
    simpa [w, Matrix.trace, Matrix.diag, Complex.re_sum] using hre
  have hpow_tr : ∀ k : ℕ, (R ^ k * ρ).trace.re = ∑ i : Fin d, ev i ^ k * w i := by
    intro k
    have hU : Uᴴ * U = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose] using
        Unitary.coe_star_mul_self hR.isHermitian.eigenvectorUnitary
    have hRk : R ^ k = U * Matrix.diagonal (fun i => ((ev i ^ k : ℝ) : ℂ)) * Uᴴ := by
      induction k with
      | zero =>
        have hU2 : U * Uᴴ = 1 := by
          simpa [U, Matrix.star_eq_conjTranspose] using
            Unitary.coe_mul_star_self hR.isHermitian.eigenvectorUnitary
        simp [Matrix.diagonal_one, hU2]
      | succ k ih =>
        rw [pow_succ, ih, hR_spec]
        calc
          U * Matrix.diagonal (fun i => ((ev i ^ k : ℝ) : ℂ)) * Uᴴ *
              (U * Matrix.diagonal (RCLike.ofReal ∘ ev) * Uᴴ)
            = U * Matrix.diagonal (fun i => ((ev i ^ k : ℝ) : ℂ)) * (Uᴴ * U) *
                Matrix.diagonal (RCLike.ofReal ∘ ev) * Uᴴ := by simp only [Matrix.mul_assoc]
          _ = U * (Matrix.diagonal (fun i => ((ev i ^ k : ℝ) : ℂ)) *
                Matrix.diagonal (RCLike.ofReal ∘ ev)) * Uᴴ := by
                rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = U * Matrix.diagonal (fun i => ((ev i ^ (k + 1) : ℝ) : ℂ)) * Uᴴ := by
                rw [Matrix.diagonal_mul_diagonal]
                congr 2; ext i; simp [pow_succ]
    have hcyc : (R ^ k * ρ).trace =
        (Matrix.diagonal (fun i => ((ev i ^ k : ℝ) : ℂ)) * (Uᴴ * ρ * U)).trace := by
      rw [hRk]
      calc
        (U * Matrix.diagonal (fun i => ((ev i ^ k : ℝ) : ℂ)) * Uᴴ * ρ).trace
          = (U * (Matrix.diagonal (fun i => ((ev i ^ k : ℝ) : ℂ)) * Uᴴ * ρ)).trace := by
              simp only [Matrix.mul_assoc]
        _ = (Matrix.diagonal (fun i => ((ev i ^ k : ℝ) : ℂ)) * Uᴴ * ρ * U).trace :=
              Matrix.trace_mul_comm _ _
        _ = (Matrix.diagonal (fun i => ((ev i ^ k : ℝ) : ℂ)) * (Uᴴ * ρ * U)).trace := by
              simp only [Matrix.mul_assoc]
    rw [hcyc]
    have hdiag : (Matrix.diagonal (fun i => ((ev i ^ k : ℝ) : ℂ)) * (Uᴴ * ρ * U)).trace =
        ∑ i : Fin d, ((ev i ^ k : ℝ) : ℂ) * (Uᴴ * ρ * U) i i := by
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal]
    rw [hdiag, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [w, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hsum1 : ∑ i : Fin d, ev i * w i = 1 := by
    have h := hpow_tr 1
    simp only [pow_one] at h
    linarith
  have hsum2 : ∑ i : Fin d, ev i ^ 2 * w i = Z := by
    have h := hpow_tr 2
    have hcyc2 : (R ^ 2 * ρ).trace = (R * ρ * R).trace := by
      rw [sq, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
    rw [hcyc2] at h
    exact h.symm
  have hsum3 : ∑ i : Fin d, ev i ^ 3 * w i = (R * (R * ρ * R)).trace.re := by
    have h := hpow_tr 3
    have hcyc3 : (R ^ 3 * ρ).trace = (R * (R * ρ * R)).trace := by
      calc
        (R ^ 3 * ρ).trace = (R * (R * (R * ρ))).trace := by
          simp only [pow_succ, pow_zero, Matrix.one_mul, Matrix.mul_assoc]
        _ = ((R * (R * ρ)) * R).trace := Matrix.trace_mul_comm _ _
        _ = (R * (R * ρ * R)).trace := by simp only [Matrix.mul_assoc]
    rw [hcyc3] at h
    exact h.symm
  have hZ_ge1 : 1 ≤ Z := by
    have hsq_nn : 0 ≤ ∑ i : Fin d, w i * (ev i - 1) ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hw_nn i) (sq_nonneg _)
    have hexp : ∑ i : Fin d, w i * (ev i - 1) ^ 2 =
        (∑ i : Fin d, ev i ^ 2 * w i) - 2 * (∑ i : Fin d, ev i * w i) + ∑ i : Fin d, w i := by
      have hterm : ∀ i : Fin d, w i * (ev i - 1) ^ 2 = ev i ^ 2 * w i - 2 * (ev i * w i) + w i :=
        fun i => by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hexp, hsum2, hsum1, hw_sum] at hsq_nn
    linarith
  have hZsq_le_sum3 : Z ^ 2 ≤ (R * (R * ρ * R)).trace.re := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
      (f := fun i : Fin d => Real.sqrt (ev i * w i))
      (g := fun i : Fin d => Real.sqrt (ev i ^ 3 * w i))
    have hfg : ∑ i : Fin d, Real.sqrt (ev i * w i) * Real.sqrt (ev i ^ 3 * w i) = Z := by
      rw [← hsum2]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Real.sqrt_mul (mul_nonneg (hev_nn i) (hw_nn i)),
        show ev i * w i * (ev i ^ 3 * w i) = (ev i ^ 2 * w i) ^ 2 by ring,
        Real.sqrt_sq (mul_nonneg (sq_nonneg _) (hw_nn i))]
    have hf2 : ∑ i : Fin d, Real.sqrt (ev i * w i) ^ 2 = 1 := by
      rw [← hsum1]
      refine Finset.sum_congr rfl fun i _ => Real.sq_sqrt (mul_nonneg (hev_nn i) (hw_nn i))
    have hg2 : ∑ i : Fin d, Real.sqrt (ev i ^ 3 * w i) ^ 2 = (R * (R * ρ * R)).trace.re := by
      rw [← hsum3]
      refine Finset.sum_congr rfl fun i _ =>
        Real.sq_sqrt (mul_nonneg (pow_nonneg (hev_nn i) 3) (hw_nn i))
    rw [hfg, hf2, hg2, one_mul] at hcs
    exact hcs
  have hascent : 1 ≤ (R * ρ').trace.re := by
    dsimp only [ρ']
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, one_div, inv_mul_eq_div, one_le_div hZ]
    nlinarith
  exact ⟨hρ'_psd, hρ'_tr, hfix, hZ_ge1, hascent⟩

/-- Rigorous KKT global-optimality theorem for maximum-likelihood quantum state tomography
(repairing the heuristic `f_j ∝ p_j` / `R(ρ₀) ∝ I` derivation on p. 2 of Lvovsky 2003):
for any finite POVM `{P_i}` and normalized frequencies `f_i ≥ 0` (`∑ f_i = 1`), if a density
matrix `ρ₀` satisfies `I - R(ρ₀) ≥ 0` (`R(ρ₀) ≤ I`), then `ρ₀` globally maximizes the
log-likelihood `∑_i f_i ln Re(Tr[P_i ρ])` over every density matrix `ρ ≥ 0` with `Tr[ρ] = 1`
(even on the boundary of the state space where `R(ρ₀) ≠ I`). -/
public theorem kkt_extremal_implies_global_max {d m : ℕ}
    (P : Fin m → Matrix (Fin d) (Fin d) ℂ) (f : Fin m → ℝ)
    (ρ₀ ρ : Matrix (Fin d) (Fin d) ℂ)
    (hf : ∀ i, 0 ≤ f i) (hf_sum : ∑ i : Fin m, f i = 1)
    (hρ : ρ.PosSemidef) (hTrρ : ρ.trace = 1)
    (hp₀ : ∀ i, 0 < (P i * ρ₀).trace.re)
    (hp : ∀ i, 0 < (P i * ρ).trace.re)
    (hkkt : ((1 : Matrix (Fin d) (Fin d) ℂ) - iterOp P f ρ₀).PosSemidef) :
    ∑ i : Fin m, f i * Real.log (P i * ρ).trace.re ≤
      ∑ i : Fin m, f i * Real.log (P i * ρ₀).trace.re := by
  have htr_le : (iterOp P f ρ₀ * ρ).trace.re ≤ 1 := by
    have hnn := posSemidef_re_trace_mul_nonneg hkkt hρ
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re, hTrρ,
      Complex.one_re] at hnn
    linarith
  have htr_eval : (iterOp P f ρ₀ * ρ).trace.re =
      ∑ i : Fin m, f i * ((P i * ρ).trace.re / (P i * ρ₀).trace.re) := by
    unfold iterOp
    rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    ring
  have hterm : ∀ i : Fin m,
      f i * Real.log (P i * ρ).trace.re - f i * Real.log (P i * ρ₀).trace.re ≤
        f i * ((P i * ρ).trace.re / (P i * ρ₀).trace.re - 1) := by
    intro i
    have hlog : Real.log ((P i * ρ).trace.re / (P i * ρ₀).trace.re) ≤
        (P i * ρ).trace.re / (P i * ρ₀).trace.re - 1 :=
      Real.log_le_sub_one_of_pos (div_pos (hp i) (hp₀ i))
    rw [Real.log_div (ne_of_gt (hp i)) (ne_of_gt (hp₀ i))] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (hf i)
    linarith
  have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
  rw [Finset.sum_sub_distrib] at hsum_le
  have hrhs : ∑ i : Fin m, f i * ((P i * ρ).trace.re / (P i * ρ₀).trace.re - 1) =
      (iterOp P f ρ₀ * ρ).trace.re - 1 := by
    simp_rw [mul_sub, mul_one]
    rw [Finset.sum_sub_distrib, ← htr_eval, hf_sum]
  rw [hrhs] at hsum_le
  linarith

/-- Repaired Eq. (8) of Lvovsky (2003) (for `Var_vac(X) = 1/4`, where `⟨m|0, x⟩ = (2/π)^{1/4}
(H_m(√2 x) / √(2^m m!)) exp(-x²)`): exact `L²(ℝ)` Gaussian moments verify strict orthonormality
of the lowest Fock–quadrature wavefunctions `m = 0, 1, 2`. -/
public theorem repaired_eq8_hermite_orthonormal :
    let w : ℝ → ℝ := fun x => Real.sqrt (2 / Real.pi) * Real.exp (-(2 * x ^ 2))
    let p0 : ℝ → ℝ := fun _ => 1
    let p1 : ℝ → ℝ := fun x => 2 * x
    let p2 : ℝ → ℝ := fun x => (8 * x ^ 2 - 2) / Real.sqrt 8
    (∫ x : ℝ, p0 x * p0 x * w x) = 1 ∧
    (∫ x : ℝ, p1 x * p1 x * w x) = 1 ∧
    (∫ x : ℝ, p2 x * p2 x * w x) = 1 ∧
    (∫ x : ℝ, p0 x * p1 x * w x) = 0 ∧
    (∫ x : ℝ, p0 x * p2 x * w x) = 0 ∧
    (∫ x : ℝ, p1 x * p2 x * w x) = 0 := by
  intro w p0 p1 p2
  obtain ⟨hI0, hI1, hI2, hI3, hI4⟩ := gauss2_moments
  have hint := gauss2_integrable_pow'
  have hint0 : Integrable (fun x : ℝ => Real.exp (-(2 * x ^ 2))) volume := by
    simpa [pow_zero, one_mul] using hint 0
  have hint1 : Integrable (fun x : ℝ => x * Real.exp (-(2 * x ^ 2))) volume := by
    simpa [pow_one] using hint 1
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hcancel : Real.sqrt (2 / Real.pi) * Real.sqrt (Real.pi / 2) = 1 := by
    rw [← Real.sqrt_mul (by positivity)]
    have : (2 / Real.pi) * (Real.pi / 2) = 1 := by field_simp [ne_of_gt hpi]
    rw [this, Real.sqrt_one]
  have hsqrt8 : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have heq : (fun x : ℝ => p0 x * p0 x * w x) =
        fun x => Real.sqrt (2 / Real.pi) * Real.exp (-(2 * x ^ 2)) := by
      ext x; simp [p0, w]
    rw [heq, integral_const_mul, hI0, hcancel]
  · have heq : (fun x : ℝ => p1 x * p1 x * w x) =
        fun x => (4 * Real.sqrt (2 / Real.pi)) * (x ^ 2 * Real.exp (-(2 * x ^ 2))) := by
      ext x; simp only [p1, w]; ring
    rw [heq, integral_const_mul, hI2]
    nlinarith [hcancel]
  · have heq : (fun x : ℝ => p2 x * p2 x * w x) =
        fun x => (Real.sqrt (2 / Real.pi) / 8) *
          (64 * (x ^ 4 * Real.exp (-(2 * x ^ 2))) - 32 * (x ^ 2 * Real.exp (-(2 * x ^ 2))) +
            4 * Real.exp (-(2 * x ^ 2))) := by
      ext x
      dsimp only [p2, w]
      have h8ne : Real.sqrt 8 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      have hsq : ((8 * x ^ 2 - 2) / Real.sqrt 8) * ((8 * x ^ 2 - 2) / Real.sqrt 8) =
          (8 * x ^ 2 - 2) ^ 2 / 8 := by
        rw [div_mul_div_comm, ← sq, ← sq, hsqrt8]
      rw [hsq]; ring
    rw [heq, integral_const_mul,
      integral_add (f := fun x => 64 * (x ^ 4 * Real.exp (-(2 * x ^ 2))) - 32 * (x ^ 2 * Real.exp (-(2 * x ^ 2))))
        (g := fun x => 4 * Real.exp (-(2 * x ^ 2)))
        (((hint 4).const_mul 64).sub ((hint 2).const_mul 32)) (hint0.const_mul 4),
      integral_sub (f := fun x => 64 * (x ^ 4 * Real.exp (-(2 * x ^ 2))))
        (g := fun x => 32 * (x ^ 2 * Real.exp (-(2 * x ^ 2))))
        ((hint 4).const_mul 64) ((hint 2).const_mul 32),
      integral_const_mul, integral_const_mul, integral_const_mul, hI4, hI2, hI0]
    nlinarith [hcancel]
  · have heq : (fun x : ℝ => p0 x * p1 x * w x) =
        fun x => (2 * Real.sqrt (2 / Real.pi)) * (x * Real.exp (-(2 * x ^ 2))) := by
      ext x; simp only [p0, p1, w]; ring
    rw [heq, integral_const_mul, hI1, mul_zero]
  · have heq : (fun x : ℝ => p0 x * p2 x * w x) =
        fun x => (Real.sqrt (2 / Real.pi) / Real.sqrt 8) *
          (8 * (x ^ 2 * Real.exp (-(2 * x ^ 2))) - 2 * Real.exp (-(2 * x ^ 2))) := by
      ext x; dsimp only [p0, p2, w]; ring
    rw [heq, integral_const_mul, integral_sub ((hint 2).const_mul 8) (hint0.const_mul 2),
      integral_const_mul, integral_const_mul, hI2, hI0]
    ring
  · have heq : (fun x : ℝ => p1 x * p2 x * w x) =
        fun x => (Real.sqrt (2 / Real.pi) / Real.sqrt 8) *
          (16 * (x ^ 3 * Real.exp (-(2 * x ^ 2))) - 4 * (x * Real.exp (-(2 * x ^ 2)))) := by
      ext x; dsimp only [p1, p2, w]; ring
    rw [heq, integral_const_mul, integral_sub ((hint 3).const_mul 16) (hint1.const_mul 4),
      integral_const_mul, integral_const_mul, hI3, hI1]
    ring

/-! ### Section 2: Generalized Bernoulli Loss Channel & Loss-Corrected POVM (`c002`, Eqs. (11)–(13)) -/

/-- The Bernoulli amplitude coefficient `B_{n+k, n}(η) = √(C(n+k, n) η^n (1 - η)^k)` of Eq. (11)
on p. 5 of Lvovsky (2003). -/
public noncomputable def bernoulliAmp (η : ℝ) (nk n : ℕ) : ℝ :=
  Real.sqrt ((nk.choose n : ℝ) * η ^ n * (1 - η) ^ (nk - n))

/-- The `k`-th Kraus operator `A_k` of the truncated `(N + 1)`-dimensional beam-splitter loss
channel with transmission `η ∈ [0, 1]`, mapping `|m + k⟩ ↦ B_{m+k, m}(η) |m⟩`. -/
public noncomputable def lossKrausOp (N : ℕ) (η : ℝ) (k : Fin (N + 1)) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  Matrix.of fun m j =>
    if j.val = m.val + k.val then ((bernoulliAmp η j.val m.val : ℝ) : ℂ) else 0

/-- Eqs. (11)–(13) of Lvovsky (2003): on any Fock truncation `Fin (N + 1)` with detector
efficiency `η ∈ [0, 1]`:
(1) The Kraus map `ρ = ∑_k A_k ρ₀ A_kᴴ` reproduces Eq. (11) entrywise:
    `⟨m|ρ|n⟩ = ∑_{k : m+k ≤ N ∧ n+k ≤ N} B_{m+k, m}(η) B_{n+k, n}(η) ⟨m+k|ρ₀|n+k⟩`;
(2) The Kraus operators satisfy exact completeness `∑_k A_kᴴ A_k = I` (via the binomial theorem
    `∑_{m=0}^j C(j, m) η^m (1 - η)^{j-m} = 1`), hence `ρ` is CPTP (preserves PSD and `Tr[ρ] = Tr[ρ₀]`);
(3) Exact duality `Tr[P ρ] = Tr[ρ₀ E]` holds with the loss-corrected POVM element
    `E = ∑_k A_kᴴ P A_k` matching Eq. (13) entrywise, preserving PSD (`P ≥ 0 → E ≥ 0`) and
    POVM normalization (`E(I) = I`). -/
public theorem bernoulli_kraus_cptp_and_povm_eq11_eq13 {N : ℕ} {η : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (ρ₀ P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (hρ₀ : ρ₀.PosSemidef) (hP : P.PosSemidef) :
    let ρ := ∑ k : Fin (N + 1), lossKrausOp N η k * ρ₀ * (lossKrausOp N η k)ᴴ
    let E := ∑ k : Fin (N + 1), (lossKrausOp N η k)ᴴ * P * lossKrausOp N η k
    (∀ m n : Fin (N + 1), ρ m n =
      ∑ k : Fin (N + 1),
        if hmk : m.val + k.val ≤ N then
          if hnk : n.val + k.val ≤ N then
            ((bernoulliAmp η (m.val + k.val) m.val : ℝ) : ℂ) *
              ((bernoulliAmp η (n.val + k.val) n.val : ℝ) : ℂ) *
              ρ₀ ⟨m.val + k.val, Nat.lt_succ_of_le hmk⟩ ⟨n.val + k.val, Nat.lt_succ_of_le hnk⟩
          else 0
        else 0) ∧
    (∑ k : Fin (N + 1), (lossKrausOp N η k)ᴴ * lossKrausOp N η k = 1) ∧
    ρ.PosSemidef ∧
    ρ.trace = ρ₀.trace ∧
    (P * ρ).trace = (ρ₀ * E).trace ∧
    E.PosSemidef ∧
    (∀ a b : Fin (N + 1), E a b =
      ∑ k : Fin (N + 1),
        if hka : k.val ≤ a.val then
          if hkb : k.val ≤ b.val then
            ((bernoulliAmp η a.val (a.val - k.val) : ℝ) : ℂ) *
              ((bernoulliAmp η b.val (b.val - k.val) : ℝ) : ℂ) *
              P ⟨a.val - k.val, by omega⟩ ⟨b.val - k.val, by omega⟩
          else 0
        else 0) := by
  intro ρ E
  have hentry_ρ : ∀ m n : Fin (N + 1), ρ m n =
      ∑ k : Fin (N + 1),
        if hmk : m.val + k.val ≤ N then
          if hnk : n.val + k.val ≤ N then
            ((bernoulliAmp η (m.val + k.val) m.val : ℝ) : ℂ) *
              ((bernoulliAmp η (n.val + k.val) n.val : ℝ) : ℂ) *
              ρ₀ ⟨m.val + k.val, Nat.lt_succ_of_le hmk⟩ ⟨n.val + k.val, Nat.lt_succ_of_le hnk⟩
          else 0
        else 0 := by
    intro m n
    dsimp only [ρ]
    rw [Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, lossKrausOp, Matrix.of_apply]
    by_cases hmk : m.val + k.val ≤ N
    · by_cases hnk : n.val + k.val ≤ N
      · simp only [hmk, hnk, ↓reduceDIte]
        let a : Fin (N + 1) := ⟨m.val + k.val, Nat.lt_succ_of_le hmk⟩
        let b : Fin (N + 1) := ⟨n.val + k.val, Nat.lt_succ_of_le hnk⟩
        have houter : ∀ x : Fin (N + 1),
            (∑ j : Fin (N + 1),
              (if j.val = m.val + k.val then ((bernoulliAmp η j.val m.val : ℝ) : ℂ) else 0) * ρ₀ j x) *
            star (if x.val = n.val + k.val then ((bernoulliAmp η x.val n.val : ℝ) : ℂ) else 0) =
            if x = b then
              ((bernoulliAmp η a.val m.val : ℝ) : ℂ) * ((bernoulliAmp η b.val n.val : ℝ) : ℂ) * ρ₀ a b
            else 0 := by
          intro x
          by_cases hxb : x = b
          · subst hxb
            have hinner : ∑ j : Fin (N + 1),
                (if j.val = m.val + k.val then ((bernoulliAmp η j.val m.val : ℝ) : ℂ) else 0) * ρ₀ j b =
                ((bernoulliAmp η a.val m.val : ℝ) : ℂ) * ρ₀ a b := by
              rw [Finset.sum_eq_single a]
              · simp [a]
              · intro j _ hja
                have hne : j.val ≠ m.val + k.val := fun h => hja (Fin.ext h)
                simp [hne]
              · intro ha; exact absurd (Finset.mem_univ a) ha
            rw [hinner]
            simp only [b, ↓reduceIte, Complex.star_def, Complex.conj_ofReal]
            ring
          · have hne : x.val ≠ n.val + k.val := fun h => hxb (Fin.ext h)
            simp [hne, hxb]
        simp_rw [houter]
        simp [a, b]
      · simp only [hmk, hnk, ↓reduceDIte]
        refine Finset.sum_eq_zero fun x _ => ?_
        have hne : x.val ≠ n.val + k.val := by omega
        simp [hne]
    · simp only [hmk, ↓reduceDIte]
      refine Finset.sum_eq_zero fun x _ => ?_
      have hzero : ∑ j : Fin (N + 1),
          (if j.val = m.val + k.val then ((bernoulliAmp η j.val m.val : ℝ) : ℂ) else 0) * ρ₀ j x = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have hne : j.val ≠ m.val + k.val := by omega
        simp [hne]
      rw [hzero, zero_mul]
  have hcomplete : ∑ k : Fin (N + 1), (lossKrausOp N η k)ᴴ * lossKrausOp N η k = 1 := by
    ext a b
    rw [Matrix.sum_apply]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, lossKrausOp, Matrix.of_apply,
      Matrix.one_apply]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte]
      have hterm : ∀ k : Fin (N + 1),
          (∑ m : Fin (N + 1),
            star (if a.val = m.val + k.val then ((bernoulliAmp η a.val m.val : ℝ) : ℂ) else 0) *
            (if a.val = m.val + k.val then ((bernoulliAmp η a.val m.val : ℝ) : ℂ) else 0)) =
          if k.val ≤ a.val then
            (((a.val.choose (a.val - k.val) : ℝ) * η ^ (a.val - k.val) * (1 - η) ^ k.val : ℝ) : ℂ)
          else 0 := by
        intro k
        by_cases hka : k.val ≤ a.val
        · simp only [hka, ↓reduceIte]
          let m₀ : Fin (N + 1) := ⟨a.val - k.val, by omega⟩
          rw [Finset.sum_eq_single m₀]
          · have heq : a.val = m₀.val + k.val := by dsimp [m₀]; omega
            simp only [heq, ↓reduceIte, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
            congr 1
            unfold bernoulliAmp
            have hnn : 0 ≤ ((m₀.val + k.val).choose m₀.val : ℝ) * η ^ m₀.val *
                (1 - η) ^ (m₀.val + k.val - m₀.val) :=
              mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hη0 _))
                (pow_nonneg (by linarith) _)
            rw [Real.mul_self_sqrt hnn, Nat.add_sub_cancel_left, Nat.add_sub_cancel]
          · intro m _ hm0
            have hne : a.val ≠ m.val + k.val := by
              intro h; apply hm0; apply Fin.ext; dsimp [m₀]; omega
            simp [hne]
          · intro hm0; exact absurd (Finset.mem_univ m₀) hm0
        · simp only [hka, ↓reduceIte]
          refine Finset.sum_eq_zero fun m _ => ?_
          have hne : a.val ≠ m.val + k.val := by omega
          simp [hne]
      simp_rw [hterm]
      rw [← Finset.sum_filter]
      have hreal : (∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) => k.val ≤ a.val),
          ((a.val.choose (a.val - k.val) : ℝ) * η ^ (a.val - k.val) * (1 - η) ^ k.val)) = 1 := by
        calc
          (∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) => k.val ≤ a.val),
              ((a.val.choose (a.val - k.val) : ℝ) * η ^ (a.val - k.val) * (1 - η) ^ k.val))
            = ∑ m ∈ Finset.range (a.val + 1), (1 - η) ^ m * η ^ (a.val - m) * (a.val.choose m : ℝ) := by
                refine Finset.sum_bij (fun k _ => k.val) ?_ ?_ ?_ ?_
                · intro k hk
                  have hle : k.val ≤ a.val := (Finset.mem_filter.mp hk).2
                  exact Finset.mem_range.mpr (by omega)
                · intro k1 _ k2 _ h; exact Fin.ext h
                · intro r hr
                  have hra : r ≤ a.val := by have := Finset.mem_range.mp hr; omega
                  exact ⟨⟨r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hra⟩, rfl⟩
                · intro k hk
                  have hle : k.val ≤ a.val := (Finset.mem_filter.mp hk).2
                  rw [Nat.choose_symm hle]
                  ring
          _ = (1 - η + η) ^ a.val := (add_pow (1 - η) η a.val).symm
          _ = 1 := by ring_nf
      have hcast := congrArg (fun r : ℝ => (r : ℂ)) hreal
      simpa using hcast
    · simp only [hab, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun m _ => ?_
      by_cases h1 : a.val = m.val + k.val
      · have h2 : b.val ≠ m.val + k.val := fun h => hab (Fin.ext (by omega))
        simp [h1, h2]
      · simp [h1]
  have hρ_psd : ρ.PosSemidef := by
    dsimp only [ρ]
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun k _ => (posSemidef_conj (K := lossKrausOp N η k) hρ₀).isHermitian.eq
    · intro x
      have hmul : (∑ k : Fin (N + 1), lossKrausOp N η k * ρ₀ * (lossKrausOp N η k)ᴴ) *ᵥ x =
          ∑ k : Fin (N + 1), (lossKrausOp N η k * ρ₀ * (lossKrausOp N η k)ᴴ) *ᵥ x := by
        ext r
        simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_apply, Finset.sum_mul]
        exact Finset.sum_comm
      rw [hmul, dotProduct_sum]
      exact Finset.sum_nonneg fun k _ =>
        (Matrix.posSemidef_iff_dotProduct_mulVec.mp (posSemidef_conj (K := lossKrausOp N η k) hρ₀)).2 x
  have hE_psd : E.PosSemidef := by
    dsimp only [E]
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun k _ => by
        have h := posSemidef_conj (K := (lossKrausOp N η k)ᴴ) hP
        rw [Matrix.conjTranspose_conjTranspose] at h
        exact h.isHermitian.eq
    · intro x
      have hmul : (∑ k : Fin (N + 1), (lossKrausOp N η k)ᴴ * P * lossKrausOp N η k) *ᵥ x =
          ∑ k : Fin (N + 1), ((lossKrausOp N η k)ᴴ * P * lossKrausOp N η k) *ᵥ x := by
        ext r
        simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_apply, Finset.sum_mul]
        exact Finset.sum_comm
      rw [hmul, dotProduct_sum]
      refine Finset.sum_nonneg fun k _ => ?_
      have h := posSemidef_conj (K := (lossKrausOp N η k)ᴴ) hP
      rw [Matrix.conjTranspose_conjTranspose] at h
      exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp h).2 x
  have hdual : (P * ρ).trace = (ρ₀ * E).trace := by
    dsimp only [ρ, E]
    rw [Finset.mul_sum, Finset.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    calc
      (P * (lossKrausOp N η k * ρ₀ * (lossKrausOp N η k)ᴴ)).trace
        = ((P * lossKrausOp N η k) * (ρ₀ * (lossKrausOp N η k)ᴴ)).trace := by
            simp only [Matrix.mul_assoc]
      _ = ((ρ₀ * (lossKrausOp N η k)ᴴ) * (P * lossKrausOp N η k)).trace :=
            Matrix.trace_mul_comm _ _
      _ = (ρ₀ * ((lossKrausOp N η k)ᴴ * P * lossKrausOp N η k)).trace := by
            simp only [Matrix.mul_assoc]
  have htr : ρ.trace = ρ₀.trace := by
    calc
      ρ.trace = (∑ k : Fin (N + 1), lossKrausOp N η k * ρ₀ * (lossKrausOp N η k)ᴴ).trace := rfl
      _ = ∑ k : Fin (N + 1), (lossKrausOp N η k * ρ₀ * (lossKrausOp N η k)ᴴ).trace :=
            Matrix.trace_sum _ _
      _ = ∑ k : Fin (N + 1), ((lossKrausOp N η k)ᴴ * lossKrausOp N η k * ρ₀).trace := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
      _ = ((∑ k : Fin (N + 1), (lossKrausOp N η k)ᴴ * lossKrausOp N η k) * ρ₀).trace := by
            rw [Finset.sum_mul, Matrix.trace_sum]
      _ = ρ₀.trace := by rw [hcomplete, Matrix.one_mul]
  have hentry_E : ∀ a b : Fin (N + 1), E a b =
      ∑ k : Fin (N + 1),
        if hka : k.val ≤ a.val then
          if hkb : k.val ≤ b.val then
            ((bernoulliAmp η a.val (a.val - k.val) : ℝ) : ℂ) *
              ((bernoulliAmp η b.val (b.val - k.val) : ℝ) : ℂ) *
              P ⟨a.val - k.val, by omega⟩ ⟨b.val - k.val, by omega⟩
          else 0
        else 0 := by
    intro a b
    dsimp only [E]
    rw [Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, lossKrausOp, Matrix.of_apply]
    by_cases hka : k.val ≤ a.val
    · by_cases hkb : k.val ≤ b.val
      · simp only [hka, hkb, ↓reduceDIte]
        let m₀ : Fin (N + 1) := ⟨a.val - k.val, by omega⟩
        let n₀ : Fin (N + 1) := ⟨b.val - k.val, by omega⟩
        have houter : ∀ x : Fin (N + 1),
            (∑ j : Fin (N + 1),
              star (if a.val = j.val + k.val then ((bernoulliAmp η a.val j.val : ℝ) : ℂ) else 0) * P j x) *
            (if b.val = x.val + k.val then ((bernoulliAmp η b.val x.val : ℝ) : ℂ) else 0) =
            if x = n₀ then
              ((bernoulliAmp η a.val m₀.val : ℝ) : ℂ) * ((bernoulliAmp η b.val n₀.val : ℝ) : ℂ) * P m₀ n₀
            else 0 := by
          intro x
          by_cases hxn : x = n₀
          · subst hxn
            have hinner : ∑ j : Fin (N + 1),
                star (if a.val = j.val + k.val then ((bernoulliAmp η a.val j.val : ℝ) : ℂ) else 0) * P j n₀ =
                ((bernoulliAmp η a.val m₀.val : ℝ) : ℂ) * P m₀ n₀ := by
              rw [Finset.sum_eq_single m₀]
              · have heq : a.val = m₀.val + k.val := by dsimp [m₀]; omega
                simp only [heq, ↓reduceIte, Complex.star_def, Complex.conj_ofReal]
              · intro j _ hjm
                have hne : a.val ≠ j.val + k.val := by
                  intro h; apply hjm; apply Fin.ext; dsimp [m₀]; omega
                simp [hne]
              · intro hm0; exact absurd (Finset.mem_univ m₀) hm0
            have heqb : b.val = n₀.val + k.val := by dsimp [n₀]; omega
            rw [hinner]
            simp only [heqb, ↓reduceIte]
            ring
          · have hne : b.val ≠ x.val + k.val := by
              intro h; apply hxn; apply Fin.ext; dsimp [n₀]; omega
            simp [hne, hxn]
        simp_rw [houter]
        simp [m₀, n₀]
      · simp only [hka, hkb, ↓reduceDIte]
        refine Finset.sum_eq_zero fun x _ => ?_
        have hne : b.val ≠ x.val + k.val := by omega
        simp [hne]
    · simp only [hka, ↓reduceDIte]
      refine Finset.sum_eq_zero fun x _ => ?_
      have hzero : ∑ j : Fin (N + 1),
          star (if a.val = j.val + k.val then ((bernoulliAmp η a.val j.val : ℝ) : ℂ) else 0) * P j x = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have hne : a.val ≠ j.val + k.val := by omega
        simp [hne]
      rw [hzero, zero_mul]
  exact ⟨hentry_ρ, hcomplete, hρ_psd, htr, hdual, hE_psd, hentry_E⟩

/-! ### Section 3: Confirmed Source Errata Witnesses (`e001`–`e002`, strictly separated) -/

/-- Witness for confirmed source erratum `e001` (PDF p. 2, prose between Eqs. (2) and (3) of
`quant-ph/0311097v1`):
The paper asserts that at the maximum-likelihood ensemble `ρ₀`, `f_j ∝ p_j` and therefore
`R(ρ₀) ∝ I`. Take the 4-outcome uniform Z/X qubit POVM
`P₀ = (1/2)|0⟩⟨0|`, `P₁ = (1/2)|1⟩⟨1|`, `P₊ = (1/2)|+⟩⟨+|`, `P₋ = (1/2)|-⟩⟨-|` (`∑ P_j = I₂`)
with empirical frequencies `f₀ = 1/2, f₁ = 0, f₊ = 1/2, f₋ = 0`:
(1) No physical density matrix `ρ ≥ 0, Tr[ρ] = 1` satisfies `f_j = c · Re(Tr[P_j ρ])` for any
    `c > 0` (since `f₁ = 0` forces `ρ = |0⟩⟨0|`, which has `p₋ = 1/4 > 0`);
(2) The true global ML maximizer is the pure boundary state `ρ₀ = (1/2)(I + (X + Z)/√2)`, which
    satisfies `R(ρ₀) ρ₀ = ρ₀`;
(3) Yet `R(ρ₀)` is NOT proportional to `I₂`: its `(0, 1)` off-diagonal entry is nonzero
    (`1 / (2 + √2) ≠ 0`), so `∀ c : ℂ, R(ρ₀) ≠ c • 1`. -/
public theorem erratum_e001_p2_boundary_mle_not_proportional_to_identity :
    let P : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ := ![
      !![(1/2 : ℂ), 0; 0, 0],
      !![(0 : ℂ), 0; 0, 1/2],
      !![(1/4 : ℂ), 1/4; 1/4, 1/4],
      !![(1/4 : ℂ), -1/4; -1/4, 1/4]
    ]
    let f : Fin 4 → ℝ := ![1/2, 0, 1/2, 0]
    let s : ℝ := Real.sqrt 2
    let ρ₀ : Matrix (Fin 2) (Fin 2) ℂ :=
      !![(((2 + s) / 4 : ℝ) : ℂ), (((s / 4 : ℝ) : ℂ));
         (((s / 4 : ℝ) : ℂ)), (((2 - s) / 4 : ℝ) : ℂ)]
    (∑ j : Fin 4, P j = 1) ∧
    (¬ ∃ (ρ : Matrix (Fin 2) (Fin 2) ℂ) (c : ℝ),
      ρ.PosSemidef ∧ ρ.trace = 1 ∧ 0 < c ∧ ∀ j : Fin 4, f j = c * (P j * ρ).trace.re) ∧
    (iterOp P f ρ₀ * ρ₀ = ρ₀) ∧
    (∀ c : ℂ, iterOp P f ρ₀ ≠ c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  intro P f s ρ₀
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs2 : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsum : ∑ j : Fin 4, P j = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P, Fin.sum_univ_four] <;> norm_num
  have hno_prop : ¬ ∃ (ρ : Matrix (Fin 2) (Fin 2) ℂ) (c : ℝ),
      ρ.PosSemidef ∧ ρ.trace = 1 ∧ 0 < c ∧ ∀ j : Fin 4, f j = c * (P j * ρ).trace.re := by
    rintro ⟨ρ, c, hρ, htr, hc, hprop⟩
    have h1 := hprop 1
    have h3 := hprop 3
    have hp1 : (P 1 * ρ).trace.re = (ρ 1 1).re / 2 := by
      simp [P, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]; ring
    have hρ11_re : (ρ 1 1).re = 0 := by
      have hf1 : f 1 = 0 := rfl
      rw [hf1, hp1] at h1
      have : (ρ 1 1).re / 2 = 0 := (mul_eq_zero.mp h1.symm).resolve_left (ne_of_gt hc)
      linarith
    have hρ00_re : (ρ 0 0).re = 1 := by
      have hre := congrArg Complex.re htr
      simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two] at hre
      linarith
    have hρ01_zero : (ρ 0 1).re = 0 := by
      by_contra hne
      let u : ℝ := -1 / (ρ 0 1).re
      let w : Fin 2 → ℂ := ![(1 : ℂ), (u : ℂ)]
      have hquad := (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hρ).2 w)).1
      have hherm : ρ 1 0 = star (ρ 0 1) := by
        have := congrFun (congrFun hρ.isHermitian.eq 1) 0
        simpa [Matrix.conjTranspose_apply] using this.symm
      have hval : (star w ⬝ᵥ ρ *ᵥ w).re = (ρ 0 0).re + 2 * u * (ρ 0 1).re + u ^ 2 * (ρ 1 1).re := by
        simp [w, dotProduct, Matrix.mulVec, Fin.sum_univ_two, hherm, Complex.mul_re,
          Complex.add_re]
        ring
      rw [hval, hρ00_re, hρ11_re, mul_zero, add_zero] at hquad
      simp only [Complex.zero_re] at hquad
      have hu : 2 * u * (ρ 0 1).re = -2 := by
        dsimp only [u]; field_simp [hne]
      linarith
    have hherm : ρ 1 0 = star (ρ 0 1) := by
      have := congrFun (congrFun hρ.isHermitian.eq 1) 0
      simpa [Matrix.conjTranspose_apply] using this.symm
    have hp3 : (P 3 * ρ).trace.re = 1 / 4 := by
      simp [P, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, hherm,
        Complex.mul_re, Complex.add_re, hρ00_re, hρ11_re, hρ01_zero]
    have hf3 : f 3 = 0 := rfl
    rw [hf3, hp3] at h3
    linarith
  have hp0_val : (P 0 * ρ₀).trace.re = (2 + s) / 8 := by
    simp [P, ρ₀, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have hp2_val : (P 2 * ρ₀).trace.re = (2 + s) / 8 := by
    simp [P, ρ₀, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have h2ps_ne : 2 + s ≠ 0 := ne_of_gt (by linarith)
  have hR_eval : iterOp P f ρ₀ =
      !![((3 / (2 + s) : ℝ) : ℂ), ((1 / (2 + s) : ℝ) : ℂ);
         ((1 / (2 + s) : ℝ) : ℂ), ((1 / (2 + s) : ℝ) : ℂ)] := by
    ext i j
    unfold iterOp
    rw [Matrix.sum_apply, Fin.sum_univ_four]
    have hf0 : f 0 = 1 / 2 := rfl
    have hf1 : f 1 = 0 := rfl
    have hf2 : f 2 = 1 / 2 := rfl
    have hf3 : f 3 = 0 := rfl
    rw [hf0, hf1, hf2, hf3, hp0_val, hp2_val]
    fin_cases i <;> fin_cases j <;> simp [P] <;> norm_cast <;> field_simp [h2ps_ne] <;> ring
  have hfix : iterOp P f ρ₀ * ρ₀ = ρ₀ := by
    rw [hR_eval]
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp only [ρ₀, Matrix.mul_apply, Fin.sum_univ_two, Fin.mk_zero, Fin.mk_one,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one];
       rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add];
       exact congrArg Complex.ofReal (by field_simp [h2ps_ne]; nlinarith [hs2]))
  have hnot_id : ∀ c : ℂ, iterOp P f ρ₀ ≠ c • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    intro c hc
    have h01 := congrFun (congrFun hc 0) 1
    rw [hR_eval] at h01
    have h01' : ((1 / (2 + s) : ℝ) : ℂ) = 0 := by simpa using h01
    have hre : 1 / (2 + s) = 0 := by exact_mod_cast h01'
    have hpos : (0 : ℝ) < 1 / (2 + s) := div_pos one_pos (by linarith)
    linarith
  exact ⟨hsum, hno_prop, hfix, hnot_id⟩

/-- Witness for confirmed source erratum `e002` (PDF p. 3, Eq. (8) of `quant-ph/0311097v1`):
Eq. (8) prints `⟨m|φ, x⟩ = e^{i m φ} (2/π)^{1/4} (H_n(x) / √(n!)) exp(-q²)` (index mismatch
`m` vs `n`, variable mismatch `q` vs `x`, missing `2^n` inside the square root, and missing `√2`
inside `H_n(√2 x)`). Even after replacing `n → m` and `q → x`, at `n = 2` (`H_2(x) = 4 x² - 2`),
the printed wavefunction fails both orthogonality to `n = 0` (inner product `-1 / √2 ≠ 0`) and
normalization (squared `L²` norm `3 / 2 ≠ 1`). -/
public theorem erratum_e002_p3_eq8_hermite_eigenfunction_not_orthonormal :
    let w : ℝ → ℝ := fun x => Real.sqrt (2 / Real.pi) * Real.exp (-(2 * x ^ 2))
    let p0 : ℝ → ℝ := fun _ => 1
    let p2_printed : ℝ → ℝ := fun x => (4 * x ^ 2 - 2) / Real.sqrt 2
    (∫ x : ℝ, p0 x * p2_printed x * w x) = -(1 / Real.sqrt 2) ∧
    (∫ x : ℝ, p0 x * p2_printed x * w x) ≠ 0 ∧
    (∫ x : ℝ, p2_printed x * p2_printed x * w x) = 3 / 2 ∧
    (∫ x : ℝ, p2_printed x * p2_printed x * w x) ≠ 1 := by
  intro w p0 p2_printed
  obtain ⟨hI0, _, hI2, _, hI4⟩ := gauss2_moments
  have hint := gauss2_integrable_pow'
  have hint0 : Integrable (fun x : ℝ => Real.exp (-(2 * x ^ 2))) volume := by
    simpa [pow_zero, one_mul] using hint 0
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hcancel : Real.sqrt (2 / Real.pi) * Real.sqrt (Real.pi / 2) = 1 := by
    rw [← Real.sqrt_mul (by positivity)]
    have : (2 / Real.pi) * (Real.pi / 2) = 1 := by field_simp [ne_of_gt hpi]
    rw [this, Real.sqrt_one]
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have horth : (∫ x : ℝ, p0 x * p2_printed x * w x) = -(1 / Real.sqrt 2) := by
    have heq : (fun x : ℝ => p0 x * p2_printed x * w x) =
        fun x => (Real.sqrt (2 / Real.pi) / Real.sqrt 2) *
          (4 * (x ^ 2 * Real.exp (-(2 * x ^ 2))) - 2 * Real.exp (-(2 * x ^ 2))) := by
      ext x; dsimp only [p0, p2_printed, w]; ring
    rw [heq, integral_const_mul, integral_sub ((hint 2).const_mul 4) (hint0.const_mul 2),
      integral_const_mul, integral_const_mul, hI2, hI0]
    have hmul : (Real.sqrt (2 / Real.pi) / Real.sqrt 2) *
        (4 * (Real.sqrt (Real.pi / 2) / 4) - 2 * Real.sqrt (Real.pi / 2)) =
        -(Real.sqrt (2 / Real.pi) * Real.sqrt (Real.pi / 2)) / Real.sqrt 2 := by ring
    rw [hmul, hcancel]
    ring
  have hnorm : (∫ x : ℝ, p2_printed x * p2_printed x * w x) = 3 / 2 := by
    have heq : (fun x : ℝ => p2_printed x * p2_printed x * w x) =
        fun x => (Real.sqrt (2 / Real.pi) / 2) *
          (16 * (x ^ 4 * Real.exp (-(2 * x ^ 2))) - 16 * (x ^ 2 * Real.exp (-(2 * x ^ 2))) +
            4 * Real.exp (-(2 * x ^ 2))) := by
      ext x
      dsimp only [p2_printed, w]
      have hsq : ((4 * x ^ 2 - 2) / Real.sqrt 2) * ((4 * x ^ 2 - 2) / Real.sqrt 2) =
          (4 * x ^ 2 - 2) ^ 2 / 2 := by
        rw [div_mul_div_comm, ← sq, ← sq, hs2_sq]
      rw [hsq]; ring
    rw [heq, integral_const_mul,
      integral_add (f := fun x => 16 * (x ^ 4 * Real.exp (-(2 * x ^ 2))) - 16 * (x ^ 2 * Real.exp (-(2 * x ^ 2))))
        (g := fun x => 4 * Real.exp (-(2 * x ^ 2)))
        (((hint 4).const_mul 16).sub ((hint 2).const_mul 16)) (hint0.const_mul 4),
      integral_sub (f := fun x => 16 * (x ^ 4 * Real.exp (-(2 * x ^ 2))))
        (g := fun x => 16 * (x ^ 2 * Real.exp (-(2 * x ^ 2))))
        ((hint 4).const_mul 16) ((hint 2).const_mul 16),
      integral_const_mul, integral_const_mul, integral_const_mul, hI4, hI2, hI0]
    nlinarith [hcancel]
  exact ⟨horth, by rw [horth]; exact neg_ne_zero.mpr (ne_of_gt (div_pos one_pos hs2_pos)),
    hnorm, by rw [hnorm]; norm_num⟩

end QatlibQuantumMeasurement.Papers.LvovskyMLE03
