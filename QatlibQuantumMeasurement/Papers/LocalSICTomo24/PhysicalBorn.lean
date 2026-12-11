module

public import QatlibQuantumMeasurement.Papers.LocalSICTomo24.SICFactor
public import QatlibQuantumMeasurement.Papers.LocalSICTomo24.PrefixChain
public import Mathlib.Basic.Complex.BigOperators

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.LocalSICTomo24

open Matrix
open scoped Kronecker ComplexConjugate

variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K]

omit [DecidableEq I] in
private theorem wordMass_smul_sum (r : ℝ) (sites : List (SiteTensor I))
    (w : Fin sites.length → Fin 4) (A : K → Matrix (I × I) (I × I) ℂ) :
    wordMass ((r : ℂ) • ∑ k, A k) sites w = r * ∑ k, wordMass (A k) sites w := by
  induction sites generalizing A with
  | nil =>
      simp only [wordMass, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul,
        Complex.re_ofReal_mul]
      exact congrArg (r * ·) (map_sum Complex.reAddGroupHom _ _)
  | cons S sites ih =>
      simp only [wordMass, Matrix.smul_mul, Matrix.sum_mul]
      exact ih _ _

omit [DecidableEq I] in
private theorem wordMass_mpdo_nonneg_aux
    (sites : List (K → Bool → Matrix I I ℂ)) (D : Matrix I I ℂ)
    (w : Fin (sites.map mpdoTensor).length → Fin 4) :
    0 ≤ wordMass (D ⊗ₖ D.map conj) (sites.map mpdoTensor) w := by
  induction sites generalizing D with
  | nil =>
      change 0 ≤ (D ⊗ₖ D.map conj).trace.re
      rw [Matrix.trace_kronecker, ← AddMonoidHom.map_trace, Complex.mul_conj, Complex.ofReal_re]
      exact Complex.normSq_nonneg _
  | cons C sites ih =>
      change Fin ((sites.map mpdoTensor).length + 1) → Fin 4 at w
      change 0 ≤ wordMass ((D ⊗ₖ D.map conj) * sicTensor (w 0) (mpdoTensor C))
        (sites.map mpdoTensor) (fun i => w i.succ)
      rw [sicTensor_mpdo_factor, Matrix.mul_smul, Matrix.mul_sum]
      rw [wordMass_smul_sum]
      refine mul_nonneg ?_ (Finset.sum_nonneg fun k _ => ?_)
      · unfold sicScale
        split <;> norm_num
      · rw [← Matrix.mul_kronecker_mul, ← Matrix.map_mul]
        exact ih (D * sicKraus C (w 0) k) _

/-- Every full outcome of the physical MPDO in Eq. (5) has nonnegative
unnormalized SIC weight in Eq. (7). -/
theorem mpdo_wordMass_nonneg (sites : List (K → Bool → Matrix I I ℂ))
    (w : Fin (sites.map mpdoTensor).length → Fin 4) :
    0 ≤ wordMass 1 (sites.map mpdoTensor) w := by
  have hmap : (1 : Matrix I I ℂ).map conj = 1 :=
    Matrix.map_one conj (map_zero _) (map_one _)
  simpa only [hmap, Matrix.one_kronecker_one] using
    wordMass_mpdo_nonneg_aux sites 1 w

/-- When the physical MPDO has unit total outcome mass, its conditional
sampler reproduces the full word weight. -/
theorem mpdo_chainMass_eq_wordMass (sites : List (K → Bool → Matrix I I ℂ))
    (htotal : prefixMass 1 (sites.map mpdoTensor) = 1)
    (w : Fin (sites.map mpdoTensor).length → Fin 4) :
    chainMass 1 (sites.map mpdoTensor) w = wordMass 1 (sites.map mpdoTensor) w := by
  rw [chainMass_eq_joint _ _ w (by simp [htotal]) (mpdo_wordMass_nonneg sites),
    htotal, div_one]

end QatlibQuantumMeasurement.Papers.LocalSICTomo24
