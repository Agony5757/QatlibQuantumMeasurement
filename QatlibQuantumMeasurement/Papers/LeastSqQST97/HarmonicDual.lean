module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

/-!
# Least-squares dual functions for a harmonic diagonal

Finite harmonic blocks of arXiv:quant-ph/9703026v1, Eqs. (6)–(11).
-/

namespace QatlibQuantumMeasurement.Papers.LeastSqQST97

open MeasureTheory Matrix

variable {N : ℕ}

/-- The products of position wavefunctions in Eq. (10). -/
public def harmonicPair (ψ : ℕ → ℝ → ℝ) (k : ℕ) (l : Fin N) (x : ℝ) : ℝ :=
  ψ (l.val + k) x * ψ l x

/-- The Gram matrix of the truncated family in Eq. (9). -/
public noncomputable def harmonicGram (ψ : ℕ → ℝ → ℝ) (k : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  .of fun l m => ∫ x, harmonicPair ψ k l x * harmonicPair ψ k m x

/-- The real least-squares kernel in Eq. (8). -/
public noncomputable def harmonicKernel (ψ : ℕ → ℝ → ℝ) (k : ℕ) (n : Fin N) (x : ℝ) : ℝ :=
  ∑ l, ((harmonicGram (N := N) ψ k)⁻¹ n l) * harmonicPair ψ k l x

/-- The finite harmonic Fourier block in Eq. (6). -/
public def harmonicFourierBlock (ψ : ℕ → ℝ → ℝ) (ρ : ℕ → ℕ → ℂ)
    (N k : ℕ) (x : ℝ) : ℂ :=
  ∑ l : Fin N, (harmonicPair ψ k l x : ℂ) * ρ (l.val + k) l

private theorem kernel_mul_pair (ψ : ℕ → ℝ → ℝ) (k : ℕ) (n m : Fin N) (x : ℝ) :
    harmonicKernel ψ k n x * harmonicPair ψ k m x =
      ∑ l, ((harmonicGram (N := N) ψ k)⁻¹ n l) *
        (harmonicPair ψ k l x * harmonicPair ψ k m x) := by
  simp only [harmonicKernel, Finset.sum_mul, mul_assoc]

private theorem kernel_pair_integrable (ψ : ℕ → ℝ → ℝ) (k : ℕ)
    (h : ∀ l m : Fin N, Integrable fun x => harmonicPair ψ k l x * harmonicPair ψ k m x)
    (n m : Fin N) :
    Integrable fun x => harmonicKernel ψ k n x * harmonicPair ψ k m x := by
  simp_rw [kernel_mul_pair]
  exact integrable_finsetSum _ fun l _ => (h l m).const_mul _

/-- The real duality identity Eq. (11), provided the Gram matrix is invertible. -/
public theorem harmonic_dual (ψ : ℕ → ℝ → ℝ) (k : ℕ)
    (h : ∀ l m : Fin N, Integrable fun x => harmonicPair ψ k l x * harmonicPair ψ k m x)
    (hdet : IsUnit (harmonicGram (N := N) ψ k).det) (n m : Fin N) :
    (∫ x, harmonicKernel ψ k n x * harmonicPair ψ k m x) =
      (1 : Matrix (Fin N) (Fin N) ℝ) n m := by
  simp_rw [kernel_mul_pair]
  rw [integral_finsetSum _ (fun l _ => (h l m).const_mul _)]
  simp_rw [integral_const_mul]
  change ((harmonicGram (N := N) ψ k)⁻¹ * harmonicGram (N := N) ψ k) n m = _
  rw [Matrix.nonsing_inv_mul _ hdet]

/-- Eq. (7) recovers the original complex density entry from the Fourier block
of Eq. (6) when the harmonic block is finitely supported. -/
public theorem harmonic_reconstruct (ψ : ℕ → ℝ → ℝ) (ρ : ℕ → ℕ → ℂ) (k : ℕ)
    (h : ∀ l m : Fin N, Integrable fun x => harmonicPair ψ k l x * harmonicPair ψ k m x)
    (hdet : IsUnit (harmonicGram (N := N) ψ k).det) (n : Fin N) :
    (∫ x, (harmonicKernel ψ k n x : ℂ) * harmonicFourierBlock ψ ρ N k x) =
      ρ (n.val + k) n := by
  have hs : ∀ (m : Fin N), Integrable fun x =>
      ((harmonicKernel ψ k n x * harmonicPair ψ k m x : ℝ) : ℂ) * ρ (m.val + k) m :=
    fun m => (kernel_pair_integrable ψ k h n m).ofReal.mul_const _
  simp_rw [harmonicFourierBlock, Finset.mul_sum, ← mul_assoc, ← Complex.ofReal_mul]
  rw [integral_finsetSum _ fun m _ => hs m]
  simp_rw [integral_mul_const, integral_complex_ofReal, harmonic_dual ψ k h hdet]
  rw [Finset.sum_eq_single n]
  · simp
  · intro m _ hne
    simp [Ne.symm hne]
  · simp

end QatlibQuantumMeasurement.Papers.LeastSqQST97
