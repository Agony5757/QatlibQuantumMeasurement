module

public import QatlibQuantumMeasurement.Concepts.Purification
public import QatlibQuantumMeasurement.Papers.LocalSICTomo24.BornNormalize

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.LocalSICTomo24

open Matrix
open scoped Matrix Kronecker ComplexConjugate ComplexOrder

variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K]

/-- The single-layer matrix product of a physical word and a fixed Kraus word. -/
def krausProduct :
    (C : List (K → Bool → Matrix I I ℂ)) →
    (Fin (C.map mpdoTensor).length → K) →
    (Fin (C.map mpdoTensor).length → Bool) → Matrix I I ℂ
  | [], _, _ => 1
  | A :: C, k, s => A (k ⟨0, Nat.zero_lt_succ _⟩) (s ⟨0, Nat.zero_lt_succ _⟩) *
      krausProduct C (fun i => k i.succ) (fun i => s i.succ)

/-- The purification amplitude matrix obtained by tracing the ordered
single-layer products, with physical words as rows and Kraus words as columns. -/
def mpdoAmplitude (C : List (K → Bool → Matrix I I ℂ)) :
    Matrix (Fin (C.map mpdoTensor).length → Bool) (Fin (C.map mpdoTensor).length → K) ℂ :=
  fun s k => (krausProduct C k s).trace

private theorem densityTransfer_kraus (C : List (K → Bool → Matrix I I ℂ))
    (s t : Fin (C.map mpdoTensor).length → Bool) :
    densityTransfer (C.map mpdoTensor) (fun i => (s i, t i)) =
      ∑ k : Fin (C.map mpdoTensor).length → K,
        krausProduct C k s ⊗ₖ (krausProduct C k t).map conj := by
  induction C with
  | nil =>
      let : Unique (Fin 0 → K) := Pi.uniqueOfIsEmpty _
      have hmap : (1 : Matrix I I ℂ).map conj = 1 :=
        Matrix.map_one conj (map_zero _) (map_one _)
      change (1 : Matrix (I × I) (I × I) ℂ) =
        ∑ k : Fin 0 → K, krausProduct [] k s ⊗ₖ (krausProduct [] k t).map conj
      simp [krausProduct, hmap]
  | cons A C ih =>
      change (Fin ((C.map mpdoTensor).length + 1) → Bool) at s t
      let f (k : Fin ((C.map mpdoTensor).length + 1) → K) :=
        krausProduct (A :: C) k s ⊗ₖ (krausProduct (A :: C) k t).map conj
      let e : (K × (Fin (C.map mpdoTensor).length → K)) ≃
          (Fin ((C.map mpdoTensor).length + 1) → K) := Fin.consEquiv (fun _ => K)
      have hsum := Fintype.sum_equiv e (fun z => f (Fin.cons z.1 z.2)) f (by
        rintro ⟨k, z⟩
        rfl)
      rw [Fintype.sum_prod_type] at hsum
      trans (∑ k : K, ∑ z : Fin (C.map mpdoTensor).length → K, f (Fin.cons k z))
      · change mpdoTensor A (s 0) (t 0) *
          densityTransfer (C.map mpdoTensor) (fun i => (s i.succ, t i.succ)) = _
        rw [ih, mpdoTensor, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [← Matrix.mul_kronecker_mul, ← Matrix.map_mul]
        simp [f, krausProduct]
      · exact hsum

/-- The Eq. (5) global density matrix is the reduced density of its Kraus
amplitude matrix, using the same periodic trace contraction as Eq. (4). -/
theorem mpdo_density_eq_reduced (C : List (K → Bool → Matrix I I ℂ)) :
    densityOperator (C.map mpdoTensor) = Concepts.Purification.reducedDensity (mpdoAmplitude C) := by
  ext s t
  change (densityTransfer (C.map mpdoTensor) (fun i => (s i, t i))).trace = _
  rw [densityTransfer_kraus, Matrix.trace_sum]
  simp only [Concepts.Purification.reducedDensity, Matrix.mul_apply, Matrix.conjTranspose_apply,
    mpdoAmplitude, Matrix.trace_kronecker, ← AddMonoidHom.map_trace, Complex.star_def]

/-- The physical MPDO ansatz in Eq. (5) gives a positive semidefinite
global state before dividing by its trace. -/
theorem mpdo_density_posSemidef (C : List (K → Bool → Matrix I I ℂ)) :
    (densityOperator (C.map mpdoTensor)).PosSemidef := by
  rw [mpdo_density_eq_reduced]
  exact Concepts.Purification.reducedDensity_posSemidef _

/-- The global MPDO trace equals the squared norm of its purification
amplitudes and is thereby real. -/
theorem mpdo_densityTrace_amplitudes (C : List (K → Bool → Matrix I I ℂ)) :
    (densityOperator (C.map mpdoTensor)).trace =
      (↑(∑ s, ∑ k, Complex.normSq (mpdoAmplitude C s k)) : ℂ) := by
  rw [mpdo_density_eq_reduced, Concepts.Purification.trace_reducedDensity]

/-- A product SIC effect is positive semidefinite, by factoring its
coefficients into a single amplitude column and its adjoint. -/
theorem wordEffect_posSemidef {n : ℕ} (w : Fin n → Fin 4) : (wordEffect w).PosSemidef := by
  let r : ℝ := ∏ i, sicScale (w i)
  let a (s : Fin n → Bool) : ℂ := ∏ i, sicAmplitude (w i) (s i)
  have hr : 0 ≤ r := Finset.prod_nonneg fun i _ => by
    unfold sicScale
    split <;> norm_num
  have hsq : (Real.sqrt r : ℂ) * (Real.sqrt r : ℂ) = (r : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hr
  let ψ : Matrix (Fin n → Bool) Unit ℂ := fun t _ => (Real.sqrt r : ℂ) * conj (a t)
  have heq : wordEffect w = Concepts.Purification.reducedDensity ψ := by
    ext t s
    have hw : wordEffect w t s = (r : ℂ) * (a s * conj (a t)) := by
      simp only [wordEffect, sicWeight_factor, Finset.prod_mul_distrib,
        r, a, Complex.ofReal_prod, map_prod]
    rw [hw]
    change (r : ℂ) * (a s * conj (a t)) = (ψ * ψᴴ) t s
    rw [Matrix.mul_apply, Fintype.sum_unique, Matrix.conjTranspose_apply]
    simp only [ψ, Complex.star_def, map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
    rw [← hsq]
    ring
  rw [heq]
  exact Concepts.Purification.reducedDensity_posSemidef _

/-- The complex Born trace for the physical MPDO and its product SIC effect
has zero imaginary part. -/
theorem mpdo_born_im_zero (C : List (K → Bool → Matrix I I ℂ))
    (w : Fin (C.map mpdoTensor).length → Fin 4) :
    (densityOperator (C.map mpdoTensor) * wordEffect w).trace.im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  change star (densityOperator (C.map mpdoTensor) * wordEffect w).trace = _
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
    (mpdo_density_posSemidef C).1.eq, (wordEffect_posSemidef w).1.eq, Matrix.trace_mul_comm]

end QatlibQuantumMeasurement.Papers.LocalSICTomo24
