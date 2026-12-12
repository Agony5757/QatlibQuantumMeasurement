module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! # The ideal pointwise time-bin measurement density

This is the two-coordinate model of Sedziak-Kacprowicz, Czerwinski, and Kolenderski
(arXiv:2003.11981v1, Sec. II.A, Eqs. (11)–(13)). The pulse argument is the
already propagated envelope (u_L). The pointwise trace is a density weight.
The integrated normalization in Eq. (14) and the timing-jitter convolution in
Eq. (16) require separate hypotheses and proofs. -/

@[expose] public section

open scoped ComplexOrder

namespace QatlibQuantumMeasurement.Papers.TimeBin20

/-- At time `t`, the two shifted pulse amplitudes at separation `τ`. -/
public noncomputable def detectorAmplitudes (pulse : ℝ → ℂ) (τ t : ℝ) (i : Fin 2) : ℂ :=
  if i = 0 then pulse (t + τ / 2) else pulse (t - τ / 2)

/-- The ideal detector weight `μ(t)` as a sum of two squared pulse magnitudes. -/
public noncomputable def detectorWeight (pulse : ℝ → ℂ) (τ t : ℝ) : ℝ :=
  Complex.normSq (pulse (t + τ / 2)) + Complex.normSq (pulse (t - τ / 2))

/-- The unnormalized outer product representing the ideal detection density. -/
public noncomputable def detectionDensity (pulse : ℝ → ℂ) (τ t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.vecMulVec (detectorAmplitudes pulse τ t) (star (detectorAmplitudes pulse τ t))

/-- The pointwise density is positive semidefinite, has rank at most one, and
has trace equal to the sum of the squared magnitudes of the shifted envelopes. -/
public theorem pointwise_density (pulse : ℝ → ℂ) (τ t : ℝ) :
    (detectionDensity pulse τ t).PosSemidef ∧
      (detectionDensity pulse τ t).rank ≤ 1 ∧
      (detectionDensity pulse τ t).trace = (detectorWeight pulse τ t : ℂ) := by
  let v := detectorAmplitudes pulse τ t
  refine ⟨Matrix.posSemidef_vecMulVec_self_star v, Matrix.rank_vecMulVec_le v (star v), ?_⟩
  rw [detectionDensity, Matrix.trace_vecMulVec]
  simp [dotProduct, Fin.sum_univ_two, detectorAmplitudes, detectorWeight, Complex.mul_conj]

/-- The normalized detection ket at positive weight, as in Eq. (13). -/
public noncomputable def detectorKet (pulse : ℝ → ℂ) (τ t : ℝ) (i : Fin 2) : ℂ :=
  detectorAmplitudes pulse τ t i / (Real.sqrt (detectorWeight pulse τ t) : ℂ)

/-- At positive detector weight, the detector ket has unit squared norm. -/
public theorem detectorKet_normSq (pulse : ℝ → ℂ) (τ t : ℝ)
    (hweight : 0 < detectorWeight pulse τ t) :
    ∑ i, Complex.normSq (detectorKet pulse τ t i) = 1 := by
  simp only [detectorKet, Complex.normSq_div, Complex.normSq_ofReal, Fin.sum_univ_two,
    detectorAmplitudes, ite_eq_left]
  rw [Real.mul_self_sqrt hweight.le, ← add_div]
  exact div_self hweight.ne'

/-- Eq. (11) expresses the density as the weight times the projector onto
the normalized ket when the weight is positive. -/
public theorem density_eq_weighted_ket (pulse : ℝ → ℂ) (τ t : ℝ)
    (hweight : 0 < detectorWeight pulse τ t) :
    detectionDensity pulse τ t =
      (detectorWeight pulse τ t : ℂ) •
        Matrix.vecMulVec (detectorKet pulse τ t) (star (detectorKet pulse τ t)) := by
  have hroot : (Real.sqrt (detectorWeight pulse τ t) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 hweight).ne'
  have hsq : (Real.sqrt (detectorWeight pulse τ t) : ℂ) ^ 2 =
      (detectorWeight pulse τ t : ℂ) := by
    exact_mod_cast Real.sq_sqrt hweight.le
  ext i j
  simp only [detectionDensity, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.smul_apply,
    smul_eq_mul, detectorKet, star_div₀, Complex.star_def, Complex.conj_ofReal]
  rw [← hsq]
  field_simp

end QatlibQuantumMeasurement.Papers.TimeBin20
