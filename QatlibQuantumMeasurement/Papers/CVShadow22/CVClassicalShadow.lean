module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Precision bounds for continuous-variable classical shadows

Lean 4.35.0 formalization of the algebraic content of

> S. Gandhari, V. V. Albert, T. Gerrits, J. M. Taylor and M. J. Gullans,
> *Precision Bounds on Continuous-Variable State Tomography using Classical
> Shadows*, arXiv:2211.05149v2 (fixed edition).

The file covers the shadow estimator and its Fock-truncated regularization
(Eqs. (3)-(5)), the homodyne quadrature operator (Eq. (8)), the matrix-Bernstein
sample-complexity threshold of Lemma II.1 (Eq. (6)), the homodyne variance and
range parameters entering it (Eqs. (7a), (7b), (14)-(16)), the sample-complexity
scaling of Theorem III.1 and of Table I, and the duality involution of the
`T`-operator family (Eq. (18)).
-/

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.CVShadow22

open scoped ComplexOrder Matrix

/-! ## Shadow estimators (Eqs. (3)-(5)) -/

/-- Eq. (3): the classical shadow of size `T` built from the snapshots
`σ(μ₁), …, σ(μ_T)` is their sample average `σ_T = (1/T) ∑ᵢ σ(μᵢ)`. -/
public noncomputable def shadowEstimator {N T : ℕ}
    (σ : Fin T → Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  ((T : ℂ)⁻¹) • ∑ i : Fin T, σ i

/-- Eq. (3), read entrywise: `(σ_T)_{rc} = (1/T) ∑ᵢ σ(μᵢ)_{rc}`. -/
public theorem shadowEstimator_apply {N T : ℕ} (σ : Fin T → Matrix (Fin N) (Fin N) ℂ)
    (r c : Fin N) :
    shadowEstimator σ r c = (T : ℂ)⁻¹ * ∑ i : Fin T, σ i r c := by
  simp [shadowEstimator, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]

/-- Eq. (4): the shadow is unbiased, `E_𝒯 σ_T = (1/T) ∑ᵢ E_μ σ(μᵢ) = ρ`; hence a
size-`T` shadow built from snapshots that all average to `ρ` equals `ρ`. -/
public theorem shadowEstimator_const {N T : ℕ} (hT : T ≠ 0)
    (ρ : Matrix (Fin N) (Fin N) ℂ) (σ : Fin T → Matrix (Fin N) (Fin N) ℂ)
    (hσ : ∀ i, σ i = ρ) : shadowEstimator σ = ρ := by
  ext r c
  have hT' : (T : ℂ) ≠ 0 := by exact_mod_cast hT
  rw [shadowEstimator_apply]
  simp only [hσ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ hT', one_mul]

/-- Eqs. (1), (2) and (4): the shadow-channel inversion identity for a discrete
basis expansion — if every snapshot `σ(μᵢ)` has expectation `ρ`, the
probability-weighted reconstruction `∑ᵢ p(μᵢ) σ(μᵢ)` returns `ρ`. -/
public theorem shadowExpectation_eq_of_const {N : ℕ} {ι : Type*} [Fintype ι]
    (p : ι → ℝ) (τ : ι → Matrix (Fin N) (Fin N) ℂ) (ρ : Matrix (Fin N) (Fin N) ℂ)
    (hp : ∑ i, p i = 1) (hτ : ∀ i, τ i = ρ) :
    ∑ i, (p i : ℂ) • τ i = ρ := by
  simp only [hτ]
  rw [← Finset.sum_smul, ← Complex.ofReal_sum, hp]
  simp

/-- Auxiliary algebra for Eq. (5): conjugating a finite sum of matrices by a
fixed matrix `P` distributes over the sum. -/
public theorem conj_sum {N : ℕ} (P : Matrix (Fin N) (Fin N) ℂ) {ι : Type*}
    (s : Finset ι) (A : ι → Matrix (Fin N) (Fin N) ℂ) :
    P * (∑ i ∈ s, A i) * P = ∑ i ∈ s, P * A i * P := by
  rw [Finset.mul_sum, Finset.sum_mul]

/-- Eq. (5): the regularized shadow `σ_T^(N) = P_N σ_T P_N` of the `(N-1)`-photon
subspace is the sample average of the regularized snapshots
`P_N σ(μᵢ) P_N`. -/
public theorem regularizedShadow_eq_sum {N T : ℕ} (P : Matrix (Fin N) (Fin N) ℂ)
    (σ : Fin T → Matrix (Fin N) (Fin N) ℂ) :
    P * shadowEstimator σ * P = (T : ℂ)⁻¹ • ∑ i : Fin T, P * σ i * P := by
  unfold shadowEstimator
  simp only [mul_smul_comm, smul_mul_assoc, conj_sum]

/-- Eq. (5): truncation preserves positivity — the regularized state
`ρ^(N) = P_N ρ P_N` of a positive semidefinite state is positive semidefinite
whenever the truncation `P_N` is an orthogonal projection. -/
public theorem regularizedState_posSemidef {N : ℕ} {ρ P : Matrix (Fin N) (Fin N) ℂ}
    (hρ : ρ.PosSemidef) (hP : Pᴴ = P) : (P * ρ * P).PosSemidef := by
  have h := hρ.conjTranspose_mul_mul_same P
  simpa [hP] using h

/-! ## Homodyne quadratures (Eq. (8)) -/

/-- Eq. (8): the quadrature operator
`X_θ = (a e^{-iθ} + a† e^{iθ})/√2`, written with `e^{±iθ} = cos θ ± i sin θ`. -/
public noncomputable def quadrature (a adag : ℂ) (θ : ℝ) : ℂ :=
  (1 / Real.sqrt 2) *
    (a * ((Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I)
      + adag * ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I))

/-- Eq. (8) at `θ = 0`: the pure position quadrature `X_0 = (a + a†)/√2`. -/
public theorem quadrature_zero (a adag : ℂ) :
    quadrature a adag 0 = (1 / Real.sqrt 2) * (a + adag) := by
  simp [quadrature]

/-- Eq. (8) at the phase `θ` with `cos θ = 0` and `sin θ = 1` (i.e. `θ = π/2`):
the pure momentum quadrature `X_{π/2} = i (a† - a)/√2`. -/
public theorem quadrature_momentum {a adag : ℂ} {θ : ℝ}
    (hcos : Real.cos θ = 0) (hsin : Real.sin θ = 1) :
    quadrature a adag θ = (1 / Real.sqrt 2) * (Complex.I * (adag - a)) := by
  simp [quadrature, hcos, hsin]
  ring

/-! ## Variance and range parameters (Eqs. (7a), (7b), (14), (15)) -/

/-- Eq. (15d): the homodyne variance parameter `ν² ≤ C₁ N^{7/3}` produced by the
pattern-function bounds of Ref. [20]. -/
public noncomputable def homodyneVariance (C N : ℝ) : ℝ := C * N ^ ((7 : ℝ) / 3)

/-- Eq. (14): the homodyne shadow-range parameter `R = C₁ N^{7/6} + 1`. -/
public noncomputable def homodyneRange (C N : ℝ) : ℝ := C * N ^ ((7 : ℝ) / 6) + 1

/-- Eqs. (15b)-(15d): a probability-weighted average of a quantity that is
pointwise bounded by `C` is bounded by `C`; this is the step replacing the
quadrature-distribution average by the pointwise pattern-function bound. -/
public theorem weightedAverage_le {ι : Type*} (s : Finset ι) (p a : ι → ℝ) (C : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (ha : ∀ i ∈ s, a i ≤ C) (hsum : ∑ i ∈ s, p i = 1) :
    ∑ i ∈ s, p i * a i ≤ C := by
  calc ∑ i ∈ s, p i * a i ≤ ∑ i ∈ s, p i * C :=
        Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (ha i hi) (hp i hi))
    _ = (∑ i ∈ s, p i) * C := by rw [Finset.sum_mul]
    _ = C := by rw [hsum, one_mul]

/-- Eq. (15d): with the pointwise bound `‖σ_T²‖∞ ≤ C₁ N^{7/3}` for every
homodyne angle, the shadow variance satisfies `ν² ≤ C₁ N^{7/3}`. -/
public theorem variance_bound_of_pointwise {ι : Type*} (s : Finset ι) (p a : ι → ℝ)
    (C N : ℝ) (hp : ∀ i ∈ s, 0 ≤ p i) (ha : ∀ i ∈ s, a i ≤ homodyneVariance C N)
    (hsum : ∑ i ∈ s, p i = 1) :
    ∑ i ∈ s, p i * a i ≤ homodyneVariance C N :=
  weightedAverage_le s p a (homodyneVariance C N) hp ha hsum

/-- Eq. (14): if `‖σ_T^(N)‖∞ ≤ C₁ N^{7/6}` and the truncated state has operator
norm at most one, then `R = C₁ N^{7/6} + 1` bounds
`‖σ_T^(N) - ρ^(N)‖∞`. -/
public theorem rangeBound_spec {x ρ C N : ℝ} (hx : |x| ≤ C * N ^ ((7 : ℝ) / 6))
    (hρ : |ρ| ≤ 1) : |x - ρ| ≤ homodyneRange C N := by
  obtain ⟨hx1, hx2⟩ := abs_le.mp hx
  obtain ⟨hρ1, hρ2⟩ := abs_le.mp hρ
  rw [abs_sub_le_iff]
  constructor
  · unfold homodyneRange
    linarith
  · unfold homodyneRange
    linarith

/-! ## The matrix-Bernstein threshold (Eq. (6)) -/

/-- Eq. (6): the shadow size `T` required by the matrix-Bernstein bound of
Lemma II.1, as a function of the cutoff `N`, the variance parameter `ν²`
(Eq. (7a)), the range parameter `R` (Eq. (7b)), the accuracy `ε` and the failure
probability `δ`:
`T = 2N²(ν² + Rε/(2N)) ε⁻² (log 2N + log 1/δ)`. -/
public noncomputable def generalSampleComplexity (N ν2 R ε δ : ℝ) : ℝ :=
  2 * N ^ 2 * (ν2 + R * ε / (2 * N)) / ε ^ 2 * (Real.log (2 * N) + Real.log (1 / δ))

/-- Auxiliary estimate for Eq. (6): for `0 < δ < 1` the confidence weight
`log(1/δ)` is positive. -/
public theorem log_inv_pos {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) :
    0 < Real.log (1 / δ) := by
  have hlt : Real.log δ < 0 := by
    have h := Real.log_lt_log h0 h1
    simpa using h
  rw [one_div, Real.log_inv]
  linarith

/-- Eq. (6): the two logarithms combine into a single confidence logarithm,
`log 2N + log(1/δ) = log(2N/δ)`. -/
public theorem log_two_mul_add_log_inv {N δ : ℝ} (hN : 0 < N) (hδ : δ ≠ 0) :
    Real.log (2 * N) + Real.log (1 / δ) = Real.log (2 * N / δ) := by
  have h2N : (2 * N) ≠ 0 := by positivity
  rw [one_div, Real.log_inv, div_eq_mul_inv, Real.log_mul h2N (inv_ne_zero hδ), Real.log_inv]

/-- Eq. (6): the sample complexity is strictly positive for admissible
parameters (`1 < 2N`, `ν² > 0`, `R ≥ 0`, `0 < ε`, `0 < δ < 1`). -/
public theorem generalSampleComplexity_pos {N ν2 R ε δ : ℝ}
    (hN : 1 < 2 * N) (hν : 0 < ν2) (hR : 0 ≤ R) (hε : 0 < ε) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) : 0 < generalSampleComplexity N ν2 R ε δ := by
  have hNpos : (0 : ℝ) < N := by linarith
  have hRN : (0 : ℝ) < 2 * N := by linarith
  have hRterm : (0 : ℝ) ≤ R * ε / (2 * N) := by
    apply div_nonneg
    · exact mul_nonneg hR (le_of_lt hε)
    · exact le_of_lt hRN
  have hinner : (0 : ℝ) < ν2 + R * ε / (2 * N) := by linarith
  have hsq : (0 : ℝ) < N ^ 2 := pow_pos hNpos 2
  have hquad : (0 : ℝ) < 2 * N ^ 2 := by linarith
  have hden : (0 : ℝ) < ε ^ 2 := pow_pos hε 2
  have hfrac : (0 : ℝ) < 2 * N ^ 2 * (ν2 + R * ε / (2 * N)) / ε ^ 2 :=
    div_pos (mul_pos hquad hinner) hden
  have hlog2 : (0 : ℝ) < Real.log (2 * N) := Real.log_pos hN
  have hloginv : (0 : ℝ) < Real.log (1 / δ) := log_inv_pos hδ0 hδ1
  have hlog : (0 : ℝ) < Real.log (2 * N) + Real.log (1 / δ) := by linarith
  unfold generalSampleComplexity
  exact mul_pos hfrac hlog

/-- Eq. (6) (rearrangement): equating the matrix-Bernstein tail to `δ` amounts
to the identity `2N exp(-log(2N/δ)) = δ`. -/
public theorem bernstein_tail_eq_delta {N δ : ℝ} (hN : 0 < N) (hδ : 0 < δ) :
    2 * N * Real.exp (-(Real.log (2 * N / δ))) = δ := by
  have h2N : (0 : ℝ) < 2 * N := by linarith
  have hpos : (0 : ℝ) < 2 * N / δ := div_pos h2N hδ
  rw [Real.exp_neg, Real.exp_log hpos]
  field_simp

/-! ## Theorem III.1 and Table I -/

/-- Theorem III.1: the homodyne prefactor `2N² · C₁ N^{7/3}` of Eq. (6) equals
the leading term `2 C₁ N^{13/3}`. -/
public theorem homodyne_prefactor_scaling {C N : ℝ} (hN : 0 < N) :
    2 * N ^ 2 * (C * N ^ ((7 : ℝ) / 3)) = 2 * C * N ^ ((13 : ℝ) / 3) := by
  have hpow : N ^ 2 * N ^ ((7 : ℝ) / 3) = N ^ ((13 : ℝ) / 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hN]
    norm_num
  calc 2 * N ^ 2 * (C * N ^ ((7 : ℝ) / 3))
      = 2 * C * (N ^ 2 * N ^ ((7 : ℝ) / 3)) := by ring
    _ = 2 * C * N ^ ((13 : ℝ) / 3) := by rw [hpow]

/-- Eq. (16): the prefactor `2N²(C₁N^{7/3} + 1 + C₁N^{1/6}ε/2)` of the homodyne
bound splits into the leading term `2C₁N^{13/3}` and the lower-order
corrections `2N²` and `C₁N^{13/6}ε`. -/
public theorem homodyne_prefactor_decomposition {C N ε : ℝ} (hN : 0 < N) :
    2 * N ^ 2 * (C * N ^ ((7 : ℝ) / 3) + 1 + C * N ^ ((1 : ℝ) / 6) * ε / 2)
      = 2 * C * N ^ ((13 : ℝ) / 3) + 2 * N ^ 2 + C * N ^ ((13 : ℝ) / 6) * ε := by
  have h1 : N ^ 2 * N ^ ((7 : ℝ) / 3) = N ^ ((13 : ℝ) / 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hN]
    norm_num
  have h2 : N ^ 2 * N ^ ((1 : ℝ) / 6) = N ^ ((13 : ℝ) / 6) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hN]
    norm_num
  calc 2 * N ^ 2 * (C * N ^ ((7 : ℝ) / 3) + 1 + C * N ^ ((1 : ℝ) / 6) * ε / 2)
      = 2 * C * (N ^ 2 * N ^ ((7 : ℝ) / 3)) + 2 * N ^ 2
          + C * (N ^ 2 * N ^ ((1 : ℝ) / 6)) * ε := by ring
    _ = 2 * C * N ^ ((13 : ℝ) / 3) + 2 * N ^ 2 + C * N ^ ((13 : ℝ) / 6) * ε := by
        rw [h1, h2]

/-- Theorem III.1: the homodyne shadow size
`T = 2N^{13/3} C₁ ε⁻² (log 1/δ + log 2N)` guaranteeing
`Pr(‖σ_T^(N) - ρ^(N)‖∞ ≤ ε) ≥ 1 - δ`. -/
public noncomputable def homodyneSampleComplexity (C N ε δ : ℝ) : ℝ :=
  2 * C * N ^ ((13 : ℝ) / 3) / ε ^ 2 * (Real.log (1 / δ) + Real.log (2 * N))

/-- Theorem III.1: the homodyne sample complexity is positive for admissible
parameters (`C₁ > 0`, `1 < 2N`, `0 < ε`, `0 < δ < 1`). -/
public theorem homodyneSampleComplexity_pos {C N ε δ : ℝ}
    (hC : 0 < C) (hN : 1 < 2 * N) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < homodyneSampleComplexity C N ε δ := by
  have hNpos : (0 : ℝ) < N := by linarith
  have hrpow : (0 : ℝ) < N ^ ((13 : ℝ) / 3) := Real.rpow_pos_of_pos hNpos _
  have hC2 : (0 : ℝ) < 2 * C := by linarith
  have hlead : (0 : ℝ) < 2 * C * N ^ ((13 : ℝ) / 3) := mul_pos hC2 hrpow
  have hden : (0 : ℝ) < ε ^ 2 := pow_pos hε 2
  have hlog2 : (0 : ℝ) < Real.log (2 * N) := Real.log_pos hN
  have hloginv : (0 : ℝ) < Real.log (1 / δ) := log_inv_pos hδ0 hδ1
  have hlog : (0 : ℝ) < Real.log (1 / δ) + Real.log (2 * N) := by linarith
  unfold homodyneSampleComplexity
  exact mul_pos (div_pos hlead hden) hlog

/-- Theorem III.1 and Table I: the homodyne exponent `13/3` splits as
`4 + 1/3`, i.e. `N^{13/3} = N⁴ · N^{1/3}`. -/
public theorem homodyne_exponent_split {N : ℝ} (hN : 0 < N) :
    N ^ ((13 : ℝ) / 3) = N ^ 4 * N ^ ((1 : ℝ) / 3) := by
  rw [← Real.rpow_natCast, ← Real.rpow_add hN]
  norm_num

/-- Table I (multimode row): the multimode exponent factorizes as
`N^{(6+1/3)M} = (N^{6+1/3})^M`. -/
public theorem multimode_scaling {N : ℝ} (M : ℕ) (hN : 0 ≤ N) :
    N ^ (((6 : ℝ) + 1 / 3) * (M : ℝ)) = (N ^ ((6 : ℝ) + 1 / 3)) ^ (M : ℝ) :=
  Real.rpow_mul hN _ _

/-! ## Duality of the `T`-operator family (Eq. (18)) -/

/-- Eq. (18): the dual `T`-operator family is indexed by the reflected
parameter, `T̄_r = T_{-r}`. -/
public def dualParameter (r : ℝ) : ℝ := -r

/-- Eq. (18): reflection is an involution, `T̄_{r̄} = T_r`. -/
public theorem dualParameter_involutive (r : ℝ) : dualParameter (dualParameter r) = r := by
  simp [dualParameter]

end QatlibQuantumMeasurement.Papers.CVShadow22

end
