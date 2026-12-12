module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

open scoped Matrix

/-!
# Quantum state interferography (2002.07446v1)

Formalized algebraic core of the qubit interferography scheme of Sahoo, Chakraborti,
Pati and Sinha.  The file records the Bloch-coordinate density matrix (1), the
spin-ladder and projector expectations (2)-(3), the fringe intensity (6), its phase
average (7), the visibility (8), the fringe-model contrast (9), and the single-setup
reconstruction identities.  The qudit polar parameterization (10) and the recursive
extraction formulas (16)-(17) are also formalized.
-/

namespace QatlibQuantumMeasurement.Papers.InterferoQST20

@[expose] public section

/-- The Pauli lowering operator `σ₋ = (σx - i σy)/2 = |1⟩⟨0|`. -/
public def sigmaMinus : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 0; 1, 0]

/-- The Pauli raising operator `σ₊ = (σx + i σy)/2 = |0⟩⟨1|`. -/
public def sigmaPlus : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; 0, 0]

/-- The projector `Π₀ = |0⟩⟨0|` of Eq. (3). -/
public def projZero : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, 0]

/-- Qubit density matrix (1) in Bloch coordinates, written with the phase factor
`u = exp (-i φ)`; the entries are `cos²(θ/2)`, `(mu/2) u sin θ`,
`(mu/2) (star u) sin θ` and `sin²(θ/2)`. -/
public noncomputable def blochDensityMatrix (theta mu : ℝ) (u : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.cos (theta / 2) : ℂ) ^ 2, ((mu : ℂ) / 2) * u * (Real.sin theta : ℂ);
     ((mu : ℂ) / 2) * star u * (Real.sin theta : ℂ), (Real.sin (theta / 2) : ℂ) ^ 2]

/-- Eq. (1): the Bloch-coordinate qubit density matrix has unit trace, `Tr ρ = 1`. -/
public theorem trace_blochDensityMatrix (theta mu : ℝ) (u : ℂ) :
    (blochDensityMatrix theta mu u).trace = 1 := by
  simp [blochDensityMatrix, Matrix.trace, Fin.sum_univ_two]

/-- Eq. (2) for `σ₋`: `Tr (ρ σ₋) = (mu/2) u sin θ`, i.e. `(1/2) exp (-i φ) mu sin θ`
with `u = exp (-i φ)`. -/
public theorem trace_mul_sigmaMinus (theta mu : ℝ) (u : ℂ) :
    (blochDensityMatrix theta mu u * sigmaMinus).trace
      = ((mu : ℂ) / 2) * u * (Real.sin theta : ℂ) := by
  simp [blochDensityMatrix, sigmaMinus, Matrix.trace, Fin.sum_univ_two]

/-- Eq. (2) for `σ₊`: `Tr (ρ σ₊) = (mu/2) (star u) sin θ`, i.e. `(1/2) exp (i φ) mu sin θ`
with `u = exp (-i φ)`. -/
public theorem trace_mul_sigmaPlus (theta mu : ℝ) (u : ℂ) :
    (blochDensityMatrix theta mu u * sigmaPlus).trace
      = ((mu : ℂ) / 2) * star u * (Real.sin theta : ℂ) := by
  simp [blochDensityMatrix, sigmaPlus, Matrix.trace, Fin.sum_univ_two]

/-- Eq. (3): `Tr (ρ Π₀) = cos²(θ/2)`, the expectation value of `Π₀`. -/
public theorem trace_mul_projZero (theta mu : ℝ) (u : ℂ) :
    (blochDensityMatrix theta mu u * projZero).trace
      = (Real.cos (theta / 2) : ℂ) ^ 2 := by
  simp [blochDensityMatrix, projZero, Matrix.trace, Fin.sum_univ_two]

/-- Eq. (6): detector intensity of the interferogram as a function of the relative
phase `phase`, for a qubit with Bloch angle `theta`, coherence `mu` and azimuth `phi`. -/
public noncomputable def intensity (theta mu phi phase : ℝ) : ℝ :=
  (1 / 8) * (3 + Real.cos theta + 2 * mu * Real.sin theta * Real.cos (phase - phi))

/-- Eq. (7): the phase-averaged intensity `Ī = (3 + cos θ)/8`. -/
public noncomputable def phaseAveragedIntensity (theta : ℝ) : ℝ :=
  (1 / 8) * (3 + Real.cos theta)

/-- Eq. (8): the fringe visibility `V = 2 mu sin θ / (3 + cos θ)`. -/
public noncomputable def visibility (theta mu : ℝ) : ℝ :=
  2 * mu * Real.sin theta / (3 + Real.cos theta)

/-- Eq. (9): the oscillating factor `A (1 + v cos t)` of the fitted fringe model, with
`t = k x + φ` the fringe phase. -/
public noncomputable def fringeOscillation (A v t : ℝ) : ℝ :=
  A * (1 + v * Real.cos t)

/-- Eq. (5): for a pure state (`mu = 1`) the fringe intensity takes the form
`(1/4)(1 + Π₀ + 2 |σ₋| cos (arg σ₋ + phase))`, with `⟨Π₀⟩ = cos²(θ/2)`,
`|⟨σ₋⟩| = sin θ / 2` and `arg ⟨σ₋⟩ = -φ`. -/
public theorem intensity_pure (theta phi phase : ℝ) :
    intensity theta 1 phi phase
      = (1 / 4) * (1 + Real.cos (theta / 2) ^ 2
          + 2 * (Real.sin theta / 2) * Real.cos (phase - phi)) := by
  have h2 : 2 * Real.cos (theta / 2) ^ 2 = 1 + Real.cos theta := by
    have h := Real.cos_two_mul (theta / 2)
    rw [show 2 * (theta / 2) = theta by ring] at h
    linarith
  unfold intensity
  linarith

/-- Eq. (7): averaging the interferogram at two phases half a period apart removes the
fringe term and gives `Ī = (3 + cos θ)/8`. -/
public theorem phaseAverage_eq_pair_mean (theta mu phi phase : ℝ) :
    (intensity theta mu phi phase + intensity theta mu phi (phase + Real.pi)) / 2
      = phaseAveragedIntensity theta := by
  have h : phase + Real.pi - phi = (phase - phi) + Real.pi := by ring
  unfold intensity phaseAveragedIntensity
  rw [h, Real.cos_add_pi]
  ring

/-- Eq. (6) at `phase = phi`: the fringe maximum is `Ī + mu sin θ / 4`. -/
public theorem intensity_peak (theta mu phi : ℝ) :
    intensity theta mu phi phi
      = phaseAveragedIntensity theta + mu * Real.sin theta / 4 := by
  unfold intensity phaseAveragedIntensity
  rw [sub_self, Real.cos_zero]
  ring

/-- Eq. (6) at `phase = phi + π`: the fringe minimum is `Ī - mu sin θ / 4`. -/
public theorem intensity_trough (theta mu phi : ℝ) :
    intensity theta mu phi (phi + Real.pi)
      = phaseAveragedIntensity theta - mu * Real.sin theta / 4 := by
  have h : phi + Real.pi - phi = Real.pi := by ring
  unfold intensity phaseAveragedIntensity
  rw [h, Real.cos_pi]
  ring

/-- Eq. (8): the visibility `V` equals the fringe contrast
`(I_max - I_min)/(I_max + I_min)`. -/
public theorem visibility_eq_contrast (theta mu phi : ℝ)
    (hden : 3 + Real.cos theta ≠ 0) :
    (intensity theta mu phi phi - intensity theta mu phi (phi + Real.pi)) /
        (intensity theta mu phi phi + intensity theta mu phi (phi + Real.pi))
      = visibility theta mu := by
  have h1 : intensity theta mu phi phi - intensity theta mu phi (phi + Real.pi)
      = mu * Real.sin theta / 2 := by
    rw [intensity_peak, intensity_trough]
    ring
  have h2 : intensity theta mu phi phi + intensity theta mu phi (phi + Real.pi)
      = (3 + Real.cos theta) / 4 := by
    rw [intensity_peak, intensity_trough]
    unfold phaseAveragedIntensity
    ring
  rw [h1, h2]
  unfold visibility
  field_simp [hden]
  ring

/-- Eq. (8): the visibility is nonnegative when `mu ≥ 0` and `sin θ ≥ 0`. -/
public theorem visibility_nonneg (theta mu : ℝ) (hmu : 0 ≤ mu)
    (hsin : 0 ≤ Real.sin theta) : 0 ≤ visibility theta mu := by
  have hden : 0 < 3 + Real.cos theta := by
    have h := Real.neg_one_le_cos theta
    linarith
  have hnum : 0 ≤ 2 * mu * Real.sin theta :=
    mul_nonneg (mul_nonneg (by norm_num) hmu) hsin
  unfold visibility
  exact div_nonneg hnum (le_of_lt hden)

/-- Eq. (8): for `0 ≤ mu ≤ 1` the visibility is at most one. -/
public theorem visibility_le_one (theta mu : ℝ) (hmu0 : 0 ≤ mu) (hmu1 : mu ≤ 1) :
    visibility theta mu ≤ 1 := by
  have hden : 0 < 3 + Real.cos theta := by
    have h := Real.neg_one_le_cos theta
    linarith
  unfold visibility
  rw [div_le_iff₀ hden]
  rcases le_or_gt 0 (Real.sin theta) with hsin | hsin
  · have h1 : mu * Real.sin theta ≤ 1 := by
      have h2 := mul_le_mul hmu1 (Real.sin_le_one theta) hsin
        (by norm_num : (0 : ℝ) ≤ 1)
      simpa using h2
    nlinarith [Real.neg_one_le_cos theta]
  · have h1 : mu * Real.sin theta ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hmu0 (le_of_lt hsin)
    linarith [Real.neg_one_le_cos theta]

/-- Eq. (7) inverted: `cos θ = 8 Ī - 3`. -/
public theorem cos_theta_eq_eight_mul (theta : ℝ) :
    Real.cos theta = 8 * phaseAveragedIntensity theta - 3 := by
  unfold phaseAveragedIntensity
  ring

/-- Eq. (7): for `θ ∈ [0, π]` the single-setup estimate `arccos (8 Ī - 3)` recovers the
Bloch angle `θ`. -/
public theorem theta_reconstruction (theta : ℝ) (h0 : 0 ≤ theta)
    (h1 : theta ≤ Real.pi) :
    Real.arccos (8 * phaseAveragedIntensity theta - 3) = theta := by
  have h : 8 * phaseAveragedIntensity theta - 3 = Real.cos theta := by
    unfold phaseAveragedIntensity
    ring
  rw [h, Real.arccos_cos h0 h1]

/-- Eq. (8) inverted: `mu = V (3 + cos θ) / (2 sin θ)`. -/
public theorem mu_reconstruction (theta mu : ℝ) (hsin : Real.sin theta ≠ 0) :
    visibility theta mu * (3 + Real.cos theta) / (2 * Real.sin theta) = mu := by
  have hden : 3 + Real.cos theta ≠ 0 := by
    have h := Real.neg_one_le_cos theta
    intro hzero
    linarith
  have hsin2 : 2 * Real.sin theta ≠ 0 := mul_ne_zero (by norm_num) hsin
  unfold visibility
  field_simp [hsin, hsin2, hden]

/-- Eq. (6): with `mu ≥ 0` and `sin θ ≥ 0` the intensity is maximal at `phase = phi`,
so the observed phase shift is `Φ = φ`. -/
public theorem intensity_le_peak (theta mu phi phase : ℝ) (hmu : 0 ≤ mu)
    (hsin : 0 ≤ Real.sin theta) :
    intensity theta mu phi phase ≤ intensity theta mu phi phi := by
  have hcoef : 0 ≤ 2 * mu * Real.sin theta :=
    mul_nonneg (mul_nonneg (by norm_num) hmu) hsin
  have hcos : Real.cos (phase - phi) ≤ 1 := Real.cos_le_one _
  have h1 : 2 * mu * Real.sin theta * Real.cos (phase - phi)
      ≤ 2 * mu * Real.sin theta * 1 :=
    mul_le_mul_of_nonneg_left hcos hcoef
  unfold intensity
  rw [sub_self, Real.cos_zero]
  linarith

/-- Eq. (6): when `mu sin θ > 0`, the intensity equals its peak value exactly when
`cos (phase - phi) = 1`, i.e. at the phase shift `Φ = φ`. -/
public theorem intensity_eq_peak_iff (theta mu phi phase : ℝ)
    (hpos : 0 < mu * Real.sin theta) :
    intensity theta mu phi phase = intensity theta mu phi phi ↔
      Real.cos (phase - phi) = 1 := by
  have hcoef : 2 * mu * Real.sin theta ≠ 0 := by
    have h2 : 0 < 2 * mu * Real.sin theta := by linarith
    exact ne_of_gt h2
  unfold intensity
  rw [sub_self, Real.cos_zero]
  constructor
  · intro h
    have h2 : 2 * mu * Real.sin theta * Real.cos (phase - phi)
        = 2 * mu * Real.sin theta * 1 := by
      linarith
    exact mul_left_cancel₀ hcoef h2
  · intro h
    rw [h]

/-- Eq. (9): the oscillating factor `A (1 + v cos t)` has contrast `v` between
`t = 0` and `t = π`, so the fit parameter `v_f` is the fringe visibility. -/
public theorem fringeOscillation_contrast (A v : ℝ) (hA : A ≠ 0) :
    (fringeOscillation A v 0 - fringeOscillation A v Real.pi) /
        (fringeOscillation A v 0 + fringeOscillation A v Real.pi) = v := by
  unfold fringeOscillation
  rw [Real.cos_zero, Real.cos_pi]
  have hden : A * (1 + v * 1) + A * (1 + v * -1) ≠ 0 := by
    have h : A * (1 + v * 1) + A * (1 + v * -1) = 2 * A := by ring
    rw [h]
    exact mul_ne_zero (by norm_num) hA
  field_simp [hden, hA]
  ring

/-- Eq. (12): the product `ξ(k) = ∏_{j<k} sin²(θ_j/2)` of the qudit recursion. -/
public noncomputable def xi (theta : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range k, Real.sin (theta j / 2) ^ 2

/-- Eq. (12): the recursion `ξ(k+1) = ξ(k) sin²(θ_k/2)` of the normalization factors. -/
public theorem xi_succ (theta : ℕ → ℝ) (k : ℕ) :
    xi theta (k + 1) = xi theta k * Real.sin (theta k / 2) ^ 2 := by
  unfold xi
  rw [Finset.prod_range_succ]

/-- Eq. (12): `ξ(k)` is positive when all `sin(θ_j/2)` are positive. -/
public theorem xi_pos (theta : ℕ → ℝ) (k : ℕ)
    (h : ∀ j, 0 < Real.sin (theta j / 2)) : 0 < xi theta k := by
  unfold xi
  exact Finset.prod_pos (fun j _ => pow_pos (h j) 2)

/-- Eq. (10): the polar-form amplitudes of a `(d+1)`-dimensional pure state,
`a_k = (∏_{j<k} sin(θ_j/2)) cos(θ_k/2)` for `k < d` and `a_d = ∏_{j<d} sin(θ_j/2)`,
satisfy the normalization `∑_{k<d} |a_k|² + |a_d|² = 1`. -/
public theorem qudit_normalization (theta : ℕ → ℝ) (d : ℕ) :
    (∑ k ∈ Finset.range d, xi theta k * Real.cos (theta k / 2) ^ 2) + xi theta d = 1 := by
  have hterm : ∀ k : ℕ, xi theta k * Real.cos (theta k / 2) ^ 2
      = xi theta k - xi theta (k + 1) := by
    intro k
    have htrig : Real.cos (theta k / 2) ^ 2 =
        1 - Real.sin (theta k / 2) ^ 2 := by
      linarith [Real.cos_sq_add_sin_sq (theta k / 2)]
    rw [xi_succ, htrig, mul_sub, mul_one]
  simp_rw [hterm]
  have h0 : xi theta 0 = 1 := by
    unfold xi
    simp
  induction d with
  | zero => simpa using h0
  | succ d ih =>
      rw [Finset.sum_range_succ]
      linarith

/-- Eq. (16): `θ_k = 2 arccos sqrt(P_k / ξ(k))`, where `P_k = ⟨Π₀⟩` in the `k`-th
two-dimensional subspace and the nonnegative square-root branch is selected by
`cos(θ_k/2) ≥ 0`. -/
public theorem theta_k_reconstruction (P xiK theta : ℝ) (hxi : 0 < xiK)
    (hcos : 0 ≤ Real.cos (theta / 2))
    (hP : P = xiK * Real.cos (theta / 2) ^ 2)
    (h0 : 0 ≤ theta) (h1 : theta ≤ Real.pi) :
    2 * Real.arccos (Real.sqrt (P / xiK)) = theta := by
  have hP' : P / xiK = Real.cos (theta / 2) ^ 2 := by
    rw [hP]
    field_simp [ne_of_gt hxi]
  rw [hP', Real.sqrt_sq_eq_abs, abs_of_nonneg hcos,
    Real.arccos_cos (by linarith) (by linarith)]
  ring

/-- Eq. (17): `θ_{k+1} = 2 arccos (2 M_k / (ξ(k) sin θ_k))`, where `M_k` is the
modulus of the ladder-operator expectation
`M_k = (1/2) ξ(k) sin θ_k cos(θ_{k+1}/2)`. -/
public theorem theta_succ_reconstruction (M xiK stheta thetaNext : ℝ)
    (hxi : 0 < xiK) (hsin : 0 < stheta)
    (hM : M = (1 / 2) * xiK * stheta * Real.cos (thetaNext / 2))
    (h0 : 0 ≤ thetaNext) (h1 : thetaNext ≤ Real.pi) :
    2 * Real.arccos (2 * M / (xiK * stheta)) = thetaNext := by
  have hden : xiK * stheta ≠ 0 := mul_ne_zero (ne_of_gt hxi) (ne_of_gt hsin)
  have hM' : 2 * M / (xiK * stheta) = Real.cos (thetaNext / 2) := by
    rw [hM]
    field_simp [hden]
  rw [hM', Real.arccos_cos (by linarith) (by linarith)]
  ring

end

end QatlibQuantumMeasurement.Papers.InterferoQST20
