module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

open scoped Matrix

namespace QatlibQuantumMeasurement.Papers.SelfCalib12

noncomputable section

/-! ## Qubit state and generator parameterization (Eqs. (1)-(6)) -/

/-- The rotation angle `Ω = |v_G| = √(h_c² + h_z²)` of Eq. (6). -/
public def Omega (hc hz : ℝ) : ℝ := Real.sqrt (hc ^ 2 + hz ^ 2)

/-- Normalized generator components `h̃_i = h_i / Ω` of Eqs. (10) and (12). -/
public def hTilde (h Om : ℝ) : ℝ := h / Om

/-- Half-angle cosine `c = cos(Ω/2)` of Eq. (10). -/
public def cHalf (Om : ℝ) : ℝ := Real.cos (Om / 2)

/-- Half-angle sine `s = sin(Ω/2)` of Eq. (10). -/
public def sHalf (Om : ℝ) : ℝ := Real.sin (Om / 2)

/-- The relative phase `β = φ - γ` of Eq. (10). -/
public def beta (phi gam : ℝ) : ℝ := phi - gam

/-- The qubit density matrix of Eq. (1a) in the `σ_z` eigenbasis. -/
public def qubitDensityMatrix (rho00 rho01 rho11 gam : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(rho00 : ℂ), (rho01 : ℂ) * ((Real.cos gam : ℂ) - (Real.sin gam : ℂ) * Complex.I);
     (rho01 : ℂ) * ((Real.cos gam : ℂ) + (Real.sin gam : ℂ) * Complex.I), (rho11 : ℂ)]

/-- Eq. (1a): for real `ρ00, ρ01, ρ11, γ` the matrix `ρ̂` is Hermitian. -/
public theorem qubitDensityMatrix_conjTranspose (rho00 rho01 rho11 gam : ℝ) :
    (qubitDensityMatrix rho00 rho01 rho11 gam)ᴴ = qubitDensityMatrix rho00 rho01 rho11 gam := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qubitDensityMatrix, Matrix.conjTranspose_apply, -Complex.ofReal_cos, -Complex.ofReal_sin,
      sub_eq_add_neg]

/-- Eq. (1a): the trace of `ρ̂` is `ρ00 + ρ11`. -/
public theorem qubitDensityMatrix_trace (rho00 rho01 rho11 gam : ℝ) :
    (Matrix.trace (qubitDensityMatrix rho00 rho01 rho11 gam)).re = rho00 + rho11 := by
  simp [Matrix.trace, Fin.sum_univ_two, qubitDensityMatrix]

/-- With `ρ01 = 0` the phase `γ` drops out of `ρ̂`, matching the remark below Eq. (16)
that the phase is then undefined. -/
public theorem qubitDensityMatrix_rho01_zero (rho00 rho11 gam gam' : ℝ) :
    qubitDensityMatrix rho00 0 rho11 gam = qubitDensityMatrix rho00 0 rho11 gam' := by
  simp [qubitDensityMatrix]

/-! ## Bloch vectors and the positivity bound of Eq. (3) -/

/-- The Bloch vector `v_ρ̂` of Eq. (2a). -/
public def blochRho (rho00 rho01 rho11 gam : ℝ) : Fin 3 → ℝ :=
  ![2 * rho01 * Real.cos gam, 2 * rho01 * Real.sin gam, rho00 - rho11]

/-- The Bloch vector `v_Ĝ` of Eq. (2b). -/
public def blochG (hc hz phi : ℝ) : Fin 3 → ℝ :=
  ![hc * Real.cos phi, hc * Real.sin phi, hz]

/-- Squared Euclidean norm of a three-component Bloch vector. -/
public def normSq3 (v : Fin 3 → ℝ) : ℝ := ∑ i : Fin 3, v i ^ 2

/-- Eq. (2a): squared norm of `v_ρ̂`, with the trigonometric factor kept explicit. -/
public theorem blochRho_normSq_aux (rho00 rho01 rho11 gam : ℝ) :
    normSq3 (blochRho rho00 rho01 rho11 gam)
      = 4 * rho01 ^ 2 * (Real.cos gam ^ 2 + Real.sin gam ^ 2) + (rho00 - rho11) ^ 2 := by
  simp [normSq3, blochRho, Fin.sum_univ_three, -Real.cos_sq_add_sin_sq]
  ring

/-- Eq. (3): `|v_ρ̂|² = 4ρ01² + (ρ00 - ρ11)²`. -/
public theorem blochRho_normSq (rho00 rho01 rho11 gam : ℝ) :
    normSq3 (blochRho rho00 rho01 rho11 gam) = 4 * rho01 ^ 2 + (rho00 - rho11) ^ 2 := by
  rw [blochRho_normSq_aux, Real.cos_sq_add_sin_sq]
  ring

/-- Eq. (2b): squared norm of `v_Ĝ`, with the trigonometric factor kept explicit. -/
public theorem blochG_normSq_aux (hc hz phi : ℝ) :
    normSq3 (blochG hc hz phi) = hc ^ 2 * (Real.cos phi ^ 2 + Real.sin phi ^ 2) + hz ^ 2 := by
  simp [normSq3, blochG, Fin.sum_univ_three, -Real.cos_sq_add_sin_sq]
  ring

/-- Eq. (6): `Ω² = h_c² + h_z²`. -/
public theorem Omega_sq (hc hz : ℝ) : Omega hc hz ^ 2 = hc ^ 2 + hz ^ 2 := by
  have h : 0 ≤ hc ^ 2 + hz ^ 2 := by positivity
  rw [Omega, Real.sq_sqrt h]

/-- Eq. (6): `|v_Ĝ| = Ω = √(h_c² + h_z²)`. -/
public theorem blochG_normSq (hc hz phi : ℝ) :
    normSq3 (blochG hc hz phi) = Omega hc hz ^ 2 := by
  rw [blochG_normSq_aux, Real.cos_sq_add_sin_sq, Omega_sq]
  ring

/-- Eq. (10): the normalized generator components satisfy `h̃_c² + h̃_z² = 1`. -/
public theorem hTilde_sq_add (hc hz : ℝ) (hOm : hc ^ 2 + hz ^ 2 ≠ 0) :
    hTilde hz (Omega hc hz) ^ 2 + hTilde hc (Omega hc hz) ^ 2 = 1 := by
  have hO : Omega hc hz ^ 2 = hc ^ 2 + hz ^ 2 := Omega_sq hc hz
  have hO0 : Omega hc hz ≠ 0 := by
    intro h
    apply hOm
    rw [← hO, h]
    ring
  simp only [hTilde]
  rw [div_pow, div_pow, ← add_div,
    show hz ^ 2 + hc ^ 2 = Omega hc hz ^ 2 by rw [hO]; ring,
    div_self (pow_ne_zero 2 hO0)]

/-- Eq. (10): `c² + s² = 1` for `c = cos(Ω/2)`, `s = sin(Ω/2)`. -/
public theorem cHalf_sq_add_sHalf_sq (Om : ℝ) : cHalf Om ^ 2 + sHalf Om ^ 2 = 1 := by
  simp only [cHalf, sHalf]
  exact Real.cos_sq_add_sin_sq (Om / 2)

/-- Eq. (3) restated through the determinant: the trace bound on the Bloch norm is
equivalent to `ρ00 ρ11 - ρ01² ≥ 0`, the 2×2 positive-semidefiniteness condition. -/
public theorem trace_sq_sub_bloch_normSq (rho00 rho01 rho11 : ℝ) :
    (rho00 + rho11) ^ 2 - (4 * rho01 ^ 2 + (rho00 - rho11) ^ 2)
      = 4 * (rho00 * rho11 - rho01 ^ 2) := by
  ring

/-- Eq. (3): positivity of `ρ̂` (i.e. `ρ00 ρ11 - ρ01² ≥ 0`) implies
`|v_ρ̂|² ≤ tr(ρ̂)²`. -/
public theorem bloch_norm_sq_le_trace_sq (rho00 rho01 rho11 : ℝ)
    (hdet : 0 ≤ rho00 * rho11 - rho01 ^ 2) :
    4 * rho01 ^ 2 + (rho00 - rho11) ^ 2 ≤ (rho00 + rho11) ^ 2 := by
  linarith [trace_sq_sub_bloch_normSq rho00 rho01 rho11, hdet]

/-! ## Measurement operators and their completeness (Eq. (8)) -/

/-- The computational-basis projector `|j⟩⟨j|` on an arbitrary finite-dimensional
space, written as a diagonal matrix. -/
public def basisProjector {n : Type*} [Fintype n] [DecidableEq n] (j : n) :
    Matrix n n ℂ :=
  Matrix.diagonal (fun i => if i = j then (1 : ℂ) else 0)

/-- Eq. (8): the basis projectors `|j⟩⟨j|` resolve the identity in any dimension `d`. -/
public theorem sum_basisProjector {n : Type*} [Fintype n] [DecidableEq n] :
    (∑ j : n, basisProjector j) = (1 : Matrix n n ℂ) := by
  ext i k
  simp only [Matrix.sum_apply, basisProjector, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases h : i = k
  · subst h
    simp
  · simp [h]

/-- Eqs. (8)-(9) in arbitrary dimension: the statistics of the `d` outcomes of any
rotated basis measurement sum to the trace of the (unnormalized) density matrix. -/
public theorem trace_sum_rotatedBasis {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℂ) (hU : U * Uᴴ = 1) (rho : Matrix n n ℂ) :
    ∑ j : n, Matrix.trace (rho * (U * basisProjector j * Uᴴ)) = Matrix.trace rho := by
  have hsum : (∑ j : n, U * basisProjector j * Uᴴ) = (1 : Matrix n n ℂ) := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, sum_basisProjector, Matrix.mul_one, hU]
  rw [← Matrix.trace_sum, ← Matrix.mul_sum, hsum, Matrix.mul_one]

/-- The projector `|0⟩⟨0|` in the two-dimensional computational basis. -/
public def ketBraZero : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]

/-- The projector `|1⟩⟨1|` in the two-dimensional computational basis. -/
public def ketBraOne : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1]

/-- The rotated projector `Π̂_{0ν} = U |0⟩⟨0| U†` of Eq. (8). -/
public def projectorZero (U : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  U * ketBraZero * Uᴴ

/-- The rotated projector `Π̂_{1ν} = U |1⟩⟨1| U†` of Eq. (8). -/
public def projectorOne (U : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  U * ketBraOne * Uᴴ

/-- Eq. (8): for a unitary `U` the two rotated projectors are complete,
`Π̂_{0ν} + Π̂_{1ν} = 1`. -/
public theorem projectorZero_add_projectorOne (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U * Uᴴ = 1) : projectorZero U + projectorOne U = 1 := by
  have hK : ketBraZero + ketBraOne = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ketBraZero, ketBraOne]
  simp only [projectorZero, projectorOne]
  rw [← Matrix.add_mul, ← Matrix.mul_add, hK, Matrix.mul_one, hU]

/-- Eq. (9): the two outcome statistics of a qubit measurement sum to `tr ρ̂₀`. -/
public theorem statistics_complete (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U * Uᴴ = 1)
    (rho : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.trace (rho * projectorZero U) + Matrix.trace (rho * projectorOne U)
      = Matrix.trace rho := by
  rw [← Matrix.trace_add, ← Matrix.mul_add, projectorZero_add_projectorOne U hU,
    Matrix.mul_one]

/-! ## Measurement coefficients of Eqs. (10) and (12) -/

/-- The coefficient `f₀₀ = c² + s² h̃_z²` of Eq. (10a). -/
public def f00 (c s hzT : ℝ) : ℝ := c ^ 2 + s ^ 2 * hzT ^ 2

/-- The coefficient `f₁₁ = s² h̃_c²` of Eq. (10b). -/
public def f11 (s hcT : ℝ) : ℝ := s ^ 2 * hcT ^ 2

/-- The coefficient `f₀₁ = 2 (c sin β + s cos β h̃_z) √f₁₁` of Eq. (10c). -/
public def f01 (c s hcT hzT b : ℝ) : ℝ :=
  2 * (c * Real.sin b + s * Real.cos b * hzT) * Real.sqrt (f11 s hcT)

/-- The coefficient `g₀₀ = s² h̃_c²` of Eq. (12a). -/
public def g00 (s hcT : ℝ) : ℝ := s ^ 2 * hcT ^ 2

/-- The coefficient `g₁₁ = c² + s² h̃_z²` of Eq. (12b). -/
public def g11 (c s hzT : ℝ) : ℝ := c ^ 2 + s ^ 2 * hzT ^ 2

/-- The coefficient `g₀₁ = -2 (c sin β + s cos β h̃_z) √g₀₀` of Eq. (12c). -/
public def g01 (c s hcT hzT b : ℝ) : ℝ :=
  -2 * (c * Real.sin b + s * Real.cos b * hzT) * Real.sqrt (g00 s hcT)

/-- Eqs. (10b) and (12a): `g₀₀ = f₁₁`. -/
public theorem g00_eq_f11 (s hcT : ℝ) : g00 s hcT = f11 s hcT := rfl

/-- Eqs. (10a) and (12b): `g₁₁ = f₀₀`. -/
public theorem g11_eq_f00 (c s hzT : ℝ) : g11 c s hzT = f00 c s hzT := rfl

/-- Eqs. (10c) and (12c): `g₀₁ = -f₀₁`, the relative minus sign of the two
projector outcomes. -/
public theorem g01_eq_neg_f01 (c s hcT hzT b : ℝ) :
    g01 c s hcT hzT b = -f01 c s hcT hzT b := by
  simp only [g01, f01, g00, f11]
  ring

/-- Eqs. (10a)-(10b) together with `c² + s² = 1` and `h̃_z² + h̃_c² = 1` give
`f₀₀ + f₁₁ = 1` (probability conservation for one projector). -/
public theorem f00_add_f11 (c s hcT hzT : ℝ) (hc : c ^ 2 + s ^ 2 = 1)
    (hh : hzT ^ 2 + hcT ^ 2 = 1) : f00 c s hzT + f11 s hcT = 1 := by
  have h1 : s ^ 2 * hzT ^ 2 + s ^ 2 * hcT ^ 2 = s ^ 2 * (hzT ^ 2 + hcT ^ 2) := by ring
  have h2 : s ^ 2 * (hzT ^ 2 + hcT ^ 2) = s ^ 2 := by rw [hh, mul_one]
  simp only [f00, f11]
  linarith

/-- The measurement statistics `n_{0ν}` of Eq. (9), expanded in the real parameters
`(ρ00, ρ01, ρ11, γ)` of Eq. (1a): `n_{0ν} = f₀₀ρ00 + f₁₁ρ11 + 2 f₀₁ ρ01 cos γ`. -/
public def n0Stat (f00 f11 f01 rho00 rho01 rho11 gam : ℝ) : ℝ :=
  f00 * rho00 + f11 * rho11 + f01 * (2 * rho01 * Real.cos gam)

/-- The measurement statistics `n_{1ν}` of Eq. (11), expanded in the real parameters
`(ρ00, ρ01, ρ11, γ)` of Eq. (1a): `n_{1ν} = g₀₀ρ00 + g₁₁ρ11 + 2 g₀₁ ρ01 cos γ`. -/
public def n1Stat (g00 g11 g01 rho00 rho01 rho11 gam : ℝ) : ℝ :=
  g00 * rho00 + g11 * rho11 + g01 * (2 * rho01 * Real.cos gam)

/-- The interference terms of `n_{0ν}` and `n_{1ν}` cancel when `g₀₁ = -f₀₁`,
leaving `(f₀₀ + f₁₁)(ρ00 + ρ11)`. -/
public theorem statistics_sum_aux (a b F rho00 rho01 rho11 gam : ℝ) :
    n0Stat a b F rho00 rho01 rho11 gam + n1Stat b a (-F) rho00 rho01 rho11 gam
      = (a + b) * (rho00 + rho11) := by
  simp only [n0Stat, n1Stat]
  ring

/-- Eqs. (9) and (11): the two outcome statistics sum to `ρ00 + ρ11 = tr ρ̂₀ = N`. -/
public theorem statistics_sum (c s hcT hzT gam phi rho00 rho01 rho11 : ℝ)
    (hc : c ^ 2 + s ^ 2 = 1) (hh : hzT ^ 2 + hcT ^ 2 = 1) :
    n0Stat (f00 c s hzT) (f11 s hcT) (f01 c s hcT hzT (beta phi gam))
        rho00 rho01 rho11 gam
      + n1Stat (g00 s hcT) (g11 c s hzT) (g01 c s hcT hzT (beta phi gam))
        rho00 rho01 rho11 gam
      = rho00 + rho11 := by
  rw [g00_eq_f11, g11_eq_f00, g01_eq_neg_f01, statistics_sum_aux,
    f00_add_f11 c s hcT hzT hc hh]
  ring

/-! ## Gauge invariance of `β = φ - γ` (Eq. (10)) -/

/-- Eq. (10): only the combination `β = φ - γ` enters the coefficients `f₀₁, g₀₁`. -/
public theorem beta_gauge (phi gam phi' gam' : ℝ) (h : phi - gam = phi' - gam') :
    beta phi gam = beta phi' gam' := by
  simpa only [beta] using h

/-- Eq. (10): the simultaneous shift `(φ, γ) ↦ (φ + δ, γ + δ)` leaves `β` invariant,
which is the gauge freedom of the self-calibrating scheme. -/
public theorem gauge_shift_invariant (phi gam delta : ℝ) :
    beta (phi + delta) (gam + delta) = beta phi gam := by
  simp only [beta]
  ring

/-- Eq. (10c): `f₀₁` depends on `φ` and `γ` only through `β = φ - γ`. -/
public theorem f01_gauge (c s hcT hzT phi gam phi' gam' : ℝ)
    (h : phi - gam = phi' - gam') :
    f01 c s hcT hzT (beta phi gam) = f01 c s hcT hzT (beta phi' gam') := by
  rw [beta_gauge phi gam phi' gam' h]

/-- Eq. (12c): `g₀₁` depends on `φ` and `γ` only through `β = φ - γ`. -/
public theorem g01_gauge_invariant (c s hcT hzT phi gam phi' gam' : ℝ)
    (h : phi - gam = phi' - gam') :
    g01 c s hcT hzT (beta phi gam) = g01 c s hcT hzT (beta phi' gam') := by
  rw [beta_gauge phi gam phi' gam' h]

/-! ## Jacobians and the invertibility criterion (Eqs. (13), (16), (20), (24)) -/

/-- The coherence/phase block `∂(n_{1i}, n_{1ii})/∂(ρ01, γ)` of the White et al.
measurement set; its determinant is the Jacobian `J_a` of Eq. (16). -/
public def jacobianABlock (rho01 gam : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos gam, -rho01 * Real.sin gam; Real.sin gam, rho01 * Real.cos gam]

/-- Eq. (16): `J_a = ρ01`. -/
public theorem jacobian_A (rho01 gam : ℝ) : (jacobianABlock rho01 gam).det = rho01 := by
  simp [jacobianABlock, Matrix.det_fin_two]
  calc Real.cos gam * (rho01 * Real.cos gam) + rho01 * Real.sin gam * Real.sin gam
      = rho01 * (Real.cos gam ^ 2 + Real.sin gam ^ 2) := by ring
    _ = rho01 := by rw [Real.cos_sq_add_sin_sq]; ring

/-- Eq. (16): non-zero coherence makes the Jacobian invertible. -/
public theorem jacobian_A_ne_zero (rho01 gam : ℝ) (h : rho01 ≠ 0) :
    (jacobianABlock rho01 gam).det ≠ 0 := by
  rw [jacobian_A]
  exact h

/-- Eq. (16): vanishing coherence makes the Jacobian singular (the phase `γ` becomes
unobservable). -/
public theorem jacobian_A_zero (gam : ℝ) : (jacobianABlock 0 gam).det = 0 := by
  rw [jacobian_A]

/-- The Jacobian `J_b` of Eq. (20). -/
public def jacobianB (rho01 lamc gam : ℝ) : ℝ :=
  64 * rho01 ^ 2 * Real.sin (lamc / 2) ^ 6 * Real.cos (lamc / 2) ^ 4 *
    (Real.sin gam - Real.cos gam)

/-- Eq. (21a): `J_b = 0` when `ρ01 = 0`. -/
public theorem jacobianB_rho01_zero (lamc gam : ℝ) : jacobianB 0 lamc gam = 0 := by
  simp [jacobianB]

/-- Eq. (21b): `J_b = 0` when `λ_c = 0`. -/
public theorem jacobianB_lamc_zero (rho01 gam : ℝ) : jacobianB rho01 0 gam = 0 := by
  simp [jacobianB]

/-- Eq. (21d): `J_b = 0` when `γ = π/4`, where `sin γ = cos γ` makes the two
measurement settings redundant. -/
public theorem jacobianB_gamma_pi_div_four (rho01 lamc : ℝ) :
    jacobianB rho01 lamc (Real.pi / 4) = 0 := by
  simp only [jacobianB, Real.sin_pi_div_four, Real.cos_pi_div_four]
  ring

/-- Eq. (21c), in the form consistent with Eq. (20) and with the prose: `J_b = 0`
when `λ_c = π`, where `cos⁴(λ_c / 2) = 0`. -/
public theorem jacobianB_lamc_pi (rho01 gam : ℝ) : jacobianB rho01 Real.pi gam = 0 := by
  simp only [jacobianB, Real.cos_pi_div_two]
  ring

/-- Eq. (20): `J_b ≠ 0` whenever `ρ01 ≠ 0`, `sin(λ_c/2) ≠ 0`, `cos(λ_c/2) ≠ 0`
and `sin γ ≠ cos γ`, i.e. outside the exceptional set (21). -/
public theorem jacobianB_ne_zero (rho01 lamc gam : ℝ) (h1 : rho01 ≠ 0)
    (h2 : Real.sin (lamc / 2) ≠ 0) (h3 : Real.cos (lamc / 2) ≠ 0)
    (h4 : Real.sin gam ≠ Real.cos gam) : jacobianB rho01 lamc gam ≠ 0 := by
  unfold jacobianB
  exact mul_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 h1))
      (pow_ne_zero 6 h2)) (pow_ne_zero 4 h3))
    (sub_ne_zero.mpr h4)

/-- The derivative `∂n_{1v}/∂λ_z = 6 λ_z² ρ00` of Eq. (24). -/
public def dn1v (lamz rho00 : ℝ) : ℝ := 6 * lamz ^ 2 * rho00

/-- The upper block-triangular Jacobian structure of Eq. (24): the first block is
`J_b`, the second diagonal block is `∂n_{1v}/∂λ_z`. -/
public def jacobianCBlock (Jb off d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Jb, off; 0, d]

/-- Eq. (24): the determinant of an upper block-triangular Jacobian is the product of
its diagonal blocks. -/
public theorem jacobian_C_block (Jb off d : ℝ) :
    (jacobianCBlock Jb off d).det = Jb * d := by
  simp [jacobianCBlock, Matrix.det_fin_two]

/-- Eq. (24): `J_c = 6 λ_z² ρ00 J_b`. -/
public theorem jacobian_C (Jb off lamz rho00 : ℝ) :
    (jacobianCBlock Jb off (dn1v lamz rho00)).det = 6 * lamz ^ 2 * rho00 * Jb := by
  rw [jacobian_C_block, dn1v]
  ring

/-- Eq. (24): if `J_b ≠ 0`, `λ_z ≠ 0` and `ρ00 ≠ 0`, then `J_c ≠ 0` and the
unknown parameters are recoverable. -/
public theorem jacobian_C_ne_zero (Jb off lamz rho00 : ℝ) (hJb : Jb ≠ 0)
    (hlam : lamz ≠ 0) (hrho : rho00 ≠ 0) :
    (jacobianCBlock Jb off (dn1v lamz rho00)).det ≠ 0 := by
  rw [jacobian_C]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hlam)) hrho) hJb

/-! ## Linear inversion of the measurement equations (Eq. (13)) -/

/-- Cramer's rule for the 2×2 linear system `a x + b y = e`, `c x + d y = f` used to
invert the measurement equations of Eq. (13). -/
public def solve2 (a b c d e f : ℝ) : ℝ × ℝ :=
  ((e * d - b * f) / (a * d - b * c), (a * f - e * c) / (a * d - b * c))

/-- Eq. (13): the first recovered parameter satisfies the first measurement equation. -/
public theorem solve2_fst (a b c d e f : ℝ) (h : a * d - b * c ≠ 0) :
    a * (solve2 a b c d e f).1 + b * (solve2 a b c d e f).2 = e := by
  simp only [solve2]
  field_simp
  ring

/-- Eq. (13): the second recovered parameter satisfies the second measurement equation. -/
public theorem solve2_snd (a b c d e f : ℝ) (h : a * d - b * c ≠ 0) :
    c * (solve2 a b c d e f).1 + d * (solve2 a b c d e f).2 = f := by
  simp only [solve2]
  calc c * ((e * d - b * f) / (a * d - b * c)) + d * ((a * f - e * c) / (a * d - b * c))
      = (f * (a * d - b * c)) / (a * d - b * c) := by ring
    _ = f := mul_div_cancel_right₀ f h

/-- Eq. (13): a non-zero Jacobian determinant makes the 2×2 inversion unique. -/
public theorem solve2_unique (a b c d e f x y : ℝ) (hdet : a * d - b * c ≠ 0)
    (h1 : a * x + b * y = e) (h2 : c * x + d * y = f) :
    x = (solve2 a b c d e f).1 ∧ y = (solve2 a b c d e f).2 := by
  have keyx : x * (a * d - b * c) = e * d - b * f := by
    calc x * (a * d - b * c) = d * (a * x + b * y) - b * (c * x + d * y) := by ring
      _ = e * d - b * f := by rw [h1, h2]; ring
  have keyy : y * (a * d - b * c) = a * f - e * c := by
    calc y * (a * d - b * c) = a * (c * x + d * y) - c * (a * x + b * y) := by ring
      _ = a * f - e * c := by rw [h1, h2]; ring
  constructor
  · exact eq_div_of_mul_eq hdet keyx
  · exact eq_div_of_mul_eq hdet keyy

/-! ## V-type three-level system (Eqs. (25), (26), (38)) -/

/-- The matter Hamiltonian `Ĥ₀ = ħω₁|1⟩⟨1| + ħω₂|2⟩⟨2|` of Eq. (25), with the
ground-state energy set to zero. -/
public def vSystemHamiltonian (w1 w2 : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 0, 0; 0, (w1 : ℂ), 0; 0, 0, (w2 : ℂ)]

/-- Eq. (25): `tr Ĥ₀ = ħω₁ + ħω₂`. -/
public theorem vSystemHamiltonian_trace (w1 w2 : ℝ) :
    (Matrix.trace (vSystemHamiltonian w1 w2)).re = w1 + w2 := by
  simp [vSystemHamiltonian, Matrix.trace, Fin.sum_univ_three]

/-- Eq. (25): `Ĥ₀` has no matrix element between `|1⟩` and `|2⟩`. -/
public theorem vSystemHamiltonian_apply_one_two (w1 w2 : ℝ) :
    vSystemHamiltonian w1 w2 1 2 = 0 := by
  simp [vSystemHamiltonian]

/-- Eq. (26): the dipole selection rules of the V-type system — the excited states
do not couple directly to each other, but both couple to the ground state. -/
public def DipoleSelectionRules (d11 d22 d12 d21 d01 d02 : ℂ) : Prop :=
  d11 = 0 ∧ d22 = 0 ∧ d12 = 0 ∧ d21 = 0 ∧ d01 ≠ 0 ∧ d02 ≠ 0

/-- Eq. (26a): the levels `|1⟩` and `|2⟩` are not directly coupled. -/
public theorem dipole_no_direct_coupling (d11 d22 d12 d21 d01 d02 : ℂ)
    (h : DipoleSelectionRules d11 d22 d12 d21 d01 d02) : d12 = 0 ∧ d21 = 0 := by
  obtain ⟨-, -, h12, h21, -, -⟩ := h
  exact ⟨h12, h21⟩

/-- Eqs. (26b)-(26c): both excited states couple to the ground state `|0⟩`. -/
public theorem dipole_coupled_to_ground (d11 d22 d12 d21 d01 d02 : ℂ)
    (h : DipoleSelectionRules d11 d22 d12 d21 d01 d02) : d01 ≠ 0 ∧ d02 ≠ 0 := by
  obtain ⟨-, -, -, -, h01, h02⟩ := h
  exact ⟨h01, h02⟩

/-- FIG. 2(b): if `|1⟩` and `|2⟩` are not directly coupled (`A 1 2 = 0`), the
second-order process still couples them through the ancillary level `|0⟩`,
`(A²)₁₂ = A₁₀ A₀₂`. -/
public theorem secondOrderCoupling12 (A : Matrix (Fin 3) (Fin 3) ℂ) (h12 : A 1 2 = 0) :
    (A * A) 1 2 = A 1 0 * A 0 2 := by
  simp [Matrix.mul_apply, Fin.sum_univ_three, h12]

/-- FIG. 2(b): the conjugate second-order coupling `(A²)₂₁ = A₂₀ A₀₁`. -/
public theorem secondOrderCoupling21 (A : Matrix (Fin 3) (Fin 3) ℂ) (h21 : A 2 1 = 0) :
    (A * A) 2 1 = A 2 0 * A 0 1 := by
  simp [Matrix.mul_apply, Fin.sum_univ_three, h21]

/-- FIG. 2(b): the second-order coupling between `|1⟩` and `|2⟩` is non-zero whenever
both ground-state couplings are non-zero. -/
public theorem secondOrderCoupling12_ne_zero (A : Matrix (Fin 3) (Fin 3) ℂ)
    (h12 : A 1 2 = 0) (h10 : A 1 0 ≠ 0) (h02 : A 0 2 ≠ 0) : (A * A) 1 2 ≠ 0 := by
  rw [secondOrderCoupling12 A h12]
  exact mul_ne_zero h10 h02

/-- The three-level density matrix of Eq. (38) in the `{|0⟩, |1⟩, |2⟩}` basis. -/
public def threeLevelDensityMatrix (r00 r11 r22 r01 r02 r12 g01 g02 g12 : ℝ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  !![(r00 : ℂ),
     (r01 : ℂ) * ((Real.cos g01 : ℂ) - (Real.sin g01 : ℂ) * Complex.I),
     (r02 : ℂ) * ((Real.cos g02 : ℂ) - (Real.sin g02 : ℂ) * Complex.I);
     (r01 : ℂ) * ((Real.cos g01 : ℂ) + (Real.sin g01 : ℂ) * Complex.I), (r11 : ℂ),
     (r12 : ℂ) * ((Real.cos g12 : ℂ) - (Real.sin g12 : ℂ) * Complex.I);
     (r02 : ℂ) * ((Real.cos g02 : ℂ) + (Real.sin g02 : ℂ) * Complex.I),
     (r12 : ℂ) * ((Real.cos g12 : ℂ) + (Real.sin g12 : ℂ) * Complex.I), (r22 : ℂ)]

/-- Eq. (38): the three-level parameterization is Hermitian for real parameters. -/
public theorem threeLevelDensityMatrix_conjTranspose (r00 r11 r22 r01 r02 r12 g01 g02 g12 : ℝ) :
    (threeLevelDensityMatrix r00 r11 r22 r01 r02 r12 g01 g02 g12)ᴴ
      = threeLevelDensityMatrix r00 r11 r22 r01 r02 r12 g01 g02 g12 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [threeLevelDensityMatrix, Matrix.conjTranspose_apply, -Complex.ofReal_cos,
      -Complex.ofReal_sin, sub_eq_add_neg]

/-- Eq. (38): `tr ρ̂ = ρ00 + ρ11 + ρ22`. -/
public theorem threeLevelDensityMatrix_trace (r00 r11 r22 r01 r02 r12 g01 g02 g12 : ℝ) :
    (Matrix.trace (threeLevelDensityMatrix r00 r11 r22 r01 r02 r12 g01 g02 g12)).re
      = r00 + r11 + r22 := by
  simp [Matrix.trace, Fin.sum_univ_three, threeLevelDensityMatrix]

/-! ## Parameter containers and end-to-end statistics -/

/-- The unknown calibration parameters `{h_z, h_c, φ}` of Eqs. (1b) and (5). -/
public structure CalibrationParameters where
  hz : ℝ
  hc : ℝ
  phi : ℝ

/-- The unknown state and calibration parameters `Γ ⊆ {ρ00, ρ01, ρ11, h_z, h_c, β}`
of the qubit SCT problem (Secs. II B and II C). -/
public structure QubitParameters where
  rho00 : ℝ
  rho01 : ℝ
  rho11 : ℝ
  gam : ℝ
  hz : ℝ
  hc : ℝ
  phi : ℝ

/-- Eq. (6) evaluated on a parameter set. -/
public def QubitParameters.Omega (p : QubitParameters) : ℝ := SelfCalib12.Omega p.hc p.hz

/-- Eq. (10) evaluated on a parameter set. -/
public def QubitParameters.beta (p : QubitParameters) : ℝ := SelfCalib12.beta p.phi p.gam

/-- Eq. (10): the half-angle cosine `c` of a parameter set. -/
public def QubitParameters.c (p : QubitParameters) : ℝ := cHalf p.Omega

/-- Eq. (10): the half-angle sine `s` of a parameter set. -/
public def QubitParameters.s (p : QubitParameters) : ℝ := sHalf p.Omega

/-- Eq. (10): `c² + s² = 1` for every parameter set. -/
public theorem halfAngle_norm (p : QubitParameters) : p.c ^ 2 + p.s ^ 2 = 1 :=
  cHalf_sq_add_sHalf_sq p.Omega

/-- Eq. (10): `h̃_c² + h̃_z² = 1` whenever the generator is non-zero. -/
public theorem hTilde_norm (p : QubitParameters) (h : p.hc ^ 2 + p.hz ^ 2 ≠ 0) :
    hTilde p.hz p.Omega ^ 2 + hTilde p.hc p.Omega ^ 2 = 1 :=
  hTilde_sq_add p.hc p.hz h

/-- Eqs. (9)-(11): for any qubit parameter set with non-zero generator, the two
outcome statistics sum to the unnormalized trace `N = ρ00 + ρ11`. -/
public theorem statistics_sum_of_parameters (p : QubitParameters)
    (h : p.hc ^ 2 + p.hz ^ 2 ≠ 0) :
    n0Stat (f00 p.c p.s (hTilde p.hz p.Omega)) (f11 p.s (hTilde p.hc p.Omega))
        (f01 p.c p.s (hTilde p.hc p.Omega) (hTilde p.hz p.Omega) p.beta)
        p.rho00 p.rho01 p.rho11 p.gam
      + n1Stat (g00 p.s (hTilde p.hc p.Omega)) (g11 p.c p.s (hTilde p.hz p.Omega))
        (g01 p.c p.s (hTilde p.hc p.Omega) (hTilde p.hz p.Omega) p.beta)
        p.rho00 p.rho01 p.rho11 p.gam
      = p.rho00 + p.rho11 :=
  statistics_sum p.c p.s (hTilde p.hc p.Omega) (hTilde p.hz p.Omega) p.gam p.phi
    p.rho00 p.rho01 p.rho11 (halfAngle_norm p) (hTilde_norm p h)

end

end QatlibQuantumMeasurement.Papers.SelfCalib12
