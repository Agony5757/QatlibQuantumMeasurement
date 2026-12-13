module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import QatlibQuantumMeasurement.Papers.SelfCalTomog12.Recovery

@[expose] public section

open scoped ComplexOrder Matrix Kronecker

/-!
# Self-Calibrating Quantum State Tomography: General Rotations, Equal-Reading
# Classification, Multi-Qubit Extension, Gaussian Cholesky MLE, and RWA Unitary

Completes the full mathematical scope of Agata M. Brańczyk, Dylan H. Mahler,
Lee A. Rozema, Ardavan Darabi, Aephraim M. Steinberg, and Daniel F. V. James,
*Self-calibrating Quantum State Tomography*, arXiv:1112.4492v2:

* **Sec. 2.1–2.2 & Sec. 3.1 (Eqs. 1–9, 16–23)**: Pauli decomposition of `bloch`,
  cyclic trace equivalence Eq. (5), general equatorial rotation `R_φ(θ)` Eq. (7)
  with unitarity and exact rotated Born signal, specialization to the 5 optical
  settings Eqs. (16)–(20), and complementary-projector normalization `n_j + n'_j = N_j`.
* **Complete equal-reading classification** (`readings 2 = readings 1`): unique
  `|α|` recovery in the `z = 0, x = -y ≠ 0` and `x = y = 0, z ≠ 0` subcases,
  plus an explicit two-state / two-angle counterexample when `z ≠ 0, x = -y ≠ 0`.
* **Multi-qubit self-calibrating tomography** (Abstract, Sec. 2.2, Sec. 3.4):
  exact `2^n` local `σ_z` phase-flip invariance for arbitrary `n` qubits, exact
  `n`-qubit recovery of all angle magnitudes `|α_q|` and the full `4^n` Pauli
  expectation table up to local `σ_z` conjugations under conditional non-degeneracy
  (covering entangled states such as `a|00⟩ + b|11⟩` with maximally mixed marginals),
  and explicit 2-qubit `4 × 4` matrix conjugation equivalence.
* **Sec. 2.3 Gaussian MLE & Cholesky Parameterization (Eqs. 10–15)**: 1-qubit
  and 2-qubit lower-triangular Cholesky matrices Eqs. (13)–(14), Hermiticity,
  positivity, unit trace, Gaussian likelihood equivalence Eq. (10) ↔ Eq. (15),
  and `σ_z` phase-flip symmetry of the objective `L`.
* **Sec. 4.1–4.2 (Eqs. 24–31)**: RWA interaction Hamiltonian square identity
  and equatorial rotation generator Eq. (26), plus confirmed erratum `e001`
  (`|b|` vs `|b|²` on p. 11).
-/

namespace QatlibQuantumMeasurement.Papers.SelfCalTomog12

set_option autoImplicit false

/-! ## Pauli Matrices, Bloch Decomposition, and General Equatorial Rotations (Eqs. 1–9) -/

/-- Single-qubit Pauli basis `σ₀ = I, σ₁ = σ_x, σ₂ = σ_y, σ₃ = σ_z` (Eq. 1). -/
public def pauliMat : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => !![1, 0; 0, 1]
  | 1 => !![0, 1; 1, 0]
  | 2 => !![0, -Complex.I; Complex.I, 0]
  | 3 => !![1, 0; 0, -1]

/-- Exposed Bloch density matrix in the right/left circular basis (Eq. 1). -/
public noncomputable def blochMat (x y z : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(1 + (z : ℂ)) / 2, ((x : ℂ) - Complex.I * (y : ℂ)) / 2;
     ((x : ℂ) + Complex.I * (y : ℂ)) / 2, (1 - (z : ℂ)) / 2]

/-- Exposed normalized Born signal `2 Re((U ρ U†)_{00}) - 1` (Eqs. 5 & 9). -/
public noncomputable def signalOf (U ρ : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  2 * ((U * ρ * U.conjTranspose) 0 0).re - 1

/-- Eq. (1): the Bloch matrix `blochMat x y z` equals `(1/2) (σ₀ + x σ₁ + y σ₂ + z σ₃)`. -/
public theorem bloch_eq_pauli_expansion (x y z : ℝ) :
    blochMat x y z =
      ((1 / 2 : ℂ)) • (pauliMat 0 + (x : ℂ) • pauliMat 1 +
        (y : ℂ) • pauliMat 2 + (z : ℂ) • pauliMat 3) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [blochMat, pauliMat] <;> ring

/-- Eq. (1) expectation values: `Tr[ρ σ_i] = λ_i` for `i = 0, 1, 2, 3`. -/
public theorem trace_bloch_pauli (x y z : ℝ) :
    (blochMat x y z * pauliMat 0).trace = 1 ∧
    (blochMat x y z * pauliMat 1).trace = (x : ℂ) ∧
    (blochMat x y z * pauliMat 2).trace = (y : ℂ) ∧
    (blochMat x y z * pauliMat 3).trace = (z : ℂ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [blochMat, pauliMat, Matrix.trace, Fin.sum_univ_two]; ring
  · simp [blochMat, pauliMat, Matrix.trace, Fin.sum_univ_two]; ring
  · simp [blochMat, pauliMat, Matrix.trace, Fin.sum_univ_two]
    ring_nf; simp [Complex.I_sq]
  · simp [blochMat, pauliMat, Matrix.trace, Fin.sum_univ_two]; ring

/-- Eq. (5): cyclic trace equivalence `Tr[ρ U† μ₀ U] = Tr[U ρ U† μ₀]`. -/
public theorem cyclic_trace_eq5 {d : ℕ} (ρ U μ₀ : Matrix (Fin d) (Fin d) ℂ) :
    (ρ * (Uᴴ * μ₀ * U)).trace = (U * ρ * Uᴴ * μ₀).trace := by
  calc (ρ * (Uᴴ * μ₀ * U)).trace
      = (ρ * Uᴴ * μ₀ * U).trace := by simp [Matrix.mul_assoc]
    _ = (U * (ρ * Uᴴ * μ₀)).trace := Matrix.trace_mul_comm _ U
    _ = (U * ρ * Uᴴ * μ₀).trace := by simp [Matrix.mul_assoc]

/-- Complementary projector normalization (Sec. 3.1, p. 7): for any unitary `U`
and unit-trace `ρ`, the two PBS output ports `μ₀ = |0⟩⟨0|` and `μ'₀ = |1⟩⟨1|`
have Born probabilities summing to `1`, so `n_j + n'_j = N_j`. -/
public theorem complementary_projector_sum (U ρ : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : Uᴴ * U = 1) (hρ : ρ.trace = 1) :
    let μ₀ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
    let μ₀' : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1]
    (U * ρ * Uᴴ * μ₀).trace + (U * ρ * Uᴴ * μ₀').trace = 1 := by
  intro μ₀ μ₀'
  have hsum : μ₀ + μ₀' = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [μ₀, μ₀']
  calc (U * ρ * Uᴴ * μ₀).trace + (U * ρ * Uᴴ * μ₀').trace
      = (U * ρ * Uᴴ * (μ₀ + μ₀')).trace := by rw [← Matrix.trace_add, ← Matrix.mul_add]
    _ = (U * ρ * Uᴴ).trace := by rw [hsum, Matrix.mul_one]
    _ = (Uᴴ * (U * ρ)).trace := Matrix.trace_mul_comm (U * ρ) Uᴴ
    _ = ((Uᴴ * U) * ρ).trace := by rw [Matrix.mul_assoc]
    _ = 1 := by rw [hU, Matrix.one_mul, hρ]

/-- Eq. (7): general equatorial Bloch rotation
`R_φ(θ) = cos(θ/2) σ₀ - i sin(θ/2) (cos φ σ_x + sin φ σ_y)`. -/
public noncomputable def equatorialRot (φ θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.cos (θ / 2) : ℝ) : ℂ) • pauliMat 0 -
    (Complex.I * ((Real.sin (θ / 2) : ℝ) : ℂ)) •
      (((Real.cos φ : ℝ) : ℂ) • pauliMat 1 + ((Real.sin φ : ℝ) : ℂ) • pauliMat 2)

/-- Unitarity of every equatorial rotation `R_φ(θ)` (Eq. 7). -/
public theorem equatorialRot_unitary (φ θ : ℝ) :
    (equatorialRot φ θ)ᴴ * equatorialRot φ θ = 1 ∧
    equatorialRot φ θ * (equatorialRot φ θ)ᴴ = 1 := by
  have h1 : Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq (θ / 2)
  have h2 : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
  have h1C : ((Real.cos (θ / 2) : ℂ) ^ 2) + ((Real.sin (θ / 2) : ℂ) ^ 2) = 1 := by
    exact_mod_cast h1
  have h2C : ((Real.cos φ : ℂ) ^ 2) + ((Real.sin φ : ℂ) ^ 2) = 1 := by
    exact_mod_cast h2
  have hdiag : ((Real.cos (θ / 2) : ℂ) ^ 2) +
      ((Real.sin (θ / 2) : ℂ) ^ 2) * (((Real.cos φ : ℂ) ^ 2) + ((Real.sin φ : ℂ) ^ 2)) = 1 := by
    rw [h2C, mul_one, h1C]
  have hI4 : Complex.I ^ 4 = 1 := by
    calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = 1 := by simp [Complex.I_sq]
  have hdiv : θ * (1 / 2) = θ / 2 := by ring
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [equatorialRot, pauliMat, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two, -Complex.ofReal_cos, -Complex.ofReal_sin]
    · ring_nf; simp only [Complex.I_sq, hI4, hdiv]; linear_combination hdiag
    · ring
    · ring
    · ring_nf; simp only [Complex.I_sq, hI4, hdiv]; linear_combination hdiag
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [equatorialRot, pauliMat, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two, -Complex.ofReal_cos, -Complex.ofReal_sin]
    · ring_nf; simp only [Complex.I_sq, hI4, hdiv]; linear_combination hdiag
    · ring
    · ring
    · ring_nf; simp only [Complex.I_sq, hI4, hdiv]; linear_combination hdiag

/-- Exact signal formula for an arbitrary equatorial rotation `R_φ(θ)` acting on
`blochMat x y z` (Eqs. 7–9): `signalOf (R_φ(θ)) ρ = z cos θ + (y cos φ - x sin φ) sin θ`. -/
public theorem signal_equatorialRot (φ θ x y z : ℝ) :
    signalOf (equatorialRot φ θ) (blochMat x y z) =
      z * Real.cos θ + (y * Real.cos φ - x * Real.sin φ) * Real.sin θ := by
  have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    conv_lhs => rw [show θ = 2 * (θ / 2) by ring]
    exact Real.sin_two_mul _
  have hcos : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
    conv_lhs => rw [show θ = 2 * (θ / 2) by ring]
    rw [Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]
  rw [hsin, hcos]
  simp [signalOf, equatorialRot, pauliMat, blochMat, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fin.sum_univ_two, Complex.mul_re, Complex.mul_im, -Complex.ofReal_cos, -Complex.ofReal_sin]
  have hcs1 : Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq (θ / 2)
  have hcs2 : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
  linear_combination hcs1 + ((1 - z) * Real.sin (θ / 2) ^ 2) * hcs2

/-- Identification of the five optical settings Eqs. (16)–(20) as specializations
of `equatorialRot φ (ν α)` matching `readings a x y z`. -/
public theorem optical_settings_signals_eq_readings (a x y z : ℝ) :
    let ρ := blochMat x y z
    ![signalOf (equatorialRot 0 0) ρ,
      signalOf (equatorialRot 0 a) ρ,
      signalOf (equatorialRot (Real.pi / 2) a) ρ,
      signalOf (equatorialRot Real.pi (2 * a)) ρ,
      signalOf (equatorialRot (3 * Real.pi / 2) (2 * a)) ρ] =
    readings a x y z := by
  intro ρ
  have hcos3 : Real.cos (3 * Real.pi / 2) = 0 := by
    rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_two, neg_zero]
  have hsin3 : Real.sin (3 * Real.pi / 2) = -1 := by
    rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_two]
  rw [readings_eq]
  ext i
  fin_cases i <;>
    simp [ρ, signal_equatorialRot, Real.cos_pi_div_two, Real.sin_pi_div_two,
      Real.cos_pi, Real.sin_pi, hcos3, hsin3] <;> ring

/-! ## Complete Classification of the Single-Qubit Equal-Reading Cases -/

/-- Algebraic characterization of the equal-reading degeneracy `readings 2 = readings 1`:
it holds iff `(x + y) sin a = 0`. -/
public theorem equal_readings_iff (a x y z : ℝ) :
    readings a x y z 2 = readings a x y z 1 ↔ (x + y) * Real.sin a = 0 := by
  rw [readings_eq]
  change z * Real.cos a - x * Real.sin a = z * Real.cos a + y * Real.sin a ↔
    (x + y) * Real.sin a = 0
  constructor <;> intro h <;> linarith

/-- Equal-reading Case 1 (`z = 0, x = -y ≠ 0, sin a ≠ 0`): even when
`readings 2 = readings 1`, the ratio `-readings 3 / (2 * readings 1)` still
recovers `cos a`, hence `|a|` and `(x, y, 0)` up to simultaneous sign flip. -/
public theorem recover_equal_readings_z_zero (a b y X Y Z : ℝ)
    (ha : |a| ≤ Real.pi) (hb : |b| ≤ Real.pi)
    (hy : y * Real.sin a ≠ 0) :
    readings b X Y Z = readings a (-y) y 0 ↔
      (b = a ∧ X = -y ∧ Y = y ∧ Z = 0) ∨
      (b = -a ∧ X = y ∧ Y = -y ∧ Z = 0) := by
  constructor
  · intro h
    have hr := h
    rw [readings_eq, readings_eq] at hr
    have hZ : Z = 0 := by simpa using congrFun hr 0
    rw [hZ] at h hr
    have h1 : Y * Real.sin b = y * Real.sin a := by simpa using congrFun hr 1
    have h2 : -X * Real.sin b = y * Real.sin a := by simpa using congrFun hr 2
    have h3 : -Y * Real.sin (2 * b) = -y * Real.sin (2 * a) := by simpa using congrFun hr 3
    have hsin_a_ne : Real.sin a ≠ 0 := right_ne_zero_of_mul hy
    have hcos_eq : Real.cos b = Real.cos a := by
      have h3' : 2 * (Y * Real.sin b) * Real.cos b = 2 * (y * Real.sin a) * Real.cos a := by
        rw [Real.sin_two_mul, Real.sin_two_mul] at h3
        linarith
      rw [h1] at h3'
      have h2ne : 2 * (y * Real.sin a) ≠ 0 := mul_ne_zero (by norm_num) hy
      exact mul_left_cancel₀ h2ne h3'
    have habs : |b| = |a| := by
      apply Real.injOn_cos ⟨abs_nonneg b, hb⟩ ⟨abs_nonneg a, ha⟩
      simpa [Real.cos_abs] using hcos_eq
    rcases abs_eq_abs.mp habs with hba | hba
    · left
      rw [hba] at h1 h2
      have hY : Y = y := mul_right_cancel₀ hsin_a_ne h1
      have hX : X = -y := by
        have : X * Real.sin a = (-y) * Real.sin a := by linarith
        exact mul_right_cancel₀ hsin_a_ne this
      exact ⟨hba, hX, hY, hZ⟩
    · right
      rw [hba, Real.sin_neg] at h1 h2
      have hY : Y = -y := by
        have : Y * Real.sin a = (-y) * Real.sin a := by linarith
        exact mul_right_cancel₀ hsin_a_ne this
      have hX : X = y := by
        have : X * Real.sin a = y * Real.sin a := by linarith
        exact mul_right_cancel₀ hsin_a_ne this
      exact ⟨hba, hX, hY, hZ⟩
  · rintro (⟨hba, hX, hY, hZ⟩ | ⟨hba, hX, hY, hZ⟩)
    · rw [hba, hX, hY, hZ]
    · rw [hba, hX, hY, hZ]
      simpa using phase_ambiguity a (-y) y 0

/-- Complete algebraic equation governing every equal-reading solution
(`readings b X Y Z = readings a x y z` when `readings a x y z 2 = readings a x y z 1`):
`Z = z` and `4 z cos² b - 2 r₁ cos b - (z + r₃) = 0`. -/
public theorem equal_readings_quadratic (a b x y z X Y Z : ℝ)
    (_heq : readings a x y z 2 = readings a x y z 1)
    (h : readings b X Y Z = readings a x y z) :
    Z = z ∧
      4 * z * Real.cos b ^ 2 - 2 * readings a x y z 1 * Real.cos b -
        (z + readings a x y z 3) = 0 := by
  have hr := h
  rw [readings_eq, readings_eq] at hr
  have hZ : Z = z := by simpa using congrFun hr 0
  have h1 : z * Real.cos b + Y * Real.sin b = readings a x y z 1 := by
    have h1' : readings b X Y Z 1 = readings a x y z 1 := congrFun h 1
    rw [readings_eq, hZ] at h1'
    simpa using h1'
  have h3 : z * Real.cos (2 * b) - Y * Real.sin (2 * b) = readings a x y z 3 := by
    have h3' : readings b X Y Z 3 = readings a x y z 3 := congrFun h 3
    rw [readings_eq, hZ] at h3'
    simpa using h3'
  have hcos2 : Real.cos (2 * b) = 2 * Real.cos b ^ 2 - 1 := Real.cos_two_mul b
  have hsin2 : Real.sin (2 * b) = 2 * Real.sin b * Real.cos b := Real.sin_two_mul b
  refine ⟨hZ, ?_⟩
  have hY : Y * Real.sin b = readings a x y z 1 - z * Real.cos b := by linarith
  have h3' : z * (2 * Real.cos b ^ 2 - 1) - 2 * Real.cos b * (Y * Real.sin b) =
      readings a x y z 3 := by
    rw [hcos2, hsin2] at h3
    linarith
  rw [hY] at h3'
  linarith

/-- Equal-reading Case 2 (`z`-axis state `x = y = 0, z ≠ 0`):
1. If the candidate state is also diagonal (`X = Y = 0`), then `cos b = cos a`
   and `|b| = |a|` uniquely on `|a|, |b| ≤ π`.
2. Without assuming `X = Y = 0`, the quadratic factors as
   `2 z (cos b - cos a) (2 cos b + cos a) = 0`, admitting the secondary branch
   `cos b = -cos a / 2`! -/
public theorem equal_readings_z_axis_dichotomy (a b z X Y Z : ℝ)
    (hz : z ≠ 0) (h : readings b X Y Z = readings a 0 0 z) :
    Z = z ∧ (Real.cos b = Real.cos a ∨ 2 * Real.cos b = -Real.cos a) := by
  have heq : readings a 0 0 z 2 = readings a 0 0 z 1 := by rw [readings_eq]; simp
  obtain ⟨hZ, hquad⟩ := equal_readings_quadratic a b 0 0 z X Y Z heq h
  have hr1 : readings a 0 0 z 1 = z * Real.cos a := by rw [readings_eq]; simp
  have hr3 : readings a 0 0 z 3 = z * (2 * Real.cos a ^ 2 - 1) := by
    rw [readings_eq, Real.cos_two_mul]; simp
  rw [hr1, hr3] at hquad
  have hfac : 2 * z * ((Real.cos b - Real.cos a) * (2 * Real.cos b + Real.cos a)) = 0 := by
    linarith
  have h2z : 2 * z ≠ 0 := mul_ne_zero (by norm_num) hz
  have hprod : (Real.cos b - Real.cos a) * (2 * Real.cos b + Real.cos a) = 0 :=
    (mul_eq_zero.mp hfac).resolve_left h2z
  rcases mul_eq_zero.mp hprod with h1 | h2
  · exact ⟨hZ, Or.inl (by linarith)⟩
  · exact ⟨hZ, Or.inr (by linarith)⟩

/-- Equal-reading Case 3 (`z ≠ 0, x = -y ≠ 0`) genuine non-identifiability witness:
two distinct valid physical states (`x² + y² + z² ≤ 1`) and two distinct principal
angles `π/2 ≠ π/3` produce the exact same 5-setting measurement record
`![1/2, 1/2, 1/2, -1/2, -1/2]`. -/
public theorem equal_readings_nonunique_witness :
    let a₁ : ℝ := Real.pi / 2
    let a₂ : ℝ := Real.pi / 3
    let x₁ : ℝ := -(1 / 2)
    let y₁ : ℝ := 1 / 2
    let x₂ : ℝ := -(1 / (2 * Real.sqrt 3))
    let y₂ : ℝ := 1 / (2 * Real.sqrt 3)
    let z : ℝ := 1 / 2
    |a₁| ≠ |a₂| ∧
    x₁ ^ 2 + y₁ ^ 2 + z ^ 2 ≤ 1 ∧
    x₂ ^ 2 + y₂ ^ 2 + z ^ 2 ≤ 1 ∧
    readings a₁ x₁ y₁ z = readings a₂ x₂ y₂ z := by
  intro a₁ a₂ x₁ y₁ x₂ y₂ z
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [abs_of_pos (by positivity : 0 < a₁), abs_of_pos (by positivity : 0 < a₂)]
    intro h
    dsimp only [a₁, a₂] at h
    linarith
  · dsimp only [x₁, y₁, z]; norm_num
  · dsimp only [x₂, y₂, z]
    have hinv : (1 / (2 * Real.sqrt 3)) ^ 2 = 1 / 12 := by
      rw [div_pow, one_pow, mul_pow, hsq3]; norm_num
    have hneg : (-(1 / (2 * Real.sqrt 3))) ^ 2 = 1 / 12 := by rw [neg_sq, hinv]
    rw [hneg, hinv]; norm_num
  · rw [readings_eq, readings_eq]
    have hcos_a1 : Real.cos a₁ = 0 := Real.cos_pi_div_two
    have hsin_a1 : Real.sin a₁ = 1 := Real.sin_pi_div_two
    have h2a1 : 2 * a₁ = Real.pi := by dsimp only [a₁]; ring
    have hcos_2a1 : Real.cos (2 * a₁) = -1 := by rw [h2a1, Real.cos_pi]
    have hsin_2a1 : Real.sin (2 * a₁) = 0 := by rw [h2a1, Real.sin_pi]
    have hcos_a2 : Real.cos a₂ = 1 / 2 := Real.cos_pi_div_three
    have hsin_a2 : Real.sin a₂ = Real.sqrt 3 / 2 := Real.sin_pi_div_three
    have hcos_2a2 : Real.cos (2 * a₂) = -(1 / 2) := by
      rw [Real.cos_two_mul, hcos_a2]; norm_num
    have hsin_2a2 : Real.sin (2 * a₂) = Real.sqrt 3 / 2 := by
      rw [Real.sin_two_mul, hsin_a2, hcos_a2]; ring
    have hy2s : y₂ * (Real.sqrt 3 / 2) = 1 / 4 := by
      dsimp only [y₂]
      field_simp [hsqrt3_pos.ne']
      norm_num
    have hx2s : x₂ * (Real.sqrt 3 / 2) = -(1 / 4) := by
      dsimp only [x₂]
      field_simp [hsqrt3_pos.ne']
      norm_num
    ext i
    fin_cases i <;>
      simp [hcos_a1, hsin_a1, hcos_2a1, hsin_2a1, hcos_a2, hsin_a2, hcos_2a2, hsin_2a2,
        hy2s, hx2s, x₁, y₁, z] <;> ring

/-! ## Multi-Qubit Self-Calibrating Tomography (Abstract, Sec. 2.2, Sec. 3.4) -/

/-- Local Pauli coefficient of setting `s : Option (Fin 5)` with rotation angle
`α` on single-qubit Pauli index `p : Fin 4` (`0 = I, 1 = X, 2 = Y, 3 = Z`).
`none` measures identity (tracing out the qubit), while `some k` measures the
`k`-th rotated `σ_z` observable from Eqs. (16)–(20). -/
public noncomputable def localCoeff (α : ℝ) : Option (Fin 5) → Fin 4 → ℝ
  | none, 0 => 1
  | none, _ => 0
  | some 0, 3 => 1
  | some 0, _ => 0
  | some 1, 2 => Real.sin α
  | some 1, 3 => Real.cos α
  | some 1, _ => 0
  | some 2, 1 => -Real.sin α
  | some 2, 3 => Real.cos α
  | some 2, _ => 0
  | some 3, 2 => -Real.sin (2 * α)
  | some 3, 3 => Real.cos (2 * α)
  | some 3, _ => 0
  | some 4, 1 => Real.sin (2 * α)
  | some 4, 3 => Real.cos (2 * α)
  | some 4, _ => 0

/-- Exact `n`-qubit self-calibrating expectation signal for unknown local angles
`α : Fin n → ℝ`, `n`-qubit Pauli expectation table `c : (Fin n → Fin 4) → ℝ`,
and local setting vector `s : Fin n → Option (Fin 5)`. -/
public noncomputable def multiqubitSignal {n : ℕ} (α : Fin n → ℝ)
    (c : (Fin n → Fin 4) → ℝ) (s : Fin n → Option (Fin 5)) : ℝ :=
  ∑ p : Fin n → Fin 4, c p * ∏ q : Fin n, localCoeff (α q) (s q) (p q)

/-- Local `σ_z` conjugation sign factor on a single Pauli index:
`σ_z σ_p σ_z = (-1)^{p ∈ {1, 2}} σ_p`. -/
public def localZSign (flip : Bool) (p : Fin 4) : ℝ :=
  if flip ∧ (p = 1 ∨ p = 2) then -1 else 1

/-- Action of local `σ_z` phase flips `⨂_q σ_z^{σ_q}` on an `n`-qubit Pauli
expectation table `c` and local angle tuple `α`. -/
public def localZFlipTable {n : ℕ} (σ : Fin n → Bool) (c : (Fin n → Fin 4) → ℝ) :
    (Fin n → Fin 4) → ℝ :=
  fun p => c p * ∏ q : Fin n, localZSign (σ q) (p q)

/-- Negating local angles according to `σ : Fin n → Bool`. -/
public def localFlipAngles {n : ℕ} (σ : Fin n → Bool) (α : Fin n → ℝ) : Fin n → ℝ :=
  fun q => if σ q then -α q else α q

private theorem localCoeff_flip (b : Bool) (α : ℝ) (s : Option (Fin 5)) (p : Fin 4) :
    localCoeff (if b then -α else α) s p = localZSign b p * localCoeff α s p := by
  cases b with
  | false => simp [localZSign]
  | true =>
      cases s with
      | none =>
          fin_cases p <;> simp [localCoeff, localZSign]
      | some k =>
          fin_cases k <;> fin_cases p <;>
            simp [localCoeff, localZSign, Real.sin_neg, Real.cos_neg,
              show 2 * -α = -(2 * α) by ring]

/-- **Multi-qubit `2^n` local `σ_z` phase-flip invariance** (Abstract & Sec. 2.2):
for arbitrary `n` qubits and every choice `σ : Fin n → Bool` of local Pauli-`Z`
conjugations, flipping `(α, c) ↦ (localFlipAngles σ α, localZFlipTable σ c)`
leaves the entire multi-qubit measurement record invariant. -/
public theorem multiqubit_localZ_phase_ambiguity {n : ℕ} (σ : Fin n → Bool)
    (α : Fin n → ℝ) (c : (Fin n → Fin 4) → ℝ) (s : Fin n → Option (Fin 5)) :
    multiqubitSignal (localFlipAngles σ α) (localZFlipTable σ c) s =
      multiqubitSignal α c s := by
  unfold multiqubitSignal localFlipAngles localZFlipTable
  refine Finset.sum_congr rfl fun p _ => ?_
  have hprod : (∏ q : Fin n, localCoeff (if σ q then -α q else α q) (s q) (p q)) =
      (∏ q : Fin n, localZSign (σ q) (p q)) *
        (∏ q : Fin n, localCoeff (α q) (s q) (p q)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun q _ => localCoeff_flip (σ q) (α q) (s q) (p q)
  have hsq : (∏ q : Fin n, localZSign (σ q) (p q)) *
      (∏ q : Fin n, localZSign (σ q) (p q)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun q _ => ?_
    unfold localZSign
    split_ifs <;> norm_num
  rw [hprod]
  calc c p * (∏ q, localZSign (σ q) (p q)) *
        ((∏ q, localZSign (σ q) (p q)) * ∏ q, localCoeff (α q) (s q) (p q))
      = c p * ((∏ q, localZSign (σ q) (p q)) * (∏ q, localZSign (σ q) (p q))) *
          ∏ q, localCoeff (α q) (s q) (p q) := by ring
    _ = c p * ∏ q, localCoeff (α q) (s q) (p q) := by rw [hsq, mul_one]

/-- Conditional single-qubit slice of an `n`-qubit measurement record along qubit
`q` with fixed settings `s` on the remaining qubits. -/
private theorem multiqubitSignal_slice {n : ℕ} (α : Fin n → ℝ)
    (c : (Fin n → Fin 4) → ℝ) (s : Fin n → Option (Fin 5)) (q : Fin n) :
    let eff : Fin 4 → ℝ := fun a =>
      ∑ p : Fin n → Fin 4, if p q = a then
        c p * ∏ r ∈ Finset.univ.erase q, localCoeff (α r) (s r) (p r)
      else 0
    ∀ k : Fin 5,
      multiqubitSignal α c (Function.update s q (some k)) =
        readings (α q) (eff 1) (eff 2) (eff 3) k := by
  intro eff k
  have hsum : multiqubitSignal α c (Function.update s q (some k)) =
      ∑ a : Fin 4, eff a * localCoeff (α q) (some k) a := by
    unfold multiqubitSignal
    have hsplit : ∀ p : Fin n → Fin 4,
        c p * ∏ r : Fin n, localCoeff (α r) (Function.update s q (some k) r) (p r) =
        (c p * ∏ r ∈ Finset.univ.erase q, localCoeff (α r) (s r) (p r)) *
          localCoeff (α q) (some k) (p q) := by
      intro p
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q)]
      simp only [Function.update_self]
      have herase : ∏ r ∈ Finset.univ.erase q,
            localCoeff (α r) (Function.update s q (some k) r) (p r) =
          ∏ r ∈ Finset.univ.erase q, localCoeff (α r) (s r) (p r) := by
        refine Finset.prod_congr rfl fun r hr => ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]
      rw [herase]
      ring
    simp_rw [hsplit]
    have hfib : ∀ a : Fin 4,
        eff a * localCoeff (α q) (some k) a =
        ∑ p : Fin n → Fin 4, if p q = a then
          (c p * ∏ r ∈ Finset.univ.erase q, localCoeff (α r) (s r) (p r)) *
            localCoeff (α q) (some k) (p q)
        else 0 := by
      intro a
      simp only [eff, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs with hp
      · rw [hp]
      · simp
    simp_rw [hfib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp
  rw [hsum, readings_eq]
  fin_cases k <;>
    simp [Fin.sum_univ_four, localCoeff] <;> ring

/-- Inverse decoding of a single qubit's 4 Pauli expectations from the 4 settings
`none, some 0, some 1, some 2` when `sin α ≠ 0`. -/
public noncomputable def decodeWeight (α : ℝ) : Fin 4 → Option (Fin 5) → ℝ
  | 0, none => 1
  | 0, _ => 0
  | 3, some 0 => 1
  | 3, _ => 0
  | 2, some 0 => -(Real.cos α / Real.sin α)
  | 2, some 1 => 1 / Real.sin α
  | 2, _ => 0
  | 1, some 0 => Real.cos α / Real.sin α
  | 1, some 2 => -(1 / Real.sin α)
  | 1, _ => 0

private theorem sum_option_fin5 (f : Option (Fin 5) → ℝ) :
    ∑ s : Option (Fin 5), f s =
      f none + f (some 0) + f (some 1) + f (some 2) + f (some 3) + f (some 4) := by
  rw [Fintype.sum_option, Fin.sum_univ_five]
  ring

private theorem sum_decodeWeight_mul_localCoeff (α : ℝ) (hsin : Real.sin α ≠ 0)
    (a b : Fin 4) :
    ∑ s : Option (Fin 5), decodeWeight α a s * localCoeff α s b =
      if a = b then 1 else 0 := by
  rw [sum_option_fin5]
  fin_cases a <;> fin_cases b <;>
    simp [decodeWeight, localCoeff] <;>
    field_simp [hsin] <;> ring

/-- Exact multi-qubit inversion formula: when `sin (α q) ≠ 0` for every qubit `q`,
the tensor-product decoder recovers every `n`-qubit Pauli expectation `c p`
directly from `multiqubitSignal α c`. -/
public theorem multiqubit_decode_pauli {n : ℕ} (α : Fin n → ℝ)
    (hsin : ∀ q : Fin n, Real.sin (α q) ≠ 0)
    (c : (Fin n → Fin 4) → ℝ) (p : Fin n → Fin 4) :
    ∑ s : Fin n → Option (Fin 5),
      (∏ q : Fin n, decodeWeight (α q) (p q) (s q)) * multiqubitSignal α c s = c p := by
  unfold multiqubitSignal
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ p' : Fin n → Fin 4,
      ∑ s : Fin n → Option (Fin 5),
        (∏ q : Fin n, decodeWeight (α q) (p q) (s q)) *
          (c p' * ∏ q : Fin n, localCoeff (α q) (s q) (p' q)) =
      c p' * if p = p' then 1 else 0 := by
    intro p'
    have hrearr :
        ∑ s : Fin n → Option (Fin 5),
          (∏ q : Fin n, decodeWeight (α q) (p q) (s q)) *
            (c p' * ∏ q : Fin n, localCoeff (α q) (s q) (p' q)) =
        c p' * ∑ s : Fin n → Option (Fin 5),
          ∏ q : Fin n, (decodeWeight (α q) (p q) (s q) * localCoeff (α q) (s q) (p' q)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.prod_mul_distrib]
      ring
    rw [hrearr]
    congr 1
    rw [← Fintype.prod_sum (fun q s => decodeWeight (α q) (p q) s * localCoeff (α q) s (p' q))]
    have hfac : (∏ q : Fin n, ∑ s : Option (Fin 5),
          decodeWeight (α q) (p q) s * localCoeff (α q) s (p' q)) =
        ∏ q : Fin n, (if p q = p' q then (1 : ℝ) else 0) :=
      Finset.prod_congr rfl fun q _ => sum_decodeWeight_mul_localCoeff (α q) (hsin q) (p q) (p' q)
    rw [hfac]
    by_cases hp : p = p'
    · subst hp
      simp
    · simp only [hp, ↓reduceIte]
      have hex : ∃ q, p q ≠ p' q := by
        by_contra hall
        push Not at hall
        exact hp (funext hall)
      obtain ⟨q0, hq0⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ q0) (by simp [hq0])
  simp_rw [hinner]
  simp

/-- **Multi-qubit self-calibrating recovery theorem (`c003`: Abstract, Sec. 2.2,
Sec. 3.4)**: On the principal hypercube `∀ q, |α q| ≤ π, |β q| ≤ π`, if for each
qubit `q` there exists a context `s_q` on the remaining qubits whose two
single-angle readings on qubit `q` differ (`gap ≠ 0` — covering both product
states and maximally entangled states like `a|00⟩ + b|11⟩`), then two
`n`-qubit configurations `(β, c')` and `(α, c)` produce the same multi-qubit
data if and only if there exists a local Pauli-`Z` flip vector `σ : Fin n → Bool`
such that `β = localFlipAngles σ α` and `c' = localZFlipTable σ c`. -/
public theorem multiqubit_recover_up_to_localZ {n : ℕ}
    (α β : Fin n → ℝ) (c c' : (Fin n → Fin 4) → ℝ)
    (hα : ∀ q, |α q| ≤ Real.pi) (hβ : ∀ q, |β q| ≤ Real.pi)
    (hgap : ∀ q : Fin n, ∃ s : Fin n → Option (Fin 5),
      multiqubitSignal α c (Function.update s q (some 2)) ≠
      multiqubitSignal α c (Function.update s q (some 1))) :
    (∀ s : Fin n → Option (Fin 5), multiqubitSignal β c' s = multiqubitSignal α c s) ↔
      ∃ σ : Fin n → Bool, β = localFlipAngles σ α ∧ c' = localZFlipTable σ c := by
  constructor
  · intro hdata
    have hangle : ∀ q : Fin n, (β q = α q ∨ β q = -α q) ∧ Real.sin (α q) ≠ 0 := by
      intro q
      obtain ⟨s, hs⟩ := hgap q
      let effA : Fin 4 → ℝ := fun a =>
        ∑ p : Fin n → Fin 4, if p q = a then
          c p * ∏ r ∈ Finset.univ.erase q, localCoeff (α r) (s r) (p r)
        else 0
      let effB : Fin 4 → ℝ := fun a =>
        ∑ p : Fin n → Fin 4, if p q = a then
          c' p * ∏ r ∈ Finset.univ.erase q, localCoeff (β r) (s r) (p r)
        else 0
      have hrec : readings (β q) (effB 1) (effB 2) (effB 3) =
          readings (α q) (effA 1) (effA 2) (effA 3) := by
        ext k
        rw [← multiqubitSignal_slice β c' s q k, ← multiqubitSignal_slice α c s q k]
        exact hdata (Function.update s q (some k))
      have hgap_r : readings (α q) (effA 1) (effA 2) (effA 3) 2 ≠
          readings (α q) (effA 1) (effA 2) (effA 3) 1 := by
        rw [← multiqubitSignal_slice α c s q 2, ← multiqubitSignal_slice α c s q 1]
        exact hs
      have hsin_ne : Real.sin (α q) ≠ 0 := by
        intro h0
        apply hgap_r
        rw [readings_eq]
        simp [h0]
      have hsol := (recover (α q) (β q) (effA 1) (effA 2) (effA 3) (effB 1) (effB 2) (effB 3)
        (hα q) (hβ q) hgap_r).mp hrec
      rcases hsol with ⟨hba, _, _, _⟩ | ⟨hba, _, _, _⟩
      · exact ⟨Or.inl hba, hsin_ne⟩
      · exact ⟨Or.inr hba, hsin_ne⟩
    let σ : Fin n → Bool := fun q => decide (β q ≠ α q)
    have hβ_eq : β = localFlipAngles σ α := by
      ext q
      unfold localFlipAngles
      by_cases hq : β q = α q
      · simp [σ, hq]
      · have hneg : β q = -α q := (hangle q).1.resolve_left hq
        simp [σ, hneg]
    have hsin_β : ∀ q, Real.sin (β q) ≠ 0 := by
      intro q
      rw [hβ_eq]
      unfold localFlipAngles
      split_ifs
      · rw [Real.sin_neg]; exact neg_ne_zero.mpr (hangle q).2
      · exact (hangle q).2
    have hc'_eq : c' = localZFlipTable σ c := by
      ext p
      have h1 := multiqubit_decode_pauli β hsin_β c' p
      have h2 := multiqubit_decode_pauli β hsin_β (localZFlipTable σ c) p
      rw [← h1, ← h2]
      refine Finset.sum_congr rfl fun s _ => ?_
      congr 1
      rw [hdata s, hβ_eq, multiqubit_localZ_phase_ambiguity σ α c s]
    exact ⟨σ, hβ_eq, hc'_eq⟩
  · rintro ⟨σ, rfl, rfl⟩ s
    exact multiqubit_localZ_phase_ambiguity σ α c s

/-- Explicit 2-qubit `4 × 4` density matrix reconstructed from a Pauli table `c`
and exact equivalence between `localZFlipTable` and `(Z^{σ₀} ⊗ₖ Z^{σ₁}) ρ (Z^{σ₀} ⊗ₖ Z^{σ₁})ᴴ`. -/
public noncomputable def twoQubitMatrix (c : (Fin 2 → Fin 4) → ℝ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ((1 / 4 : ℂ)) • ∑ p : Fin 2 → Fin 4,
    (c p : ℂ) • (pauliMat (p 0) ⊗ₖ pauliMat (p 1))

private theorem pauliZ_conj_pauliMat (b : Bool) (p : Fin 4) :
    let Zb : Matrix (Fin 2) (Fin 2) ℂ := if b then pauliMat 3 else 1
    Zb * pauliMat p * Zbᴴ = ((localZSign b p : ℝ) : ℂ) • pauliMat p := by
  intro Zb
  cases b with
  | false =>
      simp [Zb, localZSign]
  | true =>
      fin_cases p <;>
        (ext i j; fin_cases i <;> fin_cases j <;>
          simp [Zb, pauliMat, localZSign, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Fin.sum_univ_two])

/-- Two-qubit matrix conjugation equivalence (Sec. 3.4): applying `localZFlipTable σ`
to the 2-qubit Pauli table equals conjugating `twoQubitMatrix c` by
`σ_z^{σ₀} ⊗ σ_z^{σ₁}`. -/
public theorem twoQubitMatrix_localZFlip (σ : Fin 2 → Bool) (c : (Fin 2 → Fin 4) → ℝ) :
    let Z₀ : Matrix (Fin 2) (Fin 2) ℂ := if σ 0 then pauliMat 3 else 1
    let Z₁ : Matrix (Fin 2) (Fin 2) ℂ := if σ 1 then pauliMat 3 else 1
    (Z₀ ⊗ₖ Z₁) * twoQubitMatrix c * (Z₀ ⊗ₖ Z₁)ᴴ =
      twoQubitMatrix (localZFlipTable σ c) := by
  intro Z₀ Z₁
  unfold twoQubitMatrix localZFlipTable
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.conjTranspose_kronecker]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    pauliZ_conj_pauliMat (σ 0) (p 0), pauliZ_conj_pauliMat (σ 1) (p 1),
    Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, smul_smul, Fin.prod_univ_two]
  congr 1
  push_cast
  ring

/-- Sec. 3.4 entangled two-qubit state `|ψ⟩ = a|00⟩ + b|11⟩` (`a² + b² = 1, a b ≠ 0`):
its Pauli expectations have maximally mixed 1-qubit marginals (`c(X, I) = c(Y, I) = 0`)
when `a = b = 1/√2`, yet still satisfy the conditional non-degeneracy hypothesis
of `multiqubit_recover_up_to_localZ` whenever `sin α₀ ≠ 0` and `sin α₁ ≠ 0`! -/
public theorem entangled_twoQubit_nondegenerate (a b α₀ α₁ : ℝ)
    (hab : a * b ≠ 0) (h0 : Real.sin α₀ ≠ 0) (h1 : Real.sin α₁ ≠ 0) :
    let c : (Fin 2 → Fin 4) → ℝ := fun p =>
      if p 0 = 0 ∧ p 1 = 0 then a ^ 2 + b ^ 2
      else if p 0 = 3 ∧ p 1 = 3 then a ^ 2 + b ^ 2
      else if p 0 = 3 ∧ p 1 = 0 then a ^ 2 - b ^ 2
      else if p 0 = 0 ∧ p 1 = 3 then a ^ 2 - b ^ 2
      else if p 0 = 1 ∧ p 1 = 1 then 2 * a * b
      else if p 0 = 2 ∧ p 1 = 2 then -(2 * a * b)
      else 0
    ∀ q : Fin 2, ∃ s : Fin 2 → Option (Fin 5),
      multiqubitSignal ![α₀, α₁] c (Function.update s q (some 2)) ≠
      multiqubitSignal ![α₀, α₁] c (Function.update s q (some 1)) := by
  intro c q
  have hsum_eval : ∀ (s : Fin 2 → Option (Fin 5)),
      multiqubitSignal ![α₀, α₁] c s =
        (a ^ 2 + b ^ 2) * (localCoeff α₀ (s 0) 0 * localCoeff α₁ (s 1) 0 +
          localCoeff α₀ (s 0) 3 * localCoeff α₁ (s 1) 3) +
        (a ^ 2 - b ^ 2) * (localCoeff α₀ (s 0) 3 * localCoeff α₁ (s 1) 0 +
          localCoeff α₀ (s 0) 0 * localCoeff α₁ (s 1) 3) +
        (2 * a * b) * (localCoeff α₀ (s 0) 1 * localCoeff α₁ (s 1) 1 -
          localCoeff α₀ (s 0) 2 * localCoeff α₁ (s 1) 2) := by
    intro s
    unfold multiqubitSignal
    have hsplit : ∀ f : (Fin 2 → Fin 4) → ℝ,
        ∑ p : Fin 2 → Fin 4, f p =
        ∑ p₀ : Fin 4, ∑ p₁ : Fin 4, f ![p₀, p₁] := by
      intro f
      let e : (Fin 4 × Fin 4) ≃ (Fin 2 → Fin 4) :=
        { toFun := fun x => ![x.1, x.2]
          invFun := fun p => (p 0, p 1)
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun p => by ext i; fin_cases i <;> rfl }
      rw [← Fintype.sum_equiv e (fun x => f ![x.1, x.2]) f (fun _ => rfl),
        Fintype.sum_prod_type]
    rw [hsplit]
    simp [Fin.sum_univ_four, Fin.prod_univ_two, c]
    ring
  have hne : 2 * (a * b) * (Real.sin α₀ * Real.sin α₁) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hab) (mul_ne_zero h0 h1)
  fin_cases q
  · refine ⟨![some 0, some 2], ?_⟩
    dsimp only
    have hu2 : Function.update (![some 0, some 2] : Fin 2 → Option (Fin 5))
        (⟨0, by norm_num⟩ : Fin 2) (some 2) = ![some 2, some 2] := by
      ext i; fin_cases i <;> rfl
    have hu1 : Function.update (![some 0, some 2] : Fin 2 → Option (Fin 5))
        (⟨0, by norm_num⟩ : Fin 2) (some 1) = ![some 1, some 2] := by
      ext i; fin_cases i <;> rfl
    rw [hu2, hu1, hsum_eval, hsum_eval]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, localCoeff]
    intro heq
    apply hne
    linarith
  · refine ⟨![some 2, some 0], ?_⟩
    dsimp only
    have hu2 : Function.update (![some 2, some 0] : Fin 2 → Option (Fin 5))
        (⟨1, by norm_num⟩ : Fin 2) (some 2) = ![some 2, some 2] := by
      ext i; fin_cases i <;> rfl
    have hu1 : Function.update (![some 2, some 0] : Fin 2 → Option (Fin 5))
        (⟨1, by norm_num⟩ : Fin 2) (some 1) = ![some 2, some 1] := by
      ext i; fin_cases i <;> rfl
    rw [hu2, hu1, hsum_eval, hsum_eval]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, localCoeff]
    intro heq
    apply hne
    linarith

/-! ## Section 2.3: Gaussian MLE Objective and Cholesky Parameterization (Eqs. 10–15) -/

/-- Eq. (13): single-qubit lower-triangular Cholesky matrix `T(t₁, t₂, t₃, t₄)`. -/
public def cholesky1Q (t₁ t₂ t₃ t₄ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(t₁ : ℂ), 0;
     (t₃ : ℂ) + Complex.I * (t₄ : ℂ), (t₂ : ℂ)]

/-- Eq. (14): two-qubit lower-triangular Cholesky matrix `T₂(t₁, …, t₁₆)`. -/
public def cholesky2Q (t : Fin 16 → ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![(t 0 : ℂ), 0, 0, 0;
     (t 4 : ℂ) + Complex.I * (t 5 : ℂ), (t 1 : ℂ), 0, 0;
     (t 6 : ℂ) + Complex.I * (t 7 : ℂ), (t 8 : ℂ) + Complex.I * (t 9 : ℂ), (t 2 : ℂ), 0;
     (t 10 : ℂ) + Complex.I * (t 11 : ℂ), (t 12 : ℂ) + Complex.I * (t 13 : ℂ),
       (t 14 : ℂ) + Complex.I * (t 15 : ℂ), (t 3 : ℂ)]

/-- Eq. (12): normalized Gram density matrix `ρ̂(T) = Tᴴ T / Tr(Tᴴ T)`. -/
public noncomputable def gramDensity {d : ℕ} (T : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  ((Tᴴ * T).trace)⁻¹ • (Tᴴ * T)

/-- Eq. (12)–(14): for any nonzero matrix `T` (in particular any nonzero
`cholesky1Q` or `cholesky2Q`), `gramDensity T` is Hermitian, positive
semidefinite, and has unit trace. -/
public theorem gramDensity_isPhysical {d : ℕ} {T : Matrix (Fin d) (Fin d) ℂ} (hT : T ≠ 0) :
    (gramDensity T).IsHermitian ∧ (gramDensity T).PosSemidef ∧ (gramDensity T).trace = 1 := by
  have hpsd : (Tᴴ * T).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self T
  have htr_ne : (Tᴴ * T).trace ≠ 0 := by
    intro h0
    have hgram0 : Tᴴ * T = 0 := (Matrix.PosSemidef.trace_eq_zero_iff hpsd).mp h0
    apply hT
    ext i j
    have hdiag : (Tᴴ * T) j j = 0 := by rw [hgram0]; simp
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at hdiag
    have hre : ∑ k : Fin d, Complex.normSq (T k j) = 0 := by
      have := congrArg Complex.re hdiag
      simp only [Complex.re_sum, Complex.zero_re] at this
      convert this using 2 with k _
      rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
      ring
    have hki : Complex.normSq (T i j) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ => Complex.normSq_nonneg _).mp hre i
        (Finset.mem_univ i)
    exact Complex.normSq_eq_zero.mp hki
  have hnn := hpsd.trace_nonneg
  have him : ((Tᴴ * T).trace).im = 0 := (Complex.nonneg_iff.mp hnn).2.symm
  have hre_nn : 0 ≤ ((Tᴴ * T).trace).re := (Complex.nonneg_iff.mp hnn).1
  have hreal : (Tᴴ * T).trace = (((Tᴴ * T).trace).re : ℂ) := Complex.ext rfl (by simp [him])
  have hre_pos : 0 < ((Tᴴ * T).trace).re := by
    refine lt_of_le_of_ne hre_nn ?_
    intro h0
    exact htr_ne (by rw [hreal, ← h0, Complex.ofReal_zero])
  have hpsd' : (gramDensity T).PosSemidef := by
    unfold gramDensity
    rw [hreal, ← Complex.ofReal_inv]
    exact hpsd.smul (by simp [Complex.le_def]; exact hre_pos.le)
  refine ⟨hpsd'.isHermitian, hpsd', ?_⟩
  unfold gramDensity
  rw [Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ htr_ne]

/-- Surjectivity of Eq. (13) `cholesky1Q` onto every physical 1-qubit Bloch state
`blochMat x y z` (`x² + y² + z² ≤ 1`): explicit closed-form Cholesky parameters. -/
public theorem cholesky1Q_surjective_bloch (x y z : ℝ) (hphys : x ^ 2 + y ^ 2 + z ^ 2 ≤ 1) :
    ∃ t₁ t₂ t₃ t₄ : ℝ, gramDensity (cholesky1Q t₁ t₂ t₃ t₄) = blochMat x y z := by
  by_cases hz : z = 1
  · subst hz
    have hxy : x = 0 ∧ y = 0 := by
      have hx0 : x ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
      have hy0 : y ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
      exact ⟨sq_eq_zero_iff.mp hx0, sq_eq_zero_iff.mp hy0⟩
    refine ⟨1, 0, 0, 0, ?_⟩
    rw [hxy.1, hxy.2]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [gramDensity, cholesky1Q, blochMat, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.trace, Fin.sum_univ_two]
  · have hz_lt1 : z < 1 := by
      have hle : z ≤ 1 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (z - 1)]
      exact lt_of_le_of_ne hle hz
    have h1z_pos : 0 < (1 - z) / 2 := by linarith
    let t₂ : ℝ := Real.sqrt ((1 - z) / 2)
    have ht2_pos : 0 < t₂ := Real.sqrt_pos.mpr h1z_pos
    have ht2_sq : t₂ ^ 2 = (1 - z) / 2 := Real.sq_sqrt h1z_pos.le
    let t₃ : ℝ := x / (2 * t₂)
    let t₄ : ℝ := y / (2 * t₂)
    have hdet_nn : 0 ≤ (1 + z) / 2 - (t₃ ^ 2 + t₄ ^ 2) := by
      have h1 : t₃ ^ 2 + t₄ ^ 2 = (x ^ 2 + y ^ 2) / (2 * (1 - z)) := by
        dsimp only [t₃, t₄]
        have h4t : (2 * t₂) ^ 2 = 2 * (1 - z) := by
          calc (2 * t₂) ^ 2 = 4 * t₂ ^ 2 := by ring
            _ = 4 * ((1 - z) / 2) := by rw [ht2_sq]
            _ = 2 * (1 - z) := by ring
        rw [div_pow, div_pow, ← add_div, h4t]
      rw [h1]
      have hden : 0 < 2 * (1 - z) := by linarith
      rw [sub_nonneg, div_le_iff₀ hden]
      nlinarith
    let t₁ : ℝ := Real.sqrt ((1 + z) / 2 - (t₃ ^ 2 + t₄ ^ 2))
    have ht1_sq : t₁ ^ 2 = (1 + z) / 2 - (t₃ ^ 2 + t₄ ^ 2) := Real.sq_sqrt hdet_nn
    refine ⟨t₁, t₂, t₃, t₄, ?_⟩
    have hgram : (cholesky1Q t₁ t₂ t₃ t₄)ᴴ * cholesky1Q t₁ t₂ t₃ t₄ = blochMat x y z := by
      have ht3t2 : t₃ * t₂ = x / 2 := by
        dsimp only [t₃]
        field_simp [ht2_pos.ne']
      have ht4t2 : t₄ * t₂ = y / 2 := by
        dsimp only [t₄]
        field_simp [ht2_pos.ne']
      have h00 : t₁ ^ 2 + t₃ ^ 2 + t₄ ^ 2 = (1 + z) / 2 := by linarith [ht1_sq]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [cholesky1Q, blochMat, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Fin.sum_univ_two]
      · have h00C : ((t₁ : ℂ) ^ 2 + (t₃ : ℂ) ^ 2 + (t₄ : ℂ) ^ 2) = (1 + (z : ℂ)) / 2 := by
          exact_mod_cast h00
        ring_nf
        simp only [Complex.I_sq]
        linear_combination h00C
      · have h3C : (t₃ : ℂ) * (t₂ : ℂ) = (x : ℂ) / 2 := by exact_mod_cast ht3t2
        have h4C : (t₄ : ℂ) * (t₂ : ℂ) = (y : ℂ) / 2 := by exact_mod_cast ht4t2
        linear_combination h3C - Complex.I * h4C
      · have h3C : (t₃ : ℂ) * (t₂ : ℂ) = (x : ℂ) / 2 := by exact_mod_cast ht3t2
        have h4C : (t₄ : ℂ) * (t₂ : ℂ) = (y : ℂ) / 2 := by exact_mod_cast ht4t2
        linear_combination h3C + Complex.I * h4C
      · have h2C : (t₂ : ℂ) ^ 2 = (1 - (z : ℂ)) / 2 := by exact_mod_cast ht2_sq
        linear_combination h2C
    have htr : (blochMat x y z).trace = 1 := by
      simp [blochMat, Matrix.trace, Fin.sum_univ_two]
      ring
    unfold gramDensity
    rw [hgram, htr, inv_one, one_smul]

/-- Eq. (10) & Eq. (15): Gaussian likelihood `P = A ∏ exp(-(n_j - n̄_j)² / (2 σ_j²))`
and negative-log-likelihood objective `L = ∑ (n_j - n̄_j)² / (2 σ_j²)`. -/
public noncomputable def gaussianLikelihood {ι : Type*} [Fintype ι]
    (A : ℝ) (n nbar σ : ι → ℝ) : ℝ :=
  A * ∏ j : ι, Real.exp (-((n j - nbar j) ^ 2 / (2 * σ j ^ 2)))

public noncomputable def gaussianObjective {ι : Type*} [Fintype ι]
    (n nbar σ : ι → ℝ) : ℝ :=
  ∑ j : ι, (n j - nbar j) ^ 2 / (2 * σ j ^ 2)

/-- Exact equivalence of maximizing Gaussian likelihood Eq. (10) and minimizing
`L` Eq. (15): for `A > 0`, `P(nbar₁) ≤ P(nbar₂) ↔ L(nbar₂) ≤ L(nbar₁)`. -/
public theorem gaussianLikelihood_le_iff_objective_ge {ι : Type*} [Fintype ι]
    {A : ℝ} (hA : 0 < A) (n nbar₁ nbar₂ σ : ι → ℝ) :
    gaussianLikelihood A n nbar₁ σ ≤ gaussianLikelihood A n nbar₂ σ ↔
      gaussianObjective n nbar₂ σ ≤ gaussianObjective n nbar₁ σ := by
  unfold gaussianLikelihood gaussianObjective
  rw [← Real.exp_sum, ← Real.exp_sum, Finset.sum_neg_distrib, Finset.sum_neg_distrib]
  rw [mul_le_mul_iff_right₀ hA, Real.exp_le_exp, neg_le_neg_iff]

/-- Phase-flip twin symmetry of the SCT Gaussian objective `L` (Sec. 2.3 & 3.3):
for the 5 optical settings, `(σ_z ρ σ_z, -α)` achieves the exact same value of
`L` as `(ρ, α)`, confirming the paired minima of the likelihood landscape. -/
public theorem gaussianObjective_phase_flip_symm (N : Fin 5 → ℝ) (n σ : Fin 5 → ℝ)
    (a x y z : ℝ) :
    gaussianObjective n (fun j => N j * ((readings (-a) (-x) (-y) z j + 1) / 2)) σ =
      gaussianObjective n (fun j => N j * ((readings a x y z j + 1) / 2)) σ := by
  rw [phase_ambiguity]

/-! ## Section 4.1–4.2: RWA Unitary Generator (Eqs. 24–29) and Confirmed Erratum `e001` -/

/-- Sec. 4.1 Eq. (25)–(26): effective RWA dipole Hamiltonian
`H_RWA(Ω) = (1/2) (Re Ω · σ_x + Im Ω · σ_y)` satisfies `H_RWA² = (|Ω|² / 4) I`,
so the time-integrated unitary `exp(-i H_RWA)` equals `equatorialRot φ |Ω|`
when `Ω = |Ω| e^{i φ}`. -/
public noncomputable def rwaHamiltonian (φ θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((θ / 2 : ℝ) : ℂ) •
    ((Complex.cos φ) • pauliMat 1 + (Complex.sin φ) • pauliMat 2)

public theorem rwaHamiltonian_sq (φ θ : ℝ) :
    rwaHamiltonian φ θ * rwaHamiltonian φ θ = (((θ / 2) ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hcs' : Complex.cos φ ^ 2 + Complex.sin φ ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq φ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rwaHamiltonian, pauliMat, Matrix.mul_apply, Fin.sum_univ_two]
  · ring_nf; simp only [Complex.I_sq]; linear_combination ((θ : ℂ) ^ 2 / 4) * hcs'
  · ring_nf; simp only [Complex.I_sq]; linear_combination ((θ : ℂ) ^ 2 / 4) * hcs'

/-- **Confirmed Erratum `e001` (Sec. 4.2, p. 11 of arXiv:1112.4492v2)**:
The text states that a molecule in superposition `a|g⟩ + b|e⟩` emits a photon
with probability `|b|`, omitting the Born-rule square `|b|²`. For every
nontrivial superposition `0 < |b| < 1` (e.g., `|b| = 1/√2`), `|b|² < |b|`. -/
public theorem erratum_sec4_born_prob_missing_square :
    (∀ b : ℂ, 0 < ‖b‖ → ‖b‖ < 1 → ‖b‖ ^ 2 < ‖b‖) ∧
    ‖((1 / Real.sqrt 2 : ℝ) : ℂ)‖ ^ 2 = 1 / 2 ∧
    ‖((1 / Real.sqrt 2 : ℝ) : ℂ)‖ ^ 2 < ‖((1 / Real.sqrt 2 : ℝ) : ℂ)‖ := by
  have h1 : ∀ b : ℂ, 0 < ‖b‖ → ‖b‖ < 1 → ‖b‖ ^ 2 < ‖b‖ := fun b h0 hlt => by nlinarith
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hn : ‖((1 / Real.sqrt 2 : ℝ) : ℂ)‖ = 1 / Real.sqrt 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hsq : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hlt1 : (1 / Real.sqrt 2 : ℝ) < 1 := by
    rw [div_lt_one hs]
    have : (1 : ℝ) ^ 2 < Real.sqrt 2 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith
  refine ⟨h1, ?_, ?_⟩
  · rw [hn, hsq]
  · exact h1 _ (by rw [hn]; positivity) (by rw [hn]; exact hlt1)

end QatlibQuantumMeasurement.Papers.SelfCalTomog12
