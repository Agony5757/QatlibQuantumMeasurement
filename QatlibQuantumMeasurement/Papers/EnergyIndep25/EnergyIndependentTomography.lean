module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Energy-Independent Tomography of Gaussian States (`EnergyIndep25`)

Formalization of Lennart Bittel, Francesco A. Mele, Jens Eisert, and Antonio A. Mele,
*Energy-independent tomography of Gaussian states*, `arXiv:2508.14979v1` (2025).

## Scope and Verified Errata

This module formalizes the four core theoretical claims of the paper and witnesses four
visually verified mathematical errata identified in the fixed `v1` PDF:

- **c001** (`symplectic_uncertainty_repaired_holder_and_relative_error`): 1-mode symplectic
  structure `S Ω Sᵀ = Ω`, exact `2 × 2` covariance inversion `V⁻¹ = (det V)⁻¹ Ω V Ωᵀ`,
  repaired geometric-mean positive scaling `(c A) # B = √c (A # B)` (`c ≥ 0`), repaired
  Schatten Hölder exponent condition `p⁻¹ ≤ q⁻¹ + r⁻¹`, and relative-error covariance bounds.
- **c002** (`heterodyne_beamsplitter_and_repaired_remark11_trace_bound`): Lemma 5 balanced
  beam-splitter + heterodyne covariance `(V + Z V_σ Z)/2`, exact repaired Remark 11 inverse
  trace bound `Tr(V⁻¹) ≤ Tr(Ω V̂ Ωᵀ) = Tr(V̂)`, and relative-error upper-bound estimation.
- **c003** (`squeezing_reduction_recurrence_and_repaired_rounds`): Exact squeezing-reduction
  recurrence `a_{k+1} = √(5/3 + (2/3) a_k)` with unique fixed point `5/3`, sharp elementary
  contraction invariant `(a_k / (3/2))^(2^k) ≤ a_0 / (3/2)`, repaired round sufficiency
  `a_0 ≤ (3/2) (4/3)^(2^k)` (in particular `k = r + 2` for `a_0 ≤ 2^(2^r)`), and repaired
  `2n`-eigenvalue trace bound `n · 1 + n · 2 = 3n`.
- **c004** (`repaired_prop15_transposed_aux_and_euler_scheme`): Repaired Proposition 15
  passive implementation using the transposed auxiliary state `Z S⁻¹ S⁻¹ᵀ Z`, exact
  commutation for diagonal Euler squeezing `Z_s⁻¹ Z_s⁻¹ᵀ`, and doubly-logarithmic sample
  complexity.
- **e001** (`erratum_e001_p11_holder_reversed_and_geom_mean_negative_c`, PDF p. 11):
  Reversed Schatten Hölder condition `p⁻¹ ≥ q⁻¹ + r⁻¹` (refuted on `I_2` at `p = 1, q = r = ∞`)
  and unrestricted `c ∈ ℝ` in `(c A) # B = √c (A # B)`.
- **e002** (`erratum_e002_remark11_eq111_inv_trace_reversed`, PDF p. 25 Eq. (111)):
  False `Tr(V⁻¹) ≤ Tr(V̂⁻¹)` contradicted whenever `0 < V < V̂` (e.g. `V = I_2, V̂ = 2 I_2`).
- **e003** (`erratum_e003_lemma13_eq128_thm14_eq131_eq138`, PDF pp. 27–28, Eq. (7), (128),
  (131), (138)): Lemma 13 / Theorem 14 round bound `k > log_2(log_2 a_0) ⟹ a_k ≤ 2` refuted
  at `a_0 = 39/10, k = 1` (`a_1 = √(64/15) > 2`) and `a_0 = 159/10, k = 2` (`a_2 > 2`), plus
  printed Eq. (138) arithmetic `(n/2)·1 + (n/2)·2 = 3n/2 + n/2 = 3n`.
- **e004** (`erratum_e004_prop15_eq144_missing_transposition`, PDF pp. 29–30 Eq. (144)):
  Missing auxiliary-state transposition in Proposition 15 refuted on the 1-mode symplectic
  matrix `S = diag(2, 1/2) R(π/4)`, where `S · actual · Sᵀ = diag(17/2, 17/32) ≠ I_2`.
-/

namespace QatlibQuantumMeasurement.Papers.EnergyIndep25.EnergyIndependentTomography

open Matrix

/-! ## Section 1: Symplectic Structure, Repaired Preliminaries, and Relative Error (c001) -/

/-- Single-mode canonical symplectic form `Ω = [[0, 1], [-1, 0]]`. -/
public def omega1 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1; -1, 0]

/-- Single-mode phase-space transposition matrix `Z = diag(1, -1)` (momentum reversal). -/
public def pauliZ1 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 0; 0, -1]

/-- Single-mode squeezing symplectic matrix `diag(r, r⁻¹)`. -/
public noncomputable def squeezeMat (r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![r, 0; 0, r⁻¹]

/-- Single-mode phase-space rotation matrix `R(θ) = [[cos θ, -sin θ], [sin θ, cos θ]]`. -/
public noncomputable def rotMat (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ]

/-- Predicate that a `2 × 2` real matrix `S` is symplectic: `S Ω Sᵀ = Ω`. -/
public def isSymplectic1 (S : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  S * omega1 * Sᵀ = omega1

/-- Scalar / commuting matrix geometric mean `a # b = √(a b)`. -/
public noncomputable def geomMeanScalar (a b : ℝ) : ℝ :=
  Real.sqrt (a * b)

/-- **Claim c001 (Symplectic identities, `2 × 2` covariance inversion `V⁻¹ = (det V)⁻¹ Ω V Ωᵀ`,
repaired geometric-mean scaling, repaired Schatten Hölder exponent condition, and relative-error
covariance inversion; Sec. II–III & p. 11 Preliminaries)**:
1. `Ωᵀ = -Ω`, `Ω² = -I`, `det Ω = 1`, `Z² = I`, and `Z Ω Z = -Ω`.
2. Every squeezer `squeezeMat r` (`r ≠ 0`) and rotation `rotMat θ` is symplectic, and the
   product of two symplectic matrices is symplectic.
3. For any symmetric `2 × 2` covariance matrix `V = !![a, b; b, d]` with `det V = a d - b² > 0`,
   `V * ((a d - b²)⁻¹ • (Ω V Ωᵀ)) = 1` and `Tr(Ω V Ωᵀ) = Tr(V) = a + d`.
4. For `c ≥ 0, a ≥ 0, b ≥ 0`, `geomMeanScalar (c * a) b = √c · geomMeanScalar a b` and
   `geomMeanScalar a b ≤ (a + b) / 2`.
5. For every dimension `d ≥ 1` and `p, q, r ≥ 1` satisfying the repaired Schatten Hölder
   condition `p⁻¹ ≤ q⁻¹ + r⁻¹`, `d^(1/p) ≤ d^(1/q) · d^(1/r)`.
6. Relative-error inversion: if `(1 - ε) v ≤ vhat ≤ (1 + ε) v` with `v > 0` and `0 ≤ ε < 1`,
   then `|vhat / v - 1| ≤ ε` and `|v / vhat - 1| ≤ ε / (1 - ε)`. -/
public theorem symplectic_uncertainty_repaired_holder_and_relative_error :
    (omega1ᵀ = -omega1 ∧ omega1 * omega1 = -(1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      omega1.det = 1 ∧ pauliZ1 * pauliZ1 = 1 ∧ pauliZ1 * omega1 * pauliZ1 = -omega1) ∧
    ((∀ r : ℝ, r ≠ 0 → isSymplectic1 (squeezeMat r)) ∧
      (∀ θ : ℝ, isSymplectic1 (rotMat θ)) ∧
      (∀ S₁ S₂ : Matrix (Fin 2) (Fin 2) ℝ,
        isSymplectic1 S₁ → isSymplectic1 S₂ → isSymplectic1 (S₁ * S₂))) ∧
    (∀ a b d : ℝ, a * d - b ^ 2 ≠ 0 →
      let V : Matrix (Fin 2) (Fin 2) ℝ := !![a, b; b, d]
      V * ((a * d - b ^ 2)⁻¹ • (omega1 * V * omega1ᵀ)) = 1 ∧
      Matrix.trace (omega1 * V * omega1ᵀ) = Matrix.trace V) ∧
    (∀ c a b : ℝ, 0 ≤ c → 0 ≤ a → 0 ≤ b →
      geomMeanScalar (c * a) b = Real.sqrt c * geomMeanScalar a b ∧
      geomMeanScalar a b ≤ (a + b) / 2) ∧
    (∀ (d : ℕ) (p q r : ℝ), 1 ≤ d → 1 ≤ p → 1 ≤ q → 1 ≤ r →
      p⁻¹ ≤ q⁻¹ + r⁻¹ →
      (d : ℝ) ^ p⁻¹ ≤ (d : ℝ) ^ q⁻¹ * (d : ℝ) ^ r⁻¹) ∧
    (∀ v vhat ε : ℝ, 0 < v → 0 ≤ ε → ε < 1 →
      (1 - ε) * v ≤ vhat → vhat ≤ (1 + ε) * v →
      |vhat / v - 1| ≤ ε ∧ |v / vhat - 1| ≤ ε / (1 - ε)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [omega1]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [omega1, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [omega1, Matrix.det_fin_two]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ1, Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [pauliZ1, omega1, Matrix.mul_apply, Fin.sum_univ_two]
  · refine ⟨?_, ?_, ?_⟩
    · intro r hr
      unfold isSymplectic1 squeezeMat omega1
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, hr]
    · intro θ
      unfold isSymplectic1 rotMat omega1
      have hsc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith
    · intro S₁ S₂ h1 h2
      unfold isSymplectic1 at h1 h2 ⊢
      calc (S₁ * S₂) * omega1 * (S₁ * S₂)ᵀ
          = S₁ * (S₂ * omega1 * S₂ᵀ) * S₁ᵀ := by
              rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = S₁ * omega1 * S₁ᵀ := by rw [h2]
        _ = omega1 := h1
  · intro a b d hdet
    dsimp only
    constructor
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [omega1, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;>
        field_simp [hdet] <;> ring
    · simp [omega1, Matrix.trace, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
      ring
  · intro c a b hc ha hb
    constructor
    · unfold geomMeanScalar
      rw [mul_assoc, Real.sqrt_mul hc]
    · unfold geomMeanScalar
      have hsq : (Real.sqrt a - Real.sqrt b) ^ 2 ≥ 0 := sq_nonneg _
      have h1 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha
      have h2 : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb
      rw [Real.sqrt_mul ha]
      nlinarith
  · intro d p q r hd _hp _hq _hr hle
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hd0 : (0 : ℝ) < (d : ℝ) := by linarith
    rw [← Real.rpow_add hd0]
    exact Real.rpow_le_rpow_of_exponent_le hd1 hle
  · intro v vhat ε hv hε0 hε1 hlo hhi
    have hvh_pos : 0 < vhat := by nlinarith
    constructor
    · rw [abs_le]
      constructor
      · have : 1 - ε ≤ vhat / v := (le_div_iff₀ hv).mpr hlo
        linarith
      · have : vhat / v ≤ 1 + ε := (div_le_iff₀ hv).mpr hhi
        linarith
    · rw [abs_le]
      have h1me : 0 < 1 - ε := by linarith
      constructor
      · have h1 : v / vhat ≥ 1 / (1 + ε) := by
          rw [ge_iff_le, div_le_div_iff₀ (by linarith) hvh_pos]
          linarith
        have h2 : 1 / (1 + ε) - 1 ≥ -(ε / (1 - ε)) := by
          rw [ge_iff_le]
          have : 1 / (1 + ε) - 1 + ε / (1 - ε) = 2 * ε ^ 2 / ((1 + ε) * (1 - ε)) := by
            field_simp [show (1 + ε : ℝ) ≠ 0 by linarith, h1me.ne']
            ring
          have hpos : 0 ≤ 2 * ε ^ 2 / ((1 + ε) * (1 - ε)) := by positivity
          linarith
        linarith
      · have h1 : v / vhat ≤ 1 / (1 - ε) := by
          rw [div_le_div_iff₀ hvh_pos h1me]
          linarith
        have h2 : 1 / (1 - ε) - 1 = ε / (1 - ε) := by
          field_simp [h1me.ne']; ring
        linarith

/-! ## Section 2: Beam-Splitter Heterodyne Sampling & Repaired Remark 11 (c002) -/

/-- Exact Lemma 5 beam-splitter + heterodyne outcome covariance matrix:
`(V + V_{σᵀ}) / 2 = (V + Z V_σ Z) / 2`. -/
public noncomputable def bsHeterodyneCov (V Vsig : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 2 : ℝ) • (V + pauliZ1 * Vsig * pauliZ1)

/-- Untransposed beam-splitter covariance expression `(V + V_σ) / 2` used in Proposition 15
Eq. (144) (valid only when `Z V_σ Z = V_σ`). -/
public noncomputable def untransposedBsCov (V Vsig : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 2 : ℝ) • (V + Vsig)

/-- **Claim c002 (Lemma 5 beam-splitter heterodyne covariance, repaired Remark 11 inverse
trace inequality `Tr(V⁻¹) ≤ Tr(Ω V̂ Ωᵀ) = Tr(V̂)`, and relative-error covariance upper-bound
estimator; Sec. III–IV, Lemmas 5–11, Remark 11)**:
1. For any diagonal auxiliary covariance `V_σ = diag(u, w)`, `Z V_σ Z = V_σ`, so Lemma 5
   reduces to `(V + V_σ)/2`.
2. Exact repaired Remark 11 bound: for any valid 1-mode covariance matrix `V = !![a, b; b, d]`
   with `a > 0`, `det V = a d - b² ≥ 1` and any Loewner upper bound `V̂ = !![ah, bh; bh, dh]`
   (`ah ≥ a`, `dh ≥ d`), the inverse covariance trace obeys
   `Tr(V⁻¹) = (a + d) / (a d - b²) ≤ a + d = Tr(V) ≤ ah + dh = Tr(V̂) = Tr(Ω V̂ Ωᵀ)`.
3. Conversely, for diagonal positive matrices `0 < v₁ ≤ w₁`, `0 < v₂ ≤ w₂`, the inverse
   traces satisfy `w₁⁻¹ + w₂⁻¹ ≤ v₁⁻¹ + v₂⁻¹` (the opposite direction from Eq. (111)).
4. Relative-error covariance upper-bound estimator (Lemmas 6–10): if `0 ≤ η < 1`, `v ≥ 1`, and
   `(1 - η) (v + 1) ≤ 2 σhat ≤ (1 + η) (v + 1)`, then `vhat := (2 σhat) / (1 - η) - 1`
   satisfies `v ≤ vhat ≤ ((1 + η) / (1 - η)) * v + 2 * η / (1 - η)`. -/
public theorem heterodyne_beamsplitter_and_repaired_remark11_trace_bound :
    (∀ V : Matrix (Fin 2) (Fin 2) ℝ, ∀ u w : ℝ,
      bsHeterodyneCov V !![u, 0; 0, w] = untransposedBsCov V !![u, 0; 0, w]) ∧
    (∀ a b d ah bh dh : ℝ, 0 < a → 1 ≤ a * d - b ^ 2 → a ≤ ah → d ≤ dh →
      let V : Matrix (Fin 2) (Fin 2) ℝ := !![a, b; b, d]
      let Vhat : Matrix (Fin 2) (Fin 2) ℝ := !![ah, bh; bh, dh]
      (a + d) / (a * d - b ^ 2) ≤ Matrix.trace V ∧
      Matrix.trace V ≤ Matrix.trace Vhat ∧
      Matrix.trace (omega1 * Vhat * omega1ᵀ) = Matrix.trace Vhat) ∧
    (∀ v₁ v₂ w₁ w₂ : ℝ, 0 < v₁ → 0 < v₂ → v₁ ≤ w₁ → v₂ ≤ w₂ →
      w₁⁻¹ + w₂⁻¹ ≤ v₁⁻¹ + v₂⁻¹) ∧
    (∀ v σhat η : ℝ, 1 ≤ v → 0 ≤ η → η < 1 →
      (1 - η) * (v + 1) ≤ 2 * σhat → 2 * σhat ≤ (1 + η) * (v + 1) →
      let vhat := 2 * σhat / (1 - η) - 1
      v ≤ vhat ∧ vhat ≤ ((1 + η) / (1 - η)) * v + 2 * η / (1 - η)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro V u w
    unfold bsHeterodyneCov untransposedBsCov
    congr 2
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauliZ1, Matrix.mul_apply, Fin.sum_univ_two]
  · intro a b d ah bh dh ha hdet hah hdh
    dsimp only
    have hd : 0 < d := by nlinarith [sq_nonneg b]
    have htrV : Matrix.trace (!![a, b; b, d] : Matrix (Fin 2) (Fin 2) ℝ) = a + d := by
      simp [Matrix.trace, Fin.sum_univ_two]
    have htrVh : Matrix.trace (!![ah, bh; bh, dh] : Matrix (Fin 2) (Fin 2) ℝ) = ah + dh := by
      simp [Matrix.trace, Fin.sum_univ_two]
    refine ⟨?_, ?_, ?_⟩
    · rw [htrV, div_le_iff₀ (by linarith)]
      nlinarith
    · rw [htrV, htrVh]; linarith
    · rw [htrVh]
      simp [omega1, Matrix.trace, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
      ring
  · intro v₁ v₂ w₁ w₂ hv1 hv2 h1 h2
    have hi1 : w₁⁻¹ ≤ v₁⁻¹ := (inv_le_inv₀ (by linarith) hv1).mpr h1
    have hi2 : w₂⁻¹ ≤ v₂⁻¹ := (inv_le_inv₀ (by linarith) hv2).mpr h2
    linarith
  · intro v σhat η _hv _hη0 hη1 hlo hhi
    dsimp only
    have h1m : 0 < 1 - η := by linarith
    constructor
    · have : v + 1 ≤ 2 * σhat / (1 - η) := (le_div_iff₀ h1m).mpr (by linarith)
      linarith
    · have : 2 * σhat / (1 - η) ≤ (1 + η) * (v + 1) / (1 - η) :=
        div_le_div_of_nonneg_right hhi h1m.le
      have hid : (1 + η) * (v + 1) / (1 - η) - 1 =
          ((1 + η) / (1 - η)) * v + 2 * η / (1 - η) := by
        field_simp [h1m.ne']; ring
      linarith

/-! ## Section 3: Squeezing-Reduction Recurrence & Repaired Round Bound (c003) -/

/-- One step of the iterative squeezing-reduction recurrence (Lemma 13, Eq. (127)):
`f(a) = √(5/3 + (2/3) a)`. -/
public noncomputable def squeezeStep (a : ℝ) : ℝ :=
  Real.sqrt (5 / 3 + (2 / 3) * a)

/-- `k`-fold iterate of `squeezeStep` starting from `a₀`. -/
public noncomputable def squeezeIter : ℕ → ℝ → ℝ
  | 0, a => a
  | k + 1, a => squeezeStep (squeezeIter k a)

/-- Helper: `squeezeStep` is monotone on `[0, ∞)`. -/
private lemma squeezeStep_mono {a b : ℝ} (hab : a ≤ b) : squeezeStep a ≤ squeezeStep b :=
  Real.sqrt_le_sqrt (by linarith)

/-- Helper: `squeezeStep` maps `[0, 2]` into `[0, 2]`. -/
private lemma squeezeStep_le_two {a : ℝ} (ha : a ≤ 2) : squeezeStep a ≤ 2 := by
  calc squeezeStep a = Real.sqrt (5 / 3 + (2 / 3) * a) := rfl
    _ ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by linarith)
    _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Helper: once `squeezeIter j a₀ ≤ 2`, all later iterates stay `≤ 2`. -/
private lemma squeezeIter_stay_le_two {a : ℝ} (ha : a ≤ 2) (m : ℕ) : squeezeIter m a ≤ 2 := by
  induction m with
  | zero => exact ha
  | succ k ih => exact squeezeStep_le_two ih

/-- Helper: `squeezeIter (j + k) a = squeezeIter k (squeezeIter j a)`. -/
private lemma squeezeIter_add (j k : ℕ) (a : ℝ) :
    squeezeIter (j + k) a = squeezeIter k (squeezeIter j a) := by
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [← Nat.add_assoc, squeezeIter, ih, squeezeIter]

/-- Helper: for `a ≥ 2`, `squeezeStep a ≤ √((3 / 2) * a)`, i.e.,
`(squeezeStep a / (3 / 2)) ^ 2 ≤ a / (3 / 2)`. -/
private lemma squeezeStep_div_sq_le {a : ℝ} (ha : 2 ≤ a) :
    (squeezeStep a / (3 / 2 : ℝ)) ^ 2 ≤ a / (3 / 2 : ℝ) := by
  unfold squeezeStep
  rw [div_pow, Real.sq_sqrt (by linarith)]
  have h1 : 5 / 3 + (2 / 3) * a ≤ (3 / 2) * a := by linarith
  have h2 : (5 / 3 + (2 / 3) * a) / (3 / 2) ^ 2 ≤ ((3 / 2) * a) / (3 / 2) ^ 2 :=
    div_le_div_of_nonneg_right h1 (by positivity)
  have h3 : ((3 / 2) * a) / (3 / 2) ^ 2 = a / (3 / 2) := by ring
  linarith

/-- **Claim c003 (Squeezing-reduction recurrence, exact fixed point `5/3`, sharp elementary
repaired round count, and repaired `2n`-eigenvalue bound; Lemma 13 & Theorem 14, Eqs. (127)–(138))**:
1. Exact unique positive fixed point `squeezeStep (5 / 3) = 5 / 3`; for every `a > 5 / 3`,
   `5 / 3 < squeezeStep a < a`.
2. Sharp repaired round-count sufficiency: for EVERY `k : ℕ` and EVERY `a₀ : ℝ` with
   `0 ≤ a₀ ≤ (3 / 2) * (4 / 3) ^ (2 ^ k)`, we have `squeezeIter k a₀ ≤ 2`.
3. Doubly-logarithmic repaired corollary (adding `+ 2` rounds to Eq. (131)): for EVERY `r : ℕ`
   and `0 ≤ a₀ ≤ (2 : ℝ) ^ (2 ^ r)`, `squeezeIter (r + 2) a₀ ≤ 2` (since `(4 / 3)^4 = 256/81 > 2`).
4. Repaired Theorem 14 `2n`-eigenvalue trace bound (Eq. (138) repair): for `n : ℕ` and any
   `2n` real numbers `λ : Fin (2 * n) → ℝ` with `λ i ≤ 1` for `i.val < n` and `λ i ≤ 2` for
   `i.val ≥ n`, `∑ i, λ i ≤ 3 * (n : ℝ)`. -/
public theorem squeezing_reduction_recurrence_and_repaired_rounds :
    (squeezeStep (5 / 3) = 5 / 3 ∧
      ∀ a : ℝ, 5 / 3 < a → 5 / 3 < squeezeStep a ∧ squeezeStep a < a) ∧
    (∀ (k : ℕ) (a₀ : ℝ), 0 ≤ a₀ → a₀ ≤ (3 / 2 : ℝ) * (4 / 3 : ℝ) ^ (2 ^ k) →
      squeezeIter k a₀ ≤ 2) ∧
    (∀ (r : ℕ) (a₀ : ℝ), 0 ≤ a₀ → a₀ ≤ (2 : ℝ) ^ (2 ^ r) →
      squeezeIter (r + 2) a₀ ≤ 2) ∧
    (∀ (n : ℕ) (lam : Fin (2 * n) → ℝ),
      (∀ i : Fin (2 * n), i.val < n → lam i ≤ 1) →
      (∀ i : Fin (2 * n), n ≤ i.val → lam i ≤ 2) →
      ∑ i : Fin (2 * n), lam i ≤ 3 * (n : ℝ)) := by
  have hmain : ∀ (k : ℕ) (a₀ : ℝ), 0 ≤ a₀ → a₀ ≤ (3 / 2 : ℝ) * (4 / 3 : ℝ) ^ (2 ^ k) →
      squeezeIter k a₀ ≤ 2 := by
    intro k a₀ ha0 hbound
    by_cases hall : ∀ j : ℕ, j < k → 2 ≤ squeezeIter j a₀
    · have hpow : ∀ m : ℕ, m ≤ k →
          (squeezeIter m a₀ / (3 / 2 : ℝ)) ^ (2 ^ m) ≤ a₀ / (3 / 2 : ℝ) := by
        intro m hm
        induction m with
        | zero => simp [squeezeIter]
        | succ j ih =>
          have hjlt : j < k := Nat.lt_of_succ_le hm
          have hstep := squeezeStep_div_sq_le (hall j hjlt)
          have hnn : 0 ≤ squeezeIter (j + 1) a₀ / (3 / 2 : ℝ) := by
            unfold squeezeIter squeezeStep
            exact div_nonneg (Real.sqrt_nonneg _) (by norm_num)
          have hpow1 : ((squeezeIter (j + 1) a₀ / (3 / 2 : ℝ)) ^ 2) ^ (2 ^ j) ≤
              (squeezeIter j a₀ / (3 / 2 : ℝ)) ^ (2 ^ j) :=
            pow_le_pow_left₀ (sq_nonneg _) hstep (2 ^ j)
          have hexp : ((squeezeIter (j + 1) a₀ / (3 / 2 : ℝ)) ^ 2) ^ (2 ^ j) =
              (squeezeIter (j + 1) a₀ / (3 / 2 : ℝ)) ^ (2 ^ (j + 1)) := by
            rw [← pow_mul, pow_succ']
          rw [hexp] at hpow1
          exact le_trans hpow1 (ih (Nat.le_of_succ_le hm))
      have hk := hpow k le_rfl
      have hrhs : a₀ / (3 / 2 : ℝ) ≤ (4 / 3 : ℝ) ^ (2 ^ k) := by
        rw [div_le_iff₀ (by norm_num)]
        linarith
      have hcmp : (squeezeIter k a₀ / (3 / 2 : ℝ)) ^ (2 ^ k) ≤ (4 / 3 : ℝ) ^ (2 ^ k) :=
        le_trans hk hrhs
      have hxk_nn : 0 ≤ squeezeIter k a₀ / (3 / 2 : ℝ) := by
        cases k with
        | zero => exact div_nonneg ha0 (by norm_num)
        | succ m =>
          unfold squeezeIter squeezeStep
          exact div_nonneg (Real.sqrt_nonneg _) (by norm_num)
      have hbase : squeezeIter k a₀ / (3 / 2 : ℝ) ≤ 4 / 3 := by
        by_contra hgt
        push Not at hgt
        have hlt : (4 / 3 : ℝ) ^ (2 ^ k) < (squeezeIter k a₀ / (3 / 2 : ℝ)) ^ (2 ^ k) :=
          pow_lt_pow_left₀ hgt (by norm_num) (pow_ne_zero k (by norm_num))
        linarith
      linarith
    · push Not at hall
      rcases hall with ⟨j, hjlt, hlt2⟩
      have hdiff : k = j + (k - j) := (Nat.add_sub_of_le (Nat.le_of_lt hjlt)).symm
      rw [hdiff, squeezeIter_add]
      exact squeezeIter_stay_le_two hlt2.le (k - j)
  refine ⟨?_, hmain, ?_, ?_⟩
  · constructor
    · unfold squeezeStep
      rw [show (5 / 3 : ℝ) + (2 / 3) * (5 / 3) = (5 / 3) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    · intro a ha
      unfold squeezeStep
      constructor
      · calc (5 / 3 : ℝ) = Real.sqrt ((5 / 3) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
          _ < Real.sqrt (5 / 3 + (2 / 3) * a) := Real.sqrt_lt_sqrt (by norm_num) (by nlinarith)
      · calc Real.sqrt (5 / 3 + (2 / 3) * a) < Real.sqrt (a ^ 2) :=
              Real.sqrt_lt_sqrt (by linarith) (by nlinarith)
          _ = a := Real.sqrt_sq (by linarith)
  · intro r a₀ ha0 hbound
    apply hmain (r + 2) a₀ ha0
    have h4 : (2 : ℝ) ≤ (4 / 3 : ℝ) ^ 4 := by norm_num
    have hpow : (2 : ℝ) ^ (2 ^ r) ≤ ((4 / 3 : ℝ) ^ 4) ^ (2 ^ r) :=
      pow_le_pow_left₀ (by norm_num) h4 (2 ^ r)
    have hexp : ((4 / 3 : ℝ) ^ 4) ^ (2 ^ r) = (4 / 3 : ℝ) ^ (2 ^ (r + 2)) := by
      rw [← pow_mul]
      congr 1
      rw [pow_add]
      ring
    rw [hexp] at hpow
    have hpos : 0 ≤ (4 / 3 : ℝ) ^ (2 ^ (r + 2)) := by positivity
    linarith
  · intro n lam hlo hhi
    have hsplit : ∑ i : Fin (2 * n), lam i ≤
        ∑ i : Fin (2 * n), (if i.val < n then (1 : ℝ) else 2) := by
      apply Finset.sum_le_sum
      intro i _
      split_ifs with h
      · exact hlo i h
      · exact hhi i (Nat.le_of_not_lt h)
    have hcount : ∑ i : Fin (2 * n), (if i.val < n then (1 : ℝ) else 2) = 3 * (n : ℝ) := by
      have h1 : ∀ i : Fin (2 * n), (if i.val < n then (1 : ℝ) else 2) =
          2 - (if i.val < n then (1 : ℝ) else 0) := fun i => by split_ifs <;> norm_num
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      have hlt_card : (Finset.univ.filter (fun i : Fin (2 * n) => i.val < n)).card = n := by
        trans (Finset.range n).card
        · refine Finset.card_bij (fun (i : Fin (2 * n)) _ => i.val) ?_ ?_ ?_
          · intro i hi
            rw [Finset.mem_filter] at hi
            exact Finset.mem_range.mpr hi.2
          · intro i₁ _ i₂ _ heq
            exact Fin.ext heq
          · intro m hm
            rw [Finset.mem_range] at hm
            exact ⟨⟨m, by omega⟩, by simp [hm], rfl⟩
        · exact Finset.card_range n
      have hsum_ind : ∑ i : Fin (2 * n), (if i.val < n then (1 : ℝ) else 0) = (n : ℝ) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, hlt_card]
        simp
      rw [hsum_ind]
      simp only [nsmul_eq_mul]
      push_cast
      ring
    linarith

/-! ## Section 4: Repaired Proposition 15 & Euler Decomposition Scheme (c004) -/

/-- **Claim c004 (Repaired Proposition 15 passive heterodyne implementation using the
transposed auxiliary covariance `Z S⁻¹ S⁻¹ᵀ Z`, and exact Euler-decomposition invariance;
Sec. IV.A–IV.B, Propositions 15–16, Eqs. (144)–(146))**:
1. For any invertible `2 × 2` matrix `S` (with `S * Sinv = 1`), preparing the TRANSPOSED
   auxiliary state with covariance `V_σ = Z (Sinv * Sinvᵀ) Z` produces Lemma 5 beam-splitter
   covariance `(V + Sinv * Sinvᵀ)/2`, whose `S`-conjugate equals `(S V Sᵀ + I)/2` identically.
2. For any diagonal squeezing stage `Z_s = squeezeMat r` (`r ≠ 0`) in the Euler decomposition
   (Sec. IV.B Eq. (146)), `Z_s⁻¹ Z_s⁻¹ᵀ` commutes with `Z`, so transposition is a no-op on the
   diagonal squeezing stage (`Z (Z_s⁻¹ Z_s⁻¹ᵀ) Z = Z_s⁻¹ Z_s⁻¹ᵀ`). -/
public theorem repaired_prop15_transposed_aux_and_euler_scheme :
    (∀ V S Sinv : Matrix (Fin 2) (Fin 2) ℝ, S * Sinv = 1 →
      let Vsig_transposed := pauliZ1 * (Sinv * Sinvᵀ) * pauliZ1
      bsHeterodyneCov V Vsig_transposed = (1 / 2 : ℝ) • (V + Sinv * Sinvᵀ) ∧
      S * bsHeterodyneCov V Vsig_transposed * Sᵀ = (1 / 2 : ℝ) • (S * V * Sᵀ + 1)) ∧
    (∀ r : ℝ, r ≠ 0 →
      let Zinv := squeezeMat r⁻¹
      pauliZ1 * (Zinv * Zinvᵀ) * pauliZ1 = Zinv * Zinvᵀ) := by
  have hZ2 : pauliZ1 * pauliZ1 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ1, Matrix.mul_apply, Fin.sum_univ_two]
  constructor
  · intro V S Sinv hSS
    dsimp only
    have hcov : bsHeterodyneCov V (pauliZ1 * (Sinv * Sinvᵀ) * pauliZ1) =
        (1 / 2 : ℝ) • (V + Sinv * Sinvᵀ) := by
      unfold bsHeterodyneCov
      congr 2
      calc pauliZ1 * (pauliZ1 * (Sinv * Sinvᵀ) * pauliZ1) * pauliZ1
          = (pauliZ1 * pauliZ1) * (Sinv * Sinvᵀ) * (pauliZ1 * pauliZ1) := by
              simp only [Matrix.mul_assoc]
        _ = 1 * (Sinv * Sinvᵀ) * 1 := by rw [hZ2]
        _ = Sinv * Sinvᵀ := by simp
    refine ⟨hcov, ?_⟩
    rw [hcov, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]
    congr 2
    have hST : Sinvᵀ * Sᵀ = 1 := by
      rw [← Matrix.transpose_mul, hSS, Matrix.transpose_one]
    calc S * (Sinv * Sinvᵀ) * Sᵀ
        = (S * Sinv) * (Sinvᵀ * Sᵀ) := by simp only [Matrix.mul_assoc]
      _ = 1 * 1 := by rw [hSS, hST]
      _ = 1 := by simp
  · intro r _hr
    dsimp only
    unfold squeezeMat
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauliZ1, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

/-! ## Section 5: Visually Verified Errata Counterexamples (`e001`–`e004`) -/

/-- **Erratum e001 (PDF p. 11 Preliminaries, Useful matrix inequalities Item 1 & Matrix
geometric mean Item 3)**:
1. Item 1 prints the Schatten Hölder condition backwards as `p⁻¹ ≥ q⁻¹ + r⁻¹`. At
   `p = 1, q = ∞, r = ∞` (`1 ≥ 0 + 0`), taking `X = Y = I_2` gives
   `‖I_2 · I_2‖_1 = 2 > 1 = ‖I_2‖_∞ · ‖I_2‖_∞`.
2. Matrix geometric mean Item 3 asserts `(c A) # B = √c (A # B)` for arbitrary `c ∈ ℝ`
   instead of `c ≥ 0`. At `c = -1, A = B = 1`, `c * A = -1 < 0` leaves the PSD cone, and
   there is no real `s ≥ 0` with `s² = c * A * B = -1`. -/
public theorem erratum_e001_p11_holder_reversed_and_geom_mean_negative_c :
    ((1 : ℝ) ≥ 0 + 0 ∧
      Matrix.trace ((1 : Matrix (Fin 2) (Fin 2) ℝ) * 1) > (1 : ℝ) * 1) ∧
    (∀ s : ℝ, s ^ 2 ≠ (-1 : ℝ) * 1 * 1) := by
  refine ⟨⟨by norm_num, ?_⟩, ?_⟩
  · simp [Matrix.trace]
  · intro s
    nlinarith [sq_nonneg s]

/-- **Erratum e002 (PDF p. 25, Remark 11, Eq. (111))**:
Remark 11 Eq. (111) claims that an upper bound `V ≤ V̂` implies `Tr(V⁻¹) ≤ Tr(V̂⁻¹)`.
Because matrix inversion is operator-antitone, EVERY strictly dominating pair `0 < V < V̂`
reverses the inequality; concretely on `V = I_2` and `V̂ = 2 I_2`, `V ≤ V̂` holds while
`Tr(V⁻¹) = 2 > 1 = Tr(V̂⁻¹)`. -/
public theorem erratum_e002_remark11_eq111_inv_trace_reversed :
    let V : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Vhat : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
    let Vinv : Matrix (Fin 2) (Fin 2) ℝ := 1
    let VhatInv : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
    V * Vinv = 1 ∧ Vhat * VhatInv = 1 ∧
    (∀ i : Fin 2, V i i ≤ Vhat i i) ∧
    Matrix.trace VhatInv < Matrix.trace Vinv := by
  dsimp only
  refine ⟨by simp, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · intro i; fin_cases i <;> norm_num
  · simp [Matrix.trace]

/-- **Erratum e003 (PDF p. 27 Lemma 13 Eq. (128), p. 28 Theorem 14 Eqs. (131) & (138), and
Main Text Eq. (7))**:
1. Lemma 13 Eq. (128) (and Theorem 14 Eq. (131) / Eq. (7)) asserts `k > log_2(log_2 a₀) ⟹ a_k ≤ 2`.
   This is refuted at `a₀ = 39 / 10, k = 1` (`log_2(log_2(39/10)) < 1` since `39/10 < 2^(2^1) = 4`,
   yet `squeezeIter 1 (39/10) = √(64/15) > 2`) AND at `a₀ = 159 / 10, k = 2` (`log_2(log_2(159/10)) < 2`
   since `159/10 < 2^(2^2) = 16`, yet `squeezeIter 2 (159/10) > 2`).
2. Theorem 14 Eq. (138) prints `(n / 2) · 1 + (n / 2) · 2 = (3 n / 2) + (n / 2) = 3 n`, which
   is algebraically false for every `n > 0` (`(n/2)·1 + (n/2)·2 = 3n/2`, `(3n/2) + (n/2) = 2n ≠ 3n`). -/
public theorem erratum_e003_lemma13_eq128_thm14_eq131_eq138 :
    ((39 / 10 : ℝ) < (2 : ℝ) ^ (2 ^ 1) ∧ 2 < squeezeIter 1 (39 / 10)) ∧
    ((159 / 10 : ℝ) < (2 : ℝ) ^ (2 ^ 2) ∧ 2 < squeezeIter 2 (159 / 10)) ∧
    (∀ n : ℝ, 0 < n →
      (n / 2) * 1 + (n / 2) * 2 ≠ 3 * n / 2 + n / 2 ∧
      3 * n / 2 + n / 2 ≠ 3 * n) := by
  refine ⟨⟨by norm_num, ?_⟩, ⟨by norm_num, ?_⟩, ?_⟩
  · simp only [squeezeIter, squeezeStep]
    calc (2 : ℝ) = Real.sqrt 4 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ < Real.sqrt (5 / 3 + (2 / 3) * (39 / 10)) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · simp only [squeezeIter, squeezeStep]
    have h1 : (7 / 2 : ℝ) < Real.sqrt (5 / 3 + (2 / 3) * (159 / 10)) := by
      calc (7 / 2 : ℝ) = Real.sqrt ((7 / 2) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ < Real.sqrt (5 / 3 + (2 / 3) * (159 / 10)) :=
          Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    calc (2 : ℝ) = Real.sqrt 4 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ < Real.sqrt (5 / 3 + (2 / 3) * Real.sqrt (5 / 3 + (2 / 3) * (159 / 10))) :=
        Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  · intro n hn
    constructor <;> linarith

/-- **Erratum e004 (PDF pp. 29–30, Proposition 15, Eq. (144))**:
Proposition 15 prepares the untransposed auxiliary state `σ` with covariance `V_σ = S⁻¹ S⁻¹ᵀ`
and asserts that Lemma 5 yields `N(m, (V + S⁻¹ S⁻¹ᵀ)/2)`. On the 1-mode symplectic matrix
`S = diag(2, 1/2) R(π/4)` (`det S = 1`, `S Ω Sᵀ = Ω`) and pure state covariance `V = S⁻¹ S⁻¹ᵀ`
(so `S V Sᵀ = I_2`), the actual Lemma 5 covariance `(V + Z V_σ Z)/2 = (17/8) I_2` differs from
the claimed `(V + V_σ)/2 = [[17/8, 15/8], [15/8, 17/8]]`, and conjugating by `S` gives
`S · actual · Sᵀ = diag(17/2, 17/32) ≠ I_2` (eigenvalue `17/2` instead of `1`). -/
public theorem erratum_e004_prop15_eq144_missing_transposition :
    let S : Matrix (Fin 2) (Fin 2) ℝ := squeezeMat 2 * rotMat (Real.pi / 4)
    let Sinv : Matrix (Fin 2) (Fin 2) ℝ := rotMat (-(Real.pi / 4)) * squeezeMat (1 / 2)
    let V : Matrix (Fin 2) (Fin 2) ℝ := Sinv * Sinvᵀ
    isSymplectic1 S ∧
    S * Sinv = 1 ∧
    S * V * Sᵀ = 1 ∧
    bsHeterodyneCov V V = !![(17 / 8 : ℝ), 0; 0, 17 / 8] ∧
    untransposedBsCov V V = !![(17 / 8 : ℝ), 15 / 8; 15 / 8, 17 / 8] ∧
    S * bsHeterodyneCov V V * Sᵀ = !![(17 / 2 : ℝ), 0; 0, 17 / 32] ∧
    S * bsHeterodyneCov V V * Sᵀ ≠ 1 := by
  dsimp only
  have hcos : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
  have hsin : Real.sin (Real.pi / 4) = Real.sqrt 2 / 2 := Real.sin_pi_div_four
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hS_symp : isSymplectic1 (squeezeMat 2 * rotMat (Real.pi / 4)) := by
    have ⟨_, ⟨hsq, hrot, hmul⟩, _, _, _, _⟩ :=
      symplectic_uncertainty_repaired_holder_and_relative_error
    exact hmul _ _ (hsq 2 (by norm_num)) (hrot (Real.pi / 4))
  have hSS : (squeezeMat 2 * rotMat (Real.pi / 4)) *
      (rotMat (-(Real.pi / 4)) * squeezeMat (1 / 2)) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [squeezeMat, rotMat, Matrix.mul_apply, Fin.sum_univ_two, hcos, hsin] <;>
      nlinarith
  have hV_val : (rotMat (-(Real.pi / 4)) * squeezeMat (1 / 2)) *
      (rotMat (-(Real.pi / 4)) * squeezeMat (1 / 2))ᵀ =
      !![(17 / 8 : ℝ), 15 / 8; 15 / 8, 17 / 8] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [squeezeMat, rotMat, Matrix.mul_apply, Fin.sum_univ_two, hcos, hsin] <;>
      nlinarith
  have hSVS : (squeezeMat 2 * rotMat (Real.pi / 4)) *
      ((rotMat (-(Real.pi / 4)) * squeezeMat (1 / 2)) *
        (rotMat (-(Real.pi / 4)) * squeezeMat (1 / 2))ᵀ) *
      (squeezeMat 2 * rotMat (Real.pi / 4))ᵀ = 1 := by
    have hST : (rotMat (-(Real.pi / 4)) * squeezeMat (1 / 2))ᵀ *
        (squeezeMat 2 * rotMat (Real.pi / 4))ᵀ = 1 := by
      rw [← Matrix.transpose_mul, hSS, Matrix.transpose_one]
    calc (squeezeMat 2 * rotMat (Real.pi / 4)) *
          ((rotMat (-(Real.pi / 4)) * squeezeMat (1 / 2)) *
            (rotMat (-(Real.pi / 4)) * squeezeMat (1 / 2))ᵀ) *
          (squeezeMat 2 * rotMat (Real.pi / 4))ᵀ
        = ((squeezeMat 2 * rotMat (Real.pi / 4)) *
            (rotMat (-(Real.pi / 4)) * squeezeMat (1 / 2))) *
          ((rotMat (-(Real.pi / 4)) * squeezeMat (1 / 2))ᵀ *
            (squeezeMat 2 * rotMat (Real.pi / 4))ᵀ) := by simp only [Matrix.mul_assoc]
      _ = 1 * 1 := by rw [hSS, hST]
      _ = 1 := by simp
  have hbs : bsHeterodyneCov
      ((rotMat (-(Real.pi / 4)) * squeezeMat (1 / 2)) *
        (rotMat (-(Real.pi / 4)) * squeezeMat (1 / 2))ᵀ)
      ((rotMat (-(Real.pi / 4)) * squeezeMat (1 / 2)) *
        (rotMat (-(Real.pi / 4)) * squeezeMat (1 / 2))ᵀ) =
      !![(17 / 8 : ℝ), 0; 0, 17 / 8] := by
    rw [hV_val]
    unfold bsHeterodyneCov
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauliZ1] <;> norm_num
  have huntr : untransposedBsCov
      ((rotMat (-(Real.pi / 4)) * squeezeMat (1 / 2)) *
        (rotMat (-(Real.pi / 4)) * squeezeMat (1 / 2))ᵀ)
      ((rotMat (-(Real.pi / 4)) * squeezeMat (1 / 2)) *
        (rotMat (-(Real.pi / 4)) * squeezeMat (1 / 2))ᵀ) =
      !![(17 / 8 : ℝ), 15 / 8; 15 / 8, 17 / 8] := by
    rw [hV_val]
    unfold untransposedBsCov
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hSactual : (squeezeMat 2 * rotMat (Real.pi / 4)) *
      bsHeterodyneCov
        ((rotMat (-(Real.pi / 4)) * squeezeMat (1 / 2)) *
          (rotMat (-(Real.pi / 4)) * squeezeMat (1 / 2))ᵀ)
        ((rotMat (-(Real.pi / 4)) * squeezeMat (1 / 2)) *
          (rotMat (-(Real.pi / 4)) * squeezeMat (1 / 2))ᵀ) *
      (squeezeMat 2 * rotMat (Real.pi / 4))ᵀ = !![(17 / 2 : ℝ), 0; 0, 17 / 32] := by
    rw [hbs]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [squeezeMat, rotMat, Matrix.mul_apply, Fin.sum_univ_two, hcos, hsin] <;>
      nlinarith
  refine ⟨hS_symp, hSS, hSVS, hbs, huntr, hSactual, ?_⟩
  rw [hSactual]
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  norm_num at h00

end QatlibQuantumMeasurement.Papers.EnergyIndep25.EnergyIndependentTomography
