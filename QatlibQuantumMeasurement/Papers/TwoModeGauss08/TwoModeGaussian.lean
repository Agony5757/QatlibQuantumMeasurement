module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Two-mode Gaussian covariance reconstruction via LOCC (arXiv:0807.1362v1)

Formalization of the algebraic core of Rigolin and de Oliveira, *Complete State
Reconstruction of a Two-Mode Gaussian State via Local Operations and Classical
Communication* (arXiv:0807.1362v1).

The covariance matrix of Eq. (1) is parameterized by the six-parameter block form
`V = [[V₁, C], [Cᴴ, V₂]]`.  The local parity projection of Eq. (2) and the local
vacuum projection of Eq. (5) produce Schur complements `Γ₁`, `Π₁` whose entries are
the scalar combinations `γ, δ` (Eqs. (3), (4)) and `α, β` (Eqs. (6), (7)).  The
recovery identities of Eqs. (8), (10) and the derivation step of Eq. (11) are proved
below, together with Simon's symplectic invariants and the separability test.
-/

open scoped ComplexOrder
open scoped Matrix

namespace QatlibQuantumMeasurement.Papers.TwoModeGauss08

@[expose] public section

/-! ### Scalar preliminaries on `ℂ` -/

/-- Squared modulus `|z|² = (Re z)² + (Im z)²`, the real quantity `|m|²` used
throughout Eqs. (3)–(12). -/
public def absSq (z : ℂ) : ℝ := z.re ^ 2 + z.im ^ 2

/-- The real part is blind to conjugation, `(z*)re = z.re`; used in Eqs. (3) and (6). -/
public theorem star_re (z : ℂ) : (star z).re = z.re := by
  simp

/-- Conjugation flips the imaginary part, `(z*)im = -z.im`. -/
public theorem star_im (z : ℂ) : (star z).im = -z.im := by
  simp

/-- Real parameters such as `n₁, n₂` are fixed by `star` inside `ℂ`, as used in Eq. (1). -/
public theorem star_ofReal (r : ℝ) : star (r : ℂ) = (r : ℂ) := by
  apply Complex.ext
  · simp
  · simp

/-- `z z* = |z|²`, the positivity identity behind `det V_j = n_j² - |m_j|²`. -/
public theorem mul_star_self (z : ℂ) : z * star z = ((absSq z : ℝ) : ℂ) := by
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.ofReal_re, Complex.star_def, Complex.conj_re, Complex.conj_im, absSq]
    ring
  · simp only [Complex.mul_im, Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im, absSq]
    ring

/-- The squared modulus is nonnegative. -/
public theorem absSq_nonneg (z : ℂ) : 0 ≤ absSq z := by
  have h1 : (0 : ℝ) ≤ z.re ^ 2 := sq_nonneg z.re
  have h2 : (0 : ℝ) ≤ z.im ^ 2 := sq_nonneg z.im
  unfold absSq
  linarith

/-- The squared modulus is multiplicative, `|z w|² = |z|² |w|²`; this turns Eq. (8)
into the modulus identity `|ms mc| = |β - δ|`. -/
public theorem absSq_mul (z w : ℂ) : absSq (z * w) = absSq z * absSq w := by
  unfold absSq
  simp [Complex.mul_re, Complex.mul_im]
  ring

/-- Conjugation preserves the squared modulus. -/
public theorem absSq_star (z : ℂ) : absSq (star z) = absSq z := by
  unfold absSq
  rw [star_re, star_im]
  ring

/-- A complex number with vanishing squared modulus is zero. -/
public theorem absSq_eq_zero {z : ℂ} (h : absSq z = 0) : z = 0 := by
  have hre : z.re = 0 := by
    have h1 : z.re ^ 2 = 0 := by
      unfold absSq at h
      nlinarith
    exact sq_eq_zero_iff.mp h1
  have him : z.im = 0 := by
    have h1 : z.im ^ 2 = 0 := by
      unfold absSq at h
      nlinarith
    exact sq_eq_zero_iff.mp h1
  exact Complex.ext hre him

/-- `|z|² = 0` exactly when `z = 0`. -/
public theorem absSq_eq_zero_iff (z : ℂ) : absSq z = 0 ↔ z = 0 := by
  constructor
  · exact absSq_eq_zero
  · rintro rfl
    simp [absSq]

/-! ### Block covariance data of Eq. (1) -/

/-- The six parameters of the covariance matrix (1) of a zero-mean two-mode Gaussian
state: `n₁, m₁` for mode 1, `n₂, m₂` for mode 2, and the correlations `ms, mc`. -/
public structure CovData where
  /-- Local mean photon number of mode 1. -/
  n1 : ℝ
  /-- Local off-diagonal covariance `m₁` of mode 1. -/
  m1 : ℂ
  /-- Local mean photon number of mode 2. -/
  n2 : ℝ
  /-- Local off-diagonal covariance `m₂` of mode 2. -/
  m2 : ℂ
  /-- Correlation parameter `m_s` of Eq. (1). -/
  ms : ℂ
  /-- Correlation parameter `m_c` of Eq. (1). -/
  mc : ℂ

/-- The local covariance block `[[n, m], [m*, n]]` of a single mode. -/
public def localCov (n : ℝ) (m : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(n : ℂ), m; star m, (n : ℂ)]

/-- The correlation block `C = [[ms, mc], [mc*, ms*]]` of Eq. (1). -/
public def corrBlock (ms mc : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![ms, mc; star mc, star ms]

/-- `V₁`, the local covariance matrix of mode 1 in Eq. (1). -/
public def V1 (p : CovData) : Matrix (Fin 2) (Fin 2) ℂ := localCov p.n1 p.m1

/-- `V₂`, the local covariance matrix of mode 2 in Eq. (1). -/
public def V2 (p : CovData) : Matrix (Fin 2) (Fin 2) ℂ := localCov p.n2 p.m2

/-- `C`, the correlation matrix between the two modes in Eq. (1). -/
public def Corr (p : CovData) : Matrix (Fin 2) (Fin 2) ℂ := corrBlock p.ms p.mc

/-- The full `4 × 4` covariance matrix `V` of Eq. (1), in the mode order `(1, 2)`. -/
public def covMatrix (p : CovData) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![(p.n1 : ℂ), p.m1, p.ms, p.mc;
     star p.m1, (p.n1 : ℂ), star p.mc, star p.ms;
     star p.ms, p.mc, (p.n2 : ℂ), p.m2;
     star p.mc, p.ms, star p.m2, (p.n2 : ℂ)]

/-- The single-mode symplectic form `Z = diag(1, -1)` of the covariance formalism. -/
public def zMat : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), 0; 0, (-1 : ℂ)]

/-- The matrix `E = diag(Z, Z)` entering the uncertainty relation `V + E/2 ⪰ 0`. -/
public def E4 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![(1 : ℂ), 0, 0, 0;
     0, (-1 : ℂ), 0, 0;
     0, 0, (1 : ℂ), 0;
     0, 0, 0, (-1 : ℂ)]

/-- `V₁` is Hermitian, as required of a covariance block in Eq. (1). -/
public theorem V1_conjTranspose (p : CovData) : (V1 p)ᴴ = V1 p := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [V1, localCov, star_ofReal]

/-- `V₂` is Hermitian, as required of a covariance block in Eq. (1). -/
public theorem V2_conjTranspose (p : CovData) : (V2 p)ᴴ = V2 p := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [V2, localCov, star_ofReal]

/-- The covariance matrix `V` of Eq. (1) is Hermitian. -/
public theorem covMatrix_conjTranspose (p : CovData) : (covMatrix p)ᴴ = covMatrix p := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [covMatrix, star_ofReal]

/-- Determinant of a local block: `det V_j = n_j² - |m_j|²`. -/
public theorem det_localCov (n : ℝ) (m : ℂ) :
    (localCov n m).det = (n : ℂ) ^ 2 - ((absSq m : ℝ) : ℂ) := by
  unfold localCov
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [mul_star_self]
  ring

/-- Determinant of the correlation block: `det C = |ms|² - |mc|²`, which is `I₃`. -/
public theorem det_corrBlock (ms mc : ℂ) :
    (corrBlock ms mc).det = ((absSq ms : ℝ) : ℂ) - ((absSq mc : ℝ) : ℂ) := by
  unfold corrBlock
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [mul_star_self, mul_star_self]

/-- `Z² = 1`: the symplectic form is an involution. -/
public theorem zMat_mul_self : zMat * zMat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [zMat, Matrix.mul_apply, Fin.sum_univ_two]

/-- `Z` is Hermitian. -/
public theorem zMat_conjTranspose : zMatᴴ = zMat := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [zMat]

/-- `Z` is a symplectic matrix, `Z Z Zᴴ = Z`. -/
public theorem zMat_symplectic : zMat * zMat * zMatᴴ = zMat := by
  rw [zMat_conjTranspose, zMat_mul_self, one_mul]

/-! ### Simon's symplectic invariants -/

/-- Determinant of a local block in scalar form, `n² - |m|²`. -/
public def detLocal (n : ℝ) (m : ℂ) : ℝ := n ^ 2 - absSq m

/-- Simon invariant `I₁ = det V₁`. -/
public def I1 (p : CovData) : ℝ := detLocal p.n1 p.m1

/-- Simon invariant `I₂ = det V₂`; the `n₂² - |m₂|²` of Eqs. (3) and (4). -/
public def I2 (p : CovData) : ℝ := detLocal p.n2 p.m2

/-- Simon invariant `I₃ = det C = |ms|² - |mc|²`. -/
public def I3 (p : CovData) : ℝ := absSq p.ms - absSq p.mc

/-- `det V₂ = n₂² - |m₂|²` as a complex identity, the normalisation used in Eq. (2). -/
public theorem detV2_eq (p : CovData) : ((detLocal p.n2 p.m2 : ℝ) : ℂ) = (V2 p).det := by
  simp only [V2, detLocal, det_localCov]
  push_cast
  ring

/-- `I₃` is the determinant of the correlation block of Eq. (1). -/
public theorem I3_eq_det_corrBlock (p : CovData) : ((I3 p : ℝ) : ℂ) = (Corr p).det := by
  simp only [I3, Corr, det_corrBlock]
  push_cast
  ring

/-! ### Local measurement data: Eqs. (2)–(7) -/

/-- Eq. (3): `γ = n₂(|mc|² + |ms|²) - 2 Re(m₂ ms mc*)`. -/
public def gamma (p : CovData) : ℝ :=
  p.n2 * (absSq p.mc + absSq p.ms) - 2 * (p.m2 * p.ms * star p.mc).re

/-- Eq. (4): `δ = 2 n₂ ms mc - m₂* mc² - m₂ ms²`. -/
public def delta (p : CovData) : ℂ :=
  (2 : ℂ) * (p.n2 : ℂ) * p.ms * p.mc - star p.m2 * p.mc ^ 2 - p.m2 * p.ms ^ 2

/-- Eq. (6): `α = (n₂ + 1/2)(|mc|² + |ms|²) - 2 Re(m₂ ms mc*)`. -/
public noncomputable def alpha (p : CovData) : ℝ :=
  (p.n2 + 1 / 2) * (absSq p.mc + absSq p.ms) - 2 * (p.m2 * p.ms * star p.mc).re

/-- Eq. (7): `β = 2(n₂ + 1/2) ms mc - m₂* mc² - m₂ ms²`. -/
public noncomputable def beta (p : CovData) : ℂ :=
  (2 : ℂ) * ((p.n2 : ℂ) + 1 / 2) * p.ms * p.mc - star p.m2 * p.mc ^ 2 - p.m2 * p.ms ^ 2

/-- Eq. (8): subtracting Eq. (4) from Eq. (7) gives `β - δ = ms mc`. -/
public theorem beta_sub_delta (p : CovData) : beta p - delta p = p.ms * p.mc := by
  simp only [beta, delta]
  ring

/-- Eqs. (3) and (6) differ by half the total correlation strength, `α - γ = (|mc|² + |ms|²)/2`. -/
public theorem alpha_sub_gamma (p : CovData) :
    alpha p - gamma p = (absSq p.mc + absSq p.ms) / 2 := by
  simp only [alpha, gamma]
  ring

/-- Eq. (10): `|mc|² + |ms|² = 2(α - γ)`. -/
public theorem moduli_sum (p : CovData) :
    absSq p.mc + absSq p.ms = 2 * (alpha p - gamma p) := by
  have h := alpha_sub_gamma p
  linarith

/-- The derivation step of Eq. (11): `α = (2n₂ + 1)(α - γ) - 2 Re(m₂ ms mc*)`. -/
public theorem alpha_phase_identity (p : CovData) :
    alpha p = (2 * p.n2 + 1) * (alpha p - gamma p) - 2 * (p.m2 * p.ms * star p.mc).re := by
  simp only [alpha, gamma]
  ring

/-- Eq. (8) as a modulus identity, `|ms mc| = |β - δ|`. -/
public theorem absSq_beta_sub_delta (p : CovData) :
    absSq (beta p - delta p) = absSq p.ms * absSq p.mc := by
  rw [beta_sub_delta, absSq_mul]

/-! ### The Schur complement `Γ₁` of Eq. (2) -/

/-- Eq. (2): the diagonal Schur-complement entry `η₁ = n₁ - γ/det V₂`. -/
public noncomputable def eta1 (p : CovData) : ℝ := p.n1 - gamma p / detLocal p.n2 p.m2

/-- Eq. (2): the off-diagonal Schur-complement entry `μ₁ = m₁ - δ/det V₂`. -/
public noncomputable def mu1 (p : CovData) : ℂ :=
  p.m1 - delta p / ((detLocal p.n2 p.m2 : ℝ) : ℂ)

/-- The Schur complement `Γ₁ = V₁ - C V₂⁻¹ Cᴴ` of Eq. (2) in Gaussian-operator form. -/
public noncomputable def Gamma1 (p : CovData) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(eta1 p : ℂ), mu1 p; star (mu1 p), (eta1 p : ℂ)]

/-- Eq. (3) in solved form: `γ = (n₁ - η₁) det V₂`. -/
public theorem gamma_eq_eta (p : CovData) (h : detLocal p.n2 p.m2 ≠ 0) :
    gamma p = (p.n1 - eta1 p) * detLocal p.n2 p.m2 := by
  simp only [eta1]
  field_simp
  ring

/-- Eq. (4) in solved form: `δ = (m₁ - μ₁) det V₂`. -/
public theorem delta_eq_mu (p : CovData) (h : ((detLocal p.n2 p.m2 : ℝ) : ℂ) ≠ 0) :
    delta p = (p.m1 - mu1 p) * ((detLocal p.n2 p.m2 : ℝ) : ℂ) := by
  simp only [mu1]
  field_simp
  ring

/-- `det Γ₁ = η₁² - |μ₁|²`, the value of `det V` used in `I_V`. -/
public theorem det_Gamma1 (p : CovData) :
    (Gamma1 p).det = ((eta1 p : ℝ) : ℂ) ^ 2 - ((absSq (mu1 p) : ℝ) : ℂ) := by
  unfold Gamma1
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [mul_star_self]
  ring

/-! ### The vacuum projection `Π₁` of Eq. (5) -/

/-- The shifted block `V_j + I/2` whose determinant normalises Eq. (5). -/
public noncomputable def shiftedLocal (n : ℝ) (m : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((n + 1 / 2 : ℝ) : ℂ), m; star m, ((n + 1 / 2 : ℝ) : ℂ)]

/-- `det(V_j + I/2) = (n_j + 1/2)² - |m_j|²`. -/
public theorem det_shiftedLocal (n : ℝ) (m : ℂ) :
    (shiftedLocal n m).det = (((n + 1 / 2) ^ 2 - absSq m : ℝ) : ℂ) := by
  unfold shiftedLocal
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [mul_star_self]
  push_cast
  ring

/-- The vacuum-projection normalisation `(n₂ + 1/2)² - |m₂|²` of Eq. (5). -/
public noncomputable def detVac (p : CovData) : ℝ := (p.n2 + 1 / 2) ^ 2 - absSq p.m2

/-- `(n₂ + 1/2)² - |m₂|²` is the determinant of `V₂ + I/2`, i.e. of Eq. (5). -/
public theorem detVac_eq_det (p : CovData) :
    ((detVac p : ℝ) : ℂ) = (shiftedLocal p.n2 p.m2).det := by
  simp [detVac, det_shiftedLocal]

/-- Eq. (5): `ξ₁ = n₁ - α/((n₂ + 1/2)² - |m₂|²)`. -/
public noncomputable def xi1 (p : CovData) : ℝ := p.n1 - alpha p / detVac p

/-- Eq. (5): `ν₁ = m₁ - β/((n₂ + 1/2)² - |m₂|²)`. -/
public noncomputable def nu1 (p : CovData) : ℂ := p.m1 - beta p / ((detVac p : ℝ) : ℂ)

/-- The vacuum-projection covariance matrix `Π₁` of Eq. (5). -/
public noncomputable def Pi1 (p : CovData) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(xi1 p : ℂ), nu1 p; star (nu1 p), (xi1 p : ℂ)]

/-- Eq. (6) in solved form: `α = (n₁ - ξ₁)((n₂ + 1/2)² - |m₂|²)`. -/
public theorem alpha_eq_xi (p : CovData) (h : detVac p ≠ 0) :
    alpha p = (p.n1 - xi1 p) * detVac p := by
  simp only [xi1]
  field_simp
  ring

/-- Eq. (7) in solved form: `β = (m₁ - ν₁)((n₂ + 1/2)² - |m₂|²)`. -/
public theorem beta_eq_nu (p : CovData) (h : ((detVac p : ℝ) : ℂ) ≠ 0) :
    beta p = (p.m1 - nu1 p) * ((detVac p : ℝ) : ℂ) := by
  simp only [nu1]
  field_simp
  ring

/-- `det Π₁ = ξ₁² - |ν₁|²`. -/
public theorem det_Pi1 (p : CovData) :
    (Pi1 p).det = ((xi1 p : ℝ) : ℂ) ^ 2 - ((absSq (nu1 p) : ℝ) : ℂ) := by
  unfold Pi1
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [mul_star_self]
  ring

/-! ### Simon's separability test -/

/-- The determinant part `I_V = det V = det V₂ · det Γ₁` of the fourth invariant. -/
public noncomputable def IV (p : CovData) : ℝ := detLocal p.n2 p.m2 * (eta1 p ^ 2 - absSq (mu1 p))

/-- Simon's invariant `I₄ = I₁I₂ + I₃² - I_V`. -/
public noncomputable def I4 (p : CovData) : ℝ := I1 p * I2 p + I3 p ^ 2 - IV p

/-- Simon's separability gap `I₁I₂ + (1/4 - |I₃|)² - I₄ - (I₁ + I₂)/4`. -/
public noncomputable def simonGap (p : CovData) : ℝ :=
  I1 p * I2 p + (1 / 4 - |I3 p|) ^ 2 - I4 p - (I1 p + I2 p) / 4

/-- Simon's criterion: the two-mode Gaussian state is entangled iff the gap is negative. -/
public noncomputable def IsEntangled (p : CovData) : Prop := simonGap p < 0

/-- `|a - b| = a + b` for nonnegative reals iff one of `a`, `b` vanishes. -/
public theorem abs_sub_eq_add_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a - b| = a + b ↔ a = 0 ∨ b = 0 := by
  constructor
  · intro h
    rcases le_or_gt a b with hle | hlt
    · rw [abs_of_nonpos (by linarith)] at h
      left
      linarith
    · rw [abs_of_pos (by linarith)] at h
      right
      linarith
  · rintro (rfl | rfl)
    · simp [abs_of_nonneg hb]
    · simp [abs_of_nonneg ha]

/-- The test `|I₃| = 2(α - γ)` of Eq. (10) detects a vanishing correlation parameter. -/
public theorem I3_abs_eq_iff (p : CovData) :
    |I3 p| = 2 * (alpha p - gamma p) ↔ absSq p.ms = 0 ∨ absSq p.mc = 0 := by
  have h : 2 * (alpha p - gamma p) = absSq p.ms + absSq p.mc := by
    have h' := moduli_sum p
    linarith
  rw [h]
  show |absSq p.ms - absSq p.mc| = absSq p.ms + absSq p.mc ↔ _
  exact abs_sub_eq_add_iff (absSq_nonneg p.ms) (absSq_nonneg p.mc)

/-- One vanishing correlation parameter makes `|I₃| = 2(α - γ)`. -/
public theorem I3_abs_eq_of_corr_zero (p : CovData)
    (h : absSq p.ms = 0 ∨ absSq p.mc = 0) : |I3 p| = 2 * (alpha p - gamma p) :=
  (I3_abs_eq_iff p).mpr h

/-- `|I₃| = 2(α - γ)` forces `ms = 0` or `mc = 0`. -/
public theorem corr_eq_zero_of_I3_abs_eq (p : CovData)
    (h : |I3 p| = 2 * (alpha p - gamma p)) : p.ms = 0 ∨ p.mc = 0 := by
  rcases (I3_abs_eq_iff p).mp h with h' | h'
  · exact Or.inl (absSq_eq_zero h')
  · exact Or.inr (absSq_eq_zero h')

/-! ### The `C = 0` local signature -/

/-- If `C = 0` then `γ = 0`, so that `Γ₁ = V₁` locally (Eq. (2)). -/
public theorem gamma_eq_zero (p : CovData) (hms : p.ms = 0) (hmc : p.mc = 0) :
    gamma p = 0 := by
  simp [gamma, hms, hmc, absSq]

/-- If `C = 0` then `δ = 0`. -/
public theorem delta_eq_zero (p : CovData) (hms : p.ms = 0) (hmc : p.mc = 0) :
    delta p = 0 := by
  simp [delta, hms, hmc]

/-- Absence of correlations is locally invisible: `C = 0` gives `Γ₁ = V₁`. -/
public theorem Gamma1_eq_V1 (p : CovData) (_h : detLocal p.n2 p.m2 ≠ 0)
    (hms : p.ms = 0) (hmc : p.mc = 0) : Gamma1 p = V1 p := by
  have hg : gamma p = 0 := gamma_eq_zero p hms hmc
  have hd : delta p = 0 := delta_eq_zero p hms hmc
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Gamma1, V1, localCov, eta1, mu1, hg, hd]

/-- Absence of correlations is locally invisible: `C = 0` gives `Π₁ = V₁`. -/
public theorem Pi1_eq_V1 (p : CovData) (_h : detVac p ≠ 0)
    (hms : p.ms = 0) (hmc : p.mc = 0) : Pi1 p = V1 p := by
  have ha : alpha p = 0 := by simp [alpha, hms, hmc, absSq]
  have hb : beta p = 0 := by simp [beta, hms, hmc]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Pi1, V1, localCov, xi1, nu1, ha, hb]

/-! ### Solvability of the moduli system -/

/-- `|ms|²` and `|mc|²` solve the quadratic with data `σ = |ms|² + |mc|²` and
`|τ|² = |ms mc|²`; this is the algebraic content of Eqs. (10) and (12). -/
public theorem moduli_discriminant (p : CovData) :
    (absSq p.mc - absSq p.ms) ^ 2
      = (absSq p.mc + absSq p.ms) ^ 2 - 4 * (absSq (p.ms * p.mc)) := by
  rw [absSq_mul]
  ring

/-- The same discriminant written through the locally measured invariants of Eqs. (6), (7). -/
public theorem moduli_discriminant_beta (p : CovData) :
    (absSq p.mc - absSq p.ms) ^ 2
      = (2 * (alpha p - gamma p)) ^ 2 - 4 * absSq (beta p - delta p) := by
  have h1 : 2 * (alpha p - gamma p) = absSq p.mc + absSq p.ms := by
    have h := moduli_sum p
    linarith
  have h2 : absSq (beta p - delta p) = absSq p.ms * absSq p.mc := absSq_beta_sub_delta p
  rw [h1, h2]
  ring

/-! ### Phase-recovery targets, Eqs. (9) and (11) -/

/-- Eq. (9) in cosine form: `cos(θs + θc)` recovered from `β - δ = ms mc`. -/
public noncomputable def cosThetaSum (p : CovData) : ℝ :=
  (beta p - delta p).re / Real.sqrt (absSq (beta p - delta p))

/-- Eq. (9) in sine form: `sin(θs + θc)` recovered from `β - δ = ms mc`. -/
public noncomputable def sinThetaSum (p : CovData) : ℝ :=
  (beta p - delta p).im / Real.sqrt (absSq (beta p - delta p))

/-- Eq. (11): the cosine of `θs - θc + θ2` recovered from locally measured data. -/
public noncomputable def cosThetaDiff (p : CovData) : ℝ :=
  (alpha p * p.n2 - gamma p * (p.n2 + 1 / 2)) /
    (Real.sqrt (absSq p.m2) * Real.sqrt (absSq (beta p - delta p)))

/-! ### Uncertainty-principle constraints -/

/-- The single-mode uncertainty relation `V_j + Z/2 ⪰ 0` of Eq. (1). -/
public noncomputable def LocallyPhysical (n : ℝ) (m : ℂ) : Prop :=
  (localCov n m + (1 / 2 : ℂ) • zMat).PosSemidef

/-- The two-mode uncertainty relation `V + E/2 ⪰ 0` of Eq. (1). -/
public noncomputable def SatisfiesGUP (p : CovData) : Prop :=
  (covMatrix p + (1 / 2 : ℂ) • E4).PosSemidef

end

end QatlibQuantumMeasurement.Papers.TwoModeGauss08
