module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Platonic Measurement Designs, Pure-State Cramér–Rao Fidelity Bounds, and Chernoff Prior

Formalization of the analytic results of

  M. D. de Burgh, N. K. Langford, A. C. Doherty, and A. Gilchrist,
  *Choice of Measurement Sets in Qubit Tomography*, Phys. Rev. A 78, 052122 (2008),
  arXiv:0706.3756v1.

Specifically, we prove:
1. **Appendix A, Eqs. (A1)–(A3)**: the pure-state Bloch fidelity `f_η(η̂) = (1 + r · r̂) / 2`
   achieves `f_η(η) = 1`, zero gradient `Df_η(η) = 0`, and exact negative-semidefinite Hessian
   `H(θ) = diag(-1/2, -(sin θ)² / 2)` (strictly negative definite off the poles).
2. **Appendix A, Eqs. (A4)–(A10)**: exact closed-form Fisher information matrix for an arbitrary
   set of `l` projective measurement axes, additivity over the product outcome distribution Eq. (A4),
   and the point-fidelity Cramér–Rao upper bound `F(η) ≤ 1 + (l / (2 N)) tr[H(η) I(η)⁻¹]`.
3. **Sec. V & Appendix A, Eq. (A11)**: exact Haar-averaged cube fidelity Cramér–Rao bound
   `y_cube = 13 / 12` (so `F_cube ≤ 1 - (13 / 12) / N`).
4. **Sec. IV**: explicit unit-norm Bloch axes for all five Platonic solids (tetrahedron, cube,
   octahedron, dodecahedron, icosahedron) together with their spherical 2-design isotropy identity
   `∑_i m_i a * m_i b = (l / 3) δ_{ab}`.
5. **Appendix B, Eqs. (B7)–(B8)**: exact algebraic reduction of the single-qubit Quantum Chernoff
   eigenvalue prior to `p(r) = (C / 2) (1 - √(1 - r²)) / √(1 - r²)` and its exact normalization
   integral over `[0, 1]` yielding `C = 4 / (π - 2)`.
-/

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.DeBurgh08

open MeasureTheory Filter
open scoped Topology

/-! ## Bloch Sphere Parameterization and Pure-State Fidelity Hessian (Eqs. (A1)–(A3)) -/

/-- Unit Bloch vector `r(θ, φ) = (sin θ cos φ, sin θ sin φ, cos θ)` in spherical polar coordinates
(Appendix A). -/
noncomputable def blochUnit (θ φ : ℝ) : Fin 3 → ℝ :=
  ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ]

/-- Partial derivative `∂r/∂θ = (cos θ cos φ, cos θ sin φ, -sin θ)`. -/
noncomputable def blochDerivTheta (θ φ : ℝ) : Fin 3 → ℝ :=
  ![Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ, -Real.sin θ]

/-- Partial derivative `∂r/∂φ = (-sin θ sin φ, sin θ cos φ, 0)`. -/
noncomputable def blochDerivPhi (θ φ : ℝ) : Fin 3 → ℝ :=
  ![-Real.sin θ * Real.sin φ, Real.sin θ * Real.cos φ, 0]

/-- Euclidean dot product in `ℝ³`. -/
def vecDot (u v : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, u i * v i

theorem blochUnit_normSq (θ φ : ℝ) : vecDot (blochUnit θ φ) (blochUnit θ φ) = 1 := by
  simp only [vecDot, blochUnit, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two]
  have h1 : Real.sin θ * Real.cos φ * (Real.sin θ * Real.cos φ) +
      Real.sin θ * Real.sin φ * (Real.sin θ * Real.sin φ) =
      Real.sin θ ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
  rw [h1, Real.cos_sq_add_sin_sq, mul_one]
  simpa [sq] using Real.sin_sq_add_cos_sq θ

/-- Pure-state fidelity `f_η(η̂) = (1 + r(θ, φ) · r(θ̂, φ̂)) / 2` (Appendix A). -/
noncomputable def pureFidelity (θ φ θ' φ' : ℝ) : ℝ :=
  (1 + vecDot (blochUnit θ φ) (blochUnit θ' φ')) / 2

theorem pureFidelity_self (θ φ : ℝ) : pureFidelity θ φ θ φ = 1 := by
  unfold pureFidelity
  rw [blochUnit_normSq]
  norm_num

theorem pureFidelity_le_one (θ φ θ' φ' : ℝ) : pureFidelity θ φ θ' φ' ≤ 1 := by
  unfold pureFidelity
  have hcs : (vecDot (blochUnit θ φ) (blochUnit θ' φ')) ^ 2 ≤
      vecDot (blochUnit θ φ) (blochUnit θ φ) * vecDot (blochUnit θ' φ') (blochUnit θ' φ') := by
    simpa [vecDot, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (blochUnit θ φ) (blochUnit θ' φ')
  rw [blochUnit_normSq, blochUnit_normSq, mul_one] at hcs
  nlinarith [sq_nonneg (1 - vecDot (blochUnit θ φ) (blochUnit θ' φ'))]

private lemma pureFidelity_eq_trig (θ φ θ' φ' : ℝ) :
    pureFidelity θ φ θ' φ' =
      (1 + Real.sin θ * Real.sin θ' * Real.cos (φ' - φ) + Real.cos θ * Real.cos θ') / 2 := by
  simp only [pureFidelity, vecDot, blochUnit, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  rw [Real.cos_sub]
  ring

/-- First partial derivative of `f_η(η̂)` with respect to `θ̂` vanishes at `η̂ = η` (Eq. (A3)). -/
theorem hasDerivAt_pureFidelity_theta_self (θ φ : ℝ) :
    HasDerivAt (fun θ' => pureFidelity θ φ θ' φ) 0 θ := by
  have hfun : (fun θ' => pureFidelity θ φ θ' φ) = fun θ' => (1 + Real.cos (θ' - θ)) / 2 := by
    ext θ'
    rw [pureFidelity_eq_trig, sub_self, Real.cos_zero, mul_one, Real.cos_sub]
    ring
  rw [hfun]
  have hd : HasDerivAt (fun θ' => (1 + Real.cos (θ' - θ)) / 2)
      ((0 + -(Real.sin (θ - θ)) * 1) / 2) θ :=
    ((hasDerivAt_const θ (1 : ℝ)).add
      ((Real.hasDerivAt_cos (θ - θ)).comp (h := fun t => t - θ) θ
        ((hasDerivAt_id' θ).sub_const θ))).div_const 2
  simpa [sub_self, Real.sin_zero] using hd

/-- First partial derivative of `f_η(η̂)` with respect to `φ̂` vanishes at `η̂ = η` (Eq. (A3)). -/
theorem hasDerivAt_pureFidelity_phi_self (θ φ : ℝ) :
    HasDerivAt (fun φ' => pureFidelity θ φ θ φ') 0 φ := by
  have hfun : (fun φ' => pureFidelity θ φ θ φ') =
      fun φ' => (1 + Real.sin θ ^ 2 * Real.cos (φ' - φ) + Real.cos θ ^ 2) / 2 := by
    ext φ'
    rw [pureFidelity_eq_trig]
    ring
  rw [hfun]
  have hd : HasDerivAt (fun φ' => (1 + Real.sin θ ^ 2 * Real.cos (φ' - φ) + Real.cos θ ^ 2) / 2)
      ((0 + Real.sin θ ^ 2 * (-(Real.sin (φ - φ)) * 1) + 0) / 2) φ :=
    (((hasDerivAt_const φ (1 : ℝ)).add
      (((Real.hasDerivAt_cos (φ - φ)).comp (h := fun t => t - φ) φ
        ((hasDerivAt_id' φ).sub_const φ)).const_mul (Real.sin θ ^ 2))).add
      (hasDerivAt_const φ (Real.cos θ ^ 2))).div_const 2
  simpa [sub_self, Real.sin_zero] using hd

/-- Exact `(0, 0)` Hessian entry `∂²f_η/∂θ̂²|_{η̂=η} = -1 / 2` (Eq. (A2)). -/
theorem hasDerivAt_deriv_pureFidelity_theta_theta (θ φ : ℝ) :
    HasDerivAt (fun θ' => deriv (fun t => pureFidelity θ φ t φ) θ') (-1 / 2) θ := by
  have hderiv : (fun θ' => deriv (fun t => pureFidelity θ φ t φ) θ') =
      fun θ' => -(Real.sin (θ' - θ)) / 2 := by
    ext θ'
    have hfun : (fun t => pureFidelity θ φ t φ) = fun t => (1 + Real.cos (t - θ)) / 2 := by
      ext t; rw [pureFidelity_eq_trig, sub_self, Real.cos_zero, mul_one, Real.cos_sub]; ring
    rw [hfun]
    have hd : HasDerivAt (fun t => (1 + Real.cos (t - θ)) / 2)
        ((0 + -(Real.sin (θ' - θ)) * 1) / 2) θ' :=
      ((hasDerivAt_const θ' (1 : ℝ)).add
        ((Real.hasDerivAt_cos (θ' - θ)).comp (h := fun t => t - θ) θ'
          ((hasDerivAt_id' θ').sub_const θ))).div_const 2
    rw [hd.deriv]
    ring
  rw [hderiv]
  have hd2 : HasDerivAt (fun θ' => -(Real.sin (θ' - θ)) / 2)
      (-(Real.cos (θ - θ) * 1) / 2) θ :=
    (((Real.hasDerivAt_sin (θ - θ)).comp (h := fun t => t - θ) θ
      ((hasDerivAt_id' θ).sub_const θ)).neg).div_const 2
  simpa [sub_self, Real.cos_zero] using hd2

/-- Exact `(0, 1)` mixed Hessian entry `∂²f_η/(∂φ̂ ∂θ̂)|_{η̂=η} = 0` (Eq. (A2)). -/
theorem hasDerivAt_deriv_pureFidelity_theta_phi (θ φ : ℝ) :
    HasDerivAt (fun φ' => deriv (fun t => pureFidelity θ φ t φ') θ) 0 φ := by
  have hderiv : (fun φ' => deriv (fun t => pureFidelity θ φ t φ') θ) =
      fun φ' => (Real.sin θ * Real.cos θ * (Real.cos (φ' - φ) - 1)) / 2 := by
    ext φ'
    have hfun : (fun t => pureFidelity θ φ t φ') =
        fun t => (1 + Real.sin θ * Real.sin t * Real.cos (φ' - φ) + Real.cos θ * Real.cos t) / 2 :=
      funext fun t => pureFidelity_eq_trig θ φ t φ'
    rw [hfun]
    have hd : HasDerivAt
        (fun t => (1 + Real.sin θ * Real.sin t * Real.cos (φ' - φ) + Real.cos θ * Real.cos t) / 2)
        ((0 + Real.sin θ * Real.cos θ * Real.cos (φ' - φ) + Real.cos θ * (-Real.sin θ)) / 2) θ := by
      have h1 : HasDerivAt (fun t => Real.sin θ * Real.sin t * Real.cos (φ' - φ))
          (Real.sin θ * Real.cos θ * Real.cos (φ' - φ)) θ := by
        simpa [mul_assoc] using
          (((Real.hasDerivAt_sin θ).const_mul (Real.sin θ)).mul_const (Real.cos (φ' - φ)))
      have h2 : HasDerivAt (fun t => Real.cos θ * Real.cos t) (Real.cos θ * (-Real.sin θ)) θ :=
        (Real.hasDerivAt_cos θ).const_mul (Real.cos θ)
      exact (((hasDerivAt_const θ (1 : ℝ)).add h1).add h2).div_const 2
    rw [hd.deriv]
    ring
  rw [hderiv]
  have hd2 : HasDerivAt (fun φ' => (Real.sin θ * Real.cos θ * (Real.cos (φ' - φ) - 1)) / 2)
      ((Real.sin θ * Real.cos θ * (-(Real.sin (φ - φ)) * 1)) / 2) φ :=
    ((((Real.hasDerivAt_cos (φ - φ)).comp (h := fun t => t - φ) φ
      ((hasDerivAt_id' φ).sub_const φ)).sub_const 1).const_mul
      (Real.sin θ * Real.cos θ)).div_const 2
  simpa [sub_self, Real.sin_zero] using hd2

/-- Exact `(1, 1)` Hessian entry `∂²f_η/∂φ̂²|_{η̂=η} = -(sin θ)² / 2` (Eq. (A2)). -/
theorem hasDerivAt_deriv_pureFidelity_phi_phi (θ φ : ℝ) :
    HasDerivAt (fun φ' => deriv (fun t => pureFidelity θ φ θ t) φ') (-(Real.sin θ) ^ 2 / 2) φ := by
  have hderiv : (fun φ' => deriv (fun t => pureFidelity θ φ θ t) φ') =
      fun φ' => -(Real.sin θ ^ 2 * Real.sin (φ' - φ)) / 2 := by
    ext φ'
    have hfun : (fun t => pureFidelity θ φ θ t) =
        fun t => (1 + Real.sin θ ^ 2 * Real.cos (t - φ) + Real.cos θ ^ 2) / 2 := by
      ext t; rw [pureFidelity_eq_trig]; ring
    rw [hfun]
    have hd : HasDerivAt (fun t => (1 + Real.sin θ ^ 2 * Real.cos (t - φ) + Real.cos θ ^ 2) / 2)
        ((0 + Real.sin θ ^ 2 * (-(Real.sin (φ' - φ)) * 1) + 0) / 2) φ' :=
      (((hasDerivAt_const φ' (1 : ℝ)).add
        (((Real.hasDerivAt_cos (φ' - φ)).comp (h := fun t => t - φ) φ'
          ((hasDerivAt_id' φ').sub_const φ)).const_mul
          (Real.sin θ ^ 2))).add (hasDerivAt_const φ' (Real.cos θ ^ 2))).div_const 2
    rw [hd.deriv]
    ring
  rw [hderiv]
  have hd2 : HasDerivAt (fun φ' => -(Real.sin θ ^ 2 * Real.sin (φ' - φ)) / 2)
      (-(Real.sin θ ^ 2 * (Real.cos (φ - φ) * 1)) / 2) φ :=
    ((((Real.hasDerivAt_sin (φ - φ)).comp (h := fun t => t - φ) φ
      ((hasDerivAt_id' φ).sub_const φ)).const_mul
      (Real.sin θ ^ 2)).neg).div_const 2
  simpa [sub_self, Real.cos_zero] using hd2

/-- The exact pure-state fidelity Hessian matrix `H(θ) = diag(-1/2, -(sin θ)² / 2)` (Eq. (A2)). -/
noncomputable def fidelityHessian (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-1 / 2, 0; 0, -(Real.sin θ) ^ 2 / 2]

theorem fidelityHessian_quad_nonpos (θ : ℝ) (v : Fin 2 → ℝ) :
    (∑ a : Fin 2, ∑ b : Fin 2, v a * fidelityHessian θ a b * v b) ≤ 0 := by
  simp only [Fin.sum_univ_two, fidelityHessian, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  nlinarith [sq_nonneg (v 0), sq_nonneg (Real.sin θ * v 1)]

/-! ## Fisher Information Matrix and Point-Fidelity Cramér–Rao Bound (Eqs. (A4)–(A10)) -/

/-- Binary Born outcome probability `(1 + χ (r · m)) / 2` for a single projective setting `m`. -/
noncomputable def axisProb (r m : Fin 3 → ℝ) (χ : Bool) : ℝ :=
  (1 + (if χ then (1 : ℝ) else -1) * vecDot r m) / 2

/-- Joint outcome probability `p_η(χ) = ∏_i (1 + χ_i r · m_i) / 2` for `l` settings (Eq. (A4)). -/
noncomputable def jointProb {l : ℕ} (r : Fin 3 → ℝ) (m : Fin l → Fin 3 → ℝ) (χ : Fin l → Bool) : ℝ :=
  ∏ i : Fin l, axisProb r (m i) (χ i)

theorem axisProb_sum_bool (r m : Fin 3 → ℝ) :
    ∑ b : Bool, axisProb r m b = 1 := by
  simp [axisProb]
  ring

theorem jointProb_sum_eq_one {l : ℕ} (r : Fin 3 → ℝ) (m : Fin l → Fin 3 → ℝ) :
    ∑ χ : Fin l → Bool, jointProb r m χ = 1 := by
  unfold jointProb
  rw [← Fintype.prod_sum (fun i b => axisProb r (m i) b)]
  simp_rw [axisProb_sum_bool]
  simp

/-- Partial derivative of `r(θ, φ) · m` along coordinate `a ∈ {θ, φ}`. -/
noncomputable def blochDotDeriv (θ φ : ℝ) (m : Fin 3 → ℝ) (a : Fin 2) : ℝ :=
  if a = 0 then vecDot (blochDerivTheta θ φ) m else vecDot (blochDerivPhi θ φ) m

/-- Single-setting score `∂ ln p_η(χ) / ∂η_a = χ (∂_a (r · m)) / (1 + χ (r · m))`. -/
noncomputable def axisScore (θ φ : ℝ) (m : Fin 3 → ℝ) (χ : Bool) (a : Fin 2) : ℝ :=
  (if χ then (1 : ℝ) else -1) * blochDotDeriv θ φ m a /
    (1 + (if χ then (1 : ℝ) else -1) * vecDot (blochUnit θ φ) m)

/-- Closed-form Fisher information matrix for a single projective axis `m` at `(θ, φ)`:
`I^{(m)}_{ab}(η) = (∂_a (r · m)) (∂_b (r · m)) / (1 - (r · m)²)` (Eq. (A9)). -/
noncomputable def axisFisher (θ φ : ℝ) (m : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun a b => blochDotDeriv θ φ m a * blochDotDeriv θ φ m b /
    (1 - (vecDot (blochUnit θ φ) m) ^ 2)

/-- Total Fisher information matrix `I(η) = ∑_i I^{(m_i)}(η)` for `l` settings (Eq. (A9)). -/
noncomputable def measurementFisher {l : ℕ} (θ φ : ℝ) (m : Fin l → Fin 3 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  ∑ i : Fin l, axisFisher θ φ (m i)

theorem axisScore_expectation_zero (θ φ : ℝ) (m : Fin 3 → ℝ)
    (hm : 1 - (vecDot (blochUnit θ φ) m) ^ 2 ≠ 0) (a : Fin 2) :
    ∑ b : Bool, axisProb (blochUnit θ φ) m b * axisScore θ φ m b a = 0 := by
  have h1 : 1 + vecDot (blochUnit θ φ) m ≠ 0 := by
    intro h; apply hm; nlinarith
  have h2 : 1 - vecDot (blochUnit θ φ) m ≠ 0 := by
    intro h; apply hm; nlinarith
  simp only [Fintype.sum_bool, axisProb, axisScore, ↓reduceIte, Bool.false_eq_true, one_mul,
    neg_one_mul, ← sub_eq_add_neg]
  field_simp [h1, h2]
  ring

theorem axisFisher_eq_score_expectation (θ φ : ℝ) (m : Fin 3 → ℝ)
    (hm : 1 - (vecDot (blochUnit θ φ) m) ^ 2 ≠ 0) (a b : Fin 2) :
    ∑ χ : Bool, axisProb (blochUnit θ φ) m χ * axisScore θ φ m χ a * axisScore θ φ m χ b =
      axisFisher θ φ m a b := by
  have h1 : 1 + vecDot (blochUnit θ φ) m ≠ 0 := by
    intro h; apply hm; nlinarith
  have h2 : 1 - vecDot (blochUnit θ φ) m ≠ 0 := by
    intro h; apply hm; nlinarith
  simp only [Fintype.sum_bool, axisProb, axisScore, axisFisher, ↓reduceIte, Bool.false_eq_true,
    one_mul, neg_one_mul, ← sub_eq_add_neg]
  field_simp [h1, h2, hm]
  ring

private lemma sum_jointProb_mul_pair {l : ℕ} (r : Fin 3 → ℝ) (m : Fin l → Fin 3 → ℝ)
    (f g : Fin l → Bool → ℝ) (i j : Fin l) :
    ∑ χ : Fin l → Bool, jointProb r m χ * (f i (χ i) * g j (χ j)) =
      if i = j then
        ∑ b : Bool, axisProb r (m i) b * (f i b * g i b)
      else
        (∑ b : Bool, axisProb r (m i) b * f i b) *
          (∑ b : Bool, axisProb r (m j) b * g j b) := by
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    let F : Fin l → Bool → ℝ := fun k b =>
      if k = i then axisProb r (m k) b * (f k b * g k b) else axisProb r (m k) b
    have hfactor : ∀ χ : Fin l → Bool,
        jointProb r m χ * (f i (χ i) * g i (χ i)) = ∏ k : Fin l, F k (χ k) := by
      intro χ
      unfold jointProb
      rw [← Finset.mul_prod_erase Finset.univ (fun k => axisProb r (m k) (χ k)) (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ (fun k => F k (χ k)) (Finset.mem_univ i)]
      have hsame : ∏ k ∈ Finset.univ.erase i, F k (χ k) =
          ∏ k ∈ Finset.univ.erase i, axisProb r (m k) (χ k) := by
        refine Finset.prod_congr rfl fun k hk => ?_
        simp [F, (Finset.mem_erase.mp hk).1]
      rw [hsame]
      simp only [F, ↓reduceIte]
      ring
    simp_rw [hfactor]
    rw [← Fintype.prod_sum F, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hrest : ∏ k ∈ Finset.univ.erase i, ∑ b : Bool, F k b = 1 := by
      refine Finset.prod_eq_one fun k hk => ?_
      simp only [F, (Finset.mem_erase.mp hk).1, ↓reduceIte]
      exact axisProb_sum_bool r (m k)
    rw [hrest, mul_one]
    simp [F]
  · simp only [hij, ↓reduceIte]
    let G : Fin l → Bool → ℝ := fun k b =>
      if k = i then axisProb r (m k) b * f k b
      else if k = j then axisProb r (m k) b * g k b
      else axisProb r (m k) b
    have hfactor : ∀ χ : Fin l → Bool,
        jointProb r m χ * (f i (χ i) * g j (χ j)) = ∏ k : Fin l, G k (χ k) := by
      intro χ
      unfold jointProb
      rw [← Finset.mul_prod_erase Finset.univ (fun k => axisProb r (m k) (χ k)) (Finset.mem_univ i),
        ← Finset.mul_prod_erase (Finset.univ.erase i) (fun k => axisProb r (m k) (χ k))
          (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩),
        ← Finset.mul_prod_erase Finset.univ (fun k => G k (χ k)) (Finset.mem_univ i),
        ← Finset.mul_prod_erase (Finset.univ.erase i) (fun k => G k (χ k))
          (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
      have hsame : ∏ k ∈ (Finset.univ.erase i).erase j, G k (χ k) =
          ∏ k ∈ (Finset.univ.erase i).erase j, axisProb r (m k) (χ k) := by
        refine Finset.prod_congr rfl fun k hk => ?_
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [G, hki, hkj]
      rw [hsame]
      simp only [G, ↓reduceIte, Ne.symm hij]
      ring
    simp_rw [hfactor]
    rw [← Fintype.prod_sum G,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ.erase i) _
        (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
    have hrest : ∏ k ∈ (Finset.univ.erase i).erase j, ∑ b : Bool, G k b = 1 := by
      refine Finset.prod_eq_one fun k hk => ?_
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp only [G, hki, hkj, ↓reduceIte]
      exact axisProb_sum_bool r (m k)
    rw [hrest, mul_one]
    simp [G, Ne.symm hij]

/-- Exact additivity of the Eq. (A9) Fisher information matrix for the product outcome distribution
Eq. (A4) over `l` measurement settings:
`∑_χ p_η(χ) (∂_a ln p_η(χ)) (∂_b ln p_η(χ)) = ∑_i I^{(m_i)}_{ab}(η)`. -/
theorem jointFisher_eq_measurementFisher {l : ℕ} (θ φ : ℝ) (m : Fin l → Fin 3 → ℝ)
    (hm : ∀ i : Fin l, 1 - (vecDot (blochUnit θ φ) (m i)) ^ 2 ≠ 0) (a b : Fin 2) :
    ∑ χ : Fin l → Bool,
        jointProb (blochUnit θ φ) m χ *
          (∑ i : Fin l, axisScore θ φ (m i) (χ i) a) *
          (∑ j : Fin l, axisScore θ φ (m j) (χ j) b) =
      measurementFisher θ φ m a b := by
  have hexpand : ∀ χ : Fin l → Bool,
      jointProb (blochUnit θ φ) m χ *
        (∑ i : Fin l, axisScore θ φ (m i) (χ i) a) *
        (∑ j : Fin l, axisScore θ φ (m j) (χ j) b) =
      ∑ i : Fin l, ∑ j : Fin l,
        jointProb (blochUnit θ φ) m χ *
          (axisScore θ φ (m i) (χ i) a * axisScore θ φ (m j) (χ j) b) := by
    intro χ
    rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  have hinner : ∀ i : Fin l,
      ∑ χ : Fin l → Bool, ∑ j : Fin l,
          jointProb (blochUnit θ φ) m χ *
            (axisScore θ φ (m i) (χ i) a * axisScore θ φ (m j) (χ j) b) =
        axisFisher θ φ (m i) a b := by
    intro i
    rw [Finset.sum_comm]
    have hterm : ∀ j : Fin l,
        ∑ χ : Fin l → Bool,
            jointProb (blochUnit θ φ) m χ *
              (axisScore θ φ (m i) (χ i) a * axisScore θ φ (m j) (χ j) b) =
          if i = j then axisFisher θ φ (m i) a b else 0 := by
      intro j
      rw [sum_jointProb_mul_pair (blochUnit θ φ) m
        (fun k c => axisScore θ φ (m k) c a) (fun k c => axisScore θ φ (m k) c b) i j]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        simpa [mul_assoc] using axisFisher_eq_score_expectation θ φ (m i) (hm i) a b
      · simp only [hij, ↓reduceIte]
        rw [axisScore_expectation_zero θ φ (m i) (hm i) a, zero_mul]
    simp_rw [hterm]
    simp
  simp_rw [hinner]
  simp [measurementFisher, Matrix.sum_apply]

/-- Appendix A Eq. (A10) point-fidelity Cramér–Rao bound: if the estimator covariance matrix `V`
satisfies the Cramér–Rao Loewner inequality `V ≥ (1 / 𝒩) I⁻¹` (where `𝒩 = N / l` copies are used
per setting), then since `H(θ) = diag(-1/2, -(sin θ)²/2) ≤ 0`,
`1 + (1 / 2) tr(H(θ) V) ≤ 1 + (1 / (2 𝒩)) tr(H(θ) I⁻¹)`. -/
theorem pointFidelity_cramerRao_bound (θ 𝒩 : ℝ) (h𝒩 : 0 < 𝒩)
    (V Iinv : Matrix (Fin 2) (Fin 2) ℝ)
    (hcrb : ∀ v : Fin 2 → ℝ,
      0 ≤ ∑ a : Fin 2, ∑ b : Fin 2, v a * (V a b - (1 / 𝒩) * Iinv a b) * v b) :
    1 + (1 / 2) * (fidelityHessian θ * V).trace ≤
      1 + (1 / (2 * 𝒩)) * (fidelityHessian θ * Iinv).trace := by
  have h0 : 0 ≤ V 0 0 - (1 / 𝒩) * Iinv 0 0 := by
    simpa [Fin.sum_univ_two] using hcrb ![1, 0]
  have h1 : 0 ≤ V 1 1 - (1 / 𝒩) * Iinv 1 1 := by
    simpa [Fin.sum_univ_two] using hcrb ![0, 1]
  have htrV : (fidelityHessian θ * V).trace =
      -(1 / 2) * V 0 0 - (Real.sin θ ^ 2 / 2) * V 1 1 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, fidelityHessian,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring
  have htrI : (fidelityHessian θ * Iinv).trace =
      -(1 / 2) * Iinv 0 0 - (Real.sin θ ^ 2 / 2) * Iinv 1 1 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, fidelityHessian,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring
  rw [htrV, htrI]
  have hsin : 0 ≤ Real.sin θ ^ 2 := sq_nonneg (Real.sin θ)
  have h𝒩_ne : 𝒩 ≠ 0 := h𝒩.ne'
  have hdiff : (1 + 1 / (2 * 𝒩) * (-(1 / 2) * Iinv 0 0 - Real.sin θ ^ 2 / 2 * Iinv 1 1)) -
      (1 + 1 / 2 * (-(1 / 2) * V 0 0 - Real.sin θ ^ 2 / 2 * V 1 1)) =
      (1 / 4) * (V 0 0 - (1 / 𝒩) * Iinv 0 0) +
        (Real.sin θ ^ 2 / 4) * (V 1 1 - (1 / 𝒩) * Iinv 1 1) := by
    field_simp [h𝒩_ne]
    ring
  linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) h0,
    mul_nonneg (div_nonneg hsin (by norm_num : (0 : ℝ) ≤ 4)) h1]

/-! ## All Five Platonic Solid Measurement Sets and Spherical 2-Design Isotropy (Sec. IV) -/

/-- Cube measurement set (`l = 3` projective axes = 6 vertices of the dual octahedron). -/
def cubeAxes : Fin 3 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]

/-- Octahedron (face-normal) / tetrahedron measurement set (`l = 4` axes, 8 antipodal faces). -/
noncomputable def octaAxes : Fin 4 → Fin 3 → ℝ :=
  fun i k => (![![(1 : ℝ), 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]] i k) / Real.sqrt 3

/-- Golden ratio `φ = (1 + √5) / 2`. -/
noncomputable def goldenRatio : ℝ := (1 + Real.sqrt 5) / 2

/-- Inverse golden ratio `ψ = (√5 - 1) / 2 = φ⁻¹`. -/
noncomputable def goldenInv : ℝ := (Real.sqrt 5 - 1) / 2

private lemma goldenRatio_sq : goldenRatio ^ 2 = goldenRatio + 1 := by
  unfold goldenRatio
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

private lemma goldenInv_sq_add_goldenRatio_sq : goldenInv ^ 2 + goldenRatio ^ 2 = 3 := by
  unfold goldenInv goldenRatio
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- Dodecahedron measurement set (`l = 6` projective axes = 12 icosahedron vertices). -/
noncomputable def dodecaAxes : Fin 6 → Fin 3 → ℝ :=
  let φ := goldenRatio
  let c := Real.sqrt (1 + φ ^ 2)
  fun i k =>
    (![![(0 : ℝ), 1, φ], ![0, -1, φ], ![1, φ, 0], ![1, -φ, 0], ![φ, 0, 1], ![φ, 0, -1]] i k) / c

/-- Icosahedron measurement set (`l = 10` projective axes = 20 dodecahedron vertices). -/
noncomputable def icosaAxes : Fin 10 → Fin 3 → ℝ :=
  let φ := goldenRatio
  let ψ := goldenInv
  fun i k =>
    (![![(1 : ℝ), 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1],
       ![0, ψ, φ], ![0, -ψ, φ], ![ψ, φ, 0], ![-ψ, φ, 0], ![φ, 0, ψ], ![φ, 0, -ψ]] i k) /
      Real.sqrt 3

/-- Spherical 2-design isotropy predicate: every axis is unit-norm and
`∑_i m_i a * m_i b = (l / 3) δ_{ab}`. -/
def IsSphericalTwoDesignAxes {l : ℕ} (m : Fin l → Fin 3 → ℝ) : Prop :=
  (∀ i : Fin l, vecDot (m i) (m i) = 1) ∧
    (∀ a b : Fin 3, (∑ i : Fin l, m i a * m i b) = if a = b then (l : ℝ) / 3 else 0)

theorem cubeAxes_isSphericalTwoDesign : IsSphericalTwoDesignAxes cubeAxes := by
  refine ⟨fun i => ?_, fun a b => ?_⟩
  · fin_cases i <;> simp [vecDot, cubeAxes, Fin.sum_univ_three]
  · fin_cases a <;> fin_cases b <;> simp [cubeAxes, Fin.sum_univ_three]

theorem octaAxes_isSphericalTwoDesign : IsSphericalTwoDesignAxes octaAxes := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3ne : Real.sqrt 3 ≠ 0 := by positivity
  refine ⟨fun i => ?_, fun a b => ?_⟩
  · fin_cases i <;>
      (simp [vecDot, octaAxes, Fin.sum_univ_three]; field_simp [h3ne]; nlinarith [h3])
  · fin_cases a <;> fin_cases b <;>
      (simp [octaAxes, Fin.sum_univ_four]; field_simp [h3ne]; nlinarith [h3])

theorem dodecaAxes_isSphericalTwoDesign : IsSphericalTwoDesignAxes dodecaAxes := by
  have hpos : 0 < 1 + goldenRatio ^ 2 := by positivity
  have hc2 : Real.sqrt (1 + goldenRatio ^ 2) ^ 2 = 1 + goldenRatio ^ 2 := Real.sq_sqrt hpos.le
  have hcne : Real.sqrt (1 + goldenRatio ^ 2) ≠ 0 := by positivity
  refine ⟨fun i => ?_, fun a b => ?_⟩
  · fin_cases i <;>
      (simp [vecDot, dodecaAxes, Fin.sum_univ_three]; field_simp [hcne]; nlinarith [hc2])
  · fin_cases a <;> fin_cases b <;>
      (simp [dodecaAxes, Fin.sum_univ_six]; field_simp [hcne]; nlinarith [hc2])

theorem icosaAxes_isSphericalTwoDesign : IsSphericalTwoDesignAxes icosaAxes := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3ne : Real.sqrt 3 ≠ 0 := by positivity
  have hgp : goldenInv ^ 2 + goldenRatio ^ 2 = 3 := goldenInv_sq_add_goldenRatio_sq
  refine ⟨fun i => ?_, fun a b => ?_⟩
  · fin_cases i <;>
      (simp [vecDot, icosaAxes, Fin.sum_univ_three]; field_simp [h3ne]; nlinarith [h3, hgp])
  · fin_cases a <;> fin_cases b <;>
      (simp [icosaAxes, Fin.sum_univ_succ]; field_simp [h3ne]; nlinarith [h3, hgp])

/-! ## Exact Cube Cramér–Rao Average Fidelity Coefficient `y_cube = 13 / 12` (Sec. V & Eq. (A11)) -/

/-- The cube measurement set's Cramér–Rao point-infidelity coefficient
`y_cube(θ, φ) = -(3 / 2) tr[H(θ) I_cube(θ, φ)⁻¹]` in closed algebraic form
`(9 / 8) (1 - x² y² z² / (x² y² + y² z² + z² x²))`. -/
noncomputable def cubePointCoeff (θ φ : ℝ) : ℝ :=
  let x := Real.sin θ * Real.cos φ
  let y := Real.sin θ * Real.sin φ
  let z := Real.cos θ
  let s2 := x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2
  (9 / 8) * (1 - x ^ 2 * y ^ 2 * z ^ 2 / s2)

private lemma cube_det_poly (s c u v : ℝ) (hsc : s ^ 2 + c ^ 2 = 1) (hcs : u ^ 2 + v ^ 2 = 1) :
    ((c * u) ^ 2 * (1 - s ^ 2 * v ^ 2) + (c * v) ^ 2 * (1 - s ^ 2 * u ^ 2) +
        (1 - s ^ 2 * u ^ 2) * (1 - s ^ 2 * v ^ 2)) *
      ((-s * v) ^ 2 * (1 - s ^ 2 * v ^ 2) + (s * u) ^ 2 * (1 - s ^ 2 * u ^ 2)) -
    ((c * u) * (-s * v) * (1 - s ^ 2 * v ^ 2) + (c * v) * (s * u) * (1 - s ^ 2 * u ^ 2)) ^ 2 =
    (1 - s ^ 2 * u ^ 2) * (1 - s ^ 2 * v ^ 2) *
      (c ^ 2 * (1 - c ^ 2) + s ^ 2 * u ^ 2 * (1 - s ^ 2 * u ^ 2) +
        s ^ 2 * v ^ 2 * (1 - s ^ 2 * v ^ 2)) := by
  have hc2 : c ^ 2 = 1 - s ^ 2 := by linarith
  have hv2 : v ^ 2 = 1 - u ^ 2 := by linarith
  have hlhs :
      ((c * u) ^ 2 * (1 - s ^ 2 * v ^ 2) + (c * v) ^ 2 * (1 - s ^ 2 * u ^ 2) +
          (1 - s ^ 2 * u ^ 2) * (1 - s ^ 2 * v ^ 2)) *
        ((-s * v) ^ 2 * (1 - s ^ 2 * v ^ 2) + (s * u) ^ 2 * (1 - s ^ 2 * u ^ 2)) -
      ((c * u) * (-s * v) * (1 - s ^ 2 * v ^ 2) + (c * v) * (s * u) * (1 - s ^ 2 * u ^ 2)) ^ 2 =
      (c ^ 2 * u ^ 2 * (1 - s ^ 2 * v ^ 2) + c ^ 2 * v ^ 2 * (1 - s ^ 2 * u ^ 2) +
          (1 - s ^ 2 * u ^ 2) * (1 - s ^ 2 * v ^ 2)) *
        (s ^ 2 * v ^ 2 * (1 - s ^ 2 * v ^ 2) + s ^ 2 * u ^ 2 * (1 - s ^ 2 * u ^ 2)) -
      s ^ 6 * c ^ 2 * u ^ 2 * v ^ 2 * (v ^ 2 - u ^ 2) ^ 2 := by ring
  rw [hlhs, hc2, hv2]
  ring

private lemma frac_det_comb (a b c d e f p q : ℝ) (hp : p ≠ 0) (hq : q ≠ 0) :
    (a / p + b / q + 1) * (c / p + d / q) - (e / p + f / q) * (e / p + f / q) =
      ((a * q + b * p + p * q) * (c * q + d * p) - (e * q + f * p) ^ 2) /
        (p ^ 2 * q ^ 2) := by
  field_simp [hp, hq]

/-- Exact connection between the Eq. (A10) Cramér–Rao trace `-(3 / 2) tr[H(θ) I_cube(θ, φ)⁻¹]`
(with total copies `N = 3 𝒩`) and `cubePointCoeff θ φ`, at every generic point where
`sin θ ≠ 0` and none of the three coordinate axes coincide with `r(θ, φ)` (`1 - r_k² ≠ 0`). -/
theorem cube_cramerRao_trace_eq_pointCoeff (θ φ : ℝ)
    (hsin : Real.sin θ ≠ 0)
    (hx : 1 - (Real.sin θ * Real.cos φ) ^ 2 ≠ 0)
    (hy : 1 - (Real.sin θ * Real.sin φ) ^ 2 ≠ 0)
    (hz : 1 - (Real.cos θ) ^ 2 ≠ 0) :
    -(3 / 2) * (fidelityHessian θ * (measurementFisher θ φ cubeAxes)⁻¹).trace =
      cubePointCoeff θ φ := by
  set x := Real.sin θ * Real.cos φ
  set y := Real.sin θ * Real.sin φ
  set z := Real.cos θ
  set s2 := x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2
  have hcs : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
  have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hxyz : x ^ 2 + y ^ 2 + z ^ 2 = 1 := by
    have : x ^ 2 + y ^ 2 = Real.sin θ ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by
      simp only [x, y]; ring
    rw [this, hcs, mul_one]; exact hsc
  have hprod : (1 - x ^ 2) * (1 - y ^ 2) * (1 - z ^ 2) = s2 - x ^ 2 * y ^ 2 * z ^ 2 := by
    have h1 : (1 - x ^ 2) * (1 - y ^ 2) * (1 - z ^ 2) =
        1 - (x ^ 2 + y ^ 2 + z ^ 2) + s2 - x ^ 2 * y ^ 2 * z ^ 2 := by
      simp only [s2]; ring
    rw [h1, hxyz]; ring
  have hs2_pos : 0 < s2 := by
    have hprod_ne : (1 - x ^ 2) * (1 - y ^ 2) * (1 - z ^ 2) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hx hy) hz
    have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith [sq_nonneg y, sq_nonneg z]
    have h1y : 0 ≤ 1 - y ^ 2 := by nlinarith [sq_nonneg x, sq_nonneg z]
    have h1z : 0 ≤ 1 - z ^ 2 := by nlinarith [sq_nonneg x, sq_nonneg y]
    have hprod_pos : 0 < (1 - x ^ 2) * (1 - y ^ 2) * (1 - z ^ 2) :=
      lt_of_le_of_ne (mul_nonneg (mul_nonneg h1x h1y) h1z) hprod_ne.symm
    nlinarith [sq_nonneg (x * y * z), hprod]
  have hs2_ne : s2 ≠ 0 := hs2_pos.ne'
  -- Compute entries of I = measurementFisher θ φ cubeAxes explicitly
  let I := measurementFisher θ φ cubeAxes
  have hI00 : I 0 0 =
      (Real.cos θ * Real.cos φ) ^ 2 / (1 - x ^ 2) +
      (Real.cos θ * Real.sin φ) ^ 2 / (1 - y ^ 2) +
      (-Real.sin θ) ^ 2 / (1 - z ^ 2) := by
    simp [I, measurementFisher, Fin.sum_univ_three, axisFisher, blochDotDeriv, vecDot, blochUnit,
      blochDerivTheta, cubeAxes, x, y, z]
    ring
  have hI01 : I 0 1 =
      (Real.cos θ * Real.cos φ) * (-Real.sin θ * Real.sin φ) / (1 - x ^ 2) +
      (Real.cos θ * Real.sin φ) * (Real.sin θ * Real.cos φ) / (1 - y ^ 2) := by
    simp [I, measurementFisher, Fin.sum_univ_three, axisFisher, blochDotDeriv, vecDot, blochUnit,
      blochDerivTheta, blochDerivPhi, cubeAxes, x, y]
  have hI10 : I 1 0 = I 0 1 := by
    simp [I, measurementFisher, Fin.sum_univ_three, axisFisher]
    ring
  have hI11 : I 1 1 =
      (-Real.sin θ * Real.sin φ) ^ 2 / (1 - x ^ 2) +
      (Real.sin θ * Real.cos φ) ^ 2 / (1 - y ^ 2) := by
    simp [I, measurementFisher, Fin.sum_univ_three, axisFisher, blochDotDeriv, vecDot, blochUnit,
      blochDerivPhi, cubeAxes, x, y]
    ring
  -- Tangent-basis trace identity: sin²θ * I₀₀ + I₁₁ = 3 sin²θ
  have htr_tan : Real.sin θ ^ 2 * I 0 0 + I 1 1 = 3 * Real.sin θ ^ 2 := by
    rw [hI00, hI11]
    have h1 : Real.sin θ ^ 2 * (Real.cos θ * Real.cos φ) ^ 2 + (-Real.sin θ * Real.sin φ) ^ 2 =
        Real.sin θ ^ 2 * (1 - x ^ 2) := by
      have : (Real.cos θ ^ 2) * Real.cos φ ^ 2 + Real.sin φ ^ 2 =
          1 - Real.sin θ ^ 2 * Real.cos φ ^ 2 := by
        nlinarith [hsc, hcs]
      simp only [x]; nlinarith
    have h2 : Real.sin θ ^ 2 * (Real.cos θ * Real.sin φ) ^ 2 + (Real.sin θ * Real.cos φ) ^ 2 =
        Real.sin θ ^ 2 * (1 - y ^ 2) := by
      have : (Real.cos θ ^ 2) * Real.sin φ ^ 2 + Real.cos φ ^ 2 =
          1 - Real.sin θ ^ 2 * Real.sin φ ^ 2 := by
        nlinarith [hsc, hcs]
      simp only [y]; nlinarith
    have h3 : 1 - z ^ 2 = Real.sin θ ^ 2 := by simp only [z]; linarith [hsc]
    have h4 : (-Real.sin θ) ^ 2 / (1 - z ^ 2) = 1 := by
      rw [h3]; field_simp [hsin]
    rw [h4]
    have hregroup :
        Real.sin θ ^ 2 * ((Real.cos θ * Real.cos φ) ^ 2 / (1 - x ^ 2) +
            (Real.cos θ * Real.sin φ) ^ 2 / (1 - y ^ 2) + 1) +
          ((-Real.sin θ * Real.sin φ) ^ 2 / (1 - x ^ 2) +
            (Real.sin θ * Real.cos φ) ^ 2 / (1 - y ^ 2)) =
        (Real.sin θ ^ 2 * (Real.cos θ * Real.cos φ) ^ 2 + (-Real.sin θ * Real.sin φ) ^ 2) / (1 - x ^ 2) +
        (Real.sin θ ^ 2 * (Real.cos θ * Real.sin φ) ^ 2 + (Real.sin θ * Real.cos φ) ^ 2) / (1 - y ^ 2) +
        Real.sin θ ^ 2 := by ring
    rw [hregroup, h1, h2, mul_div_cancel_right₀ _ hx, mul_div_cancel_right₀ _ hy]
    ring
  -- Exact determinant identity: det I = 2 sin²θ s₂ / ((1-x²)(1-y²)(1-z²))
  have hdet : I.det =
      2 * Real.sin θ ^ 2 * s2 / ((1 - x ^ 2) * (1 - y ^ 2) * (1 - z ^ 2)) := by
    rw [Matrix.det_fin_two, hI10, hI00, hI01, hI11]
    have h3 : 1 - z ^ 2 = Real.sin θ ^ 2 := by simp only [z]; linarith [hsc]
    have h4 : (-Real.sin θ) ^ 2 / (1 - z ^ 2) = 1 := by
      rw [h3]; field_simp [hsin]
    rw [h4, h3]
    have hrhs : 2 * Real.sin θ ^ 2 * s2 / ((1 - x ^ 2) * (1 - y ^ 2) * Real.sin θ ^ 2) =
        2 * s2 / ((1 - x ^ 2) * (1 - y ^ 2)) := by
      field_simp [hsin, hx, hy]
    rw [hrhs]
    have hnum : z ^ 2 * (1 - z ^ 2) + x ^ 2 * (1 - x ^ 2) + y ^ 2 * (1 - y ^ 2) = 2 * s2 := by
      have h1 : (x ^ 2 + y ^ 2 + z ^ 2) ^ 2 = x ^ 4 + y ^ 4 + z ^ 4 + 2 * s2 := by
        simp only [s2]; ring
      rw [hxyz, one_pow] at h1
      have h2 : z ^ 2 * (1 - z ^ 2) + x ^ 2 * (1 - x ^ 2) + y ^ 2 * (1 - y ^ 2) =
          (x ^ 2 + y ^ 2 + z ^ 2) - (x ^ 4 + y ^ 4 + z ^ 4) := by ring
      rw [h2, hxyz]
      linarith
    have hexp :
        ((Real.cos θ * Real.cos φ) ^ 2 * (1 - y ^ 2) + (Real.cos θ * Real.sin φ) ^ 2 * (1 - x ^ 2) +
            (1 - x ^ 2) * (1 - y ^ 2)) *
          ((-Real.sin θ * Real.sin φ) ^ 2 * (1 - y ^ 2) +
            (Real.sin θ * Real.cos φ) ^ 2 * (1 - x ^ 2)) -
        ((Real.cos θ * Real.cos φ) * (-Real.sin θ * Real.sin φ) * (1 - y ^ 2) +
          (Real.cos θ * Real.sin φ) * (Real.sin θ * Real.cos φ) * (1 - x ^ 2)) ^ 2 =
        (1 - x ^ 2) * (1 - y ^ 2) * (2 * s2) := by
      rw [← hnum]
      have hx2 : x ^ 2 = Real.sin θ ^ 2 * Real.cos φ ^ 2 := by simp only [x]; ring
      have hy2 : y ^ 2 = Real.sin θ ^ 2 * Real.sin φ ^ 2 := by simp only [y]; ring
      have hz2 : z ^ 2 = Real.cos θ ^ 2 := by simp only [z]
      rw [hx2, hy2, hz2]
      simpa [mul_pow] using cube_det_poly (Real.sin θ) (Real.cos θ) (Real.cos φ) (Real.sin φ) hsc hcs
    rw [frac_det_comb _ _ _ _ _ _ (1 - x ^ 2) (1 - y ^ 2) hx hy, hexp]
    field_simp [hx, hy]
  -- Compute trace of H(θ) * I⁻¹ via the explicit 2×2 adjugate formula
  have hinv : I⁻¹ = I.det⁻¹ • !![I 1 1, -I 0 1; -I 1 0, I 0 0] := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]
  rw [show (measurementFisher θ φ cubeAxes)⁻¹ = I⁻¹ from rfl, hinv, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul]
  have htr_adj : (fidelityHessian θ * !![I 1 1, -I 0 1; -I 1 0, I 0 0]).trace =
      -(Real.sin θ ^ 2 * I 0 0 + I 1 1) / 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, fidelityHessian,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring
  rw [htr_adj, htr_tan, hdet, hprod]
  change -(3 / 2) * ((2 * Real.sin θ ^ 2 * s2 / (s2 - x ^ 2 * y ^ 2 * z ^ 2))⁻¹ *
      (-(3 * Real.sin θ ^ 2) / 2)) =
    (9 / 8) * (1 - x ^ 2 * y ^ 2 * z ^ 2 / s2)
  rw [inv_div]
  field_simp [hsin, hs2_ne]
  ring

/-- Elementary elliptic-free azimuthal integral:
`∫_0^{π/2} du / (a + b sin² u) = π / (2 √(a (a + b)))` for `a > 0`, `b ≥ 0`. -/
private lemma integral_inv_add_mul_sin_sq_quarter (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b) :
    ∫ u in (0 : ℝ)..(Real.pi / 2), 1 / (a + b * Real.sin u ^ 2) =
      Real.pi / (2 * Real.sqrt (a * (a + b))) := by
  have hab : 0 < a + b := by linarith
  have hprod_pos : 0 < a * (a + b) := mul_pos ha hab
  let c : ℝ := Real.sqrt ((a + b) / a)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos hab ha)
  have hc_sq : c ^ 2 = (a + b) / a := Real.sq_sqrt (div_nonneg hab.le ha.le)
  let F : ℝ → ℝ := fun u => Real.arctan (c * Real.tan u) / Real.sqrt (a * (a + b))
  have hcont : ContinuousOn (fun u => 1 / (a + b * Real.sin u ^ 2)) (Set.Icc 0 (Real.pi / 2)) := by
    refine ContinuousOn.div continuousOn_const
      (continuousOn_const.add (continuousOn_const.mul (Real.continuous_sin.pow 2).continuousOn)) ?_
    intro u _
    have : 0 ≤ b * Real.sin u ^ 2 := mul_nonneg hb (sq_nonneg _)
    linarith
  have hint : IntervalIntegrable (fun u => 1 / (a + b * Real.sin u ^ 2)) volume 0 (Real.pi / 2) :=
    hcont.intervalIntegrable_of_Icc (by positivity)
  have hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      HasDerivAt F (1 / (a + b * Real.sin u ^ 2)) u := by
    intro u hu
    have hcos_pos : 0 < Real.cos u :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1, Real.pi_pos], hu.2⟩
    have hcos_ne : Real.cos u ≠ 0 := hcos_pos.ne'
    have htan : HasDerivAt Real.tan (1 / Real.cos u ^ 2) u := Real.hasDerivAt_tan hcos_ne
    have hctan : HasDerivAt (fun t => c * Real.tan t) (c * (1 / Real.cos u ^ 2)) u :=
      htan.const_mul c
    have harctan : HasDerivAt (fun t => Real.arctan (c * Real.tan t))
        ((1 / (1 + (c * Real.tan u) ^ 2)) * (c * (1 / Real.cos u ^ 2))) u :=
      (Real.hasDerivAt_arctan (c * Real.tan u)).comp (h := fun t => c * Real.tan t) u hctan
    have hF : HasDerivAt F
        (((1 / (1 + (c * Real.tan u) ^ 2)) * (c * (1 / Real.cos u ^ 2))) /
          Real.sqrt (a * (a + b))) u :=
      harctan.div_const (Real.sqrt (a * (a + b)))
    convert hF using 1
    have hratio : c / Real.sqrt (a * (a + b)) = 1 / a := by
      have hsq : (c / Real.sqrt (a * (a + b))) ^ 2 = (1 / a) ^ 2 := by
        rw [div_pow, hc_sq, Real.sq_sqrt hprod_pos.le]
        field_simp [ha.ne', hab.ne']
      have hpos1 : 0 ≤ c / Real.sqrt (a * (a + b)) := by positivity
      have hpos2 : 0 ≤ 1 / a := by positivity
      nlinarith [sq_nonneg (c / Real.sqrt (a * (a + b)) - 1 / a)]
    have hdenom : a + b * Real.sin u ^ 2 ≠ 0 := by
      have : 0 ≤ b * Real.sin u ^ 2 := mul_nonneg hb (sq_nonneg _)
      linarith
    have htan_def : Real.tan u = Real.sin u / Real.cos u := Real.tan_eq_sin_div_cos u
    have h1ctan : 1 + (c * Real.tan u) ^ 2 = (a + b * Real.sin u ^ 2) / (a * Real.cos u ^ 2) := by
      rw [mul_pow, hc_sq, htan_def, div_pow]
      have hcs : Real.cos u ^ 2 + Real.sin u ^ 2 = 1 := Real.cos_sq_add_sin_sq u
      field_simp [ha.ne', hcos_ne]
      nlinarith [hcs]
    rw [h1ctan]
    calc 1 / (a + b * Real.sin u ^ 2)
        = ((a * Real.cos u ^ 2) / (a + b * Real.sin u ^ 2)) * ((1 / a) * (1 / Real.cos u ^ 2)) := by
            field_simp [ha.ne', hcos_ne, hdenom]
      _ = (1 / ((a + b * Real.sin u ^ 2) / (a * Real.cos u ^ 2))) *
            ((c / Real.sqrt (a * (a + b))) * (1 / Real.cos u ^ 2)) := by
            rw [one_div_div, hratio]
      _ = (1 / ((a + b * Real.sin u ^ 2) / (a * Real.cos u ^ 2))) * (c * (1 / Real.cos u ^ 2)) /
            Real.sqrt (a * (a + b)) := by ring
  have hleft : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hcont0 : ContinuousAt F 0 := by
      refine ContinuousAt.div ?_ continuousAt_const (Real.sqrt_pos.mpr hprod_pos).ne'
      exact Real.continuous_arctan.continuousAt.comp
        (continuousAt_const.mul (Real.continuousAt_tan.mpr (by simp)))
    have hF0 : F 0 = 0 := by simp [F]
    simpa [hF0] using hcont0.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hright : Tendsto F (𝓝[<] (Real.pi / 2)) (𝓝 (Real.pi / (2 * Real.sqrt (a * (a + b))))) := by
    have htan_top : Tendsto Real.tan (𝓝[<] (Real.pi / 2)) atTop := by
      have hsin_pos : Tendsto Real.sin (𝓝[<] (Real.pi / 2)) (𝓝 1) := by
        simpa [Real.sin_pi_div_two] using
          ((Real.continuous_sin.continuousAt (x := Real.pi / 2)).tendsto.mono_left
            (nhdsWithin_le_nhds (s := Set.Iio (Real.pi / 2))))
      have hcos_zero : Tendsto Real.cos (𝓝[<] (Real.pi / 2)) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within Real.cos ?_ ?_
        · simpa [Real.cos_pi_div_two] using
            ((Real.continuous_cos.continuousAt (x := Real.pi / 2)).tendsto.mono_left
              (nhdsWithin_le_nhds (s := Set.Iio (Real.pi / 2))))
        · filter_upwards [Ioo_mem_nhdsLT (by positivity : (0 : ℝ) < Real.pi / 2)] with u hu
          exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1, Real.pi_pos], hu.2⟩
      have hinv : Tendsto (fun u => (Real.cos u)⁻¹) (𝓝[<] (Real.pi / 2)) atTop :=
        tendsto_inv_nhdsGT_zero.comp hcos_zero
      have hmul := Tendsto.pos_mul_atTop (by norm_num : (0 : ℝ) < 1) hsin_pos hinv
      refine hmul.congr fun u => ?_
      rw [Real.tan_eq_sin_div_cos, div_eq_mul_inv]
    have hctan_top : Tendsto (fun u => c * Real.tan u) (𝓝[<] (Real.pi / 2)) atTop :=
      Tendsto.const_mul_atTop hc_pos htan_top
    have harctan_lim : Tendsto (fun u => Real.arctan (c * Real.tan u)) (𝓝[<] (Real.pi / 2))
        (𝓝 (Real.pi / 2)) :=
      (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hctan_top
    have hdiv := harctan_lim.div_const (Real.sqrt (a * (a + b)))
    simpa [F, div_div] using hdiv
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (by positivity)
    hderiv hint hleft hright
  simpa using hftc

private lemma integral_inv_add_mul_sin_two_sq_full (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), 1 / (a + b * Real.sin (2 * φ) ^ 2) =
      2 * Real.pi / Real.sqrt (a * (a + b)) := by
  let g : ℝ → ℝ := fun φ => 1 / (a + b * Real.sin (2 * φ) ^ 2)
  have hg_cont : Continuous g := by
    refine continuous_const.div
      (continuous_const.add (continuous_const.mul
        ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2))) ?_
    intro φ
    have : 0 ≤ b * Real.sin (2 * φ) ^ 2 := mul_nonneg hb (sq_nonneg _)
    linarith
  have hg_int : ∀ x y : ℝ, IntervalIntegrable g volume x y := fun x y =>
    hg_cont.intervalIntegrable x y
  -- Period π/2 shift invariance
  have hper : ∀ k : ℕ,
      ∫ φ in ((k : ℝ) * (Real.pi / 2))..(((k : ℝ) + 1) * (Real.pi / 2)), g φ =
        ∫ φ in (0 : ℝ)..(Real.pi / 2), g φ := by
    intro k
    have hshift :
        ∫ φ in (0 : ℝ)..(Real.pi / 2), g (φ + (k : ℝ) * (Real.pi / 2)) =
          ∫ φ in (0 + (k : ℝ) * (Real.pi / 2))..(Real.pi / 2 + (k : ℝ) * (Real.pi / 2)), g φ :=
      intervalIntegral.integral_comp_add_right g ((k : ℝ) * (Real.pi / 2))
    have hbounds1 : (0 : ℝ) + (k : ℝ) * (Real.pi / 2) = (k : ℝ) * (Real.pi / 2) := zero_add _
    have hbounds2 : Real.pi / 2 + (k : ℝ) * (Real.pi / 2) = ((k : ℝ) + 1) * (Real.pi / 2) := by ring
    rw [hbounds1, hbounds2] at hshift
    rw [← hshift]
    refine intervalIntegral.integral_congr fun φ _ => ?_
    simp only [g]
    have hsin : Real.sin (2 * (φ + (k : ℝ) * (Real.pi / 2))) ^ 2 = Real.sin (2 * φ) ^ 2 := by
      have harg : 2 * (φ + (k : ℝ) * (Real.pi / 2)) = 2 * φ + (k : ℤ) * Real.pi := by
        push_cast; ring
      rw [harg, Real.sin_add_int_mul_pi, mul_pow]
      have hsign : ((-1 : ℝ) ^ (k : ℤ)) ^ 2 = 1 := by
        rw [zpow_natCast, ← pow_mul, mul_comm, pow_mul]
        norm_num
      rw [hsign, one_mul]
    rw [hsin]
  have hfull : ∫ φ in (0 : ℝ)..(2 * Real.pi), g φ = 4 * ∫ φ in (0 : ℝ)..(Real.pi / 2), g φ := by
    have h1 := (intervalIntegral.integral_add_adjacent_intervals
      (hg_int 0 (Real.pi / 2)) (hg_int (Real.pi / 2) Real.pi)).symm
    have h2 := (intervalIntegral.integral_add_adjacent_intervals
      (hg_int 0 Real.pi) (hg_int Real.pi (3 * Real.pi / 2))).symm
    have h3 := (intervalIntegral.integral_add_adjacent_intervals
      (hg_int 0 (3 * Real.pi / 2)) (hg_int (3 * Real.pi / 2) (2 * Real.pi))).symm
    have hp1 : ∫ φ in (Real.pi / 2)..Real.pi, g φ = ∫ φ in (0 : ℝ)..(Real.pi / 2), g φ := by
      simpa [show (1 : ℝ) * (Real.pi / 2) = Real.pi / 2 by ring,
        show ((1 : ℝ) + 1) * (Real.pi / 2) = Real.pi by ring] using hper 1
    have hp2 : ∫ φ in Real.pi..(3 * Real.pi / 2), g φ = ∫ φ in (0 : ℝ)..(Real.pi / 2), g φ := by
      simpa [show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring,
        show ((2 : ℝ) + 1) * (Real.pi / 2) = 3 * Real.pi / 2 by ring] using hper 2
    have hp3 : ∫ φ in (3 * Real.pi / 2)..(2 * Real.pi), g φ = ∫ φ in (0 : ℝ)..(Real.pi / 2), g φ := by
      simpa [show (3 : ℝ) * (Real.pi / 2) = 3 * Real.pi / 2 by ring,
        show ((3 : ℝ) + 1) * (Real.pi / 2) = 2 * Real.pi by ring] using hper 3
    linarith
  -- Change of variables u = 2 φ on [0, π/2] -> [0, π], then reflection symmetry on [0, π]
  have hsub : ∫ φ in (0 : ℝ)..(Real.pi / 2), g φ =
      (1 / 2) * ∫ u in (0 : ℝ)..Real.pi, 1 / (a + b * Real.sin u ^ 2) := by
    have hmul := intervalIntegral.integral_comp_mul_left
      (fun u => 1 / (a + b * Real.sin u ^ 2)) (a := (0 : ℝ)) (b := Real.pi / 2) (by norm_num : (2 : ℝ) ≠ 0)
    simp only [mul_zero, show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring, smul_eq_mul] at hmul
    simpa [g, one_div] using hmul
  have hsym : ∫ u in (0 : ℝ)..Real.pi, 1 / (a + b * Real.sin u ^ 2) =
      2 * ∫ u in (0 : ℝ)..(Real.pi / 2), 1 / (a + b * Real.sin u ^ 2) := by
    have hcont' : Continuous fun u : ℝ => 1 / (a + b * Real.sin u ^ 2) := by
      refine continuous_const.div
        (continuous_const.add (continuous_const.mul (Real.continuous_sin.pow 2))) ?_
      intro u; have : 0 ≤ b * Real.sin u ^ 2 := mul_nonneg hb (sq_nonneg _); linarith
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (hcont'.intervalIntegrable (μ := volume) 0 (Real.pi / 2))
      (hcont'.intervalIntegrable (μ := volume) (Real.pi / 2) Real.pi)).symm
    have hrefl : ∫ u in (Real.pi / 2)..Real.pi, 1 / (a + b * Real.sin u ^ 2) =
        ∫ u in (0 : ℝ)..(Real.pi / 2), 1 / (a + b * Real.sin u ^ 2) := by
      have h1 := intervalIntegral.integral_comp_sub_left
        (fun u => 1 / (a + b * Real.sin u ^ 2)) Real.pi (a := (0 : ℝ)) (b := Real.pi / 2)
      simp only [sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at h1
      rw [← h1]
      refine intervalIntegral.integral_congr fun u _ => ?_
      simp [Real.sin_pi_sub]
    linarith
  rw [hfull, hsub, hsym, integral_inv_add_mul_sin_sq_quarter a b ha hb]
  ring

/-- Azimuthal average of `cubePointCoeff θ φ` at every polar angle `θ ∈ (0, π)`:
`(1 / (2 π)) ∫_0^{2π} y_cube(θ, φ) dφ = (9 / 8) (1 - cos²θ (1 - 2 |cos θ| / √(1 + 3 cos²θ)))`. -/
theorem cubePointCoeff_azimuthal_average (θ : ℝ) (hsin : Real.sin θ ≠ 0) :
    (∫ φ in (0 : ℝ)..(2 * Real.pi), cubePointCoeff θ φ) / (2 * Real.pi) =
      (9 / 8) * (1 - Real.cos θ ^ 2 *
        (1 - 2 * |Real.cos θ| / Real.sqrt (1 + 3 * Real.cos θ ^ 2))) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  by_cases hcos : Real.cos θ = 0
  · have hconst : ∀ φ : ℝ, cubePointCoeff θ φ = 9 / 8 := by
      intro φ
      simp [cubePointCoeff, hcos]
    have hrew : (∫ φ in (0 : ℝ)..(2 * Real.pi), cubePointCoeff θ φ) =
        ∫ φ in (0 : ℝ)..(2 * Real.pi), (9 / 8 : ℝ) :=
      intervalIntegral.integral_congr fun φ _ => hconst φ
    rw [hrew, intervalIntegral.integral_const, smul_eq_mul, sub_zero, hcos]
    field_simp [hpi]
    ring
  · set t := Real.cos θ
    set s := Real.sin θ
    have ha : 0 < t ^ 2 := sq_pos_of_ne_zero hcos
    have hb : 0 ≤ s ^ 2 / 4 := by positivity
    have hsc : s ^ 2 + t ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    have hpt : ∀ φ : ℝ,
        cubePointCoeff θ φ =
          (9 / 8) * (1 - t ^ 2) +
            ((9 / 8) * t ^ 4) * (1 / (t ^ 2 + (s ^ 2 / 4) * Real.sin (2 * φ) ^ 2)) := by
      intro φ
      have hcs : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
      have h2φ : Real.sin (2 * φ) = 2 * Real.sin φ * Real.cos φ := Real.sin_two_mul φ
      have hs2 : (s * Real.cos φ) ^ 2 * (s * Real.sin φ) ^ 2 +
          (s * Real.sin φ) ^ 2 * t ^ 2 + t ^ 2 * (s * Real.cos φ) ^ 2 =
          s ^ 2 * (t ^ 2 + (s ^ 2 / 4) * Real.sin (2 * φ) ^ 2) := by
        rw [h2φ]
        have hsum : (s * Real.sin φ) ^ 2 * t ^ 2 + t ^ 2 * (s * Real.cos φ) ^ 2 =
            s ^ 2 * t ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
        rw [add_assoc, hsum, hcs]
        ring
      have hden_pos : 0 < t ^ 2 + (s ^ 2 / 4) * Real.sin (2 * φ) ^ 2 := by
        have : 0 ≤ (s ^ 2 / 4) * Real.sin (2 * φ) ^ 2 := mul_nonneg hb (sq_nonneg _)
        linarith
      have hnum : (s * Real.cos φ) ^ 2 * (s * Real.sin φ) ^ 2 * t ^ 2 =
          s ^ 2 * t ^ 2 * ((s ^ 2 / 4) * Real.sin (2 * φ) ^ 2) := by
        rw [h2φ]; ring
      change (9 / 8) * (1 - (s * Real.cos φ) ^ 2 * (s * Real.sin φ) ^ 2 * t ^ 2 /
          ((s * Real.cos φ) ^ 2 * (s * Real.sin φ) ^ 2 +
            (s * Real.sin φ) ^ 2 * t ^ 2 + t ^ 2 * (s * Real.cos φ) ^ 2)) = _
      rw [hs2, hnum]
      field_simp [hsin, hden_pos.ne']
      ring
    have hcont : Continuous fun φ : ℝ => 1 / (t ^ 2 + (s ^ 2 / 4) * Real.sin (2 * φ) ^ 2) := by
      refine continuous_const.div
        (continuous_const.add (continuous_const.mul
          ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2))) ?_
      intro φ
      have : 0 ≤ (s ^ 2 / 4) * Real.sin (2 * φ) ^ 2 := mul_nonneg hb (sq_nonneg _)
      linarith
    have hrew : (∫ φ in (0 : ℝ)..(2 * Real.pi), cubePointCoeff θ φ) =
        ∫ φ in (0 : ℝ)..(2 * Real.pi),
          ((9 / 8) * (1 - t ^ 2) +
            ((9 / 8) * t ^ 4) * (1 / (t ^ 2 + (s ^ 2 / 4) * Real.sin (2 * φ) ^ 2))) :=
      intervalIntegral.integral_congr fun φ _ => hpt φ
    rw [hrew, intervalIntegral.integral_add intervalIntegrable_const
      ((hcont.intervalIntegrable 0 (2 * Real.pi)).const_mul _),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero,
      intervalIntegral.integral_const_mul,
      integral_inv_add_mul_sin_two_sq_full (t ^ 2) (s ^ 2 / 4) ha hb]
    have hab : t ^ 2 + s ^ 2 / 4 = (1 + 3 * t ^ 2) / 4 := by linarith [hsc]
    have hsqrt : Real.sqrt (t ^ 2 * (t ^ 2 + s ^ 2 / 4)) =
        |t| * Real.sqrt (1 + 3 * t ^ 2) / 2 := by
      rw [hab, show t ^ 2 * ((1 + 3 * t ^ 2) / 4) = (t ^ 2 / 4) * (1 + 3 * t ^ 2) by ring,
        Real.sqrt_mul (by positivity),
        show t ^ 2 / 4 = (|t| / 2) ^ 2 by rw [div_pow, sq_abs]; ring,
        Real.sqrt_sq (by positivity)]
      ring
    rw [hsqrt]
    have ht_ne : |t| ≠ 0 := abs_ne_zero.mpr hcos
    have hrad_ne : Real.sqrt (1 + 3 * t ^ 2) ≠ 0 := by positivity
    have ht2 : t ^ 4 = t ^ 2 * |t| ^ 2 := by rw [sq_abs]; ring
    rw [ht2]
    field_simp [hpi, ht_ne, hrad_ne]
    ring

/-- Sec. V & Appendix A Eq. (A11) of arXiv:0706.3756v1: exact Haar-averaged pure-state fidelity
Cramér–Rao bound coefficient for the cube measurement set equals `13 / 12` (so
`F_cube ≤ 1 - (13 / 12) / N`). -/
theorem cube_haar_average_cramerRao_coeff :
    ∫ θ in (0 : ℝ)..Real.pi,
        ((∫ φ in (0 : ℝ)..(2 * Real.pi), cubePointCoeff θ φ) / (2 * Real.pi)) *
          (Real.sin θ / 2) =
      13 / 12 := by
  let h : ℝ → ℝ := fun θ =>
    (9 / 8) * (1 - Real.cos θ ^ 2 *
      (1 - 2 * |Real.cos θ| / Real.sqrt (1 + 3 * Real.cos θ ^ 2))) * (Real.sin θ / 2)
  have heq : ∫ θ in (0 : ℝ)..Real.pi,
        ((∫ φ in (0 : ℝ)..(2 * Real.pi), cubePointCoeff θ φ) / (2 * Real.pi)) *
          (Real.sin θ / 2) =
      ∫ θ in (0 : ℝ)..Real.pi, h θ := by
    refine intervalIntegral.integral_congr_ae ?_
    have hne0 : ∀ᵐ θ : ℝ ∂volume, θ ≠ (0 : ℝ) := by
      rw [ae_iff]; simp
    have hnepi : ∀ᵐ θ : ℝ ∂volume, θ ≠ Real.pi := by
      rw [ae_iff]; simp
    filter_upwards [hne0, hnepi] with θ h0 hpi hmem
    rw [Set.uIoc_of_le Real.pi_pos.le] at hmem
    have hsin : Real.sin θ ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi hmem.1 (lt_of_le_of_ne hmem.2 hpi)).ne'
    simp only [h]
    rw [cubePointCoeff_azimuthal_average θ hsin]
  rw [heq]
  have hh_cont : Continuous h := by
    have hden_cont : Continuous fun θ : ℝ => Real.sqrt (1 + 3 * Real.cos θ ^ 2) :=
      Real.continuous_sqrt.comp (continuous_const.add (continuous_const.mul (Real.continuous_cos.pow 2)))
    have hden_ne : ∀ θ : ℝ, Real.sqrt (1 + 3 * Real.cos θ ^ 2) ≠ 0 := fun θ =>
      (Real.sqrt_pos.mpr (by positivity)).ne'
    exact ((continuous_const.mul (continuous_const.sub ((Real.continuous_cos.pow 2).mul
      (continuous_const.sub ((continuous_const.mul Real.continuous_cos.abs).div hden_cont hden_ne))))).mul
      (Real.continuous_sin.div_const 2))
  -- Symmetry around θ = π/2 reduces [0, π] to 2 * ∫_0^{π/2}
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (hh_cont.intervalIntegrable (μ := volume) 0 (Real.pi / 2))
    (hh_cont.intervalIntegrable (μ := volume) (Real.pi / 2) Real.pi)).symm
  have hrefl : ∫ θ in (Real.pi / 2)..Real.pi, h θ = ∫ θ in (0 : ℝ)..(Real.pi / 2), h θ := by
    have h1 := intervalIntegral.integral_comp_sub_left h Real.pi (a := (0 : ℝ)) (b := Real.pi / 2)
    simp only [sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at h1
    rw [← h1]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp [h, Real.cos_pi_sub, Real.sin_pi_sub]
  rw [hsplit, hrefl]
  -- On [0, π/2], cos θ ≥ 0, so |cos θ| = cos θ, and the integrand has an elementary antiderivative!
  let G : ℝ → ℝ := fun θ =>
    (9 / 8) * (-Real.cos θ + Real.cos θ ^ 3 / 3 -
      (2 / 27) * (1 + 3 * Real.cos θ ^ 2) ^ ((3 : ℝ) / 2) +
      (2 / 9) * (1 + 3 * Real.cos θ ^ 2) ^ ((1 : ℝ) / 2))
  have hhalf : ∫ θ in (0 : ℝ)..(Real.pi / 2), h θ = 13 / 24 := by
    have hon : ∫ θ in (0 : ℝ)..(Real.pi / 2), h θ =
        (1 / 2) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
          (9 / 8) * (1 - Real.cos θ ^ 2 *
            (1 - 2 * Real.cos θ / Real.sqrt (1 + 3 * Real.cos θ ^ 2))) * Real.sin θ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ hθ => ?_
      rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hθ
      have hcos_nn : 0 ≤ Real.cos θ :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
      simp only [h, abs_of_nonneg hcos_nn]
      ring
    rw [hon]
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
        HasDerivAt G
          ((9 / 8) * (1 - Real.cos θ ^ 2 *
            (1 - 2 * Real.cos θ / Real.sqrt (1 + 3 * Real.cos θ ^ 2))) * Real.sin θ) θ := by
      intro θ _
      have hu_pos : 0 < 1 + 3 * Real.cos θ ^ 2 := by positivity
      have hu_deriv : HasDerivAt (fun t => 1 + 3 * Real.cos t ^ 2)
          (-6 * Real.cos θ * Real.sin θ) θ := by
        have h1 : HasDerivAt (fun t => Real.cos t ^ 2) (2 * Real.cos θ ^ 1 * (-Real.sin θ)) θ :=
          (Real.hasDerivAt_cos θ).pow 2
        have h2 := (hasDerivAt_const θ (1 : ℝ)).add (h1.const_mul 3)
        convert h2 using 1
        ring
      have hpow32 := hu_deriv.rpow_const (p := (3 : ℝ) / 2) (Or.inl hu_pos.ne')
      have hpow12 := hu_deriv.rpow_const (p := (1 : ℝ) / 2) (Or.inl hu_pos.ne')
      have hcos3 : HasDerivAt (fun t => Real.cos t ^ 3 / 3)
          ((3 * Real.cos θ ^ 2 * (-Real.sin θ)) / 3) θ :=
        ((Real.hasDerivAt_cos θ).pow 3).div_const 3
      have hG := ((((Real.hasDerivAt_cos θ).neg).add hcos3).sub
        (hpow32.const_mul (2 / 27))).add (hpow12.const_mul (2 / 9))
      have hG' := hG.const_mul (9 / 8)
      convert hG' using 1
      have hsq1 : (1 + 3 * Real.cos θ ^ 2) ^ ((3 : ℝ) / 2 - 1) =
          Real.sqrt (1 + 3 * Real.cos θ ^ 2) := by
        rw [show (3 : ℝ) / 2 - 1 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
      have hsq2 : (1 + 3 * Real.cos θ ^ 2) ^ ((1 : ℝ) / 2 - 1) =
          (Real.sqrt (1 + 3 * Real.cos θ ^ 2))⁻¹ := by
        rw [show (1 : ℝ) / 2 - 1 = -(1 / 2) by norm_num, Real.rpow_neg hu_pos.le,
          Real.sqrt_eq_rpow]
      rw [hsq1, hsq2]
      set w := Real.sqrt (1 + 3 * Real.cos θ ^ 2)
      have hrad_ne : w ≠ 0 := by positivity
      have hrad_sq : w ^ 2 = 1 + 3 * Real.cos θ ^ 2 := Real.sq_sqrt hu_pos.le
      have hpoly :
          (1 - Real.cos θ ^ 2 * (1 - 2 * Real.cos θ / w)) * Real.sin θ =
            Real.sin θ - Real.cos θ ^ 2 * Real.sin θ +
              (2 / 3) * Real.cos θ * Real.sin θ * (w - w⁻¹) := by
        have hw : w - w⁻¹ = (w ^ 2 - 1) / w := by field_simp [hrad_ne]
        rw [hw, hrad_sq]
        field_simp [hrad_ne]
        ring
      calc (9 / 8) * (1 - Real.cos θ ^ 2 * (1 - 2 * Real.cos θ / w)) * Real.sin θ
          = (9 / 8) * ((1 - Real.cos θ ^ 2 * (1 - 2 * Real.cos θ / w)) * Real.sin θ) := by ring
        _ = (9 / 8) * (Real.sin θ - Real.cos θ ^ 2 * Real.sin θ +
              (2 / 3) * Real.cos θ * Real.sin θ * (w - w⁻¹)) := by rw [hpoly]
        _ = _ := by ring
    have hcont_int : Continuous fun θ : ℝ =>
        (9 / 8) * (1 - Real.cos θ ^ 2 *
          (1 - 2 * Real.cos θ / Real.sqrt (1 + 3 * Real.cos θ ^ 2))) * Real.sin θ := by
      have hden_cont : Continuous fun θ : ℝ => Real.sqrt (1 + 3 * Real.cos θ ^ 2) :=
        Real.continuous_sqrt.comp (continuous_const.add (continuous_const.mul (Real.continuous_cos.pow 2)))
      have hden_ne : ∀ θ : ℝ, Real.sqrt (1 + 3 * Real.cos θ ^ 2) ≠ 0 := fun θ =>
        (Real.sqrt_pos.mpr (by positivity)).ne'
      exact (continuous_const.mul (continuous_const.sub ((Real.continuous_cos.pow 2).mul
        (continuous_const.sub ((continuous_const.mul Real.continuous_cos).div hden_cont hden_ne))))).mul
        Real.continuous_sin
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont_int.intervalIntegrable 0 (Real.pi / 2))]
    simp only [G, Real.cos_pi_div_two, Real.cos_zero]
    have h4_32 : (4 : ℝ) ^ ((3 : ℝ) / 2) = 8 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have h4_12 : (4 : ℝ) ^ ((1 : ℝ) / 2) = 2 := by
      rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num [h4_32, h4_12]
  linarith

/-! ## Single-Qubit Quantum Chernoff Prior and Exact Normalization (Appendix B, Eqs. (B7)–(B8)) -/

/-- Unnormalized single-qubit Quantum Chernoff eigenvalue density factor
`(λ₁ - λ₂)² / (√(λ₁ λ₂) (√λ₁ + √λ₂)²)` of Eq. (B7). -/
noncomputable def chernoffEigFactor (lam1 lam2 : ℝ) : ℝ :=
  (lam1 - lam2) ^ 2 / (Real.sqrt (lam1 * lam2) * (Real.sqrt lam1 + Real.sqrt lam2) ^ 2)

/-- Single-qubit Quantum Chernoff radial density Eq. (B8):
`p_C(r) = (C / 2) (1 - √(1 - r²)) / √(1 - r²)`. -/
noncomputable def chernoffRadialDensity (C r : ℝ) : ℝ :=
  (C / 2) * ((1 - Real.sqrt (1 - r ^ 2)) / Real.sqrt (1 - r ^ 2))

/-- Exact algebraic reduction of Eq. (B7) at qubit eigenvalues `λ₁ = (1 + r) / 2`,
`λ₂ = (1 - r) / 2` (`0 ≤ r < 1`):
`chernoffEigFactor ((1 + r) / 2) ((1 - r) / 2) = 2 (1 - √(1 - r²)) / √(1 - r²)`. -/
theorem chernoffEigFactor_blochRadius {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    chernoffEigFactor ((1 + r) / 2) ((1 - r) / 2) =
      2 * ((1 - Real.sqrt (1 - r ^ 2)) / Real.sqrt (1 - r ^ 2)) := by
  unfold chernoffEigFactor
  have h1 : 0 ≤ (1 + r) / 2 := by linarith
  have h2 : 0 ≤ (1 - r) / 2 := by linarith
  have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
  have hprod : ((1 + r) / 2) * ((1 - r) / 2) = (1 - r ^ 2) / 4 := by ring
  have hsq_prod : Real.sqrt (((1 + r) / 2) * ((1 - r) / 2)) = Real.sqrt (1 - r ^ 2) / 2 := by
    rw [hprod, Real.sqrt_div h1r2.le, show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hsum_sq : (Real.sqrt ((1 + r) / 2) + Real.sqrt ((1 - r) / 2)) ^ 2 =
      1 + Real.sqrt (1 - r ^ 2) := by
    have hexp : (Real.sqrt ((1 + r) / 2) + Real.sqrt ((1 - r) / 2)) ^ 2 =
        Real.sqrt ((1 + r) / 2) ^ 2 + Real.sqrt ((1 - r) / 2) ^ 2 +
          2 * (Real.sqrt ((1 + r) / 2) * Real.sqrt ((1 - r) / 2)) := by ring
    rw [hexp, Real.sq_sqrt h1, Real.sq_sqrt h2, ← Real.sqrt_mul h1, hsq_prod]
    ring
  rw [hsq_prod, hsum_sq]
  have hrad_ne : Real.sqrt (1 - r ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1r2).ne'
  have h1rad_ne : 1 + Real.sqrt (1 - r ^ 2) ≠ 0 := by positivity
  have hrad_sq : Real.sqrt (1 - r ^ 2) ^ 2 = 1 - r ^ 2 := Real.sq_sqrt h1r2.le
  field_simp [hrad_ne, h1rad_ne]
  nlinarith [hrad_sq]

/-- Exact integral `∫_0^1 (1 - √(1 - r²)) / √(1 - r²) dr = π / 2 - 1` (Appendix B.1). -/
theorem integral_chernoff_kernel :
    ∫ r in (0 : ℝ)..1, (1 - Real.sqrt (1 - r ^ 2)) / Real.sqrt (1 - r ^ 2) =
      Real.pi / 2 - 1 := by
  let f : ℝ → ℝ := fun r => (1 - Real.sqrt (1 - r ^ 2)) / Real.sqrt (1 - r ^ 2)
  let F : ℝ → ℝ := fun r => Real.arcsin r - r
  -- Dominate f by (1 - r)^(-1/2) on (0, 1) to establish interval integrability
  have hint_dom : IntervalIntegrable (fun r : ℝ => (1 - r) ^ (-(1 : ℝ) / 2)) volume 0 1 := by
    have hcomp := (intervalIntegral.intervalIntegrable_rpow'
      (a := (0 : ℝ)) (b := 1) (r := -(1 : ℝ) / 2) (by norm_num)).comp_sub_left 1
    simpa using hcomp.symm
  have hmeas : AEStronglyMeasurable f (volume.restrict (Set.Ioc 0 1)) := by
    have hm : Measurable f :=
      (measurable_const.sub (Real.continuous_sqrt.measurable.comp
        (measurable_const.sub (measurable_id.pow_const 2)))).div
      (Real.continuous_sqrt.measurable.comp (measurable_const.sub (measurable_id.pow_const 2)))
    exact hm.aestronglyMeasurable
  have hdom : ∀ᵐ r ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)),
      ‖f r‖ ≤ (1 - r) ^ (-(1 : ℝ) / 2) := by
    have hne1 : ∀ᵐ r ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)), r ≠ 1 := by
      rw [ae_iff]
      refine measure_mono_null (fun x hx => ?_) (measure_singleton (1 : ℝ))
      simp only [Set.mem_ofPred_eq, not_ne_iff] at hx
      exact hx
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hne1] with r hr hne1
    have hr0 : 0 < r := hr.1
    have hr1 : r < 1 := lt_of_le_of_ne hr.2 hne1
    have h1r : 0 < 1 - r := by linarith
    have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
    have hsqrt_le_1 : Real.sqrt (1 - r ^ 2) ≤ 1 := by
      rw [Real.sqrt_le_one]; nlinarith
    have hf_nn : 0 ≤ f r := div_nonneg (by linarith) (Real.sqrt_nonneg _)
    rw [Real.norm_of_nonneg hf_nn]
    have h1r_le : 1 - r ≤ 1 - r ^ 2 := by nlinarith
    have hsq_le : Real.sqrt (1 - r) ≤ Real.sqrt (1 - r ^ 2) := Real.sqrt_le_sqrt h1r_le
    calc f r = (1 - Real.sqrt (1 - r ^ 2)) / Real.sqrt (1 - r ^ 2) := rfl
      _ ≤ 1 / Real.sqrt (1 - r ^ 2) :=
          div_le_div_of_nonneg_right (by linarith [Real.sqrt_nonneg (1 - r ^ 2)])
            (Real.sqrt_nonneg _)
      _ ≤ 1 / Real.sqrt (1 - r) :=
          one_div_le_one_div_of_le (Real.sqrt_pos.mpr h1r) hsq_le
      _ = (1 - r) ^ (-(1 : ℝ) / 2) := by
          rw [neg_div, Real.rpow_neg h1r.le, ← Real.sqrt_eq_rpow, one_div]
  have hint : IntervalIntegrable f volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp hint_dom |>.mono'
      hmeas hdom
  have hderiv : ∀ r ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (f r) r := by
    intro r hr
    have h1 : r ≠ -1 := by linarith [hr.1]
    have h2 : r ≠ 1 := by linarith [hr.2]
    have hd : HasDerivAt F (1 / Real.sqrt (1 - r ^ 2) - 1) r :=
      (Real.hasDerivAt_arcsin h1 h2).sub (hasDerivAt_id' r)
    convert hd using 1
    have hrad_ne : Real.sqrt (1 - r ^ 2) ≠ 0 :=
      (Real.sqrt_pos.mpr (by nlinarith [hr.1, hr.2])).ne'
    simp only [f]
    field_simp [hrad_ne]
  have hleft' : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 (F 0)) :=
    (Real.continuous_arcsin.sub continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hright' : Tendsto F (𝓝[<] (1 : ℝ)) (𝓝 (F 1)) :=
    (Real.continuous_arcsin.sub continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (by norm_num) hderiv hint hleft' hright']
  simp [F, Real.arcsin_one, Real.arcsin_zero]

/-- Exact normalization constant `C = 4 / (π - 2)` of the single-qubit Quantum Chernoff prior
Eq. (B8) of arXiv:0706.3756v1: `∫_0^1 p_C(r) dr = 1` with `C = 4 / (π - 2)`. -/
theorem chernoffRadialDensity_normalized :
    ∫ r in (0 : ℝ)..1, chernoffRadialDensity (4 / (Real.pi - 2)) r = 1 := by
  unfold chernoffRadialDensity
  rw [intervalIntegral.integral_const_mul, integral_chernoff_kernel]
  have hpi2 : Real.pi - 2 ≠ 0 := by linarith [Real.pi_gt_three]
  field_simp [hpi2]
  ring

end QatlibQuantumMeasurement.Papers.DeBurgh08
