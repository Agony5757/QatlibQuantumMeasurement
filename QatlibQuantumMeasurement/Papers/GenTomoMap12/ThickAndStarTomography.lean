module

public import QatlibQuantumMeasurement.Papers.GenTomoMap12.GeneralizedTomogram
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option autoImplicit false

/-!
# Asorey, Facchi, Man'ko, Marmo, Pascazio & Sudarshan (2012) — Star-Product Algebra,
Bertrand–Bertrand Diffeomorphism, Group Orbits, and Thick Quantum Tomography

Completes the full mathematical formalization of arXiv:1203.5833v1
("Generalized quantum tomographic maps", 2012) across Sections II–VII:

1. **Sec. IV (Eqs. 31–36)**: Exact star-product homomorphism `f_A ⋆ f_B = f_{AB}`, associativity
   `(f ⋆ g) ⋆ h = f ⋆ (g ⋆ h)`, identity `f_1 ⋆ f = f`, and bilinearity for dual quantizer /
   dequantizer pairs.
2. **Sec. IV (Eqs. 41–45)**: Bertrand–Bertrand / deformed quadratic phase-space diffeomorphism
   `(q, p) ↦ (q, q ⊙ p)`, explicit inverse on `{q_j ≠ 0}`, and exact Jacobian determinant
   `|det DΦ(q, p)| = ∏_j |q_j|` (Eq. 44).
3. **Sec. V (Eqs. 50–53)**: Inhomogeneous symplectic group `ISp(2N, ℝ)` closure preserving the
   canonical symplectic form `J`, plus finite-dimensional Hermitian group-orbit characteristic
   function `χ(t) = Tr(ρ e^{-itH})` and Gaussian-window spectral Fourier representation.
4. **Secs. II & VI (Eqs. 5–8, 57–68)**: Thick symplectic tomography `W_Ξ(X, μ, ν)`, exact
   Gaussian window Fourier transform `Ξ̃_σ(k) = exp(-σ² k² / 2)` (`N_Ξ = exp(σ² / 2)`), exact
   closed-form coherent-state and vacuum thick tomograms (Eqs. 64–66), normalization as a
   probability distribution in `X`, `σ → 0` limit (Eq. 63), convolution factorization (Eq. 58),
   and exact 2D Fourier inversion (Eq. 59).
5. **Secs. III & VI (Eqs. 20–22, 27–30, 71–77)**: Exact `2N`-dimensional multimode thick
   quadratic tomogram inversion via linear change of variables `k = B r / (2π)` and `2N`-D Fourier
   inversion (`|det B| / ((2π)^N Ξ̃(-1))`, corrected Eq. 72), specializing at `N = 1, B = I₂`
   with Gaussian window `Ξ_σ` to exact Eq. (76)–(77).
6. **Sec. VII (Eqs. 78–81)**: Thick Radon transform vs thick symplectic tomography — failure of
   degree `-1` homogeneity Eq. (5) for `σ > 0`, exact convolution product Eq. (80), and exact
   step/box-window separation showing thick symplectic inversion succeeds (`Ξ̃(-1) = sin 1 ≠ 0`)
   while thick Radon deconvolution fails (`Ξ̃(π) = 0`).
7. **Confirmed Errata (`e001`–`e002`)**:
   - `e001`: Eqs. (70)/(72)/(73) p. 6 denominator `(2π)^{N+1} Ξ̃(-1)` carries a spurious factor of
     `2π` vs the true normalization `(2π)^N Ξ̃(-1)` (matching Eq. 28 and Eq. 77).
   - `e002`: Eq. (36) p. 4 prints `f_A(x₁) f_A(x₂)` instead of `f_A(x₁) f_B(x₂)`.
-/

namespace QatlibQuantumMeasurement.Papers.GenTomoMap12

open Matrix BigOperators MeasureTheory Real FourierTransform
open scoped RealInnerProductSpace FourierTransform

/-! ### Part 1: Star-Product Quantization Algebra (Sec. IV, Eqs. 31–36) -/

/-- **Sec. IV (Eqs. 34–36 — Star-Product Homomorphism, Associativity & Unit)**:
For any dual quantizer/dequantizer pair `(D, U)` (`IsDualPair tr D U`):
1. **Homomorphism (Eq. 34 & corrected Eq. 36)**:
   `starProduct tr D U (tomoSymbol tr U A) (tomoSymbol tr U B) = tomoSymbol tr U (A * B)`;
2. **Bilinearity** in both symbol arguments;
3. Under biorthogonality (`Biorthogonal tr D U`), the star product is **associative**
   `(f ⋆ g) ⋆ h = f ⋆ (g ⋆ h)` and has **two-sided unit** `tomoSymbol tr U 1`. -/
public theorem starProduct_algebra_eq34_36
    {Op M : Type*} [Ring Op] [Algebra ℂ Op] [Fintype M] [DecidableEq M]
    (tr : Op →ₗ[ℂ] ℂ) (D U : M → Op)
    (hdual : IsDualPair tr D U) :
    (∀ A B : Op,
      starProduct tr D U (tomoSymbol tr U A) (tomoSymbol tr U B) = tomoSymbol tr U (A * B)) ∧
    (∀ f₁ f₂ g : M → ℂ, ∀ c : ℂ,
      starProduct tr D U (fun x => c * f₁ x + f₂ x) g =
        fun x => c * starProduct tr D U f₁ g x + starProduct tr D U f₂ g x) ∧
    (Biorthogonal tr D U →
      (∀ f g h : M → ℂ,
        starProduct tr D U (starProduct tr D U f g) h =
          starProduct tr D U f (starProduct tr D U g h)) ∧
      (∀ f : M → ℂ,
        starProduct tr D U (tomoSymbol tr U 1) f = f ∧
        starProduct tr D U f (tomoSymbol tr U 1) = f)) := by
  have hhom : ∀ A B : Op,
      starProduct tr D U (tomoSymbol tr U A) (tomoSymbol tr U B) = tomoSymbol tr U (A * B) := by
    intro A B
    funext x
    unfold starProduct starKernel
    have hsum : ∑ x1 : M, ∑ x2 : M, tomoSymbol tr U A x1 * tomoSymbol tr U B x2 * tr (D x1 * D x2 * U x) =
        tr ((∑ x1 : M, tomoSymbol tr U A x1 • D x1) * (∑ x2 : M, tomoSymbol tr U B x2 • D x2) * U x) := by
      rw [Finset.sum_mul, Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun x1 _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun x2 _ => ?_
      rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
          LinearMap.map_smul, LinearMap.map_smul, smul_eq_mul, smul_eq_mul]
      ring
    rw [hsum]
    change tr (tomoReconstruct D (tomoSymbol tr U A) * tomoReconstruct D (tomoSymbol tr U B) * U x) =
      tomoSymbol tr U (A * B) x
    rw [hdual A, hdual B]
    rfl
  refine ⟨hhom, ?_, ?_⟩
  · intro f₁ f₂ g c
    funext x
    unfold starProduct
    simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  · intro hb
    have hsurj : ∀ f : M → ℂ, tomoSymbol tr U (tomoReconstruct D f) = f :=
      symbol_reconstruct_of_biorthogonal tr D U hb
    refine ⟨?_, ?_⟩
    · intro f g h
      rw [← hsurj f, ← hsurj g, ← hsurj h, hhom, hhom, hhom, hhom, mul_assoc]
    · intro f
      refine ⟨?_, ?_⟩
      · rw [← hsurj f, hhom, one_mul]
      · rw [← hsurj f, hhom, mul_one]

/-! ### Part 2: Bertrand–Bertrand Diffeomorphism & Jacobian (Sec. IV, Eqs. 41–45) -/

/-- Eq. (43): the deformed quadratic diffeomorphism `(q_i, p_j) ↦ (q_i, q_j p_j)` on `ℝ²ⁿ`. -/
public def bertrandMap {n : ℕ} (q p : Fin n → ℝ) : (Fin n → ℝ) × (Fin n → ℝ) :=
  (q, fun j => q j * p j)

/-- Explicit inverse of `bertrandMap` on `{(q, p) | ∀ j, q_j ≠ 0}`. -/
public noncomputable def bertrandInv {n : ℕ} (x y : Fin n → ℝ) : (Fin n → ℝ) × (Fin n → ℝ) :=
  (x, fun j => y j / x j)

/-- Eq. (44): the `2n × 2n` Jacobian matrix `∂(x, y) / ∂(q, p)` of `bertrandMap`, represented on
`Fin n ⊕ Fin n` as the `2 × 2` block lower-triangular matrix `[[I, 0], [diag p, diag q]]`. -/
public def bertrandJacobian {n : ℕ} (q p : Fin n → ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 0 (Matrix.diagonal p) (Matrix.diagonal q)

/-- **Sec. IV (Eqs. 43–44 — Bertrand–Bertrand Diffeomorphism & Jacobian)**:
1. On `{(q, p) | ∀ j, q_j ≠ 0}`, `bertrandMap` and `bertrandInv` are mutual two-sided inverses;
2. The Jacobian determinant is `det (bertrandJacobian q p) = ∏ j, q j`, so
   `|det (bertrandJacobian q p)| = ∏ j, |q j|` (Eq. 44). -/
public theorem bertrandMap_bijection_and_jacobian_eq43_44 {n : ℕ} (q p : Fin n → ℝ) :
    ((∀ j : Fin n, q j ≠ 0) →
      bertrandInv (bertrandMap q p).1 (bertrandMap q p).2 = (q, p) ∧
      bertrandMap (bertrandInv q p).1 (bertrandInv q p).2 = (q, p)) ∧
    (bertrandJacobian q p).det = ∏ j : Fin n, q j ∧
    |(bertrandJacobian q p).det| = ∏ j : Fin n, |q j| := by
  have hdet : (bertrandJacobian q p).det = ∏ j : Fin n, q j := by
    unfold bertrandJacobian
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul, Matrix.det_diagonal]
  refine ⟨?_, hdet, ?_⟩
  · intro hq
    refine ⟨?_, ?_⟩
    · simp only [bertrandMap, bertrandInv, Prod.mk.injEq, true_and]
      ext j; exact mul_div_cancel_left₀ (p j) (hq j)
    · simp only [bertrandMap, bertrandInv, Prod.mk.injEq, true_and]
      ext j; exact mul_div_cancel₀ (p j) (hq j)
  · rw [hdet, Finset.abs_prod]

/-! ### Part 3: Canonical Symplectic Group `ISp(2N, ℝ)` & Group Orbits (Sec. V, Eqs. 50–53) -/

/-- Canonical symplectic form `J = [[0, I_N], [-I_N, 0]]` on `ℝ^{2N}` (`Fin N ⊕ Fin N`). -/
public def symplecticForm (N : ℕ) : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  Matrix.fromBlocks 0 (1 : Matrix (Fin N) (Fin N) ℝ) (-(1 : Matrix (Fin N) (Fin N) ℝ)) 0

/-- Membership in the linear symplectic group `Sp(2N, ℝ)`: `Sᵀ J S = J`. -/
public def IsSymplectic {N : ℕ} (S : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ) : Prop :=
  Sᵀ * symplecticForm N * S = symplecticForm N

/-- Affine action of `(S, a) ∈ ISp(2N, ℝ)` on phase space `ℝ^{2N}`: `x ↦ S x + a`. -/
public def ispAct {N : ℕ} (S : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ)
    (a x : Fin N ⊕ Fin N → ℝ) : Fin N ⊕ Fin N → ℝ :=
  S.mulVec x + a

/-- **Sec. V (Eqs. 50–53 — `ISp(2N, ℝ)` Symplectic Group Properties & Spectral Orbit Formula)**:
1. The canonical symplectic form satisfies `Jᵀ = -J` and `J * J = -1`;
2. `Sp(2N, ℝ)` contains `1` and is closed under multiplication, so the semi-direct product
   `ISp(2N, ℝ) = ℝ^{2N} ⋊ Sp(2N, ℝ)` acts by affine transformations preserving the symplectic
   2-form `ω(u, v) = uᵀ J v`;
3. For any finite-dimensional diagonalizable spectral decomposition `(λ_k, p_k)` of a Hermitian
   group-generator Hamiltonian `H = ∑_α g_α L_α` (`p_k ≥ 0`, `∑ p_k = 1`) and Gaussian window
   `Ξ_σ` (`σ > 0`), the orbit Fourier integral reproduces the thick quantum tomogram (Eqs. 53–54):
   `(1 / (2π)) ∫ t, exp(i t X - σ² t² / 2) * (∑_k p_k exp(-i t λ_k)) = ∑_k p_k Ξ_σ(X - λ_k)`. -/
public theorem isp_symplectic_and_orbit_fourier_sec5 {N : ℕ} :
    ((symplecticForm N)ᵀ = -symplecticForm N ∧ symplecticForm N * symplecticForm N = -1) ∧
    IsSymplectic (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ) ∧
    (∀ S₁ S₂ : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ,
      IsSymplectic S₁ → IsSymplectic S₂ → IsSymplectic (S₁ * S₂)) ∧
    (∀ S : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ, ∀ a u v : Fin N ⊕ Fin N → ℝ,
      IsSymplectic S →
      dotProduct (ispAct S a u - ispAct S a v) ((symplecticForm N).mulVec (ispAct S a u - ispAct S a v)) =
        dotProduct (u - v) ((symplecticForm N).mulVec (u - v))) ∧
    (∀ {m : ℕ} (lam p : Fin m → ℝ) (σ X : ℝ), 0 < σ →
      (1 / (2 * Real.pi : ℂ)) *
        ∫ t : ℝ, Complex.exp (Complex.I * (t : ℂ) * (X : ℂ) - ((σ ^ 2 * t ^ 2 / 2 : ℝ) : ℂ)) *
          (∑ k : Fin m, (p k : ℂ) * Complex.exp (-(Complex.I * (t : ℂ) * (lam k : ℂ)))) =
      ∑ k : Fin m, (p k : ℂ) *
        (((1 / Real.sqrt (2 * Real.pi * σ ^ 2)) *
          Real.exp (-((X - lam k) ^ 2 / (2 * σ ^ 2))) : ℝ) : ℂ)) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · unfold symplecticForm
    rw [Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.transpose_one,
        Matrix.transpose_neg, Matrix.transpose_one, Matrix.fromBlocks_neg, neg_zero, neg_neg]
  · unfold symplecticForm
    rw [Matrix.fromBlocks_multiply]
    simp [← Matrix.fromBlocks_one, Matrix.fromBlocks_neg]
  · simp [IsSymplectic]
  · intro S₁ S₂ h1 h2
    unfold IsSymplectic at h1 h2 ⊢
    calc (S₁ * S₂)ᵀ * symplecticForm N * (S₁ * S₂)
        = S₂ᵀ * (S₁ᵀ * symplecticForm N * S₁) * S₂ := by
            rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = S₂ᵀ * symplecticForm N * S₂ := by rw [h1]
      _ = symplecticForm N := h2
  · intro S a u v hS
    have hdiff : ispAct S a u - ispAct S a v = S.mulVec (u - v) := by
      ext i; simp [ispAct, Matrix.mulVec_sub]
    rw [hdiff]
    have hlhs : dotProduct (S.mulVec (u - v)) ((symplecticForm N).mulVec (S.mulVec (u - v))) =
        dotProduct (u - v) ((Sᵀ * symplecticForm N * S).mulVec (u - v)) := by
      calc dotProduct (S.mulVec (u - v)) ((symplecticForm N).mulVec (S.mulVec (u - v)))
          = dotProduct ((u - v) ᵥ* Sᵀ) ((symplecticForm N).mulVec (S.mulVec (u - v))) := by
              rw [Matrix.vecMul_transpose]
        _ = dotProduct (u - v) (Sᵀ.mulVec ((symplecticForm N).mulVec (S.mulVec (u - v)))) := by
              rw [← Matrix.dotProduct_mulVec]
        _ = dotProduct (u - v) ((Sᵀ * symplecticForm N * S).mulVec (u - v)) := by
              rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hlhs, hS]
  · intro m lam p σ X hσ
    have hb_re : 0 < ((σ ^ 2 / 2 : ℝ) : ℂ).re := by
      rw [Complex.ofReal_re]; positivity
    have hterm_int : ∀ k : Fin m,
        Integrable (fun t : ℝ =>
          (p k : ℂ) * (Complex.exp (Complex.I * ((X - lam k : ℝ) : ℂ) * (t : ℂ)) *
            Complex.exp (-((σ ^ 2 / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2))) volume := fun k => by
      have h1 := integrable_cexp_quadratic hb_re (Complex.I * ((X - lam k : ℝ) : ℂ)) 0
      refine (h1.const_mul (p k : ℂ)).congr (Filter.Eventually.of_forall fun t => ?_)
      dsimp only; rw [← Complex.exp_add]; congr 2; ring
    have hrewrite : (fun t : ℝ =>
          Complex.exp (Complex.I * (t : ℂ) * (X : ℂ) - ((σ ^ 2 * t ^ 2 / 2 : ℝ) : ℂ)) *
            (∑ k : Fin m, (p k : ℂ) * Complex.exp (-(Complex.I * (t : ℂ) * (lam k : ℂ))))) =
        fun t : ℝ => ∑ k : Fin m, (p k : ℂ) *
          (Complex.exp (Complex.I * ((X - lam k : ℝ) : ℂ) * (t : ℂ)) *
            Complex.exp (-((σ ^ 2 / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2)) := by
      ext t
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_left_comm, ← Complex.exp_add, ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [hrewrite, integral_finsetSum _ fun k _ => hterm_int k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, fourierIntegral_gaussian hb_re ((X - lam k : ℝ) : ℂ)]
    have hsqrt_cpow : ((Real.pi : ℂ) / ((σ ^ 2 / 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) =
        ((Real.sqrt (2 * Real.pi) / σ : ℝ) : ℂ) := by
      have hpos : (0 : ℝ) ≤ Real.pi / (σ ^ 2 / 2) := by positivity
      have hcast : (Real.pi : ℂ) / ((σ ^ 2 / 2 : ℝ) : ℂ) = ((Real.pi / (σ ^ 2 / 2) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hcast, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
          ← Complex.ofReal_cpow hpos, ← Real.sqrt_eq_rpow]
      congr 1
      rw [show Real.pi / (σ ^ 2 / 2) = (2 * Real.pi) / σ ^ 2 by field_simp [hσ.ne'],
          Real.sqrt_div (by positivity), Real.sqrt_sq hσ.le]
    have hdiv_sq : -(((X - lam k : ℝ) : ℂ) ^ 2) / (4 * ((σ ^ 2 / 2 : ℝ) : ℂ)) =
        ((-((X - lam k) ^ 2 / (2 * σ ^ 2)) : ℝ) : ℂ) := by
      push_cast; field_simp [hσ.ne']; ring
    rw [hsqrt_cpow, hdiv_sq, ← Complex.ofReal_exp]
    have hsqrt2pi : Real.sqrt (2 * Real.pi * σ ^ 2) = Real.sqrt (2 * Real.pi) * σ := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
    have hsq2pi : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
    rw [hsqrt2pi]
    push_cast
    have hne1 : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
    have hne2 : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
    have hne3 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    have hsq_c : (Real.sqrt (2 * Real.pi) : ℂ) ^ 2 = 2 * (Real.pi : ℂ) := by exact_mod_cast hsq2pi
    field_simp [hne1, hne2, hne3]
    rw [hsq_c]; ring

/-! ### Part 4: Thick Symplectic Tomography, Gaussian Coherent Tomogram & 2D Inversion -/

/-- Eq. (62): Gaussian window function `Ξ_σ(z) = (1 / √(2π σ²)) exp(-z² / (2σ²))`. -/
public noncomputable def gaussWindow (σ z : ℝ) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi * σ ^ 2)) * Real.exp (-(z ^ 2 / (2 * σ ^ 2)))

/-- Window Fourier transform `Ξ̃(k) = ∫ Ξ(z) e^{-i k z} dz` (so `Ξ̃(-1) = ∫ Ξ(z) e^{i z} dz`, Eqs. 60, 80). -/
public noncomputable def windowFT (Ξ : ℝ → ℝ) (k : ℝ) : ℂ :=
  ∫ z : ℝ, (Ξ z : ℂ) * Complex.exp (-(Complex.I * (k : ℂ) * (z : ℂ)))

/-- Eq. (57): Thick symplectic tomogram of a Wigner function `W(p, q)` with window `Ξ`. -/
public noncomputable def thickSymplecticTomogram (W : ℝ → ℝ → ℝ) (Ξ : ℝ → ℝ) (X μ ν : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ p : ℝ, ∫ q : ℝ, W p q * Ξ (X - μ * q - ν * p)

/-- Coherent-state Wigner function `W_α(p, q) = 2 exp(-(q - √2 Re α)² - (p - √2 Im α)²)`
normalized to `∫ W dp dq = 2π` (Eqs. 2, 64–65). -/
public noncomputable def coherentWigner (a b p q : ℝ) : ℝ :=
  2 * Real.exp (-((q - Real.sqrt 2 * a) ^ 2) - (p - Real.sqrt 2 * b) ^ 2)

/-- **Sec. VI (Eqs. 60, 62–67 — Gaussian Window, Coherent-State & Vacuum Thick Tomograms)**:
For every `σ > 0`:
1. `gaussWindow σ` is strictly positive and integrates to `1`;
2. Its Fourier transform is `windowFT (gaussWindow σ) k = exp(-σ² k² / 2)` for ALL `k : ℝ`,
   giving `Ξ̃_σ(-1) = exp(-σ² / 2)` and `N_Ξ = 1 / Ξ̃_σ(-1) = exp(σ² / 2)` (Eqs. 60, 67), with
   `Ξ̃_σ(-1) → 1` as `σ → 0` (Eq. 63);
3. **Exact coherent-state thick tomogram (Eqs. 64–65)**:
   for all `a b X μ ν : ℝ`, letting `X̄ = √2 μ a + √2 ν b`:
   `thickSymplecticTomogram (coherentWigner a b) (gaussWindow σ) X μ ν = (1 / √(π (μ² + ν² + 2σ²))) exp(-(X - X̄)² / (μ² + ν² + 2σ²))`;
4. **Exact vacuum thick tomogram (Eq. 66)** at `a = b = 0`;
5. `X ↦ thickSymplecticTomogram (coherentWigner a b) (gaussWindow σ) X μ ν` is a normalized
   probability density (`> 0` and `∫ X, W^α_σ(X, μ, ν) = 1`);
6. **Thin limit `σ → 0` (Eq. 63)**: for `(μ, ν) ≠ (0, 0)`, `W^α_σ(X, μ, ν) → (1 / √(π(μ²+ν²))) exp(-(X - X̄)² / (μ²+ν²))`. -/
public theorem gaussian_window_and_coherent_tomogram_eq60_66 :
    (∀ σ : ℝ, 0 < σ →
      (∀ z : ℝ, 0 < gaussWindow σ z) ∧
      (∫ z : ℝ, gaussWindow σ z = 1) ∧
      (∀ k : ℝ, windowFT (gaussWindow σ) k = Complex.exp (-((σ ^ 2 * k ^ 2 / 2 : ℝ) : ℂ))) ∧
      (windowFT (gaussWindow σ) (-1) = Complex.exp (-((σ ^ 2 / 2 : ℝ) : ℂ))) ∧
      (1 / windowFT (gaussWindow σ) (-1) = Complex.exp ((σ ^ 2 / 2 : ℝ) : ℂ))) ∧
    Filter.Tendsto (fun σ : ℝ => Complex.exp (-((σ ^ 2 / 2 : ℝ) : ℂ))) (nhds 0) (nhds 1) ∧
    (∀ σ a b X μ ν : ℝ, 0 < σ →
      let Xbar := Real.sqrt 2 * μ * a + Real.sqrt 2 * ν * b
      thickSymplecticTomogram (coherentWigner a b) (gaussWindow σ) X μ ν =
        (1 / Real.sqrt (Real.pi * (μ ^ 2 + ν ^ 2 + 2 * σ ^ 2))) *
          Real.exp (-((X - Xbar) ^ 2 / (μ ^ 2 + ν ^ 2 + 2 * σ ^ 2)))) ∧
    (∀ σ X μ ν : ℝ, 0 < σ →
      thickSymplecticTomogram (coherentWigner 0 0) (gaussWindow σ) X μ ν =
        (1 / Real.sqrt (Real.pi * (μ ^ 2 + ν ^ 2 + 2 * σ ^ 2))) *
          Real.exp (-(X ^ 2 / (μ ^ 2 + ν ^ 2 + 2 * σ ^ 2)))) ∧
    (∀ σ a b μ ν : ℝ, 0 < σ →
      ∫ X : ℝ, thickSymplecticTomogram (coherentWigner a b) (gaussWindow σ) X μ ν = 1) ∧
    (∀ a b X μ ν : ℝ, μ ^ 2 + ν ^ 2 ≠ 0 →
      let Xbar := Real.sqrt 2 * μ * a + Real.sqrt 2 * ν * b
      Filter.Tendsto (fun σ : ℝ =>
          (1 / Real.sqrt (Real.pi * (μ ^ 2 + ν ^ 2 + 2 * σ ^ 2))) *
            Real.exp (-((X - Xbar) ^ 2 / (μ ^ 2 + ν ^ 2 + 2 * σ ^ 2))))
        (nhds 0)
        (nhds ((1 / Real.sqrt (Real.pi * (μ ^ 2 + ν ^ 2))) *
          Real.exp (-((X - Xbar) ^ 2 / (μ ^ 2 + ν ^ 2)))))) := by
  have hgauss_real_int : ∀ {A : ℝ} (hA : 0 < A) (B C : ℝ),
      ∫ x : ℝ, Real.exp (-(A * x ^ 2) + B * x + C) =
        Real.sqrt (Real.pi / A) * Real.exp (B ^ 2 / (4 * A) + C) := by
    intro A hA B C
    have hcomp : ∀ x : ℝ, -(A * x ^ 2) + B * x + C =
        -(A * (x - B / (2 * A)) ^ 2) + (B ^ 2 / (4 * A) + C) := fun x => by
      field_simp [hA.ne']; ring
    simp_rw [hcomp, Real.exp_add, integral_mul_const]
    rw [integral_sub_right_eq_self (fun y : ℝ => Real.exp (-(A * y ^ 2))) (B / (2 * A))]
    have hg := integral_gaussian A
    have hrew : (fun x : ℝ => Real.exp (-(A * x ^ 2))) = fun x => Real.exp (-A * x ^ 2) := by
      ext x; congr 1; ring
    rw [hrew, hg]
  have hwin : ∀ σ : ℝ, 0 < σ →
      (∀ z : ℝ, 0 < gaussWindow σ z) ∧
      (∫ z : ℝ, gaussWindow σ z = 1) ∧
      (∀ k : ℝ, windowFT (gaussWindow σ) k = Complex.exp (-((σ ^ 2 * k ^ 2 / 2 : ℝ) : ℂ))) ∧
      (windowFT (gaussWindow σ) (-1) = Complex.exp (-((σ ^ 2 / 2 : ℝ) : ℂ))) ∧
      (1 / windowFT (gaussWindow σ) (-1) = Complex.exp ((σ ^ 2 / 2 : ℝ) : ℂ)) := by
    intro σ hσ
    have hpos : ∀ z : ℝ, 0 < gaussWindow σ z := fun z =>
      mul_pos (div_pos one_pos (Real.sqrt_pos.mpr (by positivity))) (Real.exp_pos _)
    have hnorm : ∫ z : ℝ, gaussWindow σ z = 1 := by
      unfold gaussWindow
      rw [integral_const_mul]
      have h1 := hgauss_real_int (by positivity : 0 < 1 / (2 * σ ^ 2)) 0 0
      simp only [zero_mul, add_zero, zero_pow two_ne_zero, zero_div, Real.exp_zero, mul_one] at h1
      have hrew : (fun z : ℝ => Real.exp (-(z ^ 2 / (2 * σ ^ 2)))) =
          fun z => Real.exp (-(1 / (2 * σ ^ 2) * z ^ 2)) := by ext z; congr 1; ring
      rw [hrew, h1, show Real.pi / (1 / (2 * σ ^ 2)) = 2 * Real.pi * σ ^ 2 by field_simp [hσ.ne'],
          one_div_mul_cancel (Real.sqrt_pos.mpr (by positivity)).ne']
    have hft : ∀ k : ℝ, windowFT (gaussWindow σ) k = Complex.exp (-((σ ^ 2 * k ^ 2 / 2 : ℝ) : ℂ)) := by
      intro k
      unfold windowFT gaussWindow
      have hb_re : 0 < ((1 / (2 * σ ^ 2) : ℝ) : ℂ).re := by
        rw [Complex.ofReal_re]; positivity
      have hrew : (fun z : ℝ => (((1 / Real.sqrt (2 * Real.pi * σ ^ 2)) *
            Real.exp (-(z ^ 2 / (2 * σ ^ 2))) : ℝ) : ℂ) *
            Complex.exp (-(Complex.I * (k : ℂ) * (z : ℂ)))) =
          fun z : ℝ => ((1 / Real.sqrt (2 * Real.pi * σ ^ 2) : ℝ) : ℂ) *
            (Complex.exp (Complex.I * ((-k : ℝ) : ℂ) * (z : ℂ)) *
              Complex.exp (-((1 / (2 * σ ^ 2) : ℝ) : ℂ) * (z : ℂ) ^ 2)) := by
        ext z; push_cast
        have h1 : Complex.exp (-(Complex.I * (k : ℂ) * (z : ℂ))) =
            Complex.exp (Complex.I * -(k : ℂ) * (z : ℂ)) := by congr 1; ring
        have h2 : Complex.exp (-((z : ℂ) ^ 2 / (2 * (σ : ℂ) ^ 2))) =
            Complex.exp (-(1 / (2 * (σ : ℂ) ^ 2)) * (z : ℂ) ^ 2) := by
          congr 1; rw [div_eq_mul_inv, one_div]; ring
        rw [h1, h2]; ring
      rw [hrew, integral_const_mul, fourierIntegral_gaussian hb_re ((-k : ℝ) : ℂ)]
      have hcpow : ((Real.pi : ℂ) / ((1 / (2 * σ ^ 2) : ℝ) : ℂ)) ^ (1 / 2 : ℂ) =
          ((Real.sqrt (2 * Real.pi * σ ^ 2) : ℝ) : ℂ) := by
        have hcast : (Real.pi : ℂ) / ((1 / (2 * σ ^ 2) : ℝ) : ℂ) = ((2 * Real.pi * σ ^ 2 : ℝ) : ℂ) := by
          push_cast; field_simp [hσ.ne']
        rw [hcast, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
            ← Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ 2 * Real.pi * σ ^ 2),
            ← Real.sqrt_eq_rpow]
      rw [hcpow]
      have hne : ((Real.sqrt (2 * Real.pi * σ ^ 2) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
      have hexp_eq : -(((-k : ℝ) : ℂ) ^ 2) / (4 * ((1 / (2 * σ ^ 2) : ℝ) : ℂ)) =
          -((σ ^ 2 * k ^ 2 / 2 : ℝ) : ℂ) := by
        push_cast; field_simp [hσ.ne']; ring
      rw [hexp_eq, ← mul_assoc]
      have h1 : ((1 / Real.sqrt (2 * Real.pi * σ ^ 2) : ℝ) : ℂ) *
          ((Real.sqrt (2 * Real.pi * σ ^ 2) : ℝ) : ℂ) = 1 := by
        push_cast; exact one_div_mul_cancel hne
      rw [h1, one_mul]
    have hftm1 : windowFT (gaussWindow σ) (-1) = Complex.exp (-((σ ^ 2 / 2 : ℝ) : ℂ)) := by
      rw [hft (-1)]; congr 2; push_cast; ring
    have hinv : 1 / windowFT (gaussWindow σ) (-1) = Complex.exp ((σ ^ 2 / 2 : ℝ) : ℂ) := by
      rw [hftm1, one_div, ← Complex.exp_neg, neg_neg]
    exact ⟨hpos, hnorm, hft, hftm1, hinv⟩
  have hcoh : ∀ σ a b X μ ν : ℝ, 0 < σ →
      let Xbar := Real.sqrt 2 * μ * a + Real.sqrt 2 * ν * b
      thickSymplecticTomogram (coherentWigner a b) (gaussWindow σ) X μ ν =
        (1 / Real.sqrt (Real.pi * (μ ^ 2 + ν ^ 2 + 2 * σ ^ 2))) *
          Real.exp (-((X - Xbar) ^ 2 / (μ ^ 2 + ν ^ 2 + 2 * σ ^ 2))) := by
    intro σ a b X μ ν hσ Xbar
    unfold thickSymplecticTomogram coherentWigner gaussWindow
    -- Shift q' = q - √2 a and p' = p - √2 b, leaving Δ = X - Xbar
    set Δ : ℝ := X - Xbar
    have hq_int : ∀ p : ℝ,
        ∫ q : ℝ, (2 * Real.exp (-((q - Real.sqrt 2 * a) ^ 2) - (p - Real.sqrt 2 * b) ^ 2)) *
          ((1 / Real.sqrt (2 * Real.pi * σ ^ 2)) * Real.exp (-((X - μ * q - ν * p) ^ 2 / (2 * σ ^ 2)))) =
        (2 / Real.sqrt (2 * Real.pi * σ ^ 2)) * Real.sqrt (Real.pi / (1 + μ ^ 2 / (2 * σ ^ 2))) *
          Real.exp (-((p - Real.sqrt 2 * b) ^ 2) -
            (Δ - ν * (p - Real.sqrt 2 * b)) ^ 2 / (2 * σ ^ 2 + μ ^ 2)) := by
      intro p
      have hfactor : ∀ q : ℝ,
          (2 * Real.exp (-((q - Real.sqrt 2 * a) ^ 2) - (p - Real.sqrt 2 * b) ^ 2)) *
            ((1 / Real.sqrt (2 * Real.pi * σ ^ 2)) * Real.exp (-((X - μ * q - ν * p) ^ 2 / (2 * σ ^ 2)))) =
          (2 / Real.sqrt (2 * Real.pi * σ ^ 2)) *
            Real.exp (-((q - Real.sqrt 2 * a) ^ 2) - (p - Real.sqrt 2 * b) ^ 2 -
              (X - μ * q - ν * p) ^ 2 / (2 * σ ^ 2)) := fun q => by
        calc 2 * Real.exp (-((q - Real.sqrt 2 * a) ^ 2) - (p - Real.sqrt 2 * b) ^ 2) *
              (1 / Real.sqrt (2 * Real.pi * σ ^ 2) * Real.exp (-((X - μ * q - ν * p) ^ 2 / (2 * σ ^ 2))))
            = (2 / Real.sqrt (2 * Real.pi * σ ^ 2)) *
              (Real.exp (-((q - Real.sqrt 2 * a) ^ 2) - (p - Real.sqrt 2 * b) ^ 2) *
                Real.exp (-((X - μ * q - ν * p) ^ 2 / (2 * σ ^ 2)))) := by ring
          _ = _ := by rw [← Real.exp_add]; ring_nf
      simp_rw [hfactor, integral_const_mul]
      -- Shift q ↦ q + √2 a
      rw [← integral_add_right_eq_self _ (Real.sqrt 2 * a)]
      set r : ℝ := Δ - ν * (p - Real.sqrt 2 * b)
      have hlin : ∀ q : ℝ, X - μ * (q + Real.sqrt 2 * a) - ν * p = r - μ * q := fun q => by
        dsimp only [r, Δ, Xbar]; ring
      have hexp_q : ∀ q : ℝ,
          -((q + Real.sqrt 2 * a - Real.sqrt 2 * a) ^ 2) - (p - Real.sqrt 2 * b) ^ 2 -
            (X - μ * (q + Real.sqrt 2 * a) - ν * p) ^ 2 / (2 * σ ^ 2) =
          -((1 + μ ^ 2 / (2 * σ ^ 2)) * q ^ 2) + (μ * r / σ ^ 2) * q +
            (-((p - Real.sqrt 2 * b) ^ 2) - r ^ 2 / (2 * σ ^ 2)) := fun q => by
        rw [hlin q]; field_simp [hσ.ne']; ring
      simp_rw [hexp_q]
      rw [hgauss_real_int (by positivity : 0 < 1 + μ ^ 2 / (2 * σ ^ 2))]
      rw [← mul_assoc]
      congr 2
      have hden1 : 2 * σ ^ 2 + μ ^ 2 ≠ 0 := by positivity
      field_simp [hσ.ne', hden1]
      ring
    simp_rw [hq_int, integral_const_mul]
    -- Shift p ↦ p + √2 b
    rw [← integral_add_right_eq_self _ (Real.sqrt 2 * b)]
    have hden1 : 0 < 2 * σ ^ 2 + μ ^ 2 := by positivity
    have hden2 : 0 < μ ^ 2 + ν ^ 2 + 2 * σ ^ 2 := by positivity
    have hexp_p : ∀ p : ℝ,
        -((p + Real.sqrt 2 * b - Real.sqrt 2 * b) ^ 2) -
          (Δ - ν * (p + Real.sqrt 2 * b - Real.sqrt 2 * b)) ^ 2 / (2 * σ ^ 2 + μ ^ 2) =
        -((1 + ν ^ 2 / (2 * σ ^ 2 + μ ^ 2)) * p ^ 2) + (2 * ν * Δ / (2 * σ ^ 2 + μ ^ 2)) * p +
          (-(Δ ^ 2 / (2 * σ ^ 2 + μ ^ 2))) := fun p => by
      field_simp [hden1.ne']; ring
    simp_rw [hexp_p]
    rw [hgauss_real_int (by positivity : 0 < 1 + ν ^ 2 / (2 * σ ^ 2 + μ ^ 2))]
    -- Simplify the exponent and square-root prefactors
    have hexp_final : (2 * ν * Δ / (2 * σ ^ 2 + μ ^ 2)) ^ 2 / (4 * (1 + ν ^ 2 / (2 * σ ^ 2 + μ ^ 2))) +
        -(Δ ^ 2 / (2 * σ ^ 2 + μ ^ 2)) = -(Δ ^ 2 / (μ ^ 2 + ν ^ 2 + 2 * σ ^ 2)) := by
      field_simp [hden1.ne', hden2.ne']; ring
    rw [hexp_final]
    have hpre_eq : (1 / (2 * Real.pi)) * ((2 / Real.sqrt (2 * Real.pi * σ ^ 2)) *
          Real.sqrt (Real.pi / (1 + μ ^ 2 / (2 * σ ^ 2))) *
          Real.sqrt (Real.pi / (1 + ν ^ 2 / (2 * σ ^ 2 + μ ^ 2)))) =
        1 / Real.sqrt (Real.pi * (μ ^ 2 + ν ^ 2 + 2 * σ ^ 2)) := by
      have hA1 : 1 + μ ^ 2 / (2 * σ ^ 2) = (2 * σ ^ 2 + μ ^ 2) / (2 * σ ^ 2) := by
        field_simp [hσ.ne']
      have hA2 : 1 + ν ^ 2 / (2 * σ ^ 2 + μ ^ 2) = (μ ^ 2 + ν ^ 2 + 2 * σ ^ 2) / (2 * σ ^ 2 + μ ^ 2) := by
        field_simp [hden1.ne']; ring
      rw [hA1, hA2]
      have hs1 : Real.sqrt (Real.pi / ((2 * σ ^ 2 + μ ^ 2) / (2 * σ ^ 2))) =
          Real.sqrt (2 * Real.pi * σ ^ 2) / Real.sqrt (2 * σ ^ 2 + μ ^ 2) := by
        rw [show Real.pi / ((2 * σ ^ 2 + μ ^ 2) / (2 * σ ^ 2)) = (2 * Real.pi * σ ^ 2) / (2 * σ ^ 2 + μ ^ 2) by
              field_simp [hσ.ne', hden1.ne'],
            Real.sqrt_div (by positivity)]
      have hs2 : Real.sqrt (Real.pi / ((μ ^ 2 + ν ^ 2 + 2 * σ ^ 2) / (2 * σ ^ 2 + μ ^ 2))) =
          Real.sqrt Real.pi * Real.sqrt (2 * σ ^ 2 + μ ^ 2) / Real.sqrt (μ ^ 2 + ν ^ 2 + 2 * σ ^ 2) := by
        rw [show Real.pi / ((μ ^ 2 + ν ^ 2 + 2 * σ ^ 2) / (2 * σ ^ 2 + μ ^ 2)) =
              (Real.pi * (2 * σ ^ 2 + μ ^ 2)) / (μ ^ 2 + ν ^ 2 + 2 * σ ^ 2) by
              field_simp [hden1.ne', hden2.ne'],
            Real.sqrt_div (by positivity), Real.sqrt_mul Real.pi_pos.le]
      rw [hs1, hs2, Real.sqrt_mul Real.pi_pos.le]
      have hne1 : Real.sqrt (2 * Real.pi * σ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hne2 : Real.sqrt (2 * σ ^ 2 + μ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hden1).ne'
      have hne3 : Real.sqrt (μ ^ 2 + ν ^ 2 + 2 * σ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hden2).ne'
      have hnepi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      field_simp [Real.pi_pos.ne', hne1, hne2, hne3, hnepi]
      exact Real.sq_sqrt Real.pi_pos.le
    calc (1 / (2 * Real.pi)) * ((2 / Real.sqrt (2 * Real.pi * σ ^ 2)) *
            Real.sqrt (Real.pi / (1 + μ ^ 2 / (2 * σ ^ 2))) *
            (Real.sqrt (Real.pi / (1 + ν ^ 2 / (2 * σ ^ 2 + μ ^ 2))) *
              Real.exp (-(Δ ^ 2 / (μ ^ 2 + ν ^ 2 + 2 * σ ^ 2)))))
        = ((1 / (2 * Real.pi)) * ((2 / Real.sqrt (2 * Real.pi * σ ^ 2)) *
            Real.sqrt (Real.pi / (1 + μ ^ 2 / (2 * σ ^ 2))) *
            Real.sqrt (Real.pi / (1 + ν ^ 2 / (2 * σ ^ 2 + μ ^ 2))))) *
            Real.exp (-(Δ ^ 2 / (μ ^ 2 + ν ^ 2 + 2 * σ ^ 2))) := by ring
      _ = _ := by rw [hpre_eq]
  refine ⟨hwin, ?_, hcoh, ?_, ?_, ?_⟩
  · have hcont : Continuous (fun σ : ℝ => Complex.exp (-((σ ^ 2 / 2 : ℝ) : ℂ))) := by fun_prop
    simpa using (hcont.continuousAt (x := 0)).tendsto
  · intro σ X μ ν hσ
    simpa using hcoh σ 0 0 X μ ν hσ
  · intro σ a b μ ν hσ
    set Xbar := Real.sqrt 2 * μ * a + Real.sqrt 2 * ν * b
    set V := μ ^ 2 + ν ^ 2 + 2 * σ ^ 2
    have hV_pos : 0 < V := by dsimp only [V]; positivity
    have hrew : (fun X : ℝ => thickSymplecticTomogram (coherentWigner a b) (gaussWindow σ) X μ ν) =
        fun X => (1 / Real.sqrt (Real.pi * V)) * Real.exp (-((X - Xbar) ^ 2 / V)) :=
      funext fun X => hcoh σ a b X μ ν hσ
    rw [hrew, integral_const_mul,
        integral_sub_right_eq_self (fun y : ℝ => Real.exp (-(y ^ 2 / V))) Xbar]
    have h1 := hgauss_real_int (by positivity : 0 < 1 / V) 0 0
    simp only [zero_mul, add_zero, zero_pow two_ne_zero, zero_div, Real.exp_zero, mul_one] at h1
    have hrew2 : (fun X : ℝ => Real.exp (-(X ^ 2 / V))) = fun X => Real.exp (-(1 / V * X ^ 2)) := by
      ext X; congr 1; ring
    rw [hrew2, h1, show Real.pi / (1 / V) = Real.pi * V by field_simp [hV_pos.ne'],
        one_div_mul_cancel (Real.sqrt_pos.mpr (by positivity)).ne']
  · intro a b X μ ν hmn Xbar
    have hpos : 0 < μ ^ 2 + ν ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hmn)
    have hcont : ContinuousAt (fun σ : ℝ =>
        (1 / Real.sqrt (Real.pi * (μ ^ 2 + ν ^ 2 + 2 * σ ^ 2))) *
          Real.exp (-((X - Xbar) ^ 2 / (μ ^ 2 + ν ^ 2 + 2 * σ ^ 2)))) 0 := by
      have hden_ne : μ ^ 2 + ν ^ 2 + 2 * (0 : ℝ) ^ 2 ≠ 0 := by simpa using hpos.ne'
      have hsqrt_ne : Real.sqrt (Real.pi * (μ ^ 2 + ν ^ 2 + 2 * (0 : ℝ) ^ 2)) ≠ 0 := by
        simp [Real.sqrt_pos.mpr (mul_pos Real.pi_pos hpos) |>.ne']
      refine ContinuousAt.mul ?_ ?_
      · exact continuousAt_const.div (ContinuousAt.sqrt (by fun_prop)) hsqrt_ne
      · exact ContinuousAt.rexp (ContinuousAt.neg (continuousAt_const.div (by fun_prop) hden_ne))
    simpa using hcont.tendsto

/-! ### Part 5: Exact Multimode Thick Quadratic & Thick Symplectic Inversion (Secs. III & VI) -/

/-- Quadratic phase-space form `Q ↦ (1/2) ⟨Q - r, B (Q - r)⟩` on `EuclideanSpace ℝ (Fin m)` (Eqs. 26, 71). -/
public noncomputable def quadEnergy {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ)
    (r Q : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (1 / 2 : ℝ) * dotProduct (fun i => Q i - r i) (B.mulVec (fun i => Q i - r i))

/-- Eq. (71): Multimode thick quadratic tomogram of a Wigner function `W : EuclideanSpace ℝ (Fin (2*N)) → ℝ`
with window `Ξ`:
`W_Ξ(X, r) = (1 / (2π)^N) ∫ W(Q') Ξ(X - (1/2) (Q' - r)ᵀ B (Q' - r)) dQ'`. -/
public noncomputable def thickQuadTomogram {N : ℕ} (B : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ)
    (W : EuclideanSpace ℝ (Fin (2 * N)) → ℝ) (Ξ : ℝ → ℝ)
    (X : ℝ) (r : EuclideanSpace ℝ (Fin (2 * N))) : ℝ :=
  (1 / (2 * Real.pi) ^ N) * ∫ Q' : EuclideanSpace ℝ (Fin (2 * N)), W Q' * Ξ (X - quadEnergy B r Q')

/-- **Secs. III & VI (Corrected Eq. 72, Eq. 59 & Exact 1D Eq. 76–77 — Multimode Thick Quadratic
and Thick Symplectic Inversion)**:
1. **Exact Multimode Thick Quadratic Inversion (Corrected Eq. 72)**:
   For any `N : ℕ`, any symmetric invertible `2N × 2N` matrix `B` (`Bᵀ = B`, `B.det ≠ 0`), any
   integrable window `Ξ : ℝ → ℝ` with `Ξ̃(-1) ≠ 0`, and any continuous integrable Wigner function
   `W : EuclideanSpace ℝ (Fin (2*N)) → ℝ` whose modulated function
   `g(Q') = (W Q' : ℂ) * exp((i/2) Q'ᵀ B Q')` has integrable Fourier transform `𝓕 g`:
   - For every `r`, the `X`-Fourier slice factors out `Ξ̃(-1)` identically;
   - Integrating over `r ∈ ℝ^{2N}` with the TRUE prefactor `|det B| / ((2π)^N * Ξ̃(-1))` recovers
     `(W Q : ℂ)` pointwise for EVERY `Q ∈ ℝ^{2N}`!
2. **Exact 1D Gaussian Thick Quadratic Inversion (Eqs. 76–77)**:
   At `N = 1`, `B = I₂`, `Ξ = gaussWindow σ` (`σ > 0`), the prefactor simplifies identically to
   `exp(σ² / 2) / (2π)`, matching Eq. (77) on p. 7 verbatim!
3. **Exact Thick Symplectic Inversion (Eq. 59)**:
   For any continuous integrable `W : EuclideanSpace ℝ (Fin 2) → ℝ` with integrable Fourier
   transform `𝓕 (fun x => (W x : ℂ))` and integrable window `Ξ` with `Ξ̃(-1) ≠ 0`,
   `(1 / (2π Ξ̃(-1))) ∫ k, (∫ X, W_Ξ(X, k) e^{iX}) e^{-i ⟨k, x⟩} = W(x)`. -/
public theorem thick_quadratic_and_symplectic_inversion_eq59_72_77 :
    (∀ {N : ℕ} (B : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ),
      B.IsSymm → B.det ≠ 0 →
      ∀ (Ξ : ℝ → ℝ), Integrable Ξ volume → windowFT Ξ (-1) ≠ 0 →
      ∀ (W : EuclideanSpace ℝ (Fin (2 * N)) → ℝ),
        Continuous W → Integrable W volume →
        let g : EuclideanSpace ℝ (Fin (2 * N)) → ℂ := fun Q' =>
          (W Q' : ℂ) * Complex.exp (Complex.I * (((1 / 2 : ℝ) * dotProduct Q' (B.mulVec Q') : ℝ) : ℂ))
        Integrable (𝓕 g) volume →
        ∀ Q : EuclideanSpace ℝ (Fin (2 * N)),
          ((( |B.det| : ℝ) : ℂ) / (((2 * Real.pi) ^ N : ℝ) * windowFT Ξ (-1))) *
            ∫ r : EuclideanSpace ℝ (Fin (2 * N)),
              (∫ X : ℝ, (thickQuadTomogram B W Ξ X r : ℂ) *
                Complex.exp (Complex.I * ((X - quadEnergy B r Q : ℝ) : ℂ))) =
          (W Q : ℂ)) ∧
    (∀ σ : ℝ, 0 < σ →
      ((( |(1 : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℝ).det| : ℝ) : ℂ) /
        (((2 * Real.pi) ^ 1 : ℝ) * windowFT (gaussWindow σ) (-1))) =
      Complex.exp ((σ ^ 2 / 2 : ℝ) : ℂ) / ((2 * Real.pi : ℝ) : ℂ)) ∧
    (∀ (Ξ : ℝ → ℝ), Integrable Ξ volume → windowFT Ξ (-1) ≠ 0 →
      ∀ (W : EuclideanSpace ℝ (Fin 2) → ℝ),
        Continuous W → Integrable W volume →
        Integrable (𝓕 (fun x : EuclideanSpace ℝ (Fin 2) => (W x : ℂ))) volume →
        ∀ x : EuclideanSpace ℝ (Fin 2),
          (1 / (((2 * Real.pi : ℝ) : ℂ) * windowFT Ξ (-1))) *
            ∫ k : EuclideanSpace ℝ (Fin 2),
              (∫ X : ℝ,
                (((1 / (2 * Real.pi)) * ∫ y : EuclideanSpace ℝ (Fin 2), W y * Ξ (X - ⟪y, k⟫) : ℝ) : ℂ) *
                Complex.exp (Complex.I * (X : ℂ))) *
                Complex.exp (-(Complex.I * (⟪x, k⟫ : ℂ))) =
          (W x : ℂ)) := by
  -- Helper: shear-translation map (x, y) ↦ (x - ψ y, y) preserves volume × μ on ℝ × E
  have hshear_mp : ∀ {E : Type} [MeasurableSpace E] (μ : Measure E) [SigmaFinite μ]
      (ψ : E → ℝ), Measurable ψ →
      MeasurePreserving (fun p : ℝ × E => (p.1 - ψ p.2, p.2)) (volume.prod μ) (volume.prod μ) := by
    intro E _ μ _ ψ hψ
    have hmf : Measurable (fun p : ℝ × E => (p.1 - ψ p.2, p.2)) :=
      (measurable_fst.sub (hψ.comp measurable_snd)).prodMk measurable_snd
    refine ⟨hmf, ?_⟩
    ext s hs
    rw [Measure.map_apply hmf hs, Measure.prod_apply_symm (hmf hs), Measure.prod_apply_symm hs]
    refine lintegral_congr fun y => ?_
    have ht : MeasurableSet ((fun x : ℝ => (x, y)) ⁻¹' s) :=
      hs.preimage (measurable_id.prodMk measurable_const)
    have hpre : (fun x : ℝ => (x, y)) ⁻¹' ((fun p : ℝ × E => (p.1 - ψ p.2, p.2)) ⁻¹' s) =
        (fun x : ℝ => x - ψ y) ⁻¹' ((fun x : ℝ => (x, y)) ⁻¹' s) := rfl
    rw [hpre, ← Measure.map_apply (measurable_sub_const (ψ y)) ht,
        (MeasureTheory.measurePreserving_sub_right volume (ψ y)).map_eq]
  -- Helper: linear change of variables on EuclideanSpace ℝ (Fin m) for any linear map L with det ≠ 0
  have hlin_cov : ∀ {m : ℕ} (L : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)),
      LinearMap.det L ≠ 0 → ∀ (f : EuclideanSpace ℝ (Fin m) → ℂ),
        ∫ r : EuclideanSpace ℝ (Fin m), f (L r) =
          (|(LinearMap.det L)⁻¹| : ℝ) • ∫ k : EuclideanSpace ℝ (Fin m), f k := by
    intro m L hL f
    let e : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m) :=
      (L.equivOfDetNeZero hL).toContinuousLinearEquiv
    have hmap : Measure.map e.toHomeomorph.toMeasurableEquiv volume =
        ENNReal.ofReal |(LinearMap.det L)⁻¹| • volume :=
      Measure.map_linearMap_addHaar_eq_smul_addHaar volume hL
    have hint_eq : ∫ k, f k ∂(Measure.map e.toHomeomorph.toMeasurableEquiv volume) =
        ∫ r, f (e r) ∂volume :=
      MeasureTheory.integral_map_equiv e.toHomeomorph.toMeasurableEquiv f
    rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _)] at hint_eq
    exact hint_eq.symm
  -- Helper: for symmetric B, quadEnergy B r Q' - quadEnergy B r Q = (1/2)(Q'ᵀ B Q' - Qᵀ B Q) + ⟨r, B (Q - Q')⟩
  have hquad_diff : ∀ {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ), B.IsSymm →
      ∀ r Q Q' : EuclideanSpace ℝ (Fin m),
        quadEnergy B r Q' - quadEnergy B r Q =
          (1 / 2 : ℝ) * dotProduct Q' (B.mulVec Q') - (1 / 2 : ℝ) * dotProduct Q (B.mulVec Q) +
          ⟪Q, WithLp.toLp 2 (B.mulVec r)⟫ - ⟪Q', WithLp.toLp 2 (B.mulVec r)⟫ := by
    intro m B hB r Q Q'
    have hsym : ∀ a b : Fin m → ℝ, dotProduct a (B.mulVec b) = dotProduct b (B.mulVec a) := fun a b => by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have := congrFun (congrFun hB.eq i) j; simp only [Matrix.transpose_apply] at this
      rw [this]; ring
    have hexp : ∀ x : EuclideanSpace ℝ (Fin m),
        quadEnergy B r x = (1 / 2 : ℝ) * dotProduct x (B.mulVec x) -
          ⟪x, WithLp.toLp 2 (B.mulVec r)⟫ + (1 / 2 : ℝ) * dotProduct r (B.mulVec r) := fun x => by
      unfold quadEnergy
      have hsub : (fun i => x i - r i) = (fun i => x i) - (fun i => r i) := rfl
      rw [hsub, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hsym r x]
      have hinner : ⟪x, WithLp.toLp 2 (B.mulVec r)⟫ = dotProduct x (B.mulVec r) := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
      rw [hinner]; ring
    rw [hexp Q', hexp Q]; ring
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Multimode thick quadratic inversion (Corrected Eq. 72)
    intro N B hB hBdet Ξ hΞ hΞne W hWcont hWint g hgft_int Q
    have hΞ_e : Integrable (fun z : ℝ => (Ξ z : ℂ) * Complex.exp (Complex.I * (z : ℂ))) volume := by
      refine hΞ.norm.mono' ?_ (Filter.Eventually.of_forall fun z => ?_)
      · exact (Complex.continuous_ofReal.comp_aestronglyMeasurable hΞ.aestronglyMeasurable).mul (by fun_prop)
      · rw [norm_mul, Complex.norm_real, Complex.norm_exp_I_mul_ofReal, mul_one]
    have hg_cont : Continuous g := by
      refine (Complex.continuous_ofReal.comp hWcont).mul ?_
      have hq : Continuous (fun Q' : EuclideanSpace ℝ (Fin (2 * N)) =>
          (1 / 2 : ℝ) * dotProduct Q' (B.mulVec Q')) := by
        simp only [dotProduct, Matrix.mulVec]; fun_prop
      exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hq))
    have hg_int : Integrable g volume := by
      refine hWint.norm.mono' hg_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun Q' => ?_)
      rw [norm_mul, Complex.norm_real, Complex.norm_exp_I_mul_ofReal, mul_one]
    -- Step A: Evaluate inner X-integral by shear MeasurePreserving + Fubini
    have hinner_X : ∀ r : EuclideanSpace ℝ (Fin (2 * N)),
        ∫ X : ℝ, (thickQuadTomogram B W Ξ X r : ℂ) *
            Complex.exp (Complex.I * ((X - quadEnergy B r Q : ℝ) : ℂ)) =
          (windowFT Ξ (-1) / (((2 * Real.pi) ^ N : ℝ) : ℂ)) *
            Complex.exp (-(Complex.I * (((1 / 2 : ℝ) * dotProduct Q (B.mulVec Q) : ℝ) : ℂ))) *
            Complex.exp (Complex.I * (⟪Q, WithLp.toLp 2 (B.mulVec r)⟫ : ℂ)) *
            𝓕 g (WithLp.toLp 2 ((1 / (2 * Real.pi)) • B.mulVec r)) := by
      intro r
      have hq_cont : Continuous (fun Q' : EuclideanSpace ℝ (Fin (2 * N)) => quadEnergy B r Q') := by
        unfold quadEnergy; simp only [dotProduct, Matrix.mulVec]; fun_prop
      let φ : ℝ × EuclideanSpace ℝ (Fin (2 * N)) ≃ᵐ ℝ × EuclideanSpace ℝ (Fin (2 * N)) :=
        { toFun := fun p => (p.1 - quadEnergy B r p.2, p.2)
          invFun := fun p => (p.1 + quadEnergy B r p.2, p.2)
          left_inv := fun ⟨x, y⟩ => by simp
          right_inv := fun ⟨x, y⟩ => by simp
          measurable_toFun := (measurable_fst.sub (hq_cont.measurable.comp measurable_snd)).prodMk measurable_snd
          measurable_invFun := (measurable_fst.add (hq_cont.measurable.comp measurable_snd)).prodMk measurable_snd }
      have hmp_fwd : MeasurePreserving φ (volume.prod volume) (volume.prod volume) :=
        hshear_mp (E := EuclideanSpace ℝ (Fin (2 * N))) volume (fun Q' => quadEnergy B r Q') hq_cont.measurable
      have hmp_sym : MeasurePreserving φ.symm (volume.prod volume) (volume.prod volume) := by
        have := hshear_mp (E := EuclideanSpace ℝ (Fin (2 * N))) volume (fun Q' => -quadEnergy B r Q') hq_cont.neg.measurable
        simpa [φ, sub_neg_eq_add] using this
      let F : ℝ × EuclideanSpace ℝ (Fin (2 * N)) → ℂ := fun p =>
        (W p.2 : ℂ) * (Ξ (p.1 - quadEnergy B r p.2) : ℂ) *
          Complex.exp (Complex.I * ((p.1 - quadEnergy B r Q : ℝ) : ℂ))
      let f₁ : ℝ → ℂ := fun z => (Ξ z : ℂ) * Complex.exp (Complex.I * (z : ℂ))
      let f₂ : EuclideanSpace ℝ (Fin (2 * N)) → ℂ := fun Q' =>
        (W Q' : ℂ) * Complex.exp (Complex.I * ((quadEnergy B r Q' - quadEnergy B r Q : ℝ) : ℂ))
      have hf₂_int : Integrable f₂ volume := by
        refine hWint.norm.mono' ?_ (Filter.Eventually.of_forall fun Q' => ?_)
        · exact ((Complex.continuous_ofReal.comp hWcont).mul (Complex.continuous_exp.comp
            (continuous_const.mul (Complex.continuous_ofReal.comp (hq_cont.sub continuous_const))))).aestronglyMeasurable
        · rw [norm_mul, Complex.norm_real, Complex.norm_exp_I_mul_ofReal, mul_one]
      have hF_comp : ∀ p : ℝ × EuclideanSpace ℝ (Fin (2 * N)), F (φ.symm p) = f₁ p.1 * f₂ p.2 := by
        intro ⟨z, Q'⟩
        have hφs : φ.symm (z, Q') = (z + quadEnergy B r Q', Q') := rfl
        rw [hφs]
        simp only [F, f₁, f₂, add_sub_cancel_right]
        have hexp : Complex.exp (Complex.I * ((z + quadEnergy B r Q' - quadEnergy B r Q : ℝ) : ℂ)) =
            Complex.exp (Complex.I * (z : ℂ)) *
              Complex.exp (Complex.I * ((quadEnergy B r Q' - quadEnergy B r Q : ℝ) : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [hexp]; ring
      have hF_sym_int : Integrable (fun p => F (φ.symm p)) (volume.prod volume) := by
        have hmul := hΞ_e.mul_prod hf₂_int
        exact hmul.congr (Filter.Eventually.of_forall fun p => (hF_comp p).symm)
      have hF_int : Integrable F (volume.prod volume) := by
        have h := hmp_fwd.integrable_comp_of_integrable hF_sym_int
        exact h.congr (Filter.Eventually.of_forall fun p => by
          change F (φ.symm (φ p)) = F p; rw [φ.symm_apply_apply])
      have houter : (fun X : ℝ => (thickQuadTomogram B W Ξ X r : ℂ) *
            Complex.exp (Complex.I * ((X - quadEnergy B r Q : ℝ) : ℂ))) =
          fun X => ((1 / (2 * Real.pi) ^ N : ℝ) : ℂ) * ∫ Q', F (X, Q') := by
        ext X
        unfold thickQuadTomogram
        push_cast
        rw [← integral_complex_ofReal, mul_assoc, ← integral_mul_const]
        congr 2; ext Q'; simp [F]
      rw [houter, integral_const_mul, ← MeasureTheory.integral_prod F hF_int,
          ← hmp_sym.integral_comp' (g := F)]
      have heq_f : ∫ p : ℝ × EuclideanSpace ℝ (Fin (2 * N)), F (φ.symm p) ∂(volume.prod volume) =
          (∫ z : ℝ, f₁ z) * (∫ Q' : EuclideanSpace ℝ (Fin (2 * N)), f₂ Q') := by
        simp_rw [hF_comp]
        rw [MeasureTheory.integral_prod _ (hΞ_e.mul_prod hf₂_int)]
        simp_rw [integral_const_mul, integral_mul_const]
        rfl
      rw [heq_f]
      have hf1_eq : ∫ z : ℝ, f₁ z = windowFT Ξ (-1) := by
        unfold windowFT f₁
        congr 1; ext z; congr 2; push_cast; ring
      have hf2_eq : ∫ Q' : EuclideanSpace ℝ (Fin (2 * N)), f₂ Q' =
          Complex.exp (-(Complex.I * (((1 / 2 : ℝ) * dotProduct Q (B.mulVec Q) : ℝ) : ℂ))) *
            Complex.exp (Complex.I * (⟪Q, WithLp.toLp 2 (B.mulVec r)⟫ : ℂ)) *
            𝓕 g (WithLp.toLp 2 ((1 / (2 * Real.pi)) • B.mulVec r)) := by
        rw [Real.fourier_eq', ← integral_const_mul]
        congr 1; ext Q'
        simp only [f₂, g, smul_eq_mul]
        rw [hquad_diff B hB r Q Q']
        have hinner : ⟪Q', WithLp.toLp 2 ((1 / (2 * Real.pi)) • B.mulVec r)⟫ =
            (1 / (2 * Real.pi)) * ⟪Q', WithLp.toLp 2 (B.mulVec r)⟫ := by
          have hvec : WithLp.toLp 2 ((1 / (2 * Real.pi)) • B.mulVec r) =
              (1 / (2 * Real.pi)) • WithLp.toLp 2 (B.mulVec r) := rfl
          rw [hvec, real_inner_smul_right]
        rw [hinner]
        have hpi : -2 * Real.pi * ((1 / (2 * Real.pi)) * ⟪Q', WithLp.toLp 2 (B.mulVec r)⟫) =
            -⟪Q', WithLp.toLp 2 (B.mulVec r)⟫ := by
          field_simp [Real.pi_pos.ne']
        rw [hpi]
        have h1 : Complex.exp (-(Complex.I * (((1 / 2 : ℝ) * dotProduct Q (B.mulVec Q) : ℝ) : ℂ))) *
              (Complex.exp (Complex.I * (⟪Q, WithLp.toLp 2 (B.mulVec r)⟫ : ℂ)) *
                (Complex.exp (((-⟪Q', WithLp.toLp 2 (B.mulVec r)⟫ : ℝ) : ℂ) * Complex.I) *
                  Complex.exp (Complex.I * (((1 / 2 : ℝ) * dotProduct Q' (B.mulVec Q') : ℝ) : ℂ)))) =
            Complex.exp (Complex.I * ((((1 / 2 : ℝ) * dotProduct Q' (B.mulVec Q') -
              (1 / 2 : ℝ) * dotProduct Q (B.mulVec Q) +
              ⟪Q, WithLp.toLp 2 (B.mulVec r)⟫ - ⟪Q', WithLp.toLp 2 (B.mulVec r)⟫ : ℝ) : ℂ))) := by
          rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
          congr 1; push_cast; ring
        rw [← h1]; ring
      rw [hf1_eq, hf2_eq]
      push_cast; ring
    simp_rw [hinner_X, mul_assoc, integral_const_mul]
    -- Step B: Linear change of variables k = L r = (1 / (2π)) B r, then 2N-D Fourier inversion
    let eE : EuclideanSpace ℝ (Fin (2 * N)) ≃ₗ[ℝ] (Fin (2 * N) → ℝ) :=
      (EuclideanSpace.equiv (Fin (2 * N)) ℝ).toLinearEquiv
    let L : EuclideanSpace ℝ (Fin (2 * N)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * N)) :=
      ((1 / (2 * Real.pi)) : ℝ) • (eE.symm.toLinearMap.comp ((Matrix.toLin' B).comp eE.toLinearMap))
    have hL_apply : ∀ r : EuclideanSpace ℝ (Fin (2 * N)),
        L r = WithLp.toLp 2 ((1 / (2 * Real.pi)) • B.mulVec r) := fun r => by
      rfl
    have hL_det : LinearMap.det L = (1 / (2 * Real.pi)) ^ (2 * N) * B.det := by
      change LinearMap.det (((1 / (2 * Real.pi)) : ℝ) •
        (eE.symm.toLinearMap.comp ((Matrix.toLin' B).comp eE.toLinearMap))) = _
      rw [LinearMap.det_smul, finrank_euclideanSpace_fin]
      have hconj : LinearMap.det (eE.symm.toLinearMap.comp ((Matrix.toLin' B).comp eE.toLinearMap)) =
          LinearMap.det (Matrix.toLin' B) := by
        simpa [LinearMap.comp_assoc] using LinearMap.det_conj (Matrix.toLin' B) eE.symm
      rw [hconj, LinearMap.det_toLin']
    have hL_det_ne : LinearMap.det L ≠ 0 := by
      rw [hL_det]
      exact mul_ne_zero (pow_ne_zero _ (by positivity)) hBdet
    have hrew_r : (fun r : EuclideanSpace ℝ (Fin (2 * N)) =>
          Complex.exp (Complex.I * (⟪Q, WithLp.toLp 2 (B.mulVec r)⟫ : ℂ)) *
            𝓕 g (WithLp.toLp 2 ((1 / (2 * Real.pi)) • B.mulVec r))) =
        fun r => (fun k : EuclideanSpace ℝ (Fin (2 * N)) =>
          Complex.exp (((2 * Real.pi * ⟪k, Q⟫ : ℝ) : ℂ) * Complex.I) • 𝓕 g k) (L r) := by
      ext r
      rw [hL_apply]
      dsimp only
      rw [smul_eq_mul]
      congr 1
      have hinner : ⟪WithLp.toLp 2 ((1 / (2 * Real.pi)) • B.mulVec r), Q⟫ =
          (1 / (2 * Real.pi)) * ⟪Q, WithLp.toLp 2 (B.mulVec r)⟫ := by
        rw [real_inner_comm]
        have hvec : WithLp.toLp 2 ((1 / (2 * Real.pi)) • B.mulVec r) =
            (1 / (2 * Real.pi)) • WithLp.toLp 2 (B.mulVec r) := rfl
        rw [hvec, real_inner_smul_right]
      rw [hinner]
      have hpi : 2 * Real.pi * ((1 / (2 * Real.pi)) * ⟪Q, WithLp.toLp 2 (B.mulVec r)⟫) =
          ⟪Q, WithLp.toLp 2 (B.mulVec r)⟫ := by
        field_simp [Real.pi_pos.ne']
      rw [hpi]; congr 1; ring
    have hcov := hlin_cov L hL_det_ne (fun k : EuclideanSpace ℝ (Fin (2 * N)) =>
      Complex.exp (((2 * Real.pi * ⟪k, Q⟫ : ℝ) : ℂ) * Complex.I) • 𝓕 g k)
    rw [hrew_r, hcov]
    have hinv_eq : ∫ k : EuclideanSpace ℝ (Fin (2 * N)),
          Complex.exp (((2 * Real.pi * ⟪k, Q⟫ : ℝ) : ℂ) * Complex.I) • 𝓕 g k = g Q := by
      rw [← Real.fourierInv_eq']
      exact congrFun (hg_cont.fourierInv_fourier_eq hg_int hgft_int) Q
    rw [hinv_eq, Complex.real_smul]
    have habs_inv : |(LinearMap.det L)⁻¹| = (2 * Real.pi) ^ (2 * N) / |B.det| := by
      rw [hL_det, abs_inv, abs_mul, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi))]
      have hpow : (1 / (2 * Real.pi)) ^ (2 * N) = 1 / (2 * Real.pi) ^ (2 * N) := by
        rw [_root_.one_div_pow]
      rw [hpow, one_div_mul_eq_div, inv_div]
    rw [habs_inv]
    simp only [g]
    have h2pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 := by
      have : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      exact_mod_cast this
    have hpow_ne' : (2 * (Real.pi : ℂ)) ^ N ≠ 0 := pow_ne_zero N h2pi_ne
    have hdet_ne : ((|B.det| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr hBdet)
    have hcast_pow : (((2 * Real.pi) ^ N : ℝ) : ℂ) = (2 * (Real.pi : ℂ)) ^ N := by push_cast; rfl
    have hcast_pow2 : (((2 * Real.pi) ^ (2 * N) / |B.det| : ℝ) : ℂ) =
        ((2 * (Real.pi : ℂ)) ^ N * (2 * (Real.pi : ℂ)) ^ N) / ((|B.det| : ℝ) : ℂ) := by
      push_cast; rw [← pow_add, ← two_mul]
    rw [hcast_pow, hcast_pow2]
    have hexp_cancel :
        Complex.exp (-(Complex.I * (((1 / 2 : ℝ) * dotProduct Q (B.mulVec Q) : ℝ) : ℂ))) *
          Complex.exp (Complex.I * (((1 / 2 : ℝ) * dotProduct Q (B.mulVec Q) : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    have hscalar : (((|B.det| : ℝ) : ℂ) / ((2 * (Real.pi : ℂ)) ^ N * windowFT Ξ (-1))) *
        ((windowFT Ξ (-1) / (2 * (Real.pi : ℂ)) ^ N) *
          (((2 * (Real.pi : ℂ)) ^ N * (2 * (Real.pi : ℂ)) ^ N) / ((|B.det| : ℝ) : ℂ))) = 1 := by
      field_simp [hpow_ne', hΞne, hdet_ne]
    calc (((|B.det| : ℝ) : ℂ) / ((2 * (Real.pi : ℂ)) ^ N * windowFT Ξ (-1))) *
            (windowFT Ξ (-1) / (2 * (Real.pi : ℂ)) ^ N *
              (Complex.exp (-(Complex.I * (((1 / 2 : ℝ) * dotProduct Q (B.mulVec Q) : ℝ) : ℂ))) *
                (((2 * (Real.pi : ℂ)) ^ N * (2 * (Real.pi : ℂ)) ^ N) / ((|B.det| : ℝ) : ℂ) *
                  ((W Q : ℂ) * Complex.exp (Complex.I * (((1 / 2 : ℝ) * dotProduct Q (B.mulVec Q) : ℝ) : ℂ))))))
        = (((( |B.det| : ℝ) : ℂ) / ((2 * (Real.pi : ℂ)) ^ N * windowFT Ξ (-1))) *
            ((windowFT Ξ (-1) / (2 * (Real.pi : ℂ)) ^ N) *
              (((2 * (Real.pi : ℂ)) ^ N * (2 * (Real.pi : ℂ)) ^ N) / ((|B.det| : ℝ) : ℂ)))) *
          (Complex.exp (-(Complex.I * (((1 / 2 : ℝ) * dotProduct Q (B.mulVec Q) : ℝ) : ℂ))) *
            Complex.exp (Complex.I * (((1 / 2 : ℝ) * dotProduct Q (B.mulVec Q) : ℝ) : ℂ))) *
          (W Q : ℂ) := by ring
      _ = 1 * 1 * (W Q : ℂ) := by rw [hscalar, hexp_cancel]
      _ = (W Q : ℂ) := by ring
  · -- Part 2: Exact 1D Gaussian prefactor = exp(σ²/2) / (2π) (Eq. 77)
    intro σ hσ
    rw [Matrix.det_one, abs_one, pow_one, (gaussian_window_and_coherent_tomogram_eq60_66.1 σ hσ).2.2.2.1]
    push_cast
    rw [div_mul_eq_div_div, div_eq_mul_inv (1 / _), ← Complex.exp_neg, neg_neg]
    ring
  · -- Part 3: Thick symplectic inversion (Eq. 59)
    intro Ξ hΞ hΞne W hWcont hWint hWft_int x
    have hΞ_e : Integrable (fun z : ℝ => (Ξ z : ℂ) * Complex.exp (Complex.I * (z : ℂ))) volume := by
      refine hΞ.norm.mono' ?_ (Filter.Eventually.of_forall fun z => ?_)
      · exact (Complex.continuous_ofReal.comp_aestronglyMeasurable hΞ.aestronglyMeasurable).mul (by fun_prop)
      · rw [norm_mul, Complex.norm_real, Complex.norm_exp_I_mul_ofReal, mul_one]
    have hWc_int : Integrable (fun y : EuclideanSpace ℝ (Fin 2) => (W y : ℂ)) volume :=
      hWint.ofReal
    have hinner_X : ∀ k : EuclideanSpace ℝ (Fin 2),
        ∫ X : ℝ, (((1 / (2 * Real.pi)) * ∫ y : EuclideanSpace ℝ (Fin 2), W y * Ξ (X - ⟪y, k⟫) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (X : ℂ)) =
          (windowFT Ξ (-1) / ((2 * Real.pi : ℝ) : ℂ)) *
            𝓕 (fun y : EuclideanSpace ℝ (Fin 2) => (W y : ℂ)) ((-(1 / (2 * Real.pi))) • k) := by
      intro k
      have hψ_cont : Continuous (fun y : EuclideanSpace ℝ (Fin 2) => ⟪y, k⟫) :=
        continuous_id.inner continuous_const
      let φ : ℝ × EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × EuclideanSpace ℝ (Fin 2) :=
        { toFun := fun p => (p.1 - ⟪p.2, k⟫, p.2)
          invFun := fun p => (p.1 + ⟪p.2, k⟫, p.2)
          left_inv := fun ⟨a, y⟩ => by simp
          right_inv := fun ⟨a, y⟩ => by simp
          measurable_toFun := (measurable_fst.sub (hψ_cont.measurable.comp measurable_snd)).prodMk measurable_snd
          measurable_invFun := (measurable_fst.add (hψ_cont.measurable.comp measurable_snd)).prodMk measurable_snd }
      have hmp_fwd : MeasurePreserving φ (volume.prod volume) (volume.prod volume) :=
        hshear_mp (E := EuclideanSpace ℝ (Fin 2)) volume (fun y => ⟪y, k⟫) hψ_cont.measurable
      have hmp_sym : MeasurePreserving φ.symm (volume.prod volume) (volume.prod volume) := by
        have := hshear_mp (E := EuclideanSpace ℝ (Fin 2)) volume (fun y => -⟪y, k⟫) hψ_cont.neg.measurable
        simpa [φ, sub_neg_eq_add] using this
      let F : ℝ × EuclideanSpace ℝ (Fin 2) → ℂ := fun p =>
        (W p.2 : ℂ) * (Ξ (p.1 - ⟪p.2, k⟫) : ℂ) * Complex.exp (Complex.I * (p.1 : ℂ))
      let f₁ : ℝ → ℂ := fun z => (Ξ z : ℂ) * Complex.exp (Complex.I * (z : ℂ))
      let f₂ : EuclideanSpace ℝ (Fin 2) → ℂ := fun y =>
        (W y : ℂ) * Complex.exp (Complex.I * (⟪y, k⟫ : ℂ))
      have hf₂_int : Integrable f₂ volume := by
        refine hWint.norm.mono' ?_ (Filter.Eventually.of_forall fun y => ?_)
        · exact ((Complex.continuous_ofReal.comp hWcont).mul (Complex.continuous_exp.comp
            (continuous_const.mul (Complex.continuous_ofReal.comp hψ_cont)))).aestronglyMeasurable
        · rw [norm_mul, Complex.norm_real, Complex.norm_exp_I_mul_ofReal, mul_one]
      have hF_comp : ∀ p : ℝ × EuclideanSpace ℝ (Fin 2), F (φ.symm p) = f₁ p.1 * f₂ p.2 := by
        intro ⟨z, y⟩
        have hφs : φ.symm (z, y) = (z + ⟪y, k⟫, y) := rfl
        rw [hφs]
        simp only [F, f₁, f₂, add_sub_cancel_right]
        have hexp : Complex.exp (Complex.I * ((z + ⟪y, k⟫ : ℝ) : ℂ)) =
            Complex.exp (Complex.I * (z : ℂ)) * Complex.exp (Complex.I * (⟪y, k⟫ : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [hexp]; ring
      have hF_sym_int : Integrable (fun p => F (φ.symm p)) (volume.prod volume) :=
        (hΞ_e.mul_prod hf₂_int).congr (Filter.Eventually.of_forall fun p => (hF_comp p).symm)
      have hF_int : Integrable F (volume.prod volume) :=
        (hmp_fwd.integrable_comp_of_integrable hF_sym_int).congr (Filter.Eventually.of_forall fun p => by
          change F (φ.symm (φ p)) = F p; rw [φ.symm_apply_apply])
      have houter : (fun X : ℝ =>
            (((1 / (2 * Real.pi)) * ∫ y : EuclideanSpace ℝ (Fin 2), W y * Ξ (X - ⟪y, k⟫) : ℝ) : ℂ) *
              Complex.exp (Complex.I * (X : ℂ))) =
          fun X => ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ y, F (X, y) := by
        ext X; push_cast; rw [← integral_complex_ofReal, mul_assoc, ← integral_mul_const]
        congr 2; ext y; simp [F]
      rw [houter, integral_const_mul, ← MeasureTheory.integral_prod F hF_int,
          ← hmp_sym.integral_comp' (g := F)]
      have heq_f : ∫ p : ℝ × EuclideanSpace ℝ (Fin 2), F (φ.symm p) ∂(volume.prod volume) =
          (∫ z : ℝ, f₁ z) * (∫ y : EuclideanSpace ℝ (Fin 2), f₂ y) := by
        simp_rw [hF_comp]
        rw [MeasureTheory.integral_prod _ (hΞ_e.mul_prod hf₂_int)]
        simp_rw [integral_const_mul, integral_mul_const]
        rfl
      rw [heq_f]
      have hf1_eq : ∫ z : ℝ, f₁ z = windowFT Ξ (-1) := by
        unfold windowFT f₁; congr 1; ext z; congr 2; push_cast; ring
      have hf2_eq : ∫ y : EuclideanSpace ℝ (Fin 2), f₂ y =
          𝓕 (fun y : EuclideanSpace ℝ (Fin 2) => (W y : ℂ)) ((-(1 / (2 * Real.pi))) • k) := by
        rw [Real.fourier_eq']
        congr 1; ext y
        simp only [f₂, smul_eq_mul, real_inner_smul_right]
        have hpi : -2 * Real.pi * (-(1 / (2 * Real.pi)) * ⟪y, k⟫) = ⟪y, k⟫ := by
          field_simp [Real.pi_pos.ne']
        rw [hpi, mul_comm]; congr 2; ring
      rw [hf1_eq, hf2_eq]; push_cast; ring
    simp_rw [hinner_X, mul_assoc, integral_const_mul]
    let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (-(1 / (2 * Real.pi)) : ℝ) • LinearMap.id
    have hL_det : LinearMap.det L = (-(1 / (2 * Real.pi))) ^ 2 := by
      change LinearMap.det ((-(1 / (2 * Real.pi)) : ℝ) •
        (LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))) = _
      rw [LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace_fin, mul_one]
    have hL_det_ne : LinearMap.det L ≠ 0 := by
      rw [hL_det]; exact pow_ne_zero 2 (neg_ne_zero.mpr (by positivity))
    have hrew_k : (fun k : EuclideanSpace ℝ (Fin 2) =>
          𝓕 (fun y : EuclideanSpace ℝ (Fin 2) => (W y : ℂ)) ((-(1 / (2 * Real.pi))) • k) *
            Complex.exp (-(Complex.I * (⟪x, k⟫ : ℂ)))) =
        fun k => (fun w : EuclideanSpace ℝ (Fin 2) =>
          Complex.exp (((2 * Real.pi * ⟪w, x⟫ : ℝ) : ℂ) * Complex.I) •
            𝓕 (fun y : EuclideanSpace ℝ (Fin 2) => (W y : ℂ)) w) (L k) := by
      ext k
      simp only [L, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, mul_comm]
      congr 1
      rw [real_inner_smul_left, real_inner_comm k x]
      rw [show Real.pi * 2 * (-(1 / (Real.pi * 2)) * ⟪k, x⟫) = -⟪k, x⟫ by
        field_simp [Real.pi_pos.ne']]
      congr 1; push_cast; ring
    have hcov := hlin_cov L hL_det_ne (fun w : EuclideanSpace ℝ (Fin 2) =>
      Complex.exp (((2 * Real.pi * ⟪w, x⟫ : ℝ) : ℂ) * Complex.I) •
        𝓕 (fun y : EuclideanSpace ℝ (Fin 2) => (W y : ℂ)) w)
    rw [hrew_k, hcov]
    have hinv_eq : ∫ w : EuclideanSpace ℝ (Fin 2),
          Complex.exp (((2 * Real.pi * ⟪w, x⟫ : ℝ) : ℂ) * Complex.I) •
            𝓕 (fun y : EuclideanSpace ℝ (Fin 2) => (W y : ℂ)) w = (W x : ℂ) := by
      rw [← Real.fourierInv_eq']
      exact congrFun ((Complex.continuous_ofReal.comp hWcont).fourierInv_fourier_eq hWc_int hWft_int) x
    rw [hinv_eq, Complex.real_smul, hL_det]
    have habs : |((-(1 / (2 * Real.pi))) ^ 2)⁻¹| = (2 * Real.pi) ^ 2 := by
      rw [neg_sq, _root_.one_div_pow, one_div, inv_inv, abs_of_pos (by positivity)]
    rw [habs]
    have h2pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 := by
      have : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      exact_mod_cast this
    push_cast
    field_simp [h2pi_ne, hΞne]

/-! ### Part 6: Thick Radon Transform vs Thick Symplectic Tomography (Sec. VII, Eqs. 78–81) -/

/-- Box / step window function `Ξ_box(z) = (1/2) 1_{[-1, 1]}(z)` (Sec. VI & VII). -/
public noncomputable def boxWindow (z : ℝ) : ℝ :=
  if |z| ≤ 1 then (1 / 2 : ℝ) else 0

/-- **Sec. VII (Eqs. 5, 78–81 — Thick Radon vs Thick Symplectic Separation)**:
1. **Failure of degree `-1` scaling Eq. (5) for thick Gaussian tomograms (`σ > 0`)**:
   for `r > 0, r ≠ 1`, the vacuum thick symplectic tomogram `W_σ(0, r cos φ, r sin φ)` strictly
   differs from `(1 / r) W_σ(0, cos φ, sin φ)` (because `r² + 2σ² ≠ r² (1 + 2σ²)`);
2. **Convolution product theorem (Eq. 80)**:
   for any integrable `Ξ` and `R_ρ`, the convolution `R_Ξ(X) = ∫ Ξ(X - Y) R_ρ(Y) dY` satisfies
   `∫ dX (R_Ξ X : ℂ) e^{-i k X} = windowFT Ξ k * ∫ dY (R_ρ Y : ℂ) e^{-i k Y}` for ALL `k : ℝ`;
3. **Exact invertibility separation for the step/box window `boxWindow`**:
   - `windowFT boxWindow k = (Real.sin k / k : ℂ)` for every `k ≠ 0`, and `1` at `k = 0`;
   - At `k = -1`: `windowFT boxWindow (-1) = (Real.sin 1 : ℂ) ≠ 0`, so **thick symplectic
     tomography IS invertible** (requires only `Ξ̃(-1) ≠ 0`);
   - At `k = π`: `windowFT boxWindow π = 0`, so **thick Radon deconvolution Eq. (80)–(81) fails**
     because the convolution annihilates the Fourier mode `k = π` for every `R_ρ`. -/
public theorem thick_radon_vs_symplectic_separation_sec7 :
    (∀ σ r φ : ℝ, 0 < σ → 0 < r → r ≠ 1 →
      thickSymplecticTomogram (coherentWigner 0 0) (gaussWindow σ) 0 (r * Real.cos φ) (r * Real.sin φ) ≠
      (1 / r) * thickSymplecticTomogram (coherentWigner 0 0) (gaussWindow σ) 0 (Real.cos φ) (Real.sin φ)) ∧
    (∀ (Ξ R : ℝ → ℝ), Integrable Ξ volume → Integrable R volume → ∀ k : ℝ,
      ∫ X : ℝ, ((∫ Y : ℝ, Ξ (X - Y) * R Y : ℝ) : ℂ) * Complex.exp (-(Complex.I * (k : ℂ) * (X : ℂ))) =
        windowFT Ξ k * ∫ Y : ℝ, (R Y : ℂ) * Complex.exp (-(Complex.I * (k : ℂ) * (Y : ℂ)))) ∧
    (Integrable boxWindow volume ∧
     (∀ k : ℝ, k ≠ 0 → windowFT boxWindow k = ((Real.sin k / k : ℝ) : ℂ)) ∧
     windowFT boxWindow (-1) ≠ 0 ∧
     windowFT boxWindow Real.pi = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro σ r φ hσ hr hr1
    rw [gaussian_window_and_coherent_tomogram_eq60_66.2.2.2.1 σ 0 (r * Real.cos φ) (r * Real.sin φ) hσ,
        gaussian_window_and_coherent_tomogram_eq60_66.2.2.2.1 σ 0 (Real.cos φ) (Real.sin φ) hσ]
    have htrig1 : (r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2 = r ^ 2 := by
      have := Real.cos_sq_add_sin_sq φ; nlinarith
    have htrig2 : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
    simp only [zero_pow two_ne_zero, zero_div, neg_zero, Real.exp_zero, mul_one, htrig1, htrig2]
    intro heq
    have hpos1 : 0 < Real.pi * (r ^ 2 + 2 * σ ^ 2) := by positivity
    have hpos2 : 0 < Real.pi * (1 + 2 * σ ^ 2) := by positivity
    have hsq := congrArg (fun x => x ^ 2) heq
    rw [div_pow, one_pow, Real.sq_sqrt hpos1.le, mul_pow, div_pow, div_pow, one_pow,
        Real.sq_sqrt hpos2.le] at hsq
    field_simp [hpos1.ne', hpos2.ne', hr.ne'] at hsq
    have hdiff : 2 * σ ^ 2 * ((r - 1) * (r + 1)) = 0 := by linarith
    have hσ2 : (2 * σ ^ 2 : ℝ) ≠ 0 := by positivity
    have hr2 : (r - 1) * (r + 1) = 0 := (mul_eq_zero.mp hdiff).resolve_left hσ2
    rcases mul_eq_zero.mp hr2 with h | h
    · exact hr1 (sub_eq_zero.mp h)
    · linarith
  · intro Ξ R hΞ hR k
    -- Fubini on (X, Y) ↦ Ξ(X - Y) R(Y) e^{-i k X} via shear MeasurePreserving
    let φ : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
      { toFun := fun p => (p.1 - p.2, p.2)
        invFun := fun p => (p.1 + p.2, p.2)
        left_inv := fun ⟨x, y⟩ => by simp
        right_inv := fun ⟨x, y⟩ => by simp
        measurable_toFun := (measurable_fst.sub measurable_snd).prodMk measurable_snd
        measurable_invFun := (measurable_fst.add measurable_snd).prodMk measurable_snd }
    have hmp_fwd : MeasurePreserving φ (volume.prod volume) (volume.prod volume) := by
      refine ⟨φ.measurable, ?_⟩
      ext s hs
      rw [Measure.map_apply φ.measurable hs, Measure.prod_apply_symm (φ.measurable hs),
          Measure.prod_apply_symm hs]
      refine lintegral_congr fun y => ?_
      have ht : MeasurableSet ((fun x : ℝ => (x, y)) ⁻¹' s) :=
        hs.preimage (measurable_id.prodMk measurable_const)
      have hpre : (fun x : ℝ => (x, y)) ⁻¹' (φ ⁻¹' s) =
          (fun x : ℝ => x - y) ⁻¹' ((fun x : ℝ => (x, y)) ⁻¹' s) := rfl
      rw [hpre, ← Measure.map_apply (measurable_sub_const y) ht,
          (MeasureTheory.measurePreserving_sub_right volume y).map_eq]
    have hmp_sym : MeasurePreserving φ.symm (volume.prod volume) (volume.prod volume) := by
      refine ⟨φ.symm.measurable, ?_⟩
      ext s hs
      rw [Measure.map_apply φ.symm.measurable hs, Measure.prod_apply_symm (φ.symm.measurable hs),
          Measure.prod_apply_symm hs]
      refine lintegral_congr fun y => ?_
      have ht : MeasurableSet ((fun x : ℝ => (x, y)) ⁻¹' s) :=
        hs.preimage (measurable_id.prodMk measurable_const)
      have hpre : (fun x : ℝ => (x, y)) ⁻¹' (φ.symm ⁻¹' s) =
          (fun x : ℝ => x + y) ⁻¹' ((fun x : ℝ => (x, y)) ⁻¹' s) := rfl
      rw [hpre, ← Measure.map_apply (measurable_add_const y) ht,
          (MeasureTheory.measurePreserving_add_right volume y).map_eq]
    let f₁ : ℝ → ℂ := fun z => (Ξ z : ℂ) * Complex.exp (-(Complex.I * (k : ℂ) * (z : ℂ)))
    let f₂ : ℝ → ℂ := fun y => (R y : ℂ) * Complex.exp (-(Complex.I * (k : ℂ) * (y : ℂ)))
    have hf1_int : Integrable f₁ volume := by
      refine hΞ.norm.mono' ((Complex.continuous_ofReal.comp_aestronglyMeasurable hΞ.aestronglyMeasurable).mul (by fun_prop))
        (Filter.Eventually.of_forall fun z => ?_)
      have hrew : -(Complex.I * (k : ℂ) * (z : ℂ)) = Complex.I * ((-(k * z) : ℝ) : ℂ) := by
        push_cast; ring
      rw [norm_mul, Complex.norm_real, hrew, Complex.norm_exp_I_mul_ofReal, mul_one]
    have hf2_int : Integrable f₂ volume := by
      refine hR.norm.mono' ((Complex.continuous_ofReal.comp_aestronglyMeasurable hR.aestronglyMeasurable).mul (by fun_prop))
        (Filter.Eventually.of_forall fun y => ?_)
      have hrew : -(Complex.I * (k : ℂ) * (y : ℂ)) = Complex.I * ((-(k * y) : ℝ) : ℂ) := by
        push_cast; ring
      rw [norm_mul, Complex.norm_real, hrew, Complex.norm_exp_I_mul_ofReal, mul_one]
    let F : ℝ × ℝ → ℂ := fun p =>
      (Ξ (p.1 - p.2) : ℂ) * (R p.2 : ℂ) * Complex.exp (-(Complex.I * (k : ℂ) * (p.1 : ℂ)))
    have hF_comp : ∀ p : ℝ × ℝ, F (φ.symm p) = f₁ p.1 * f₂ p.2 := by
      intro ⟨z, y⟩
      have hφs : φ.symm (z, y) = (z + y, y) := rfl
      rw [hφs]
      simp only [F, f₁, f₂, add_sub_cancel_right]
      have hexp : Complex.exp (-(Complex.I * (k : ℂ) * ((z + y : ℝ) : ℂ))) =
          Complex.exp (-(Complex.I * (k : ℂ) * (z : ℂ))) *
            Complex.exp (-(Complex.I * (k : ℂ) * (y : ℂ))) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hexp]; ring
    have hF_sym_int : Integrable (fun p => F (φ.symm p)) (volume.prod volume) :=
      (hf1_int.mul_prod hf2_int).congr (Filter.Eventually.of_forall fun p => (hF_comp p).symm)
    have hF_int : Integrable F (volume.prod volume) :=
      (hmp_fwd.integrable_comp_of_integrable hF_sym_int).congr (Filter.Eventually.of_forall fun p => by
        change F (φ.symm (φ p)) = F p; rw [φ.symm_apply_apply])
    have houter : (fun X : ℝ => ((∫ Y : ℝ, Ξ (X - Y) * R Y : ℝ) : ℂ) *
          Complex.exp (-(Complex.I * (k : ℂ) * (X : ℂ)))) =
        fun X => ∫ Y : ℝ, F (X, Y) := by
      ext X
      rw [← integral_complex_ofReal, ← integral_mul_const]
      congr 1; ext Y; simp [F]
    rw [houter, ← MeasureTheory.integral_prod F hF_int, ← hmp_sym.integral_comp' (g := F)]
    simp_rw [hF_comp]
    rw [MeasureTheory.integral_prod _ (hf1_int.mul_prod hf2_int)]
    simp_rw [integral_const_mul, integral_mul_const]
    rfl
  · -- Box window integrability & Fourier transform
    have hbox_int : Integrable boxWindow volume := by
      have heq : boxWindow = Set.indicator (Set.Icc (-1 : ℝ) 1) (fun _ => (1 / 2 : ℝ)) := by
        ext z; simp [boxWindow, Set.indicator, abs_le]
      rw [heq]
      exact (continuousOn_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
    have hbox_ft : ∀ k : ℝ, k ≠ 0 → windowFT boxWindow k = ((Real.sin k / k : ℝ) : ℂ) := by
      intro k hk
      unfold windowFT
      have heq : (fun z : ℝ => (boxWindow z : ℂ) * Complex.exp (-(Complex.I * (k : ℂ) * (z : ℂ)))) =
          Set.indicator (Set.Icc (-1 : ℝ) 1)
            (fun z => ((1 / 2 : ℝ) : ℂ) * Complex.exp (-(Complex.I * (k : ℂ) * (z : ℂ)))) := by
        ext z; simp only [boxWindow, Set.indicator, Set.mem_Icc, abs_le]
        split_ifs <;> simp
      rw [heq, integral_indicator measurableSet_Icc,
          MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      -- FTC with antiderivative F(z) = (1/2) * (i / k) * exp(-i k z)
      have hderiv : ∀ z ∈ Set.uIcc (-1 : ℝ) 1,
          HasDerivAt (fun x : ℝ => ((1 / 2 : ℝ) : ℂ) * (Complex.I / (k : ℂ)) *
              Complex.exp (-(Complex.I * (k : ℂ) * (x : ℂ))))
            (((1 / 2 : ℝ) : ℂ) * Complex.exp (-(Complex.I * (k : ℂ) * (z : ℂ)))) z := by
        intro z _
        have h1 : HasDerivAt (fun x : ℝ => -(Complex.I * (k : ℂ) * (x : ℂ))) (-(Complex.I * (k : ℂ))) z := by
          have := ((Complex.ofRealCLM.hasDerivAt (x := z)).const_mul (-(Complex.I * (k : ℂ))))
          simpa [mul_assoc, neg_mul] using this
        have h2 := (Complex.hasDerivAt_exp _).comp z h1
        have h3 := h2.const_mul (((1 / 2 : ℝ) : ℂ) * (Complex.I / (k : ℂ)))
        have hd : ((1 / 2 : ℝ) : ℂ) * (Complex.I / (k : ℂ)) *
              (Complex.exp (-(Complex.I * (k : ℂ) * (z : ℂ))) * -(Complex.I * (k : ℂ))) =
            ((1 / 2 : ℝ) : ℂ) * Complex.exp (-(Complex.I * (k : ℂ) * (z : ℂ))) := by
          have hkc : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
          have hi2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
          push_cast
          calc (1 / 2 : ℂ) * (Complex.I / (k : ℂ)) *
                  (Complex.exp (-(Complex.I * (k : ℂ) * (z : ℂ))) * -(Complex.I * (k : ℂ)))
              = -((1 / 2 : ℂ) * (Complex.I * Complex.I) * Complex.exp (-(Complex.I * (k : ℂ) * (z : ℂ)))) := by
                  field_simp [hkc]
            _ = (1 / 2 : ℂ) * Complex.exp (-(Complex.I * (k : ℂ) * (z : ℂ))) := by rw [hi2]; ring
        rw [hd] at h3
        exact h3
      have hint : IntervalIntegrable
          (fun z : ℝ => ((1 / 2 : ℝ) : ℂ) * Complex.exp (-(Complex.I * (k : ℂ) * (z : ℂ))))
          volume (-1) 1 :=
        (by fun_prop : Continuous fun z : ℝ =>
          ((1 / 2 : ℝ) : ℂ) * Complex.exp (-(Complex.I * (k : ℂ) * (z : ℂ)))).intervalIntegrable (-1) 1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
      push_cast
      rw [Complex.sin]
      have hkc : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
      have h1 : -(Complex.I * (k : ℂ) * 1) = -(k : ℂ) * Complex.I := by ring
      have h2 : -(Complex.I * (k : ℂ) * -1) = (k : ℂ) * Complex.I := by ring
      rw [h1, h2]
      field_simp [hkc, Complex.I_ne_zero]
    refine ⟨hbox_int, hbox_ft, ?_, ?_⟩
    · rw [hbox_ft (-1) (by norm_num)]
      have hsin1 : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
      rw [Real.sin_neg, div_neg, div_one, neg_neg]
      exact Complex.ofReal_ne_zero.mpr hsin1.ne'
    · rw [hbox_ft Real.pi Real.pi_pos.ne', Real.sin_pi, zero_div, Complex.ofReal_zero]

/-! ### Part 7: Confirmed Errata `e001`–`e002` -/

/-- **Confirmed Erratum `e001` (Sec. VI, Eqs. 70, 72, 73, p. 6)**:
Eqs. (70) and (72) print the denominator `(2π)^{N+1} Ξ̃(-1)` in place of `(2π)^N Ξ̃(-1)`, and
the final line of Eq. (73) writes `(1 / Ξ̃(-1)) W(q, p) ∫ (dZ / (2π)) Ξ(Z) e^{iZ} = W(q, p)`,
ignoring the factor `1 / (2π)` in `∫ (dZ / (2π)) Ξ(Z) e^{iZ} = Ξ̃(-1) / (2π)`.
Consequently:
1. The printed Eq. (72) prefactor equals `1 / (2π)` times the true prefactor `|det B| / ((2π)^N Ξ̃(-1))`
   (which matches Eq. 28 and the explicit `N = 1` example Eq. 77 on p. 7);
2. The last line of Eq. (73) evaluates to `W / (2π) ≠ W` whenever `W ≠ 0`. -/
public theorem erratum_e001_eq70_72_73_extra_2pi :
    (∀ (N : ℕ) (detB : ℝ) (XiHat : ℂ),
      (( |detB| : ℝ) : ℂ) / (((2 * Real.pi) ^ (N + 1) : ℝ) * XiHat) =
      (1 / ((2 * Real.pi : ℝ) : ℂ)) *
        ((( |detB| : ℝ) : ℂ) / (((2 * Real.pi) ^ N : ℝ) * XiHat))) ∧
    (∀ (Ξ : ℝ → ℝ) (W0 : ℂ), windowFT Ξ (-1) ≠ 0 → W0 ≠ 0 →
      (1 / windowFT Ξ (-1)) * W0 *
        ∫ Z : ℝ, (((1 / (2 * Real.pi) : ℝ) : ℂ) * (Ξ Z : ℂ) * Complex.exp (Complex.I * (Z : ℂ))) =
      W0 / ((2 * Real.pi : ℝ) : ℂ) ∧
      W0 / ((2 * Real.pi : ℝ) : ℂ) ≠ W0) := by
  refine ⟨?_, ?_⟩
  · intro N detB XiHat
    rw [pow_succ]
    push_cast
    ring
  · intro Ξ W0 hXi hW0
    have hrew : (fun Z : ℝ => ((1 / (2 * Real.pi) : ℝ) : ℂ) * (Ξ Z : ℂ) * Complex.exp (Complex.I * (Z : ℂ))) =
        fun Z => ((1 / (2 * Real.pi) : ℝ) : ℂ) *
          ((Ξ Z : ℂ) * Complex.exp (-(Complex.I * ((-1 : ℝ) : ℂ) * (Z : ℂ)))) := by
      ext Z; rw [mul_assoc]; congr 2; push_cast; congr 1; ring
    rw [hrew, integral_const_mul]
    have hft : ∫ Z : ℝ, (Ξ Z : ℂ) * Complex.exp (-(Complex.I * ((-1 : ℝ) : ℂ) * (Z : ℂ))) =
        windowFT Ξ (-1) := rfl
    rw [hft]
    have hval : (1 / windowFT Ξ (-1)) * W0 * (((1 / (2 * Real.pi) : ℝ) : ℂ) * windowFT Ξ (-1)) =
        W0 / ((2 * Real.pi : ℝ) : ℂ) := by
      push_cast; field_simp [hXi]
    refine ⟨hval, ?_⟩
    intro heq
    have h2pi_ne : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have hmul : W0 = W0 * ((2 * Real.pi : ℝ) : ℂ) := (div_eq_iff h2pi_ne).mp heq
    have h1 : ((2 * Real.pi : ℝ) : ℂ) = 1 := by
      have : W0 * (((2 * Real.pi : ℝ) : ℂ) - 1) = 0 := by linear_combination -hmul
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hW0)
    have hreal : 2 * Real.pi = 1 := by exact_mod_cast h1
    linarith [Real.pi_gt_three]

/-- **Confirmed Erratum `e002` (Sec. IV, Eq. 36, p. 4)**:
Eq. (36) prints `f_A ⋆ f_B(x) = ∫ f_A(x₁) f_A(x₂) K(x₁, x₂, x) dx₁ dx₂` with `f_A(x₂)` instead
of `f_B(x₂)`. For any dual pair `(D, U)`, the printed formula evaluates to `f_{A²}(x)` rather than
`f_{AB}(x)`, which disagrees with Eq. (34) (`f_A ⋆ f_B = f_{AB}`) whenever `A² ≠ A B` (witnessed
explicitly on `2 × 2` matrices with `A = I₂`, `B = diag(1, 0)`). -/
public theorem erratum_e002_eq36_fA_fA :
    (∀ {Op M : Type*} [Ring Op] [Algebra ℂ Op] [Fintype M] [DecidableEq M]
      (tr : Op →ₗ[ℂ] ℂ) (D U : M → Op), IsDualPair tr D U →
      ∀ A B : Op,
        starProduct tr D U (tomoSymbol tr U A) (tomoSymbol tr U A) = tomoSymbol tr U (A * A) ∧
        (Biorthogonal tr D U → A * A ≠ A * B →
          starProduct tr D U (tomoSymbol tr U A) (tomoSymbol tr U A) ≠
          starProduct tr D U (tomoSymbol tr U A) (tomoSymbol tr U B))) ∧
    (∃ (D U : Fin 2 × Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (A B : Matrix (Fin 2) (Fin 2) ℂ),
      IsDualPair (matrixTrace (Fin 2)) D U ∧
      Biorthogonal (matrixTrace (Fin 2)) D U ∧
      starProduct (matrixTrace (Fin 2)) D U
        (tomoSymbol (matrixTrace (Fin 2)) U A) (tomoSymbol (matrixTrace (Fin 2)) U A) ≠
      starProduct (matrixTrace (Fin 2)) D U
        (tomoSymbol (matrixTrace (Fin 2)) U A) (tomoSymbol (matrixTrace (Fin 2)) U B)) := by
  refine ⟨?_, ?_⟩
  · intro Op M _ _ _ _ tr D U hdual A B
    have hhom := (starProduct_algebra_eq34_36 tr D U hdual).1
    refine ⟨hhom A A, fun _ hne heq => hne ?_⟩
    rw [hhom A A, hhom A B] at heq
    exact (informationalComplete_iff_injective tr U).mp
      (informationalComplete_of_isDualPair tr D U hdual) heq
  · let E : Fin 2 × Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun ⟨i, j⟩ => Matrix.single i j 1
    let Et : Fin 2 × Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun ⟨i, j⟩ => Matrix.single j i 1
    have hbio : Biorthogonal (matrixTrace (Fin 2)) E Et := by
      intro ⟨i1, j1⟩ ⟨i2, j2⟩
      simp [matrixTrace, E, Et, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single]
      fin_cases i1 <;> fin_cases j1 <;> fin_cases i2 <;> fin_cases j2 <;> simp
    have hic : InformationalComplete (matrixTrace (Fin 2)) Et := by
      intro A hA
      ext i j
      have hij := hA (i, j)
      simp only [matrixTrace, Et, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single,
        Fin.sum_univ_two, LinearMap.coe_mk, AddHom.coe_mk] at hij
      fin_cases i <;> fin_cases j <;> simp_all
    have hdual := matrix_reconstruction_of_biorthogonal E Et hbio hic
    let A : Matrix (Fin 2) (Fin 2) ℂ := 1
    let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 0 1
    have hne : A * A ≠ A * B := by
      intro h
      have h11 := congrFun (congrFun h 1) 1
      simp [A, B, Matrix.single] at h11
    refine ⟨E, Et, A, B, hdual, hbio, ?_⟩
    have hhom := (starProduct_algebra_eq34_36 (matrixTrace (Fin 2)) E Et hdual).1
    intro heq
    rw [hhom A A, hhom A B] at heq
    exact hne ((informationalComplete_iff_injective (matrixTrace (Fin 2)) Et).mp hic heq)

end QatlibQuantumMeasurement.Papers.GenTomoMap12
