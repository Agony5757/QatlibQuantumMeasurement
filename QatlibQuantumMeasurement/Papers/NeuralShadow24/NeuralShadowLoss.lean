module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Neural–Shadow Quantum State Tomography: Infidelity Loss, Noise-Invariant Gradients & GHZ Phase Blindness

Formalization of the analytical results of
*Neural–Shadow Quantum State Tomography* by Victor Wei, W. A. Coish, Pooya Ronagh, and
Christine A. Muschik (arXiv:2305.01078v2, 16 Jun 2024):

* **Sec. II.C (Eqs. 5–9, p. 4)**: Global depolarizing channel `D_{n,f}(ρ) = f ρ + (1 - f) I / d`,
  exact inverse `D_{n,f}^{-1} = D_{n,f^{-1}}` on unit-trace states, Koh–Grewal depolarizing
  strength `f(E) = (fid(E) - 1) / (4^n - 1)`, reduction `f(I) = 1 / (2^n + 1)`, and noisy
  classical shadow operator `ρ̂_i(E, U_i, b_i) = f(E)^{-1} |φ_i⟩⟨φ_i| + (1 - f(E)^{-1}) I / 2^n`
  reducing to `(2^n + 1)|φ_i⟩⟨φ_i| - I` at `E = I`.
* **Sec. II.D (Eqs. 11–16, p. 5) & Sec. IV (Eq. 22, p. 13)**:
  Exact shadow infidelity loss `L_λ(E)` (Eq. 11) and noiseless reduction `L_λ(I)` (Eq. 12),
  exact affine relation `L_λ(E) = L_λ(I)/((2^n + 1) f(E)) + ((4^n - 1) f(E) - 2^n + 1)/(2^n(2^n + 1)f(E))`
  (Eq. 22), strictly positive bias of unmitigated `L_λ(I)` at zero true infidelity when
  `0 < f(E) < 1/(2^n + 1)`, importance-sampling overlap identity Eq. (14), exact log-derivative
  gradient formula Eqs. (15)–(16), and exact positive gradient rescaling
  `∂_λ L_λ(E) = ((2^n + 1) f(E))^{-1} ∂_λ L_λ(I)` proving noise-invariant gradient direction.
* **Sec. IV (Eqs. 20–21, 23, pp. 12–13)**:
  Single-qubit and `n`-qubit tensor amplitude-damping channels `AD_{n,p} = AD_{1,p}^{⊗n}`, exact
  computational-basis fidelity sum `fid(AD_{n,p}) = (1 + p)^n`, and exact depolarizing strength
  `f(AD_{n,p}) = ((1 + p)^n - 1) / (4^n - 1)` (Eq. 23).
* **Sec. I & Sec. III.C (pp. 1, 9–10)**:
  Phase blindness of almost-diagonal local Pauli observables on phase-shifted `n`-qubit GHZ states:
  every local Pauli string containing at least one `I` or `Z` factor has expectation value
  completely independent of the relative phase `θ`.
-/

namespace QatlibQuantumMeasurement.Papers.NeuralShadow24

@[expose] public section

open scoped BigOperators Matrix

/-! ## Section 1: Depolarizing channel and noisy classical shadows (Eqs. 5–9) -/

/-- Hermitian inner product `⟨φ|ψ⟩ = ∑_s φ(s)* ψ(s)`. -/
public def ketInner {ι : Type*} [Fintype ι] (φ ψ : ι → ℂ) : ℂ :=
  ∑ s, star (φ s) * ψ s

/-- Rank-one projector `|φ⟩⟨φ|` on `ι → ℂ`. -/
public def ketBra {ι : Type*} (φ : ι → ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun r c => φ r * star (φ c)

/-- Global depolarizing channel `D_{d, f}(ρ) = f ρ + (1 - f) (I / d)` (Eq. 5 / Eq. 24). -/
public noncomputable def depolChannel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ℂ) (ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  f • ρ + ((1 - f) / (Fintype.card ι : ℂ)) • (1 : Matrix ι ι ℂ)

/-- Exact inverse of the global depolarizing channel on unit-trace matrices (Eqs. 5–7):
`D_{d, f⁻¹}(D_{d, f}(ρ)) = ρ` whenever `f ≠ 0`, `card ι ≠ 0`, and `Tr ρ = 1`. -/
public theorem depolChannel_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : ℂ} (hf : f ≠ 0) (hd : (Fintype.card ι : ℂ) ≠ 0) (ρ : Matrix ι ι ℂ) :
    depolChannel f⁻¹ (depolChannel f ρ) = ρ := by
  ext r c
  simp only [depolChannel, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  by_cases hrc : r = c
  · subst hrc; simp only [↓reduceIte, mul_one]; field_simp; ring
  · simp only [hrc, ↓reduceIte, mul_zero, add_zero]; field_simp

/-- Koh–Grewal twirled depolarizing strength `f(E) = (fid(E) - 1) / (d² - 1)` (Eq. 8, p. 4). -/
public noncomputable def depolStrength (d fidE : ℝ) : ℝ :=
  (fidE - 1) / (d ^ 2 - 1)

/-- Noise-free reduction (p. 4 right column): for `E = I`, `fid(I) = d = 2^n` yields
`f(I) = 1 / (d + 1)` whenever `d > 1`. -/
public theorem depolStrength_identity {d : ℝ} (hd : 1 < d) :
    depolStrength d d = 1 / (d + 1) := by
  unfold depolStrength
  have h1 : d - 1 ≠ 0 := by linarith
  have h2 : d + 1 ≠ 0 := by linarith
  have h3 : d ^ 2 - 1 = (d - 1) * (d + 1) := by ring
  rw [h3]
  field_simp

/-- Noisy classical shadow snapshot `ρ̂(f, φ) = f⁻¹ |φ⟩⟨φ| + (1 - f⁻¹) I / d` (Eq. 7, p. 4). -/
public noncomputable def noisyShadow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ℂ) (φ : ι → ℂ) : Matrix ι ι ℂ :=
  depolChannel f⁻¹ (ketBra φ)

/-- Noise-free classical shadow snapshot (Eq. 6, p. 4): at `f = 1 / (d + 1)`,
`ρ̂(1/(d+1), φ) = (d + 1) |φ⟩⟨φ| - I`. -/
public theorem noisyShadow_noiseless_eq6 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hd : (Fintype.card ι : ℂ) ≠ 0) (φ : ι → ℂ) :
    noisyShadow (1 / ((Fintype.card ι : ℂ) + 1)) φ =
      ((Fintype.card ι : ℂ) + 1) • ketBra φ - (1 : Matrix ι ι ℂ) := by
  ext r c
  simp only [noisyShadow, depolChannel, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.one_apply]
  by_cases hrc : r = c
  · subst hrc; simp only [↓reduceIte, mul_one]; field_simp; ring
  · simp only [hrc, ↓reduceIte, mul_zero, add_zero, sub_zero]; field_simp

/-- Every noisy classical shadow has unit trace when `|φ⟩` is normalized (`⟨φ|φ⟩ = 1`). -/
public theorem noisyShadow_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hd : (Fintype.card ι : ℂ) ≠ 0) (f : ℂ) (φ : ι → ℂ) (hφ : ketInner φ φ = 1) :
    Matrix.trace (noisyShadow f φ) = 1 := by
  have htr_kb : Matrix.trace (ketBra φ) = 1 := by
    have : Matrix.trace (ketBra φ) = ketInner φ φ := by
      simp only [Matrix.trace, Matrix.diag, ketBra, Matrix.of_apply, ketInner]
      refine Finset.sum_congr rfl fun s _ => mul_comm _ _
    rw [this, hφ]
  simp only [noisyShadow, depolChannel, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
    htr_kb, Matrix.trace_one, mul_one]
  field_simp
  ring

/-! ## Section 2: NSQST Infidelity Loss Eqs. (11)–(12) & Affine Noise Relation Eq. (22) -/

/-- Matrix-trace shadow infidelity estimator `L_λ(E) = 1 - (1/N) ∑_{i=1}^N Tr(|ψ⟩⟨ψ| ρ̂_i)` (Eq. 11). -/
public noncomputable def shadowInfidelityMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {N : ℕ} (f : ℂ) (ψ : ι → ℂ) (φ : Fin N → ι → ℂ) : ℂ :=
  1 - ((N : ℂ)⁻¹) * ∑ i : Fin N, Matrix.trace (ketBra ψ * noisyShadow f (φ i))

/-- Real-valued scalar form of Eq. (11):
`1 - (1/d)(1 - 1/f) - (1/(N f)) ∑_i ‖⟨φ_i|ψ⟩‖²`. -/
public noncomputable def shadowLossReal (d f : ℝ) (avgOverlapSq : ℝ) : ℝ :=
  1 - (1 / d) * (1 - 1 / f) - avgOverlapSq / f

/-- **Eq. (11) of arXiv:2305.01078v2 (p. 5)**:
for any normalized pure model state `|ψ⟩` (`⟨ψ|ψ⟩ = 1`) and `N ≥ 1` classical shadows `|φ_i⟩`,
`1 - (1/N) ∑_i Tr(|ψ⟩⟨ψ| ρ̂_i(f, φ_i)) = 1 - (1/d)(1 - 1/f) - (1/(N f)) ∑_i |⟨φ_i|ψ⟩|²`. -/
public theorem shadowInfidelity_eq11 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {N : ℕ} (hN : N ≠ 0) (f : ℝ) (ψ : ι → ℂ) (hψ : ketInner ψ ψ = 1)
    (φ : Fin N → ι → ℂ) :
    shadowInfidelityMatrix (f : ℂ) ψ φ =
      ((shadowLossReal (Fintype.card ι : ℝ) f
        (((N : ℝ)⁻¹) * ∑ i : Fin N, ‖ketInner (φ i) ψ‖ ^ 2) : ℝ) : ℂ) := by
  have htr_term : ∀ i : Fin N,
      Matrix.trace (ketBra ψ * noisyShadow (f : ℂ) (φ i)) =
        ((f : ℂ)⁻¹) * ((‖ketInner (φ i) ψ‖ ^ 2 : ℝ) : ℂ) +
        (1 - (f : ℂ)⁻¹) / (Fintype.card ι : ℂ) := by
    intro i
    have h1 : Matrix.trace (ketBra ψ * ketBra (φ i)) =
        ((‖ketInner (φ i) ψ‖ ^ 2 : ℝ) : ℂ) := by
      have hmul : Matrix.trace (ketBra ψ * ketBra (φ i)) =
          ketInner (φ i) ψ * star (ketInner (φ i) ψ) := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, ketBra, Matrix.of_apply, ketInner,
          star_sum, star_mul', star_star]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => by ring
      rw [hmul, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h2 : Matrix.trace (ketBra ψ) = 1 := by
      have : Matrix.trace (ketBra ψ) = ketInner ψ ψ := by
        simp only [Matrix.trace, Matrix.diag, ketBra, Matrix.of_apply, ketInner]
        refine Finset.sum_congr rfl fun s _ => mul_comm _ _
      rw [this, hψ]
    simp only [noisyShadow, depolChannel, Matrix.mul_add, Matrix.mul_smul,
      Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, h1, h2, mul_one]
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  simp only [shadowInfidelityMatrix, htr_term, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, shadowLossReal]
  push_cast
  field_simp
  ring

/-- **Eq. (12) of arXiv:2305.01078v2 (p. 5)**:
at the noise-free depolarizing strength `f(I) = 1 / (d + 1)`, Eq. (11) reduces identically to
`L(I) = 2 - (d + 1) * avgOverlapSq`. -/
public theorem shadowLoss_noiseless_eq12 {d : ℝ} (hd : d ≠ 0) (avgOverlapSq : ℝ) :
    shadowLossReal d (1 / (d + 1)) avgOverlapSq = 2 - (d + 1) * avgOverlapSq := by
  unfold shadowLossReal
  field_simp
  ring

/-- **Eq. (22) of arXiv:2305.01078v2 (p. 13)**:
eliminating the shadow overlap average between Eq. (11) and Eq. (12) gives the exact affine
relation `L(E) = L(I) / ((d + 1) f) + ((d² - 1) f - d + 1) / (d (d + 1) f)` for all `d ≠ 0`,
`d + 1 ≠ 0`, `f ≠ 0`, and reduces to `L(I)` when `f = 1 / (d + 1)`. -/
public theorem shadowLoss_affine_relation_eq22 {d f : ℝ}
    (hd : d ≠ 0) (hd1 : d + 1 ≠ 0) (hf : f ≠ 0) (avgOverlapSq : ℝ) :
    shadowLossReal d f avgOverlapSq =
      shadowLossReal d (1 / (d + 1)) avgOverlapSq / ((d + 1) * f) +
        ((d ^ 2 - 1) * f - d + 1) / (d * (d + 1) * f) := by
  rw [shadowLoss_noiseless_eq12 hd]
  unfold shadowLossReal
  field_simp
  ring

/-- **Positive Bias of Unmitigated Loss Under Depolarizing Noise (p. 13 of 2305.01078v2)**:
for `d > 1` and `0 < f < 1 / (d + 1)`, whenever the true noisy-shadow infidelity `L(E) = 0`,
the unmitigated noiseless loss `L(I)` stays strictly positive at `((d - 1)(1 - (d + 1)f)) / d > 0`. -/
public theorem unmitigated_loss_positive_offset {d f avgOverlapSq : ℝ}
    (hd : 1 < d) (hf0 : 0 < f) (hf1 : f < 1 / (d + 1))
    (hzero : shadowLossReal d f avgOverlapSq = 0) :
    shadowLossReal d (1 / (d + 1)) avgOverlapSq = (d - 1) * (1 - (d + 1) * f) / d ∧
    0 < shadowLossReal d (1 / (d + 1)) avgOverlapSq := by
  have hd_pos : 0 < d := by linarith
  have hd1_pos : 0 < d + 1 := by linarith
  have hd_ne : d ≠ 0 := ne_of_gt hd_pos
  have hd1_ne : d + 1 ≠ 0 := ne_of_gt hd1_pos
  have hf_ne : f ≠ 0 := ne_of_gt hf0
  have haff := shadowLoss_affine_relation_eq22 hd_ne hd1_ne hf_ne avgOverlapSq
  rw [hzero] at haff
  have heq : shadowLossReal d (1 / (d + 1)) avgOverlapSq = (d - 1) * (1 - (d + 1) * f) / d := by
    have hmul := congrArg (fun x => d * (d + 1) * f * x) haff
    simp only [mul_zero] at hmul
    have hsimp : d * (d + 1) * f * (shadowLossReal d (1 / (d + 1)) avgOverlapSq / ((d + 1) * f) +
        ((d ^ 2 - 1) * f - d + 1) / (d * (d + 1) * f)) =
        d * shadowLossReal d (1 / (d + 1)) avgOverlapSq + ((d ^ 2 - 1) * f - d + 1) := by
      field_simp
    rw [hsimp] at hmul
    have hlin : d * shadowLossReal d (1 / (d + 1)) avgOverlapSq = (d - 1) * (1 - (d + 1) * f) := by
      linarith
    exact (eq_div_iff hd_ne).mpr (by linarith)
  refine ⟨heq, ?_⟩
  rw [heq]
  have hlt1 : (d + 1) * f < 1 := by
    have := (mul_lt_mul_of_pos_left hf1 hd1_pos)
    rwa [mul_one_div_cancel hd1_ne] at this
  exact div_pos (mul_pos (by linarith) (by linarith)) hd_pos

/-! ## Section 3: Importance Sampling Eq. (14) & Log-Derivative Gradient Eqs. (15)–(16) -/

/-- **Eq. (14) of arXiv:2305.01078v2 (p. 5)**:
for `p_λ(s) = |ψ_λ(s)|²` (Eq. 13) with `∀ s, ψ_λ(s) ≠ 0`,
`⟨φ|ψ_λ⟩ = ∑_s (φ(s)* / ψ_λ(s)*) · p_λ(s)`. -/
public theorem overlap_importance_sampling_eq14 {ι : Type*} [Fintype ι]
    (φ ψ : ι → ℂ) (hψ : ∀ s, ψ s ≠ 0) :
    ketInner φ ψ =
      ∑ s : ι, (star (φ s) / star (ψ s)) * ((‖ψ s‖ ^ 2 : ℝ) : ℂ) := by
  unfold ketInner
  refine Finset.sum_congr rfl fun s _ => ?_
  have hnorm : ((‖ψ s‖ ^ 2 : ℝ) : ℂ) = ψ s * star (ψ s) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hne : star (ψ s) ≠ 0 := star_ne_zero.mpr (hψ s)
  rw [hnorm]
  field_simp

/-- **Eqs. (15)–(16) Log-Derivative Gradient & Noise-Invariant Direction (p. 5 & p. 13)**:
for any smooth real-parameter family `λ ↦ ψ(λ)` with `ψ(λ₀, s) ≠ 0` and log-derivative
`D_λ(s) = ψ'(λ₀, s) / ψ(λ₀, s)` (Eq. 16):
1. The exact derivative of `L_λ(E)` at `λ₀` equals Eq. (15):
   `-(2 / (N f)) ∑_i Re( (∑_s (φ_i(s)*/ψ(λ₀,s)*) D_λ(s) p_λ(s)) * (∑_s (φ_i(s)/ψ(λ₀,s)) p_λ(s)) )`;
2. The noisy and noiseless gradients satisfy `L'_E(λ₀) = ((d + 1) f)⁻¹ · L'_I(λ₀)`, so any
   depolarizing noise with `f > 0` rescales the gradient by a positive scalar without changing
   its direction. -/
public theorem shadowLoss_grad_eq15_and_direction_invariant {ι : Type*} [Fintype ι]
    {N : ℕ} (hN : N ≠ 0) {d f : ℝ} (hd1 : d + 1 ≠ 0) (hf : f ≠ 0)
    (ψ ψ' : ℝ → ι → ℂ) (lam0 : ℝ)
    (hdiff : ∀ s : ι, HasDerivAt (fun x => ψ x s) (ψ' lam0 s) lam0)
    (hψ0 : ∀ s : ι, ψ lam0 s ≠ 0)
    (φ : Fin N → ι → ℂ) :
    let D : ι → ℂ := fun s => ψ' lam0 s / ψ lam0 s
    let p : ι → ℂ := fun s => ((‖ψ lam0 s‖ ^ 2 : ℝ) : ℂ)
    let gradE : ℝ := -(2 / ((N : ℝ) * f)) * ∑ i : Fin N,
      ((∑ s : ι, (star (φ i s) / star (ψ lam0 s)) * D s * p s) *
       (∑ s : ι, (φ i s / ψ lam0 s) * p s)).re
    let gradI : ℝ := -(2 * (d + 1) / (N : ℝ)) * ∑ i : Fin N,
      ((∑ s : ι, (star (φ i s) / star (ψ lam0 s)) * D s * p s) *
       (∑ s : ι, (φ i s / ψ lam0 s) * p s)).re
    HasDerivAt (fun x => shadowLossReal d f (((N : ℝ)⁻¹) * ∑ i : Fin N, ‖ketInner (φ i) (ψ x)‖ ^ 2))
      gradE lam0 ∧
    HasDerivAt (fun x => shadowLossReal d (1 / (d + 1)) (((N : ℝ)⁻¹) * ∑ i : Fin N, ‖ketInner (φ i) (ψ x)‖ ^ 2))
      gradI lam0 ∧
    gradE = gradI / ((d + 1) * f) := by
  intro D p gradE gradI
  -- Step 1: Derivative of x ↦ ‖ketInner (φ i) (ψ x)‖^2 for each shadow i
  have hinner_deriv : ∀ i : Fin N,
      HasDerivAt (fun x => ‖ketInner (φ i) (ψ x)‖ ^ 2)
        (2 * ((∑ s : ι, (star (φ i s) / star (ψ lam0 s)) * D s * p s) *
              (∑ s : ι, (φ i s / ψ lam0 s) * p s)).re) lam0 := by
    intro i
    have hki : HasDerivAt (fun x => ketInner (φ i) (ψ x)) (ketInner (φ i) (ψ' lam0)) lam0 := by
      unfold ketInner
      exact HasDerivAt.fun_sum fun s _ => (hdiff s).const_mul (star (φ i s))
    have hre_d : HasDerivAt (fun x => (ketInner (φ i) (ψ x)).re)
        (ketInner (φ i) (ψ' lam0)).re lam0 :=
      HasFDerivAt.comp_hasDerivAt lam0 Complex.reCLM.hasFDerivAt hki
    have him_d : HasDerivAt (fun x => (ketInner (φ i) (ψ x)).im)
        (ketInner (φ i) (ψ' lam0)).im lam0 :=
      HasFDerivAt.comp_hasDerivAt lam0 Complex.imCLM.hasFDerivAt hki
    have hnorm_eq : (fun x => ‖ketInner (φ i) (ψ x)‖ ^ 2) =
        fun x => (ketInner (φ i) (ψ x)).re ^ 2 + (ketInner (φ i) (ψ x)).im ^ 2 := by
      funext x
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    rw [hnorm_eq]
    have hsq := (HasDerivAt.pow hre_d 2).add (HasDerivAt.pow him_d 2)
    -- Match derivative value with 2 * Re(⟨φ_i|ψ'⟩ * ⟨φ_i|ψ⟩*)
    have hval1 : (∑ s : ι, (star (φ i s) / star (ψ lam0 s)) * D s * p s) =
        ketInner (φ i) (ψ' lam0) := by
      unfold ketInner
      refine Finset.sum_congr rfl fun s _ => ?_
      dsimp only [D, p]
      have hnorm : ((‖ψ lam0 s‖ ^ 2 : ℝ) : ℂ) = ψ lam0 s * star (ψ lam0 s) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hne1 : ψ lam0 s ≠ 0 := hψ0 s
      have hne2 : star (ψ lam0 s) ≠ 0 := star_ne_zero.mpr hne1
      rw [hnorm]; field_simp
    have hval2 : (∑ s : ι, (φ i s / ψ lam0 s) * p s) = star (ketInner (φ i) (ψ lam0)) := by
      unfold ketInner
      rw [star_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      dsimp only [p]
      have hnorm : ((‖ψ lam0 s‖ ^ 2 : ℝ) : ℂ) = ψ lam0 s * star (ψ lam0 s) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hne1 : ψ lam0 s ≠ 0 := hψ0 s
      rw [hnorm, star_mul', star_star]; field_simp
    rw [hval1, hval2]
    convert hsq using 1
    simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  have hsum_d : HasDerivAt (fun x => ∑ i : Fin N, ‖ketInner (φ i) (ψ x)‖ ^ 2)
      (∑ i : Fin N, 2 * ((∑ s : ι, (star (φ i s) / star (ψ lam0 s)) * D s * p s) *
        (∑ s : ι, (φ i s / ψ lam0 s) * p s)).re) lam0 :=
    HasDerivAt.fun_sum fun i _ => hinner_deriv i
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hE : HasDerivAt
      (fun x => shadowLossReal d f (((N : ℝ)⁻¹) * ∑ i : Fin N, ‖ketInner (φ i) (ψ x)‖ ^ 2))
      gradE lam0 := by
    unfold shadowLossReal
    have h1 := ((hasDerivAt_const lam0 (1 - 1 / d * (1 - 1 / f))).sub
      ((hsum_d.const_mul ((N : ℝ)⁻¹)).div_const f))
    convert h1 using 1
    dsimp only [gradE]
    rw [← Finset.mul_sum]
    field_simp
    ring
  have hI : HasDerivAt
      (fun x => shadowLossReal d (1 / (d + 1)) (((N : ℝ)⁻¹) * ∑ i : Fin N, ‖ketInner (φ i) (ψ x)‖ ^ 2))
      gradI lam0 := by
    unfold shadowLossReal
    have hfI : (1 / (d + 1) : ℝ) ≠ 0 := div_ne_zero one_ne_zero hd1
    have h1 := ((hasDerivAt_const lam0 (1 - 1 / d * (1 - 1 / (1 / (d + 1))))).sub
      ((hsum_d.const_mul ((N : ℝ)⁻¹)).div_const (1 / (d + 1))))
    convert h1 using 1
    dsimp only [gradI]
    rw [← Finset.mul_sum]
    field_simp
    ring
  refine ⟨hE, hI, ?_⟩
  dsimp only [gradE, gradI]
  field_simp

/-! ## Section 4: Amplitude-Damping Channel `AD_{n,p}` Exact Strength Eq. (23) -/

/-- Single-qubit amplitude-damping channel `AD_{1,p}` (Eq. 21, p. 12 of 2305.01078v2). -/
public noncomputable def ad1Channel (p : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  !![ρ 0 0 + ((1 - p : ℝ) : ℂ) * ρ 1 1, ((Real.sqrt p : ℝ) : ℂ) * ρ 0 1;
     ((Real.sqrt p : ℝ) : ℂ) * ρ 1 0, (p : ℂ) * ρ 1 1]

/-- `AD_{1,p}` is trace-preserving and has computational-basis diagonal fidelities `1` and `p`
(Eq. 21, p. 12). -/
public theorem ad1Channel_trace_and_diag (p : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.trace (ad1Channel p ρ) = Matrix.trace ρ ∧
    ad1Channel p !![1, 0; 0, 0] 0 0 = 1 ∧
    ad1Channel p !![0, 0; 0, 1] 1 1 = (p : ℂ) := by
  refine ⟨?_, by simp [ad1Channel], by simp [ad1Channel]⟩
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, ad1Channel, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  push_cast; ring

/-- **Eq. (20) & Eq. (23) of arXiv:2305.01078v2 (pp. 12–13)**:
for the `n`-qubit tensor amplitude-damping channel `AD_{n,p} = AD_{1,p}^{⊗n}`, the computational-basis
fidelity sum (Eq. 9) equals `fid(AD_{n,p}) = ∑_{s ∈ {0,1}^n} ∏_k ⟨s_k|AD_{1,p}(|s_k⟩⟨s_k|)|s_k⟩ = (1 + p)^n`,
so Eq. (8) yields `f(AD_{n,p}) = ((1 + p)^n - 1) / (2^{2n} - 1)` (Eq. 23); for `n ≥ 1` and
`0 < p < 1`, this satisfies `0 < f(AD_{n,p}) < 1 / (2^n + 1)`. -/
public theorem adN_fid_and_depolStrength_eq23 (n : ℕ) (p : ℝ) :
    let ad1Diag : Fin 2 → ℝ := fun b => if b = 0 then 1 else p
    (∑ s : Fin n → Fin 2, ∏ k : Fin n, ad1Diag (s k)) = (1 + p) ^ n ∧
    depolStrength ((2 : ℝ) ^ n) ((1 + p) ^ n) = ((1 + p) ^ n - 1) / ((2 : ℝ) ^ (2 * n) - 1) ∧
    (1 ≤ n → 0 < p → p < 1 →
      0 < depolStrength ((2 : ℝ) ^ n) ((1 + p) ^ n) ∧
      depolStrength ((2 : ℝ) ^ n) ((1 + p) ^ n) < 1 / ((2 : ℝ) ^ n + 1)) := by
  intro ad1Diag
  have hfid : (∑ s : Fin n → Fin 2, ∏ k : Fin n, ad1Diag (s k)) = (1 + p) ^ n := by
    rw [(Fintype.prod_sum (fun (_ : Fin n) (b : Fin 2) => ad1Diag b)).symm]
    simp [ad1Diag, Fin.sum_univ_two]
  have heq23 : depolStrength ((2 : ℝ) ^ n) ((1 + p) ^ n) =
      ((1 + p) ^ n - 1) / ((2 : ℝ) ^ (2 * n) - 1) := by
    unfold depolStrength
    congr 2
    rw [← pow_mul, mul_comm]
  refine ⟨hfid, heq23, ?_⟩
  intro hn hp0 hp1
  have h1p_gt1 : (1 : ℝ) < 1 + p := by linarith
  have h1p_lt2 : (1 + p : ℝ) < 2 := by linarith
  have h1p_pow_gt1 : (1 : ℝ) < (1 + p) ^ n := one_lt_pow₀ h1p_gt1 (by omega)
  have h1p_pow_lt2 : (1 + p) ^ n < (2 : ℝ) ^ n := pow_lt_pow_left₀ h1p_lt2 (by linarith) (by omega)
  have h2n_gt1 : (1 : ℝ) < (2 : ℝ) ^ n := one_lt_pow₀ (by norm_num) (by omega)
  have hden_pos : (0 : ℝ) < ((2 : ℝ) ^ n) ^ 2 - 1 := by nlinarith
  unfold depolStrength
  constructor
  · exact div_pos (by linarith) hden_pos
  · rw [div_lt_div_iff₀ hden_pos (by linarith)]
    have hfac : ((2 : ℝ) ^ n) ^ 2 - 1 = ((2 : ℝ) ^ n - 1) * ((2 : ℝ) ^ n + 1) := by ring
    rw [hfac]
    nlinarith

/-! ## Section 5: Phase-Shifted GHZ Phase Blindness Under Almost-Diagonal Pauli Bases (Sec. I & III.C) -/

/-- Phase-shifted `n`-qubit GHZ state `|GHZ_θ⟩ = (|0^n⟩ + e^{iθ}|1^n⟩) / √2` (Sec. III.C, p. 9). -/
public noncomputable def phaseGHZ (n : ℕ) (θ : ℝ) (s : Fin n → Fin 2) : ℂ :=
  if s = (fun _ => 0) then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  else if s = (fun _ => 1) then Complex.exp ((θ : ℂ) * Complex.I) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  else 0

/-- Single-qubit Pauli matrices `0 = I, 1 = X, 2 = Y, 3 = Z`. -/
public def pauliMat : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => 1
  | 1 => !![0, 1; 1, 0]
  | 2 => !![0, -Complex.I; Complex.I, 0]
  | 3 => !![1, 0; 0, -1]

/-- **Phase Blindness of Almost-Diagonal Pauli Strings on Phase-Shifted GHZ States (Sec. I p. 1 &
Sec. III.C p. 9)**:
for any `n ≥ 1` and any local Pauli string `P = ⊗_{k=1}^n σ_{a_k}` containing at least one `I`
(`a_k = 0`) or `Z` (`a_k = 3`) factor, the expectation value `⟨GHZ_θ| P |GHZ_θ⟩` is strictly
independent of the relative phase `θ` (equal for all `θ₁, θ₂ ∈ ℝ`), explaining why almost-diagonal
NNQST cannot learn the GHZ relative phase. -/
public theorem phaseGHZ_blind_to_non_full_XY_pauli {n : ℕ} (a : Fin n → Fin 4)
    (hdiag : ∃ k : Fin n, a k = 0 ∨ a k = 3) (θ₁ θ₂ : ℝ) :
    let P : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
      Matrix.of fun r c => ∏ k : Fin n, pauliMat (a k) (r k) (c k)
    (∑ r, ∑ c, star (phaseGHZ n θ₁ r) * P r c * phaseGHZ n θ₁ c) =
    (∑ r, ∑ c, star (phaseGHZ n θ₂ r) * P r c * phaseGHZ n θ₂ c) := by
  intro P
  obtain ⟨k₀, hk₀⟩ := hdiag
  -- Off-diagonal entries P (0^n) (1^n) and P (1^n) (0^n) vanish because pauliMat (a k₀) is diagonal
  have hP01 : P (fun _ => 0) (fun _ => 1) = 0 := by
    simp only [P, Matrix.of_apply]
    refine Finset.prod_eq_zero (Finset.mem_univ k₀) ?_
    rcases hk₀ with h | h <;> simp [h, pauliMat]
  have hP10 : P (fun _ => 1) (fun _ => 0) = 0 := by
    simp only [P, Matrix.of_apply]
    refine Finset.prod_eq_zero (Finset.mem_univ k₀) ?_
    rcases hk₀ with h | h <;> simp [h, pauliMat]
  have h01_ne : (fun _ : Fin n => (0 : Fin 2)) ≠ (fun _ : Fin n => (1 : Fin 2)) := by
    intro h
    have := congrFun h k₀
    simp at this
  have hunit : ∀ θ : ℝ,
      star (Complex.exp ((θ : ℂ) * Complex.I)) * Complex.exp ((θ : ℂ) * Complex.I) = 1 := by
    intro θ
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
      ← Complex.exp_add]
    have h0 : (θ : ℂ) * -Complex.I + (θ : ℂ) * Complex.I = 0 := by ring
    rw [h0, Complex.exp_zero]
  have heval : ∀ θ : ℝ,
      (∑ r, ∑ c, star (phaseGHZ n θ r) * P r c * phaseGHZ n θ c) =
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
          (P (fun _ => 0) (fun _ => 0) + P (fun _ => 1) (fun _ => 1)) := by
    intro θ
    have hsum_c : ∀ r : Fin n → Fin 2,
        (∑ c, star (phaseGHZ n θ r) * P r c * phaseGHZ n θ c) =
          star (phaseGHZ n θ r) * P r (fun _ => 0) * phaseGHZ n θ (fun _ => 0) +
          star (phaseGHZ n θ r) * P r (fun _ => 1) * phaseGHZ n θ (fun _ => 1) := by
      intro r
      have hsub : ({(fun _ => 0), (fun _ => 1)} : Finset (Fin n → Fin 2)) ⊆ Finset.univ :=
        Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair h01_ne]
      · intro c _ hc
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
        simp [phaseGHZ, hc.1, hc.2]
    simp_rw [hsum_c]
    have hsub : ({(fun _ => 0), (fun _ => 1)} : Finset (Fin n → Fin 2)) ⊆ Finset.univ :=
      Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_pair h01_ne]
      simp only [phaseGHZ, ↓reduceIte, h01_ne.symm, hP01, hP10, mul_zero, zero_mul,
        add_zero, zero_add]
      have hst_inv : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
        simp
      rw [star_mul', hst_inv]
      have hu := hunit θ
      calc
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * P (fun _ => 0) (fun _ => 0) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ +
            star (Complex.exp ((θ : ℂ) * Complex.I)) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
              P (fun _ => 1) (fun _ => 1) *
              (Complex.exp ((θ : ℂ) * Complex.I) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)
          = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * P (fun _ => 0) (fun _ => 0) +
            ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * P (fun _ => 1) (fun _ => 1) *
              (star (Complex.exp ((θ : ℂ) * Complex.I)) * Complex.exp ((θ : ℂ) * Complex.I)) := by ring
        _ = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
              (P (fun _ => 0) (fun _ => 0) + P (fun _ => 1) (fun _ => 1)) := by rw [hu]; ring
    · intro r _ hr
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
      simp [phaseGHZ, hr.1, hr.2]
  rw [heval θ₁, heval θ₂]

end

end QatlibQuantumMeasurement.Papers.NeuralShadow24
