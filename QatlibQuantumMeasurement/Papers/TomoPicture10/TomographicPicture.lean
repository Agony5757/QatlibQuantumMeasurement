module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# The tomographic picture of quantum mechanics (arXiv:1004.0102v1)

Finite-dimensional formalisation of the tomographic probability representation of
quantum mechanics of Ibort, Man'ko, Marmo, Simoni and Ventriglia,
*On the tomographic picture of quantum mechanics*, arXiv:1004.0102v1.

The file formalises:

* the symplectic form and the Weyl--Heisenberg group law (21), with its cocycle
  identity and its central elements (23);
* the tomogram `W_ρ(x) = Tr(ρ E_x)` of eq. (2) in a finite-outcome model, its
  linearity in the state and its normalisation (4), (14);
* the first-moment (expectation) identity for a quadrature with spectral
  resolution (11);
* the dequantizer--quantizer dual inversion (8), in the form "the tomogram
  determines the density operator";
* the homogeneity property (5) of tomogram-like functions;
* the definition (24) of a function of positive type on `WH(2)`;
* the trace and star-product identities used for expectations.

The continuous integrals of the paper are replaced by finite sums over the outcome
set of a tomographic frame; states are real density matrices and tomographic frames
are resolutions of the identity by real matrices.
-/

namespace QatlibQuantumMeasurement.Papers.TomoPicture10

/-! ## The symplectic form -/

/-- The symplectic form `ω((mu,nu),(mu',nu')) = mu * nu' - nu * mu'` on the phase
plane, as used in the Weyl--Heisenberg group law (21). -/
public def sympForm (mu nu mu' nu' : ℝ) : ℝ := mu * nu' - nu * mu'

/-- Antisymmetry of the symplectic form, `ω(v,w) = -ω(w,v)`, the property used in the
cocycle identity behind the group law (21). -/
public theorem sympForm_skew (mu nu mu' nu' : ℝ) :
    sympForm mu nu mu' nu' = -sympForm mu' nu' mu nu := by
  unfold sympForm
  ring

/-- The symplectic form vanishes on the diagonal, `ω(v,v) = 0`, as required for the
symplectic form of eq. (21). -/
public theorem sympForm_self (mu nu : ℝ) : sympForm mu nu mu nu = 0 := by
  unfold sympForm
  ring

/-- Additivity of `ω` in its first argument, the linearity used in the cocycle
identity for the group law (21). -/
public theorem sympForm_add_left (mu nu mu' nu' m n : ℝ) :
    sympForm (mu + mu') (nu + nu') m n = sympForm mu nu m n + sympForm mu' nu' m n := by
  unfold sympForm
  ring

/-- Additivity of `ω` in its second argument, the linearity used in the cocycle
identity for the group law (21). -/
public theorem sympForm_add_right (m n mu nu mu' nu' : ℝ) :
    sympForm m n (mu + mu') (nu + nu') = sympForm m n mu nu + sympForm m n mu' nu' := by
  unfold sympForm
  ring

/-- Non-degeneracy of the symplectic form of eq. (21): `ω(v,w) = 0` for every `w`
forces `v = 0`. -/
public theorem sympForm_eq_zero_iff (mu nu : ℝ) :
    (∀ mu' nu', sympForm mu nu mu' nu' = 0) ↔ mu = 0 ∧ nu = 0 := by
  constructor
  · intro h
    have h1 : -nu = 0 := by simpa [sympForm] using h 1 0
    have h2 : mu = 0 := by simpa [sympForm] using h 0 1
    exact ⟨h2, by linarith⟩
  · rintro ⟨rfl, rfl⟩ mu' nu'
    simp [sympForm]

/-! ## The Weyl--Heisenberg group law -/

/-- Points `(mu, nu, t)` of the Weyl--Heisenberg group `WH(2)` of eq. (21). -/
@[ext]
public structure WHPoint where
  /-- The first translation parameter `mu`. -/
  mu : ℝ
  /-- The second translation parameter `nu`. -/
  nu : ℝ
  /-- The central (phase) parameter `t`. -/
  t : ℝ

/-- The Weyl--Heisenberg group law (21):
`(mu,nu,t) ∘ (mu',nu',t') = (mu+mu', nu+nu', t+t' + (1/2) ω((mu,nu),(mu',nu')))`. -/
public noncomputable def whMul (g h : WHPoint) : WHPoint where
  mu := g.mu + h.mu
  nu := g.nu + h.nu
  t := g.t + h.t + (1 / 2) * sympForm g.mu g.nu h.mu h.nu

/-- The `mu`-component of the group law (21): the translation parameters add. -/
public theorem whMul_mu (g h : WHPoint) : (whMul g h).mu = g.mu + h.mu := rfl

/-- The `nu`-component of the group law (21): the translation parameters add. -/
public theorem whMul_nu (g h : WHPoint) : (whMul g h).nu = g.nu + h.nu := rfl

/-- The `t`-component of the group law (21): the central parameter picks up the
cocycle term `(1/2) ω((mu,nu),(mu',nu'))`. -/
public theorem whMul_t (g h : WHPoint) :
    (whMul g h).t = g.t + h.t + (1 / 2) * sympForm g.mu g.nu h.mu h.nu := rfl

/-- Associativity of the Weyl--Heisenberg group law (21), which is exactly the
cocycle identity `ω(v,w) + ω(v+w,u) = ω(w,u) + ω(v,w+u)` for the symplectic form. -/
public theorem whMul_assoc (g h k : WHPoint) :
    whMul (whMul g h) k = whMul g (whMul h k) := by
  ext <;> simp only [whMul_mu, whMul_nu, whMul_t, sympForm] <;> ring

/-- The identity element `(0,0,0)` of `WH(2)` in the group law (21). -/
public def whOne : WHPoint := ⟨0, 0, 0⟩

/-- The inverse `(mu,nu,t)^{-1} = (-mu,-nu,-t)` for the group law (21). -/
public def whInv (g : WHPoint) : WHPoint := ⟨-g.mu, -g.nu, -g.t⟩

/-- The central element `(0,0,t)` of `WH(2)`; its unitary representations carry the
phase factor `e^{-it}` of eq. (23). -/
public def whCentral (t : ℝ) : WHPoint := ⟨0, 0, t⟩

/-- `(0,0,0)` is a left identity for the group law (21). -/
public theorem whOne_mul (g : WHPoint) : whMul whOne g = g := by
  ext <;> simp only [whMul_mu, whMul_nu, whMul_t, whOne, sympForm] <;> ring

/-- `(0,0,0)` is a right identity for the group law (21). -/
public theorem whMul_whOne (g : WHPoint) : whMul g whOne = g := by
  ext <;> simp only [whMul_mu, whMul_nu, whMul_t, whOne, sympForm] <;> ring

/-- `(-mu,-nu,-t)` is a right inverse for the group law (21). -/
public theorem whMul_whInv (g : WHPoint) : whMul g (whInv g) = whOne := by
  ext <;> simp only [whMul_mu, whMul_nu, whMul_t, whInv, whOne, sympForm] <;> ring

/-- `(-mu,-nu,-t)` is a left inverse for the group law (21). -/
public theorem whInv_mul (g : WHPoint) : whMul (whInv g) g = whOne := by
  ext <;> simp only [whMul_mu, whMul_nu, whMul_t, whInv, whOne, sympForm] <;> ring

/-- The central elements `(0,0,t)` commute with every point of `WH(2)`, the
group-theoretic source of the phase factor `e^{-it}` in eq. (23). -/
public theorem whCentral_comm (t : ℝ) (g : WHPoint) :
    whMul (whCentral t) g = whMul g (whCentral t) := by
  ext <;> simp only [whMul_mu, whMul_nu, whMul_t, whCentral, sympForm] <;> ring

/-! ## Tomogram-like functions: positivity (3) and homogeneity (5) -/

/-- A tomogram-like function `f(X, mu, nu)` on the phase-space labels (data only). -/
public structure TomoLike where
  /-- The value `f(X, mu, nu)` at the position `X` and the frame parameters
  `mu`, `nu`. -/
  toFun : ℝ → ℝ → ℝ → ℝ

/-- Property (3) of a tomogram: it is nonnegative, `f(X, mu, nu) ≥ 0`. -/
public def TomoLike.Nonneg (f : TomoLike) : Prop :=
  ∀ X mu nu, 0 ≤ f.toFun X mu nu

/-- Property (5) of a tomogram, written in the equivalent multiplicative form: for
`lam ≠ 0`, `|lam| * f(lam X, lam mu, lam nu) = f(X, mu, nu)`. -/
public def TomoLike.Homogeneous (f : TomoLike) : Prop :=
  ∀ (lam X mu nu : ℝ), lam ≠ 0 →
    |lam| * f.toFun (lam * X) (lam * mu) (lam * nu) = f.toFun X mu nu

/-- Homogeneity (5) is stable under composing rescalings: applying the scalings `a`
and `b` multiplies the tomogram by `|a| * |b|`, in the sense of property (5). -/
public theorem TomoLike.homogeneous_comp (f : TomoLike) (hf : f.Homogeneous)
    (a b X mu nu : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    |b| * (|a| * f.toFun (a * (b * X)) (a * (b * mu)) (a * (b * nu))) =
      f.toFun X mu nu := by
  rw [hf a (b * X) (b * mu) (b * nu) ha, hf b X mu nu hb]

/-! ## Functions of positive type on `WH(2)` (eq. (24)) -/

/-- A real-valued function on `WH(2)` is of positive type if every matrix
`M_jk = phi (g_j g_k^{-1})` is positive semidefinite, as in eq. (24); the
semidefiniteness is expressed through the quadratic form with real coefficients. -/
public def IsPositiveType (phi : WHPoint → ℝ) : Prop :=
  ∀ (m : ℕ) (g : Fin m → WHPoint) (c : Fin m → ℝ),
    0 ≤ ∑ j, ∑ k, c j * c k * phi (whMul (g j) (whInv (g k)))

/-- The constant function `phi ≡ 1` is of positive type, eq. (24): the `n`-point
condition reduces to `∑_{j,k} c_j c_k = (∑_j c_j)^2 ≥ 0`. -/
public theorem isPositiveType_const_one : IsPositiveType (fun _ => (1 : ℝ)) := by
  intro m g c
  show (0 : ℝ) ≤ ∑ j : Fin m, ∑ k : Fin m, c j * c k * (1 : ℝ)
  have h : (∑ j : Fin m, ∑ k : Fin m, c j * c k * (1 : ℝ)) =
      (∑ j : Fin m, c j) * (∑ j : Fin m, c j) := by
    simp_rw [mul_one, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [h]
  exact mul_self_nonneg _

/-! ## The tomogram of a finite quantum state (eqs. (2), (4), (8), (14)) -/

section FiniteModel

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {Ω : Type*} [Fintype Ω]

/-- The tomogram `W_ρ(x) = Tr(ρ E_x)` of the state `ρ` in the tomographic frame `E`,
the finite-outcome form of eq. (2). -/
public def tomogram (E : Ω → Matrix n n ℝ) (ρ : Matrix n n ℝ) (x : Ω) : ℝ :=
  (ρ * E x).trace

/-- The dequantizer of the tomographic picture, eq. (2): it sends a state to its
tomogram, `ρ ↦ (x ↦ Tr(ρ E_x))`. -/
public def dequantizer (E : Ω → Matrix n n ℝ) : Matrix n n ℝ → Ω → ℝ :=
  fun ρ x => tomogram E ρ x

omit [DecidableEq n] [Fintype Ω] in
/-- Linearity of the tomogram in the state, `W_{ρ+σ} = W_ρ + W_σ`, the discrete form
of the linearity of the trace in the definition (2). -/
public theorem tomogram_add (E : Ω → Matrix n n ℝ) (ρ σ : Matrix n n ℝ) (x : Ω) :
    tomogram E (ρ + σ) x = tomogram E ρ x + tomogram E σ x := by
  simp [tomogram, Matrix.add_mul, Matrix.trace, Finset.sum_add_distrib]

omit [Fintype Ω] in
/-- Homogeneity of the tomogram in the state, `W_{cρ} = c W_ρ`, the scalar part of
the linearity of eq. (2). -/
public theorem tomogram_smul (E : Ω → Matrix n n ℝ) (c : ℝ) (ρ : Matrix n n ℝ)
    (x : Ω) :
    tomogram E (c • ρ) x = c * tomogram E ρ x := by
  simp [tomogram, Matrix.trace, Finset.mul_sum]

/-- Normalisation (4) in the finite model: if the frame is a resolution of the
identity, `∑ x, E x = 1`, then the tomogram of `ρ` has total mass `Tr ρ`. -/
public theorem sum_tomogram_eq_trace (E : Ω → Matrix n n ℝ) (ρ : Matrix n n ℝ)
    (hE : ∑ x, E x = 1) :
    ∑ x, tomogram E ρ x = ρ.trace := by
  have h1 : ∑ x, tomogram E ρ x = (ρ * ∑ x, E x).trace := by
    simp only [tomogram, Matrix.trace, Matrix.diag_apply, Matrix.mul_sum, Matrix.sum_apply]
    exact Finset.sum_comm
  rw [h1, hE, Matrix.mul_one]

/-- Normalisation of the tomographic probability measure (14): for a resolution of
the identity and a state with `Tr ρ = 1`, the tomogram is a probability distribution
on the outcomes. -/
public theorem sum_tomogram_eq_one (E : Ω → Matrix n n ℝ) (ρ : Matrix n n ℝ)
    (hE : ∑ x, E x = 1) (hρ : ρ.trace = 1) :
    ∑ x, tomogram E ρ x = 1 := by
  rw [sum_tomogram_eq_trace E ρ hE, hρ]

omit [DecidableEq n] in
/-- The first-moment (expectation) identity: if `∑ x, Xop x • E x` is the spectral
resolution (11) of the quadrature operator `A`, then the mean of the tomogram is
`Tr(ρ A)`. -/
public theorem sum_quadrature_mul_tomogram (E : Ω → Matrix n n ℝ) (Xop : Ω → ℝ)
    (ρ A : Matrix n n ℝ) (hA : ∑ x, Xop x • E x = A) :
    ∑ x, Xop x * tomogram E ρ x = (ρ * A).trace := by
  have h1 : ∑ x, Xop x * tomogram E ρ x = (ρ * ∑ x, Xop x • E x).trace := by
    simp only [tomogram, Matrix.trace, Matrix.diag_apply, Matrix.mul_smul,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_comm
  rw [h1, hA]

/-- The quantizer dual to a tomographic frame: it sends a tomogram `W` to
`∑ x, W x • F x`, the finite form of the reconstruction integral (8). -/
public def quantizer (F : Ω → Matrix n n ℝ) (W : Ω → ℝ) : Matrix n n ℝ :=
  ∑ x, W x • F x

omit [DecidableEq n] in
/-- Dequantizer--quantizer dual inversion (8): if the quantizer with dual frame `F`
reconstructs every state from its tomogram, then the tomogram determines the density
operator. -/
public theorem tomogram_injective_of_dual (E F : Ω → Matrix n n ℝ)
    (h : ∀ ρ : Matrix n n ℝ, quantizer F (tomogram E ρ) = ρ) :
    Function.Injective (tomogram E) := by
  intro ρ σ hρσ
  rw [← h ρ, ← h σ, hρσ]

end FiniteModel

/-! ## The star product and trace identities for expectations -/

section StarProduct

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The star product of two observables in the finite Weyl--Wigner picture is matrix
multiplication. -/
public def starProduct (A B : Matrix n n ℝ) : Matrix n n ℝ := A * B

omit [DecidableEq n] in
/-- Associativity of the star product, the algebraic form of the composition of
observables underlying the expectation identities. -/
public theorem starProduct_assoc (A B C : Matrix n n ℝ) :
    starProduct (starProduct A B) C = starProduct A (starProduct B C) := by
  simp [starProduct, Matrix.mul_assoc]

omit [DecidableEq n] in
/-- Distributivity of the star product over addition, i.e. bilinearity of the
product of observables. -/
public theorem starProduct_add (A B C : Matrix n n ℝ) :
    starProduct (A + B) C = starProduct A C + starProduct B C := by
  simp [starProduct, Matrix.add_mul]

omit [DecidableEq n] in
/-- The expectation of a star product is symmetric, `Tr(A ⋆ B) = Tr(B ⋆ A)`, the
trace identity underlying the inversion formulae (8) and (18). -/
public theorem trace_starProduct_comm (A B : Matrix n n ℝ) :
    (starProduct A B).trace = (starProduct B A).trace := by
  unfold starProduct
  exact Matrix.trace_mul_comm A B

omit [DecidableEq n] in
/-- Linearity of the expectation `ρ ↦ Tr(ρ A)` in the state, used to identify the
tomographic average with the quantum expectation in (16)--(18). -/
public theorem trace_mul_add (ρ σ A : Matrix n n ℝ) :
    ((ρ + σ) * A).trace = (ρ * A).trace + (σ * A).trace := by
  simp [Matrix.add_mul, Matrix.trace, Finset.sum_add_distrib]

/-- Homogeneity of the expectation `ρ ↦ Tr(ρ A)` in the state, used in the linearity
of the inversion formula (18). -/
public theorem trace_mul_smul (c : ℝ) (ρ A : Matrix n n ℝ) :
    ((c • ρ) * A).trace = c * (ρ * A).trace := by
  simp [Matrix.trace, Finset.mul_sum]

end StarProduct

end QatlibQuantumMeasurement.Papers.TomoPicture10

end
