module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-!
# Quantum state restoration: the two-reflection rotation algebra

Formalization of the invariant-subspace and rotation algebra of Sec. II and Sec. III B of
"Quantum state restoration and single-copy tomography" (Farhi, Gosset, Hassidim, Lutomirski,
Nagaj and Shor, arXiv:0912.3823v1).

The `d`-dimensional complex Hilbert space is `Fin d → ℂ`, with the Hermitian inner product
`vdot φ ψ = ∑ i, conj (φ i) * ψ i` (conjugate-linear in the first entry).

For unit vectors `ψ` (the verifier state, `P = |ψ⟩⟨ψ|`) and `φ` (a guess state) the file
formalizes

* the reflection `R_ψ = 2|ψ⟩⟨ψ| - I` and its companion `R_φ`: both are Hermitian, involutive
  isometries, and the plane `span{|ψ⟩, |φ⟩}` is invariant under them;
* the product `U = R_ψ R_φ` of the two reflections: its action on `|φ⟩` and `|ψ⟩`, its `2 × 2`
  coefficient matrix `Umat c` (`c = ⟨φ|ψ⟩`) with trace `2(2|c|² - 1)`, determinant `1` and
  characteristic identity `U² - 2(2|c|² - 1) U + 1 = 0` (the operator
  `W_i = (2P - I)(2Q_i - I)` of Eq. (10) acts on `span{|ψ⟩, |ψ^⊥_i⟩}` as a rotation);
* the exact powers `U^k|φ⟩ = a_k|φ⟩ + b_k|ψ⟩` and the Chebyshev recurrence
  `a_{k+2} = 2(2|c|² - 1) a_{k+1} - a_k` of the rotation by `2θ`, `cos θ = |c|`;
* the Born-rule success probability `|⟨ψ|v⟩|²` of the projective measurement of
  `P = |ψ⟩⟨ψ|`: it is preserved by `R_ψ`, it is strictly positive whenever the amplitude is
  nonzero, it does not depend on the conjugation convention, and a successful verification
  returns exactly `|ψ⟩`.

Not formalized here: the expected `χ · d` running time of Theorem 1 and the Schmidt
decomposition analysis of `F₀`, `F₁` and of `ρ_A ⊗ I/d` (Eqs. (1)-(3)), Theorem 2, the
alternating-projection and phase-estimation algorithms of Sec. III (Eqs. (9), (12), (13)) and
the Hoeffding estimates of Eq. (4).
-/

namespace QatlibQuantumMeasurement.Papers.SingleCopy09

@[expose] public section

open scoped BigOperators

variable {d : ℕ}

/-! ## Complex conjugation, inner product and squared modulus -/

/-- The complex conjugate of `z`, written out entrywise. -/
public def cconj (z : ℂ) : ℂ := ⟨z.re, -z.im⟩

@[simp] private theorem cconj_re (z : ℂ) : (cconj z).re = z.re := rfl

@[simp] private theorem cconj_im (z : ℂ) : (cconj z).im = -z.im := rfl

@[simp] private theorem cconj_zero : cconj (0 : ℂ) = 0 := by
  apply Complex.ext <;> simp [cconj]

@[simp] private theorem cconj_one : cconj (1 : ℂ) = 1 := by
  apply Complex.ext <;> simp [cconj]

@[simp] private theorem cconj_cconj (z : ℂ) : cconj (cconj z) = z := by
  apply Complex.ext <;> simp [cconj]

private theorem cconj_mul (z w : ℂ) : cconj (z * w) = cconj z * cconj w := by
  apply Complex.ext
  · simp [cconj, Complex.mul_re]
  · simp [cconj, Complex.mul_im]; ring

private theorem cconj_add (z w : ℂ) : cconj (z + w) = cconj z + cconj w := by
  apply Complex.ext
  · simp [cconj]
  · simp [cconj]; ring

private theorem cconj_sub (z w : ℂ) : cconj (z - w) = cconj z - cconj w := by
  apply Complex.ext
  · simp [cconj]
  · simp [cconj]; ring

@[simp] private theorem csub_re (z w : ℂ) : (z - w).re = z.re - w.re := rfl

@[simp] private theorem cconj_two : cconj (2 : ℂ) = 2 := by
  have h : (2 : ℂ) = 1 + 1 := by norm_num
  rw [h, cconj_add, cconj_one]

@[simp] private theorem cconj_eq_zero_iff (z : ℂ) : cconj z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have h' := congrArg cconj h
    simpa using h'
  · intro h
    rw [h, cconj_zero]

/-- `re` as an additive homomorphism, used to push real parts through sums. -/
private def reHom : ℂ →+ ℝ where
  toFun := Complex.re
  map_zero' := rfl
  map_add' := fun _ _ => rfl

/-- `im` as an additive homomorphism, used to push imaginary parts through sums. -/
private def imHom : ℂ →+ ℝ where
  toFun := Complex.im
  map_zero' := rfl
  map_add' := fun _ _ => rfl

@[simp] private theorem sum_re {ι : Type*} [Fintype ι] (f : ι → ℂ) :
    (∑ i, f i).re = ∑ i, (f i).re :=
  map_sum reHom f Finset.univ

@[simp] private theorem sum_im {ι : Type*} [Fintype ι] (f : ι → ℂ) :
    (∑ i, f i).im = ∑ i, (f i).im :=
  map_sum imHom f Finset.univ

private theorem cconj_sum {ι : Type*} [Fintype ι] (f : ι → ℂ) :
    cconj (∑ i, f i) = ∑ i, cconj (f i) := by
  apply Complex.ext
  · simp [cconj]
  · simp [cconj, Finset.sum_neg_distrib]

/-- The Hermitian inner product `⟨φ, ψ⟩ = ∑ i, conj (φ i) * ψ i`, conjugate-linear in the
first entry, on the `d`-dimensional complex Hilbert space `Fin d → ℂ`. -/
public def vdot (φ ψ : Fin d → ℂ) : ℂ := ∑ i : Fin d, cconj (φ i) * ψ i

private theorem vdot_add_right (φ u v : Fin d → ℂ) : vdot φ (u + v) = vdot φ u + vdot φ v := by
  simp only [vdot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem vdot_sub_right (φ u v : Fin d → ℂ) : vdot φ (u - v) = vdot φ u - vdot φ v := by
  simp only [vdot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private theorem vdot_smul_right (φ v : Fin d → ℂ) (c : ℂ) : vdot φ (c • v) = c * vdot φ v := by
  simp only [vdot, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

private theorem vdot_add_left (u v φ : Fin d → ℂ) : vdot (u + v) φ = vdot u φ + vdot v φ := by
  simp only [vdot, Pi.add_apply, cconj_add, add_mul, Finset.sum_add_distrib]

private theorem vdot_sub_left (u v φ : Fin d → ℂ) : vdot (u - v) φ = vdot u φ - vdot v φ := by
  simp only [vdot, Pi.sub_apply, cconj_sub, sub_mul, Finset.sum_sub_distrib]

private theorem vdot_smul_left (c : ℂ) (u φ : Fin d → ℂ) :
    vdot (c • u) φ = cconj c * vdot u φ := by
  simp only [vdot, Pi.smul_apply, smul_eq_mul, cconj_mul]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

/-- Conjugate symmetry of the Hermitian inner product: `⟨u, v⟩ = conj ⟨v, u⟩`. -/
private theorem vdot_conj_symm (u v : Fin d → ℂ) : vdot v u = cconj (vdot u v) := by
  simp only [vdot]
  rw [cconj_sum]
  exact Finset.sum_congr rfl (fun i _ => by rw [cconj_mul, cconj_cconj]; ring)

/-- The squared modulus of a complex number. -/
public def nsq (z : ℂ) : ℝ := z.re ^ 2 + z.im ^ 2

private theorem nsq_nonneg (z : ℂ) : 0 ≤ nsq z := by
  have h1 : 0 ≤ z.re ^ 2 := sq_nonneg z.re
  have h2 : 0 ≤ z.im ^ 2 := sq_nonneg z.im
  simp only [nsq]
  linarith

private theorem nsq_eq_zero_iff (z : ℂ) : nsq z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have hzre : z.re ^ 2 = 0 := by
      have h1 : 0 ≤ z.re ^ 2 := sq_nonneg z.re
      have h2 : 0 ≤ z.im ^ 2 := sq_nonneg z.im
      simp only [nsq] at h
      linarith
    have hzim : z.im ^ 2 = 0 := by
      have h1 : 0 ≤ z.re ^ 2 := sq_nonneg z.re
      have h2 : 0 ≤ z.im ^ 2 := sq_nonneg z.im
      simp only [nsq] at h
      linarith
    have hre : z.re = 0 := by
      have h' : z.re * z.re = 0 := by simpa [pow_two] using hzre
      rcases mul_eq_zero.mp h' with h'' | h''
      · exact h''
      · exact h''
    have him : z.im = 0 := by
      have h' : z.im * z.im = 0 := by simpa [pow_two] using hzim
      rcases mul_eq_zero.mp h' with h'' | h''
      · exact h''
      · exact h''
    exact Complex.ext hre him
  · intro h
    rw [h]
    simp [nsq]

private theorem nsq_pos (z : ℂ) (h : z ≠ 0) : 0 < nsq z := by
  rcases lt_or_eq_of_le (nsq_nonneg z) with hlt | heq
  · exact hlt
  · exact absurd ((nsq_eq_zero_iff z).mp heq.symm) h

private theorem nsq_cconj (z : ℂ) : nsq (cconj z) = nsq z := by
  simp only [nsq, cconj_re, cconj_im]
  ring

private theorem mul_cconj_re (z : ℂ) : (z * cconj z).re = nsq z := by
  simp only [nsq, cconj, Complex.mul_re]
  ring

private theorem mul_cconj_im (z : ℂ) : (z * cconj z).im = 0 := by
  simp only [cconj, Complex.mul_im]
  ring

/-! ## The reflection `R_ψ = 2|ψ⟩⟨ψ| - I` -/

/-- The reflection `R_ψ = 2|ψ⟩⟨ψ| - I` attached to `ψ`, evaluated on `v`:
`R_ψ v = 2⟨ψ|v⟩|ψ⟩ - |v⟩`.  This is the factor `2P - I` of the operator
`W_i = (2P - I)(2Q_i - I)` of Eq. (10) of 0912.3823v1, with `P = |ψ⟩⟨ψ|`. -/
public def refl (ψ v : Fin d → ℂ) : Fin d → ℂ := (2 * vdot ψ v) • ψ - v

/-- Sec. II of 0912.3823v1, `P = |ψ⟩⟨ψ|`, and Eq. (10): the reflection
`R_ψ = 2|ψ⟩⟨ψ| - I` in evaluation form, `R_ψ |v⟩ = 2⟨ψ|v⟩|ψ⟩ - |v⟩`. -/
public theorem refl_apply (ψ v : Fin d → ℂ) : refl ψ v = (2 * vdot ψ v) • ψ - v := rfl

/-- The overlap of `R_ψ v` with an arbitrary vector `φ`: expanding
`R_ψ v = 2⟨ψ|v⟩|ψ⟩ - |v⟩` gives `⟨φ|R_ψ v⟩ = 2⟨ψ|v⟩⟨φ|ψ⟩ - ⟨φ|v⟩`; this is the elementary
computation behind the Hermiticity and invariance lemmas below
(Sec. II and Eq. (10) of 0912.3823v1). -/
private theorem vdot_refl_eq (φ ψ v : Fin d → ℂ) :
    vdot φ (refl ψ v) = 2 * vdot ψ v * vdot φ ψ - vdot φ v := by
  rw [refl_apply, vdot_sub_right, vdot_smul_right]

/-- A unit vector is fixed by its own reflection: `R_ψ|ψ⟩ = |ψ⟩`.  This is the algebraic form
of the statement of Sec. II of 0912.3823v1 that a state which passes the verification with
`P = |ψ⟩⟨ψ|` is returned undamaged. -/
public theorem refl_self (ψ : Fin d → ℂ) (hψ : vdot ψ ψ = 1) : refl ψ ψ = ψ := by
  rw [refl_apply, hψ, mul_one]
  rw [show (2 : ℂ) = 1 + 1 from by norm_num, add_smul, one_smul, add_sub_cancel_left]

/-- The reflection `R_ψ` preserves the verification amplitude: `⟨ψ|R_ψ v⟩ = ⟨ψ|v⟩`.  Hence the
probability `|⟨ψ|v⟩|²` of the outcome `1` of the projective measurement of `P = |ψ⟩⟨ψ|`
(Sec. II of 0912.3823v1) is unchanged by the reflection. -/
public theorem refl_preserves_overlap (ψ v : Fin d → ℂ) (hψ : vdot ψ ψ = 1) :
    vdot ψ (refl ψ v) = vdot ψ v := by
  rw [refl_apply, vdot_sub_right, vdot_smul_right, hψ]
  ring

/-- Each factor `2P - I` of Eq. (10) of 0912.3823v1 is an involution: `R_ψ ∘ R_ψ = 1`. -/
public theorem refl_involutive (ψ v : Fin d → ℂ) (hψ : vdot ψ ψ = 1) :
    refl ψ (refl ψ v) = v := by
  rw [refl_apply, refl_preserves_overlap ψ v hψ, refl_apply, sub_sub_cancel]

/-- `R_ψ = 2|ψ⟩⟨ψ| - I` is Hermitian (self-adjoint) with respect to the inner product `vdot`:
`⟨R_ψ u, v⟩ = ⟨u, R_ψ v⟩`.  This is the Hermiticity of the factors `2P - I` and `2Q_i - I` of
the two-reflection product `W_i = (2P - I)(2Q_i - I)` of Eq. (10) of 0912.3823v1. -/
public theorem refl_hermitian (ψ u v : Fin d → ℂ) :
    vdot (refl ψ u) v = vdot u (refl ψ v) := by
  rw [refl_apply, refl_apply, vdot_sub_left, vdot_smul_left, vdot_sub_right, vdot_smul_right]
  rw [cconj_mul, cconj_two, vdot_conj_symm ψ u]
  ring

/-- `R_ψ = 2|ψ⟩⟨ψ| - I` is unitary: it preserves the Hermitian inner product,
`⟨R_ψ v, R_ψ w⟩ = ⟨v, w⟩`.  Together with `refl_hermitian` this makes `R_ψ` a Hermitian
unitary involution, i.e. a reflection in the sense of the factors `2P - I` of Eq. (10) of
0912.3823v1. -/
public theorem refl_isometry (ψ v w : Fin d → ℂ) (hψ : vdot ψ ψ = 1) :
    vdot (refl ψ v) (refl ψ w) = vdot v w := by
  rw [refl_hermitian ψ v (refl ψ w), refl_involutive ψ w hψ]

/-- Invariance of the plane `span{|ψ⟩, |φ⟩}` under `R_ψ`: on a combination
`a|ψ⟩ + b|φ⟩` the reflection acts as
`a|ψ⟩ + b|φ⟩ ↦ (a + 2b⟨ψ|φ⟩)|ψ⟩ - b|φ⟩`.  This is the two-dimensional invariant subspace
`S_i = span{|ψ⟩, |ψ^⊥_i⟩}` of Eqs. (5)-(7) and (10) of 0912.3823v1. -/
public theorem refl_reflects_span (ψ φ : Fin d → ℂ) (hψ : vdot ψ ψ = 1) (a b : ℂ) :
    refl ψ (a • ψ + b • φ) = (a + 2 * b * vdot ψ φ) • ψ + (-b) • φ := by
  rw [refl_apply, vdot_add_right, vdot_smul_right, vdot_smul_right, hψ]
  funext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_one]
  ring

/-- Invariance of the plane `span{|ψ⟩, |φ⟩}` under `R_φ`: on a combination
`a|ψ⟩ + b|φ⟩` the reflection acts as
`a|ψ⟩ + b|φ⟩ ↦ -a|ψ⟩ + (2a⟨φ|ψ⟩ + b)|φ⟩`, the companion of `refl_reflects_span` for the
second reflection of the product `U = R_ψ R_φ` (Eq. (10) of 0912.3823v1). -/
public theorem refl_phi_reflects_span (ψ φ : Fin d → ℂ) (hφ : vdot φ φ = 1) (a b : ℂ) :
    refl φ (a • ψ + b • φ) = (-a) • ψ + (2 * a * vdot φ ψ + b) • φ := by
  rw [refl_apply, vdot_add_right, vdot_smul_right, vdot_smul_right, hφ, mul_one]
  funext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-! ## The product `U = R_ψ R_φ` of the two reflections -/

/-- The product `U = R_ψ R_φ` of the two reflections, the operator
`W_i = (2P - I)(2Q_i - I)` of Eq. (10) of 0912.3823v1, evaluated on a vector. -/
public def U (ψ φ : Fin d → ℂ) : (Fin d → ℂ) → (Fin d → ℂ) := fun v => refl ψ (refl φ v)

/-- Eq. (10) of 0912.3823v1 on the guess state: with `c = ⟨φ|ψ⟩`,
`U|φ⟩ = R_ψ|φ⟩ = 2c̄|ψ⟩ - |φ⟩`, where `c̄ = conj c = ⟨ψ|φ⟩`. -/
public theorem U_phi (ψ φ : Fin d → ℂ) (hφ : vdot φ φ = 1) :
    U ψ φ φ = (2 * cconj (vdot φ ψ)) • ψ - φ := by
  rw [show U ψ φ φ = refl ψ (refl φ φ) from rfl, refl_self φ hφ, refl_apply,
    vdot_conj_symm φ ψ]

/-- Eq. (10) of 0912.3823v1 on the verifier state: with `c = ⟨φ|ψ⟩`,
`U|ψ⟩ = 2c|ψ⟩ - |φ⟩` reflected, i.e.
`U|ψ⟩ = -2c|φ⟩ + (4|c|² - 1)|ψ⟩`. -/
public theorem U_psi (ψ φ : Fin d → ℂ) (hψ : vdot ψ ψ = 1) :
    U ψ φ ψ = (-(2 * vdot φ ψ)) • φ + (4 * vdot φ ψ * cconj (vdot φ ψ) - 1) • ψ := by
  rw [show U ψ φ ψ = refl ψ (refl φ ψ) from rfl]
  rw [refl_apply]
  rw [vdot_refl_eq]
  rw [hψ, vdot_conj_symm φ ψ]
  rw [refl_apply]
  funext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Action of `U = R_ψ R_φ` on the invariant plane (Eq. (10) of 0912.3823v1): for unit `φ`,
`ψ` and `c = ⟨φ|ψ⟩`,
`U(a|φ⟩ + b|ψ⟩) = (-a - 2bc)|φ⟩ + (2c̄ a + (4c c̄ - 1) b)|ψ⟩`,
i.e. `U` acts on coefficient pairs by the `2 × 2` matrix `Umat c`. -/
public theorem U_apply_combo (ψ φ : Fin d → ℂ) (hφ : vdot φ φ = 1) (hψ : vdot ψ ψ = 1)
    (a b : ℂ) :
    U ψ φ (a • φ + b • ψ)
      = (-a - 2 * b * vdot φ ψ) • φ
        + (2 * cconj (vdot φ ψ) * a + (4 * vdot φ ψ * cconj (vdot φ ψ) - 1) * b) • ψ := by
  rw [show U ψ φ (a • φ + b • ψ) = refl ψ (refl φ (a • φ + b • ψ)) from rfl]
  rw [refl_apply]
  rw [vdot_refl_eq]
  rw [vdot_add_right, vdot_smul_right, vdot_smul_right, hφ]
  rw [vdot_add_right, vdot_smul_right, vdot_smul_right, hψ]
  rw [vdot_conj_symm φ ψ]
  rw [refl_apply, vdot_add_right, vdot_smul_right, vdot_smul_right, hφ]
  funext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_one]
  ring

/-- The rotation-angle identity of Eq. (8) and Eq. (10) of 0912.3823v1: the overlap of
`U|φ⟩` with `|φ⟩` is `2|c|² - 1` where `c = ⟨φ|ψ⟩`.  With `cos θ = |c|` this is
`cos 2θ`, so that `U` rotates the plane by the doubled principal angle `2θ`, in agreement
with `W_i = e^{-2iθ_i σ_y}` on `S_i`. -/
public theorem U_overlap_phi (ψ φ : Fin d → ℂ) (hφ : vdot φ φ = 1) :
    vdot φ (U ψ φ φ) = 2 * (vdot φ ψ * cconj (vdot φ ψ)) - 1 := by
  rw [U_phi ψ φ hφ, vdot_sub_right, vdot_smul_right, hφ]
  ring

/-! ## The `2 × 2` coefficient matrix, its trace and eigenvalues -/

/-- The `2 × 2` coefficient matrix of `U = R_ψ R_φ` in the (not necessarily orthonormal)
basis `(|φ⟩, |ψ⟩)`, with `c = ⟨φ|ψ⟩`:
`!![-1, -2c; 2c̄, 4cc̄ - 1]`.  By `U_apply_combo`, `U` maps the coefficient pair `(a, b)` of
`a|φ⟩ + b|ψ⟩` to `(a, b)` multiplied by this matrix (Eq. (10) of 0912.3823v1). -/
public def Umat (c : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![(-1 : ℂ), -(2 * c)], ![2 * cconj c, 4 * c * cconj c - 1]]

/-- Trace identity for the two-reflection product `W_i = (2P - I)(2Q_i - I)` of Eq. (10) of
0912.3823v1: the trace of its coefficient matrix on the invariant plane is
`2(2|c|² - 1) = 2 cos 2θ`, i.e. the sum of the two eigenvalues is `2 cos 2θ`. -/
public theorem Umat_trace (c : ℂ) :
    (Umat c).trace = 2 * (2 * (c * cconj c) - 1) := by
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Umat]
  ring

/-- The coefficient matrix of `U = R_ψ R_φ` has determinant one (Eq. (10) of 0912.3823v1):
`U` restricted to the plane is a rotation, so the product of the two eigenvalues is `1` and
the eigenvalues are `2|c|² - 1 ± i·2|c|√(1 - |c|²) = e^{±2iθ}` with `cos θ = |c|`. -/
public theorem Umat_det (c : ℂ) : (Umat c).det = 1 := by
  rw [Matrix.det_fin_two]
  simp [Umat]
  ring

/-- Cayley–Hamilton form of the eigenvalue identity (Eq. (10)-(11) of 0912.3823v1): the
coefficient matrix of `U = R_ψ R_φ` satisfies
`U² - 2(2|c|² - 1)U + 1 = 0`, the characteristic polynomial of a rotation by `2θ` with
`cos θ = |c|`; this is the algebraic source of the Chebyshev recurrence for the powers. -/
public theorem Umat_mul_self (c : ℂ) :
    Umat c * Umat c = (2 * (2 * (c * cconj c) - 1)) • Umat c - 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Umat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply] <;>
    ring

/-! ## Exact powers `U^k|φ⟩ = a_k|φ⟩ + b_k|ψ⟩` -/

/-- The coefficient pair `(a_k, b_k)` of the exact power `U^k|φ⟩ = a_k|φ⟩ + b_k|ψ⟩`.  The
recurrence is the one induced by the coefficient matrix of `U` (Eq. (10) of 0912.3823v1):
`a_{k+1} = -a_k - 2b_k c`, `b_{k+1} = 2c̄ a_k + (4cc̄ - 1)b_k`, with `a_0 = 1`, `b_0 = 0`. -/
public def coeffPair (c : ℂ) : ℕ → ℂ × ℂ
  | 0 => (1, 0)
  | k + 1 =>
      (-(coeffPair c k).1 - 2 * (coeffPair c k).2 * c,
        2 * cconj c * (coeffPair c k).1 + (4 * c * cconj c - 1) * (coeffPair c k).2)

/-- First coefficient `a_k` of the exact power `U^k|φ⟩ = a_k|φ⟩ + b_k|ψ⟩`
(Eq. (10) of 0912.3823v1). -/
public def coeffA (c : ℂ) (k : ℕ) : ℂ := (coeffPair c k).1

/-- Second coefficient `b_k` of the exact power `U^k|φ⟩ = a_k|φ⟩ + b_k|ψ⟩`
(Eq. (10) of 0912.3823v1). -/
public def coeffB (c : ℂ) (k : ℕ) : ℂ := (coeffPair c k).2

@[simp] private theorem coeffA_zero (c : ℂ) : coeffA c 0 = 1 := rfl

@[simp] private theorem coeffB_zero (c : ℂ) : coeffB c 0 = 0 := rfl

private theorem coeffA_succ (c : ℂ) (k : ℕ) :
    coeffA c (k + 1) = -coeffA c k - 2 * coeffB c k * c := rfl

private theorem coeffB_succ (c : ℂ) (k : ℕ) :
    coeffB c (k + 1) = 2 * cconj c * coeffA c k + (4 * c * cconj c - 1) * coeffB c k := rfl

/-- The state `U^k|φ⟩` after `k` applications of `U = R_ψ R_φ` to `|φ⟩`
(Eq. (10) of 0912.3823v1). -/
public def iterState (ψ φ : Fin d → ℂ) : ℕ → (Fin d → ℂ)
  | 0 => φ
  | k + 1 => U ψ φ (iterState ψ φ k)

/-- Exact powers of the two-reflection product (Eq. (10) of 0912.3823v1): for unit `ψ`, `φ`
and `c = ⟨φ|ψ⟩`, the `k`-fold application of `U = R_ψ R_φ` to `|φ⟩` is the explicit
two-term recurrence `U^k|φ⟩ = a_k|φ⟩ + b_k|ψ⟩`, with `(a_k, b_k)` given by `coeffPair c`. -/
public theorem iterState_formula (ψ φ : Fin d → ℂ) (hφ : vdot φ φ = 1)
    (hψ : vdot ψ ψ = 1) (k : ℕ) :
    iterState ψ φ k = coeffA (vdot φ ψ) k • φ + coeffB (vdot φ ψ) k • ψ := by
  induction k with
  | zero =>
      rw [show iterState ψ φ 0 = φ from rfl]
      simp
  | succ k ih =>
      rw [show iterState ψ φ (k + 1) = U ψ φ (iterState ψ φ k) from rfl, ih,
        coeffA_succ, coeffB_succ]
      exact U_apply_combo ψ φ hφ hψ (coeffA (vdot φ ψ) k) (coeffB (vdot φ ψ) k)

/-- Chebyshev (rotation) recurrence for the first coefficient of the exact powers
(Eq. (10) of 0912.3823v1): with `cos 2θ = 2|c|² - 1`,
`a_{k+2} = 2 cos 2θ · a_{k+1} - a_k`, the Chebyshev recurrence
`T_{k+2}(x) = 2x T_{k+1}(x) - T_k(x)` at `x = 2|c|² - 1`. -/
public theorem coeffA_chebyshev (c : ℂ) (k : ℕ) :
    coeffA c (k + 1 + 1) = 2 * (2 * (c * cconj c) - 1) * coeffA c (k + 1) - coeffA c k := by
  simp only [coeffA_succ, coeffB_succ]
  ring

/-- Chebyshev (rotation) recurrence for the second coefficient of the exact powers
(Eq. (10) of 0912.3823v1): with `cos 2θ = 2|c|² - 1`,
`b_{k+2} = 2 cos 2θ · b_{k+1} - b_k`. -/
public theorem coeffB_chebyshev (c : ℂ) (k : ℕ) :
    coeffB c (k + 1 + 1) = 2 * (2 * (c * cconj c) - 1) * coeffB c (k + 1) - coeffB c k := by
  simp only [coeffA_succ, coeffB_succ]
  ring

/-! ## The state-restoration overlap bound -/

/-- The action `|ψ⟩⟨ψ| v = ⟨ψ|v⟩|ψ⟩` of the verifier projector `P = |ψ⟩⟨ψ|` of Sec. II of
0912.3823v1. -/
public def projApply (ψ v : Fin d → ℂ) : Fin d → ℂ := (vdot ψ v) • ψ

/-- State restoration, Eq. (2)-(3) region of Sec. II of 0912.3823v1: after a successful
projective measurement of `P = |ψ⟩⟨ψ|`, the (renormalized) post-measurement state is exactly
`|ψ⟩`, i.e. `⟨ψ|v⟩⁻¹ • P|v⟩ = |ψ⟩` whenever `⟨ψ|v⟩ ≠ 0`. -/
public theorem projApply_normalized (ψ v : Fin d → ℂ) (h : vdot ψ v ≠ 0) :
    (vdot ψ v)⁻¹ • projApply ψ v = ψ := by
  rw [projApply, smul_smul, inv_mul_cancel₀ h, one_smul]

/-- The Born-rule success probability `|⟨ψ|v⟩|²` of the projective measurement of
`P = |ψ⟩⟨ψ|` is unchanged by the reflection `R_ψ` (Sec. II of 0912.3823v1, where the failed
branch of the algorithm re-applies `2P - I` before repeating the attempt). -/
public theorem restoration_probability_invariant (ψ v : Fin d → ℂ) (hψ : vdot ψ ψ = 1) :
    nsq (vdot ψ (refl ψ v)) = nsq (vdot ψ v) := by
  rw [refl_preserves_overlap ψ v hψ]

/-- State-restoration lower bound of Sec. II of 0912.3823v1: the probability `|⟨ψ|v⟩|²` of
obtaining the outcome `1` when measuring `P = |ψ⟩⟨ψ|` on `|v⟩` is strictly positive whenever
the amplitude `⟨ψ|v⟩` is nonzero.  This is the per-attempt success probability `1/(χ d)` of
the running-time analysis of Theorem 1 (the `χ · d` value itself is not formalized here). -/
public theorem restoration_probability_pos (ψ v : Fin d → ℂ) (h : vdot ψ v ≠ 0) :
    0 < nsq (vdot ψ v) :=
  nsq_pos (vdot ψ v) h

/-- The success probability is insensitive to the conjugation convention:
`|⟨ψ|φ⟩|² = |⟨φ|ψ⟩|²`, as used when comparing the amplitude `q_i = ⟨ψ|Q_i|ψ⟩` of Eq. (8) of
0912.3823v1 with `|⟨v_i|ψ⟩|²`. -/
public theorem restoration_probability_symmetric (ψ φ : Fin d → ℂ) :
    nsq (vdot ψ φ) = nsq (vdot φ ψ) := by
  rw [vdot_conj_symm φ ψ]
  exact nsq_cconj (vdot φ ψ)

end
