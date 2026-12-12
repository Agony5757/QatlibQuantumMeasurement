module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Matrix-frame secants and tangent Rayleigh quotients

Equations (1.1), (4.1), (C.4)–(C.5) of arXiv:2109.14522v1. The final
reduction to a spectral minimum takes diagonal coordinates covering the
polarized directions as data. The construction of those coordinates from
unitary charts in Theorem 4.6(viii) is a separate geometric obligation.
-/

@[expose] public section

open scoped Matrix

namespace QatlibQuantumMeasurement.Papers.FrameLip21

variable {n r m : ℕ}

/-- A matrix representing a point of the right-unitary quotient. -/
public abbrev Factor (n r : ℕ) := Matrix (Fin n) (Fin r) ℂ

/-- The positive semidefinite image of the quotient factor. -/
public noncomputable def lift (X : Factor n r) : Factor n n := X * Xᴴ

/-- The real trace measurements evaluated on a Hermitian difference. -/
public noncomputable def readout (A : Fin m → Factor n n) (W : Factor n n) (j : Fin m) :
    ℝ := ((A j)ᴴ * W).trace.re

/-- The nonlinear frame map in Eq. (1.1). -/
public noncomputable def beta (A : Fin m → Factor n n) (X : Factor n r) :=
  readout A (lift X)

/-- Squared Frobenius displacement of two lifted factors. -/
public noncomputable def frobSq (W : Factor n n) : ℝ :=
  ∑ i, ∑ j, Complex.normSq (W i j)

/-- Sum of squared frame readings of one Hermitian direction. -/
public noncomputable def energy (A : Fin m → Factor n n) (W : Factor n n) : ℝ :=
  ∑ j, (readout A W j) ^ 2

/-- The differential of the quotient lift, including rank-deficient factors. -/
public noncomputable def tangent (Z V : Factor n r) : Factor n n := Z * Vᴴ + V * Zᴴ

/-- The matrix observations are independent of the right-unitary representative. -/
public theorem beta_invariant (A : Fin m → Factor n n) (X : Factor n r)
    (U : Factor r r) (h : U * Uᴴ = 1) : beta A (X * U) = beta A X := by
  simp only [beta, lift, Matrix.conjTranspose_mul, ← Matrix.mul_assoc,
    Matrix.mul_assoc X U Uᴴ, h, Matrix.mul_one]

/-- The squared difference of the nonlinear data is a linear-frame energy
evaluated on the secant between the lifted factors. -/
public theorem beta_energy (A : Fin m → Factor n n) (X Y : Factor n r) :
    (∑ j, (beta A X j - beta A Y j) ^ 2) = energy A (lift X - lift Y) := by
  simp [energy, beta, readout, Matrix.mul_sub, Matrix.trace_sub]

/-- The change of variables in Appendix C.2 turns every secant into a tangent. -/
public theorem midpoint (X Y : Factor n r) :
    tangent ((1 / 2 : ℝ) • (X + Y)) (X - Y) = lift X - lift Y := by
  simp only [tangent, lift, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_add, star_trivial, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Complex.real_smul]
  push_cast
  ring

/-- The inverse construction realizes every polarized direction by two factors
with the original column budget. -/
public theorem offset (Z V : Factor n r) :
    lift (Z + (1 / 2 : ℝ) • V) - lift (Z - (1 / 2 : ℝ) • V) = tangent Z V := by
  rw [← midpoint]
  have h₁ : (1 / 2 : ℝ) • (Z + (1 / 2 : ℝ) • V + (Z - (1 / 2 : ℝ) • V)) = Z := by
    rw [add_add_sub_cancel, ← two_smul ℝ Z, smul_smul]
    norm_num
  have h₂ : Z + (1 / 2 : ℝ) • V - (Z - (1 / 2 : ℝ) • V) = V := by
    rw [add_sub_sub_cancel, ← two_smul ℝ, smul_smul]
    norm_num
  rw [h₁, h₂]

/-- The squared global lower Lipschitz inequality, without a zero-denominator case. -/
public def lower (r : ℕ) (A : Fin m → Factor n n) (a : ℝ) : Prop :=
  ∀ X Y : Factor n r,
    a * frobSq (lift X - lift Y) ≤ ∑ j, (beta A X j - beta A Y j) ^ 2

/-- The two problems in Eqs. (C.4)–(C.5) have exactly the same lower bounds. -/
public theorem lower_iff (A : Fin m → Factor n n) (a : ℝ) :
    lower r A a ↔ ∀ Z V : Factor n r, a * frobSq (tangent Z V) ≤ energy A (tangent Z V) := by
  constructor
  · intro h Z V
    have h' := h (Z + (1 / 2 : ℝ) • V) (Z - (1 / 2 : ℝ) • V)
    rwa [beta_energy, offset] at h'
  · intro h X Y
    rw [beta_energy, ← midpoint]
    exact h _ _

/-- For diagonal isometric coordinates covering exactly the tangent directions,
the global lower constants are the common lower bounds of the chart spectra. -/
public theorem spectral_lower {U : Type*} {k : ℕ} (A : Fin m → Factor n n) (a : ℝ)
    (chart : U → (Fin k → ℝ) → Factor n n) (eigen : U → Fin k → ℝ)
    (hcover : ∀ Z V : Factor n r, ∃ u x, tangent Z V = chart u x)
    (hrealize : ∀ u x, ∃ Z V : Factor n r, chart u x = tangent Z V)
    (hiso : ∀ u x, frobSq (chart u x) = ∑ i, (x i) ^ 2)
    (hdiag : ∀ u x, energy A (chart u x) = ∑ i, eigen u i * (x i) ^ 2) :
    lower r A a ↔ ∀ u i, a ≤ eigen u i := by
  rw [lower_iff]
  constructor
  · intro h u i
    let x : Fin k → ℝ := fun j => if j = i then 1 else 0
    obtain ⟨Z, V, hz⟩ := hrealize u x
    have h' := h Z V
    rw [← hz, hiso, hdiag] at h'
    simpa [x, ite_pow, mul_ite] using h'
  · intro h Z V
    obtain ⟨u, x, hx⟩ := hcover Z V
    rw [hx, hiso, hdiag, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h u i) (sq_nonneg _)

/-- If the family of diagonal coordinates attains a least eigenvalue, that
value is the optimal squared lower constant, including a possible zero. -/
public theorem optimal_lower {U : Type*} {k : ℕ} (A : Fin m → Factor n n)
    (chart : U → (Fin k → ℝ) → Factor n n) (eigen : U → Fin k → ℝ)
    (hcover : ∀ Z V : Factor n r, ∃ u x, tangent Z V = chart u x)
    (hrealize : ∀ u x, ∃ Z V : Factor n r, chart u x = tangent Z V)
    (hiso : ∀ u x, frobSq (chart u x) = ∑ i, (x i) ^ 2)
    (hdiag : ∀ u x, energy A (chart u x) = ∑ i, eigen u i * (x i) ^ 2)
    (u₀ : U) (i₀ : Fin k) (hmin : ∀ u i, eigen u₀ i₀ ≤ eigen u i) :
    IsGreatest {a | lower r A a} (eigen u₀ i₀) := by
  have h := fun a => spectral_lower A a chart eigen hcover hrealize hiso hdiag
  exact ⟨(h _).mpr hmin, fun _ ha => (h _).mp ha u₀ i₀⟩

/-- A positive squared lower bound makes the lifted matrix identifiable. -/
public theorem lift_identified (A : Fin m → Factor n n) {a : ℝ}
    (ha : 0 < a) (hl : lower r A a) (X Y : Factor n r) (h : beta A X = beta A Y) :
    lift X = lift Y := by
  have hbound := hl X Y
  rw [h] at hbound
  simp at hbound
  by_contra hne
  obtain ⟨i, j, hij⟩ : ∃ i j, lift X i j ≠ lift Y i j := by
    by_contra! heq
    exact hne (Matrix.ext heq)
  have hpos : 0 < frobSq (lift X - lift Y) := by
    unfold frobSq
    refine Finset.sum_pos' (fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _) ?_
    refine ⟨i, Finset.mem_univ _, Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _) ?_⟩
    exact ⟨j, Finset.mem_univ _, Complex.normSq_pos.mpr (sub_ne_zero.mpr hij)⟩
  exact (not_lt_of_ge hbound) (mul_pos ha hpos)

end QatlibQuantumMeasurement.Papers.FrameLip21
