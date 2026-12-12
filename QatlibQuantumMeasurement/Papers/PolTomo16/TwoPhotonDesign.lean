module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Two-photon rank of the six-detector polarization tomograph

arXiv:1605.08287v1, Eqs. (2), (5)–(7) and Table I.
-/

namespace QatlibQuantumMeasurement.Papers.PolTomo16

open Matrix
open scoped Matrix

/-- Coordinates of a Hermitian qutrit matrix in the two-photon polarization basis. -/
public structure Parameters where
  d₀ : ℝ
  d₁ : ℝ
  d₂ : ℝ
  x₀₁ : ℝ
  y₀₁ : ℝ
  x₀₂ : ℝ
  y₀₂ : ℝ
  x₁₂ : ℝ
  y₁₂ : ℝ

/-- Hermitian basis matrix with the diagonal and off-diagonal entries retained. -/
public def density (a : Parameters) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![a.d₀, ⟨a.x₀₁,a.y₀₁⟩, ⟨a.x₀₂,a.y₀₂⟩;
     ⟨a.x₀₁,-a.y₀₁⟩, a.d₁, ⟨a.x₁₂,a.y₁₂⟩;
     ⟨a.x₀₂,-a.y₀₂⟩, ⟨a.x₁₂,-a.y₁₂⟩, a.d₂]

/-- Horizontal coefficients of the six Eq. (6) creation factors. -/
public def horizontal : Fin 6 → ℂ := ![0, 1, 1, -1, 1, -1]
/-- Vertical coefficients of the same creation factors. -/
public def vertical : Fin 6 → ℂ := ![1, 0, 1, 1, Complex.I, Complex.I]

/-- Coefficients of the two selected Eq. (6) creation factors as a
homogeneous degree-two polynomial in H and V. -/
public def event (i j : Fin 6) : Fin 3 → ℂ :=
  ![horizontal i * horizontal j, horizontal i * vertical j + vertical i * horizontal j,
    vertical i * vertical j]

/-- The actual Born quadratic of Eq. (2) without event normalization. -/
public def quadratic (a : Parameters) (z : Fin 3 → ℂ) : ℝ :=
  (star z ⬝ᵥ (density a *ᵥ z)).re

/-- The Born quadratic is the linear system row on the nine Hermitian coordinates. -/
public theorem quadratic_eq (a : Parameters) (z : Fin 3 → ℂ) :
    quadratic a z =
      Complex.normSq (z 0) * a.d₀ + Complex.normSq (z 1) * a.d₁ +
      Complex.normSq (z 2) * a.d₂ +
      2 * ((star (z 0) * z 1).re * a.x₀₁ - (star (z 0) * z 1).im * a.y₀₁ +
           (star (z 0) * z 2).re * a.x₀₂ - (star (z 0) * z 2).im * a.y₀₂ +
           (star (z 1) * z 2).re * a.x₁₂ - (star (z 1) * z 2).im * a.y₁₂) := by
  simp [quadratic, density, dotProduct, Matrix.mulVec, Fin.sum_univ_succ,
    Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
  ring

/-- The coincidence Born quadratic form in factorial-rescaled coordinates. -/
public def reading (a : Parameters) (i j : Fin 6) : ℝ := quadratic a (event i j)

/-- Nine actual detector pairs from the twenty-one two-photon events suffice.
This proves the (N=2) full-rank case discussed by Eq. (7) and Table I. -/
public theorem nine_pairs_complete (a b : Parameters)
    (p00 : reading a 0 0 = reading b 0 0)
    (p01 : reading a 0 1 = reading b 0 1)
    (p02 : reading a 0 2 = reading b 0 2)
    (p04 : reading a 0 4 = reading b 0 4)
    (p11 : reading a 1 1 = reading b 1 1)
    (p12 : reading a 1 2 = reading b 1 2)
    (p14 : reading a 1 4 = reading b 1 4)
    (p22 : reading a 2 2 = reading b 2 2)
    (p24 : reading a 2 4 = reading b 2 4) : a = b := by
  simp [reading, quadratic_eq, event, horizontal, vertical, Complex.normSq_apply, Complex.mul_re,
    Complex.mul_im] at p00 p01 p02 p04 p11 p12 p14 p22 p24
  cases a
  cases b
  congr 1 <;> linarith

/-- Fock normalization rescales the extreme components by `r = √2`,
leaving the one-H one-V component fixed. -/
public def factorialScale (r : ℝ) (a : Parameters) : Parameters :=
  ⟨r ^ 2 * a.d₀, a.d₁, r ^ 2 * a.d₂,
    r * a.x₀₁, r * a.y₀₁, r ^ 2 * a.x₀₂, r ^ 2 * a.y₀₂,
    r * a.x₁₂, r * a.y₁₂⟩

/-- Moving the Fock factors from the event vector to the state leaves
the physical coincidence Born value unchanged. -/
public theorem fock_reading_eq (r : ℝ) (a : Parameters) (i j : Fin 6) :
    quadratic a ![(r : ℂ) * event i j 0, event i j 1, (r : ℂ) * event i j 2] =
      reading (factorialScale r a) i j := by
  simp [reading, factorialScale, quadratic_eq, Complex.mul_re, Complex.mul_im,
    Complex.normSq_apply]
  ring

/-- Nonzero Fock factors preserve all density parameters. -/
public theorem factorialScale_injective {r : ℝ} (hr : r ≠ 0) :
    Function.Injective (factorialScale r) := by
  intro a b hscale
  cases a
  cases b
  simp [factorialScale, mul_eq_mul_left_iff, hr, pow_ne_zero 2 hr] at hscale
  aesop

/-- All ideal two-photon coincidence probabilities determine every density
entry. The positive event-normalization factors may differ by detector pair. -/
public theorem fock_readings_injective (normalization : Fin 6 → Fin 6 → ℝ)
    (hnorm : ∀ i j, 0 < normalization i j) :
    Function.Injective (fun (a : Parameters) (i j : Fin 6) =>
      quadratic a ![(Real.sqrt 2 : ℂ) * event i j 0, event i j 1,
        (Real.sqrt 2 : ℂ) * event i j 2] / normalization i j) := by
  intro a b same
  have h (i j : Fin 6) : reading (factorialScale (Real.sqrt 2) a) i j =
      reading (factorialScale (Real.sqrt 2) b) i j := by
    have hij := congrFun (congrFun same i) j
    simp only [fock_reading_eq] at hij
    exact (div_left_inj' (ne_of_gt (hnorm i j))).mp hij
  exact factorialScale_injective (Real.sqrt_ne_zero'.mpr (by norm_num))
    (nine_pairs_complete _ _ (h 0 0) (h 0 1) (h 0 2) (h 0 4) (h 1 1)
      (h 1 2) (h 1 4) (h 2 2) (h 2 4))

end QatlibQuantumMeasurement.Papers.PolTomo16
