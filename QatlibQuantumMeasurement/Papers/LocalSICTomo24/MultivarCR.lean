module

public import QatlibQuantumMeasurement.Papers.LocalSICTomo24.SICStatistics
public import QatlibQuantumMeasurement.Papers.LocalSICTomo24.WeightedFisher
public import QatlibQuantumMeasurement.Papers.LocalSICTomo24.SupportScore
public import QatlibQuantumMeasurement.Papers.LocalSICTomo24.TotalRisk
public import Mathlib.LinearAlgebra.Matrix.Hermitian

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.LocalSICTomo24

open Filter Matrix WithLp
open scoped Topology ComplexConjugate

/-- The finite quantum state matrix indexed by words of N qubits. -/
abbrev WordMatrix (N : ℕ) := Matrix (Fin N → Bool) (Fin N → Bool) ℂ

/-- The outcome law along a coordinate slice through the base parameter. -/
noncomputable def sicAxisProb {N : ℕ} {J : Type*} [DecidableEq J]
    (ρ : (J → ℝ) → WordMatrix N) (θ : J → ℝ) (j : J) (w : Fin N → Fin 4) (t : ℝ) : ℝ :=
  sicBornWeight (ρ (Function.update θ j t)) w

/-- The coordinate log scores, with value zero outside the base support. -/
noncomputable def sicScores {N : ℕ} {J : Type*} (ρ : (J → ℝ) → WordMatrix N)
    (θ : J → ℝ) (dp : (Fin N → Fin 4) → J → ℝ) (w : Fin N → Fin 4) (j : J) : ℝ :=
  supportScore (sicBornWeight (ρ θ) w) (dp w j)

/-- The contrast term in the Cramér–Rao bound using the Fisher pseudoinverse. -/
noncomputable def fisherContrast {W J : Type*} [Fintype W] [Fintype J] [DecidableEq J]
    (p : W → ℝ) (score : W → J → ℝ) (g : J → ℝ) : ℝ :=
  inner ℝ (toLp 2 g) (gramPseudoInv (weightedScores p score).toEuclideanLin (toLp 2 g))

/-- A locally unbiased contrast estimated from the actual product SIC law
satisfies the finite multiparameter Cramér–Rao bound. Coordinate slices
are locally nonnegative and can contain outcomes of zero base probability. -/
theorem sicBorn_contrastCR {N : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    (ρ : (J → ℝ) → WordMatrix N) (θ : J → ℝ)
    (dp : (Fin N → Fin 4) → J → ℝ) (v : (Fin N → Fin 4) → ℝ)
    (f : (J → ℝ) → ℝ) (g : J → ℝ)
    (hp0 : ∀ w, 0 ≤ sicBornWeight (ρ θ) w)
    (htr : ∀ j, ∀ᶠ t in 𝓝 (θ j), (ρ (Function.update θ j t)).trace.re ≠ 0)
    (hp : ∀ j w, ∀ᶠ t in 𝓝 (θ j), 0 ≤ sicAxisProb ρ θ j w t)
    (hd : ∀ j w, HasDerivAt (sicAxisProb ρ θ j w) (dp w j) (θ j))
    (hf : ∀ j, HasDerivAt (fun t => f (Function.update θ j t)) (g j) (θ j))
    (hu : ∀ j, (fun t => ∑ w, v w * sicAxisProb ρ θ j w t) =ᶠ[𝓝 (θ j)]
      fun t => f (Function.update θ j t)) :
    fisherContrast (sicBornWeight (ρ θ)) (sicScores ρ θ dp) g ≤
      ∑ w, sicBornWeight (ρ θ) w * (v w - f θ) ^ 2 := by
  apply weightedFisher_contrast _ _ _ _ hp0
  intro j
  have hn : (fun t => ∑ w, sicAxisProb ρ θ j w t) =ᶠ[𝓝 (θ j)] fun _ => 1 :=
    (htr j).mono fun t h => sum_sicBornWeight _ h
  simpa [sicAxisProb, sicScores, Function.update_eq_self] using
    supportScore_moment (sicAxisProb ρ θ j) (fun w => dp w j) v
      (fun t => f (Function.update θ j t)) (g j) (θ j) (hd j) (hp j) hn (hu j) (hf j)

/-- Select the real or imaginary coordinate of a complex matrix entry. -/
def entryPart (b : Bool) (z : ℂ) : ℝ := if b then z.re else z.im

/-- The squared complex deviation splits into the two squared real
coordinate deviations without any cross terms. -/
theorem sum_entryPart_sq (a b : ℂ) :
    (∑ k : Bool, (entryPart k a - entryPart k b) ^ 2) = Complex.normSq (a - b) := by
  rw [Fintype.sum_bool, normSq_sub_eq_re_im]
  simp [entryPart]

/-- In a Hermitian error matrix, the real trace of its square equals the
sum of squared entry moduli. -/
theorem trace_hermitian_sq {I : Type*} [Fintype I] (D : Matrix I I ℂ)
    (hD : D.IsHermitian) :
    (D * D).trace.re = ∑ i, ∑ j, Complex.normSq (D i j) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  change Complex.reAddGroupHom (∑ i, ∑ j, D i j * D j i) = _
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← hD.apply j i]
  change (D i j * conj (D i j)).re = _
  rw [Complex.mul_conj, Complex.ofReal_re]

/-- For one product-SIC shot, a Hermitian, locally unbiased matrix estimate
has trace-square risk at least the sum of the real-coordinate Fisher
pseudoinverse terms, including a singular Fisher matrix. -/
theorem sicBorn_traceCR {N : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    (ρ : (J → ℝ) → WordMatrix N) (θ : J → ℝ)
    (dp : (Fin N → Fin 4) → J → ℝ) (T : (Fin N → Fin 4) → WordMatrix N)
    (D : (Fin N → Bool) → (Fin N → Bool) → Bool → J → ℝ)
    (hρ : (ρ θ).IsHermitian) (hT : ∀ w, (T w).IsHermitian)
    (hp0 : ∀ w, 0 ≤ sicBornWeight (ρ θ) w)
    (htr : ∀ j, ∀ᶠ t in 𝓝 (θ j), (ρ (Function.update θ j t)).trace.re ≠ 0)
    (hp : ∀ j w, ∀ᶠ t in 𝓝 (θ j), 0 ≤ sicAxisProb ρ θ j w t)
    (hd : ∀ j w, HasDerivAt (sicAxisProb ρ θ j w) (dp w j) (θ j))
    (hD : ∀ a b k j, HasDerivAt
      (fun t => entryPart k (ρ (Function.update θ j t) a b)) (D a b k j) (θ j))
    (hu : ∀ a b k j, (fun t => ∑ w, entryPart k (T w a b) * sicAxisProb ρ θ j w t)
      =ᶠ[𝓝 (θ j)] fun t => entryPart k (ρ (Function.update θ j t) a b)) :
    (∑ a, ∑ b, ∑ k, fisherContrast (sicBornWeight (ρ θ)) (sicScores ρ θ dp) (D a b k)) ≤
      ∑ w, sicBornWeight (ρ θ) w * (((T w - ρ θ) * (T w - ρ θ)).trace.re) := by
  have bound : ∀ a b k,
      fisherContrast (sicBornWeight (ρ θ)) (sicScores ρ θ dp) (D a b k) ≤
        ∑ w, sicBornWeight (ρ θ) w * (entryPart k (T w a b) - entryPart k (ρ θ a b)) ^ 2 :=
    fun a b k => sicBorn_contrastCR ρ θ dp (fun w => entryPart k (T w a b))
      (fun z => entryPart k (ρ z a b)) (D a b k) hp0 htr hp hd (hD a b k) (hu a b k)
  refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
    Finset.sum_le_sum fun k _ => bound a b k).trans_eq ?_
  calc
    (∑ a, ∑ b, ∑ k, ∑ w, sicBornWeight (ρ θ) w *
          (entryPart k (T w a b) - entryPart k (ρ θ a b)) ^ 2) =
        ∑ w, ∑ a, ∑ b, ∑ k, sicBornWeight (ρ θ) w *
          (entryPart k (T w a b) - entryPart k (ρ θ a b)) ^ 2 := by
      conv_lhs =>
        enter [2, a, 2, b]
        rw [Finset.sum_comm]
      conv_lhs =>
        enter [2, a]
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    _ = ∑ w, sicBornWeight (ρ θ) w * (((T w - ρ θ) * (T w - ρ θ)).trace.re) := by
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [trace_hermitian_sq _ ((hT w).sub hρ)]
      change _ = sicBornWeight (ρ θ) w * (∑ a, ∑ b, Complex.normSq (T w a b - ρ θ a b))
      simp_rw [← sum_entryPart_sq, Finset.mul_sum]

end QatlibQuantumMeasurement.Papers.LocalSICTomo24
