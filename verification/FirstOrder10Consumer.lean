module

import Mathlib.Tactic.NormNum
import QatlibQuantumMeasurement.Papers.FirstOrder10.LocalUnbiasedBounds

open QatlibQuantumMeasurement.Papers.FirstOrder10

/-- Multi-parameter complex SLD QFI positivity, Eq. (14) Cauchy–Schwarz bound, and `n`-copy additivity. -/
example (M : ComplexSLDModel (Fin 2) 3) :
    M.qfiMatrix.PosSemidef ∧
    (∀ n : ℕ, ∀ i j : Fin 3,
      (nCopyState n M.rho * (nCopySLD n (M.L i) * nCopySLD n (M.L j))).trace.re =
        (n : ℝ) * M.qfiMatrix i j) :=
  ⟨(complexQFI_properties_and_eq14 M).2.1,
    (complexQFI_properties_and_eq14 M).2.2.2.2.2.2⟩

/-- Bias-variance decomposition `MSE = Cov + bias·biasᵀ` and weighted trace inequality. -/
example {p : Fin 2 → ℝ} (hp : IsFiniteProbDist p) (T : Fin 2 → Fin 2 → ℝ) (θ : Fin 2 → ℝ)
    (G : Matrix (Fin 2) (Fin 2) ℝ) (hG : G.PosSemidef) :
    (G * estCov p T).trace ≤ (G * estMSE p T θ).trace :=
  (mse_eq_cov_add_bias_sq hp T θ).2.2 G hG

/-- Lemma 8: Braunstein–Caves/Matsumoto classical-vs-quantum Fisher information Loewner bound. -/
example (S : ComplexSLDModel (Fin 2) 2) (M : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) (hM : IsFinitePOVM M) :
    (S.qfiMatrix - classicalFisherPOVM S M).PosSemidef :=
  (lemma8_classical_le_quantum_fisher S M hM).2.2.1

/-- Confirmed erratum `e001` (Lemma 14 p. 18) and repaired single-copy backward map. -/
example := lemma14_erratum_e001_and_repair

/-- Theorem 19: interior channel convex extreme-point Fisher matrix `(m / ε²) I_m` and no-Heisenberg `Ω(1/n)` bound. -/
example (θ₀ : Fin 2 → ℝ) :
    (Matrix.of fun i j =>
      ∑ x : Fin 2 × Bool, extremeChannelProbDeriv (1 / 4) i x * extremeChannelProbDeriv (1 / 4) j x /
        extremeChannelProb (1 / 4) θ₀ θ₀ x) =
      ((2 : ℝ) / (1 / 4 : ℝ) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
  (theorem19_interior_channel_no_heisenberg_scaling.{0, 0} (m := 2) (by norm_num) (ε := 1 / 4) (by norm_num) θ₀).2.2.1
