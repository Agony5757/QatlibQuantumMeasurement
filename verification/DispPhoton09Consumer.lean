module

import Mathlib.Tactic.NormNum
import QatlibQuantumMeasurement.Papers.DispPhoton09.InfiniteToeplitzAndReconstruction

open QatlibQuantumMeasurement.Papers.DispPhoton09
open Filter Topology

/-- Sec. 2 (Eq. 1 & Lemma 1 algebraic core): associated Laguerre value at 0 and nonvanishing top coeff. -/
example : (assocLaguerrePoly 2 3).eval 0 = (((3 + 2).choose 3 : ℕ) : ℝ) :=
  assocLaguerrePoly_eval_zero 2 3

example : (assocLaguerrePoly 1 4).coeff 4 = (-1 : ℝ) ^ 4 / (Nat.factorial 4 : ℝ) ∧
    assocLaguerrePoly 1 4 ≠ 0 :=
  assocLaguerrePoly_coeff_top_ne_zero 1 4

/-- Sec. 3 (Corollary 1 & Lemma 3a): infinite upper-triangular & Toeplitz two-sided inversion. -/
example (a : ℕ → ℂ) (ha0 : a 0 ≠ 0) :
    let A := infToeplitz a
    let b : ℕ → ℂ := fun u => infInv A 0 u
    infInv A = infToeplitz b ∧
    infMul A (infToeplitz b) = infId ∧
    infMul (infToeplitz b) A = infId :=
  lemma3a_toeplitz_inverse ha0

/-- Sec. 4.2: exact binomial Toeplitz inverse, Eq. (6)→Eq. (7) reconstruction & Remark 2 divergence. -/
example :
    infMul (infToeplitz (aBinom 2)) (infToeplitz (bBinom 2)) = infId ∧
    infMul (infToeplitz (bBinom 2)) (infToeplitz (aBinom 2)) = infId :=
  binom_toeplitz_formal_inverse (l := 2) (by norm_num)

example (ρ : ℕ → ℕ → ℂ)
    (hdecay : Tendsto (fun m : ℕ => (m : ℝ) ^ (3 * (2 : ℝ) / 2 - 1) * ‖ρ m (m - 2)‖) atTop (𝓝 0))
    (n : ℕ) :
    let c : ℕ → ℂ := fun m => if 2 ≤ m then
        ((-1 : ℂ) ^ 2 / (Nat.factorial 2 : ℂ)) *
          ((Real.sqrt ((m.factorial : ℝ) / ((m - 2).factorial : ℝ)) : ℝ) : ℂ) * ρ m (m - 2)
      else 0
    let d : ℕ → ℂ := fun s => ∑ j ∈ Finset.range 3, aBinom 2 j * c (s + j)
    Tendsto (fun K : ℕ =>
      ((-1 : ℂ) ^ 2 * (Nat.factorial 2 : ℂ) *
        ((Real.sqrt ((n.factorial : ℝ) / ((n + 2).factorial : ℝ)) : ℝ) : ℂ)) *
        ∑ s ∈ Finset.range (K + 1), bBinom 2 s * d (n + 2 + s))
      atTop (𝓝 (ρ (n + 2) n)) :=
  reconstruction_formula_eq7 (l := 2) (by norm_num) ρ hdecay n

example :
    (∀ m : ℕ, 2 < m →
      (1 : ℝ) ≤ (m : ℝ) ^ (3 * (2 : ℝ) / 2 - 1) / ((m : ℝ) * ((m : ℝ) - (2 : ℝ)))) ∧
    ¬ Tendsto (fun m : ℕ =>
      (m : ℝ) ^ (3 * (2 : ℝ) / 2 - 1) / ((m : ℝ) * ((m : ℝ) - (2 : ℝ)))) atTop (𝓝 0) :=
  remark2_harmonic_state_fails_eq6 (l := 2) (by norm_num)

/-- Sec. 4.3: Lemma 4(a) Maclaurin coefficient and Example 1 exact `3×3` Eq. (13) inversion. -/
example : ((1 - Polynomial.X : Polynomial ℝ) ^ 3 * Polynomial.X ^ 1).coeff 2 =
    if 1 ≤ 2 ∧ 2 ≤ 3 + 1 then (-1 : ℝ) ^ (2 - 1) * (Nat.choose 3 (2 - 1) : ℝ) else 0 :=
  lemma4a_maclaurin_coeff 3 1 2

example (α₀ α₁ α₂ : ℝ) :
    let A : Matrix (Fin 3) (Fin 3) ℝ := !![1, -2, 2; 0, 2, -4; 0, 0, 3]
    let B : Matrix (Fin 3) (Fin 3) ℝ := !![1, 1, 2 / 3; 0, 1 / 2, 2 / 3; 0, 0, 1 / 3]
    let d : Fin 3 → ℝ := ![α₀ - 2 * α₁ + 2 * α₂, 2 * α₁ - 4 * α₂, 3 * α₂]
    A * B = 1 ∧ B * A = 1 ∧ Matrix.mulVec B d = ![α₀, α₁, α₂] :=
  example1_exact_reconstruction_eq13 α₀ α₁ α₂
