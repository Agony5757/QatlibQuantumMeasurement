module

import Mathlib.Tactic.NormNum
import QatlibQuantumMeasurement.Papers.CramerMPS10.EnergyCertificate
import QatlibQuantumMeasurement.Papers.CramerMPS10.FidelityWitness
import QatlibQuantumMeasurement.Papers.CramerMPS10.LocalWitness
import QatlibQuantumMeasurement.Papers.CramerMPS10.SequentialAndGap

open QatlibQuantumMeasurement.Papers.CramerMPS10
open scoped ComplexOrder Matrix BigOperators

/-! Ordinary consumer exercising the compiled public API of `CramerMPS10` across
`EnergyCertificate`, `FidelityWitness`, `LocalWitness`, and `SequentialAndGap`. -/

/-- Eq. (1) disentangling unitary and exact single-site disentanglement. -/
example {d b : ℕ} [NeZero d] {E : Type*} [Fintype E]
    (φ : (Fin d × Fin b) → (Fin d × Fin b → ℂ))
    (horth : ∀ i j, ∑ k, star (φ i k) * φ j k = if i = j then 1 else 0)
    (hcomp : ∀ i j, ∑ k, φ k i * star (φ k j) = if i = j then 1 else 0) :
    disentangleUnitary φ * (disentangleUnitary φ)ᴴ = 1 :=
  (disentangleUnitary_eq1 (E := E) φ horth hcomp).1

/-- Confirmed Erratum `e001` (Methods IV.A Eqs. 11–16) and repaired linear fidelity accumulation. -/
example : (1 + (1 : ℝ)) * (1 + 1) - 1 = 3 ∧ (3 : ℝ) > 1 + 1 :=
  erratum_e001_schemeA_squared_norm_and_eq16.2.1

example {m : ℕ} (ε : Fin m → ℝ) (hε : ∀ i, 0 ≤ ε i) :
    1 - ∑ i : Fin m, ε i / (1 + ε i) ≤ ∏ i : Fin m, (1 - ε i / (1 + ε i)) :=
  (schemeA_repaired_linear_fidelity_bound ε hε).2.2.1

/-- Eq. (20) spectral gap characterization and Knabe-type local gap certificate Eqs. (23)–(24). -/
example {I : Type*} [Fintype I] [DecidableEq I] {H : Matrix I I ℂ} (hH : H.PosSemidef) (lam : ℝ) :
    (H * (H - (lam : ℂ) • 1)).PosSemidef ↔
      ∀ i : I, hH.isHermitian.eigenvalues i ≠ 0 → lam ≤ hH.isHermitian.eigenvalues i :=
  gap_iff_hamiltonian_sq_ge_eq20 hH lam

example {I : Type*} [Fintype I] [DecidableEq I] {M : ℕ}
    (K : Fin M → Matrix I I ℂ) (hKH : ∀ n, (K n).IsHermitian)
    (hKsq : ∀ n, K n * K n = 1) (hKcomm : ∀ n m, K n * K m = K m * K n) :
    let H : Matrix I I ℂ := ∑ n : Fin M, ((1 / 2 : ℝ) : ℂ) • (1 - K n)
    (H * (H - 1)).PosSemidef :=
  (stabilizer_hamiltonian_gap_one K hKH hKsq hKcomm).2.2.1

/-- Confirmed Erratum `e002` (Sec. II.C cluster equality typo), complete GHZ benchmark, and block length. -/
example : (1 : ℝ) ≠ 1 - ∑ _i : Fin 2, (0 + (1 / 10 : ℝ)) :=
  (erratum_e002_cluster_fidelity_equality_false (by norm_num) (fun _ : Fin 2 => (1 / 10 : ℝ))
    (fun _ => by norm_num)).1

example (φ : ℝ) :
    (star (ghzVec 3 φ) ⬝ᵥ (stringOpX 3 *ᵥ ghzVec 3 φ)) = (Real.cos φ : ℂ) :=
  ((ghz_family_complete_benchmark (N := 3) (by norm_num)).2.2.2 φ).1

example {d M D N k : ℕ} (hd : 2 ≤ d) (hk : 1 ≤ k) :
    M * D ≤ d ^ (Nat.clog d (M * D) + 1 - 1) :=
  (mixed_mps_block_length_and_linear_blocks (N := N) (M := M) (D := D) hd hk).1
