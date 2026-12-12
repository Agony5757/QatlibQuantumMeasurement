module

import QatlibQuantumMeasurement.Papers.GHZUnique25.GHZMarginals
import QatlibQuantumMeasurement.Papers.GHZUnique25.RankReduction

open QatlibQuantumMeasurement.Papers.GHZUnique25
open scoped ComplexOrder

/-- Endpoint `Θ = 0` (`|ψ_GHZ(0)⟩ = |ω₄⟩ = |1111⟩`) is UDP by its 2-RDMs (Corollary 2). -/
example : IsUDPByTwoRDMs (ghzState 0) :=
  (ghz_udp_iff 0).mpr ⟨0, by ring⟩

/-- Endpoint `Θ = π / 2` (`|ψ_GHZ(π/2)⟩ = |ω₀⟩ = |0000⟩`) is UDP by its 2-RDMs (Corollary 2). -/
example : IsUDPByTwoRDMs (ghzState (Real.pi / 2)) :=
  (ghz_udp_iff (Real.pi / 2)).mpr ⟨1, by ring⟩

/-- Endpoint `Θ = π / 2` is in fact UDA among all 4-qubit density matrices. -/
example {ρ : Matrix FourQubitBasis FourQubitBasis ℂ} (hρ : IsFourQubitDensity ρ)
    (hmarg : ∀ i j : Fin 4, i ≠ j → twoRDMMatrix i j ρ = twoRDM i j (ghzState (Real.pi / 2))) :
    ρ = pureDensity (ghzState (Real.pi / 2)) :=
  ghz_endpoints_uda ⟨1, by ring⟩ hρ hmarg

/-- Equal-superposition 4-qubit GHZ state (`Θ = π / 4`) is NOT UDP by its 2-RDMs and admits an
orthogonal pure competitor (`fidelity = 0`) with identical 2-RDMs (Theorem 3 & Corollary 2). -/
example : ¬ IsUDPByTwoRDMs (ghzState (Real.pi / 4)) ∧
    pureFidelity (ghzState (Real.pi / 4)) (ghzMinimizer (Real.pi / 4)) = 0 :=
  ghz_pi_div_four_orthogonal_competitor

/-- General angle `Θ`: optimal UDP fidelity is `cos²(2Θ)` (Theorem 3). -/
example (Θ : ℝ) :
    IsLeast
      {f : ℝ | ∃ φ : FourQubitBasis → ℂ, IsNormalized φ ∧
        (∀ i j : Fin 4, i ≠ j → twoRDM i j φ = twoRDM i j (ghzState Θ)) ∧
        f = pureFidelity (ghzState Θ) φ}
      ((Real.cos (2 * Θ)) ^ 2) :=
  ghz_udp_optimal_fidelity Θ

/-- Low-rank UDA reduction with adjoined target projector `|ψ⟩⟨ψ|` (Corollary 1): for any `m`
Hermitian observables and any density matrix `ρ`, there exists a density matrix `σ` with
`rank(σ) < √(m + 3)` reproducing both all observable expectations and target fidelity. -/
example {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}
    (A : Fin m → Matrix n n ℂ) (hA : ∀ i, (A i).IsHermitian)
    (ψ : n → ℂ) {ρ : Matrix n n ℂ} (hρ : IsDensityMatrix ρ) :
    ∃ σ : Matrix n n ℂ,
      IsDensityMatrix σ ∧ (σ.rank : ℝ) < Real.sqrt (m + 3 : ℝ) ∧
      (pureProjector ψ * σ).trace = (pureProjector ψ * ρ).trace ∧
      ∀ i : Fin m, (A i * σ).trace = (A i * ρ).trace :=
  exists_low_rank_density_with_fidelity_lt_sqrt A hA ψ hρ

/-- Concrete 4-qubit application of Corollary 1: with `m = 66` single- and two-qubit Pauli
observables plus target projector `|ψ⟩⟨ψ|`, rank is bounded by `σ.rank ^ 2 < 69` (so `rank ≤ 8`). -/
example (A : Fin 66 → Matrix FourQubitBasis FourQubitBasis ℂ) (hA : ∀ i, (A i).IsHermitian)
    (ψ : FourQubitBasis → ℂ)
    {ρ : Matrix FourQubitBasis FourQubitBasis ℂ} (hρ : IsDensityMatrix ρ) :
    ∃ σ : Matrix FourQubitBasis FourQubitBasis ℂ,
      IsDensityMatrix σ ∧ σ.rank ≤ 8 ∧
      (pureProjector ψ * σ).trace = (pureProjector ψ * ρ).trace ∧
      ∀ i : Fin 66, (A i * σ).trace = (A i * ρ).trace := by
  obtain ⟨σ, hσ, hsq, hfid, hobs⟩ := exists_low_rank_density_with_fidelity A hA ψ hρ
  refine ⟨σ, hσ, ?_, hfid, hobs⟩
  nlinarith

/-- Support containment under partial trace (Theorem 4): `ker ρ ⊆ ker H` implies
`ker(Tr_P ρ) ⊆ ker(Tr_P H)`. -/
example {P Q : Type*} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {ρ H : Matrix (P × Q) (P × Q) ℂ} (hρ : ρ.PosSemidef)
    (hsupp : ∀ w : P × Q → ℂ, ρ.mulVec w = 0 → H.mulVec w = 0)
    {v : Q → ℂ} (hv : (partialTraceP ρ).mulVec v = 0) :
    (partialTraceP H).mulVec v = 0 :=
  partialTraceP_support_containment hρ hsupp v hv
