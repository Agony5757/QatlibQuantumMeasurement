module

import Mathlib.Tactic.NormNum
import QatlibQuantumMeasurement.Papers.LocalProj09.MultipartiteLocalProj

open QatlibQuantumMeasurement.Papers.LocalProj09

/-- Concrete qubit–qutrit Eq. (7)–(9) reconstruction from 4 local projective settings. -/
example (ρ : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ) (htr : mtrace ρ = 1) :
    let N0 := postStateNum ρ (basisKet (0 : Fin 2))
    let N1 := postStateNum ρ (basisKet (1 : Fin 2))
    let Nx := (2 : ℂ) • postStateNum ρ (realSupKet (0 : Fin 2) 1 1)
    let Ny := (2 : ℂ) • postStateNum ρ (imagSupKet (0 : Fin 2) 1 1)
    block ρ 0 0 = N0 ∧
    block ρ 1 1 = N1 ∧
    block ρ 0 1 = (1 / 2 : ℂ) • ((Nx - N0 - N1) - Complex.I • (Ny - N0 - N1)) ∧
    block ρ 1 0 = (1 / 2 : ℂ) • ((Nx - N0 - N1) + Complex.I • (Ny - N0 - N1)) :=
  qubit_qudit_reconstruct_four_proj ρ htr

/-- Qudit–qudit Eq. (10)–(12) off-diagonal block recovery for `dA = 3`. -/
example (ρ : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℂ) :
    postStateNum ρ (basisKet (0 : Fin 3)) = block ρ 0 0 ∧
    postStateDen ρ (basisKet (0 : Fin 3)) = partialTraceB ρ 0 0 :=
  qudit_qudit_eq10 ρ 0

/-- Confirmed erratum `e001` (p. 3): pair projector sum is `|j⟩⟨j| + |k⟩⟨k|`, not `2(|j⟩⟨j| + |k⟩⟨k|)`. -/
example :
    proj (realSupKet (0 : Fin 2) 1 1) + proj (realSupKet (0 : Fin 2) 1 (-1)) ≠
      (2 : ℂ) • (proj (basisKet (0 : Fin 2)) + proj (basisKet (1 : Fin 2))) :=
  qudit_pair_sum_ne_two_times

/-- Overcompleteness of the `dA^2` local projectors for qutrit `dA = 3`. -/
example :
    (∑ j : Fin 3, proj (basisKet j) = (1 : Matrix (Fin 3) (Fin 3) ℂ)) ∧
    (∑ p ∈ Finset.univ.filter (fun p : Fin 3 × Fin 3 => p.1 < p.2),
      (proj (realSupKet p.1 p.2 1) + proj (realSupKet p.1 p.2 (-1))) =
      ((3 - 1 : ℕ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ∧
    (∑ p ∈ Finset.univ.filter (fun p : Fin 3 × Fin 3 => p.1 < p.2),
      (proj (imagSupKet p.1 p.2 1) + proj (imagSupKet p.1 p.2 (-1))) =
      ((3 - 1 : ℕ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) :=
  qudit_projector_completeness 3

/-- Exact `N`-partite dual-frame tensor induction and resource counts (`N = 4, dA = 3`). -/
example (d m : Fin 4 → ℕ)
    (A A' : (k : Fin 4) → Fin (m k) → Matrix (Fin (d k)) (Fin (d k)) ℂ)
    (h : ∀ k, IsDualFrame (A k) (A' k)) :
    IsDualFrame (multiTensorOp A) (multiTensorOp A') :=
  multipartite_reconstruct_of_dualFrames 4 d m A A' h

example : (2 * 4 - 4 = 4) ∧ (3 + 2 * (Nat.choose 3 2) = 3 ^ 2) :=
  localProj_resource_counts 4 3
