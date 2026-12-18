module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import QatlibQuantumMeasurement.Papers.EntSecant13.WRankThree

@[expose] public section

/-!
# Transport of the W example to more qubits (`EntSecant13`)

A pair of linear maps embeds a three-qubit tensor into `3 + k` qubits and projects back to
the first three factors. Both maps preserve decomposable tensors. The projection proves the
exact-rank lower bound, while the continuous embedding transports the rank-two approximation.
Thus every extension of the W vector to `3 + k` qubits has exact rank three and is exceptional
at border rank two, covering the qubit instances of Theorem 7.2 and its Segre reduction.
-/

namespace QatlibQuantumMeasurement.Papers.EntSecant13

open scoped BigOperators Topology
open Filter

/-- Coordinates for `3 + k` qubits, represented as complex functions of all basis indices. -/
public abbrev MultiQubitTensor (k : ℕ) := (Fin (3 + k) → Fin 2) → ℂ

/-- A completely decomposable tensor over `3 + k` qubits. -/
public def multiQubitProduct {k : ℕ} (a : Fin (3 + k) → Fin 2 → ℂ) : MultiQubitTensor k :=
  fun x => ∏ j, a j (x j)

/-- The affine cone of decomposable tensors over `3 + k` qubits. -/
public def multiQubitCone (k : ℕ) : Set (MultiQubitTensor k) :=
  {ψ | ∃ a, ψ = multiQubitProduct a}

/-- Projects a multi-qubit tensor onto the first three qubits by evaluating the remaining
indices at zero. -/
public def projectW (k : ℕ) : MultiQubitTensor k →ₗ[ℂ] QubitTensor3 where
  toFun ψ i j l := ψ (Fin.append ![i, j, l] (fun _ => 0))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Embeds a three-qubit tensor into `3 + k` qubits, with zero amplitude whenever any of the
last `k` indices is excited. -/
public def embedW (k : ℕ) : QubitTensor3 →ₗ[ℂ] MultiQubitTensor k where
  toFun ψ z := if ∀ r : Fin k, z (Fin.natAdd 3 r) = 0 then
    ψ (z (Fin.castAdd k 0)) (z (Fin.castAdd k 1)) (z (Fin.castAdd k 2)) else 0
  map_add' ψ φ := by
    funext z
    by_cases hz : ∀ r : Fin k, z (Fin.natAdd 3 r) = 0 <;> simp [hz]
  map_smul' c ψ := by
    funext z
    by_cases hz : ∀ r : Fin k, z (Fin.natAdd 3 r) = 0 <;> simp [hz]

/-- The embedded W vector in `3 + k` qubits. -/
public def extendedW (k : ℕ) : MultiQubitTensor k :=
  embedW k wState

/-- Embedding a three-factor product tensor produces a product tensor whose last `k` factors
are the zero-index basis vector. -/
public theorem embedW_product3 (k : ℕ) (a b c : Fin 2 → ℂ) :
    embedW k (product3 a b c) =
      multiQubitProduct (Fin.append ![a, b, c] (fun _ => basisVector 0)) := by
  funext z
  by_cases hz : ∀ r : Fin k, z (Fin.natAdd 3 r) = 0
  · simp [embedW, multiQubitProduct, product3, Fin.prod_univ_add, Fin.prod_univ_three,
      hz, basisVector]
  · rcases not_forall.mp hz with ⟨r, hr⟩
    have hzero : (∏ r' : Fin k,
        (Fin.append ![a, b, c] (fun _ => basisVector 0) (Fin.natAdd 3 r'))
          (z (Fin.natAdd 3 r'))) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ r)
      simp [Fin.append_right, basisVector, hr]
    change (if ∀ r : Fin k, z (Fin.natAdd 3 r) = 0 then
      product3 a b c (z (Fin.castAdd k 0)) (z (Fin.castAdd k 1)) (z (Fin.castAdd k 2)) else 0) =
        multiQubitProduct (Fin.append ![a, b, c] (fun _ => basisVector 0)) z
    simp only [hz, ↓reduceIte, multiQubitProduct, Fin.prod_univ_add]
    rw [hzero, mul_zero]

/-- Projection of a multi-qubit product is a three-factor product, up to the scalar obtained
from the last `k` factors evaluated at zero. -/
public theorem projectW_multiQubitProduct {k : ℕ} (a : Fin (3 + k) → Fin 2 → ℂ) :
    projectW k (multiQubitProduct a) =
      product3 ((∏ r : Fin k, a (Fin.natAdd 3 r) 0) • a (Fin.castAdd k 0))
        (a (Fin.castAdd k 1)) (a (Fin.castAdd k 2)) := by
  funext i j l
  simp [projectW, multiQubitProduct, product3, Fin.prod_univ_add, Fin.prod_univ_three,
    smul_eq_mul]
  ring

/-- Projection is left inverse to the three-qubit embedding. -/
public theorem projectW_embedW {k : ℕ} (ψ : QubitTensor3) : projectW k (embedW k ψ) = ψ := by
  funext i j l
  simp [projectW, embedW]

/-- Embedding preserves membership in the decomposable cone. -/
public theorem embedW_mem {k : ℕ} {ψ : QubitTensor3} (hψ : ψ ∈ separableCone) :
    embedW k ψ ∈ multiQubitCone k := by
  rcases hψ with ⟨a, b, c, rfl⟩
  rw [embedW_product3]
  exact ⟨Fin.append ![a, b, c] (fun _ => basisVector 0), rfl⟩

/-- Projection preserves membership in the decomposable cone. -/
public theorem projectW_mem {k : ℕ} {ψ : MultiQubitTensor k} (hψ : ψ ∈ multiQubitCone k) :
    projectW k ψ ∈ separableCone := by
  rcases hψ with ⟨a, rfl⟩
  rw [projectW_multiQubitProduct]
  exact ⟨(∏ r : Fin k, a (Fin.natAdd 3 r) 0) • a (Fin.castAdd k 0),
    a (Fin.castAdd k 1), a (Fin.castAdd k 2), rfl⟩

/-- The embedded W vector is nonzero. -/
public theorem extendedW_ne_zero (k : ℕ) : extendedW k ≠ 0 := by
  intro h
  have hp : projectW k (extendedW k) = 0 := by rw [h]; simp
  rw [extendedW, projectW_embedW] at hp
  exact wState_ne_zero hp

/-- Every `3 + k`-qubit extension of W has exact rank three. -/
public theorem extendedW_rank_three (k : ℕ) :
    RankAtMost (multiQubitCone k) 3 (extendedW k) ∧
    ¬ RankAtMost (multiQubitCone k) 2 (extendedW k) := by
  constructor
  · exact rankAtMost_map (embedW k) (fun _ h => embedW_mem h) wState_rankAtMost_three
  · intro h
    have hp := rankAtMost_map (projectW k) (fun _ h => projectW_mem h) h
    rw [extendedW, projectW_embedW] at hp
    exact wState_not_rankAtMost_two hp

/-- The explicit rank-two approximants also converge to W in every `3 + k`-qubit extension. -/
public theorem extendedW_borderRankAtMost_two (k : ℕ) :
    BorderRankAtMost (multiQubitCone k) 2 (extendedW k) := by
  let s : ℕ → MultiQubitTensor k := fun n => embedW k (wApprox ((n + 1 : ℕ) : ℂ)⁻¹)
  have hparam : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℂ)⁻¹)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ)).comp (tendsto_add_atTop_nat 1)
  have hW : Tendsto (fun ε : ℂ => embedW k (wApprox ε)) (𝓝 0) (𝓝 (extendedW k)) := by
    exact (embedW k).continuous_of_finiteDimensional.continuousAt.tendsto.comp tendsto_wApprox
  have hlim : Tendsto s atTop (𝓝 (extendedW k)) := hW.comp hparam
  apply borderRankAtMost_of_tendsto (s := s) (ψ := extendedW k)
    (X := multiQubitCone k) ?_ hlim
  intro n
  apply rankAtMost_map (embedW k) (fun _ h => embedW_mem h)
  apply wApprox_rankAtMost_two
  exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n) : ((n + 1 : ℕ) : ℂ) ≠ 0)

/-- Every `3 + k`-qubit W vector is exceptional at border rank two. -/
public theorem extendedW_exceptionalAt_two (k : ℕ) :
    ExceptionalAt (multiQubitCone k) 2 (extendedW k) :=
  ⟨extendedW_borderRankAtMost_two k, (extendedW_rank_three k).2⟩

end QatlibQuantumMeasurement.Papers.EntSecant13
