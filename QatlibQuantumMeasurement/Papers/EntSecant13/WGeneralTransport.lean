module

public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import QatlibQuantumMeasurement.Papers.EntSecant13.WTransport

@[expose] public section

/-!
# W transport to arbitrary local dimensions (`EntSecant13`)

The qubit embedding/projection pair extends to every family of local dimensions `n j ≥ 2`.
A lifted qubit vector is supported on the first two basis vectors. `Fintype.prod_ite_zero`
shows that products of lifted vectors have exactly the required support. Projection back to
qubit coordinates preserves products and is left inverse to the embedding. Consequently the
complete distinguishable-particle case of Theorem 7.2 has exact W rank three and border rank
at most two for every `L = 3 + k` and every choice of local dimensions.
-/

namespace QatlibQuantumMeasurement.Papers.EntSecant13

open scoped BigOperators Topology
open Filter

/-- Coordinates for a finite family of arbitrary local dimensions. -/
public abbrev GeneralTensor {L : ℕ} (n : Fin L → ℕ) := (∀ j, Fin (n j)) → ℂ

/-- A completely decomposable tensor over arbitrary finite local dimensions. -/
public def generalProduct {L : ℕ} {n : Fin L → ℕ} (a : ∀ j, Fin (n j) → ℂ) :
    GeneralTensor n :=
  fun z => ∏ j, a j (z j)

/-- The affine cone of decomposable tensors over arbitrary finite local dimensions. -/
public def generalCone {L : ℕ} (n : Fin L → ℕ) : Set (GeneralTensor n) :=
  {ψ | ∃ a, ψ = generalProduct a}

/-- Lifts a qubit vector to any finite dimension, with zero amplitude outside the first two
basis vectors. -/
public def liftQubit {n : ℕ} (a : Fin 2 → ℂ) : Fin n → ℂ :=
  fun z => if z.val < 2 then a (Fin.ofNat 2 z.val) else 0

/-- Projects arbitrary local dimensions to qubit coordinates by restriction to the first two
basis vectors in every factor. -/
public def projectDims {k : ℕ} {n : Fin (3 + k) → ℕ} (hn : ∀ j, 2 ≤ n j) :
    GeneralTensor n →ₗ[ℂ] MultiQubitTensor k where
  toFun ψ x := ψ (fun j => Fin.castLE (hn j) (x j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Embeds a multi-qubit tensor into arbitrary local dimensions, requiring every basis index
to lie in the first two levels. -/
public def embedDims {k : ℕ} {n : Fin (3 + k) → ℕ} :
    MultiQubitTensor k →ₗ[ℂ] GeneralTensor n where
  toFun ψ z := if ∀ j, (z j).val < 2 then ψ (fun j => Fin.ofNat 2 (z j).val) else 0
  map_add' ψ φ := by
    funext z
    by_cases hz : ∀ j, (z j).val ≤ 1 <;> simp [hz]
  map_smul' c ψ := by
    funext z
    by_cases hz : ∀ j, (z j).val ≤ 1 <;> simp [hz]

/-- The W vector in arbitrary local dimensions at least two. -/
public def generalW {k : ℕ} {n : Fin (3 + k) → ℕ} (_hn : ∀ j, 2 ≤ n j) : GeneralTensor n :=
  embedDims (n := n) (extendedW k)

/-- Products of lifted qubit vectors have exactly the support imposed by the dimension
embedding. -/
public theorem embedDims_multiQubitProduct {k : ℕ} {n : Fin (3 + k) → ℕ}
    (a : Fin (3 + k) → Fin 2 → ℂ) :
    embedDims (n := n) (multiQubitProduct a) = generalProduct (fun j => liftQubit (a j)) := by
  funext z
  simp [embedDims, multiQubitProduct, generalProduct, liftQubit, Fintype.prod_ite_zero]

/-- Restriction to the first two basis vectors maps a general product to the corresponding
multi-qubit product. -/
public theorem projectDims_generalProduct {k : ℕ} {n : Fin (3 + k) → ℕ}
    (hn : ∀ j, 2 ≤ n j) (a : ∀ j, Fin (n j) → ℂ) :
    projectDims hn (generalProduct a) =
      multiQubitProduct (fun j x => a j (Fin.castLE (hn j) x)) := by
  funext x
  simp [projectDims, generalProduct, multiQubitProduct]

/-- Projection to qubit coordinates is left inverse to the arbitrary-dimension embedding. -/
public theorem projectDims_embedDims {k : ℕ} {n : Fin (3 + k) → ℕ}
    (hn : ∀ j, 2 ≤ n j) (ψ : MultiQubitTensor k) :
    projectDims hn (embedDims (n := n) ψ) = ψ := by
  funext x
  have hx : ∀ j, ((Fin.castLE (hn j) (x j)).val < 2) := fun j => by
    exact (x j).isLt
  change (if ∀ j, ((Fin.castLE (hn j) (x j)).val < 2) then
    ψ (fun j => Fin.ofNat 2 ((Fin.castLE (hn j) (x j)).val)) else 0) = ψ x
  rw [ite_eq_left hx]
  congr 1
  funext j
  apply Fin.ext
  simp [Fin.ofNat, Nat.mod_eq_of_lt (x j).isLt]

/-- The arbitrary-dimension embedding preserves decomposable tensors. -/
public theorem embedDims_mem {k : ℕ} {n : Fin (3 + k) → ℕ}
    {ψ : MultiQubitTensor k} (hψ : ψ ∈ multiQubitCone k) :
    embedDims (n := n) ψ ∈ generalCone n := by
  rcases hψ with ⟨a, rfl⟩
  rw [embedDims_multiQubitProduct]
  exact ⟨fun j => liftQubit (a j), rfl⟩

/-- Projection to qubit coordinates preserves decomposable tensors. -/
public theorem projectDims_mem {k : ℕ} {n : Fin (3 + k) → ℕ} (hn : ∀ j, 2 ≤ n j)
    {ψ : GeneralTensor n} (hψ : ψ ∈ generalCone n) :
    projectDims hn ψ ∈ multiQubitCone k := by
  rcases hψ with ⟨a, rfl⟩
  rw [projectDims_generalProduct]
  exact ⟨fun j x => a j (Fin.castLE (hn j) x), rfl⟩

/-- The W vector is nonzero in every allowed local dimension. -/
public theorem generalW_ne_zero {k : ℕ} {n : Fin (3 + k) → ℕ} (hn : ∀ j, 2 ≤ n j) :
    generalW hn ≠ 0 := by
  intro h
  have hp : projectDims hn (generalW hn) = 0 := by rw [h]; simp
  rw [generalW, projectDims_embedDims] at hp
  exact extendedW_ne_zero k hp

/-- Every W state with at least three parties and local dimensions at least two has exact
rank three. -/
public theorem generalW_rank_three {k : ℕ} {n : Fin (3 + k) → ℕ} (hn : ∀ j, 2 ≤ n j) :
    RankAtMost (generalCone n) 3 (generalW hn) ∧
    ¬ RankAtMost (generalCone n) 2 (generalW hn) := by
  constructor
  · exact rankAtMost_map (embedDims (n := n)) (fun _ h => embedDims_mem h)
      (extendedW_rank_three k).1
  · intro h
    have hp := rankAtMost_map (projectDims hn) (fun _ h => projectDims_mem hn h) h
    rw [generalW, projectDims_embedDims] at hp
    exact (extendedW_rank_three k).2 hp

/-- The rank-two approximation converges to W in every allowed local dimension. -/
public theorem generalW_borderRankAtMost_two {k : ℕ} {n : Fin (3 + k) → ℕ}
    (hn : ∀ j, 2 ≤ n j) : BorderRankAtMost (generalCone n) 2 (generalW hn) := by
  let s : ℕ → GeneralTensor n := fun n' => embedDims (n := n) (embedW k (wApprox ((n' + 1 : ℕ) : ℂ)⁻¹))
  have hparam : Tendsto (fun n' : ℕ => (((n' + 1 : ℕ) : ℂ)⁻¹)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ)).comp (tendsto_add_atTop_nat 1)
  have hW : Tendsto (fun ε : ℂ => embedDims (n := n) (embedW k (wApprox ε)))
      (𝓝 0) (𝓝 (generalW hn)) := by
    exact (embedDims (n := n)).continuous_of_finiteDimensional.continuousAt.tendsto.comp
      ((embedW k).continuous_of_finiteDimensional.continuousAt.tendsto.comp tendsto_wApprox)
  have hlim : Tendsto s atTop (𝓝 (generalW hn)) := hW.comp hparam
  apply borderRankAtMost_of_tendsto (s := s) (ψ := generalW hn) (X := generalCone n) ?_ hlim
  intro n'
  apply rankAtMost_map (embedDims (n := n)) (fun _ h => embedDims_mem h)
  apply rankAtMost_map (embedW k) (fun _ h => embedW_mem h)
  apply wApprox_rankAtMost_two
  exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n') : ((n' + 1 : ℕ) : ℂ) ≠ 0)

/-- Every W state with at least three parties and local dimensions at least two is
exceptional at border rank two. -/
public theorem generalW_exceptionalAt_two {k : ℕ} {n : Fin (3 + k) → ℕ}
    (hn : ∀ j, 2 ≤ n j) : ExceptionalAt (generalCone n) 2 (generalW hn) :=
  ⟨generalW_borderRankAtMost_two hn, (generalW_rank_three hn).2⟩

end QatlibQuantumMeasurement.Papers.EntSecant13
