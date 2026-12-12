module

import QatlibQuantumMeasurement.Papers.PureUDA23.ProductUDA

open QatlibQuantumMeasurement.Papers.PureUDA23

universe u

/-- Left factor pure: disjoint tensor product of a pure `k`-UDA state `ρA` and a general (possibly
mixed) `k`-UDA state `ρB` is `k`-UDA on `ι₁ ⊕ ι₂`. -/
example {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {α : ι₁ → Type u} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    {β : ι₂ → Type u} [∀ j, Fintype (β j)] [∀ j, DecidableEq (β j)]
    {k : ℕ}
    {ρA : Matrix (MultiBasis α) (MultiBasis α) ℂ}
    {ρB : Matrix (MultiBasis β) (MultiBasis β) ℂ}
    (hA : IsKUDA k ρA) (hB : IsKUDA k ρB) (hpure : IsPureState ρA) :
    IsKUDA k (disjointTensor ρA ρB) :=
  additivity_tensor hA hB (Or.inl hpure)

/-- Right factor pure: symmetric call when the right factor `ρB` is pure and `ρA` may be mixed. -/
example {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {α : ι₁ → Type u} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    {β : ι₂ → Type u} [∀ j, Fintype (β j)] [∀ j, DecidableEq (β j)]
    {k : ℕ}
    {ρA : Matrix (MultiBasis α) (MultiBasis α) ℂ}
    {ρB : Matrix (MultiBasis β) (MultiBasis β) ℂ}
    (hA : IsKUDA k ρA) (hB : IsKUDA k ρB) (hpure : IsPureState ρB) :
    IsKUDA k (disjointTensor ρA ρB) :=
  additivity_tensor hA hB (Or.inr hpure)

/-- Mixed-order additivity (Corollary 1(i)): combining a 2-UDA 3-qubit pure state with a 3-UDA
4-qubit mixed state produces a 3-UDA 7-qubit state (even though `3 > 2` and `3 = |Fin 3|`). -/
example {ρA : Matrix (MultiBasis (fun _ : Fin 3 => Fin 2)) (MultiBasis (fun _ : Fin 3 => Fin 2)) ℂ}
    {ρB : Matrix (MultiBasis (fun _ : Fin 4 => Fin 2)) (MultiBasis (fun _ : Fin 4 => Fin 2)) ℂ}
    (hA : IsKUDA 2 ρA) (hB : IsKUDA 3 ρB) (hpure : IsPureState ρA) :
    IsKUDA 3 (disjointTensor ρA ρB) :=
  additivity_tensor_max (k₁ := 2) (k₂ := 3) (by decide) (by decide) hA hB (Or.inl hpure)

/-- Pure `k`-UDA implies `k`-UDP, separating uniqueness among all states from uniqueness restricted
to pure states. -/
example {ρ : Matrix (MultiBasis (fun _ : Fin 3 => Fin 2)) (MultiBasis (fun _ : Fin 3 => Fin 2)) ℂ}
    (hpure : IsPureState ρ) (huda : IsKUDA 2 ρ) : IsKUDP 2 ρ :=
  isKUDP_of_isKUDA hpure huda
