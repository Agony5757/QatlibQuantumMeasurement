module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-! # Pauli eigenmodes of the two-level generator in arXiv:1601.02002v1 -/

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.PauliEvol16

open scoped Matrix
open Module.End

/-- Complex matrices of the two-level system. -/
abbrev Qubit := Matrix (Fin 2) (Fin 2) ℂ

/-- The identity and the three Pauli matrices in the order `I, X, Y, Z`. -/
def pauli (j : Fin 4) : Qubit :=
  ![(1 : Qubit), !![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]] j

/-- Coordinates of an operator in the unnormalized Pauli basis. -/
noncomputable def coordinates : Qubit →ₗ[ℂ] (Fin 4 → ℂ) where
  toFun X := ![(X 0 0 + X 1 1) / 2, (X 0 1 + X 1 0) / 2,
    Complex.I * (X 0 1 - X 1 0) / 2, (X 0 0 - X 1 1) / 2]
  map_add' X Y := by
    ext j
    fin_cases j <;> simp [Matrix.add_apply] <;> ring
  map_smul' c X := by
    ext j
    fin_cases j <;> simp [Matrix.smul_apply] <;> ring

/-- The Pauli coordinates of a basis operator are a single standard coordinate. -/
theorem coordinates_pauli (i j : Fin 4) : coordinates (pauli i) j = if j = i then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [coordinates, pauli]
  ring_nf
  norm_num [Complex.I_sq]

/-- Every complex two-level operator is reconstructed by its four Pauli coordinates. -/
theorem sum_coordinates_pauli (X : Qubit) : (∑ i, coordinates X i • pauli i) = X := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coordinates, pauli, Fin.sum_univ_succ, Matrix.smul_apply] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

private theorem coordinates_injective : Function.Injective coordinates := by
  intro X Y h
  rw [← sum_coordinates_pauli X, ← sum_coordinates_pauli Y, h]

private theorem pauli_ne_zero (i : Fin 4) : pauli i ≠ 0 := by
  intro h
  have h' := coordinates_pauli i i
  rw [h, map_zero] at h'
  simp at h'

/-- One term of Eq. (16), conjugating by the indicated nonidentity Pauli matrix. -/
def conjugation (i : Fin 3) : Qubit →ₗ[ℂ] Qubit where
  toFun X := pauli i.succ * X * pauli i.succ
  map_add' X Y := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp

/-- The two-level Lindblad generator in Eq. (16). -/
def generator (γ : ℝ) (a : Fin 3 → ℝ) : Module.End ℂ Qubit :=
  (γ : ℂ) • ∑ i : Fin 3, (a i : ℂ) • (conjugation i - LinearMap.id)

/-- Eq. (21), in the Pauli basis order `I, X, Y, Z`. -/
def rate (γ : ℝ) (a : Fin 3 → ℝ) (i : Fin 4) : ℝ :=
  (-2 * γ) * ![0, a 1 + a 2, a 0 + a 2, a 0 + a 1] i

/-- The actual generator acts diagonally in the Pauli coordinates. -/
theorem coordinates_generator (γ : ℝ) (a : Fin 3 → ℝ) (X : Qubit) (j : Fin 4) :
    coordinates (generator γ a X) j = (rate γ a j : ℂ) * coordinates X j := by
  fin_cases j <;>
    simp [generator, conjugation, rate, pauli, coordinates, Fin.sum_univ_succ,
      Matrix.vecMul, dotProduct, Matrix.mul_apply, Matrix.smul_apply, Matrix.sub_apply] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

/-- The four matrices `I, X, Y, Z` are eigenvectors with the rates in Eq. (21). -/
theorem generator_pauli (γ : ℝ) (a : Fin 3 → ℝ) (j : Fin 4) :
    generator γ a (pauli j) = (rate γ a j : ℂ) • pauli j := by
  apply coordinates_injective
  funext k
  rw [coordinates_generator, map_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hk : k = j
  · subst k
    rfl
  · simp [coordinates_pauli, hk]

/-- Under positive global rate and nonnegative pairwise distinct weights, no two of the
four generator eigenvalues coincide, including the stationary zero mode. -/
theorem rates_injective {γ : ℝ} (hγ : 0 < γ) {a : Fin 3 → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hd : Function.Injective a) : Function.Injective (rate γ a) := by
  have h01 : a 0 ≠ a 1 := fun h => (by decide : (0 : Fin 3) ≠ 1) (hd h)
  have h02 : a 0 ≠ a 2 := fun h => (by decide : (0 : Fin 3) ≠ 2) (hd h)
  have h12 : a 1 ≠ a 2 := fun h => (by decide : (1 : Fin 3) ≠ 2) (hd h)
  have hsum01 : a 0 + a 1 ≠ 0 := fun h => h01 (by linarith [ha 0, ha 1])
  have hsum02 : a 0 + a 2 ≠ 0 := fun h => h02 (by linarith [ha 0, ha 2])
  have hsum12 : a 1 + a 2 ≠ 0 := fun h => h12 (by linarith [ha 1, ha 2])
  intro i j h
  have hg : (-2 : ℝ) * γ ≠ 0 := mul_ne_zero (by norm_num) hγ.ne'
  have hh := mul_left_cancel₀ hg h
  by_contra hn
  fin_cases i <;> fin_cases j <;> simp at hn hh
  all_goals first | exact hsum01 (by linarith) | exact hsum02 (by linarith) |
    exact hsum12 (by linarith) | exact h01 (by linarith) | exact h02 (by linarith) |
    exact h12 (by linarith)

private theorem eigen_coordinates {γ : ℝ} {a : Fin 3 → ℝ} {μ : ℂ} {X : Qubit}
    (hX : X ∈ (generator γ a).eigenspace μ) (j : Fin 4) :
    ((rate γ a j : ℂ) - μ) * coordinates X j = 0 := by
  have h := congrArg (fun Y => coordinates Y j) (mem_eigenspace_iff.mp hX)
  simp only [coordinates_generator, map_smul, Pi.smul_apply, smul_eq_mul] at h
  rw [sub_mul, h, sub_self]

/-- Eq. (21) lists the entire complex spectrum of the actual generator. -/
theorem generator_hasEigenvalue_iff (γ : ℝ) (a : Fin 3 → ℝ) (μ : ℂ) :
    (generator γ a).HasEigenvalue μ ↔ ∃ j : Fin 4, (rate γ a j : ℂ) = μ := by
  rw [hasEigenvalue_iff]
  constructor
  · intro h
    by_contra hn
    apply h
    apply le_antisymm _ bot_le
    intro X hX
    rw [Submodule.mem_bot]
    apply coordinates_injective
    funext j
    have hm := eigen_coordinates hX j
    have hj : (rate γ a j : ℂ) ≠ μ := fun he => hn ⟨j, he⟩
    simpa using (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr hj)
  · rintro ⟨j, rfl⟩ h
    have hb := mem_eigenspace_iff.mpr (generator_pauli γ a j)
    rw [h, Submodule.mem_bot] at hb
    exact pauli_ne_zero j hb

/-- For distinct rates, the eigenspace of a listed mode is exactly the corresponding Pauli line. -/
theorem generator_eigenspace {γ : ℝ} {a : Fin 3 → ℝ} (hd : Function.Injective (rate γ a))
    (j : Fin 4) : (generator γ a).eigenspace (rate γ a j : ℂ) = ℂ ∙ pauli j := by
  ext X
  rw [Submodule.mem_span_singleton]
  constructor
  · intro hX
    refine ⟨coordinates X j, ?_⟩
    apply coordinates_injective
    funext k
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, coordinates_pauli]
    by_cases hk : k = j
    · simp [hk]
    · have he : (rate γ a k : ℂ) ≠ (rate γ a j : ℂ) := fun h => hk (hd (Complex.ofReal_injective h))
      have hz := (mul_eq_zero.mp (eigen_coordinates hX k)).resolve_left (sub_ne_zero.mpr he)
      simp [hk, hz]
  · rintro ⟨c, rfl⟩
    rw [mem_eigenspace_iff, map_smul, generator_pauli, smul_comm]

/-- The index of cyclicity in Eq. (2), as the maximum geometric eigenvalue multiplicity. -/
noncomputable def cyclicityIndex (γ : ℝ) (a : Fin 3 → ℝ) : ℕ :=
  sSup {m | ∃ μ : ℂ, (generator γ a).HasEigenvalue μ ∧
    Module.finrank ℂ ((generator γ a).eigenspace μ) = m}

/-- Positive global rate and nonnegative pairwise distinct weights give cyclicity index one. -/
theorem cyclicityIndex_eq_one {γ : ℝ} (hγ : 0 < γ) {a : Fin 3 → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hd : Function.Injective a) : cyclicityIndex γ a = 1 := by
  have he (j : Fin 4) : Module.finrank ℂ ((generator γ a).eigenspace (rate γ a j : ℂ)) = 1 := by
    rw [generator_eigenspace (rates_injective hγ ha hd), finrank_span_singleton (pauli_ne_zero j)]
  have hset : {m | ∃ μ : ℂ, (generator γ a).HasEigenvalue μ ∧
      Module.finrank ℂ ((generator γ a).eigenspace μ) = m} = ({1} : Set ℕ) := by
    ext m
    simp only [Set.mem_ofPred_eq, generator_hasEigenvalue_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨μ, ⟨j, rfl⟩, hj⟩
      exact hj.symm.trans (he j)
    · intro hm
      exact ⟨_, ⟨0, rfl⟩, (he 0).trans hm.symm⟩
  rw [cyclicityIndex, hset, csSup_singleton]

end QatlibQuantumMeasurement.Papers.PauliEvol16
