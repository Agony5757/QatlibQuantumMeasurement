module

import QatlibQuantumMeasurement.Papers.FinitePureEst05.FiniteQuadrature

open scoped ComplexOrder Matrix
open QatlibQuantumMeasurement.Papers.FinitePureEst05

private noncomputable def equatorialAmplitude : ℂ := (1 + Complex.I) / 2

private noncomputable def sixNodes (a : Fin 6) : Fin 2 → ℂ :=
  ![![1, 0], ![0, 1],
    ![equatorialAmplitude, equatorialAmplitude],
    ![equatorialAmplitude, -equatorialAmplitude],
    ![equatorialAmplitude, Complex.I * equatorialAmplitude],
    ![equatorialAmplitude, -Complex.I * equatorialAmplitude]] a

private noncomputable def sixWeights (_ : Fin 6) : ℝ := 1 / 6

private theorem one_word_eq (x y : TensorBasis (Fin 2) 1) :
    x = y ↔ x 0 = y 0 := by
  constructor
  · exact fun h => congrFun h 0
  · intro h
    funext j
    fin_cases j
    exact h

private theorem two_word_eq (x y : TensorBasis (Fin 2) 2) :
    x = y ↔ x 0 = y 0 ∧ x 1 = y 1 := by
  constructor
  · exact fun h => ⟨congrFun h 0, congrFun h 1⟩
  · rintro ⟨h₀, h₁⟩
    funext j
    fin_cases j
    · exact h₀
    · exact h₁

private theorem order_one_projector :
    symmetricProjector (Fin 2) 1 = 1 := by
  have hset : (Finset.univ : Finset (Equiv.Perm (Fin 1))) = {1} := by decide
  have hperm : tensorPerm (ι := Fin 2) (1 : Equiv.Perm (Fin 1)) = 1 := by
    ext x i
    rfl
  rw [symmetricProjector, hset, Finset.sum_singleton, hperm, Matrix.permMatrix_one,
    Fintype.card_perm, Fintype.card_fin]
  norm_num

private theorem swap_ne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide

private theorem order_two_projector_entry (x y : TensorBasis (Fin 2) 2) :
    symmetricProjector (Fin 2) 2 x y =
      (1 / 2 : ℂ) * ((if x = y then 1 else 0) +
        (if x 1 = y 0 ∧ x 0 = y 1 then 1 else 0)) := by
  have hset : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  have hperm : tensorPerm (ι := Fin 2) (1 : Equiv.Perm (Fin 2)) = 1 := by
    ext z i
    rfl
  rw [symmetricProjector, hset, Finset.sum_pair swap_ne, hperm, Matrix.permMatrix_one,
    Fintype.card_perm, Fintype.card_fin]
  norm_num [tensorPerm, Matrix.one_apply, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    two_word_eq, eq_comm]

private theorem order_one_moment : ExactMoment 1 sixNodes sixWeights := by
  apply (exactMoment_iff_coordinates 1 sixNodes sixWeights).2
  intro x y
  simp only [order_one_projector, Matrix.one_apply, one_word_eq, Fintype.card_fin,
    dimensionFactor, Nat.multichoose_two, Fin.prod_univ_one,
    Fin.sum_univ_six]
  generalize x 0 = x₀
  generalize y 0 = y₀
  fin_cases x₀, y₀ <;>
    apply Complex.ext <;>
    norm_num [sixNodes, sixWeights, equatorialAmplitude, Complex.star_def, Complex.mul_re,
      Complex.mul_im, Complex.div_re, Complex.div_im, Complex.normSq]

private theorem order_two_moment : ExactMoment 2 sixNodes sixWeights := by
  apply (exactMoment_iff_coordinates 2 sixNodes sixWeights).2
  intro x y
  simp only [order_two_projector_entry, two_word_eq, Fintype.card_fin, dimensionFactor,
    Nat.multichoose_two, Fin.prod_univ_two,
    Fin.sum_univ_six]
  generalize x 0 = x₀
  generalize x 1 = x₁
  generalize y 0 = y₀
  generalize y 1 = y₁
  fin_cases x₀, x₁, y₀, y₁ <;>
    apply Complex.ext <;>
    norm_num [sixNodes, sixWeights, equatorialAmplitude, Complex.star_def, Complex.mul_re,
      Complex.mul_im, Complex.div_re, Complex.div_im, Complex.normSq]

/-- The six Pauli eigenstates give a positive complete one-copy measurement. -/
private theorem six_node_povm :
    (∀ a, (quadratureEffect 1 (sixNodes a) (sixWeights a)).PosSemidef) ∧
      (∑ a, quadratureEffect 1 (sixNodes a) (sixWeights a)) = symmetricProjector (Fin 2) 1 :=
  exactMoment_povm 1 sixNodes sixWeights (by simp) (by intro a; norm_num [sixWeights])
    order_one_moment

/-- The concrete two-copy moment makes this one-copy qubit POVM attain
fidelity `2/3` for every unit input ket. -/
private theorem six_node_universal (ψ : Fin 2 → ℂ) (hψ : (∑ i, Complex.normSq (ψ i)) = 1) :
    estimateFidelity 1 sixNodes sixWeights ψ = 2 / 3 := by
  have h := universal_fidelity 1 sixNodes sixWeights ψ (by simp) hψ order_two_moment
  norm_num at h ⊢
  exact h
