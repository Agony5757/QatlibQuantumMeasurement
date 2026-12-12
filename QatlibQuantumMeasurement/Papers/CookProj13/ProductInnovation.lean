module

public import QatlibQuantumMeasurement.Papers.CookProj13.BlochFilter
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.CookProj13

open Matrix

variable {S d : Type*} [Fintype S] [DecidableEq S] [Fintype d]

/-- Tensor product of a finite family of local operators in product coordinates. -/
def tensorFamily (A : S → Matrix d d ℂ) : Matrix (S → d) (S → d) ℂ :=
  fun x y => ∏ j, A j (x j) (y j)

private theorem tensor_mul (A B : S → Matrix d d ℂ) :
    tensorFamily A * tensorFamily B = tensorFamily (fun j => A j * B j) := by
  ext x y
  calc
    _ = ∑ z : S → d, ∏ j, A j (x j) (z j) * B j (z j) (y j) := by
      simp only [Matrix.mul_apply, tensorFamily, Finset.prod_mul_distrib]
    _ = ∏ j, ∑ k, A j (x j) k * B j k (y j) :=
      (Fintype.prod_sum (fun (j : S) (k : d) => A j (x j) k * B j k (y j))).symm
    _ = _ := rfl

private theorem tensor_trace (A : S → Matrix d d ℂ) : (tensorFamily A).trace = ∏ j, (A j).trace :=
  (Fintype.prod_sum (fun (j : S) (k : d) => A j k k)).symm

/-- The one-site insertion, with the reference density on every other site. -/
def insertion (ρ : Matrix d d ℂ) (j : S) : Matrix d d ℂ →ₗ[ℂ] Matrix (S → d) (S → d) ℂ where
  toFun A := fun x y => A (x j) (y j) * ∏ i ∈ Finset.univ.erase j, ρ (x i) (y i)
  map_add' A B := by
    ext x y
    change (A (x j) (y j) + B (x j) (y j)) * _ = _
    rw [add_mul]
    rfl
  map_smul' c A := by
    ext x y
    change (c * A (x j) (y j)) * _ = c * (A (x j) (y j) * _)
    exact mul_assoc ..

omit [Fintype d] in
private theorem insertion_tensor (ρ A : Matrix d d ℂ) (j : S) :
    insertion ρ j A = tensorFamily (Function.update (fun _ : S => ρ) j A) := by
  ext x y
  change A (x j) (y j) * (∏ i ∈ Finset.univ.erase j, ρ (x i) (y i)) =
    ∏ i, Function.update (fun _ : S => ρ) j A i (x i) (y i)
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun i hi => (Function.update_of_ne (Finset.mem_erase.mp hi).1 _ _).symm ▸ rfl

/-- The site-insertion formula for a common local tangent of the tensor
power, as in Eq. (4.59). -/
def tangentLift (ρ : Matrix d d ℂ) : Matrix d d ℂ →ₗ[ℂ] Matrix (S → d) (S → d) ℂ :=
  ∑ j, insertion ρ j

omit [Fintype d] in
/-- Evaluate the tangent lift by summing its individual site insertions. -/
theorem tangentLift_apply (ρ A : Matrix d d ℂ) :
    tangentLift (S := S) ρ A = ∑ j : S, insertion ρ j A := by
  simp [tangentLift]

variable [DecidableEq d]

/-- The sum of the same one-site operator with identities on the other sites,
as in Eqs. (4.57)–(4.58). -/
def collective (A : Matrix d d ℂ) : Matrix (S → d) (S → d) ℂ := tangentLift 1 A

omit [Fintype d] in
private theorem collective_adjoint (A : Matrix d d ℂ) :
    (collective (S := S) A)ᴴ = collective (S := S) Aᴴ := by
  simp only [collective, tangentLift_apply, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ext x y
  change star (A (y j) (x j) * ∏ i ∈ Finset.univ.erase j, (1 : Matrix d d ℂ) (y i) (x i)) =
    star (A (y j) (x j)) * ∏ i ∈ Finset.univ.erase j, (1 : Matrix d d ℂ) (x i) (y i)
  rw [star_mul', star_prod]
  congr 1
  exact Finset.prod_congr rfl fun i _ => by simp [Matrix.one_apply, eq_comm]

/-- Left multiplication by a collective operator turns the product state
into the insertion sum with the local product Aρ. -/
theorem collective_left (A ρ : Matrix d d ℂ) :
    collective A * tensorFamily (fun _ : S => ρ) = tangentLift ρ (A * ρ) := by
  simp only [collective, tangentLift_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [insertion_tensor, tensor_mul, insertion_tensor]
  congr 1
  funext i
  by_cases h : i = j <;> simp [h]

/-- Right multiplication gives the insertion sum with the local product ρA. -/
theorem collective_right (A ρ : Matrix d d ℂ) :
    tensorFamily (fun _ : S => ρ) * collective A = tangentLift ρ (ρ * A) := by
  simp only [collective, tangentLift_apply, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [insertion_tensor, tensor_mul, insertion_tensor]
  congr 1
  funext i
  by_cases h : i = j <;> simp [h]

omit [DecidableEq d] in
private theorem trace_tangentLift (ρ A : Matrix d d ℂ) (hρ : ρ.trace = 1) :
    (tangentLift (S := S) ρ A).trace = (Fintype.card S : ℂ) * A.trace := by
  rw [tangentLift_apply, Matrix.trace_sum]
  calc
    _ = ∑ _ : S, A.trace := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [insertion_tensor, tensor_trace, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self]
      have hprod : (∏ i ∈ Finset.univ.erase j, (Function.update (fun _ : S => ρ) j A i).trace) = 1 := by
        refine Finset.prod_eq_one fun i hi => ?_
        rw [Function.update_of_ne (Finset.mem_erase.mp hi).1, hρ]
      rw [hprod, mul_one]
    _ = _ := by simp

omit [Fintype d] [DecidableEq d] in
private theorem tangentLift_self (ρ : Matrix d d ℂ) :
    tangentLift (S := S) ρ ρ = (Fintype.card S : ℂ) • tensorFamily (fun _ : S => ρ) := by
  rw [tangentLift_apply]
  have hterm (j : S) : insertion ρ j ρ = tensorFamily (fun _ : S => ρ) := by
    rw [insertion_tensor]
    congr 1
    funext i
    by_cases h : i = j <;> simp [h]
  simp [hterm, ← Nat.cast_smul_eq_nsmul ℂ]

/-- The collective expectation of a one-site observable on the product
state equals the site count times its single-site expectation, Eq. (4.67). -/
theorem collective_trace (A ρ : Matrix d d ℂ) (hρ : ρ.trace = 1) :
    (collective A * tensorFamily (fun _ : S => ρ)).trace = (Fintype.card S : ℂ) * (A * ρ).trace := by
  rw [collective_left, trace_tangentLift ρ _ hρ]

/-- For a common local coupling, the actual centered collective
innovation is already a product tangent. This is the noise term of the
projection calculation leading to Eqs. (4.71) and (4.105). -/
theorem collective_innovation (L ρ : Matrix d d ℂ) (hρ : ρ.trace = 1) :
    innovation (collective L) (tensorFamily (fun _ : S => ρ)) = tangentLift ρ (innovation L ρ) := by
  have hlin : collective L * tensorFamily (fun _ : S => ρ) +
      tensorFamily (fun _ : S => ρ) * (collective L)ᴴ = tangentLift ρ (L * ρ + ρ * Lᴴ) := by
    rw [collective_adjoint, collective_left, collective_right, map_add]
  rw [innovation_centered, hlin, trace_tangentLift ρ _ hρ, innovation_centered,
    map_sub, map_smul, tangentLift_self, smul_smul, mul_comm (L * ρ + ρ * Lᴴ).trace]

/-- The collective Hamiltonian commutator is the insertion lift of the
single-qubit commutator, the unprojected identity behind Eq. (4.69). -/
theorem collective_commutator (H ρ : Matrix d d ℂ) :
    collective H * tensorFamily (fun _ : S => ρ) - tensorFamily (fun _ : S => ρ) * collective H =
      tangentLift ρ (H * ρ - ρ * H) := by
  rw [collective_left, collective_right, map_sub]

/-- For every finite number of qubits, the collective Z innovation has
the coefficient vector in Eq. (4.105) in the product tangent. -/
theorem collective_z_innovation (κ : ℝ) (x : Fin 3 → ℝ) :
    innovation (collective (coupling κ)) (tensorFamily (fun _ : S => blochState x)) =
      tangentLift (blochState x) (blochTangent (blochNoise κ x)) := by
  rw [collective_innovation _ _ (bloch_state_trace x), qubit_innovation]

end QatlibQuantumMeasurement.Papers.CookProj13
