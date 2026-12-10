module

public import QatlibQuantumMeasurement.Papers.MpoTomog24.ThirdMomentTrace
public import Mathlib.Analysis.Matrix.PosDef

/-! The first two tensor moments give a probability-normalized spherical POVM
and the two-copy isometry used by the constrained estimator. -/

public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.MpoTomog24

open scoped Kronecker ComplexOrder

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [Nonempty I] [Nonempty J]

omit [DecidableEq I] [Nonempty I] [Nonempty J] in
/-- Scaling each spherical projector by dimension over the outcome count
gives the corresponding measurement effect. -/
@[expose] noncomputable def sphericalEffect (P : J → Matrix I I ℂ) (k : J) :
    Matrix I I ℂ := ((Fintype.card I : ℝ) / (Fintype.card J : ℝ)) • P k

omit [DecidableEq I] [Nonempty I] [Nonempty J] in
/-- The scaling from a spherical projector to an effect scales its Born score. -/
theorem born_sphericalEffect (P : J → Matrix I I ℂ) (k : J) (X : Matrix I I ℂ) :
    born (sphericalEffect P k) X = (Fintype.card I : ℝ) / (Fintype.card J : ℝ) * born (P k) X := by
  simp [born, sphericalEffect, Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul]

/-- The first spherical tensor moment normalizes the effects to the identity. -/
theorem sum_sphericalEffect {t : ℕ} (ht : 1 ≤ t)
    (P : J → Matrix I I ℂ) (hDesign : UniformTensorMoments t P) :
    ∑ k, sphericalEffect P k = (1 : Matrix I I ℂ) := by
  have h : (∑ k, P k) = ((Fintype.card J : ℂ) / (Fintype.card I : ℂ)) •
      (1 : Matrix I I ℂ) := by
    ext i j
    have htensor := congrArg (fun A : Matrix (Fin 1 → I) (Fin 1 → I) ℂ =>
      A (fun _ => i) (fun _ => j)) (hDesign 1 (by decide) ht)
    have hperm : (default : Equiv.Perm (Fin 1)) = 1 := Subsingleton.elim _ _
    have hfun : ((fun _ : Fin 1 => i) = fun _ => j) ↔ i = j :=
      ⟨fun h => congrFun h 0, fun h => by rw [h]⟩
    simpa [Matrix.sum_apply, copyTensor, copyPermutation, Fintype.sum_unique, hperm, hfun, Matrix.one_apply,
      Nat.ascFactorial_succ] using htensor
  simp only [sphericalEffect, ← Finset.smul_sum, h]
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
  have hD : (Fintype.card I : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hK : (Fintype.card J : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  push_cast
  rw [show (Fintype.card I : ℂ) / (Fintype.card J : ℂ) *
    ((Fintype.card J : ℂ) / (Fintype.card I : ℂ)) = 1 by field_simp, one_smul]

/-- The second tensor moment of the normalized spherical measurement
becomes the identity-plus-swap relation in the pair-indexed representation. -/
theorem sphericalEffect_uniformSecondMoment {t : ℕ} (ht : 2 ≤ t)
    (P : J → Matrix I I ℂ) (hDesign : UniformTensorMoments t P) :
    UniformSecondMoment (sphericalEffect P) := by
  classical
  unfold UniformSecondMoment
  ext a b
  let x : Fin 2 → I := Fin.cons a.1 (fun _ => a.2)
  let y : Fin 2 → I := Fin.cons b.1 (fun _ => b.2)
  have hId : x = y ∘ (1 : Equiv.Perm (Fin 2)) ↔ a = b := by
    constructor
    · intro h
      exact Prod.ext (congrFun h 0) (congrFun h 1)
    · rintro rfl
      rfl
  have hSwap : x = y ∘ Equiv.swap 0 1 ↔ a = b.swap := by
    constructor
    · intro h
      exact Prod.ext (by simpa [x, y] using congrFun h 0) (by simpa [x, y] using congrFun h 1)
    · intro h
      funext i
      fin_cases i
      · simpa [x, y] using congrArg Prod.fst h
      · simpa [x, y] using congrArg Prod.snd h
  have htensor := congrArg (fun A : Matrix (Fin 2 → I) (Fin 2 → I) ℂ => A x y)
    (hDesign 2 (by decide) ht)
  simp only [Matrix.sum_apply, Matrix.smul_apply, copyTensor, copyPermutation,
    Fin.prod_univ_two, perm_sum_two, hId, hSwap] at htensor
  change (∑ k, P k a.1 b.1 * P k a.2 b.2) = _ at htensor
  let D := (Fintype.card I : ℂ)
  let K := (Fintype.card J : ℂ)
  have hD : D ≠ 0 := by
    change (Fintype.card I : ℂ) ≠ 0
    exact_mod_cast (Fintype.card_ne_zero (α := I))
  have hK : K ≠ 0 := by
    change (Fintype.card J : ℂ) ≠ 0
    exact_mod_cast (Fintype.card_ne_zero (α := J))
  have hDp : D+1 ≠ 0 := by
    change (Fintype.card I : ℂ) + 1 ≠ 0
    exact_mod_cast (Nat.succ_ne_zero (Fintype.card I))
  let z : ℂ := (if a = b then 1 else 0) + (if a = b.swap then 1 else 0)
  have hCoeff : (D/K)^2 * (K / ((Fintype.card I).ascFactorial 2 : ℂ)) = D/(K*(D+1)) := by
    rw [Nat.ascFactorial_eq_prod_range]
    norm_num [Finset.prod_range_succ]
    change (D/K)^2 * (K/(D*(D+1))) = _
    field_simp
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, sphericalEffect,
    Matrix.smul_apply, Complex.real_smul, Matrix.add_apply, Matrix.one_apply, copySwap, smul_eq_mul]
  push_cast
  change (∑ k, (D/K * P k a.1 b.1) * (D/K * P k a.2 b.2)) = (D/(K*(D+1))) * z
  calc
    _ = (D/K)^2 * ∑ k, P k a.1 b.1 * P k a.2 b.2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    _ = _ := by rw [htensor, smul_eq_mul, ← mul_assoc, hCoeff]

end QatlibQuantumMeasurement.Papers.MpoTomog24
