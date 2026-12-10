module

public import QatlibQuantumMeasurement.Papers.GaussianDyn26.HomodyneIdentifiability
public import Mathlib.Algebra.MvPolynomial.Equiv
public import QatlibQuantumMeasurement.Papers.GaussianDyn26.PolynomialNullity
import Mathlib.Tactic.Ring

public section

set_option autoImplicit false

open scoped BigOperators Matrix
open MeasureTheory

namespace QatlibQuantumMeasurement.Papers.GaussianDyn26

variable {N : Type*} [Fintype N] [DecidableEq N]

private def pairProduct {R : Type*} [CommMagma R] (v : N → R) : Sym2 N → R :=
  Sym2.lift ⟨fun i j => v i * v j, fun i j => mul_comm (v i) (v j)⟩

private def pairCount (s : Sym2 N) : ℕ :=
  Fintype.card {p : N × N // Sym2.mk p.1 p.2 = s}

private def packCovariance (A : Matrix N N ℝ) (hA : A.IsSymm) : Sym2 N → ℝ :=
  Sym2.lift ⟨fun i j => A i j, fun i j => (hA.apply i j).symm⟩

private def unpackCovariance (x : Sym2 N → ℝ) : Matrix N N ℝ :=
  Matrix.of fun i j => x (Sym2.mk i j)

omit [Fintype N] [DecidableEq N] in
private theorem unpackCovariance_symm (x : Sym2 N → ℝ) : (unpackCovariance x).IsSymm := by
  ext i j
  change x (Sym2.mk j i) = x (Sym2.mk i j)
  rw [Sym2.eq_swap]

omit [Fintype N] [DecidableEq N] in
private theorem pack_unpack (x : Sym2 N → ℝ) :
    packCovariance (unpackCovariance x) (unpackCovariance_symm x) = x := by
  funext s
  induction s using Sym2.ind with
  | _ i j => rfl

private noncomputable def meanWindow {R : Type*} [CommRing R] (T : Matrix N N R)
    (b : N → R) (t : ℕ) : Matrix N N R :=
  Matrix.of fun i j => (b ᵥ* T ^ (t + ((Fintype.equivFin N) i : ℕ))) j

private noncomputable def covarianceWindow {R : Type*} [CommRing R] (T : Matrix N N R)
    (b : N → R) (t : ℕ) : Matrix (Sym2 N) (Sym2 N) R :=
  Matrix.of fun i j => (pairCount j : R) *
    pairProduct (b ᵥ* T ^ (t + ((Fintype.equivFin (Sym2 N)) i : ℕ))) j

private theorem meanWindow_apply (T : Matrix N N ℝ) (b x : N → ℝ) (t : ℕ) (i : N) :
    (meanWindow T b t).mulVec x i = homodyne T b x (t + ((Fintype.equivFin N) i : ℕ)) := by
  rw [homodyne, Matrix.dotProduct_mulVec]
  rfl

private theorem quadratic_pairs (v : N → ℝ) (A : Matrix N N ℝ) (hA : A.IsSymm) :
    v ⬝ᵥ A.mulVec v =
      ∑ s, (pairCount s : ℝ) * pairProduct v s * packCovariance A hA s := by
  calc
    _ = ∑ p : N × N, (v p.1 * v p.2) * A p.1 p.2 := by
      rw [dotProduct, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by
      rw [← Fintype.sum_fiberwise (fun p : N × N => Sym2.mk p.1 p.2)]
      apply Finset.sum_congr rfl
      intro s _
      have ht (p : {p : N × N // Sym2.mk p.1 p.2 = s}) :
          (v p.val.1 * v p.val.2) * A p.val.1 p.val.2 = pairProduct v s * packCovariance A hA s :=
        congrArg (fun r => pairProduct v r * packCovariance A hA r) p.property
      simp_rw [ht]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
      rfl

private theorem covarianceWindow_apply (T A : Matrix N N ℝ) (hA : A.IsSymm) (b : N → ℝ)
    (t : ℕ) (i : Sym2 N) :
    (covarianceWindow T b t).mulVec (packCovariance A hA) i =
      homodyneCov T b A (t + ((Fintype.equivFin (Sym2 N)) i : ℕ)) := by
  let F := T ^ (t + ((Fintype.equivFin (Sym2 N)) i : ℕ))
  change ∑ s, (pairCount s : ℝ) * pairProduct (b ᵥ* F) s * packCovariance A hA s =
    b ⬝ᵥ (F * A * Fᵀ).mulVec b
  have hv : Fᵀ.mulVec b = b ᵥ* F := by
    simpa only [Matrix.transpose_transpose] using (Matrix.vecMul_transpose Fᵀ b).symm
  rw [← quadratic_pairs, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec b F, hv]

private theorem map_meanWindow {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (T : Matrix N N R) (b : N → R) (t : ℕ) :
    (meanWindow T b t).map f = meanWindow (T.map f) (f ∘ b) t := by
  ext i j
  change f ((b ᵥ* T ^ (t + ((Fintype.equivFin N) i : ℕ))) j) =
    ((f ∘ b) ᵥ* (T.map f) ^ (t + ((Fintype.equivFin N) i : ℕ))) j
  rw [← Matrix.map_pow, ← RingHom.map_vecMul]

omit [Fintype N] [DecidableEq N] in
private theorem map_pairProduct {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (v : N → R) (s : Sym2 N) :
    f (pairProduct v s) = pairProduct (f ∘ v) s := by
  induction s using Sym2.ind with
  | _ i j => exact map_mul f (v i) (v j)

private theorem map_covarianceWindow {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (T : Matrix N N R) (b : N → R) (t : ℕ) :
    (covarianceWindow T b t).map f = covarianceWindow (T.map f) (f ∘ b) t := by
  ext i j
  let k := t + ((Fintype.equivFin (Sym2 N)) i : ℕ)
  change f ((pairCount j : R) * pairProduct (b ᵥ* T ^ k) j) =
    (pairCount j : S) * pairProduct ((f ∘ b) ᵥ* (T.map f) ^ k) j
  rw [map_mul, map_natCast, map_pairProduct, ← Matrix.map_pow]
  have hf : (f ∘ (b ᵥ* T ^ k)) = ((f ∘ b) ᵥ* (T ^ k).map f) :=
    funext (fun j => RingHom.map_vecMul f (T ^ k) b j)
  rw [hf]

private theorem has_nonzero_dets (b : N → ℝ) (hb : b ≠ 0) (t : ℕ) :
    ∃ T : Matrix N N ℝ, (meanWindow T b t).det ≠ 0 ∧ (covarianceWindow T b t).det ≠ 0 := by
  obtain ⟨T, hm, hc⟩ := exists_identifying_evolution b hb
  refine ⟨T, ?_, ?_⟩
  · apply isUnit_iff_ne_zero.mp
    apply (Matrix.isUnit_iff_isUnit_det _).mp
    apply Matrix.mulVec_injective_iff_isUnit.mp
    intro x y h
    apply hm t x y
    intro i hi
    let j := (Fintype.equivFin N).symm ⟨i, hi⟩
    simpa [meanWindow_apply, j] using congrFun h j
  · apply isUnit_iff_ne_zero.mp
    apply (Matrix.isUnit_iff_isUnit_det _).mp
    apply Matrix.mulVec_injective_iff_isUnit.mp
    intro x y h
    have he := hc t (unpackCovariance x) (unpackCovariance y)
      (unpackCovariance_symm x) (unpackCovariance_symm y)
    have heq : unpackCovariance x = unpackCovariance y := by
      apply he
      intro i hi
      let j := (Fintype.equivFin (Sym2 N)).symm ⟨i, (Sym2.card (α := N)).symm ▸ hi⟩
      have hj := congrFun h j
      rw [← pack_unpack x, ← pack_unpack y, covarianceWindow_apply, covarianceWindow_apply] at hj
      simpa [j] using hj
    funext j
    induction j using Sym2.ind with
    | _ i j => exact congrArg (fun A : Matrix N N ℝ => A i j) heq

/-- At each fixed starting time, the exceptional observation matrices
are described by the zero set of a nonzero polynomial in the entries
of the real transfer matrix. Outside that zero set both actual
homodyne windows identify their respective parts of the state. -/
theorem exists_identifiability_certificate (b : N → ℝ) (hb : b ≠ 0) (t : ℕ) :
    ∃ p : MvPolynomial (N × N) ℝ, p ≠ 0 ∧ ∀ z : N × N → ℝ,
      MvPolynomial.eval z p ≠ 0 →
      let T : Matrix N N ℝ := Matrix.of fun i j => z (i,j)
      (∀ x y : N → ℝ, (∀ i < Fintype.card N, homodyne T b x (t+i) = homodyne T b y (t+i)) → x = y) ∧
      (∀ A B : Matrix N N ℝ, A.IsSymm → B.IsSymm →
        (∀ i < (Fintype.card N + 1).choose 2, homodyneCov T b A (t+i) = homodyneCov T b B (t+i)) →
          A = B) := by
  let X : Matrix N N (MvPolynomial (N × N) ℝ) := Matrix.of fun i j => MvPolynomial.X (i,j)
  let Cb : N → MvPolynomial (N × N) ℝ := MvPolynomial.C ∘ b
  let p := (meanWindow X Cb t).det * (covarianceWindow X Cb t).det
  have he (z : N × N → ℝ) :
      MvPolynomial.eval z p = (meanWindow (Matrix.of fun i j => z (i,j)) b t).det *
        (covarianceWindow (Matrix.of fun i j => z (i,j)) b t).det := by
    have hx : X.map (MvPolynomial.eval z) = Matrix.of fun i j => z (i,j) := by
      ext i j
      exact MvPolynomial.eval_X (i,j)
    have hb' : MvPolynomial.eval z ∘ Cb = b := by
      funext i
      exact MvPolynomial.eval_C (b i)
    dsimp only [p]
    rw [map_mul, RingHom.map_det, RingHom.map_det]
    change ((meanWindow X Cb t).map (MvPolynomial.eval z)).det *
      ((covarianceWindow X Cb t).map (MvPolynomial.eval z)).det = _
    rw [map_meanWindow, map_covarianceWindow, hx, hb']
  refine ⟨p, ?_, ?_⟩
  · obtain ⟨T, hmean, hcov⟩ := has_nonzero_dets b hb t
    intro hp
    have hh := he (fun z => T z.1 z.2)
    rw [hp, map_zero] at hh
    exact (mul_ne_zero hmean hcov) hh.symm
  · intro z hz
    rw [he] at hz
    let T : Matrix N N ℝ := Matrix.of fun i j => z (i,j)
    have uMean : IsUnit (meanWindow T b t) := (Matrix.isUnit_iff_isUnit_det _).2
      (isUnit_iff_ne_zero.2 (left_ne_zero_of_mul hz))
    have uCov : IsUnit (covarianceWindow T b t) := (Matrix.isUnit_iff_isUnit_det _).2
      (isUnit_iff_ne_zero.2 (right_ne_zero_of_mul hz))
    refine ⟨?_, ?_⟩
    · intro x y h
      apply Matrix.mulVec_injective_of_isUnit uMean
      funext i
      rw [meanWindow_apply, meanWindow_apply]
      exact h _ ((Fintype.equivFin N) i).isLt
    · intro A B hA hB h
      have hEq : packCovariance A hA = packCovariance B hB := by
        apply Matrix.mulVec_injective_of_isUnit uCov
        funext i
        rw [covarianceWindow_apply, covarianceWindow_apply]
        exact h _ (by simpa only [Sym2.card] using ((Fintype.equivFin (Sym2 N)) i).isLt)
      ext i j
      exact congrFun hEq (Sym2.mk i j)

/-- Theorem 3 for a fixed nonzero homodyne direction. For almost every
real transfer matrix in product Lebesgue measure, both original windows
identify the state. The exceptional null set can be chosen independently
of the discrete starting time. Known additive covariance noise is removed
from the observations before this reconstruction. -/
theorem ae_identifying_windows (b : N → ℝ) (hb : b ≠ 0) :
    ∀ᵐ z : N × N → ℝ, ∀ t : ℕ,
      let T : Matrix N N ℝ := Matrix.of fun i j => z (i,j)
      (∀ x y : N → ℝ, (∀ i < Fintype.card N, homodyne T b x (t+i) = homodyne T b y (t+i)) → x = y) ∧
      (∀ A B : Matrix N N ℝ, A.IsSymm → B.IsSymm →
        (∀ i < (Fintype.card N + 1).choose 2, homodyneCov T b A (t+i) = homodyneCov T b B (t+i)) →
            A = B) := by
  rw [MeasureTheory.ae_all_iff]
  intro t
  obtain ⟨p, hp, h⟩ := exists_identifiability_certificate b hb t
  filter_upwards [ae_eval_ne_zero p hp] with z hz
  exact h z hz

end QatlibQuantumMeasurement.Papers.GaussianDyn26
