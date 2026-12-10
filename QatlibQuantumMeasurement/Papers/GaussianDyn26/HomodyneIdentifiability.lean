module

public import QatlibQuantumMeasurement.Papers.GaussianDyn26.HomodyneRecurrence
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Ring

public section

set_option autoImplicit false

open scoped BigOperators Matrix

namespace QatlibQuantumMeasurement.Papers.GaussianDyn26

variable {N : Type*} [Fintype N] [DecidableEq N]

private theorem power_window_inj {J : Type*} [Fintype J] (z x y : J → ℝ)
    (hz : Function.Injective z) (hne : ∀ j, z j ≠ 0)
    (t : ℕ) (h : ∀ i < Fintype.card J,
      (∑ j, z j ^ (t+i) * x j) = ∑ j, z j ^ (t+i) * y j) : x = y := by
  let e := Fintype.equivFin J
  let nodes := z ∘ e.symm
  let V := (Matrix.vandermonde nodes)ᵀ
  have hV : IsUnit V := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr (hz.comp e.symm.injective))
  let a (v : J → ℝ) (j : Fin (Fintype.card J)) := nodes j ^ t * v (e.symm j)
  have ha : V.mulVec (a x) = V.mulVec (a y) := by
    ext i
    have hc (v : J → ℝ) :
        (∑ j, V i j * a v j) = ∑ j, z j ^ (t + (i : ℕ)) * v j := by
      apply Fintype.sum_equiv e.symm
      intro j
      change nodes j ^ (i : ℕ) * (nodes j ^ t * v (e.symm j)) =
        nodes j ^ (t + (i : ℕ)) * v (e.symm j)
      rw [pow_add]
      ring
    exact (hc x).trans ((h i i.isLt).trans (hc y).symm)
  funext j
  have hj := congrFun (Matrix.mulVec_injective_of_isUnit hV ha) (e j)
  simp only [a, nodes, Function.comp_apply, Equiv.symm_apply_apply] at hj
  exact mul_left_cancel₀ (pow_ne_zero _ (hne j)) hj

private theorem homodyne_diag_eq (z b x : N → ℝ) (k : ℕ) :
    homodyne (Matrix.diagonal z) b x k = ∑ j, z j ^ k * (b j * x j) := by
  rw [homodyne, Matrix.diagonal_pow, dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.mulVec_diagonal, Pi.pow_apply]
  ring

private theorem diagonal_first_moment_injective (z b x y : N → ℝ)
    (hz : Function.Injective z) (hne : ∀ j, z j ≠ 0) (hb : ∀ j, b j ≠ 0)
    (t : ℕ) (h : ∀ i < Fintype.card N,
      homodyne (Matrix.diagonal z) b x (t+i) = homodyne (Matrix.diagonal z) b y (t+i)) : x = y := by
  have hxy := power_window_inj z (fun j => b j * x j) (fun j => b j * y j) hz hne t
    (by simpa only [homodyne_diag_eq] using h)
  funext j
  exact mul_left_cancel₀ (hb j) (congrFun hxy j)

/-- The eigenvalue on an unordered pair for the covariance transfer of a
real diagonal dynamics. -/
def pairNode (z : N → ℝ) : Sym2 N → ℝ :=
  Sym2.lift ⟨fun i j => z i * z j, fun i j => mul_comm (z i) (z j)⟩

private def pairReadout (b : N → ℝ) (A : Matrix N N ℝ) (hA : A.IsSymm) : Sym2 N → ℝ :=
  Sym2.lift ⟨fun i j => b i * b j * A i j, fun i j => by
    change b i * b j * A i j = b j * b i * A j i
    rw [mul_comm (b i) (b j), hA.apply i j]⟩

private def pairMultiplicity (s : Sym2 N) : ℝ :=
  (Fintype.card { p : N × N // Sym2.mk p.1 p.2 = s } : ℕ)

private theorem pairMultiplicity_ne_zero (s : Sym2 N) : pairMultiplicity s ≠ 0 := by
  induction s using Sym2.ind with
  | _ i j =>
    have : Nonempty { p : N × N // Sym2.mk p.1 p.2 = s(i,j) } := ⟨⟨(i,j), rfl⟩⟩
    unfold pairMultiplicity
    exact_mod_cast (Fintype.card_ne_zero (α := { p : N × N // Sym2.mk p.1 p.2 = s(i,j) }))

private theorem homodyne_cov_diag_eq (z b : N → ℝ) (A : Matrix N N ℝ) (hA : A.IsSymm) (k : ℕ) :
    homodyneCov (Matrix.diagonal z) b A k =
      ∑ s, (pairNode z s) ^ k * (pairMultiplicity s * pairReadout b A hA s) := by
  calc
    _ = ∑ p : N × N, (z p.1 * z p.2) ^ k * (b p.1 * b p.2 * A p.1 p.2) := by
      rw [homodyneCov, Matrix.diagonal_pow, Matrix.diagonal_transpose, dotProduct,
        Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      simp only [Pi.pow_apply, mul_pow]
      ring
    _ = _ := by
      rw [← Fintype.sum_fiberwise (fun p : N × N => Sym2.mk p.1 p.2)]
      apply Finset.sum_congr rfl
      intro s _
      have hconst (p : { p : N × N // Sym2.mk p.1 p.2 = s }) :
          (z p.val.1 * z p.val.2) ^ k * (b p.val.1 * b p.val.2 * A p.val.1 p.val.2) =
            pairNode z s ^ k * pairReadout b A hA s := by
        exact congrArg (fun r => pairNode z r ^ k * pairReadout b A hA r) p.property
      simp_rw [hconst]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      unfold pairMultiplicity
      ring

private theorem diagonal_covariance_injective (z b : N → ℝ) (A B : Matrix N N ℝ)
    (hA : A.IsSymm) (hB : B.IsSymm) (hz : Function.Injective (pairNode z))
    (hne : ∀ j, z j ≠ 0) (hb : ∀ j, b j ≠ 0)
    (t : ℕ) (h : ∀ i < (Fintype.card N + 1).choose 2,
      homodyneCov (Matrix.diagonal z) b A (t+i) = homodyneCov (Matrix.diagonal z) b B (t+i)) :
    A = B := by
  have hnode : ∀ s, pairNode z s ≠ 0 := by
    intro s
    induction s using Sym2.ind with
    | _ i j => exact mul_ne_zero (hne i) (hne j)
  have hAB := power_window_inj (pairNode z)
    (fun s => pairMultiplicity s * pairReadout b A hA s)
    (fun s => pairMultiplicity s * pairReadout b B hB s) hz hnode t (by
      intro i hi
      rw [← homodyne_cov_diag_eq z b A hA, ← homodyne_cov_diag_eq z b B hB]
      exact h i (by simpa only [Sym2.card] using hi))
  ext i j
  have hpair := mul_left_cancel₀ (pairMultiplicity_ne_zero (s(i,j) : Sym2 N)) (congrFun hAB s(i,j))
  exact mul_left_cancel₀ (mul_ne_zero (hb i) (hb j)) hpair


private theorem change_basis_pow (P : (Matrix N N ℝ)ˣ) (D : Matrix N N ℝ) (k : ℕ) :
    ((P : Matrix N N ℝ) * D * (↑P⁻¹ : Matrix N N ℝ)) ^ k =
      (P : Matrix N N ℝ) * D ^ k * (↑P⁻¹ : Matrix N N ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    simp only [mul_assoc]
    rw [← mul_assoc (↑P⁻¹ : Matrix N N ℝ) (↑P : Matrix N N ℝ), Units.inv_mul, one_mul]

private theorem mean_change_basis (P : (Matrix N N ℝ)ˣ) (D : Matrix N N ℝ)
    (b x : N → ℝ) (k : ℕ) :
    homodyne ((P : Matrix N N ℝ) * D * (↑P⁻¹ : Matrix N N ℝ)) b x k =
      homodyne D (b ᵥ* (P : Matrix N N ℝ)) ((↑P⁻¹ : Matrix N N ℝ).mulVec x) k := by
  rw [homodyne, change_basis_pow, homodyne, mul_assoc (P : Matrix N N ℝ)]
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec]

private theorem covariance_change_basis (P : (Matrix N N ℝ)ˣ) (D A : Matrix N N ℝ)
    (b : N → ℝ) (k : ℕ) :
    homodyneCov ((P : Matrix N N ℝ) * D * (↑P⁻¹ : Matrix N N ℝ)) b A k =
      homodyneCov D (b ᵥ* (P : Matrix N N ℝ))
        ((↑P⁻¹ : Matrix N N ℝ) * A * (↑P⁻¹ : Matrix N N ℝ)ᵀ) k := by
  let R := D ^ k * ((↑P⁻¹ : Matrix N N ℝ) * A * (↑P⁻¹ : Matrix N N ℝ)ᵀ) * (D ^ k)ᵀ
  have h : ((P : Matrix N N ℝ) * D ^ k * (↑P⁻¹ : Matrix N N ℝ)) * A *
      ((P : Matrix N N ℝ) * D ^ k * (↑P⁻¹ : Matrix N N ℝ))ᵀ =
        (P : Matrix N N ℝ) * R * (P : Matrix N N ℝ)ᵀ := by
    simp only [R, Matrix.transpose_mul, mul_assoc]
  rw [homodyneCov, change_basis_pow, h, homodyneCov]
  change b ⬝ᵥ (((P : Matrix N N ℝ) * R * (P : Matrix N N ℝ)ᵀ).mulVec b) =
    (b ᵥ* (P : Matrix N N ℝ)) ⬝ᵥ (R.mulVec (b ᵥ* (P : Matrix N N ℝ)))
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
  have hvec : (P : Matrix N N ℝ)ᵀ.mulVec b = b ᵥ* (P : Matrix N N ℝ) := by
    simpa only [Matrix.transpose_transpose] using (Matrix.vecMul_transpose (P : Matrix N N ℝ)ᵀ b).symm
  rw [hvec]

/-- The finite displacement window of Theorem 3 uniquely determines the
input in any real eigenbasis in which each mode is observed and the
nonzero eigenvalues are distinct. -/
theorem eigenbasis_first_moment_injective (P : (Matrix N N ℝ)ˣ) (z b x y : N → ℝ)
    (hz : Function.Injective z) (hne : ∀ j, z j ≠ 0)
    (hb : ∀ j, (b ᵥ* (P : Matrix N N ℝ)) j ≠ 0)
    (t : ℕ) (h : ∀ i < Fintype.card N,
      homodyne ((P : Matrix N N ℝ) * Matrix.diagonal z * (↑P⁻¹ : Matrix N N ℝ)) b x (t+i) =
      homodyne ((P : Matrix N N ℝ) * Matrix.diagonal z * (↑P⁻¹ : Matrix N N ℝ)) b y (t+i)) :
      x = y := by
  apply Matrix.mulVec_injective_of_isUnit P⁻¹.isUnit
  apply diagonal_first_moment_injective z _ _ _ hz hne hb t
  simpa only [mean_change_basis] using h

omit [DecidableEq N] in
private theorem sandwich_isSymm (P A : Matrix N N ℝ) (hA : A.IsSymm) :
    (P * A * Pᵀ).IsSymm := by
  change (P * A * Pᵀ)ᵀ = _
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hA.eq, mul_assoc]

/-- The symmetric-square window of Theorem 3 determines a covariance when
the real eigenbasis is observed in every mode and the unordered products
of nonzero eigenvalues are distinct. The input and the physical readout
are carried through the same change of basis. -/
theorem eigenbasis_covariance_injective (P : (Matrix N N ℝ)ˣ) (z b : N → ℝ)
    (A B : Matrix N N ℝ) (hA : A.IsSymm) (hB : B.IsSymm)
    (hz : Function.Injective (pairNode z)) (hne : ∀ j, z j ≠ 0)
    (hb : ∀ j, (b ᵥ* (P : Matrix N N ℝ)) j ≠ 0)
    (t : ℕ) (h : ∀ i < (Fintype.card N + 1).choose 2,
      homodyneCov ((P : Matrix N N ℝ) * Matrix.diagonal z * (↑P⁻¹ : Matrix N N ℝ)) b A (t+i) =
      homodyneCov ((P : Matrix N N ℝ) * Matrix.diagonal z * (↑P⁻¹ : Matrix N N ℝ)) b B (t+i)) :
      A = B := by
  have hAB := diagonal_covariance_injective z _ _ _ (sandwich_isSymm ↑P⁻¹ A hA)
    (sandwich_isSymm ↑P⁻¹ B hB) hz hne hb t (by simpa only [covariance_change_basis] using h)
  have separate (M : Matrix N N ℝ) :
      (P : Matrix N N ℝ) * ((↑P⁻¹ : Matrix N N ℝ) * M * (↑P⁻¹ : Matrix N N ℝ)ᵀ) *
        (P : Matrix N N ℝ)ᵀ = M := by
    rw [← mul_assoc (P : Matrix N N ℝ), ← mul_assoc (P : Matrix N N ℝ),
      Units.mul_inv, one_mul, mul_assoc, ← Matrix.transpose_mul, Units.mul_inv,
      Matrix.transpose_one, mul_one]
  rw [← separate A, ← separate B, hAB]


omit [DecidableEq N] in
private theorem exists_resolving_spectrum :
    ∃ z : N → ℝ, (∀ i, 0 < z i) ∧ Function.Injective z ∧ Function.Injective (pairNode z) := by
  let e := Fintype.equivFin N
  let p (i : N) := Nat.nth Nat.Prime (e i)
  have hp (i : N) : (p i).Prime := Nat.prime_nth_prime (e i)
  have hpinj : Function.Injective p :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective.comp (Fin.val_injective.comp e.injective)
  refine ⟨fun i => (p i : ℝ), ?_, ?_, ?_⟩
  · intro i
    change (0 : ℝ) < p i
    exact_mod_cast (hp i).pos
  · intro i j h
    change (p i : ℝ) = p j at h
    exact hpinj (by exact_mod_cast h)
  · intro a b h
    induction a using Sym2.ind with
    | _ i j =>
      induction b using Sym2.ind with
      | _ k l =>
        have hmul : p i * p j = p k * p l := by
          change (p i : ℝ) * (p j : ℝ) = (p k : ℝ) * (p l : ℝ) at h
          exact_mod_cast h
        have hdvd : p i ∣ p k * p l := hmul ▸ dvd_mul_right (p i) (p j)
        rcases (hp i).dvd_mul.mp hdvd with h | h
        · have hik : i = k := hpinj ((Nat.prime_dvd_prime_iff_eq (hp i) (hp k)).mp h)
          subst k
          have hjl : j = l := hpinj (mul_left_cancel₀ (hp i).ne_zero hmul)
          subst l
          rfl
        · have hil : i = l := hpinj ((Nat.prime_dvd_prime_iff_eq (hp i) (hp l)).mp h)
          subst l
          rw [mul_comm (p k)] at hmul
          have hjk : j = k := hpinj (mul_left_cancel₀ (hp i).ne_zero hmul)
          subst k
          exact Sym2.eq_swap


private theorem exists_uniform_basis (b : N → ℝ) (hb : b ≠ 0) :
    ∃ P : (Matrix N N ℝ)ˣ, b ᵥ* (P : Matrix N N ℝ) = 1 := by
  have h : ∃ i, b i ≠ 0 := by
    by_contra! h
    exact hb (funext h)
  obtain ⟨i, hi⟩ := h
  let u : N → ℝ := Pi.single i (b i)⁻¹
  let v : N → ℝ := fun j => 1 - b j
  let M : Matrix N N ℝ := 1 + Matrix.vecMulVec u v
  have hdet : M.det = (b i)⁻¹ := by
    dsimp only [M]
    rw [Matrix.vecMulVec_eq (ι := Unit), Matrix.det_one_add_replicateCol_mul_replicateRow]
    dsimp only [u]
    rw [dotProduct_single]
    dsimp [v]
    field_simp
    ring
  have hM : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).2 (by
    rw [hdet]; exact (isUnit_iff_ne_zero.mpr (inv_ne_zero hi)))
  refine ⟨hM.unit, ?_⟩
  rw [hM.unit_spec]
  dsimp only [M]
  rw [Matrix.vecMul_add, Matrix.vecMul_one, Matrix.vecMul_vecMulVec]
  dsimp only [u]
  rw [dotProduct_single, mul_inv_cancel₀ hi, one_smul]
  funext j
  change b j + (1 - b j) = 1
  ring

/-- For each nonzero fixed homodyne direction, there is a single real
evolution whose discrete finite windows identify displacement and
covariance simultaneously. This supplies a witness for the nonzero
observation determinants used in the genericity argument. -/
theorem exists_identifying_evolution (b : N → ℝ) (hb : b ≠ 0) :
    ∃ T : Matrix N N ℝ,
      (∀ (t : ℕ) (x y : N → ℝ),
        (∀ i < Fintype.card N, homodyne T b x (t+i) = homodyne T b y (t+i)) → x = y) ∧
      (∀ (t : ℕ) (A B : Matrix N N ℝ), A.IsSymm → B.IsSymm →
        (∀ i < (Fintype.card N + 1).choose 2, homodyneCov T b A (t+i) = homodyneCov T b B (t+i)) →
          A = B) := by
  obtain ⟨z, hp, hzinj, hprod⟩ := exists_resolving_spectrum (N := N)
  obtain ⟨P, hP⟩ := exists_uniform_basis b hb
  have hvec (j : N) : (b ᵥ* (P : Matrix N N ℝ)) j ≠ 0 := by rw [hP]; exact one_ne_zero
  refine ⟨(P : Matrix N N ℝ) * Matrix.diagonal z * (↑P⁻¹ : Matrix N N ℝ), ?_, ?_⟩
  · intro t x y h
    exact eigenbasis_first_moment_injective P z b x y hzinj (fun j => (hp j).ne') hvec t h
  · intro t A B hA hB h
    exact eigenbasis_covariance_injective P z b A B hA hB hprod (fun j => (hp j).ne') hvec t h

end QatlibQuantumMeasurement.Papers.GaussianDyn26
