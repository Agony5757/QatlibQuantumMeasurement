module

public import QatlibQuantumMeasurement.Papers.NussCher09.TensorPower
public import QatlibQuantumMeasurement.Papers.NussCher09.SpectralProjections
public import QatlibQuantumMeasurement.Concepts.UnitaryOverlap

@[expose] public section

open scoped Matrix ComplexOrder Kronecker

namespace QatlibQuantumMeasurement.Papers.NussCher09

variable {I J : Type*}

/-- Pointwise mass of the product law of (n) independent copies. -/
def copyWeight (a : I → ℝ) : (n : ℕ) → CopyIndex I n → ℝ
  | 0, _ => 1
  | n + 1, i => a i.1 * copyWeight a n i.2

/-- Pair the eigenbasis indices copy by copy. -/
def copyPair : (n : ℕ) → CopyIndex I n → CopyIndex J n → CopyIndex (I × J) n
  | 0, _, _ => PUnit.unit
  | n + 1, i, j => ((i.1, j.1), copyPair n i.2 j.2)

/-- Pairing indices is a bijection between two copy-index lists and one
copy-index list of paired observations. -/
def copyPairEquiv : (n : ℕ) → (CopyIndex I n × CopyIndex J n) ≃ CopyIndex (I × J) n
  | 0 =>
    { toFun := fun _ => PUnit.unit
      invFun := fun _ => (PUnit.unit, PUnit.unit)
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _ }
  | n + 1 =>
    (Equiv.prodProdProdComm I (CopyIndex I n) J (CopyIndex J n)).trans
      (Equiv.prodCongr (Equiv.refl _) (copyPairEquiv n))

/-- The product-outcome bijection agrees with the coordinatewise pairing map. -/
theorem copyPairEquiv_apply (n : ℕ) (i : CopyIndex I n) (j : CopyIndex J n) :
    copyPairEquiv (I := I) (J := J) n (i, j) = copyPair n i j := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change ((i.1, j.1), copyPairEquiv (I := I) (J := J) n (i.2, j.2)) =
        ((i.1, j.1), copyPair n i.2 j.2)
      rw [ih]

/-- Total mass of the product law equals the corresponding power of the one-copy mass. -/
theorem sum_copyWeight [Fintype I] (a : I → ℝ) (n : ℕ) :
    (∑ i, copyWeight a n i) = (∑ i, a i) ^ n := by
  induction n with
  | zero => simp [copyWeight, CopyIndex]
  | succ n ih =>
      change (∑ i : I × CopyIndex I n, a i.1 * copyWeight a n i.2) = _
      simp only [Fintype.sum_prod_type, ← Finset.mul_sum, ih]
      rw [← Finset.sum_mul, pow_succ']

/-- Squared eigenbasis overlaps factor pointwise when the coordinates are tensorized. -/
theorem tensorCopies_overlap (U : Matrix I I ℂ) (n : ℕ) (i j : CopyIndex I n) :
    Complex.normSq (tensorCopies U n i j) =
      copyWeight (fun pair => Complex.normSq (U pair.1 pair.2)) n (copyPair n i j) := by
  induction n with
  | zero =>
      have h : i = j := Subsingleton.elim _ _
      subst j
      simp [tensorCopies, copyWeight, Matrix.one_apply_eq]
  | succ n ih =>
      change Complex.normSq ((U ⊗ₖ tensorCopies U n) i j) =
        Complex.normSq (U i.1 j.1) * copyWeight (fun pair => Complex.normSq (U pair.1 pair.2)) n
          (copyPair n i.2 j.2)
      rw [Matrix.kronecker_apply, Complex.normSq_mul, ih]

/-- The likelihood assigned by the first spectral law to a product outcome equals
the product of the corresponding one-copy likelihoods, as used after Eq. (13). -/
theorem tensor_left_law (a : I → ℝ) (U : Matrix I I ℂ) (n : ℕ) (i j : CopyIndex I n) :
    copyWeight a n i * Complex.normSq (tensorCopies U n i j) =
      copyWeight (fun pair => a pair.1 * Complex.normSq (U pair.1 pair.2)) n (copyPair n i j) := by
  induction n with
  | zero => simp [copyWeight, tensorCopies]
  | succ n ih =>
      change (a i.1 * copyWeight a n i.2) * Complex.normSq ((U ⊗ₖ tensorCopies U n) i j) =
        (a i.1 * Complex.normSq (U i.1 j.1)) *
          copyWeight (fun pair => a pair.1 * Complex.normSq (U pair.1 pair.2)) n (copyPair n i.2 j.2)
      rw [Matrix.kronecker_apply, Complex.normSq_mul, ← ih]
      ac_rfl

/-- The second spectral likelihood is also a product of one-copy likelihoods. -/
theorem tensor_right_law (b : I → ℝ) (U : Matrix I I ℂ) (n : ℕ) (i j : CopyIndex I n) :
    copyWeight b n j * Complex.normSq (tensorCopies U n i j) =
      copyWeight (fun pair => b pair.2 * Complex.normSq (U pair.1 pair.2)) n (copyPair n i j) := by
  induction n with
  | zero => simp [copyWeight, tensorCopies]
  | succ n ih =>
      change (b j.1 * copyWeight b n j.2) * Complex.normSq ((U ⊗ₖ tensorCopies U n) i j) =
        (b j.1 * Complex.normSq (U i.1 j.1)) *
          copyWeight (fun pair => b pair.2 * Complex.normSq (U pair.1 pair.2)) n (copyPair n i.2 j.2)
      rw [Matrix.kronecker_apply, Complex.normSq_mul, ← ih]
      ac_rfl

/-- The total overlap of the tensorized spectral laws is the total overlap
of the classical product laws on paired observations. -/
theorem sum_min_tensor_laws [Fintype I] (a b : I → ℝ) (U : Matrix I I ℂ) (n : ℕ) :
    (∑ i, ∑ j, min
      (copyWeight a n i * Complex.normSq (tensorCopies U n i j))
      (copyWeight b n j * Complex.normSq (tensorCopies U n i j))) =
    ∑ ij : CopyIndex (I × I) n,
      min (copyWeight (fun k => a k.1 * Complex.normSq (U k.1 k.2)) n ij)
        (copyWeight (fun k => b k.2 * Complex.normSq (U k.1 k.2)) n ij) := by
  let f : CopyIndex I n × CopyIndex I n → ℝ := fun p =>
    min (copyWeight a n p.1 * Complex.normSq (tensorCopies U n p.1 p.2))
      (copyWeight b n p.2 * Complex.normSq (tensorCopies U n p.1 p.2))
  let g : CopyIndex (I × I) n → ℝ := fun p =>
    min (copyWeight (fun k => a k.1 * Complex.normSq (U k.1 k.2)) n p)
      (copyWeight (fun k => b k.2 * Complex.normSq (U k.1 k.2)) n p)
  change (∑ i, ∑ j, f (i, j)) = ∑ ij, g ij
  rw [← Fintype.sum_prod_type f]
  apply Fintype.sum_equiv (copyPairEquiv (I := I) (J := I) n) f g
  intro pair
  unfold f g
  rw [copyPairEquiv_apply, tensor_left_law, tensor_right_law]

section MatrixPowers

open QatlibQuantumMeasurement.Concepts.OverlapLaws

variable [Fintype I] [DecidableEq I]

omit [Fintype I] in
private theorem tensorCopies_one (n : ℕ) : tensorCopies (1 : Matrix I I ℂ) n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change (1 : Matrix I I ℂ) ⊗ₖ tensorCopies (1 : Matrix I I ℂ) n = 1
      rw [ih, Matrix.one_kronecker_one]

omit [DecidableEq I] in
private theorem tensorCopies_mul (A B : Matrix I I ℂ) (n : ℕ) :
    tensorCopies (A * B) n = tensorCopies A n * tensorCopies B n := by
  induction n with
  | zero => simp [tensorCopies]
  | succ n ih =>
      change (A * B) ⊗ₖ tensorCopies (A * B) n =
        (A ⊗ₖ tensorCopies A n) * (B ⊗ₖ tensorCopies B n)
      rw [ih, Matrix.mul_kronecker_mul]

omit [Fintype I] [DecidableEq I] in
private theorem tensorCopies_adjoint (A : Matrix I I ℂ) (n : ℕ) :
    tensorCopies Aᴴ n = (tensorCopies A n)ᴴ := by
  induction n with
  | zero => simp [tensorCopies]
  | succ n ih =>
      change Aᴴ ⊗ₖ tensorCopies Aᴴ n = (A ⊗ₖ tensorCopies A n)ᴴ
      rw [ih, Matrix.conjTranspose_kronecker]

private theorem tensorCopies_unitary (U : Matrix.unitaryGroup I ℂ) (n : ℕ) :
    tensorCopies (U : Matrix I I ℂ) n ∈ Matrix.unitaryGroup (CopyIndex I n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, ← tensorCopies_adjoint,
    ← tensorCopies_mul, ← Matrix.star_eq_conjTranspose,
    Matrix.mem_unitaryGroup_iff.mp U.prop, tensorCopies_one]

private def tensorUnitary (U : Matrix.unitaryGroup I ℂ) (n : ℕ) :
    Matrix.unitaryGroup (CopyIndex I n) ℂ :=
  ⟨tensorCopies (U : Matrix I I ℂ) n, tensorCopies_unitary U n⟩

private theorem tensorCopies_conj (U : Matrix.unitaryGroup I ℂ) (A : Matrix I I ℂ)
    (n : ℕ) :
    tensorCopies (Unitary.conjStarAlgAut ℂ _ U A) n =
      Unitary.conjStarAlgAut ℂ _ (tensorUnitary U n) (tensorCopies A n) := by
  simp only [Unitary.conjStarAlgAut_apply, tensorCopies_mul, Matrix.star_eq_conjTranspose,
    tensorCopies_adjoint]
  rfl

omit [Fintype I] in
private theorem tensorCopies_realDiagonal (a : I → ℝ) (n : ℕ) :
    tensorCopies (Matrix.diagonal (fun i => (a i : ℂ))) n =
      Matrix.diagonal (fun i => (copyWeight a n i : ℂ)) := by
  induction n with
  | zero => simp [tensorCopies, copyWeight, Matrix.diagonal_one]
  | succ n ih =>
      change Matrix.diagonal (fun i => (a i : ℂ)) ⊗ₖ
        tensorCopies (Matrix.diagonal (fun i => (a i : ℂ))) n =
        Matrix.diagonal (fun ij : I × CopyIndex I n =>
          ((a ij.1 * copyWeight a n ij.2 : ℝ) : ℂ))
      rw [ih, Matrix.diagonal_kronecker_diagonal]
      simp

omit [Fintype I] [DecidableEq I] in
/-- A product of nonnegative one-copy masses is nonnegative. -/
theorem copyWeight_nonneg {a : I → ℝ} (ha : ∀ i, 0 ≤ a i) (n : ℕ)
    (i : CopyIndex I n) : 0 ≤ copyWeight a n i := by
  induction n with
  | zero => simp [copyWeight]
  | succ n ih => exact mul_nonneg (ha i.1) (ih i.2)

/-- The finite-copy projection error bounds one quarter of the overlap of the
classical product laws. The one-copy eigenbases determine both laws, and the
quantum error is evaluated on the actual tensor powers of the input matrices. -/
theorem projection_error_ge_product_overlap (ρ σ : Matrix I I ℂ)
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (n : ℕ)
    (P : Matrix (CopyIndex I n) (CopyIndex I n) ℂ) (hP : Pᴴ = P) (hPP : P * P = P) :
    let U : Matrix I I ℂ := star (hρ.isHermitian.eigenvectorUnitary : Matrix I I ℂ) *
      (hσ.isHermitian.eigenvectorUnitary : Matrix I I ℂ)
    (1 / 4 : ℝ) * (∑ k : CopyIndex (I × I) n,
      min (copyWeight (fun ij => hρ.isHermitian.eigenvalues ij.1 * Complex.normSq (U ij.1 ij.2)) n k)
        (copyWeight (fun ij => hσ.isHermitian.eigenvalues ij.2 * Complex.normSq (U ij.1 ij.2)) n k)) ≤
      (1 / 2 : ℝ) * ((Matrix.trace (tensorCopies ρ n * P)).re +
        (Matrix.trace (tensorCopies σ n * (1 - P))).re) := by
  let W := star hρ.isHermitian.eigenvectorUnitary
  let V := W * hσ.isHermitian.eigenvectorUnitary
  let e := Unitary.conjStarAlgAut ℂ _ (tensorUnitary W n)
  let a := hρ.isHermitian.eigenvalues
  let b := hσ.isHermitian.eigenvalues
  have hρ' : e (tensorCopies ρ n) = Matrix.diagonal (fun i => (copyWeight a n i : ℂ)) := by
    change Unitary.conjStarAlgAut ℂ _ (tensorUnitary W n) (tensorCopies ρ n) = _
    rw [← tensorCopies_conj, hρ.isHermitian.conjStarAlgAut_star_eigenvectorUnitary]
    exact tensorCopies_realDiagonal a n
  have hσ' : e (tensorCopies σ n) = (tensorCopies (V : Matrix I I ℂ) n) *
      Matrix.diagonal (fun i => (copyWeight b n i : ℂ)) * (tensorCopies (V : Matrix I I ℂ) n)ᴴ := by
    change Unitary.conjStarAlgAut ℂ _ (tensorUnitary W n) (tensorCopies σ n) = _
    rw [← tensorCopies_conj]
    conv_lhs => rw [hσ.isHermitian.spectral_theorem]
    rw [← Unitary.conjStarAlgAut_mul_apply, Unitary.conjStarAlgAut_apply,
      Matrix.star_eq_conjTranspose, tensorCopies_mul, tensorCopies_mul, tensorCopies_adjoint]
    change tensorCopies (V : Matrix I I ℂ) n *
      tensorCopies (Matrix.diagonal (fun i => (b i : ℂ))) n * _ = _
    rw [tensorCopies_realDiagonal b n]
  have hP' : (e P)ᴴ = e P := by
    change star (e P) = e P
    rw [← map_star, Matrix.star_eq_conjTranspose, hP]
  have hPP' : e P * e P = e P := by rw [← map_mul, hPP]
  have h := projection_error_ge_classical_overlap
    (copyWeight a n) (copyWeight b n) (copyWeight_nonneg hρ.eigenvalues_nonneg n)
    (copyWeight_nonneg hσ.eigenvalues_nonneg n) (e P) (tensorCopies (V : Matrix I I ℂ) n)
    (tensorCopies_unitary V n) hP' hPP'
  rw [sum_min_tensor_laws, ← hρ', ← hσ', ← map_mul, trace_conj_unitary, ← map_one e, ← map_sub,
    ← map_mul, trace_conj_unitary] at h
  exact h

end MatrixPowers

end QatlibQuantumMeasurement.Papers.NussCher09
