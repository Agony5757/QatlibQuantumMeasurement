module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.NormNum
public import Mathlib.Algebra.Ring.Parity

@[expose] public section

/-!
# Entry classes for selective tomography

arXiv:2503.20979v2, Eq. (3). The disagreement mask partitions the computational
basis matrix entries and fixes the two available Pauli factors at each position.
-/

namespace QatlibQuantumMeasurement.Papers.SelEffQST25

open Matrix
open scoped BigOperators

/-- Computational basis index on `n` qubits. -/
public abbrev Bits (n : ℕ) := Fin n → Bool

/-- The positions in which the two basis indices disagree. -/
public def disagreement {n : ℕ} (entries : Bits n × Bits n) : Bits n :=
  fun q => Bool.xor (entries.1 q) (entries.2 q)

/-- Positions where the mask is set are exactly the off-diagonal positions. -/
public theorem disagreement_iff {n : ℕ} (entries : Bits n × Bits n) (q : Fin n) :
    disagreement entries q = true ↔ entries.1 q ≠ entries.2 q := by
  unfold disagreement
  cases entries.1 q <;> cases entries.2 q <;> decide

/-- The class of matrix entries with a prescribed disagreement mask. -/
public abbrev EntryClass {n : ℕ} (mask : Bits n) :=
  {entries : Bits n × Bits n // disagreement entries = mask}

/-- The row index uniquely fixes the column index within a given class. -/
public def entryClassEquiv {n : ℕ} (mask : Bits n) : Bits n ≃ EntryClass mask where
  toFun row := ⟨(row, fun q => Bool.xor (row q) (mask q)), by
    funext q
    change Bool.xor (row q) (Bool.xor (row q) (mask q)) = mask q
    cases row q <;> cases mask q <;> rfl⟩
  invFun entry := entry.val.1
  left_inv _ := rfl
  right_inv entry := by
    apply Subtype.ext
    refine Prod.ext rfl ?_
    funext q
    have h := congrFun entry.property q
    change Bool.xor (entry.val.1 q) (entry.val.2 q) = mask q at h
    change Bool.xor (entry.val.1 q) (mask q) = entry.val.2 q
    rw [← h]
    cases entry.val.1 q <;> cases entry.val.2 q <;> rfl

/-- Each of the `2^n` disagreement masks has `2^n` entries. -/
public theorem card_entryClass {n : ℕ} (mask : Bits n) :
    Nat.card (EntryClass mask) = 2 ^ n := by
  rw [Nat.card_congr (entryClassEquiv mask).symm, Nat.card_eq_fintype_card,
    Fintype.card_pi_const, Fintype.card_bool]

/-- The single-qubit Pauli factors in Eq. (3). -/
public inductive PauliFactor where
  | identity
  | x
  | y
  | z

/-- Whether the factor belongs to the off-diagonal `X/Y` pair. -/
public def offAxis : PauliFactor → Bool
  | .identity | .z => false
  | .x | .y => true

/-- Select a Pauli factor from its mask bit and its choice bit. -/
public def chooseAxis : Bool → Bool → PauliFactor
  | false, false => .identity
  | false, true => .z
  | true, false => .x
  | true, true => .y

/-- The choice within the diagonal or off-diagonal pair. -/
public def choiceBit : PauliFactor → Bool
  | .identity | .x => false
  | .z | .y => true

/-- Product Pauli words with the factor restriction specified by Eq. (3). -/
public abbrev PauliClass {n : ℕ} (mask : Bits n) :=
  {word : Fin n → PauliFactor // (fun q => offAxis (word q)) = mask}

/-- Every choice of one factor per position gives a unique restricted product word. -/
public def pauliClassEquiv {n : ℕ} (mask : Bits n) : Bits n ≃ PauliClass mask where
  toFun choice := ⟨fun q => chooseAxis (mask q) (choice q), by
    funext q
    change offAxis (chooseAxis (mask q) (choice q)) = mask q
    cases mask q <;> cases choice q <;> rfl⟩
  invFun word q := choiceBit (word.val q)
  left_inv choice := by
    funext q
    change choiceBit (chooseAxis (mask q) (choice q)) = choice q
    cases mask q <;> cases choice q <;> rfl
  right_inv word := by
    apply Subtype.ext
    funext q
    have h := congrFun word.property q
    change offAxis (word.val q) = mask q at h
    change chooseAxis (mask q) (choiceBit (word.val q)) = word.val q
    rw [← h]
    cases word.val q <;> rfl

/-- There are `2^n` candidate Pauli words for each entry class in Eq. (3). -/
public theorem card_pauliClass {n : ℕ} (mask : Bits n) :
    Nat.card (PauliClass mask) = 2 ^ n := by
  rw [Nat.card_congr (pauliClassEquiv mask).symm, Nat.card_eq_fintype_card,
    Fintype.card_pi_const, Fintype.card_bool]

/-- The standard I, X, Y, and Z matrices in the Boolean computational basis. -/
public def factorMatrix : PauliFactor → Matrix Bool Bool ℂ
  | .identity => 1
  | .x => Matrix.of fun r c => if r = c then 0 else 1
  | .y => Matrix.of fun r c => if r = c then 0 else if r then Complex.I else -Complex.I
  | .z => Matrix.of fun r c => if r = c then if r then -1 else 1 else 0

/-- A single-qubit matrix unit with the given row and column. -/
public def localMatrixUnit (r c : Bool) : Matrix Bool Bool ℂ :=
  Matrix.of fun i j => if i = r ∧ j = c then 1 else 0

/-- The signed coefficient of the second local factor in Eq. (3). -/
public def secondCoeff (r c : Bool) : ℂ :=
  if r = c then (if r then -1 else 1) else if r then -Complex.I else Complex.I

/-- A local matrix unit has an expansion in exactly the corresponding I/Z or
X/Y factor pair. For the paper's operator `|j⟩⟨i|`, set `r=j` and `c=i`. -/
public theorem local_unit_expansion (r c : Bool) :
    localMatrixUnit r c = (2 : ℂ)⁻¹ •
      (factorMatrix (chooseAxis (Bool.xor r c) false) +
        secondCoeff r c • factorMatrix (chooseAxis (Bool.xor r c) true)) := by
  ext i j
  cases r <;> cases c <;> cases i <;> cases j <;>
    norm_num [localMatrixUnit, chooseAxis, factorMatrix, secondCoeff, Matrix.one_apply,
      Matrix.smul_apply, smul_eq_mul, Complex.I_mul_I]

/-- The local term of the expansion, including its signed coefficient. -/
public noncomputable def axisTerm (r c choose : Bool) : Matrix Bool Bool ℂ :=
  (2 : ℂ)⁻¹ •
    (if choose then secondCoeff r c else 1) • factorMatrix (chooseAxis (Bool.xor r c) choose)

private theorem local_unit_sum (r c i j : Bool) :
    localMatrixUnit r c i j = ∑ b : Bool, axisTerm r c b i j := by
  rw [local_unit_expansion, Fintype.sum_bool]
  simp [axisTerm, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, mul_add, add_comm]

/-- The exact tensor operator `|r⟩⟨c|` in the Boolean computational basis. -/
public def matrixUnit {n : ℕ} (r c : Bits n) : Matrix (Bits n) (Bits n) ℂ :=
  Matrix.of fun i j => if i = r ∧ j = c then 1 else 0

/-- Eq. (3) at matrix-entry level. Every term of the expansion uses only
the two Pauli factors selected by the corresponding bit of the disagreement mask. -/
public theorem tensor_unit_expansion {n : ℕ} (r c i j : Bits n) :
    matrixUnit r c i j =
      ∑ choice : Bits n, ∏ q, axisTerm (r q) (c q) (choice q) (i q) (j q) := by
  calc
    matrixUnit r c i j = ∏ q, localMatrixUnit (r q) (c q) (i q) (j q) := by
      by_cases h : i = r ∧ j = c
      · rcases h with ⟨rfl, rfl⟩
        simp [matrixUnit, localMatrixUnit]
      · have hbad : ¬ ∀ q, i q = r q ∧ j q = c q :=
          fun equal => h ⟨funext (fun q => (equal q).1), funext (fun q => (equal q).2)⟩
        obtain ⟨q, hq⟩ := not_forall.mp hbad
        have hzero : localMatrixUnit (r q) (c q) (i q) (j q) = 0 := by
          simp [localMatrixUnit, hq]
        rw [Finset.prod_eq_zero (Finset.mem_univ q) hzero]
        simp [matrixUnit, h]
    _ = ∏ q, ∑ b : Bool, axisTerm (r q) (c q) b (i q) (j q) := by
      exact Finset.prod_congr rfl fun q _ => local_unit_sum (r q) (c q) (i q) (j q)
    _ = _ := Fintype.prod_sum (κ := fun _ : Fin n => Bool)
      (fun q b => axisTerm (r q) (c q) b (i q) (j q))

/-- The tensor product action of one Boolean-basis factor at each position. -/
public def tensorFactors {n : ℕ} (A : Fin n → Matrix Bool Bool ℂ) :
    Matrix (Bits n) (Bits n) ℂ :=
  Matrix.of fun i j => ∏ q, A q (i q) (j q)

private theorem tensor_mul {n : ℕ} (A B : Fin n → Matrix Bool Bool ℂ) :
    tensorFactors A * tensorFactors B = tensorFactors (fun q => A q * B q) := by
  ext i j
  simp only [tensorFactors, Matrix.of_apply, Matrix.mul_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (κ := fun _ : Fin n => Bool)
    (fun q b => A q (i q) b * B q b (j q))).symm

/-- The product operator specified by the mask and the local choice bits. -/
public def pauliTensor {n : ℕ} (mask choice : Bits n) : Matrix (Bits n) (Bits n) ℂ :=
  tensorFactors (fun q => factorMatrix (chooseAxis (mask q) (choice q)))

/-- The number of Pauli Y factors in a restricted product word. -/
public def yCount {n : ℕ} (mask choice : Bits n) : ℕ :=
  ∑ q, (mask q && choice q).toNat

private theorem local_swap (m a b : Bool) :
    factorMatrix (chooseAxis m a) * factorMatrix (chooseAxis m b) =
      ((-1 : ℂ) ^ (m && Bool.xor a b).toNat) •
        (factorMatrix (chooseAxis m b) * factorMatrix (chooseAxis m a)) := by
  ext i j
  cases m <;> cases a <;> cases b <;> cases i <;> cases j <;>
    norm_num [factorMatrix, chooseAxis, Matrix.mul_apply, Fintype.sum_bool, Matrix.one_apply,
      Matrix.smul_apply, smul_eq_mul, Complex.I_mul_I]

/-- The Pauli words in the even-Y subset commute, as do those in the odd-Y
subset. The mask fixes which positions are restricted to X or Y. -/
public theorem commute_same_parity {n : ℕ} (mask a b : Bits n)
    (hpar : yCount mask a % 2 = yCount mask b % 2) :
    pauliTensor mask a * pauliTensor mask b = pauliTensor mask b * pauliTensor mask a := by
  let differing := fun q => (mask q && Bool.xor (a q) (b q)).toNat
  let paired := fun q => (mask q && a q && b q).toNat
  have hcounts : (∑ q, differing q) + 2 * (∑ q, paired q) =
      yCount mask a + yCount mask b := by
    unfold yCount
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    dsimp [differing, paired]
    cases mask q <;> cases a q <;> cases b q <;> decide
  have hsign : (-1 : ℂ) ^ (∑ q, differing q) = 1 := by
    apply Even.neg_one_pow
    refine ⟨(∑ q, differing q) / 2, ?_⟩
    omega
  unfold pauliTensor
  rw [tensor_mul, tensor_mul]
  ext i j
  simp only [tensorFactors, Matrix.of_apply]
  let swapped := fun q =>
    (factorMatrix (chooseAxis (mask q) (b q)) * factorMatrix (chooseAxis (mask q) (a q))) (i q) (j q)
  calc
    _ = ∏ q, (-1 : ℂ) ^ differing q * swapped q := by
      refine Finset.prod_congr rfl fun q _ => ?_
      rw [local_swap, Matrix.smul_apply, smul_eq_mul]
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsign, one_mul]

end QatlibQuantumMeasurement.Papers.SelEffQST25
