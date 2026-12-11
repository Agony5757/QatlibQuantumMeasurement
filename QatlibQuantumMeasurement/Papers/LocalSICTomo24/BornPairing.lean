module

public import QatlibQuantumMeasurement.Papers.LocalSICTomo24.PrefixChain
public import Mathlib.Basic.Complex.BigOperators

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.LocalSICTomo24

open Matrix

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Select and multiply local MPO tensors in site order using one physical
ket/bra pair per site. -/
def densityTransfer : (sites : List (SiteTensor I)) →
    (Fin sites.length → Bool × Bool) → Matrix (I × I) (I × I) ℂ
  | [], _ => 1
  | A :: sites, z => A (z 0).1 (z 0).2 * densityTransfer sites (fun i => z i.succ)

/-- The finite density matrix of Eq. (4), indexed by qubit words. -/
def densityOperator (sites : List (SiteTensor I)) :
    Matrix (Fin sites.length → Bool) (Fin sites.length → Bool) ℂ :=
  fun s t => (densityTransfer sites fun i => (s i, t i)).trace

/-- The product effect of a fixed SIC outcome word. The row corresponds to
the bra in the weighted sum for the Born trace. -/
noncomputable def wordEffect {n : ℕ} (w : Fin n → Fin 4) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  fun t s => ∏ i, sicWeight (w i) (s i) (t i)

/-- The ordered contraction of the local measurement transfer matrices. -/
noncomputable def outcomeTransfer : (sites : List (SiteTensor I)) →
    (Fin sites.length → Fin 4) → Matrix (I × I) (I × I) ℂ
  | [], _ => 1
  | A :: sites, w => sicTensor (w 0) A * outcomeTransfer sites (fun i => w i.succ)

private theorem sum_word_cons {A : Type*} [Fintype A] {M : Type*} [AddCommMonoid M]
    {n : ℕ} (f : (Fin (n + 1) → A) → M) :
    (∑ z, f z) = ∑ a, ∑ z : Fin n → A, f (Fin.cons a z) := by
  let e : (A × (Fin n → A)) ≃ (Fin (n + 1) → A) := Fin.consEquiv (fun _ => A)
  have h := Fintype.sum_equiv e (fun az => f (Fin.cons az.1 az.2)) f (by
    rintro ⟨a, z⟩
    rfl)
  rw [← h, Fintype.sum_prod_type]

private def pairedWords (n : ℕ) :
    ((Fin n → Bool) × (Fin n → Bool)) ≃ (Fin n → Bool × Bool) where
  toFun p i := (p.1 i, p.2 i)
  invFun z := (fun i => (z i).1, fun i => (z i).2)
  left_inv p := by cases p; rfl
  right_inv z := by funext i; exact Prod.eta _

private theorem outcomeTransfer_eq_sum (sites : List (SiteTensor I))
    (w : Fin sites.length → Fin 4) :
    outcomeTransfer sites w =
      ∑ z : Fin sites.length → Bool × Bool,
        (∏ i, sicWeight (w i) (z i).1 (z i).2) • densityTransfer sites z := by
  induction sites with
  | nil =>
      let : Unique (Fin 0 → Bool × Bool) := Pi.uniqueOfIsEmpty _
      simp [outcomeTransfer, densityTransfer]
  | cons A sites ih =>
      change (Fin (sites.length + 1) → Fin 4) at w
      simp only [outcomeTransfer, ih, sicTensor]
      let f (z : Fin (sites.length + 1) → Bool × Bool) :=
        (∏ i, sicWeight (w i) (z i).1 (z i).2) • densityTransfer (A :: sites) z
      trans (∑ a : Bool × Bool, ∑ z : Fin sites.length → Bool × Bool, f (Fin.cons a z))
      · simp only [Fintype.sum_prod_type, f, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
          densityTransfer, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul]
        simp only [Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun z _ => ?_
        rw [mul_comm]
      · exact (sum_word_cons f).symm

/-- Eqs. (4) and (7) agree as complex scalars: the usual global Born pairing
with a product SIC effect equals the ordered local transfer trace. -/
theorem born_eq_outcomeTrace (sites : List (SiteTensor I)) (w : Fin sites.length → Fin 4) :
    (densityOperator sites * wordEffect w).trace = (outcomeTransfer sites w).trace := by
  rw [outcomeTransfer_eq_sum, Matrix.trace_sum]
  simp only [Matrix.trace_smul, smul_eq_mul]
  unfold Matrix.trace
  simp only [Matrix.diag_apply, Matrix.mul_apply, densityOperator, wordEffect]
  let f (z : Fin sites.length → Bool × Bool) :=
    (∏ i, sicWeight (w i) (z i).1 (z i).2) * (densityTransfer sites z).trace
  have h := Fintype.sum_equiv (pairedWords sites.length) (fun p => f (fun i => (p.1 i, p.2 i)))
    f (by intro p; rfl)
  rw [Fintype.sum_prod_type] at h
  exact (Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => mul_comm _ _).trans h

/-- The real part of the ordered complex transfer trace is the existing
sampler's complete word weight, with any supplied prefix. -/
theorem wordMass_eq_outcomeTrace (L : Matrix (I × I) (I × I) ℂ)
    (sites : List (SiteTensor I)) (w : Fin sites.length → Fin 4) :
    wordMass L sites w = (L * outcomeTransfer sites w).trace.re := by
  induction sites generalizing L with
  | nil => simp [wordMass, outcomeTransfer]
  | cons A sites ih =>
      simp only [wordMass, outcomeTransfer, ih, Matrix.mul_assoc]

end QatlibQuantumMeasurement.Papers.LocalSICTomo24
