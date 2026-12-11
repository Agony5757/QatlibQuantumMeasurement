module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.StdBasis
public import Mathlib.LinearAlgebra.Matrix.Trace

/-! The real-coordinate derivatives of the MPDO entries and of the local-SIC
measurement weights in arXiv:2408.07115v1, Eqs. (5), (7), (14) and (15). -/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.LocalSICTomo24

open Matrix
open scoped Kronecker ComplexConjugate

variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

/-- The direction for changing the real or imaginary part of a single local
Kraus tensor entry. The label and Kraus index select the active tensor. -/
def krausCoordinate (k₀ : K) (s₀ : Bool) (i j : I) (imaginary : Bool)
    (k : K) (s : Bool) : Matrix I I ℂ :=
  if k = k₀ ∧ s = s₀ then Matrix.single i j (if imaginary then Complex.I else 1) else 0

/-- The local MPDO tensor in Eq. (5). -/
def mpdoTensor (C : K → Bool → Matrix I I ℂ) (s s' : Bool) : Matrix (I × I) (I × I) ℂ :=
  ∑ k, C k s ⊗ₖ (C k s').map conj

/-- The real-linear derivative of the chosen MPDO tensor in Eq. (14).
Conjugation reverses the sign of the imaginary-coordinate change. -/
def mpdoTensorDerivative (C : K → Bool → Matrix I I ℂ)
    (k₀ : K) (s₀ : Bool) (i j : I) (imaginary s s' : Bool) : Matrix (I × I) (I × I) ℂ :=
  let E := krausCoordinate k₀ s₀ i j imaginary
  E k₀ s ⊗ₖ (C k₀ s').map conj + C k₀ s ⊗ₖ (E k₀ s').map conj

private theorem complex_affine_hasDerivAt (a b : ℂ) :
    HasDerivAt (fun u : ℝ => a + (u : ℂ)*b) b 0 := by
  have hc : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 0 := by
    have h := (Complex.ofRealCLM.hasFDerivAt (x := 0)).hasDerivAt
    change HasDerivAt (fun u : ℝ => (u : ℂ)) ((1 : ℝ) : ℂ) 0 at h
    simpa only [Complex.ofReal_one] using h
  simpa only [one_mul] using (hc.mul_const b).const_add a

omit [Fintype I] in
/-- The local tensor differentiates to both terms of the paper's real-coordinate
formula, including at positions where the chosen physical label occurs in
both the original and the conjugated factor. -/
theorem mpdo_tensor_hasDerivAt (C : K → Bool → Matrix I I ℂ)
    (k₀ : K) (s₀ : Bool) (i j : I) (imaginary s s' : Bool) (a b : I × I) :
    let E := krausCoordinate k₀ s₀ i j imaginary
    HasDerivAt
      (fun u : ℝ => mpdoTensor (fun k label => C k label + (u : ℂ) • E k label) s s' a b)
      (mpdoTensorDerivative C k₀ s₀ i j imaginary s s' a b) 0 := by
  classical
  intro E
  have hderiv (k : K) : HasDerivAt
      (fun u : ℝ => (C k s a.1 b.1 + (u : ℂ)*E k s a.1 b.1) *
        (conj (C k s' a.2 b.2) + (u : ℂ)*conj (E k s' a.2 b.2)))
      (E k s a.1 b.1 * conj (C k s' a.2 b.2) + C k s a.1 b.1 * conj (E k s' a.2 b.2)) 0 := by
    convert (complex_affine_hasDerivAt (C k s a.1 b.1) (E k s a.1 b.1)).mul
      (complex_affine_hasDerivAt (conj (C k s' a.2 b.2)) (conj (E k s' a.2 b.2))) using 1
    simp
  have hSum := HasDerivAt.fun_sum (u := Finset.univ) (fun k _ => hderiv k)
  have hAt : (∑ k, (E k s a.1 b.1 * conj (C k s' a.2 b.2) +
          C k s a.1 b.1 * conj (E k s' a.2 b.2))) =
        mpdoTensorDerivative C k₀ s₀ i j imaginary s s' a b := by
    rw [Finset.sum_eq_single k₀]
    · simp only [mpdoTensorDerivative, Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.map_apply, E]
    · intro k _ hne
      simp [E, krausCoordinate, hne]
    · simp
  simp only [mpdoTensor, Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.map_apply,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_mul, Complex.conj_ofReal]
  rw [← hAt]
  exact hSum

omit [DecidableEq I] in
private theorem trace_product_hasDerivAt (L R : Matrix (I × I) (I × I) ℂ)
    (X : ℝ → Matrix (I × I) (I × I) ℂ) (D : Matrix (I × I) (I × I) ℂ)
    (h : ∀ a b, HasDerivAt (fun u => X u a b) (D a b) 0) :
    HasDerivAt (fun u => (L * X u * R).trace) (L * D * R).trace 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  apply HasDerivAt.fun_sum
  intro a _
  apply HasDerivAt.fun_sum
  intro b _
  apply HasDerivAt.mul_const
  apply HasDerivAt.fun_sum
  intro c _
  exact (h c b).const_mul (L a c)

/-- Equation (14) for a real or imaginary physical tensor parameter in
the actual ordered product. `before` and `after` are the fixed tensors
at sites before and after the varied site. -/
theorem mpdo_entry_hasDerivAt (before after : List (Matrix (I × I) (I × I) ℂ))
    (C : K → Bool → Matrix I I ℂ) (k₀ : K) (s₀ : Bool) (i j : I)
    (imaginary s s' : Bool) :
    let E := krausCoordinate k₀ s₀ i j imaginary
    HasDerivAt
      (fun u : ℝ => (before ++ mpdoTensor (fun k label => C k label + (u : ℂ) • E k label)
        s s' :: after).prod.trace)
      (before.prod * mpdoTensorDerivative C k₀ s₀ i j imaginary s s' * after.prod).trace 0 := by
  intro E
  simp only [List.prod_append, List.prod_cons, ← mul_assoc]
  exact trace_product_hasDerivAt _ _ _ _ (mpdo_tensor_hasDerivAt C k₀ s₀ i j imaginary s s')

/-- The four coefficients of the qubit SIC contraction in Eq. (7).
The coefficient labels are the ket and bra indices of the MPDO entry. -/
noncomputable def sicWeight (m : Fin 4) (s s' : Bool) : ℂ :=
  let phase := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3)
  let offDiag := if m = 1 then 1 else if m = 2 then phase else conj phase
  if m = 0 then
    if s = false ∧ s' = false then 1 / 2 else 0
  else
    match s, s' with
    | false, false => 1 / 6
    | true, true => 2 / 6
    | false, true => (Real.sqrt 2 : ℂ) * offDiag / 6
    | true, false => (Real.sqrt 2 : ℂ) * conj offDiag / 6

/-- Contract the physical indices of a local MPDO tensor with one SIC outcome.
The same contraction turns the derivative tensor into the insertion in Eq. (15). -/
noncomputable def sicTensor (m : Fin 4) (A : Bool → Bool → Matrix (I × I) (I × I) ℂ) :
    Matrix (I × I) (I × I) ℂ :=
  ∑ s, ∑ s', sicWeight m s s' • A s s'

/-- Equation (15) for the measurement weight from Eq. (7). One local SIC
tensor is differentiated inside the existing ordered trace contraction. -/
theorem sic_weight_hasDerivAt (before after : List (Matrix (I × I) (I × I) ℂ))
    (C : K → Bool → Matrix I I ℂ) (k₀ : K) (s₀ : Bool) (i j : I)
    (imaginary : Bool) (m : Fin 4) :
    let E := krausCoordinate k₀ s₀ i j imaginary
    HasDerivAt
      (fun u : ℝ => (before ++ sicTensor m
        (mpdoTensor (fun k label => C k label + (u : ℂ) • E k label)) :: after).prod.trace)
      (before.prod * sicTensor m (mpdoTensorDerivative C k₀ s₀ i j imaginary) * after.prod).trace
      0 := by
  intro E
  simp only [List.prod_append, List.prod_cons, ← mul_assoc]
  apply trace_product_hasDerivAt
  intro a b
  simp only [sicTensor, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  apply HasDerivAt.fun_sum
  intro s _
  apply HasDerivAt.fun_sum
  intro s' _
  exact (mpdo_tensor_hasDerivAt C k₀ s₀ i j imaginary s s' a b).const_mul (sicWeight m s s')

end QatlibQuantumMeasurement.Papers.LocalSICTomo24
