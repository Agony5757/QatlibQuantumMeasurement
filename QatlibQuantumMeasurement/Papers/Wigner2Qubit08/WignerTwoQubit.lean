module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
# Discrete two-qubit Wigner tomography (0806.0272v1)

The phase-space indices `0,1` of the paper are encoded as `Bool` values
`false,true`.  On `Bool`, `&&` is multiplication modulo two and
`sgn b = (-1)^b`, so `chi i j k l = sgn (i && l) * sgn (j && k)` is the
character `(-1)^{i l + j k}` of Eq. (4).  Matrices are `2 × 2` arrays indexed
by `Bool`.  The real matrix convention `σ_y = [[0,-1],[1,0]]` is used, so the
trace pairing has `tr (σ_y * σ_y) = -2`; the dual Pauli basis therefore carries
a minus on its `y` component.
-/

set_option maxHeartbeats 1000000

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.Wigner2Qubit08

public def matI : Bool → Bool → ℚ
  | false, false => 1
  | false, true => 0
  | true, false => 0
  | true, true => 1

public def matX : Bool → Bool → ℚ
  | false, false => 0
  | false, true => 1
  | true, false => 1
  | true, true => 0

public def matZ : Bool → Bool → ℚ
  | false, false => 1
  | false, true => 0
  | true, false => 0
  | true, true => -1

public def matY : Bool → Bool → ℚ
  | false, false => 0
  | false, true => -1
  | true, false => 1
  | true, true => 0

public def pauli : Bool → Bool → Bool → Bool → ℚ
  | false, false => matI
  | false, true => matZ
  | true, false => matX
  | true, true => matY

public def mul (A B : Bool → Bool → ℚ) : Bool → Bool → ℚ :=
  fun i j => A i false * B false j + A i true * B true j

public def tr (A : Bool → Bool → ℚ) : ℚ :=
  A false false + A true true

public def weylCoeff (rho : Bool → Bool → ℚ) (a b : Bool) : ℚ :=
  (1 / 2) * tr (mul rho (pauli a b))

public def pauliCombination (w : Bool → Bool → ℚ) : Bool → Bool → ℚ :=
  fun i j =>
    w false false * matI i j
      + w false true * matZ i j
      + w true false * matX i j
      - w true true * matY i j

public def sgn : Bool → ℚ
  | false => 1
  | true => -1

public def sum2 (f : Bool → ℚ) : ℚ :=
  f false + f true

public def chi (i j k l : Bool) : ℚ :=
  sgn (i && l) * sgn (j && k)

public def wigner (w : Bool → Bool → ℚ) (k l : Bool) : ℚ :=
  (1 / 2) * sum2 (fun i => sum2 (fun j => chi i j k l * w i j))

public def pointOperator (k l : Bool) : Bool → Bool → ℚ :=
  fun i j =>
    (1 / 2) * (chi false false k l * matI i j
      + chi false true k l * matZ i j
      + chi true false k l * matX i j
      - chi true true k l * matY i j)

public def wigner2 (w : Bool → Bool → Bool → Bool → ℚ) (ka la kb lb : Bool) : ℚ :=
  (1 / 4) * sum2 (fun ia => sum2 (fun ja => sum2 (fun ib => sum2 (fun jb =>
    chi ia ja ka la * chi ib jb kb lb * w ia ja ib jb))))

/-- The Pauli operators of Eq. (3) form an orthogonal basis for the trace pairing
`(A,B) ↦ tr (A * B)`; in the real matrix convention `σ_y` squares to `-1`, so its
diagonal trace entry is `-2` while the other three diagonal entries are `2`. -/
public theorem pauli_trace_orthogonality (a b c d : Bool) :
    tr (mul (pauli a b) (pauli c d)) =
      (if a = c ∧ b = d then (if a = true ∧ b = true then -2 else 2) else 0) := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [tr, mul, pauli, matI, matX, matY, matZ] <;> norm_num

/-- Pauli-basis inversion, Eq. (2) in operator form: every `2 × 2` matrix is the
sum of its four Pauli coefficients times the dual Pauli basis; in the real
`σ_y` convention the dual basis element is `-σ_y`. -/
public theorem pauli_expansion (rho : Bool → Bool → ℚ) :
    rho = pauliCombination (weylCoeff rho) := by
  funext i j
  cases i <;> cases j <;>
    simp [pauliCombination, weylCoeff, tr, mul, pauli, matI, matX, matY, matZ] <;> ring

/-- Eq. (2) determines the state: the four Pauli (Weyl) coefficients are
injective on `2 × 2` matrices. -/
public theorem weylCoeff_injective {rho sigma : Bool → Bool → ℚ}
    (h : ∀ a b, weylCoeff rho a b = weylCoeff sigma a b) : rho = sigma := by
  rw [pauli_expansion rho, pauli_expansion sigma]
  congr 1
  funext a b
  exact h a b

/-- Eq. (4) is a self-inverse symplectic Fourier transform: applying the qubit
Wigner transform twice returns the Weyl coefficients. -/
public theorem wigner_involution (w : Bool → Bool → ℚ) (k l : Bool) :
    wigner (fun a b => wigner w a b) k l = w k l := by
  cases k <;> cases l <;> simp [wigner, sum2, chi, sgn] <;> ring

/-- Marginal sum rule for Eq. (4): summing the Wigner distribution over the
second phase-space index leaves the first Weyl column, the local marginal
`P_k^a = Σ_l P_{k,l}^{ab}` of Eq. (10). -/
public theorem wigner_marginal_l (w : Bool → Bool → ℚ) (k : Bool) :
    wigner w k false + wigner w k true = w false false + sgn k * w false true := by
  cases k <;> simp [wigner, sum2, chi, sgn] <;> ring

/-- Marginal sum rule for Eq. (4): summing over the first phase-space index
leaves the second Weyl column, the local marginal `P_l^b = Σ_k P_{k,l}^{ab}`
of Eq. (10). -/
public theorem wigner_marginal_k (w : Bool → Bool → ℚ) (l : Bool) :
    wigner w false l + wigner w true l = w false false + sgn l * w true false := by
  cases l <;> simp [wigner, sum2, chi, sgn] <;> ring

/-- Total sum rule for Eq. (4): the qubit Wigner distribution sums to twice the
identity Weyl coefficient, i.e. to the trace of the state. -/
public theorem wigner_total (w : Bool → Bool → ℚ) :
    sum2 (fun k => sum2 (fun l => wigner w k l)) = 2 * w false false := by
  simp [sum2, wigner, chi, sgn]; ring

/-- Orthogonality (Parseval) identity for Eq. (4): the Wigner transform preserves
the sum of squares of the Weyl coefficients. -/
public theorem wigner_parseval (w : Bool → Bool → ℚ) :
    sum2 (fun k => sum2 (fun l => (wigner w k l) ^ 2))
      = sum2 (fun i => sum2 (fun j => (w i j) ^ 2)) := by
  simp [sum2, wigner, chi, sgn]; ring

/-- Point-operator reconstruction from Eq. (4): the phase-space point operators
`A_{k,l}` are the Wigner transform of the dual Pauli basis, and
`Σ_{k,l} W_{k,l} A_{k,l}` is the Pauli combination of the Weyl coefficients. -/
public theorem pointOperator_reconstruction (w : Bool → Bool → ℚ) :
    (fun i j => sum2 (fun k => sum2 (fun l => wigner w k l * pointOperator k l i j)))
      = pauliCombination w := by
  funext i j
  cases i <;> cases j <;>
    simp [pauliCombination, pointOperator, wigner, sum2, chi, sgn,
      matI, matX, matY, matZ] <;> ring

/-- State reconstruction from Eq. (4) and Eq. (10): a state is recovered from
its Wigner coefficients by the phase-space point operators. -/
public theorem state_reconstruction (rho : Bool → Bool → ℚ) :
    rho = fun i j => sum2 (fun k => sum2 (fun l =>
      wigner (fun a b => weylCoeff rho a b) k l * pointOperator k l i j)) := by
  rw [pointOperator_reconstruction]
  simpa using pauli_expansion rho

/-- State-reconstruction purity identity following Eq. (10): in the real Pauli
convention the trace form is `diag(2,2,2,-2)`, hence
`tr (ρ^2) = 2 (w_{00}^2 + w_{01}^2 + w_{10}^2 - w_{11}^2)`. -/
public theorem purity_reconstruction (rho : Bool → Bool → ℚ) :
    tr (mul rho rho) =
      2 * (weylCoeff rho false false ^ 2 + weylCoeff rho false true ^ 2
        + weylCoeff rho true false ^ 2 - weylCoeff rho true true ^ 2) := by
  simp [tr, mul, weylCoeff, pauli, matI, matX, matY, matZ]; ring

/-- The double Wigner transform underlying Eq. (10) is an involution. -/
public theorem wigner2_involution (w : Bool → Bool → Bool → Bool → ℚ)
    (ka la kb lb : Bool) :
    wigner2 (fun ia ja ib jb => wigner2 w ia ja ib jb) ka la kb lb
      = w ka la kb lb := by
  cases ka <;> cases la <;> cases kb <;> cases lb <;>
    simp [wigner2, sum2, chi, sgn] <;> ring

/-- Marginal sum rule for the double Wigner distribution of Eq. (10): summing
over Alice's phase-space indices leaves twice Bob's local Wigner distribution. -/
public theorem wigner2_marginal_a (w : Bool → Bool → Bool → Bool → ℚ)
    (kb lb : Bool) :
    sum2 (fun ka => sum2 (fun la => wigner2 w ka la kb lb))
      = 2 * wigner (fun ib jb => w false false ib jb) kb lb := by
  cases kb <;> cases lb <;> simp [wigner2, wigner, sum2, chi, sgn] <;> ring

/-- Marginal sum rule for the double Wigner distribution of Eq. (10): summing
over Bob's phase-space indices leaves twice Alice's local Wigner distribution. -/
public theorem wigner2_marginal_b (w : Bool → Bool → Bool → Bool → ℚ)
    (ka la : Bool) :
    sum2 (fun kb => sum2 (fun lb => wigner2 w ka la kb lb))
      = 2 * wigner (fun ia ja => w ia ja false false) ka la := by
  cases ka <;> cases la <;> simp [wigner2, wigner, sum2, chi, sgn] <;> ring

/-- Total sum rule for the double Wigner distribution of Eq. (10): the sum of all
sixteen coefficients is four times the identity Weyl coefficient. -/
public theorem wigner2_total (w : Bool → Bool → Bool → Bool → ℚ) :
    sum2 (fun ka => sum2 (fun la => sum2 (fun kb => sum2 (fun lb =>
      wigner2 w ka la kb lb))))
      = 4 * w false false false false := by
  simp [wigner2, sum2, chi, sgn]; ring

/-- Section III.B factorization: for a product of local Weyl symbols the double
Wigner distribution is the product of the two single-qubit Wigner distributions. -/
public theorem wigner2_product (wa wb : Bool → Bool → ℚ) (ka la kb lb : Bool) :
    wigner2 (fun ia ja ib jb => wa ia ja * wb ib jb) ka la kb lb
      = wigner wa ka la * wigner wb kb lb := by
  cases ka <;> cases la <;> cases kb <;> cases lb <;>
    simp [wigner2, wigner, sum2, chi, sgn] <;> ring

end QatlibQuantumMeasurement.Papers.Wigner2Qubit08
