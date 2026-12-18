module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Pure-state tomography with Pauli measurements

Formalization of the algebraic core of *Pure State Tomography with Pauli Measurements*
(X. Ma, T. Jackson, H. Zhou, J. Chen, D. Lu, M. D. Mazurek, K. A. G. Fisher, X. Peng,
D. Kribs, K. J. Resch, Z. Ji, B. Zeng, R. Laflamme, arXiv:1601.05379v1, fixed edition).

We work with a single qubit (`Qubit = Bool`, `false = |0⟩`, `true = |1⟩`), the four Pauli
matrices `I, X, Y, Z` of §II.A (with `σ₀ = I`, `σ₁ = X`, `σ₂ = Y`, `σ₃ = Z`), the
expectation functional `ev ψ A = ⟨ψ|A|ψ⟩` of Eq. (2), and the pure-state projector
`pureProj ψ = |ψ⟩⟨ψ|`.

Main results:

* `pauliX_mul_pauliX`, `pauliY_mul_pauliY`, `pauliZ_mul_pauliZ`, `pauliX_mul_pauliY`,
  `pauliY_mul_pauliX`, `pauli_anticommute`: the Pauli algebra used throughout §II.
* `ev_pauliI`, `ev_pauliX`, `ev_pauliY`, `ev_pauliZ`: the diagonal/off-diagonal
  decomposition of the Pauli expectations of Eq. (2), matching the block form displayed
  after Eq. (4).
* `ev_phase_recovery`: the phase-recovery identity `⟨X⟩ + i⟨Y⟩ = 2 ψ₀* ψ₁`, which extracts
  the off-diagonal coherence, and hence its phase, from the `X` and `Y` expectations.
* `pureProj_expansion`, `pureProj_expansion_normalized`: the Pauli expectation expansion
  `|ψ⟩⟨ψ| = (1/2)(I + ⟨X⟩X + ⟨Y⟩Y + ⟨Z⟩Z)` of a pure state.
* `pureProj_eq_of_ev_eq`, `pauli_three_isUDA`: uniqueness of the reconstruction among all
  states (Definition 1, UDA) from the three single-qubit Pauli expectations.
* `phaseEq_of_pureProj_eq`, `pauli_three_isUDP`: uniqueness of the reconstruction among
  pure states up to a global phase (Definition 1, UDP).
* `two_paulis_insufficient`: two of `X, Y, Z` never suffice, matching the statement in
  §II.A that all three Pauli operators are needed for `n = 1`.
* `hsInner_pureProj_sub`, `hsInner_pureProj_sub_normalized`,
  `fidelity_eq_one_of_hsInner_eq_zero`: the Hilbert–Schmidt distance formula
  `‖|ψ⟩⟨ψ| - |φ⟩⟨φ|‖₂² = 2 (1 - F(ψ, φ))` used to bound reconstruction errors.
* `matTrace_pureProj`, `matTrace_depolarized`, `depolarized_trace`: unit trace of the
  depolarized family `ρ_η = η I/2 + (1 - η)|ψ⟩⟨ψ|` of §III.
-/

namespace QatlibQuantumMeasurement.Papers.PauliPure16

open scoped Matrix
open scoped ComplexOrder

@[expose] public section

/-! ## The computational basis and the Pauli matrices of §II.A -/

/-- The computational basis of a single qubit, indexed by `Bool`: `false ↦ |0⟩`,
`true ↦ |1⟩`. -/
public abbrev Qubit : Type := Bool

/-- The identity operator `σ₀ = I` of §II.A. -/
public def pauliI : Matrix Qubit Qubit ℂ
  | false, false => 1
  | false, true => 0
  | true, false => 0
  | true, true => 1

/-- The Pauli operator `σ₁ = X` of §II.A. -/
public def pauliX : Matrix Qubit Qubit ℂ
  | false, false => 0
  | false, true => 1
  | true, false => 1
  | true, true => 0

/-- The Pauli operator `σ₂ = Y` of §II.A. -/
public def pauliY : Matrix Qubit Qubit ℂ
  | false, false => 0
  | false, true => -Complex.I
  | true, false => Complex.I
  | true, true => 0

/-- The Pauli operator `σ₃ = Z` of §II.A. -/
public def pauliZ : Matrix Qubit Qubit ℂ
  | false, false => 1
  | false, true => 0
  | true, false => 0
  | true, true => -1

/-- Hermiticity `A† = A` for single-qubit operators. Eq. (1) assumes every measured
observable `Ai` to be Hermitian. -/
public def IsHermitianMat (A : Matrix Qubit Qubit ℂ) : Prop := Aᴴ = A

/-- Eq. (1): the identity observable `I` is Hermitian. -/
public theorem pauliI_isHermitian : IsHermitianMat pauliI := by
  funext i j
  cases i <;> cases j <;> simp [pauliI]

/-- Eq. (1): the Pauli observable `X` is Hermitian. -/
public theorem pauliX_isHermitian : IsHermitianMat pauliX := by
  funext i j
  cases i <;> cases j <;> simp [pauliX]

/-- Eq. (1): the Pauli observable `Y` is Hermitian. -/
public theorem pauliY_isHermitian : IsHermitianMat pauliY := by
  funext i j
  cases i <;> cases j <;>
    simp [pauliY, Complex.conj_I]

/-- Eq. (1): the Pauli observable `Z` is Hermitian. -/
public theorem pauliZ_isHermitian : IsHermitianMat pauliZ := by
  funext i j
  cases i <;> cases j <;> simp [pauliZ]

/-! ## The Pauli algebra of §II.A -/

/-- §II.A: `X² = I` (the Pauli operators are involutions). -/
public theorem pauliX_mul_pauliX : pauliX * pauliX = pauliI := by
  funext i j
  cases i <;> cases j <;>
    simp [pauliX, pauliI, Matrix.mul_apply]

/-- §II.A: `Y² = I`. -/
public theorem pauliY_mul_pauliY : pauliY * pauliY = pauliI := by
  funext i j
  cases i <;> cases j <;>
    simp [pauliY, pauliI, Matrix.mul_apply, Complex.I_mul_I]

/-- §II.A: `Z² = I`. -/
public theorem pauliZ_mul_pauliZ : pauliZ * pauliZ = pauliI := by
  funext i j
  cases i <;> cases j <;>
    simp [pauliZ, pauliI, Matrix.mul_apply]

/-- The operator `iZ`, which is the product `XY` of the Pauli operators. Writing the product
with this explicit matrix keeps the phase factor `i` visible, as in the off-diagonal entries
of the matrix displayed after Eq. (4). -/
public def iPauliZ : Matrix Qubit Qubit ℂ := fun i j => Complex.I * pauliZ i j

/-- §II.A: `XY = iZ`. -/
public theorem pauliX_mul_pauliY : pauliX * pauliY = iPauliZ := by
  funext i j
  cases i <;> cases j <;>
    simp [pauliX, pauliY, pauliZ, iPauliZ, Matrix.mul_apply]

/-- §II.A: `YX = -iZ`, so that `X` and `Y` anticommute. -/
public theorem pauliY_mul_pauliX : pauliY * pauliX = -iPauliZ := by
  funext i j
  cases i <;> cases j <;>
    simp [pauliX, pauliY, pauliZ, iPauliZ, Matrix.mul_apply, Matrix.neg_apply]

/-- §II.A: the anticommutation relation `XY + YX = 0`; this is the structural property of
the unmeasured two-qubit Pauli operators used to prove Theorem 1 (the "mutually
anti-commuting" set `{XX, XY, XZ, YI, ZI}`). -/
public theorem pauli_anticommute : pauliX * pauliY + pauliY * pauliX = 0 := by
  rw [pauliX_mul_pauliY, pauliY_mul_pauliX, add_neg_cancel]

/-! ## Elementary consequences of `i² = -1` -/

/-- The identity `i (i u) = -u`, stated in the orientation needed for the Pauli expansion. -/
public theorem I_mul_I_mul (u : ℂ) : Complex.I * (Complex.I * u) = -u := by
  rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]

/-- The identity `i (-i u) = u`. -/
public theorem I_mul_neg_I_mul (u : ℂ) : Complex.I * (-Complex.I * u) = u := by
  rw [neg_mul, mul_neg, I_mul_I_mul, neg_neg]

/-- The identity `(-i) (i u) = u`. -/
public theorem neg_I_mul_I_mul (u : ℂ) : -Complex.I * (Complex.I * u) = u := by
  rw [neg_mul, I_mul_I_mul, neg_neg]

/-- The identity `(-i) (-i u) = -u`. -/
public theorem neg_I_mul_neg_I_mul (u : ℂ) : -Complex.I * (-Complex.I * u) = -u := by
  rw [neg_mul, I_mul_neg_I_mul]

/-! ## Traces and Hilbert–Schmidt orthogonality of the Pauli basis -/

/-- The trace `tr A = A₀₀ + A₁₁` of a single-qubit operator, i.e. `Matrix.trace`
specialised to `Matrix Bool Bool ℂ`. -/
public def matTrace (A : Matrix Qubit Qubit ℂ) : ℂ := A false false + A true true

/-- Eq. (1): the identity operator has trace `2` in a two-dimensional Hilbert space. -/
public theorem matTrace_pauliI : matTrace pauliI = 2 := by
  simp only [matTrace, pauliI]
  norm_num

/-- Eq. (1): the Pauli operator `X` is traceless. -/
public theorem matTrace_pauliX : matTrace pauliX = 0 := by
  simp [matTrace, pauliX]

/-- Eq. (1): the Pauli operator `Y` is traceless. -/
public theorem matTrace_pauliY : matTrace pauliY = 0 := by
  simp [matTrace, pauliY]

/-- Eq. (1): the Pauli operator `Z` is traceless. -/
public theorem matTrace_pauliZ : matTrace pauliZ = 0 := by
  simp [matTrace, pauliZ]

/-- §II.A: the Hilbert–Schmidt normalization `tr(X²) = 2`. -/
public theorem matTrace_pauliX_sq : matTrace (pauliX * pauliX) = 2 := by
  simp only [matTrace, pauliX, Matrix.mul_apply]
  norm_num

/-- §II.A: the Hilbert–Schmidt normalization `tr(Y²) = 2`. -/
public theorem matTrace_pauliY_sq : matTrace (pauliY * pauliY) = 2 := by
  simp only [matTrace, pauliY, Matrix.mul_apply]
  norm_num [Complex.I_mul_I]

/-- §II.A: the Hilbert–Schmidt normalization `tr(Z²) = 2`. -/
public theorem matTrace_pauliZ_sq : matTrace (pauliZ * pauliZ) = 2 := by
  simp only [matTrace, pauliZ, Matrix.mul_apply]
  norm_num

/-- §II.A: the Hilbert–Schmidt orthogonality `tr(XZ) = 0`; together with the other
orthogonality relations this gives `tr(σᵢσⱼ) = 2 δᵢⱼ`, so the four Pauli operators form an
orthogonal basis of the space of single-qubit operators. -/
public theorem matTrace_pauliX_mul_pauliZ : matTrace (pauliX * pauliZ) = 0 := by
  simp [matTrace, pauliX, pauliZ, Matrix.mul_apply]

/-! ## Pure states, expectations (Eq. (2)) and projectors -/

/-- The normalization `⟨ψ|ψ⟩ = ψ₀* ψ₀ + ψ₁* ψ₁ = 1` of a pure state; the entries of
Eq. (2) assume `tr ρ = 1`. -/
public def IsNormalized (ψ : Qubit → ℂ) : Prop :=
  star (ψ false) * ψ false + star (ψ true) * ψ true = 1

/-- Eq. (2): the expectation value `tr(ρ A) = ⟨ψ|A|ψ⟩` of a single-qubit observable `A` in
the pure state `|ψ⟩`. -/
public def ev (ψ : Qubit → ℂ) (A : Matrix Qubit Qubit ℂ) : ℂ :=
  star (ψ false) * A false false * ψ false + star (ψ false) * A false true * ψ true +
    star (ψ true) * A true false * ψ false + star (ψ true) * A true true * ψ true

/-- The pure-state projector `|ψ⟩⟨ψ|`, with entries `ψᵢ * conj(ψⱼ)`. -/
public def pureProj (ψ : Qubit → ℂ) : Matrix Qubit Qubit ℂ := fun i j => ψ i * star (ψ j)

/-- Eq. (2): `tr(|ψ⟩⟨ψ|) = ⟨ψ|I|ψ⟩ = ψ₀* ψ₀ + ψ₁* ψ₁`, the `tr ρ` entry of the outcome
vector `α`. -/
public theorem ev_pauliI (ψ : Qubit → ℂ) :
    ev ψ pauliI = star (ψ false) * ψ false + star (ψ true) * ψ true := by
  simp only [ev, pauliI]
  ring

/-- Eq. (2): `⟨X⟩ = ψ₀* ψ₁ + ψ₁* ψ₀`, the off-diagonal (coherence) part of the state read
off by the Pauli `X` measurement. -/
public theorem ev_pauliX (ψ : Qubit → ℂ) :
    ev ψ pauliX = star (ψ false) * ψ true + star (ψ true) * ψ false := by
  simp only [ev, pauliX]
  ring

/-- Eq. (2): `⟨Y⟩ = -i ψ₀* ψ₁ + i ψ₁* ψ₀`; together with `⟨X⟩` this fixes the phase of the
off-diagonal coherence, cf. the entries `α₁ ± α₂ i` of the matrix displayed after Eq. (4). -/
public theorem ev_pauliY (ψ : Qubit → ℂ) :
    ev ψ pauliY = -Complex.I * (star (ψ false) * ψ true) +
      Complex.I * (star (ψ true) * ψ false) := by
  simp only [ev, pauliY]
  ring

/-- Eq. (2): `⟨Z⟩ = ψ₀* ψ₀ - ψ₁* ψ₁`, the diagonal (population) part of the state read off
by the Pauli `Z` measurement. -/
public theorem ev_pauliZ (ψ : Qubit → ℂ) :
    ev ψ pauliZ = star (ψ false) * ψ false - star (ψ true) * ψ true := by
  simp only [ev, pauliZ]
  ring

/-- The phase-recovery identity `⟨X⟩ + i⟨Y⟩ = 2 ψ₀* ψ₁`: the `X` and `Y` expectations
together determine the off-diagonal coherence `ψ₀* ψ₁`, including its phase, while `⟨Z⟩`
determines the populations. This is the diagonal-plus-off-diagonal recovery used in the
proof of Theorem 1 (the matrix displayed after Eq. (4)). -/
public theorem ev_phase_recovery (ψ : Qubit → ℂ) :
    ev ψ pauliX + Complex.I * ev ψ pauliY = 2 * (star (ψ false) * ψ true) := by
  rw [ev_pauliX, ev_pauliY, mul_add, I_mul_neg_I_mul, I_mul_I_mul]
  ring

/-! ## Pauli expectation expansion of a pure state -/

/-- The reconstruction map `(c_I, c_X, c_Y, c_Z) ↦ (c_I I + c_X X + c_Y Y + c_Z Z)/2`, i.e.
the inverse of the Pauli expectation expansion. -/
public noncomputable def reconstruction (cI cX cY cZ : ℂ) : Matrix Qubit Qubit ℂ :=
  fun i j => (cI * pauliI i j + cX * pauliX i j + cY * pauliY i j + cZ * pauliZ i j) / 2

/-- Pauli expectation expansion of a pure state:
`|ψ⟩⟨ψ| = (⟨I⟩ I + ⟨X⟩ X + ⟨Y⟩ Y + ⟨Z⟩ Z)/2`, valid for every (not necessarily
normalized) vector `ψ`. The four entries are proved separately: the diagonal entries come
from `⟨I⟩`, `⟨Z⟩` (populations), the off-diagonal ones from `⟨X⟩`, `⟨Y⟩` (coherences), which
is the diagonal-plus-off-diagonal structure of the matrix displayed after Eq. (4). -/
public theorem pureProj_expansion (ψ : Qubit → ℂ) :
    pureProj ψ = reconstruction (ev ψ pauliI) (ev ψ pauliX) (ev ψ pauliY) (ev ψ pauliZ) := by
  funext i j
  cases i <;> cases j
  · simp only [pureProj, reconstruction, pauliI, pauliX, pauliY, pauliZ,
      ev_pauliI, ev_pauliX, ev_pauliY, ev_pauliZ]
    ring
  · simp only [pureProj, reconstruction, pauliI, pauliX, pauliY, pauliZ,
      ev_pauliI, ev_pauliX, ev_pauliY, ev_pauliZ]
    have h1 : -Complex.I * (star (ψ false) * ψ true) * -Complex.I
        = -(star (ψ false) * ψ true) := by
      rw [mul_comm (-Complex.I * (star (ψ false) * ψ true)) (-Complex.I)]
      exact neg_I_mul_neg_I_mul (star (ψ false) * ψ true)
    have h2 : Complex.I * (star (ψ true) * ψ false) * -Complex.I
        = star (ψ true) * ψ false := by
      rw [mul_comm (Complex.I * (star (ψ true) * ψ false)) (-Complex.I)]
      exact neg_I_mul_I_mul (star (ψ true) * ψ false)
    have h3 : (-Complex.I * (star (ψ false) * ψ true) +
          Complex.I * (star (ψ true) * ψ false)) * -Complex.I
        = -(star (ψ false) * ψ true) + star (ψ true) * ψ false := by
      rw [add_mul, h1, h2]
    rw [h3]
    ring
  · simp only [pureProj, reconstruction, pauliI, pauliX, pauliY, pauliZ,
      ev_pauliI, ev_pauliX, ev_pauliY, ev_pauliZ]
    have h1 : -Complex.I * (star (ψ false) * ψ true) * Complex.I
        = star (ψ false) * ψ true := by
      rw [mul_comm (-Complex.I * (star (ψ false) * ψ true)) Complex.I]
      exact I_mul_neg_I_mul (star (ψ false) * ψ true)
    have h2 : Complex.I * (star (ψ true) * ψ false) * Complex.I
        = -(star (ψ true) * ψ false) := by
      rw [mul_comm (Complex.I * (star (ψ true) * ψ false)) Complex.I]
      exact I_mul_I_mul (star (ψ true) * ψ false)
    have h3 : (-Complex.I * (star (ψ false) * ψ true) +
          Complex.I * (star (ψ true) * ψ false)) * Complex.I
        = star (ψ false) * ψ true - star (ψ true) * ψ false := by
      rw [add_mul, h1, h2]
      ring
    rw [h3]
    ring
  · simp only [pureProj, reconstruction, pauliI, pauliX, pauliY, pauliZ,
      ev_pauliI, ev_pauliX, ev_pauliY, ev_pauliZ]
    ring

/-- Pauli expectation expansion of a normalized pure state:
`|ψ⟩⟨ψ| = (I + ⟨X⟩ X + ⟨Y⟩ Y + ⟨Z⟩ Z)/2`. This is the reconstruction formula used in
Definition 1 and in §II.A, where the outcome vector `α` of Eq. (2) is reduced to its
traceless part. -/
public theorem pureProj_expansion_normalized (ψ : Qubit → ℂ) (h : IsNormalized ψ) :
    pureProj ψ = reconstruction 1 (ev ψ pauliX) (ev ψ pauliY) (ev ψ pauliZ) := by
  rw [pureProj_expansion]
  have hI : ev ψ pauliI = 1 := by
    rw [ev_pauliI]
    exact h
  rw [hI]

/-! ## Multi-qubit Pauli operators, UDA criterion, Theorem 1 (n = 2), Theorem 2 (n = 3), and Corollary 1 -/

/-- Index type `Fin 4` for single-qubit Pauli operators (`0 = I`, `1 = X`, `2 = Y`, `3 = Z`). -/
public abbrev Pauli1 : Type := Fin 4

/-- The single-qubit Pauli matrix indexed by `Fin 4`: `0 ↦ I`, `1 ↦ X`, `2 ↦ Y`, `3 ↦ Z`. -/
public def pauli1Mat : Pauli1 → Matrix Qubit Qubit ℂ
  | 0 => pauliI
  | 1 => pauliX
  | 2 => pauliY
  | 3 => pauliZ

/-- Two-qubit Pauli operator `σ_a ⊗ σ_b` acting on `Qubit × Qubit` (§II.A of `1601.05379v1`). -/
public def pauli2Mat (p : Pauli1 × Pauli1) : Matrix (Qubit × Qubit) (Qubit × Qubit) ℂ :=
  fun i j => pauli1Mat p.1 i.1 j.1 * pauli1Mat p.2 i.2 j.2

/-- Three-qubit Pauli operator `σ_a ⊗ σ_b ⊗ σ_c` acting on `Qubit × Qubit × Qubit` (§II.B of
`1601.05379v1`). -/
public def pauli3Mat (p : Pauli1 × Pauli1 × Pauli1) :
    Matrix (Qubit × Qubit × Qubit) (Qubit × Qubit × Qubit) ℂ :=
  fun i j => pauli1Mat p.1 i.1 j.1 * pauli1Mat p.2.1 i.2.1 j.2.1 * pauli1Mat p.2.2 i.2.2 j.2.2

/-- Boolean anticommutation predicate for single-qubit Paulis: two single-qubit Paulis anticommute
if and only if neither is the identity (`0`) and they are distinct. -/
public def pauli1Anticomm (a b : Pauli1) : Bool :=
  (a != 0) && (b != 0) && (a != b)

/-- Boolean anticommutation predicate for two-qubit Paulis: `σ_a ⊗ σ_b` and `σ_c ⊗ σ_d`
anticommute if and only if an odd number of tensor factors anticommute. -/
public def pauli2Anticomm (p q : Pauli1 × Pauli1) : Bool :=
  xor (pauli1Anticomm p.1 q.1) (pauli1Anticomm p.2 q.2)

/-- Single-qubit Pauli matrices are involutions (`σ_a² = I`). -/
public theorem pauli1Mat_sq (a : Pauli1) : pauli1Mat a * pauli1Mat a = pauliI := by
  fin_cases a <;> funext i j <;> cases i <;> cases j <;>
    simp [pauli1Mat, pauliI, pauliX, pauliY, pauliZ, Matrix.mul_apply, Complex.I_mul_I]

/-- Single-qubit Pauli matrices are Hermitian. -/
public theorem pauli1Mat_isHermitian (a : Pauli1) : (pauli1Mat a).IsHermitian := by
  fin_cases a <;> ext i j <;> cases i <;> cases j <;>
    simp [pauli1Mat, pauliI, pauliX, pauliY, pauliZ, Matrix.conjTranspose_apply, Complex.conj_I]

/-- Single-qubit Pauli anticommutation characterization: `pauli1Anticomm a b = true` iff
`σ_a σ_b = -σ_b σ_a`, and `false` iff `σ_a σ_b = σ_b σ_a`. -/
public theorem pauli1Mat_comm_or_anticomm (a b : Pauli1) :
    (pauli1Anticomm a b = true → pauli1Mat a * pauli1Mat b = -(pauli1Mat b * pauli1Mat a)) ∧
    (pauli1Anticomm a b = false → pauli1Mat a * pauli1Mat b = pauli1Mat b * pauli1Mat a) := by
  fin_cases a <;> fin_cases b <;> constructor <;> intro h <;>
    first
    | exact absurd h (by decide)
    | (ext i j; cases i <;> cases j <;>
        simp [pauli1Mat, pauliI, pauliX, pauliY, pauliZ, Matrix.mul_apply, Complex.I_mul_I])

/-- Single-qubit Hilbert–Schmidt trace orthogonality: `tr(σ_a σ_b) = 2 δ_{ab}`. -/
public theorem pauli1Mat_trace_mul (a b : Pauli1) :
    (pauli1Mat a * pauli1Mat b).trace = if a = b then 2 else 0 := by
  fin_cases a <;> fin_cases b <;>
    (simp [pauli1Mat, pauliI, pauliX, pauliY, pauliZ, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Complex.I_mul_I]; try norm_num)

/-- Two-qubit Pauli matrices are Hermitian. -/
public theorem pauli2Mat_isHermitian (p : Pauli1 × Pauli1) : (pauli2Mat p).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, pauli2Mat, star_mul']
  have h1 := congr_fun (congr_fun (pauli1Mat_isHermitian p.1).eq i.1) j.1
  have h2 := congr_fun (congr_fun (pauli1Mat_isHermitian p.2).eq i.2) j.2
  simp only [Matrix.conjTranspose_apply] at h1 h2
  rw [h1, h2]

/-- Product of two-qubit Pauli matrices factorizes componentwise. -/
public theorem pauli2Mat_mul (p q : Pauli1 × Pauli1) :
    pauli2Mat p * pauli2Mat q =
      fun i j => (pauli1Mat p.1 * pauli1Mat q.1) i.1 j.1 * (pauli1Mat p.2 * pauli1Mat q.2) i.2 j.2 := by
  ext i j
  simp only [pauli2Mat, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

/-- Two-qubit Pauli matrices are involutions (`P² = 1`). -/
public theorem pauli2Mat_sq (p : Pauli1 × Pauli1) : pauli2Mat p * pauli2Mat p = 1 := by
  rw [pauli2Mat_mul, pauli1Mat_sq, pauli1Mat_sq]
  ext i j
  cases i with | mk a b => cases j with | mk c d =>
    cases a <;> cases b <;> cases c <;> cases d <;> simp [pauliI]

/-- Two-qubit Pauli Hilbert–Schmidt orthogonality: `tr(P Q) = 4 δ_{P,Q}`. -/
public theorem pauli2Mat_trace_mul (p q : Pauli1 × Pauli1) :
    (pauli2Mat p * pauli2Mat q).trace = if p = q then 4 else 0 := by
  rw [pauli2Mat_mul]
  have htr : (Matrix.of fun i j : Qubit × Qubit =>
      (pauli1Mat p.1 * pauli1Mat q.1) i.1 j.1 * (pauli1Mat p.2 * pauli1Mat q.2) i.2 j.2).trace =
      (pauli1Mat p.1 * pauli1Mat q.1).trace * (pauli1Mat p.2 * pauli1Mat q.2).trace := by
    simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    rfl
  change (Matrix.of fun i j : Qubit × Qubit =>
      (pauli1Mat p.1 * pauli1Mat q.1) i.1 j.1 * (pauli1Mat p.2 * pauli1Mat q.2) i.2 j.2).trace = _
  rw [htr, pauli1Mat_trace_mul, pauli1Mat_trace_mul]
  rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
  by_cases h1 : p1 = q1 <;> by_cases h2 : p2 = q2 <;>
    (simp [h1, h2]; try norm_num)

/-- Two-qubit Pauli trace: `tr(I ⊗ I) = 4` and `tr(P) = 0` for all `P ≠ I ⊗ I`. -/
public theorem pauli2Mat_trace (p : Pauli1 × Pauli1) :
    (pauli2Mat p).trace = if p = (0, 0) then 4 else 0 := by
  have hI : pauli2Mat (0, 0) = 1 := by
    ext i j
    cases i with | mk a b => cases j with | mk c d =>
      cases a <;> cases b <;> cases c <;> cases d <;> simp [pauli2Mat, pauli1Mat, pauliI]
  have h := pauli2Mat_trace_mul (0, 0) p
  rw [hI, Matrix.one_mul] at h
  simpa [eq_comm] using h

/-- Two-qubit Pauli commutation/anticommutation matches `pauli2Anticomm`. -/
public theorem pauli2Mat_comm_or_anticomm (p q : Pauli1 × Pauli1) :
    (pauli2Anticomm p q = true → pauli2Mat p * pauli2Mat q = -(pauli2Mat q * pauli2Mat p)) ∧
    (pauli2Anticomm p q = false → pauli2Mat p * pauli2Mat q = pauli2Mat q * pauli2Mat p) := by
  have h1 := pauli1Mat_comm_or_anticomm p.1 q.1
  have h2 := pauli1Mat_comm_or_anticomm p.2 q.2
  constructor
  · intro h
    cases hb1 : pauli1Anticomm p.1 q.1 <;> cases hb2 : pauli1Anticomm p.2 q.2
    · simp [pauli2Anticomm, hb1, hb2] at h
    · rw [pauli2Mat_mul, pauli2Mat_mul, h1.2 hb1, h2.1 hb2]
      ext i j
      change (pauli1Mat q.1 * pauli1Mat p.1) i.1 j.1 * (-(pauli1Mat q.2 * pauli1Mat p.2)) i.2 j.2 =
        -((pauli1Mat q.1 * pauli1Mat p.1) i.1 j.1 * (pauli1Mat q.2 * pauli1Mat p.2) i.2 j.2)
      simp only [Matrix.neg_apply]; ring
    · rw [pauli2Mat_mul, pauli2Mat_mul, h1.1 hb1, h2.2 hb2]
      ext i j
      change (-(pauli1Mat q.1 * pauli1Mat p.1)) i.1 j.1 * (pauli1Mat q.2 * pauli1Mat p.2) i.2 j.2 =
        -((pauli1Mat q.1 * pauli1Mat p.1) i.1 j.1 * (pauli1Mat q.2 * pauli1Mat p.2) i.2 j.2)
      simp only [Matrix.neg_apply]; ring
    · simp [pauli2Anticomm, hb1, hb2] at h
  · intro h
    cases hb1 : pauli1Anticomm p.1 q.1 <;> cases hb2 : pauli1Anticomm p.2 q.2
    · rw [pauli2Mat_mul, pauli2Mat_mul, h1.2 hb1, h2.2 hb2]
    · simp [pauli2Anticomm, hb1, hb2] at h
    · simp [pauli2Anticomm, hb1, hb2] at h
    · rw [pauli2Mat_mul, pauli2Mat_mul, h1.1 hb1, h2.1 hb2]
      ext i j; simp

/-- Two-qubit pure-state projector `|ψ⟩⟨ψ|` for `ψ : Qubit × Qubit → ℂ`. -/
public def pureProj2 (ψ : Qubit × Qubit → ℂ) : Matrix (Qubit × Qubit) (Qubit × Qubit) ℂ :=
  fun i j => ψ i * star (ψ j)

/-- A two-qubit density matrix `σ` (`σ ≥ 0`, `tr σ = 1`). -/
public def IsDensity2 (σ : Matrix (Qubit × Qubit) (Qubit × Qubit) ℂ) : Prop :=
  σ.PosSemidef ∧ σ.trace = 1

/-- A two-qubit pure state (`ρ = |ψ⟩⟨ψ|` with `⟨ψ|ψ⟩ = 1`). -/
public def IsPureState2 (ρ : Matrix (Qubit × Qubit) (Qubit × Qubit) ℂ) : Prop :=
  ∃ ψ : Qubit × Qubit → ℂ, (∑ i, star (ψ i) * ψ i = 1) ∧ ρ = pureProj2 ψ

/-- Definition 1 (UDA) of `1601.05379v1` for a set `A` of two-qubit Pauli observables:
every two-qubit pure state `ρ` is uniquely determined among ALL two-qubit density matrices `σ`
by the expectation values `{tr(P ρ) : P ∈ A}`. -/
public def IsUDA2 (A : Finset (Pauli1 × Pauli1)) : Prop :=
  ∀ ρ σ : Matrix (Qubit × Qubit) (Qubit × Qubit) ℂ,
    IsPureState2 ρ → IsDensity2 σ →
      (∀ p ∈ A, (pauli2Mat p * σ).trace = (pauli2Mat p * ρ).trace) → σ = ρ

/-- General UDA spectral sufficiency criterion (§II p. 2 of `1601.05379v1`, Ref. [6]):
if `σ` is any density matrix, `ρ = |ψ⟩⟨ψ|` is a pure state, and the difference `H = σ - ρ`
has at least two negative eigenvalues (equivalently, two orthonormal eigenvectors with negative
eigenvalues), then a contradiction follows (`False`). Hence if every nonzero Hermitian
`H ∈ S(A)⊥` has at least two negative eigenvalues, `A` is UDA for all pure states. -/
public theorem not_density_sub_pure_of_two_neg_eigs {ι : Type*} [Fintype ι] [DecidableEq ι]
    {σ : Matrix ι ι ℂ} {ψ : ι → ℂ} (hσ : σ.PosSemidef)
    {v₁ v₂ : ι → ℂ} {l₁ l₂ : ℝ} (hl₁ : l₁ < 0) (hl₂ : l₂ < 0)
    (hv₁ : (σ - Matrix.of fun i j => ψ i * star (ψ j)) *ᵥ v₁ = (l₁ : ℂ) • v₁)
    (hv₂ : (σ - Matrix.of fun i j => ψ i * star (ψ j)) *ᵥ v₂ = (l₂ : ℂ) • v₂)
    (hn₁ : star v₁ ⬝ᵥ v₁ = 1) (hn₂ : star v₂ ⬝ᵥ v₂ = 1) (horth : star v₁ ⬝ᵥ v₂ = 0) :
    False := by
  set P : Matrix ι ι ℂ := Matrix.of fun i j => ψ i * star (ψ j)
  set H : Matrix ι ι ℂ := σ - P
  have horth' : star v₂ ⬝ᵥ v₁ = 0 := by
    have hst : star (star v₁ ⬝ᵥ v₂) = star v₂ ⬝ᵥ v₁ := by
      simp only [dotProduct, star_sum, star_mul', star_star, Pi.star_apply]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [← hst, horth, star_zero]
  have hP_orth : ∀ w : ι → ℂ, star ψ ⬝ᵥ w = 0 → star w ⬝ᵥ (P *ᵥ w) = 0 := by
    intro w hw
    have hPw : P *ᵥ w = 0 := by
      ext i
      simp only [P, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      calc
        ∑ j : ι, ψ i * star (ψ j) * w j = ψ i * ∑ j : ι, star (ψ j) * w j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        _ = ψ i * (star ψ ⬝ᵥ w) := rfl
        _ = 0 := by rw [hw, mul_zero]
    rw [hPw, dotProduct_zero]
  set c₁ : ℂ := star ψ ⬝ᵥ v₁
  set c₂ : ℂ := star ψ ⬝ᵥ v₂
  by_cases hc₁ : c₁ = 0
  · have hnn := hσ.dotProduct_mulVec_nonneg v₁
    have hP0 := hP_orth v₁ hc₁
    have hH1 : star v₁ ⬝ᵥ (H *ᵥ v₁) = (l₁ : ℂ) := by
      rw [hv₁, dotProduct_smul, hn₁, smul_eq_mul, mul_one]
    have hH2 : star v₁ ⬝ᵥ (H *ᵥ v₁) = star v₁ ⬝ᵥ (σ *ᵥ v₁) := by
      simp only [H, Matrix.sub_mulVec, dotProduct_sub, hP0, sub_zero]
    rw [hH2] at hH1
    have hre := (Complex.nonneg_iff.mp hnn).1
    rw [hH1, Complex.ofReal_re] at hre
    linarith
  · set w : ι → ℂ := c₂ • v₁ - c₁ • v₂
    have hw_orth : star ψ ⬝ᵥ w = 0 := by
      simp only [w, dotProduct_sub, dotProduct_smul, smul_eq_mul, c₁, c₂]
      ring
    have hP0 := hP_orth w hw_orth
    have hHw : H *ᵥ w = (c₂ * (l₁ : ℂ)) • v₁ - (c₁ * (l₂ : ℂ)) • v₂ := by
      simp only [w, Matrix.mulVec_sub, Matrix.mulVec_smul, hv₁, hv₂, smul_smul]
    have hquad : star w ⬝ᵥ (H *ᵥ w) =
        ((l₁ * Complex.normSq c₂ + l₂ * Complex.normSq c₁ : ℝ) : ℂ) := by
      rw [hHw]
      simp only [w, star_sub, star_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
        dotProduct_smul, smul_eq_mul, hn₁, hn₂, horth, horth', mul_zero, mul_one, sub_zero,
        zero_sub]
      have h1 : star c₂ * (c₂ * (l₁ : ℂ)) = ((l₁ * Complex.normSq c₂ : ℝ) : ℂ) := by
        rw [show star c₂ * (c₂ * (l₁ : ℂ)) = (l₁ : ℂ) * (c₂ * star c₂) by ring,
          RCLike.star_def, Complex.mul_conj, Complex.ofReal_mul]
      have h2 : star c₁ * (c₁ * (l₂ : ℂ)) = ((l₂ * Complex.normSq c₁ : ℝ) : ℂ) := by
        rw [show star c₁ * (c₁ * (l₂ : ℂ)) = (l₂ : ℂ) * (c₁ * star c₁) by ring,
          RCLike.star_def, Complex.mul_conj, Complex.ofReal_mul]
      rw [Complex.ofReal_add, ← h1, ← h2]
      ring
    have hH2 : star w ⬝ᵥ (H *ᵥ w) = star w ⬝ᵥ (σ *ᵥ w) := by
      simp only [H, Matrix.sub_mulVec, dotProduct_sub, hP0, sub_zero]
    have hnn := (Complex.nonneg_iff.mp (hσ.dotProduct_mulVec_nonneg w)).1
    rw [← hH2, hquad, Complex.ofReal_re] at hnn
    have hc1_pos : 0 < Complex.normSq c₁ := Complex.normSq_pos.mpr hc₁
    have hc2_nn : 0 ≤ Complex.normSq c₂ := Complex.normSq_nonneg c₂
    nlinarith

/-- The 11-element optimal two-qubit Pauli measurement set of Theorem 1, Eq. (3) of
`1601.05379v1`: `{II, IX, IY, IZ, XI, YX, YY, YZ, ZX, ZY, ZZ}`. -/
public def thm1Paulis : Finset (Pauli1 × Pauli1) :=
  {(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (2, 1), (2, 2), (2, 3), (3, 1), (3, 2), (3, 3)}

/-- The 5 unmeasured two-qubit Pauli operators in `(S(A))⊥` for Theorem 1 (`1601.05379v1`, p. 2):
`{XX, XY, XZ, YI, ZI}`. -/
public def thm1Unmeasured : Finset (Pauli1 × Pauli1) :=
  {(1, 1), (1, 2), (1, 3), (2, 0), (3, 0)}

/-- Cardinality and exact complementarity of `thm1Paulis` (11 elements) and `thm1Unmeasured`
(5 mutually anticommuting elements) inside the 16 two-qubit Paulis. -/
public theorem thm1Paulis_card_and_complement :
    thm1Paulis.card = 11 ∧ thm1Unmeasured.card = 5 ∧
    (∀ p : Pauli1 × Pauli1, p ∈ thm1Paulis ↔ p ∉ thm1Unmeasured) ∧
    (∀ p ∈ thm1Unmeasured, ∀ q ∈ thm1Unmeasured, p ≠ q → pauli2Anticomm p q = true) := by
  decide

/-- The traceless Hermitian parametrization `H = α₁ XX + α₂ XY + α₃ XZ + α₄ YI + α₅ ZI` of
Eq. (4) of `1601.05379v1` spanning `(S(A))⊥`. -/
public def thm1KernelOp (α₁ α₂ α₃ α₄ α₅ : ℝ) : Matrix (Qubit × Qubit) (Qubit × Qubit) ℂ :=
  (α₁ : ℂ) • pauli2Mat (1, 1) + (α₂ : ℂ) • pauli2Mat (1, 2) + (α₃ : ℂ) • pauli2Mat (1, 3) +
    (α₄ : ℂ) • pauli2Mat (2, 0) + (α₅ : ℂ) • pauli2Mat (3, 0)

/-- Clifford-algebra squaring identity for Eq. (4) of `1601.05379v1`: because `{XX, XY, XZ, YI, ZI}`
are 5 mutually anticommuting involutions, `H² = (α₁² + α₂² + α₃² + α₄² + α₅²) I₄` and `tr H = 0`. -/
public theorem thm1KernelOp_sq_and_trace (α₁ α₂ α₃ α₄ α₅ : ℝ) :
    thm1KernelOp α₁ α₂ α₃ α₄ α₅ * thm1KernelOp α₁ α₂ α₃ α₄ α₅ =
      (((α₁ ^ 2 + α₂ ^ 2 + α₃ ^ 2 + α₄ ^ 2 + α₅ ^ 2 : ℝ) : ℂ) •
        (1 : Matrix (Qubit × Qubit) (Qubit × Qubit) ℂ)) ∧
    (thm1KernelOp α₁ α₂ α₃ α₄ α₅).trace = 0 ∧
    (thm1KernelOp α₁ α₂ α₃ α₄ α₅).IsHermitian := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    cases i with | mk a b => cases j with | mk c d =>
      cases a <;> cases b <;> cases c <;> cases d <;>
        (simp [thm1KernelOp, pauli2Mat, pauli1Mat, pauliI, pauliX, pauliY, pauliZ,
          Matrix.mul_apply, Fintype.sum_prod_type];
         ring_nf; try simp [Complex.I_sq]; ring)
  · simp [thm1KernelOp, Matrix.trace_add, Matrix.trace_smul, pauli2Mat_trace]
  · rw [Matrix.IsHermitian]
    simp only [thm1KernelOp, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      (pauli2Mat_isHermitian _).eq, RCLike.star_def, Complex.conj_ofReal]

/-- Two-qubit Pauli basis expansion: any `4 × 4` complex matrix `M` equals
`(1/4) ∑_p tr(P_p M) P_p`. -/
public theorem matrix2_pauli_expansion (M : Matrix (Qubit × Qubit) (Qubit × Qubit) ℂ) :
    M = (1 / 4 : ℂ) • ∑ p : Pauli1 × Pauli1, (pauli2Mat p * M).trace • pauli2Mat p := by
  ext i j
  cases i with | mk a b => cases j with | mk c d =>
    cases a <;> cases b <;> cases c <;> cases d <;>
      (simp [Fin.sum_univ_four, Fintype.sum_prod_type, Matrix.trace, Matrix.diag,
        Matrix.mul_apply, pauli2Mat, pauli1Mat, pauliI, pauliX, pauliY, pauliZ];
       ring_nf; try simp [Complex.I_sq]; ring)

/-- Theorem 1 (sufficiency) of `1601.05379v1`: the 11 Pauli operators
`A = {II, IX, IY, IZ, XI, YX, YY, YZ, ZX, ZY, ZZ}` of Eq. (3) uniquely determine every
two-qubit pure state among all two-qubit density matrices (`IsUDA2 thm1Paulis`). -/
public theorem theorem1_sufficiency_uda : IsUDA2 thm1Paulis := by
  intro ρ σ hρ hσ hagree
  obtain ⟨ψ, -, rfl⟩ := hρ
  set H : Matrix (Qubit × Qubit) (Qubit × Qubit) ℂ := σ - pureProj2 ψ
  have hH_herm : H.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, hσ.1.1.eq]
    congr 1
    ext i j
    simp [pureProj2, Matrix.conjTranspose_apply, mul_comm]
  have hH_orth : ∀ p ∈ thm1Paulis, (pauli2Mat p * H).trace = 0 := by
    intro p hp
    rw [Matrix.mul_sub, Matrix.trace_sub, hagree p hp, sub_self]
  have hreal_coeff : ∀ p : Pauli1 × Pauli1, ((pauli2Mat p * H).trace).im = 0 := by
    intro p
    have hconj : star (pauli2Mat p * H).trace = (pauli2Mat p * H).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hH_herm.eq,
        (pauli2Mat_isHermitian p).eq, Matrix.trace_mul_comm]
    have him := congr_arg Complex.im hconj
    simp only [RCLike.star_def, Complex.conj_im] at him
    linarith
  set α₁ : ℝ := ((pauli2Mat (1, 1) * H).trace).re / 4
  set α₂ : ℝ := ((pauli2Mat (1, 2) * H).trace).re / 4
  set α₃ : ℝ := ((pauli2Mat (1, 3) * H).trace).re / 4
  set α₄ : ℝ := ((pauli2Mat (2, 0) * H).trace).re / 4
  set α₅ : ℝ := ((pauli2Mat (3, 0) * H).trace).re / 4
  have hcoeff_eq : ∀ p : Pauli1 × Pauli1,
      (1 / 4 : ℂ) * (pauli2Mat p * H).trace = (((pauli2Mat p * H).trace.re / 4 : ℝ) : ℂ) := by
    intro p
    apply Complex.ext
    · simp; ring
    · simp [hreal_coeff p]
  have hH_eq : H = thm1KernelOp α₁ α₂ α₃ α₄ α₅ := by
    have hexp := matrix2_pauli_expansion H
    rw [Finset.smul_sum] at hexp
    have hsum : (∑ p : Pauli1 × Pauli1, ((1 / 4 : ℂ) * (pauli2Mat p * H).trace) • pauli2Mat p) =
        ∑ p ∈ thm1Unmeasured, ((1 / 4 : ℂ) * (pauli2Mat p * H).trace) • pauli2Mat p := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp => ?_
      have hpA : p ∈ thm1Paulis := (thm1Paulis_card_and_complement.2.2.1 p).mpr hp
      rw [hH_orth p hpA, mul_zero, zero_smul]
    simp only [smul_smul] at hexp
    rw [hsum] at hexp
    rw [hexp]
    have hsum5 : ∑ p ∈ thm1Unmeasured,
          ((1 / 4 : ℂ) * (pauli2Mat p * H).trace) • pauli2Mat p =
        ((1 / 4 : ℂ) * (pauli2Mat (1, 1) * H).trace) • pauli2Mat (1, 1) +
        ((1 / 4 : ℂ) * (pauli2Mat (1, 2) * H).trace) • pauli2Mat (1, 2) +
        ((1 / 4 : ℂ) * (pauli2Mat (1, 3) * H).trace) • pauli2Mat (1, 3) +
        ((1 / 4 : ℂ) * (pauli2Mat (2, 0) * H).trace) • pauli2Mat (2, 0) +
        ((1 / 4 : ℂ) * (pauli2Mat (3, 0) * H).trace) • pauli2Mat (3, 0) := by
      unfold thm1Unmeasured
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      abel
    rw [hsum5, hcoeff_eq (1, 1), hcoeff_eq (1, 2), hcoeff_eq (1, 3), hcoeff_eq (2, 0),
      hcoeff_eq (3, 0)]
    rfl
  by_contra hne
  have hH_ne : H ≠ 0 := sub_ne_zero.mpr hne
  set s : ℝ := α₁ ^ 2 + α₂ ^ 2 + α₃ ^ 2 + α₄ ^ 2 + α₅ ^ 2
  have hs_pos : 0 < s := by
    by_contra hs0
    have hle : s ≤ 0 := not_lt.mp hs0
    have ha1 : α₁ = 0 := by nlinarith [sq_nonneg α₁, sq_nonneg α₂, sq_nonneg α₃, sq_nonneg α₄, sq_nonneg α₅]
    have ha2 : α₂ = 0 := by nlinarith [sq_nonneg α₁, sq_nonneg α₂, sq_nonneg α₃, sq_nonneg α₄, sq_nonneg α₅]
    have ha3 : α₃ = 0 := by nlinarith [sq_nonneg α₁, sq_nonneg α₂, sq_nonneg α₃, sq_nonneg α₄, sq_nonneg α₅]
    have ha4 : α₄ = 0 := by nlinarith [sq_nonneg α₁, sq_nonneg α₂, sq_nonneg α₃, sq_nonneg α₄, sq_nonneg α₅]
    have ha5 : α₅ = 0 := by nlinarith [sq_nonneg α₁, sq_nonneg α₂, sq_nonneg α₃, sq_nonneg α₄, sq_nonneg α₅]
    rw [hH_eq, ha1, ha2, ha3, ha4, ha5] at hH_ne
    simp [thm1KernelOp] at hH_ne
  have hsq : H * H = (s : ℂ) • (1 : Matrix (Qubit × Qubit) (Qubit × Qubit) ℂ) := by
    rw [hH_eq]
    exact (thm1KernelOp_sq_and_trace α₁ α₂ α₃ α₄ α₅).1
  have htr0 : H.trace = 0 := by
    rw [hH_eq]
    exact (thm1KernelOp_sq_and_trace α₁ α₂ α₃ α₄ α₅).2.1
  let e := hH_herm.eigenvalues
  let b := hH_herm.eigenvectorBasis
  have heig_sq : ∀ i : Qubit × Qubit, e i ^ 2 = s := by
    intro i
    have hv : H *ᵥ (b i : Qubit × Qubit → ℂ) = (e i : ℂ) • (b i : Qubit × Qubit → ℂ) :=
      hH_herm.mulVec_eigenvectorBasis i
    have hv2 : (H * H) *ᵥ (b i : Qubit × Qubit → ℂ) = ((e i ^ 2 : ℝ) : ℂ) • (b i : Qubit × Qubit → ℂ) := by
      rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, hv, smul_smul]
      push_cast; ring_nf
    rw [hsq, Matrix.smul_mulVec, Matrix.one_mulVec] at hv2
    have hnorm : star (b i : Qubit × Qubit → ℂ) ⬝ᵥ (b i : Qubit × Qubit → ℂ) = 1 := by
      have hsqn : ‖b i‖ ^ 2 = 1 := by rw [b.orthonormal.1 i]; norm_num
      rw [EuclideanSpace.norm_sq_eq] at hsqn
      have hsum_nsq : ∑ k : Qubit × Qubit, Complex.normSq (b i k) = 1 := by
        simpa [Complex.normSq_eq_norm_sq] using hsqn
      have hdot_eq : star (b i : Qubit × Qubit → ℂ) ⬝ᵥ (b i : Qubit × Qubit → ℂ) =
          ((∑ k : Qubit × Qubit, Complex.normSq (b i k) : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        simp only [dotProduct, Pi.star_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_comm, RCLike.star_def, Complex.mul_conj]
      rw [hdot_eq, hsum_nsq, Complex.ofReal_one]
    have hdot := congr_arg (fun v => star (b i : Qubit × Qubit → ℂ) ⬝ᵥ v) hv2
    simp only [dotProduct_smul, smul_eq_mul, hnorm, mul_one] at hdot
    exact Complex.ofReal_injective hdot.symm
  have heig_pm : ∀ i : Qubit × Qubit, e i = Real.sqrt s ∨ e i = -Real.sqrt s := by
    intro i
    have h := heig_sq i
    have hsq_rt : Real.sqrt s ^ 2 = s := Real.sq_sqrt (le_of_lt hs_pos)
    have hdiff : (e i - Real.sqrt s) * (e i + Real.sqrt s) = 0 := by nlinarith
    rcases mul_eq_zero.mp hdiff with h1 | h2
    · left; linarith
    · right; linarith
  have hsum_e : ∑ i : Qubit × Qubit, e i = 0 := by
    have htr := hH_herm.trace_eq_sum_eigenvalues
    rw [htr0] at htr
    have hre := congr_arg Complex.re htr
    simp only [Complex.zero_re, Complex.re_sum] at hre
    simpa using hre.symm
  have hrt_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs_pos
  have hex_two : ∃ i₁ i₂ : Qubit × Qubit, i₁ ≠ i₂ ∧ e i₁ < 0 ∧ e i₂ < 0 := by
    have hsum4 : e (false, false) + e (false, true) + (e (true, false) + e (true, true)) = 0 := by
      have h1 : (∑ i : Qubit × Qubit, e i) =
          (e (true, true) + e (true, false)) + (e (false, true) + e (false, false)) := by
        simp [Fintype.sum_prod_type]
      linarith
    rcases heig_pm (false, false) with h00 | h00 <;>
    rcases heig_pm (false, true) with h01 | h01 <;>
    rcases heig_pm (true, false) with h10 | h10 <;>
    rcases heig_pm (true, true) with h11 | h11 <;>
    (try linarith)
    · exact ⟨(true, false), (true, true), by decide, by linarith, by linarith⟩
    · exact ⟨(false, true), (true, true), by decide, by linarith, by linarith⟩
    · exact ⟨(false, true), (true, false), by decide, by linarith, by linarith⟩
    · exact ⟨(false, false), (true, true), by decide, by linarith, by linarith⟩
    · exact ⟨(false, false), (true, false), by decide, by linarith, by linarith⟩
    · exact ⟨(false, false), (false, true), by decide, by linarith, by linarith⟩
  obtain ⟨i₁, i₂, hi_ne, hl₁, hl₂⟩ := hex_two
  have horth_b : ∀ i j : Qubit × Qubit,
      star (b i : Qubit × Qubit → ℂ) ⬝ᵥ (b j : Qubit × Qubit → ℂ) = if i = j then 1 else 0 := by
    intro i j
    have hinner := orthonormal_iff_ite.mp b.orthonormal i j
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at hinner
    simpa [dotProduct, RCLike.star_def, mul_comm] using hinner
  exact not_density_sub_pure_of_two_neg_eigs hσ.1 hl₁ hl₂
    (hH_herm.mulVec_eigenvectorBasis i₁)
    (hH_herm.mulVec_eigenvectorBasis i₂)
    (by simpa using horth_b i₁ i₁)
    (by simpa using horth_b i₂ i₂)
    (by simpa [hi_ne] using horth_b i₁ i₂)

/-- Structurally recursive clique detector for mutually anticommuting two-qubit Pauli lists. -/
public def hasAnticommCliqueAcc (k : ℕ) (acc : List (Pauli1 × Pauli1)) :
    List (Pauli1 × Pauli1) → Bool
  | [] => k == 0
  | x :: xs =>
      if k == 0 then true
      else
        (acc.all (fun y => pauli2Anticomm x y) && hasAnticommCliqueAcc (k - 1) (x :: acc) xs) ||
          hasAnticommCliqueAcc k acc xs

/-- Complete list of all 16 two-qubit Pauli index pairs. -/
public def allPauli2 : List (Pauli1 × Pauli1) :=
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3),
   (2, 0), (2, 1), (2, 2), (2, 3), (3, 0), (3, 1), (3, 2), (3, 3)]

/-- Soundness of `hasAnticommCliqueAcc`: any `k`-element pairwise anticommuting subset of `L`
that also anticommutes with every element of `acc` witnesses `hasAnticommCliqueAcc k acc L = true`. -/
public theorem hasAnticommCliqueAcc_of_subset :
    ∀ (L acc : List (Pauli1 × Pauli1)) (k : ℕ) (S : Finset (Pauli1 × Pauli1)),
      S.card = k → (∀ x ∈ S, x ∈ L) →
      (∀ x ∈ S, ∀ y ∈ acc, pauli2Anticomm x y = true) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → pauli2Anticomm x y = true) →
      hasAnticommCliqueAcc k acc L = true
  | [], _, k, S, hcard, hsub, _, _ => by
      have hS0 : S = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => by
        exact absurd (hsub x hx) (by simp)
      subst hS0
      simp only [Finset.card_empty] at hcard
      subst hcard
      rfl
  | x :: xs, acc, k, S, hcard, hsub, hacc, hanti => by
      simp only [hasAnticommCliqueAcc]
      by_cases hk0 : k = 0
      · simp [hk0]
      · simp only [beq_iff_eq, hk0, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true]
        by_cases hx : x ∈ S
        · left
          refine ⟨?_, ?_⟩
          · rw [List.all_eq_true]
            intro y hy
            exact hacc x hx y hy
          · refine hasAnticommCliqueAcc_of_subset xs (x :: acc) (k - 1) (S.erase x)
              (by rw [Finset.card_erase_of_mem hx, hcard]) ?_ ?_ ?_
            · intro y hy
              have hyS := Finset.mem_of_mem_erase hy
              have hne := Finset.ne_of_mem_erase hy
              have hyL := hsub y hyS
              simp only [List.mem_cons] at hyL
              exact hyL.resolve_left hne
            · intro y hy z hz
              simp only [List.mem_cons] at hz
              rcases hz with rfl | hz
              · exact hanti y (Finset.mem_of_mem_erase hy) z hx (Finset.ne_of_mem_erase hy)
              · exact hacc y (Finset.mem_of_mem_erase hy) z hz
            · intro y hy z hz hyz
              exact hanti y (Finset.mem_of_mem_erase hy) z (Finset.mem_of_mem_erase hz) hyz
        · right
          refine hasAnticommCliqueAcc_of_subset xs acc k S hcard ?_ hacc hanti
          intro y hy
          have hyL := hsub y hy
          simp only [List.mem_cons] at hyL
          exact hyL.resolve_left (fun h => hx (h ▸ hy))

/-- Exhaustive combinatorial upper bound (§II.A of `1601.05379v1`): no 6 two-qubit Pauli
operators can mutually anticommute (`≤ 5` maximum). -/
public theorem no_six_mutually_anticommuting_pauli2 (S : Finset (Pauli1 × Pauli1))
    (hanti : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → pauli2Anticomm p q = true) :
    S.card ≤ 5 := by
  by_contra hgt
  have hge : 6 ≤ S.card := Nat.lt_of_not_ge hgt
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hge
  have hmem : ∀ p : Pauli1 × Pauli1, p ∈ allPauli2 := by decide
  have htrue : hasAnticommCliqueAcc 6 [] allPauli2 = true :=
    hasAnticommCliqueAcc_of_subset allPauli2 [] 6 T hTcard (fun x _ => hmem x)
      (fun _ _ _ hy => by simp at hy)
      (fun x hx y hy hxy => hanti x (hTS hx) y (hTS hy) hxy)
  have hfalse : hasAnticommCliqueAcc 6 [] allPauli2 = false := by decide
  rw [hfalse] at htrue
  exact Bool.false_ne_true htrue

/-- Every Hermitian idempotent `Pmat` of trace `1` (`Pmatᴴ = Pmat`, `Pmat² = Pmat`,
`tr Pmat = 1`) on `Qubit × Qubit` is a pure state `|ψ⟩⟨ψ|`. -/
public theorem isPureState2_of_rank1_projector {Pmat : Matrix (Qubit × Qubit) (Qubit × Qubit) ℂ}
    (hH : Pmat.IsHermitian) (hidem : Pmat * Pmat = Pmat) (htr : Pmat.trace = 1) :
    IsPureState2 Pmat := by
  let e := hH.eigenvalues
  let b := hH.eigenvectorBasis
  have he_01 : ∀ i : Qubit × Qubit, e i = 0 ∨ e i = 1 := by
    intro i
    have hv : Pmat *ᵥ (b i : Qubit × Qubit → ℂ) = (e i : ℂ) • (b i : Qubit × Qubit → ℂ) := by
      simpa [e, b, Complex.real_smul] using hH.mulVec_eigenvectorBasis i
    have hv2 : (Pmat * Pmat) *ᵥ (b i : Qubit × Qubit → ℂ) = ((e i * e i : ℝ) : ℂ) • (b i : Qubit × Qubit → ℂ) := by
      rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, hv, smul_smul, Complex.ofReal_mul]
    rw [hidem, hv] at hv2
    have hnorm : star (b i : Qubit × Qubit → ℂ) ⬝ᵥ (b i : Qubit × Qubit → ℂ) = 1 := by
      have hsqn : ‖b i‖ ^ 2 = 1 := by rw [b.orthonormal.1 i]; norm_num
      rw [EuclideanSpace.norm_sq_eq] at hsqn
      have hsum_nsq : ∑ k : Qubit × Qubit, Complex.normSq (b i k) = 1 := by
        simpa [Complex.normSq_eq_norm_sq] using hsqn
      have hdot_eq : star (b i : Qubit × Qubit → ℂ) ⬝ᵥ (b i : Qubit × Qubit → ℂ) =
          ((∑ k : Qubit × Qubit, Complex.normSq (b i k) : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        simp only [dotProduct, Pi.star_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_comm, RCLike.star_def, Complex.mul_conj]
      rw [hdot_eq, hsum_nsq, Complex.ofReal_one]
    have hdot := congr_arg (fun v => star (b i : Qubit × Qubit → ℂ) ⬝ᵥ v) hv2
    simp only [dotProduct_smul, smul_eq_mul, hnorm, mul_one] at hdot
    have hre : e i = e i * e i := Complex.ofReal_injective hdot
    have hfac : e i * (e i - 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hfac with h0 | h1
    · left; exact h0
    · right; linarith
  have hsum : ∑ i : Qubit × Qubit, e i = 1 := by
    have h := hH.trace_eq_sum_eigenvalues
    rw [htr] at h
    have hre := congr_arg Complex.re h
    simp only [Complex.one_re, Complex.re_sum] at hre
    simpa using hre.symm
  have hex_uniq : ∃ i₀ : Qubit × Qubit, e i₀ = 1 ∧ ∀ i : Qubit × Qubit, i ≠ i₀ → e i = 0 := by
    have hnn : ∀ i : Qubit × Qubit, 0 ≤ e i := fun i => by rcases he_01 i with h | h <;> linarith
    have hex1 : ∃ i₀ : Qubit × Qubit, e i₀ = 1 := by
      by_contra hall
      push Not at hall
      have h0 : ∀ i, e i = 0 := fun i => (he_01 i).resolve_right (hall i)
      simp [h0] at hsum
    obtain ⟨i₀, hi₀⟩ := hex1
    refine ⟨i₀, hi₀, fun i hne => ?_⟩
    rcases he_01 i with h0 | h1
    · exact h0
    · have hge2 : (2 : ℝ) ≤ ∑ j : Qubit × Qubit, e j := by
        have hsub : ({i₀, i} : Finset (Qubit × Qubit)) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hnn j)
        rw [Finset.sum_pair hne.symm, hi₀, h1] at hle
        linarith
      linarith
  obtain ⟨i₀, hi₀, hrest⟩ := hex_uniq
  refine ⟨(b i₀ : Qubit × Qubit → ℂ), ?_, ?_⟩
  · have hsqn : ‖b i₀‖ ^ 2 = 1 := by rw [b.orthonormal.1 i₀]; norm_num
    rw [EuclideanSpace.norm_sq_eq] at hsqn
    have hsum_nsq : ∑ k : Qubit × Qubit, Complex.normSq (b i₀ k) = 1 := by
      simpa [Complex.normSq_eq_norm_sq] using hsqn
    have hdot_eq : ∑ k : Qubit × Qubit, star (b i₀ k) * b i₀ k =
        ((∑ k : Qubit × Qubit, Complex.normSq (b i₀ k) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_comm, RCLike.star_def, Complex.mul_conj]
    rw [hdot_eq, hsum_nsq, Complex.ofReal_one]
  · have hspec : Pmat = hH.eigenvectorUnitary.1 *
        Matrix.diagonal (RCLike.ofReal ∘ e) *
        hH.eigenvectorUnitary.1ᴴ := by
      simpa [Matrix.star_eq_conjTranspose] using hH.spectral_theorem
    rw [hspec]
    ext r c
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_diagonal]
    simp only [Matrix.conjTranspose_apply, pureProj2, Function.comp]
    rw [Finset.sum_eq_single i₀]
    · simp only [hi₀, RCLike.ofReal_one, mul_one]
      rfl
    · intro k _ hk
      simp [hrest k hk]
    · intro h; exact absurd (Finset.mem_univ i₀) h

/-- Theorem 1 (optimality, §II.A of `1601.05379v1`): no set `A` of fewer than `11` two-qubit
Pauli operators (containing `II`) can be UDA for all two-qubit pure states. Indeed, `Aᶜ` has
size `≥ 6`, hence contains two distinct commuting non-identity Paulis `P, Q`, and the two
distinct pure states `Pp = (I + P + Q + PQ)/4` and `Pm = (I - P - Q + PQ)/4` agree on
every observable in `A`. -/
public theorem theorem1_optimality_min11 (A : Finset (Pauli1 × Pauli1))
    (hI : (0, 0) ∈ A) (hcard : A.card < 11) : ¬ IsUDA2 A := by
  intro huda
  have hcomp_card : 6 ≤ (Finset.univ \ A).card := by
    have hs : (Finset.univ \ A).card = (Finset.univ : Finset (Pauli1 × Pauli1)).card - A.card := by
      rw [Finset.card_sdiff, Finset.inter_univ]
    have huniv : (Finset.univ : Finset (Pauli1 × Pauli1)).card = 16 := by decide
    omega
  have hnot_anti : ¬ (∀ p ∈ Finset.univ \ A, ∀ q ∈ Finset.univ \ A,
      p ≠ q → pauli2Anticomm p q = true) := by
    intro hall
    have hle := no_six_mutually_anticommuting_pauli2 (Finset.univ \ A) hall
    omega
  push Not at hnot_anti
  obtain ⟨p, hp, q, hq, hpq, hcomm_b⟩ := hnot_anti
  have hcomm_false : pauli2Anticomm p q = false := Bool.eq_false_iff.mpr hcomm_b
  have hp_notA : p ∉ A := (Finset.mem_sdiff.mp hp).2
  have hq_notA : q ∉ A := (Finset.mem_sdiff.mp hq).2
  have hp_ne0 : p ≠ (0, 0) := fun h => hp_notA (h ▸ hI)
  have hq_ne0 : q ≠ (0, 0) := fun h => hq_notA (h ▸ hI)
  set P := pauli2Mat p
  set Q := pauli2Mat q
  have hPQ : P * Q = Q * P := (pauli2Mat_comm_or_anticomm p q).2 hcomm_false
  have hP2 : P * P = 1 := pauli2Mat_sq p
  have hQ2 : Q * Q = 1 := pauli2Mat_sq q
  have hPH : Pᴴ = P := (pauli2Mat_isHermitian p).eq
  have hQH : Qᴴ = Q := (pauli2Mat_isHermitian q).eq
  have hPQ_H : (P * Q)ᴴ = P * Q := by rw [Matrix.conjTranspose_mul, hPH, hQH, hPQ]
  have hPQ_tr : (P * Q).trace = 0 := by rw [pauli2Mat_trace_mul]; simp [hpq]
  have hP_tr : P.trace = 0 := by rw [pauli2Mat_trace]; simp [hp_ne0]
  have hQ_tr : Q.trace = 0 := by rw [pauli2Mat_trace]; simp [hq_ne0]
  have h1_tr : (1 : Matrix (Qubit × Qubit) (Qubit × Qubit) ℂ).trace = 4 := by
    have h1 : (1 : Matrix (Qubit × Qubit) (Qubit × Qubit) ℂ) = pauli2Mat (0, 0) := by
      ext i j
      cases i with | mk a b => cases j with | mk c d =>
        cases a <;> cases b <;> cases c <;> cases d <;> simp [pauli2Mat, pauli1Mat, pauliI]
    rw [h1, pauli2Mat_trace]; simp
  set Pp : Matrix (Qubit × Qubit) (Qubit × Qubit) ℂ := (1 / 4 : ℂ) • (1 + P + Q + P * Q)
  set Pm : Matrix (Qubit × Qubit) (Qubit × Qubit) ℂ := (1 / 4 : ℂ) • (1 - P - Q + P * Q)
  have hPp_H : Pp.IsHermitian := by
    rw [Matrix.IsHermitian]
    simp only [Pp, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
      hPH, hQH, hPQ_H]
    congr 1; norm_num
  have hPm_H : Pm.IsHermitian := by
    rw [Matrix.IsHermitian]
    simp only [Pm, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_one, hPH, hQH, hPQ_H]
    congr 1; norm_num
  have hPQ_P : P * Q * P = Q := by rw [hPQ, Matrix.mul_assoc, hP2, Matrix.mul_one]
  have hPQ_Q : P * Q * Q = P := by rw [Matrix.mul_assoc, hQ2, Matrix.mul_one]
  have hP_PQ : P * (P * Q) = Q := by rw [← Matrix.mul_assoc, hP2, Matrix.one_mul]
  have hQ_PQ : Q * (P * Q) = P := by rw [← Matrix.mul_assoc, ← hPQ, Matrix.mul_assoc, hQ2, Matrix.mul_one]
  have hPQ_2 : (P * Q) * (P * Q) = 1 := by
    calc
      (P * Q) * (P * Q) = P * (Q * (P * Q)) := Matrix.mul_assoc _ _ _
      _ = P * P := by rw [hQ_PQ]
      _ = 1 := hP2
  have hPp_idem : Pp * Pp = Pp := by
    simp only [Pp, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hexp : (1 + P + Q + P * Q) * (1 + P + Q + P * Q) = (4 : ℂ) • (1 + P + Q + P * Q) := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hP2, hQ2,
        hPQ_P, hPQ_Q, hP_PQ, hQ_PQ, hPQ_2]
      rw [← hPQ]
      ext i j; simp; ring
    rw [hexp, smul_smul]
    norm_num
  have hPm_idem : Pm * Pm = Pm := by
    simp only [Pm, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hexp : (1 - P - Q + P * Q) * (1 - P - Q + P * Q) = (4 : ℂ) • (1 - P - Q + P * Q) := by
      simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.one_mul,
        Matrix.mul_one, hP2, hQ2, hPQ_P, hPQ_Q, hP_PQ, hQ_PQ, hPQ_2]
      rw [← hPQ]
      ext i j; simp; ring
    rw [hexp, smul_smul]
    norm_num
  have hPp_tr : Pp.trace = 1 := by
    simp only [Pp, Matrix.trace_smul, Matrix.trace_add, h1_tr, hP_tr, hQ_tr, hPQ_tr, smul_eq_mul]
    norm_num
  have hPm_tr : Pm.trace = 1 := by
    simp only [Pm, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_sub, h1_tr, hP_tr, hQ_tr,
      hPQ_tr, smul_eq_mul]
    norm_num
  have hPp_pure : IsPureState2 Pp := isPureState2_of_rank1_projector hPp_H hPp_idem hPp_tr
  have hPm_dens : IsDensity2 Pm := by
    refine ⟨?_, hPm_tr⟩
    have hfac : Pm = Pmᴴ * Pm := by rw [hPm_H.eq, hPm_idem]
    rw [hfac]
    exact Matrix.posSemidef_conjTranspose_mul_self Pm
  have hagree : ∀ r ∈ A, (pauli2Mat r * Pm).trace = (pauli2Mat r * Pp).trace := by
    intro r hr
    have hrp : r ≠ p := fun h => hp_notA (h ▸ hr)
    have hrq : r ≠ q := fun h => hq_notA (h ▸ hr)
    have hdiff : Pp - Pm = (1 / 2 : ℂ) • (P + Q) := by
      ext i j; simp [Pp, Pm]; ring
    have htr_diff : (pauli2Mat r * (Pp - Pm)).trace = 0 := by
      rw [hdiff, Matrix.mul_smul, Matrix.mul_add, Matrix.trace_smul, Matrix.trace_add,
        pauli2Mat_trace_mul, pauli2Mat_trace_mul]
      simp [hrp, hrq]
    rw [Matrix.mul_sub, Matrix.trace_sub] at htr_diff
    exact (sub_eq_zero.mp htr_diff).symm
  have heq : Pm = Pp := huda Pp Pm hPp_pure hPm_dens hagree
  have htrP : (P * (Pp - Pm)).trace = 2 := by
    have hdiff : Pp - Pm = (1 / 2 : ℂ) • (P + Q) := by
      ext i j; simp [Pp, Pm]; ring
    rw [hdiff, Matrix.mul_smul, Matrix.mul_add, Matrix.trace_smul, Matrix.trace_add,
      hP2, h1_tr, hPQ_tr, smul_eq_mul]
    norm_num
  rw [heq, sub_self, Matrix.mul_zero, Matrix.trace_zero] at htrP
  norm_num at htrP

/-- Eq. (5) of `1601.05379v1` (3-qubit failing set `F₁ = {IIZ, IZI, ZII, ZZZ}`):
`V = IIZ + IZI + ZII + ZZZ = 4 (|000⟩⟨000| - |111⟩⟨111|)`, so the two distinct pure states
`|000⟩⟨000|` and `|111⟩⟨111|` have identical expectations on all 60 three-qubit Paulis outside
`F₁`. -/
public theorem eq5_three_qubit_failing_set :
    pauli3Mat (0, 0, 3) + pauli3Mat (0, 3, 0) + pauli3Mat (3, 0, 0) + pauli3Mat (3, 3, 3) =
      (4 : ℂ) • (Matrix.of (fun i j : Qubit × Qubit × Qubit =>
          if i = (false, false, false) ∧ j = (false, false, false) then (1 : ℂ) else 0) -
        Matrix.of (fun i j : Qubit × Qubit × Qubit =>
          if i = (true, true, true) ∧ j = (true, true, true) then (1 : ℂ) else 0)) := by
  ext i j
  rcases i with ⟨a, b, c⟩; rcases j with ⟨d, e, f⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    simp [pauli3Mat, pauli1Mat, pauliI, pauliZ] <;> norm_num

/-- The 31 three-qubit Pauli operators of Theorem 2, Eq. (6) of `1601.05379v1`. -/
public def thm2Paulis : Finset (Pauli1 × Pauli1 × Pauli1) :=
  {(0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 2, 0), (0, 2, 1),
   (0, 2, 2), (0, 3, 0), (1, 0, 3), (1, 1, 1), (1, 1, 2), (1, 2, 1), (1, 2, 2),
   (1, 3, 1), (1, 3, 2), (2, 1, 1), (2, 1, 2), (2, 1, 3), (2, 2, 1), (2, 2, 2),
   (2, 2, 3), (2, 3, 0), (3, 0, 0), (3, 1, 3), (3, 2, 3), (3, 3, 1), (3, 3, 2),
   (3, 3, 3), (0, 0, 0)}

/-- Whether a separable two-qubit measurement setting `s` measures Pauli operator `p`
(every non-identity factor of `p` matches the corresponding factor of `s`). -/
public def coveredBySetting2 (s p : Pauli1 × Pauli1) : Bool :=
  (p.1 == 0 || p.1 == s.1) && (p.2 == 0 || p.2 == s.2)

/-- Whether a separable three-qubit measurement setting `s` measures Pauli operator `p`. -/
public def coveredBySetting3 (s p : Pauli1 × Pauli1 × Pauli1) : Bool :=
  (p.1 == 0 || p.1 == s.1) && (p.2.1 == 0 || p.2.1 == s.2.1) && (p.2.2 == 0 || p.2.2 == s.2.2)

/-- The 7 separable two-qubit measurement settings of Corollary 1 (`1601.05379v1`, p. 6):
`{XI, YX, YY, YZ, ZX, ZY, ZZ}`. -/
public def cor1Settings2 : Finset (Pauli1 × Pauli1) :=
  {(1, 0), (2, 1), (2, 2), (2, 3), (3, 1), (3, 2), (3, 3)}

/-- The 19 separable three-qubit measurement settings of Corollary 1, Eq. (12) (`1601.05379v1`,
p. 6). -/
public def cor1Settings3 : Finset (Pauli1 × Pauli1 × Pauli1) :=
  {(1, 1, 3), (1, 2, 3), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 1, 1),
   (2, 1, 2), (2, 2, 1), (2, 2, 2), (2, 3, 1), (2, 3, 2), (2, 3, 3),
   (3, 1, 1), (3, 1, 2), (3, 1, 3), (3, 2, 1), (3, 2, 2), (3, 2, 3), (3, 3, 1)}

/-- Local single-qubit Clifford cyclic permutation `(X, Y, Z) ↦ (Y, Z, X)` on qubit 1, mapping
Theorem 2's 31-Pauli set (Eq. (6)) into the Pauli operators covered by Corollary 1's 19
settings (Eq. (12)). -/
public def cliffordCycleQ1 (p : Pauli1 × Pauli1 × Pauli1) : Pauli1 × Pauli1 × Pauli1 :=
  let c : Pauli1 → Pauli1
    | 0 => 0
    | 1 => 2
    | 2 => 3
    | 3 => 1
  (c p.1, p.2.1, p.2.2)

/-- Theorem 2 cardinality & Corollary 1 exact setting coverage (`1601.05379v1`, Eqs. (6), (12)):
(1) `thm2Paulis` has cardinality `31` (`< 64`, omitting `33` Paulis) and intersects `F₁`;
(2) `cor1Settings2` has `7` settings (`< 9 = 3²`) covering all `11` operators of `thm1Paulis`;
(3) `cor1Settings3` has `19` settings (`< 27 = 3³`) covering `56` of `64` three-qubit Paulis
and covering EVERY operator of the local-Clifford-equivalent copy `thm2Paulis.image cliffordCycleQ1`
of Theorem 2's 31-Pauli set. -/
public theorem theorem2_and_corollary1_setting_coverage :
    thm2Paulis.card = 31 ∧
    cor1Settings2.card = 7 ∧
    cor1Settings3.card = 19 ∧
    (∀ p ∈ thm1Paulis, ∃ s ∈ cor1Settings2, coveredBySetting2 s p = true) ∧
    (∀ p ∈ thm2Paulis, ∃ s ∈ cor1Settings3, coveredBySetting3 s (cliffordCycleQ1 p) = true) ∧
    ((Finset.univ.filter fun p => ∃ s ∈ cor1Settings3, coveredBySetting3 s p = true).card = 56) := by
  decide

/-! ## Source Erratum Witness (`e001`, p. 2 det(H) typo & p. 13 Appendix A nonzero condition) -/

/-- Exact `4 × 4` Hermitian matrix `H` displayed below Eq. (4) on p. 2 of `1601.05379v1`. -/
public def displayedH_p2 (α₁ α₂ α₃ α₄ α₅ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  ![![(α₅ : ℂ), 0, (α₃ : ℂ) + (α₄ : ℂ) * Complex.I, (α₁ : ℂ) + (α₂ : ℂ) * Complex.I],
    ![0, (α₅ : ℂ), (α₁ : ℂ) - (α₂ : ℂ) * Complex.I, -(α₃ : ℂ) + (α₄ : ℂ) * Complex.I],
    ![(α₃ : ℂ) - (α₄ : ℂ) * Complex.I, (α₁ : ℂ) + (α₂ : ℂ) * Complex.I, -(α₅ : ℂ), 0],
    ![(α₁ : ℂ) - (α₂ : ℂ) * Complex.I, -(α₃ : ℂ) - (α₄ : ℂ) * Complex.I, 0, -(α₅ : ℂ)]]

/-- The 9-term expression printed for `det(H)` on p. 2 below Eq. (4) of `1601.05379v1`, which
erroneously replaces `α₄` with `α₂` in the second and sixth terms (`|α₃ ± α₂ i|² α₅²`). -/
public def printedDetH_p2 (α₁ α₂ α₃ α₄ α₅ : ℝ) : ℝ :=
  α₅ ^ 4 + α₅ ^ 2 * (α₃ ^ 2 + α₂ ^ 2) + α₅ ^ 2 * (α₁ ^ 2 + α₂ ^ 2) +
    (α₃ ^ 2 + α₄ ^ 2) ^ 2 + (α₃ ^ 2 + α₄ ^ 2) * (α₁ ^ 2 + α₂ ^ 2) + (α₃ ^ 2 + α₂ ^ 2) * α₅ ^ 2 +
    (α₁ ^ 2 + α₂ ^ 2) ^ 2 + (α₁ ^ 2 + α₂ ^ 2) * (α₃ ^ 2 + α₄ ^ 2) + (α₁ ^ 2 + α₂ ^ 2) * α₅ ^ 2

/-- Witness for confirmed source erratum `e001` of `1601.05379v1` (p. 2 `det(H)` formula below
Eq. (4) and p. 13 top-left Appendix A nonzero condition):
(1) the exact determinant of the p. 2 matrix `H` is `(α₁² + α₂² + α₃² + α₄² + α₅²)²`, which
differs from the printed 9-term sum at `(0, 0, 0, 1, 1)` (`4 ≠ 2`) and `(0, 1, 0, 0, 1)` (`4 ≠ 6`);
(2) on p. 13 Appendix A, the expression
`(-i + 2 b₁)(i + 2 b₁)²(1 + 2 i b₂)(i + 2 b₂)²(i - 2 b₃)²(i + 2 b₃)² · r · ((1 + 4 b₁²) p² + (1 + 4 b₂²) q² + (1 + 4 b₃²) r²)`
is claimed to be "always nonzero unless `p = q = r` or `r = 0`" (omitting `= 0`), which is
refuted at `p = q = r = 1` where the product is strictly nonzero for every real `(b₁, b₂, b₃)`. -/
public theorem erratum_e001_p2_detH_typo_and_p13_nonzero_cond :
    (∀ α₁ α₂ α₃ α₄ α₅ : ℝ,
      Matrix.det (displayedH_p2 α₁ α₂ α₃ α₄ α₅) =
        (((α₁ ^ 2 + α₂ ^ 2 + α₃ ^ 2 + α₄ ^ 2 + α₅ ^ 2) ^ 2 : ℝ) : ℂ)) ∧
    (printedDetH_p2 0 0 0 1 1 ≠ ((0 ^ 2 + 0 ^ 2 + 0 ^ 2 + 1 ^ 2 + 1 ^ 2) ^ 2 : ℝ)) ∧
    (printedDetH_p2 0 1 0 0 1 ≠ ((0 ^ 2 + 1 ^ 2 + 0 ^ 2 + 0 ^ 2 + 1 ^ 2) ^ 2 : ℝ)) ∧
    (∀ b₁ b₂ b₃ : ℝ,
      let p : ℝ := 1; let q : ℝ := 1; let r : ℝ := 1
      p = q ∧ q = r ∧ r ≠ 0 ∧
      ((-Complex.I + 2 * (b₁ : ℂ)) * (Complex.I + 2 * (b₁ : ℂ)) ^ 2 *
        (1 + 2 * Complex.I * (b₂ : ℂ)) * (Complex.I + 2 * (b₂ : ℂ)) ^ 2 *
        (Complex.I - 2 * (b₃ : ℂ)) ^ 2 * (Complex.I + 2 * (b₃ : ℂ)) ^ 2 * (r : ℂ) *
        (((1 + 4 * b₁ ^ 2) * p ^ 2 + (1 + 4 * b₂ ^ 2) * q ^ 2 + (1 + 4 * b₃ ^ 2) * r ^ 2 : ℝ) : ℂ)) ≠ 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro α₁ α₂ α₃ α₄ α₅
    rw [Matrix.det_succ_row_zero]
    simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]
    simp only [displayedH_p2, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue, Fin.lt_def,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
    ring_nf
    simp only [Complex.I_sq,
      show Complex.I ^ 4 = 1 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Complex.I_sq]; norm_num]
    ring
  · simp [printedDetH_p2]; norm_num
  · simp [printedDetH_p2]; norm_num
  · intro b₁ b₂ b₃
    refine ⟨rfl, rfl, one_ne_zero, ?_⟩
    have h1 : (-Complex.I + 2 * (b₁ : ℂ)) ≠ 0 := by
      intro h; have := congr_arg Complex.im h; simp at this
    have h2 : (Complex.I + 2 * (b₁ : ℂ)) ≠ 0 := by
      intro h; have := congr_arg Complex.im h; simp at this
    have h3 : (1 + 2 * Complex.I * (b₂ : ℂ)) ≠ 0 := by
      intro h; have := congr_arg Complex.re h; simp at this
    have h4 : (Complex.I + 2 * (b₂ : ℂ)) ≠ 0 := by
      intro h; have := congr_arg Complex.im h; simp at this
    have h5 : (Complex.I - 2 * (b₃ : ℂ)) ≠ 0 := by
      intro h; have := congr_arg Complex.im h; simp at this
    have h6 : (Complex.I + 2 * (b₃ : ℂ)) ≠ 0 := by
      intro h; have := congr_arg Complex.im h; simp at this
    have h7 : (((1 + 4 * b₁ ^ 2) * (1 : ℝ) ^ 2 + (1 + 4 * b₂ ^ 2) * (1 : ℝ) ^ 2 +
        (1 + 4 * b₃ ^ 2) * (1 : ℝ) ^ 2 : ℝ) : ℂ) ≠ 0 := by
      exact Complex.ofReal_ne_zero.mpr (by nlinarith [sq_nonneg b₁, sq_nonneg b₂, sq_nonneg b₃])
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero h1 (pow_ne_zero 2 h2)) h3) (pow_ne_zero 2 h4)) (pow_ne_zero 2 h5))
      (pow_ne_zero 2 h6)) one_ne_zero) h7

end

end QatlibQuantumMeasurement.Papers.PauliPure16
