module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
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
