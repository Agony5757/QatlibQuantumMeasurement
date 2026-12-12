module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-! # Field-based three-qubit generator in Fig. 1, arXiv:1412.4358v1 -/

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.MubRing14

open scoped Matrix

/-- The computational register, with the top wire as the most significant bit. -/
abbrev Register := Fin 8

/-- One of the three circuit wires, from top to bottom. -/
abbrev Wire := Fin 3

/-- The bit of the computational-basis label on the indicated wire. -/
def bitAt (w : Wire) (x : Register) : Bool := x.val.testBit (2 - w.val)

/-- The exact Gaussian integer `i`. -/
def gaussianI : GaussianInt := ⟨0, 1⟩

/-- The phase of a one-wire Hadamard entry, before the common factor `1/√2`. -/
def hadamardSign (w : Wire) (x y : Register) : GaussianInt :=
  if bitAt w x && bitAt w y then -1 else 1

/-- A Hadamard on one wire, before multiplying by `1/√2`. -/
def unscaledHadamard (w : Wire) : Matrix Register Register GaussianInt := fun x y =>
  if (List.finRange 3).all (fun v => v == w || bitAt v x == bitAt v y) then
    hadamardSign w x y else 0

/-- The product of the three unscaled one-qubit Hadamard kernels. -/
def walsh : Matrix Register Register GaussianInt := fun x y =>
  hadamardSign 2 x y * hadamardSign 1 x y * hadamardSign 0 x y

/-- The phase gate `diag(1,i)` on one wire. -/
def phaseValue (w : Wire) (x : Register) : GaussianInt := if bitAt w x then gaussianI else 1

/-- The controlled-Z phase on the simultaneous one bits. -/
def controlledValue (u v : Wire) (x : Register) : GaussianInt :=
  if bitAt u x && bitAt v x then -1 else 1

/-- Four commuting diagonal gates in the left panel of Fig. 1. -/
def phaseLayerValue (x : Register) : GaussianInt :=
  phaseValue 1 x * phaseValue 0 x * controlledValue 0 1 x * controlledValue 0 2 x

/-- The Fig. 1 field-based generator before the common Hadamard normalization. -/
def rawGenerator : Matrix Register Register GaussianInt := fun x y => phaseLayerValue x * walsh x y

/-- Entrywise embedding of a Gaussian-integer matrix in the complex amplitudes. -/
def complexify (M : Matrix Register Register GaussianInt) : Matrix Register Register ℂ :=
  M.map GaussianInt.toComplex

/-- The one-wire Hadamard normalization as a complex amplitude. -/
noncomputable def scale : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

/-- The unitary generator of the nine field-based bases in Fig. 1. -/
noncomputable def generator : Matrix Register Register ℂ := scale ^ 3 • complexify rawGenerator

/-- The gate families in the field-based panel of Fig. 1. -/
inductive Gate where
  | hadamard (w : Wire)
  | phase (w : Wire)
  | controlledZ (u v : Wire)
  deriving DecidableEq

/-- The left circuit of Fig. 1, in execution order. -/
def fieldCircuit : List Gate :=
  [.hadamard 0, .hadamard 1, .hadamard 2, .controlledZ 0 2, .controlledZ 0 1, .phase 0, .phase 1]

/-- Evaluation of one gate on the computational register. -/
noncomputable def gateMatrix : Gate → Matrix Register Register ℂ
  | .hadamard w => scale • complexify (unscaledHadamard w)
  | .phase w => complexify (Matrix.diagonal (phaseValue w))
  | .controlledZ u v => complexify (Matrix.diagonal (controlledValue u v))

/-- A circuit list is read from left to right. -/
noncomputable def evaluate (gates : List Gate) : Matrix Register Register ℂ :=
  gates.foldl (fun U g => gateMatrix g * U) 1

private theorem raw_hadamards : unscaledHadamard 2 * unscaledHadamard 1 * unscaledHadamard 0 = walsh := by
  decide +kernel

private theorem raw_factorization : rawGenerator =
    Matrix.diagonal (phaseValue 1) * Matrix.diagonal (phaseValue 0) *
    Matrix.diagonal (controlledValue 0 1) * Matrix.diagonal (controlledValue 0 2) * walsh := by
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  apply Matrix.ext
  intro x y
  rw [Matrix.diagonal_mul]
  rfl

/-- The stated gate product, with standard Hadamard normalization, implements the generator. -/
theorem evaluate_fieldCircuit : evaluate fieldCircuit = generator := by
  rw [generator, raw_factorization, ← raw_hadamards]
  simp only [evaluate, fieldCircuit, List.foldl_cons, List.foldl_nil, gateMatrix, mul_one,
    complexify, Matrix.map_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_succ,
    pow_zero, one_mul, Matrix.mul_assoc]

/-- The three-qubit field-based generator uses three Hadamards, two controlled-Z gates and
two one-wire phase gates. -/
theorem fieldCircuit_gate_counts :
    (fieldCircuit.countP fun g => match g with | .hadamard _ => true | _ => false) = 3 ∧
    (fieldCircuit.countP fun g => match g with | .controlledZ _ _ => true | _ => false) = 2 ∧
    (fieldCircuit.countP fun g => match g with | .phase _ => true | _ => false) = 2 := by
  decide

end QatlibQuantumMeasurement.Papers.MubRing14
