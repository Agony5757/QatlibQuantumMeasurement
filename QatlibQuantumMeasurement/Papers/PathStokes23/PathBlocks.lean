module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# One-point and two-point Stokes inversion

[PathStokes23], arXiv:2308.12813v1, Eqs. (2), (3), (6) and (7).
Indices are (polarization,path), with false for H or 0 and true for V or 1.
Thus the order H0,H1,V0,V1 is the one printed in the paper.
-/

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.PathStokes23

open scoped ComplexConjugate
noncomputable section

/-- Four Stokes coordinates, real for a path marginal and complex for a path pair. -/
structure Stokes (R : Type) where
  s0 : R
  s1 : R
  s2 : R
  s3 : R

/-- The two sets of real one-point parameters and four complex correlations. -/
structure Data where
  one : Bool → Stokes ℝ
  two : Stokes ℂ

/-- A polarization block with fixed row and column paths. -/
abbrev Block := Bool → Bool → ℂ

/-- Joint matrix, with polarization before path in each basis index. -/
abbrev State := Matrix (Bool × Bool) (Bool × Bool) ℂ

/-- Restrict the row and column to the chosen path pair. -/
def block (ρ : State) (p q : Bool) : Block := fun i j => ρ (i,p) (j,q)

/-- The Stokes map in Eqs. (2), (3) and (6), including the factor i in S₃. -/
def coordinates (B : Block) : Stokes ℂ :=
  ⟨B false false + B true true, B false false - B true true,
   B false true + B true false, Complex.I * (B false true - B true false)⟩

/-- Entrywise recovery of the block in Eq. (7). -/
def unpack (s : Stokes ℂ) : Block
  | false, false => (s.s0 + s.s1) / 2
  | false, true => (s.s2 - Complex.I * s.s3) / 2
  | true, false => (s.s2 + Complex.I * s.s3) / 2
  | true, true => (s.s0 - s.s1) / 2

/-- The complex Stokes transform is injective on arbitrary blocks. -/
theorem unpack_coordinates (B : Block) : unpack (coordinates B) = B := by
  funext i j
  cases i <;> cases j <;> simp [unpack, coordinates, ← mul_assoc, Complex.I_mul_I] <;> ring

/-- Real-valued Stokes data on a single path. -/
def realPart (s : Stokes ℂ) : Stokes ℝ := ⟨s.s0.re, s.s1.re, s.s2.re, s.s3.re⟩

/-- Regard four single-path readings as complex numbers for block inversion. -/
def embed (s : Stokes ℝ) : Stokes ℂ := ⟨s.s0, s.s1, s.s2, s.s3⟩

/-- A diagonal path block of a Hermitian state has four real coordinates,
so taking the one-point readings loses no imaginary information. -/
theorem one_point_real (ρ : State) (h : ∀ i j, ρ j i = conj (ρ i j)) (p : Bool) :
    embed (realPart (coordinates (block ρ p p))) = coordinates (block ρ p p) := by
  have hd (i : Bool) : (ρ (i,p) (i,p)).im = 0 := by
    have hi := congrArg Complex.im (h (i,p) (i,p))
    rw [Complex.conj_im] at hi
    linarith
  unfold embed realPart coordinates block
  rw [h (false,p) (true,p)]
  congr 1 <;> apply Complex.ext <;> simp [hd]

/-- Read the one-point blocks at both paths and the ordered pair (1,0).
In printed matrix coordinates S₂ uses ρ₂₃ and ρ₄₁. -/
def read (ρ : State) : Data :=
  ⟨fun p => realPart (coordinates (block ρ p p)), coordinates (block ρ true false)⟩

/-- Assemble the joint matrix using the Hermitian adjoint for the unmeasured
opposite path block, retaining the order of the two polarization indices. -/
def recover (d : Data) : State := Matrix.of fun i j =>
  match i.2, j.2 with
  | false, false => unpack (embed (d.one false)) i.1 j.1
  | true, true => unpack (embed (d.one true)) i.1 j.1
  | true, false => unpack d.two i.1 j.1
  | false, true => conj (unpack d.two j.1 i.1)

/-- Eq. (7) reconstructs all sixteen entries from two real Stokes quadruples
and one complex quadruple on the full Hermitian domain. -/
theorem reconstruct (ρ : State) (h : ∀ i j, ρ j i = conj (ρ i j)) :
    recover (read ρ) = ρ := by
  ext ⟨i,p⟩ ⟨j,q⟩
  cases p <;> cases q <;>
    simp only [recover, read, Matrix.of_apply, one_point_real ρ h, unpack_coordinates, block]
  exact (h (j,true) (i,false)).symm

/-- Indistinguishable one- and two-point Stokes records identify a
Hermitian input uniquely. -/
theorem read_injective (ρ σ : State) (hρ : ∀ i j, ρ j i = conj (ρ i j))
    (hσ : ∀ i j, σ j i = conj (σ i j)) (he : read ρ = read σ) : ρ = σ := by
  rw [← reconstruct ρ hρ, ← reconstruct σ hσ, he]

/-- The two one-point intensities sum to the real part of the joint trace. -/
theorem trace_sum (ρ : State) :
    ((read ρ).one false).s0 + ((read ρ).one true).s0 = ρ.trace.re := by
  simp [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, read, realPart, coordinates, block]
  ring

/-- The intensity constraint removes one real parameter on trace-one states. -/
theorem normalized (ρ : State) (h : ρ.trace = 1) :
    ((read ρ).one true).s0 = 1 - ((read ρ).one false).s0 := by
  have ht := trace_sum ρ
  rw [h, Complex.one_re] at ht
  linarith

end
end QatlibQuantumMeasurement.Papers.PathStokes23
