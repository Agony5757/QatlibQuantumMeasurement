module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.AuxHilbert19

open scoped Matrix ComplexOrder

variable {d D : ℕ}
variable {ι : Type*} [Fintype ι]

/-- A data-only carrier for a finite positive operator-valued measure (POVM)
on the Hilbert space `ℂ^d`, indexed by the outcome type `ι`. -/
public structure POVM (d : ℕ) (ι : Type*) where
  elem : ι → Matrix (Fin d) (Fin d) ℂ

/-- The POVM axioms: every element is positive semidefinite and the elements
sum to the identity, i.e. `∑ i, E_i = 1` (measurement setup described after Eq. (1)). -/
public def POVM.IsPOVM (E : POVM d ι) : Prop :=
  (∀ i, (E.elem i).PosSemidef) ∧ (∑ i, E.elem i) = 1

/-- The Born rule `p_i = tr(rho E_i)` (text following Eq. (1)). -/
public def bornProb (E : ι → Matrix (Fin d) (Fin d) ℂ)
    (rho : Matrix (Fin d) (Fin d) ℂ) (i : ι) : ℂ :=
  (rho * E i).trace

/-- Informational completeness of a POVM: the Born probabilities determine the
state uniquely (definition following Eq. (1)). -/
public def InfoComplete (E : ι → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∀ rho sigma : Matrix (Fin d) (Fin d) ℂ,
    (∀ i, bornProb E rho i = bornProb E sigma i) → rho = sigma

/-- A dual frame for `E`: a linear reconstruction rule for the linear inversion
of Eq. (5). -/
public def DualFrame (E F : ι → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∀ A : Matrix (Fin d) (Fin d) ℂ, ∑ i, (A * E i).trace • F i = A

/-- The operator-space frame operator `A ↦ ∑ i tr(A E_i) E_i`. -/
public def frameOp (E : ι → Matrix (Fin d) (Fin d) ℂ)
    (A : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  ∑ i, (A * E i).trace • E i

/-- A tight operator frame with tightness constant `c`, the discrete form of the
orthogonality relation Eq. (4). -/
public def TightFrame (E : ι → Matrix (Fin d) (Fin d) ℂ) (c : ℂ) : Prop :=
  ∀ A, frameOp E A = c • A

/-- Born-rule normalization: for a POVM the outcome probabilities sum to `tr rho`
(Born rule following Eq. (1)). -/
public theorem total_bornProb (E : ι → Matrix (Fin d) (Fin d) ℂ)
    (hE : ∑ i, E i = 1) (rho : Matrix (Fin d) (Fin d) ℂ) :
    ∑ i, bornProb E rho i = rho.trace := by
  calc
    ∑ i, bornProb E rho i = ∑ i, (rho * E i).trace := by simp only [bornProb]
    _ = (∑ i, rho * E i).trace := by rw [← Matrix.trace_sum]
    _ = (rho * ∑ i, E i).trace := by rw [← Finset.mul_sum]
    _ = (rho * 1).trace := by rw [hE]
    _ = rho.trace := by rw [Matrix.mul_one]

/-- For a normalized state (`tr rho = 1`), the Born probabilities of a POVM sum
to one (Born rule following Eq. (1)). -/
public theorem total_bornProb_eq_one (E : ι → Matrix (Fin d) (Fin d) ℂ)
    (hE : ∑ i, E i = 1) (rho : Matrix (Fin d) (Fin d) ℂ) (hrho : rho.trace = 1) :
    ∑ i, bornProb E rho i = 1 := by
  rw [total_bornProb E hE rho, hrho]

/-- The traces of the POVM elements sum to the dimension `d`, the trace
normalization used in the `d^2` counting argument following Eq. (1). -/
public theorem povm_trace_sum (E : ι → Matrix (Fin d) (Fin d) ℂ)
    (hE : ∑ i, E i = 1) : ∑ i, (E i).trace = (d : ℂ) := by
  calc
    ∑ i, (E i).trace = (∑ i, E i).trace := by rw [← Matrix.trace_sum]
    _ = (1 : Matrix (Fin d) (Fin d) ℂ).trace := by rw [hE]
    _ = (d : ℂ) := by
          rw [Matrix.trace_one]
          simp

omit [Fintype ι] in
/-- Informational completeness gives uniqueness of the state reconstructed from
the Born statistics (definition following Eq. (1)). -/
public theorem eq_of_bornProb_eq (E : ι → Matrix (Fin d) (Fin d) ℂ)
    (hE : InfoComplete E) (rho sigma : Matrix (Fin d) (Fin d) ℂ)
    (h : ∀ i, bornProb E rho i = bornProb E sigma i) : rho = sigma :=
  hE rho sigma h

/-- Linear inversion: a dual frame reconstructs the state from the Born
probabilities, the discrete form of Eq. (5). -/
public theorem linear_inversion (E F : ι → Matrix (Fin d) (Fin d) ℂ)
    (hF : DualFrame E F) (rho : Matrix (Fin d) (Fin d) ℂ) :
    ∑ i, bornProb E rho i • F i = rho := by
  simpa only [bornProb] using hF rho

/-- A dual frame makes the measurement informationally complete, the converse
direction of the reconstruction formula Eq. (5). -/
public theorem infoComplete_of_dualFrame (E F : ι → Matrix (Fin d) (Fin d) ℂ)
    (hF : DualFrame E F) : InfoComplete E := by
  intro rho sigma h
  calc
    rho = ∑ i, bornProb E rho i • F i := (linear_inversion E F hF rho).symm
    _ = ∑ i, bornProb E sigma i • F i := by
          apply Finset.sum_congr rfl
          intro i _
          rw [h i]
    _ = sigma := linear_inversion E F hF sigma

/-- The frame identity behind the orthogonality relation Eq. (4): a tight frame
satisfies `∑ i tr(A E_i) E_i = c A` for every operator `A`. -/
public theorem frame_identity (E : ι → Matrix (Fin d) (Fin d) ℂ) (c : ℂ)
    (h : TightFrame E c) (A : Matrix (Fin d) (Fin d) ℂ) :
    ∑ i, (A * E i).trace • E i = c • A := by
  simpa only [frameOp] using h A

/-- The canonical dual frame of a tight frame with nonzero constant `c` is
`c⁻¹ E_i`, the discrete analogue of the orthogonality relation Eq. (4). -/
public theorem tightFrame_dual (E : ι → Matrix (Fin d) (Fin d) ℂ) (c : ℂ) (hc : c ≠ 0)
    (h : TightFrame E c) : DualFrame E (fun i => c⁻¹ • E i) := by
  intro A
  have hA : ∑ i, (A * E i).trace • E i = c • A := by
    simpa only [frameOp] using h A
  calc
    ∑ i, (A * E i).trace • (c⁻¹ • E i)
        = ∑ i, c⁻¹ • ((A * E i).trace • E i) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [smul_comm]
    _ = c⁻¹ • ∑ i, (A * E i).trace • E i := by rw [Finset.smul_sum]
    _ = c⁻¹ • (c • A) := by rw [hA]
    _ = A := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- Tight-frame reconstruction: `rho = c⁻¹ ∑ i p_i E_i`, the discrete analogue of
the inversion formula Eq. (5). -/
public theorem reconstruction_tight (E : ι → Matrix (Fin d) (Fin d) ℂ) (c : ℂ) (hc : c ≠ 0)
    (h : TightFrame E c) (rho : Matrix (Fin d) (Fin d) ℂ) :
    ∑ i, bornProb E rho i • (c⁻¹ • E i) = rho :=
  linear_inversion E (fun i => c⁻¹ • E i) (tightFrame_dual E c hc h) rho

/-- A tight frame with nonzero constant is informationally complete, combining
Eq. (4) with the inversion formula Eq. (5). -/
public theorem infoComplete_of_tightFrame (E : ι → Matrix (Fin d) (Fin d) ℂ) (c : ℂ)
    (hc : c ≠ 0) (h : TightFrame E c) : InfoComplete E :=
  infoComplete_of_dualFrame E (fun i => c⁻¹ • E i) (tightFrame_dual E c hc h)

/-- An isometric embedding `V : ℂ^d → ℂ^D`, the dilation data in the Naimark /
Stinespring construction of the auxiliary Hilbert space `H_D`. -/
public def IsIsometry (V : Matrix (Fin D) (Fin d) ℂ) : Prop :=
  Vᴴ * V = 1

/-- Naimark compression `E_i = Vᴴ P_i V` of a projective element `P_i` on `H_D`
to the physical space `H_d`. -/
public def naimarkElem (V : Matrix (Fin D) (Fin d) ℂ)
    (P : ι → Matrix (Fin D) (Fin D) ℂ) (i : ι) : Matrix (Fin d) (Fin d) ℂ :=
  Vᴴ * P i * V

/-- Naimark dilation: compressing a resolution of the identity gives `Vᴴ V`
(compression of the projective measurement used in Eq. (2)). -/
public theorem naimark_sum (V : Matrix (Fin D) (Fin d) ℂ)
    (P : ι → Matrix (Fin D) (Fin D) ℂ) (hP : ∑ i, P i = 1) :
    ∑ i, naimarkElem V P i = Vᴴ * V := by
  calc
    ∑ i, naimarkElem V P i = ∑ i, (Vᴴ * P i) * V := by simp only [naimarkElem]
    _ = (∑ i, Vᴴ * P i) * V := by rw [Matrix.sum_mul]
    _ = (Vᴴ * ∑ i, P i) * V := by rw [Matrix.mul_sum]
    _ = (Vᴴ * (1 : Matrix (Fin D) (Fin D) ℂ)) * V := by rw [hP]
    _ = Vᴴ * V := by rw [Matrix.mul_one]

/-- Under the isometry `Vᴴ V = 1`, the compressed projective family sums to the
identity, so it is a POVM on `H_d` (Eq. (2) and the discussion of `I_d`). -/
public theorem naimark_povm_sum (V : Matrix (Fin D) (Fin d) ℂ)
    (P : ι → Matrix (Fin D) (Fin D) ℂ) (hP : ∑ i, P i = 1)
    (hV : IsIsometry V) : ∑ i, naimarkElem V P i = 1 := by
  rw [naimark_sum V P hP]
  simpa only [IsIsometry] using hV

omit [Fintype ι] in
/-- Naimark compatibility of the Born rule: the dilated Born probability on
`H_D` equals the compressed Born probability on `H_d` (Eq. (2)). -/
public theorem naimark_born (V : Matrix (Fin D) (Fin d) ℂ)
    (P : ι → Matrix (Fin D) (Fin D) ℂ) (rho : Matrix (Fin d) (Fin d) ℂ) (i : ι) :
    ((V * rho * Vᴴ) * P i).trace = bornProb (naimarkElem V P) rho i := by
  have hmat : ((V * rho) * Vᴴ) * P i = V * (rho * (Vᴴ * P i)) := by
    calc
      ((V * rho) * Vᴴ) * P i = (V * rho) * (Vᴴ * P i) := Matrix.mul_assoc _ _ _
      _ = V * (rho * (Vᴴ * P i)) := Matrix.mul_assoc _ _ _
  have htrace : (V * (rho * (Vᴴ * P i))).trace = ((rho * (Vᴴ * P i)) * V).trace :=
    Matrix.trace_mul_comm _ _
  have hmat2 : (rho * (Vᴴ * P i)) * V = rho * ((Vᴴ * P i) * V) :=
    Matrix.mul_assoc _ _ _
  simp only [bornProb, naimarkElem]
  rw [hmat, htrace, hmat2]

omit [Fintype ι] in
/-- Compression of a positive semidefinite projective element is positive
semidefinite, so the Naimark family consists of POVM elements (Eq. (2)). -/
public theorem naimark_posSemidef (V : Matrix (Fin D) (Fin d) ℂ)
    (P : ι → Matrix (Fin D) (Fin D) ℂ) (hP : ∀ i, (P i).PosSemidef) :
    ∀ i, (naimarkElem V P i).PosSemidef := by
  intro i
  exact (hP i).conjTranspose_mul_mul_same V

/-- The Naimark-compressed projective measurement is a POVM on the physical
space `H_d` (the construction following Eq. (1) and used in Eq. (2)). -/
public theorem naimark_isPOVM (V : Matrix (Fin D) (Fin d) ℂ)
    (P : ι → Matrix (Fin D) (Fin D) ℂ) (hPsum : ∑ i, P i = 1)
    (hPpos : ∀ i, (P i).PosSemidef) (hV : IsIsometry V) :
    ({ elem := naimarkElem V P } : POVM d ι).IsPOVM :=
  ⟨naimark_posSemidef V P hPpos, naimark_povm_sum V P hPsum hV⟩

/-- The Stinespring isometry is trace preserving: `tr(V rho Vᴴ) = tr rho`, so
normalized states on `H_d` map to normalized states on `H_D` (Eq. (2)). -/
public theorem stinespring_trace (V : Matrix (Fin D) (Fin d) ℂ)
    (hV : IsIsometry V) (rho : Matrix (Fin d) (Fin d) ℂ) :
    (V * rho * Vᴴ).trace = rho.trace := by
  have hV' : Vᴴ * V = 1 := by simpa only [IsIsometry] using hV
  have hmat : (V * rho) * Vᴴ = V * (rho * Vᴴ) := Matrix.mul_assoc _ _ _
  have htrace : (V * (rho * Vᴴ)).trace = ((rho * Vᴴ) * V).trace :=
    Matrix.trace_mul_comm _ _
  have hmat2 : (rho * Vᴴ) * V = rho * (Vᴴ * V) := Matrix.mul_assoc _ _ _
  rw [hmat, htrace, hmat2, hV', Matrix.mul_one]

/-- For a POVM, the total Born probability is the trace of the state, the
normalization of the Born rule following Eq. (1). -/
public theorem povm_total_bornProb (E : POVM d ι) (hE : E.IsPOVM)
    (rho : Matrix (Fin d) (Fin d) ℂ) :
    ∑ i, bornProb E.elem rho i = rho.trace := by
  have hsum : ∑ i, E.elem i = 1 := by
    have h := hE
    simp only [POVM.IsPOVM] at h
    exact h.2
  exact total_bornProb E.elem hsum rho

end QatlibQuantumMeasurement.Papers.AuxHilbert19
