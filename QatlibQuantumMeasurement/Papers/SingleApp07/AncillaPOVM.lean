module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Ancilla-Assisted Single-Apparatus Quantum State Tomography

Algebraic formalization of the ancilla-assisted single-apparatus POVM dilation and
qubit Bloch-vector inversion underlying

  B. Mehmani, A. E. Allahverdyan, and Th. M. Nieuwenhuizen,
  *Quantum state tomography using a single apparatus*,
  arXiv:0708.1918v1, Sections 1 and 3 (Eqs. 3.1, 3.5).

A system state `ρ` on `ℂ^d` is coupled to a known assistant state `σ` on `ℂ^a` via a
joint unitary `U` on `ℂ^d ⊗ ℂ^a` (`ρ(t) = U (ρ ⊗ σ) U†`, Eq. 3.5) and measured in a single
joint orthonormal basis `{|v_k⟩}` of commuting observables.  We prove:

* Rank-one factorization `E_v = |w_v⟩⟨w_v|` and positive semidefiniteness for pure
  assistant states `σ = |α⟩⟨α|` (Eq. 3.5);
* Hermiticity of `E_v` for every Hermitian assistant state `σ` (commuting with `I_d`);
* POVM completeness `∑_k E_k = I_d` whenever `{|v_k⟩}` is complete, `U` is unitary, and
  `Tr σ = 1`;
* Exact Born equivalence `Tr_S(E_v ρ) = ⟨v | U (ρ ⊗ σ) U† | v⟩`;
* Exact qubit Bloch representation Eq. (3.1) and unique recovery of the qubit density
  matrix from three linearly independent commuting-observable expectations.
-/

namespace QatlibQuantumMeasurement.Papers.SingleApp07

open Matrix
open scoped ComplexOrder

/-! ## Tensor product, partial trace, and induced single-apparatus POVM -/

/-- Kronecker product `(A ⊗ B)((i, r), (j, s)) = A i j * B r s` on `ℂ^d ⊗ ℂ^a` (Eq. 3.5). -/
public def tensorMat {d a : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (B : Matrix (Fin a) (Fin a) ℂ) :
    Matrix (Fin d × Fin a) (Fin d × Fin a) ℂ :=
  fun x y => A x.1 y.1 * B x.2 y.2

/-- Partial trace over the assistant `ℂ^a`: `(Tr_A M)_{ij} = ∑_r M((i, r), (j, r))`. -/
public def partialTraceA {d a : ℕ} (M : Matrix (Fin d × Fin a) (Fin d × Fin a) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  fun i j => ∑ r : Fin a, M (i, r) (j, r)

/-- Rank-one operator `|v⟩⟨v|` on a finite index type `ι`. -/
public def ketBra {ι : Type*} (v : ι → ℂ) : Matrix ι ι ℂ :=
  fun x y => v x * star (v y)

/-- Evolved joint state `U (ρ ⊗ σ) U†` of system plus assistant (Sec. 3, Eq. 3.5). -/
public def evolvedJoint {d a : ℕ} (U : Matrix (Fin d × Fin a) (Fin d × Fin a) ℂ)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (σ : Matrix (Fin a) (Fin a) ℂ) :
    Matrix (Fin d × Fin a) (Fin d × Fin a) ℂ :=
  U * tensorMat ρ σ * Uᴴ

/-- Induced system POVM effect `E_v = Tr_A((I ⊗ σ) U† |v⟩⟨v| U)` corresponding to a single
joint basis outcome `|v⟩` in the ancilla-assisted measurement protocol of Secs. 1 & 3. -/
public def inducedEffect {d a : ℕ} (U : Matrix (Fin d × Fin a) (Fin d × Fin a) ℂ)
    (σ : Matrix (Fin a) (Fin a) ℂ) (v : Fin d × Fin a → ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  partialTraceA (tensorMat (1 : Matrix (Fin d) (Fin d) ℂ) σ * (Uᴴ * ketBra v * U))

/-- Effective system Kraus vector `w_i = ⟨i, α | U† |v⟩ = ∑_s star (α s) * ∑_x star (U x (i, s)) * v x`,
whose outer product `|w⟩⟨w|` gives `E_v` when the assistant starts in `σ = |α⟩⟨α|` (Eq. 3.5). -/
public def pureEffectVec {d a : ℕ} (U : Matrix (Fin d × Fin a) (Fin d × Fin a) ℂ)
    (α : Fin a → ℂ) (v : Fin d × Fin a → ℂ) (i : Fin d) : ℂ :=
  ∑ s : Fin a, star (α s) * ∑ x : Fin d × Fin a, star (U x (i, s)) * v x

/-- Matrix-element formula for the induced system effect:
`(E_v)_{ij} = ∑_{r, s} σ_{rs} (U† |v⟩⟨v| U)_{(i, s), (j, r)}`. -/
public theorem inducedEffect_apply {d a : ℕ}
    (U : Matrix (Fin d × Fin a) (Fin d × Fin a) ℂ)
    (σ : Matrix (Fin a) (Fin a) ℂ) (v : Fin d × Fin a → ℂ) (i j : Fin d) :
    inducedEffect U σ v i j =
      ∑ r : Fin a, ∑ s : Fin a,
        σ r s * ((Uᴴ * ketBra v * U) (i, s) (j, r)) := by
  simp only [inducedEffect, partialTraceA, tensorMat, Matrix.mul_apply, Matrix.one_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun s _ => ?_
    simp only [↓reduceIte, one_mul]
  · intro i' _ hi'
    refine Finset.sum_eq_zero fun s _ => ?_
    simp [Ne.symm hi']
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Any rank-one outer product `|w⟩⟨w|` is positive semidefinite. -/
public theorem ketBra_posSemidef {ι : Type*} [Fintype ι] (w : ι → ℂ) :
    (ketBra w).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩
  · ext x y
    simp [ketBra, Matrix.conjTranspose_apply, mul_comm]
  · intro u
    have hEq : star u ⬝ᵥ (ketBra w).mulVec u =
        star (∑ y : ι, star (w y) * u y) * (∑ y : ι, star (w y) * u y) := by
      simp only [dotProduct, Pi.star_apply, Matrix.mulVec, ketBra, star_sum, star_mul, star_star,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      ring
    rw [hEq]
    exact star_mul_self_nonneg _

/-- For a pure assistant state `σ = |α⟩⟨α|` (Eq. 3.5 of `0708.1918v1`), the induced system
POVM element `E_v` equals the rank-one operator `|w⟩⟨w|` with `w = pureEffectVec U α v`. -/
public theorem inducedEffect_pure_eq_ketBra {d a : ℕ}
    (U : Matrix (Fin d × Fin a) (Fin d × Fin a) ℂ) (α : Fin a → ℂ) (v : Fin d × Fin a → ℂ) :
    inducedEffect U (ketBra α) v = ketBra (pureEffectVec U α v) := by
  ext i j
  rw [inducedEffect_apply]
  let f : Fin d → Fin a → ℂ := fun k s => ∑ x : Fin d × Fin a, star (U x (k, s)) * v x
  have hM : ∀ r s : Fin a, (Uᴴ * ketBra v * U) (i, s) (j, r) = f i s * star (f j r) := by
    intro r s
    simp only [f, Matrix.mul_apply, Matrix.conjTranspose_apply, ketBra, star_sum, star_mul,
      star_star, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
    ring
  calc ∑ r : Fin a, ∑ s : Fin a, ketBra α r s * (Uᴴ * ketBra v * U) (i, s) (j, r)
      = ∑ r : Fin a, ∑ s : Fin a, (α r * star (α s)) * (f i s * star (f j r)) := by
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
        rw [hM r s, ketBra]
    _ = ∑ s : Fin a, ∑ r : Fin a, (star (α s) * f i s) * (α r * star (f j r)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => by ring
    _ = (∑ s : Fin a, star (α s) * f i s) * (∑ r : Fin a, α r * star (f j r)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => by rw [← Finset.mul_sum]
    _ = ketBra (pureEffectVec U α v) i j := by
        simp only [ketBra, pureEffectVec, f, star_sum, star_mul, star_star]
        congr 1
        refine Finset.sum_congr rfl fun r _ => by ring

/-- Positivity of the induced single-apparatus POVM elements for any pure assistant state
`σ = |α⟩⟨α|` (Eq. 3.5 of `0708.1918v1`): `E_v ≥ 0`. -/
public theorem inducedEffect_pure_posSemidef {d a : ℕ}
    (U : Matrix (Fin d × Fin a) (Fin d × Fin a) ℂ) (α : Fin a → ℂ) (v : Fin d × Fin a → ℂ) :
    (inducedEffect U (ketBra α) v).PosSemidef := by
  rw [inducedEffect_pure_eq_ketBra]
  exact ketBra_posSemidef _

/-- Hermiticity of the induced system POVM effect for any Hermitian assistant state `σ† = σ`
(Secs. 1 & 3 of `0708.1918v1`). -/
public theorem inducedEffect_hermitian {d a : ℕ}
    (U : Matrix (Fin d × Fin a) (Fin d × Fin a) ℂ)
    {σ : Matrix (Fin a) (Fin a) ℂ} (hσ : σᴴ = σ) (v : Fin d × Fin a → ℂ) :
    (inducedEffect U σ v)ᴴ = inducedEffect U σ v := by
  ext i j
  rw [Matrix.conjTranspose_apply, inducedEffect_apply, inducedEffect_apply]
  have hM : (Uᴴ * ketBra v * U)ᴴ = Uᴴ * ketBra v * U := by
    have hv : (ketBra v)ᴴ = ketBra v := by
      ext x y; simp [ketBra, Matrix.conjTranspose_apply, mul_comm]
    simp [Matrix.conjTranspose_mul, hv, Matrix.mul_assoc]
  simp only [star_sum, star_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  have hσrs : star (σ s r) = σ r s := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hσ r) s
  have hMrs : star ((Uᴴ * ketBra v * U) (j, r) (i, s)) = (Uᴴ * ketBra v * U) (i, s) (j, r) := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hM (i, s)) (j, r)
  rw [hσrs, hMrs, mul_comm]

/-- Completeness of the induced single-apparatus POVM (Secs. 1 & 3 of `0708.1918v1`):
if the joint measurement basis is complete (`∑_k |v_k⟩⟨v_k| = I`), `U` is unitary
(`U† U = I`), and the assistant state has unit trace (`Tr σ = 1`), then `∑_k E_k = I_d`. -/
public theorem inducedEffect_sum_one {d a : ℕ} {κ : Type*} [Fintype κ]
    (U : Matrix (Fin d × Fin a) (Fin d × Fin a) ℂ) (hU : Uᴴ * U = 1)
    (σ : Matrix (Fin a) (Fin a) ℂ) (hσ : σ.trace = 1)
    (v : κ → Fin d × Fin a → ℂ) (hv : ∑ k : κ, ketBra (v k) = 1) :
    ∑ k : κ, inducedEffect U σ (v k) = 1 := by
  ext i j
  simp only [Matrix.sum_apply, inducedEffect_apply, Matrix.one_apply]
  have hsumK : ∀ r s : Fin a,
      (∑ k : κ, (Uᴴ * ketBra (v k) * U) (i, s) (j, r)) =
        (if (i, s) = (j, r) then (1 : ℂ) else 0) := by
    intro r s
    have hM : ∑ k : κ, (Uᴴ * ketBra (v k) * U) = 1 := by
      calc ∑ k : κ, (Uᴴ * ketBra (v k) * U)
          = Uᴴ * (∑ k : κ, ketBra (v k)) * U := by
            rw [Matrix.mul_sum, Matrix.sum_mul]
        _ = Uᴴ * 1 * U := by rw [hv]
        _ = 1 := by rw [Matrix.mul_one, hU]
    have h := congrFun (congrFun hM (i, s)) (j, r)
    simpa [Matrix.sum_apply, Matrix.one_apply] using h
  calc ∑ k : κ, ∑ r : Fin a, ∑ s : Fin a, σ r s * (Uᴴ * ketBra (v k) * U) (i, s) (j, r)
      = ∑ r : Fin a, ∑ s : Fin a,
          σ r s * ∑ k : κ, (Uᴴ * ketBra (v k) * U) (i, s) (j, r) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ r : Fin a, ∑ s : Fin a, σ r s * (if (i, s) = (j, r) then (1 : ℂ) else 0) := by
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by rw [hsumK r s]
    _ = if i = j then ∑ r : Fin a, σ r r else 0 := by
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte, Prod.mk.injEq, true_and]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_eq_single r]
          · simp
          · intro s _ hsr; simp [hsr]
          · intro hr; exact (hr (Finset.mem_univ r)).elim
        · simp only [hij, ↓reduceIte, Prod.mk.injEq, false_and, mul_zero,
            Finset.sum_const_zero]
    _ = if i = j then 1 else 0 := by
        have htr : ∑ r : Fin a, σ r r = 1 := by simpa [Matrix.trace, Matrix.diag] using hσ
        rw [htr]

/-- Exact Born equivalence for ancilla-assisted single-apparatus tomography (Secs. 1 & 3,
Eq. 3.5 of `0708.1918v1`): the system Born probability `Tr_S(E_v ρ)` equals the joint
projective measurement probability `Tr_{SA}(|v⟩⟨v| U (ρ ⊗ σ) U†) = ⟨v| U (ρ ⊗ σ) U† |v⟩`. -/
public theorem trace_inducedEffect_mul_eq_joint {d a : ℕ}
    (U : Matrix (Fin d × Fin a) (Fin d × Fin a) ℂ)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (σ : Matrix (Fin a) (Fin a) ℂ)
    (v : Fin d × Fin a → ℂ) :
    (inducedEffect U σ v * ρ).trace =
      (ketBra v * evolvedJoint U ρ σ).trace := by
  have hL : (inducedEffect U σ v * ρ).trace =
      ((Uᴴ * ketBra v * U) * tensorMat ρ σ).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, inducedEffect_apply, tensorMat]
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_mul, Finset.mul_sum]
    conv_rhs =>
      arg 2; ext i
      arg 2; ext s
      rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext r
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ =>
      Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [hL]
  unfold evolvedJoint
  calc ((Uᴴ * ketBra v * U) * tensorMat ρ σ).trace
      = (Uᴴ * (ketBra v * U * tensorMat ρ σ)).trace := by simp [Matrix.mul_assoc]
    _ = ((ketBra v * U * tensorMat ρ σ) * Uᴴ).trace := Matrix.trace_mul_comm _ _
    _ = (ketBra v * (U * tensorMat ρ σ * Uᴴ)).trace := by simp [Matrix.mul_assoc]

/-! ## Qubit Bloch expansion (Eq. 3.1) and single-apparatus linear inversion -/

/-- Qubit Pauli `σ_x`, `σ_y`, `σ_z` matrices used in Eq. (3.1) of `0708.1918v1`. -/
public def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
/-- Qubit Pauli `σ_y` matrix of Eq. (3.1) of `0708.1918v1`. -/
public def pauliY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
/-- Qubit Pauli `σ_z` matrix of Eq. (3.1) of `0708.1918v1`. -/
public def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- Bloch vector `(⟨σ_x⟩₀, ⟨σ_y⟩₀, ⟨σ_z⟩₀)` of Eq. (3.1) of `0708.1918v1`. -/
public def blochVec (ρ : Matrix (Fin 2) (Fin 2) ℂ) : Fin 3 → ℂ :=
  ![(pauliX * ρ).trace, (pauliY * ρ).trace, (pauliZ * ρ).trace]

/-- Eq. (3.1) of `0708.1918v1`: every unit-trace 2×2 matrix `ρ_S` is reconstructed exactly
from its Bloch expectations `⟨σ_x⟩₀, ⟨σ_y⟩₀, ⟨σ_z⟩₀` via
`ρ_S = (1/2) (I + ⟨σ_x⟩₀ σ_x + ⟨σ_y⟩₀ σ_y + ⟨σ_z⟩₀ σ_z)`. -/
public theorem bloch_expansion_eq31 (ρ : Matrix (Fin 2) (Fin 2) ℂ) (htr : ρ.trace = 1) :
    ρ = (1 / 2 : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) +
      (pauliX * ρ).trace • pauliX +
      (pauliY * ρ).trace • pauliY +
      (pauliZ * ρ).trace • pauliZ) := by
  have htr' : ρ 0 0 + ρ 1 1 = 1 := by
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using htr
  ext i j
  fin_cases i <;> fin_cases j
  · simp [pauliX, pauliY, pauliZ, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
    rw [← htr']; ring
  · simp [pauliX, pauliY, pauliZ, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
    ring_nf; simp [Complex.I_sq]; ring
  · simp [pauliX, pauliY, pauliZ, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
    ring_nf; simp [Complex.I_sq]; ring
  · simp [pauliX, pauliY, pauliZ, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
    rw [← htr']; ring

/-- Single-apparatus Bloch-vector identifiability (Sec. 3 of `0708.1918v1`): if the three
commuting-observable averages `y = M · b + c` depend affinely on the initial Bloch vector
`b = blochVec ρ` via an invertible 3×3 transfer matrix `M` (`Minv * M = 1`), then two
unit-trace qubit states producing the same single-apparatus averages `y` are identical. -/
public theorem qubit_unique_of_commuting_averages
    (M Minv : Matrix (Fin 3) (Fin 3) ℂ) (hinv : Minv * M = 1)
    (c : Fin 3 → ℂ) {ρ σ : Matrix (Fin 2) (Fin 2) ℂ}
    (hρ : ρ.trace = 1) (hσ : σ.trace = 1)
    (havg : M.mulVec (blochVec ρ) + c = M.mulVec (blochVec σ) + c) :
    ρ = σ := by
  have hMb : M.mulVec (blochVec ρ) = M.mulVec (blochVec σ) := add_right_cancel havg
  have hb : blochVec ρ = blochVec σ := by
    calc blochVec ρ = (1 : Matrix (Fin 3) (Fin 3) ℂ).mulVec (blochVec ρ) := by
          simp
      _ = (Minv * M).mulVec (blochVec ρ) := by rw [hinv]
      _ = Minv.mulVec (M.mulVec (blochVec ρ)) := by rw [Matrix.mulVec_mulVec]
      _ = Minv.mulVec (M.mulVec (blochVec σ)) := by rw [hMb]
      _ = (Minv * M).mulVec (blochVec σ) := by rw [← Matrix.mulVec_mulVec]
      _ = (1 : Matrix (Fin 3) (Fin 3) ℂ).mulVec (blochVec σ) := by rw [hinv]
      _ = blochVec σ := by simp
  have hx : (pauliX * ρ).trace = (pauliX * σ).trace := congrFun hb 0
  have hy : (pauliY * ρ).trace = (pauliY * σ).trace := congrFun hb 1
  have hz : (pauliZ * ρ).trace = (pauliZ * σ).trace := congrFun hb 2
  rw [bloch_expansion_eq31 ρ hρ, bloch_expansion_eq31 σ hσ, hx, hy, hz]

end QatlibQuantumMeasurement.Papers.SingleApp07
