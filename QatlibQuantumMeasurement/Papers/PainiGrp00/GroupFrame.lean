module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import QatlibQuantumMeasurement.Concepts.DualFrameTomography

@[expose] public section

/-!
# Quantum Tomography Via Group Theory

Formalization of Assertions 1 and 2, Eqs. (6) and (9), p. 2, of M. Paini,
*Quantum Tomography Via Group Theory*, fixed edition `quant-ph/0002078v1`.

For a finite index set `G` and matrix family `T : G → Matrix (Fin d) (Fin d) ℂ`
satisfying Schur orthogonality `∑_g T(g)_{ij} conj(T(g)_{kl}) = κ δ_{ik} δ_{jl}`
with `κ ≠ 0`, we prove:

* Assertion 1 (Eq. 6): the group twirl `∑_g T(g) A T(g)†` equals `κ Tr(A) I`, so
  `Tr(A) I = κ⁻¹ ∑_g T(g) A T(g)†`;
* Normalization: when every `T(g)` is unitary and `d > 0`, `κ = |G| / d`;
* Assertion 2 (Eq. 9): exact tomographic operator reconstruction
  `A = κ⁻¹ ∑_g Tr(T(g)† A) T(g)`, plus unbiased expectation estimation and
  informational completeness via `Concepts.DualFrameTomography`.
-/

namespace QatlibQuantumMeasurement.Papers.PainiGrp00

open Matrix
open QatlibQuantumMeasurement.Concepts.DualFrameTomography

variable {G : Type*} [Fintype G] {d : ℕ}

/-- Entrywise Schur-orthogonality condition for a finite operator family `T`:
`∑_g T(g)_{ij} conj(T(g)_{kl}) = κ δ_{ik} δ_{jl}`, the finite-dimensional
irreducibility identity behind Assertions 1 and 2 of `quant-ph/0002078v1` (p. 2). -/
public def SatisfiesSchurOrthogonality (T : G → Matrix (Fin d) (Fin d) ℂ) (κ : ℂ) : Prop :=
  ∀ i j k l : Fin d,
    (∑ g : G, T g i j * star (T g k l)) =
      κ * (if i = k then (1 : ℂ) else 0) * (if j = l then (1 : ℂ) else 0)

/-- The finite-group twirl operator `Φ_T(A) = ∑_g T(g) A T(g)†` appearing in
Assertion 1, Eq. (6) of `quant-ph/0002078v1` (p. 2). -/
public def twirl (T : G → Matrix (Fin d) (Fin d) ℂ) (A : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  ∑ g : G, T g * A * (T g)ᴴ

/-- Assertion 1, Eq. (6) of `quant-ph/0002078v1` (p. 2), unnormalized form:
under Schur orthogonality, `∑_g T(g) A T(g)† = κ Tr(A) I`. -/
public theorem assertion1_twirl_eq (T : G → Matrix (Fin d) (Fin d) ℂ) (κ : ℂ)
    (horth : SatisfiesSchurOrthogonality T κ) (A : Matrix (Fin d) (Fin d) ℂ) :
    twirl T A = (κ * A.trace) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  ext i k
  simp only [twirl, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Matrix.trace, Matrix.diag]
  have hre : (∑ g : G, ∑ l : Fin d, (∑ j : Fin d, T g i j * A j l) * star (T g k l)) =
      ∑ j : Fin d, ∑ l : Fin d, A j l * ∑ g : G, T g i j * star (T g k l) := by
    calc ∑ g : G, ∑ l : Fin d, (∑ j : Fin d, T g i j * A j l) * star (T g k l)
        = ∑ g : G, ∑ l : Fin d, ∑ j : Fin d, A j l * (T g i j * star (T g k l)) := by
          refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ l : Fin d, ∑ j : Fin d, ∑ g : G, A j l * (T g i j * star (T g k l)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => Finset.sum_comm
      _ = ∑ j : Fin d, ∑ l : Fin d, A j l * ∑ g : G, T g i j * star (T g k l) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
          rw [← Finset.mul_sum]
  rw [hre]
  calc ∑ j : Fin d, ∑ l : Fin d, A j l * ∑ g : G, T g i j * star (T g k l)
      = ∑ j : Fin d, ∑ l : Fin d,
          A j l * (κ * (if i = k then (1 : ℂ) else 0) * (if j = l then (1 : ℂ) else 0)) := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
        rw [horth i j k l]
    _ = ∑ j : Fin d, A j j * (κ * (if i = k then (1 : ℂ) else 0)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        trans A j j * (κ * (if i = k then (1 : ℂ) else 0) * (if j = j then (1 : ℂ) else 0))
        · exact Finset.sum_eq_single j (fun l _ hl => by simp [Ne.symm hl])
            (fun h => by simp at h)
        · simp
    _ = κ * (∑ j : Fin d, A j j) * (if i = k then (1 : ℂ) else 0) := by
        rw [← Finset.sum_mul]
        ring

/-- Assertion 1, Eq. (6) of `quant-ph/0002078v1` (p. 2): for `κ ≠ 0`,
`κ⁻¹ ∑_g T(g) A T(g)† = Tr(A) I`. -/
public theorem assertion1_eq6 (T : G → Matrix (Fin d) (Fin d) ℂ) (κ : ℂ) (hκ : κ ≠ 0)
    (horth : SatisfiesSchurOrthogonality T κ) (A : Matrix (Fin d) (Fin d) ℂ) :
    κ⁻¹ • twirl T A = A.trace • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  rw [assertion1_twirl_eq T κ horth A, smul_smul]
  congr 1
  field_simp

/-- Normalization constant of Assertion 1 (Eq. 6 of `quant-ph/0002078v1`, p. 2):
when every `T(g)` is unitary (`T(g) T(g)† = I`) and `d > 0`, the Schur constant
equals `κ = |G| / d`. -/
public theorem schur_const_eq_card_div_dim (T : G → Matrix (Fin d) (Fin d) ℂ) (κ : ℂ)
    (hd : (d : ℂ) ≠ 0) (horth : SatisfiesSchurOrthogonality T κ)
    (hunit : ∀ g : G, T g * (T g)ᴴ = 1) :
    κ = (Fintype.card G : ℂ) / (d : ℂ) := by
  have h1 := assertion1_twirl_eq T κ horth (1 : Matrix (Fin d) (Fin d) ℂ)
  have hlhs : twirl T (1 : Matrix (Fin d) (Fin d) ℂ) =
      (Fintype.card G : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    unfold twirl
    have hterm : ∀ g : G, T g * 1 * (T g)ᴴ = 1 := fun g => by
      rw [Matrix.mul_one, hunit g]
    simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ext i j
    simp [Matrix.one_apply, Matrix.smul_apply, Matrix.natCast_apply]
  have htr := congrArg Matrix.trace (hlhs.symm.trans h1)
  have htr1 : (1 : Matrix (Fin d) (Fin d) ℂ).trace = (d : ℂ) := by
    simp [Matrix.trace]
  simp only [Matrix.trace_smul, smul_eq_mul, htr1] at htr
  have hmul : κ * (d : ℂ) = (Fintype.card G : ℂ) := by
    have hmul' : (d : ℂ) * (κ * (d : ℂ)) = (d : ℂ) * (Fintype.card G : ℂ) := by
      calc (d : ℂ) * (κ * (d : ℂ)) = κ * (d : ℂ) * (d : ℂ) := by ring
        _ = (Fintype.card G : ℂ) * (d : ℂ) := htr.symm
        _ = (d : ℂ) * (Fintype.card G : ℂ) := by ring
    exact mul_left_cancel₀ hd hmul'
  rw [eq_div_iff hd]
  exact hmul

/-- Assertion 2, Eq. (9) of `quant-ph/0002078v1` (p. 2), dual-frame form:
`(T(g)†, κ⁻¹ T(g))` is a dual tomographic frame via `Concepts.DualFrameTomography`. -/
public theorem assertion2_isDualFrame (T : G → Matrix (Fin d) (Fin d) ℂ) (κ : ℂ) (hκ : κ ≠ 0)
    (horth : SatisfiesSchurOrthogonality T κ) :
    IsDualFrame (fun g => (T g)ᴴ) (fun g => κ⁻¹ • T g) :=
  schur_orthogonality_isDualFrame T κ hκ horth

/-- Assertion 2, Eq. (9) of `quant-ph/0002078v1` (p. 2): exact operator reconstruction
`A = κ⁻¹ ∑_g Tr(T(g)† A) T(g)` for every `d × d` complex matrix `A`. -/
public theorem assertion2_eq9 (T : G → Matrix (Fin d) (Fin d) ℂ) (κ : ℂ) (hκ : κ ≠ 0)
    (horth : SatisfiesSchurOrthogonality T κ) (A : Matrix (Fin d) (Fin d) ℂ) :
    κ⁻¹ • (∑ g : G, ((T g)ᴴ * A).trace • T g) = A := by
  have h := reconstruct_bornProb (assertion2_isDualFrame T κ hκ horth) A
  simpa [reconstruct, bornProb, Finset.smul_sum, smul_smul, mul_comm] using h

/-- Expectation-value consequence of Assertion 2, Eq. (9) of `quant-ph/0002078v1` (p. 2):
for any observable `O` and state `ρ`,
`Tr(O ρ) = κ⁻¹ ∑_g Tr(T(g)† ρ) Tr(O T(g))`. -/
public theorem assertion2_expectation (T : G → Matrix (Fin d) (Fin d) ℂ) (κ : ℂ) (hκ : κ ≠ 0)
    (horth : SatisfiesSchurOrthogonality T κ) (O ρ : Matrix (Fin d) (Fin d) ℂ) :
    (O * ρ).trace = κ⁻¹ * ∑ g : G, ((T g)ᴴ * ρ).trace * (O * T g).trace := by
  have h := expectation_eq_sum_bornProb (assertion2_isDualFrame T κ hκ horth) O ρ
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp only [bornProb, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  ring

/-- Informational completeness of a Schur-orthogonal tomographic set (Assertion 2, Eq. (9) of
`quant-ph/0002078v1`, p. 2): if `Tr(T(g)† ρ) = Tr(T(g)† σ)` for all `g`, then `ρ = σ`. -/
public theorem assertion2_injective (T : G → Matrix (Fin d) (Fin d) ℂ) (κ : ℂ) (hκ : κ ≠ 0)
    (horth : SatisfiesSchurOrthogonality T κ) {ρ σ : Matrix (Fin d) (Fin d) ℂ}
    (heq : ∀ g : G, ((T g)ᴴ * ρ).trace = ((T g)ᴴ * σ).trace) :
    ρ = σ :=
  bornProb_injective (assertion2_isDualFrame T κ hκ horth) (funext heq)

end QatlibQuantumMeasurement.Papers.PainiGrp00

end
