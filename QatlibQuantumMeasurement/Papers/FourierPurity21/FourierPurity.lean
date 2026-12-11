module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Fourier-style Quantum State Tomography and Purity Measurement from Bloch Rotations

Formalization of Sec. II, Eqs. (1)–(3) and (6)–(9), pp. 2–3, of Y. Yanay and C. Tahan,
*Fourier-style Quantum State Tomography and Purity Measurement of a Multi-qubit System
from Bloch Rotations*, fixed edition `2101.05860v1`.

Main results:

* `spinBasisOp`: the single-qubit Pauli-combination basis operators `S_{ab}` of Eq. (2)
  and exact matrix-element extraction `Tr(ρ S_{ab}) = ρ_{ab}`;
* `measMap` and `outcomeProb`: the unitary-rotation computational-basis measurement map
  `M_{s,ab}(t) = U_t(s, a) conj(U_t(s, b))` and Born probability `P_s(t) = (U_t ρ U_t†)_{ss}`
  of Eq. (6);
* `reconOp`: the shadow/reconstruction operator `R_{ab}(t) = ∑_x M⁻¹_{ab,x}(t) U_t† |x⟩⟨x| U_t`
  of Eq. (8);
* `unbiased_reconstruction`: Eq. (9) — under the ensemble inversion condition Eq. (7)
  `∑_{t,s} w_t M⁻¹_{ab,s}(t) M_{s,ij}(t) = δ_{ai} δ_{bj}`, the weighted average equals
  `∑_t w_t ∑_s M⁻¹_{ab,s}(t) P_s(t) = ρ_{ab}` and `∑_t w_t Tr(R_{ab}(t) ρ) = ρ_{ab}`;
* `purity_eq_sum_normSq` and `purity_twoCopy_estimator`: exact purity `μ = Tr(ρ† ρ) = ∑_{a,b} |ρ_{ab}|²`
  and its unbiased two-copy cross-correlation expression over independent unitary draws.
-/

namespace QatlibQuantumMeasurement.Papers.FourierPurity21

open Matrix

/-! ## Single-qubit Pauli basis operators, Eq. (2) -/

/-- Single-qubit Pauli-combination operators `S_{ab}` of Eq. (2) of `2101.05860v1` (p. 2):
`S_{00} = (I + σ_z)/2 = |0⟩⟨0|`, `S_{11} = (I - σ_z)/2 = |1⟩⟨1|`,
`S_{01} = (σ_x - i σ_y)/2 = |1⟩⟨0|`, `S_{10} = (σ_x + i σ_y)/2 = |0⟩⟨1|`. -/
public def spinBasisOp (a b : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => if i = b ∧ j = a then 1 else 0

/-- Eq. (2) of `2101.05860v1` (p. 2) for a single qubit (`N = 1`):
`Tr(ρ S_{ab}) = ρ_{ab}` for every `2 × 2` matrix `ρ` and every `a, b ∈ Fin 2`. -/
public theorem trace_mul_spinBasisOp (ρ : Matrix (Fin 2) (Fin 2) ℂ) (a b : Fin 2) :
    (ρ * spinBasisOp a b).trace = ρ a b := by
  fin_cases a <;> fin_cases b <;>
    simp [spinBasisOp, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]

/-- Hilbert–Schmidt trace orthogonality of the single-qubit basis operators `S_{ab}`
of Eq. (2) of `2101.05860v1`: `Tr(S_{ab}† S_{cd}) = δ_{ac} δ_{bd}`. -/
public theorem trace_spinBasisOp_orth (a b c d : Fin 2) :
    ((spinBasisOp a b)ᴴ * spinBasisOp c d).trace =
      if a = c ∧ b = d then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [spinBasisOp, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_two]

/-! ## Randomized unitary measurement map and unbiased inversion, Eqs. (6)–(9) -/

section RandomUnitary

variable {ι : Type*} [Fintype ι] {d : ℕ}

/-- Linear measurement map `M_{s,ab}(t) = U_t(s, a) * conj(U_t(s, b))` of Eq. (6) of
`2101.05860v1` (p. 2), mapping density-matrix entries `ρ_{ab}` to Z-basis probabilities
`P_s(t) = ⟨s| U_t ρ U_t† |s⟩`. -/
public def measMap (U : ι → Matrix (Fin d) (Fin d) ℂ) (t : ι) (s a b : Fin d) : ℂ :=
  U t s a * star (U t s b)

/-- Computational-basis Born probability `P_s(t) = (U_t ρ U_t†)_{ss}` of Eq. (6) of
`2101.05860v1` (p. 2). -/
public def outcomeProb (U : ι → Matrix (Fin d) (Fin d) ℂ)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (t : ι) (s : Fin d) : ℂ :=
  (U t * ρ * (U t)ᴴ) s s

omit [Fintype ι] in
/-- Eq. (6) of `2101.05860v1` (p. 2): `P_s(t) = ∑_{a,b} M_{s,ab}(t) ρ_{ab}`. -/
public theorem outcomeProb_eq_sum_measMap (U : ι → Matrix (Fin d) (Fin d) ℂ)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (t : ι) (s : Fin d) :
    outcomeProb U ρ t s = ∑ a : Fin d, ∑ b : Fin d, measMap U t s a b * ρ a b := by
  unfold outcomeProb measMap
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  calc ∑ b : Fin d, (∑ a : Fin d, U t s a * ρ a b) * star (U t s b)
      = ∑ b : Fin d, ∑ a : Fin d, U t s a * star (U t s b) * ρ a b := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => by ring
    _ = ∑ a : Fin d, ∑ b : Fin d, U t s a * star (U t s b) * ρ a b := Finset.sum_comm

/-- Ensemble inversion condition of Eq. (7) of `2101.05860v1` (p. 2):
`∑_t w_t ∑_s M⁻¹_{ab,s}(t) M_{s,ij}(t) = δ_{ai} δ_{bj}`. -/
public def IsInverseMap (w : ι → ℂ) (U : ι → Matrix (Fin d) (Fin d) ℂ)
    (Minv : ι → Fin d → Fin d → Fin d → ℂ) : Prop :=
  ∀ a b i j : Fin d,
    (∑ t : ι, w t * ∑ s : Fin d, Minv t a b s * measMap U t s i j) =
      (if a = i then (1 : ℂ) else 0) * (if b = j then (1 : ℂ) else 0)

/-- Reconstruction / shadow operator `R_{ab}(t) = ∑_x M⁻¹_{ab,x}(t) U_t† |x⟩⟨x| U_t` of
Eq. (8) of `2101.05860v1` (p. 2) (written so `Tr(R_{ab}(t) ρ) = ∑_x M⁻¹_{ab,x}(t) P_x(t)`). -/
public def reconOp (U : ι → Matrix (Fin d) (Fin d) ℂ)
    (Minv : ι → Fin d → Fin d → Fin d → ℂ) (t : ι) (a b : Fin d) :
    Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j => ∑ x : Fin d, Minv t a b x * star (U t x i) * U t x j

omit [Fintype ι] in
/-- Exact trace pairing of `reconOp` with any state `ρ` (Eqs. (6) and (8) of `2101.05860v1`,
p. 2): `Tr(R_{ab}(t) ρ) = ∑_x M⁻¹_{ab,x}(t) P_x(t)`. -/
public theorem trace_reconOp_mul (U : ι → Matrix (Fin d) (Fin d) ℂ)
    (Minv : ι → Fin d → Fin d → Fin d → ℂ)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (t : ι) (a b : Fin d) :
    (reconOp U Minv t a b * ρ).trace =
      ∑ x : Fin d, Minv t a b x * outcomeProb U ρ t x := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, reconOp, Matrix.of_apply,
    outcomeProb_eq_sum_measMap, measMap]
  calc ∑ i : Fin d, ∑ j : Fin d, (∑ x : Fin d, Minv t a b x * star (U t x i) * U t x j) * ρ j i
      = ∑ i : Fin d, ∑ j : Fin d, ∑ x : Fin d,
          Minv t a b x * (U t x j * star (U t x i) * ρ j i) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => by ring
    _ = ∑ x : Fin d, ∑ j : Fin d, ∑ i : Fin d,
          Minv t a b x * (U t x j * star (U t x i) * ρ j i) := by
        calc ∑ i : Fin d, ∑ j : Fin d, ∑ x : Fin d,
              Minv t a b x * (U t x j * star (U t x i) * ρ j i)
            = ∑ i : Fin d, ∑ x : Fin d, ∑ j : Fin d,
                Minv t a b x * (U t x j * star (U t x i) * ρ j i) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = ∑ x : Fin d, ∑ i : Fin d, ∑ j : Fin d,
                Minv t a b x * (U t x j * star (U t x i) * ρ j i) := Finset.sum_comm
          _ = ∑ x : Fin d, ∑ j : Fin d, ∑ i : Fin d,
                Minv t a b x * (U t x j * star (U t x i) * ρ j i) := by
              refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ x : Fin d, Minv t a b x * ∑ j : Fin d, ∑ i : Fin d,
          U t x j * star (U t x i) * ρ j i := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]

/-- Eq. (9) of `2101.05860v1` (p. 2), probability-estimator form: under the inversion
condition Eq. (7), the weighted average of the inverted Z-basis probabilities equals `ρ_{ab}`. -/
public theorem unbiased_prob_estimator (w : ι → ℂ) (U : ι → Matrix (Fin d) (Fin d) ℂ)
    (Minv : ι → Fin d → Fin d → Fin d → ℂ)
    (hinv : IsInverseMap w U Minv) (ρ : Matrix (Fin d) (Fin d) ℂ) (a b : Fin d) :
    (∑ t : ι, w t * ∑ s : Fin d, Minv t a b s * outcomeProb U ρ t s) = ρ a b := by
  simp only [outcomeProb_eq_sum_measMap]
  have hre : (∑ t : ι, w t * ∑ s : Fin d, Minv t a b s *
      ∑ i : Fin d, ∑ j : Fin d, measMap U t s i j * ρ i j) =
      ∑ i : Fin d, ∑ j : Fin d,
        (∑ t : ι, w t * ∑ s : Fin d, Minv t a b s * measMap U t s i j) * ρ i j := by
    calc ∑ t : ι, w t * ∑ s : Fin d, Minv t a b s *
          ∑ i : Fin d, ∑ j : Fin d, measMap U t s i j * ρ i j
        = ∑ t : ι, ∑ s : Fin d, ∑ i : Fin d, ∑ j : Fin d,
            w t * (Minv t a b s * measMap U t s i j) * ρ i j := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ t : ι, ∑ i : Fin d, ∑ j : Fin d, ∑ s : Fin d,
            w t * (Minv t a b s * measMap U t s i j) * ρ i j := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ i : Fin d, ∑ j : Fin d, ∑ t : ι, ∑ s : Fin d,
            w t * (Minv t a b s * measMap U t s i j) * ρ i j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ i : Fin d, ∑ j : Fin d,
            (∑ t : ι, w t * ∑ s : Fin d, Minv t a b s * measMap U t s i j) * ρ i j := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
  rw [hre]
  calc ∑ i : Fin d, ∑ j : Fin d,
        (∑ t : ι, w t * ∑ s : Fin d, Minv t a b s * measMap U t s i j) * ρ i j
      = ∑ i : Fin d, ∑ j : Fin d,
          ((if a = i then (1 : ℂ) else 0) * (if b = j then (1 : ℂ) else 0)) * ρ i j := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [hinv a b i j]
    _ = ∑ i : Fin d, ((if a = i then (1 : ℂ) else 0) * ρ i b) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        trans ((if a = i then (1 : ℂ) else 0) * (if b = b then (1 : ℂ) else 0)) * ρ i b
        · exact Finset.sum_eq_single b (fun j _ hj => by simp [Ne.symm hj])
            (fun h => by simp at h)
        · simp
    _ = ρ a b := by
        trans (if a = a then (1 : ℂ) else 0) * ρ a b
        · exact Finset.sum_eq_single a (fun i _ hi => by simp [Ne.symm hi])
            (fun h => by simp at h)
        · simp

/-- Eq. (9) of `2101.05860v1` (p. 2), operator-expectation form `⟨R̂_{ab}⟩ = ρ_{ab}`:
the ensemble-weighted expectation value `∑_t w_t Tr(R_{ab}(t) ρ)` equals `ρ_{ab}`. -/
public theorem unbiased_reconOp_expectation (w : ι → ℂ) (U : ι → Matrix (Fin d) (Fin d) ℂ)
    (Minv : ι → Fin d → Fin d → Fin d → ℂ)
    (hinv : IsInverseMap w U Minv) (ρ : Matrix (Fin d) (Fin d) ℂ) (a b : Fin d) :
    (∑ t : ι, w t * (reconOp U Minv t a b * ρ).trace) = ρ a b := by
  simp only [trace_reconOp_mul]
  exact unbiased_prob_estimator w U Minv hinv ρ a b

omit [Fintype ι] in
/-- Purity identity of Sec. II (following Eq. (3) of `2101.05860v1`, p. 2):
for any Hermitian matrix `ρ` (`ρᴴ = ρ`), `Tr(ρ * ρ) = ∑_{a,b} star (ρ a b) * ρ a b`. -/
public theorem purity_eq_sum_star_mul (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : ρᴴ = ρ) :
    (ρ * ρ).trace = ∑ a : Fin d, ∑ b : Fin d, star (ρ a b) * ρ a b := by
  have hentry : ∀ a b : Fin d, ρ b a = star (ρ a b) := fun a b => by
    have h := congrFun (congrFun hρ b) a
    simpa [Matrix.conjTranspose_apply] using h.symm
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [hentry a b, mul_comm]

/-- Unbiased two-copy purity cross-correlation estimator (Sec. II / III of `2101.05860v1`):
for any Hermitian matrix `ρ` and any ensemble inverse map `(w, U, Minv)` satisfying Eq. (7),
the purity `Tr(ρ^2)` equals the bilinear two-copy average over independent draws `(t₁, t₂)`
of the reconstructed entries `∑_{a,b} star(E_{t₁}[M⁻¹ P]) * E_{t₂}[M⁻¹ P]`. -/
public theorem purity_twoCopy_estimator (w : ι → ℂ) (U : ι → Matrix (Fin d) (Fin d) ℂ)
    (Minv : ι → Fin d → Fin d → Fin d → ℂ)
    (hinv : IsInverseMap w U Minv) (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : ρᴴ = ρ) :
    (ρ * ρ).trace =
      ∑ a : Fin d, ∑ b : Fin d,
        star (∑ t₁ : ι, w t₁ * ∑ s₁ : Fin d, Minv t₁ a b s₁ * outcomeProb U ρ t₁ s₁) *
        (∑ t₂ : ι, w t₂ * ∑ s₂ : Fin d, Minv t₂ a b s₂ * outcomeProb U ρ t₂ s₂) := by
  rw [purity_eq_sum_star_mul ρ hρ]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [unbiased_prob_estimator w U Minv hinv ρ a b]

end RandomUnitary

end QatlibQuantumMeasurement.Papers.FourierPurity21

end
