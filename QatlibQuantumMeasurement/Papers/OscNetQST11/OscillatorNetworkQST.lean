module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

open scoped BigOperators
open scoped Matrix

namespace QatlibQuantumMeasurement.Papers.OscNetQST11

@[expose] public section

/-! ## Multimode phase space and Weyl phases -/

/-- Phase-space displacement vectors for a finite set of oscillator modes. -/
public abbrev PhaseVec (ι : Type*) := ι → ℂ

/-- The phase-space pairing `⟨xi, eta⟩ = sum_k xi_k^* eta_k` whose imaginary
part is the Weyl phase `theta` of Eq. (17). -/
public def pairing {ι : Type*} [Fintype ι] (ξ η : PhaseVec ι) : ℂ :=
  ∑ k, star (ξ k) * η k

/-- The Weyl phase `e^{i theta}` written as `cos theta + i sin theta`. -/
public noncomputable def weylPhase (θ : ℝ) : ℂ :=
  (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I

/-- Eq. (16) at zero displacement: the Weyl phase equals one. -/
public theorem weylPhase_zero : weylPhase 0 = 1 := by
  simp [weylPhase]

/-- Eq. (17): the real part of the Weyl phase is `cos theta`. -/
public theorem weylPhase_re (θ : ℝ) : (weylPhase θ).re = Real.cos θ := by
  simp [weylPhase, -Complex.ofReal_cos]

/-- Eq. (17): the imaginary part of the Weyl phase is `sin theta`. -/
public theorem weylPhase_im (θ : ℝ) : (weylPhase θ).im = Real.sin θ := by
  simp [weylPhase, -Complex.ofReal_sin]

/-- Eq. (17): Weyl phases compose additively,
`e^{i(theta + phi)} = e^{i theta} e^{i phi}`. -/
public theorem weylPhase_add (θ φ : ℝ) :
    weylPhase (θ + φ) = weylPhase θ * weylPhase φ := by
  apply Complex.ext
  · simp [weylPhase, Real.cos_add, -Complex.ofReal_cos, -Complex.ofReal_sin]
  · simp [weylPhase, Real.sin_add, -Complex.ofReal_cos, -Complex.ofReal_sin]; ring

/-! ## Multimode characteristic function (Eqs. (15) and (16)) -/

/-- Eq. (16): the multimode characteristic function `chi(xi) = tr(rho D(xi))`,
where `D` is a family of displacement operators on the finite mode space. -/
public def charFun {n ι : Type*} [Fintype n]
    (ρ : Matrix n n ℂ) (D : PhaseVec ι → Matrix n n ℂ) (ξ : PhaseVec ι) : ℂ :=
  Matrix.trace (ρ * D ξ)

/-- Eq. (16) at `xi = 0`: if the displacement family is normalized by
`D(0) = 1`, then `chi(0) = tr rho`. -/
public theorem charFun_zero {n ι : Type*} [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) (D : PhaseVec ι → Matrix n n ℂ) (hD : D 0 = 1) :
    charFun ρ D 0 = Matrix.trace ρ := by
  simp [charFun, hD]

/-- Eq. (16): a unit-trace state has a normalized characteristic function,
`chi(0) = 1`. -/
public theorem charFun_zero_of_trace_one {n ι : Type*} [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) (D : PhaseVec ι → Matrix n n ℂ) (hD : D 0 = 1)
    (hρ : Matrix.trace ρ = 1) :
    charFun ρ D 0 = 1 := by
  rw [charFun_zero ρ D hD]
  exact hρ

/-- Eq. (16): the characteristic function is linear in the state. -/
public theorem charFun_add {n ι : Type*} [Fintype n]
    (ρ σ : Matrix n n ℂ) (D : PhaseVec ι → Matrix n n ℂ) (ξ : PhaseVec ι) :
    charFun (ρ + σ) D ξ = charFun ρ D ξ + charFun σ D ξ := by
  simp [charFun, add_mul, Matrix.trace_add]

/-- Eq. (15): the complex readout `⟨sigma1⟩ + i⟨sigma2⟩` built from the two
qubit Pauli expectation values. -/
public def pauliReadout (s1 s2 : ℝ) : ℂ :=
  (s1 : ℂ) + Complex.I * (s2 : ℂ)

/-- Eq. (15): the real part of the Pauli readout is `⟨sigma1⟩`. -/
public theorem pauliReadout_re (s1 s2 : ℝ) : (pauliReadout s1 s2).re = s1 := by
  simp [pauliReadout]

/-- Eq. (15): the imaginary part of the Pauli readout is `⟨sigma2⟩`. -/
public theorem pauliReadout_im (s1 s2 : ℝ) : (pauliReadout s1 s2).im = s2 := by
  simp [pauliReadout]

/-- Eq. (15): the characteristic-function value is recovered from its two
Pauli averages, `chi = ⟨sigma1⟩ + i⟨sigma2⟩`. -/
public theorem pauliReadout_charFun (χ : ℂ) :
    pauliReadout χ.re χ.im = χ := by
  apply Complex.ext <;> simp [pauliReadout]

/-- Eq. (15) applied to Eq. (16): the measured Pauli averages reconstruct the
characteristic function of the state. -/
public theorem charFun_pauliReadout {n ι : Type*} [Fintype n]
    (ρ : Matrix n n ℂ) (D : PhaseVec ι → Matrix n n ℂ) (ξ : PhaseVec ι) :
    pauliReadout (charFun ρ D ξ).re (charFun ρ D ξ).im = charFun ρ D ξ :=
  pauliReadout_charFun (charFun ρ D ξ)

/-! ## Normal-mode coupling and the displacement vector (Eqs. (6) and (9)) -/

/-- Eq. (6) sampled at finitely many interaction times: the displacement
`beta_k = -i G_k^* sum_j g(s_j) e^{i nu_k s_j}` of normal mode `k`. -/
public noncomputable def betaProfile {σ ι : Type*} [Fintype σ]
    (G : ι → ℂ) (ν : ι → ℝ) (τ : σ → ℝ) (g : σ → ℂ) : ι → ℂ :=
  fun k => -Complex.I * star (G k) *
    ∑ j : σ, g j * weylPhase ((ν k) * (τ j))

/-- Eq. (6): the normal-mode displacement is additive in the coupling
profile `g`. -/
public theorem betaProfile_add {σ ι : Type*} [Fintype σ]
    (G : ι → ℂ) (ν : ι → ℝ) (τ : σ → ℝ) (g h : σ → ℂ) :
    betaProfile G ν τ (g + h) = betaProfile G ν τ g + betaProfile G ν τ h := by
  funext k
  simp only [betaProfile, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

/-- Eq. (6): a zero coupling profile produces zero normal-mode displacement. -/
public theorem betaProfile_zero {σ ι : Type*} [Fintype σ]
    (G : ι → ℂ) (ν : ι → ℝ) (τ : σ → ℝ) :
    betaProfile G ν τ 0 = 0 := by
  funext k
  simp [betaProfile]

/-- Eq. (6) for a single time sample: `beta_k = -i G_k^* g e^{i nu_k t}`. -/
public theorem betaProfile_unit {ι : Type*}
    (G : ι → ℂ) (ν : ι → ℝ) (τ : Unit → ℝ) (g : Unit → ℂ) (k : ι) :
    betaProfile G ν τ g k =
      -Complex.I * star (G k) *
        (g () * weylPhase ((ν k) * (τ ()))) := by
  simp [betaProfile]

/-- The doubled displacement vector `(-beta^*, beta)` of Eqs. (9) and (13),
indexed by `Bool x i` (`false` for the first block, `true` for the second). -/
public def doubledVec {ι : Type*} (β : ι → ℂ) : Bool × ι → ℂ
  | (false, k) => -star (β k)
  | (true, k) => β k

/-- Eq. (9): the first block of the doubled vector is `-beta^*`. -/
public theorem doubledVec_false {ι : Type*} (β : ι → ℂ) (k : ι) :
    doubledVec β (false, k) = -star (β k) := rfl

/-- Eq. (9): the second block of the doubled vector is `beta`. -/
public theorem doubledVec_true {ι : Type*} (β : ι → ℂ) (k : ι) :
    doubledVec β (true, k) = β k := rfl

/-- Eq. (13): the doubled-vector encoding is injective, so the second block
determines the physical displacement. -/
public theorem doubledVec_injective {ι : Type*} {β β' : ι → ℂ}
    (h : doubledVec β = doubledVec β') : β = β' := by
  funext k
  have hk := congrFun h (true, k)
  simpa [doubledVec] using hk

/-- Read off the physical displacement block from a doubled vector. -/
public def secondBlock {ι : Type*} (v : Bool × ι → ℂ) : ι → ℂ :=
  fun k => v (true, k)

/-- Eq. (13): reading the second block after encoding returns the physical
displacement. -/
public theorem secondBlock_doubledVec {ι : Type*} (β : ι → ℂ) :
    secondBlock (doubledVec β) = β := by
  funext k
  rfl

/-- Eq. (13): if the coefficient vector `B` solves
`(-beta^*, beta) = M (-B^*, B)`, then the second block of `M (-B^*, B)` is
exactly the desired displacement `beta`. -/
public theorem recovery_secondBlock {ι : Type*} [Fintype ι]
    (M : Matrix (Bool × ι) (Bool × ι) ℂ) (B β : ι → ℂ)
    (h : M *ᵥ doubledVec B = doubledVec β) :
    secondBlock (M *ᵥ doubledVec B) = β := by
  rw [h]
  exact secondBlock_doubledVec β

/-! ## Block matrix of the normal-mode inversion (Eqs. (10)-(12)) -/

/-- Elementwise complex conjugation of a matrix, used for the blocks
`M3 = M2^*` and `M4 = M1^*` of Eq. (11). -/
public def conjMat {ι : Type*} (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  fun k l => star (A k l)

/-- The `2N x 2N` block matrix of Eqs. (9)-(11), with indices `(false, k)`
for the first block and `(true, k)` for the second. -/
public def blockMatrix {ι : Type*} (M1 M2 M3 M4 : Matrix ι ι ℂ) :
    Matrix (Bool × ι) (Bool × ι) ℂ
  | (false, k), (false, l) => M1 k l
  | (false, k), (true, l) => M2 k l
  | (true, k), (false, l) => M3 k l
  | (true, k), (true, l) => M4 k l

/-- Eqs. (10)-(11): the lower-left block of `M` is the elementwise conjugate
of the upper-right block. -/
public theorem blockMatrix_conj_entries {ι : Type*}
    (M1 M2 : Matrix ι ι ℂ) (k l : ι) :
    blockMatrix M1 M2 (conjMat M2) (conjMat M1) (true, k) (false, l) =
      star (blockMatrix M1 M2 (conjMat M2) (conjMat M1) (false, k) (true, l)) := by
  simp [blockMatrix, conjMat]

/-- Eqs. (10)-(11): the lower-right block of `M` is the elementwise conjugate
of the upper-left block. -/
public theorem blockMatrix_conj_diag {ι : Type*}
    (M1 M2 : Matrix ι ι ℂ) (k l : ι) :
    blockMatrix M1 M2 (conjMat M2) (conjMat M1) (true, k) (true, l) =
      star (blockMatrix M1 M2 (conjMat M2) (conjMat M1) (false, k) (false, l)) := by
  simp [blockMatrix, conjMat]

/-- Eq. (12): the limiting block matrix with `M1 = M4 = 1` and `M2 = M3 = 0`
is the `2N x 2N` identity. -/
public theorem blockMatrix_one {ι : Type*} [DecidableEq ι] :
    blockMatrix (1 : Matrix ι ι ℂ) 0 0 1 = 1 := by
  funext i j
  rcases i with ⟨b, k⟩
  rcases j with ⟨c, l⟩
  cases b <;> cases c <;> simp [blockMatrix, Matrix.one_apply]

/-- Eq. (12): in the long-time limit `M` tends to the identity, hence
`det M` tends to one. -/
public theorem det_blockMatrix_limit {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Matrix.det (blockMatrix (1 : Matrix ι ι ℂ) 0 0 1) = 1 := by
  rw [blockMatrix_one]
  exact Matrix.det_one

/-! ## Thermal characteristic function -/

/-- Temperature-measurement section: the Bose-Einstein occupation
`N(nu) = 1 / (e^{nu/T} - 1)`. -/
public noncomputable def boseOccupation (ν T : ℝ) : ℝ :=
  1 / (Real.exp (ν / T) - 1)

/-- Temperature-measurement section: the Bose-Einstein occupation is positive
for positive frequency and temperature. -/
public theorem boseOccupation_pos {ν T : ℝ} (hν : 0 < ν) (hT : 0 < T) :
    0 < boseOccupation ν T := by
  unfold boseOccupation
  apply div_pos zero_lt_one
  have h : 0 < ν / T := div_pos hν hT
  have hexp : 1 < Real.exp (ν / T) := by
    simpa using Real.exp_lt_exp.mpr h
  linarith

/-- Temperature-measurement section: the thermal characteristic function
`chi_T(eta) = exp(-sum_k (N(nu_k) + 1/2) |eta_k|^2)`. -/
public noncomputable def thermalCharFun {ι : Type*} [Fintype ι]
    (ν : ι → ℝ) (T : ℝ) (η : PhaseVec ι) : ℂ :=
  (Real.exp (-(∑ k, (boseOccupation (ν k) T + 1 / 2) * Complex.normSq (η k))) : ℂ)

/-- Temperature-measurement section: the thermal characteristic function is
normalized, `chi_T(0) = 1`. -/
public theorem thermalCharFun_zero {ι : Type*} [Fintype ι]
    (ν : ι → ℝ) (T : ℝ) : thermalCharFun ν T 0 = 1 := by
  simp [thermalCharFun]

/-- Temperature-measurement section: the thermal characteristic function is a
positive real number. -/
public theorem thermalCharFun_pos {ι : Type*} [Fintype ι]
    (ν : ι → ℝ) (T : ℝ) (η : PhaseVec ι) :
    0 < (thermalCharFun ν T η).re := by
  simp only [thermalCharFun, Complex.ofReal_re]
  exact Real.exp_pos _

/-- Temperature-measurement section: for positive frequencies and temperature
the thermal characteristic function has real part at most one. -/
public theorem thermalCharFun_re_le_one {ι : Type*} [Fintype ι]
    (ν : ι → ℝ) (T : ℝ) (η : PhaseVec ι)
    (hν : ∀ k, 0 < ν k) (hT : 0 < T) :
    (thermalCharFun ν T η).re ≤ 1 := by
  simp only [thermalCharFun, Complex.ofReal_re]
  have hsum : 0 ≤ ∑ k, (boseOccupation (ν k) T + 1 / 2) * Complex.normSq (η k) := by
    apply Finset.sum_nonneg
    intro k _
    apply mul_nonneg
    · have hN : 0 < boseOccupation (ν k) T := boseOccupation_pos (hν k) hT
      linarith
    · exact Complex.normSq_nonneg (η k)
  calc
    Real.exp (-(∑ k, (boseOccupation (ν k) T + 1 / 2) * Complex.normSq (η k)))
        ≤ Real.exp 0 := Real.exp_le_exp.mpr (neg_nonpos.mpr hsum)
    _ = 1 := Real.exp_zero

/-! ## Noise attenuation (Eq. (35)) -/

/-- Eq. (35): the attenuation factor `e^{-f}` multiplying the characteristic
function readout. -/
public noncomputable def noiseAttenuation (f : ℝ) : ℂ :=
  (Real.exp (-f) : ℂ)

/-- Eq. (35): the attenuation factor `e^{-f}` and its inverse `e^{f}`
multiply to one. -/
public theorem noiseAttenuation_mul_exp (f : ℝ) :
    noiseAttenuation f * (Real.exp f : ℂ) = 1 := by
  unfold noiseAttenuation
  rw [← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  simp

/-- Eq. (35): the noisy readout `chi(eta) e^{-f(g,t)}`. -/
public noncomputable def noisyReadout (χ : ℂ) (f : ℝ) : ℂ :=
  χ * noiseAttenuation f

/-- Eq. (35): the noisy readout is corrected by multiplying by the inverse
attenuation `e^{f}`. -/
public theorem noisyReadout_recovery (χ : ℂ) (f : ℝ) :
    noisyReadout χ f * (Real.exp f : ℂ) = χ := by
  rw [noisyReadout, mul_assoc, noiseAttenuation_mul_exp, mul_one]

/-! ## Repeated-measurement recursion (Eq. (17)) -/

/-- Eq. (17): the phase `theta = Im(xi^* . xi')` of the recursion. -/
public def readoutPhase {ι : Type*} [Fintype ι] (ξ ξ' : PhaseVec ι) : ℝ :=
  (pairing ξ ξ').im

/-- Eq. (17): the recursion phase vanishes when `xi' = 0`. -/
public theorem readoutPhase_zero_right {ι : Type*} [Fintype ι] (ξ : PhaseVec ι) :
    readoutPhase ξ 0 = 0 := by
  simp [readoutPhase, pairing]

/-- Eq. (17): update of the characteristic function after an additional
`sigma1` measurement with outcome `s = ±1`, with `theta = Im(xi^* . xi')`. -/
public noncomputable def charFunUpdate {ι : Type*} [Fintype ι]
    (χ : PhaseVec ι → ℂ) (ξ ξ' : PhaseVec ι) (s : ℝ) : ℂ :=
  (2 * χ ξ' * (Real.cos (readoutPhase ξ ξ') : ℂ) +
      (s : ℂ) * χ (ξ + ξ') + χ (ξ - ξ')) /
    (2 + (s : ℂ) * 2 * ((χ ξ).re : ℂ))

/-- Eq. (17): at `xi' = 0` the phase factor `cos theta` equals one. -/
public theorem charFunUpdate_zero_phase {ι : Type*} [Fintype ι] (ξ : PhaseVec ι) :
    Real.cos (readoutPhase ξ 0) = 1 := by
  simp [readoutPhase_zero_right]

/-! ## Markovian dissipator (Eq. (21)) -/

/-- Eq. (21): the Lindblad dissipator
`D[A] rho = 2 A rho A^dagger - A^dagger A rho - rho A^dagger A`. -/
public def lindblad {n : Type*} [Fintype n]
    (A ρ : Matrix n n ℂ) : Matrix n n ℂ :=
  (2 : ℂ) • (A * ρ * Aᴴ) - Aᴴ * A * ρ - ρ * Aᴴ * A

/-- Eq. (21): the Lindblad dissipator annihilates the zero state. -/
public theorem lindblad_zero {n : Type*} [Fintype n]
    (A : Matrix n n ℂ) : lindblad A 0 = 0 := by
  simp [lindblad]

end

end QatlibQuantumMeasurement.Papers.OscNetQST11
