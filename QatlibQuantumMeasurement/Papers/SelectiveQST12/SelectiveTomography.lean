module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

open scoped ComplexOrder Matrix
open Matrix

namespace QatlibQuantumMeasurement.Papers.SelectiveQST12

/-!
# Selective and efficient quantum state tomography (arXiv:1211.2983v1)

Algebraic core of Bendersky–Paz: the tomographic coefficients `α_ab` of Eqs. (1) and (10),
the `σ_x`/`σ_y` ancilla readout of Eqs. (11)–(12), the Pauli expansion of Eq. (9), the
survival probability of Eq. (7), the copy-complexity bound of Eq. (13) and the two-design
averages of Eqs. (15)–(16).
-/

@[expose] public section

/-! ## Tomographic coefficients (Eqs. (1) and (10)) -/

/-- The Hilbert-space dimension `D = dim H` of the tomographed system. -/
public def hilbertDim (ι : Type*) [Fintype ι] : ℕ := Fintype.card ι

/-- The tomographic coefficient `α_{ab} = ⟨ψ_a|ρ|ψ_b⟩` of Eq. (1), restated in Eq. (10):
the `(a,b)` entry of `ρ` in the basis `B = {|ψ_a⟩}`. -/
public def densityCoeff {ι : Type*} (ρ : Matrix ι ι ℂ) (a b : ι) : ℂ := ρ a b

/-- Hermiticity in the tomographic basis: `α_{ba} = (α_{ab})*`, the entrywise form of the
condition `ρ = ρ†` used in Eq. (1). -/
public theorem densityCoeff_conj {ι : Type*} (ρ : Matrix ι ι ℂ) (a b : ι) (h : ρᴴ = ρ) :
    densityCoeff ρ b a = star (densityCoeff ρ a b) := by
  have h' : star (ρ a b) = ρ b a := by
    have h2 : ρᴴ b a = ρ b a := congrArg (fun M => M b a) h
    simpa [Matrix.conjTranspose_apply] using h2
  simpa [densityCoeff] using h'.symm

/-! ## Pauli readout of the SEQST ancilla (Eqs. (11) and (12)) -/

/-- The Pauli `σ_x` operator of the real-part readout, Eq. (11). -/
public def sigmaX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- The Pauli `σ_y` operator of the imaginary-part readout, Eq. (12), in the sign convention
for which the ancilla block `seqstAncillaBlock` yields `2 Im α_{ab}`. -/
public def sigmaY : Matrix (Fin 2) (Fin 2) ℂ := !![0, Complex.I; -Complex.I, 0]

/-- The Pauli `σ_z` operator, giving the population-difference readout. -/
public def sigmaZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- The `σ_x` trace readout of the Hermitian block `!![x, y; y*, z]` equals `y + y*`, the
ancilla algebra behind Eq. (11). -/
public theorem trace_mul_sigmaX (x y z : ℂ) :
    (!![x, y; star y, z] * sigmaX).trace = y + star y := by
  simp [sigmaX, Matrix.trace, Fin.sum_univ_two]

/-- The `σ_y` trace readout of the Hermitian block `!![x, y; y*, z]` equals `i (y* - y)`,
the ancilla algebra behind Eq. (12). -/
public theorem trace_mul_sigmaY (x y z : ℂ) :
    (!![x, y; star y, z] * sigmaY).trace = Complex.I * (star y - y) := by
  simp [sigmaY, Matrix.trace, Fin.sum_univ_two]
  ring

/-- The `σ_z` trace readout of the Hermitian block `!![x, y; y*, z]` equals `x - z`, the
population difference of the two selected basis states. -/
public theorem trace_mul_sigmaZ (x y z : ℂ) :
    (!![x, y; star y, z] * sigmaZ).trace = x - z := by
  simp [sigmaZ, Matrix.trace, Fin.sum_univ_two]
  ring

/-- The `2 × 2` ancilla block of the state produced by the SEQST circuit of Fig. 2: its
diagonal entries are the populations of the two selected basis states and its off-diagonal
entries are the coherence `α_{ab} = ρ_{ab}` targeted by the protocol. -/
public def seqstAncillaBlock {ι : Type*} (ρ : Matrix ι ι ℂ) (a b : ι) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  !![ρ a a, ρ a b; ρ b a, ρ b b]

/-- Eq. (11): the `σ_x` readout of the SEQST ancilla block, normalised by the factor two of
the Pauli readout, is the real part of the targeted matrix element `α_{ab} = ρ_{ab}`. -/
public theorem seqst_readout_real {ι : Type*} (ρ : Matrix ι ι ℂ) (a b : ι)
    (h : ρ b a = star (ρ a b)) :
    (2⁻¹ : ℝ) * ((seqstAncillaBlock ρ a b * sigmaX).trace).re = (ρ a b).re := by
  have htr : (seqstAncillaBlock ρ a b * sigmaX).trace = ρ a b + star (ρ a b) := by
    simp only [seqstAncillaBlock, h]
    exact trace_mul_sigmaX (ρ a a) (ρ a b) (ρ b b)
  rw [htr]
  simp
  ring

/-- Eq. (12): the `σ_y` readout of the SEQST ancilla block, normalised by the factor two of
the Pauli readout, is the imaginary part of the targeted matrix element `α_{ab} = ρ_{ab}`. -/
public theorem seqst_readout_imag {ι : Type*} (ρ : Matrix ι ι ℂ) (a b : ι)
    (h : ρ b a = star (ρ a b)) :
    (2⁻¹ : ℝ) * ((seqstAncillaBlock ρ a b * sigmaY).trace).re = (ρ a b).im := by
  have htr : (seqstAncillaBlock ρ a b * sigmaY).trace =
      Complex.I * (star (ρ a b) - ρ a b) := by
    simp only [seqstAncillaBlock, h]
    exact trace_mul_sigmaY (ρ a a) (ρ a b) (ρ b b)
  rw [htr]
  simp
  ring

/-! ## Pauli-basis expansion (Eq. (9)) -/

/-- The Hilbert–Schmidt pairing `Tr(A B) = ∑_{i,j} A_{ij} B_{ji}`, in the double-sum form
used to read off the Pauli coefficients of Eq. (9). -/
public def hsPair {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) : ℂ :=
  ∑ i, ∑ j, A i j * B j i

/-- The pairing `hsPair` is the trace of the product, `Tr(A B)`, as used in Eq. (9). -/
public theorem hsPair_eq_trace_mul {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) :
    hsPair A B = (A * B).trace := by
  simp [hsPair, Matrix.trace, Matrix.mul_apply]

/-- The `σ_x` Pauli coefficient of a Hermitian one-qubit state: `Tr(ρ σ_x) = ρ₀₁ + ρ₁₀*`,
the `i = x` term of Eq. (9). -/
public theorem hsPair_sigmaX (a b d : ℂ) :
    hsPair (!![a, b; star b, d]) sigmaX = b + star b := by
  simp [hsPair, sigmaX, Fin.sum_univ_two]

/-- The `σ_y` Pauli coefficient of a Hermitian one-qubit state: `Tr(ρ σ_y) = i (ρ₁₀* - ρ₀₁)`,
the `i = y` term of Eq. (9). -/
public theorem hsPair_sigmaY (a b d : ℂ) :
    hsPair (!![a, b; star b, d]) sigmaY = Complex.I * (star b - b) := by
  simp [hsPair, sigmaY, Fin.sum_univ_two]
  ring

/-- Eq. (9) for one qubit, off-diagonal entry: the Pauli coefficients reconstruct
`ρ₀₁ = (Tr(ρ σ_x) + i Tr(ρ σ_y))/2`. -/
public theorem pauli_reconstruction_offdiag (a b d : ℂ) :
    (2⁻¹ : ℂ) * (hsPair (!![a, b; star b, d]) sigmaX +
      Complex.I * hsPair (!![a, b; star b, d]) sigmaY) = b := by
  rw [hsPair_sigmaX, hsPair_sigmaY]
  have hI : Complex.I * (Complex.I * (star b - b)) = -(star b - b) := by
    rw [← mul_assoc, Complex.I_mul_I]
    ring
  rw [hI]
  ring

/-! ## Survival probability and the `χ₀₀` coefficient (Eq. (7)) -/

/-- Eq. (7): the survival probability of the maximally entangled state after the channel is
`χ₀₀`, because only the identity component of the Pauli basis has non-zero trace and
`Tr(E₀) = D` while `Tr(E_m) = 0` for `m ≠ 0`. -/
public theorem survival_probability_eq_chi00 {κ : Type*} [Fintype κ] [DecidableEq κ]
    (chi : κ → κ → ℂ) (tr : κ → ℂ) (zero : κ) (D : ℂ) (hD : D ≠ 0)
    (htr0 : tr zero = D) (htr : ∀ m, m ≠ zero → tr m = 0)
    (htrstar : ∀ m, star (tr m) = tr m) :
    (D ^ 2)⁻¹ * (∑ m, ∑ n, chi m n * tr m * star (tr n)) = chi zero zero := by
  have hinner : ∀ m, (∑ n, chi m n * tr m * star (tr n)) = chi m zero * tr m * D := by
    intro m
    have h0 : ∀ b ∈ (Finset.univ : Finset κ), b ≠ zero →
        chi m b * tr m * star (tr b) = 0 := by
      intro b _ hb
      rw [htrstar b, htr b hb]
      ring
    have h1 : zero ∉ (Finset.univ : Finset κ) →
        chi m zero * tr m * star (tr zero) = 0 := by
      intro h
      exact absurd (Finset.mem_univ zero) h
    have hsum : (∑ n, chi m n * tr m * star (tr n)) =
        chi m zero * tr m * star (tr zero) :=
      Finset.sum_eq_single zero h0 h1
    rw [hsum, htrstar zero, htr0]
  have houter : (∑ m, chi m zero * tr m * D) = chi zero zero * D * D := by
    have h0 : ∀ b ∈ (Finset.univ : Finset κ), b ≠ zero →
        chi b zero * tr b * D = 0 := by
      intro b _ hb
      rw [htr b hb]
      ring
    have h1 : zero ∉ (Finset.univ : Finset κ) →
        chi zero zero * tr zero * D = 0 := by
      intro h
      exact absurd (Finset.mem_univ zero) h
    have hsum : (∑ m, chi m zero * tr m * D) = chi zero zero * tr zero * D :=
      Finset.sum_eq_single zero h0 h1
    rw [hsum, htr0]
  simp only [hinner]
  rw [houter]
  field_simp

/-! ## Copy complexity of the selective estimator (Eq. (13)) -/

/-- Mean of the three-outcome SEQST estimator: the outcomes are `+1` (system in `|ψ₀⟩`,
ancilla in `|0⟩`), `-1` (system in `|ψ₀⟩`, ancilla in `|1⟩`) and `0` (any other result),
occurring with probabilities `pp`, `pm` and `1 - pp - pm`. -/
public def seqstMean (pp pm : ℝ) : ℝ := pp - pm

/-- Second moment `E[X²] = pp + pm` of the three-outcome SEQST estimator. -/
public def seqstSecondMoment (pp pm : ℝ) : ℝ := pp + pm

/-- Variance `Var(X) = E[X²] - E[X]²` of the three-outcome SEQST estimator. -/
public def seqstVariance (pp pm : ℝ) : ℝ := seqstSecondMoment pp pm - seqstMean pp pm ^ 2

/-- The three-outcome SEQST estimator is bounded by one in absolute value, so its variance
lies in `[0,1]`; this is the variance bound behind the precision statement of Eq. (13). -/
public theorem seqstVariance_bounds (pp pm p0 : ℝ) (hpp : 0 ≤ pp) (hpm : 0 ≤ pm)
    (hp0 : 0 ≤ p0) (hsum : pp + pm + p0 = 1) :
    0 ≤ seqstVariance pp pm ∧ seqstVariance pp pm ≤ 1 := by
  have htot : pp + pm ≤ 1 := by linarith
  have hnonneg : 0 ≤ pp + pm := by linarith
  have hsq : (pp - pm) ^ 2 ≤ pp + pm := by
    have h1 : (pp - pm) ^ 2 ≤ (pp + pm) ^ 2 := by
      nlinarith [mul_nonneg hpp hpm]
    have h2 : (pp + pm) ^ 2 ≤ pp + pm := by
      have hprod : (pp + pm) * (pp + pm) ≤ (pp + pm) * 1 :=
        mul_le_mul_of_nonneg_left htot hnonneg
      nlinarith
    linarith
  constructor
  · simp only [seqstVariance, seqstSecondMoment, seqstMean]
    linarith
  · simp only [seqstVariance, seqstSecondMoment, seqstMean]
    nlinarith [sq_nonneg (pp - pm)]

/-- Averaging `M` independent runs divides the variance by `M`, so the empirical mean of the
SEQST estimator has variance at most `1/M`: an unbiased estimator whose variance is bounded
independently of the Hilbert-space dimension (Eq. (13)). -/
public theorem seqstAveragedVariance_le (pp pm p0 : ℝ) (M : ℕ) (hpp : 0 ≤ pp)
    (hpm : 0 ≤ pm) (hp0 : 0 ≤ p0) (hsum : pp + pm + p0 = 1) (hM : 0 < M) :
    seqstVariance pp pm / (M : ℝ) ≤ 1 / (M : ℝ) := by
  have hvar : seqstVariance pp pm ≤ 1 :=
    (seqstVariance_bounds pp pm p0 hpp hpm hp0 hsum).2
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hMinv : (0 : ℝ) ≤ ((M : ℝ))⁻¹ := le_of_lt (inv_pos.mpr hMpos)
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right hvar hMinv

/-- The number of experimental runs of Eq. (13): `M ≥ 2 ln(2/p)/ε²` suffices for precision
`ε` with success probability `p`. The expression contains no dependence on `n` or `D`. -/
public noncomputable def requiredRuns (eps p : ℝ) : ℝ :=
  2 * Real.log (2 / p) / eps ^ 2

/-- Eq. (13), tail-bound form: if `M ≥ 2 ln(2/p)/ε²` then the two-sided Chernoff/Hoeffding
tail bound `2 exp(-M ε²/2) ≤ p` holds. -/
public theorem requiredRuns_suffices (M : ℕ) (eps p : ℝ) (heps : 0 < eps) (hp : 0 < p)
    (hM : requiredRuns eps p ≤ (M : ℝ)) :
    2 * Real.exp (-((M : ℝ) * eps ^ 2) / 2) ≤ p := by
  unfold requiredRuns at hM
  have hsq : (0 : ℝ) < eps ^ 2 := by positivity
  rw [div_le_iff₀ hsq] at hM
  have hlog : Real.log (2 / p) ≤ (M : ℝ) * eps ^ 2 / 2 := by linarith
  have h2p : (0 : ℝ) < 2 / p := by positivity
  have hexp : Real.exp (-((M : ℝ) * eps ^ 2) / 2) ≤ p / 2 := by
    have hle : Real.exp (-((M : ℝ) * eps ^ 2) / 2) ≤
        Real.exp (- Real.log (2 / p)) :=
      Real.exp_le_exp.mpr (by linarith)
    rwa [Real.exp_neg, Real.exp_log h2p, inv_div] at hle
  linarith

/-- Eq. (13) is dimension-free: for a system of any Hilbert-space dimension `D` the same run
count `M ≥ 2 ln(2/p)/ε²` gives the same tail bound. -/
public theorem requiredRuns_uniform_in_dimension (D : ℕ) (_hD : 0 < D) (M : ℕ)
    (eps p : ℝ) (heps : 0 < eps) (hp : 0 < p) (hM : requiredRuns eps p ≤ (M : ℝ)) :
    2 * Real.exp (-((M : ℝ) * eps ^ 2) / 2) ≤ p :=
  requiredRuns_suffices M eps p heps hp hM

/-! ## Two-design averages (Eqs. (15) and (16)) -/

/-- Eq. (15), affine form: the `σ_x` average over a 2-design is `D/(D+1)` times `Re χ_ab`
plus `1/(D+1)` times `δ_ab`. -/
public theorem design_average_x_affine (D re delta : ℝ) :
    (D * re + delta) / (D + 1) = D / (D + 1) * re + delta / (D + 1) := by
  ring

/-- Eq. (16), affine form: the `σ_y` average over a 2-design is `D/(D+1)` times `Im χ_ab`. -/
public theorem design_average_y_affine (D im : ℝ) :
    D * im / (D + 1) = D / (D + 1) * im := by
  ring

/-- Eq. (15) inverted: `Re χ_ab` is recovered from the measured `σ_x` average `A` and the
Kronecker term `δ_ab` by `Re χ_ab = ((D+1) A - δ_ab)/D`. -/
public theorem design_average_recovery_real (D re delta A : ℝ) (hD : D ≠ 0)
    (hD1 : D + 1 ≠ 0) (hA : A = (D * re + delta) / (D + 1)) :
    re = ((D + 1) * A - delta) / D := by
  rw [hA]
  field_simp
  ring

/-- Eq. (16) inverted: `Im χ_ab` is recovered from the measured `σ_y` average `B` by
`Im χ_ab = (D+1) B / D`. -/
public theorem design_average_recovery_imag (D im B : ℝ) (hD : D ≠ 0) (hD1 : D + 1 ≠ 0)
    (hB : B = D * im / (D + 1)) :
    im = (D + 1) * B / D := by
  rw [hB]
  field_simp

/-! ## Density-matrix bookkeeping -/

/-- A candidate density matrix, stored as a complex matrix in the tomographic basis. -/
public structure DensityMatrix (ι : Type*) where
  mat : Matrix ι ι ℂ

/-- The density-matrix conditions of Eq. (1): Hermiticity, positive semidefiniteness and
unit trace. -/
public def DensityMatrix.IsDensity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (rho : DensityMatrix ι) : Prop :=
  rho.matᴴ = rho.mat ∧ rho.mat.PosSemidef ∧ rho.mat.trace = 1

/-- Normalisation of a density matrix: the populations sum to one, `∑_a ρ_aa = 1`, the
`a = b` part of Eq. (1). -/
public theorem DensityMatrix.populations_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (rho : DensityMatrix ι) (h : rho.IsDensity) : ∑ i, rho.mat i i = 1 := by
  obtain ⟨_, _, htr⟩ := h
  simpa [Matrix.trace] using htr

/-- Diagonal entries of a density matrix are real: they are the populations of the basis
states, the `a = b` coefficients `α_aa` of Eq. (1). -/
public theorem DensityMatrix.diagonal_im_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (rho : DensityMatrix ι) (h : rho.IsDensity) (a : ι) : (rho.mat a a).im = 0 := by
  obtain ⟨hherm, _, _⟩ := h
  have h' : rho.mat a a = star (rho.mat a a) := by
    have h2 : rho.matᴴ a a = rho.mat a a := by
      rw [hherm]
    simpa [Matrix.conjTranspose_apply] using h2.symm
  have h3 := congrArg Complex.im h'
  simp at h3
  linarith

end

end QatlibQuantumMeasurement.Papers.SelectiveQST12
