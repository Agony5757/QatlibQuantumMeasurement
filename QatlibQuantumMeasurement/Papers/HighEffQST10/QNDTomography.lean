module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

namespace QatlibQuantumMeasurement.Papers.HighEffQST10

set_option autoImplicit false

@[expose] public section

/-! # High-efficiency tomographic reconstruction of quantum states (arXiv:1009.4252v1)

Algebraic identities underlying the QND tomographic scheme of Huang, Wei and Oh: the
empty-cavity Lorentzian transmission (Eq. (9)), the Bloch parametrization of a single-qubit
density matrix (Eqs. (14)-(15)), the reconstruction identities obtained after the `Ux1` and
`Uy1` rotations (Eqs. (16)-(17)), Pauli norm/variance formulas, and the counting comparison
between the QND scheme and the destructively projective (DP) scheme. -/

/-- Bloch vector `(rx, ry, rz)` of a single-qubit state, Eq. (15). -/
public structure BlochVector where
  /-- `x` component of the Bloch vector. -/
  rx : ℝ
  /-- `y` component of the Bloch vector. -/
  ry : ℝ
  /-- `z` component of the Bloch vector. -/
  rz : ℝ

/-- `(0,0)` entry `ρ00 = (1 + rz) / 2` of the Bloch-parametrized density matrix, Eq. (15). -/
public noncomputable def rho00 (r : BlochVector) : ℝ := (1 + r.rz) / 2

/-- `(1,1)` entry `ρ11 = (1 - rz) / 2` of the Bloch-parametrized density matrix, Eq. (15). -/
public noncomputable def rho11 (r : BlochVector) : ℝ := (1 - r.rz) / 2

/-- Real part `rx / 2` of the `(0,1)` entry `ρ01 = (rx - i ry) / 2`, Eq. (15). -/
public noncomputable def rho01re (r : BlochVector) : ℝ := r.rx / 2

/-- Imaginary part `-ry / 2` of the `(0,1)` entry `ρ01 = (rx - i ry) / 2`, Eq. (15). -/
public noncomputable def rho01im (r : BlochVector) : ℝ := -(r.ry / 2)

/-- Real part of the `(1,0)` entry `ρ10 = (rx + i ry) / 2`, Eq. (15). -/
public noncomputable def rho10re (r : BlochVector) : ℝ := r.rx / 2

/-- Imaginary part of the `(1,0)` entry `ρ10 = (rx + i ry) / 2`, Eq. (15). -/
public noncomputable def rho10im (r : BlochVector) : ℝ := r.ry / 2

/-- `(0,0)` entry `(1 - ry) / 2` of `ρ1' = Ux1 ρ1 Ux1†`, Eq. (16). -/
public noncomputable def rhoX00 (r : BlochVector) : ℝ := (1 - r.ry) / 2

/-- `(1,1)` entry `(1 + ry) / 2` of `ρ1' = Ux1 ρ1 Ux1†`, Eq. (16). -/
public noncomputable def rhoX11 (r : BlochVector) : ℝ := (1 + r.ry) / 2

/-- Real part `rx / 2` of the `(0,1)` entry of `ρ1'`, Eq. (16). -/
public noncomputable def rhoX01re (r : BlochVector) : ℝ := r.rx / 2

/-- Imaginary part `-rz / 2` of the `(0,1)` entry of `ρ1'`, Eq. (16). -/
public noncomputable def rhoX01im (r : BlochVector) : ℝ := -(r.rz / 2)

/-- `(0,0)` entry `(1 + rx) / 2` of `ρ1'' = Uy1 ρ1 Uy1†`, Eq. (17). -/
public noncomputable def rhoY00 (r : BlochVector) : ℝ := (1 + r.rx) / 2

/-- `(1,1)` entry `(1 - rx) / 2` of `ρ1'' = Uy1 ρ1 Uy1†`, Eq. (17). -/
public noncomputable def rhoY11 (r : BlochVector) : ℝ := (1 - r.rx) / 2

/-- Real part `-rz / 2` of the `(0,1)` entry of `ρ1''`, Eq. (17). -/
public noncomputable def rhoY01re (r : BlochVector) : ℝ := -(r.rz / 2)

/-- Imaginary part `-ry / 2` of the `(0,1)` entry of `ρ1''`, Eq. (17). -/
public noncomputable def rhoY01im (r : BlochVector) : ℝ := -(r.ry / 2)

/-- Eq. (14)-(15): the single-qubit density matrix `ρ1 = (1/2)(I + Σ ri σi)` in matrix form,
with `ρ01 = (rx - i ry) / 2` and `ρ10 = (rx + i ry) / 2`. -/
public noncomputable def blochState (r : BlochVector) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j =>
    if i = 0 ∧ j = 0 then (1 + (r.rz : ℂ)) / 2
    else if i = 0 ∧ j = 1 then ((r.rx : ℂ) - Complex.I * (r.ry : ℂ)) / 2
    else if i = 1 ∧ j = 0 then ((r.rx : ℂ) + Complex.I * (r.ry : ℂ)) / 2
    else (1 - (r.rz : ℂ)) / 2

/-- Eq. (9): steady-state mean photon number `⟨a†a⟩_ss` of a driven empty cavity,
`ǫ^2 / ((ωd - ωr)^2 + (κ/2)^2)`. -/
public noncomputable def emptyCavityPhotonNumber (wd wr kappa eps : ℝ) : ℝ :=
  eps ^ 2 / ((wd - wr) ^ 2 + (kappa / 2) ^ 2)

/-- Variance `1 - m^2` of a Pauli observable with mean `m`, using `σ^2 = 1`. -/
public noncomputable def pauliVariance (m : ℝ) : ℝ := 1 - m ^ 2

/-- Number of real parameters `d^2 - 1` of a `d`-dimensional density matrix, Sec. III B. -/
public def densityMatrixParameters (d : ℕ) : ℕ := d ^ 2 - 1

/-- Number of QND measurement kinds used for a single-qubit state, Sec. III B. -/
public def singleQubitQNDKinds : ℕ := 3

/-- Number of QND measurement kinds used for a two-qubit state, Sec. IV. -/
public def twoQubitQNDKinds : ℕ := 6

/-- Number of destructively projective (DP) measurement kinds needed for a two-qubit state. -/
public def twoQubitDPKinds : ℕ := 15

/-- Sec. III B: the measured populations `|β0|^2, |β1|^2` invert to `rz = p0 - p1 = 2 p0 - 1`. -/
public theorem rz_from_populations (p0 p1 : ℝ) (h : p0 + p1 = 1) :
    p0 - p1 = 2 * p0 - 1 := by
  linarith

/-- Eq. (15): the Bloch-parametrized density matrix has unit trace, `ρ00 + ρ11 = 1`. -/
public theorem bloch_trace_one (r : BlochVector) : rho00 r + rho11 r = 1 := by
  unfold rho00 rho11
  ring

/-- Eq. (15): the real parts of the off-diagonal entries agree, `Re ρ10 = Re ρ01`. -/
public theorem bloch_hermitian_re (r : BlochVector) : rho10re r = rho01re r := by
  unfold rho10re rho01re
  ring

/-- Eq. (15): the imaginary parts of the off-diagonal entries are conjugate,
`Im ρ10 = - Im ρ01`. -/
public theorem bloch_hermitian_im (r : BlochVector) : rho10im r = - rho01im r := by
  unfold rho10im rho01im
  ring

/-- Sec. III B: the `z` component is reconstructed from the measured diagonal populations,
`rz = ρ00 - ρ11`. -/
public theorem rz_from_diagonal (r : BlochVector) : rho00 r - rho11 r = r.rz := by
  unfold rho00 rho11
  ring

/-- Eq. (15): the `x` component is reconstructed from the real part of the coherences,
`rx = 2 Re ρ01 = ρ01re + ρ10re`. -/
public theorem rx_from_offdiagonal (r : BlochVector) : rho01re r + rho10re r = r.rx := by
  unfold rho01re rho10re
  ring

/-- Eq. (15): the `y` component is reconstructed from the imaginary part of the coherences,
`ry = ρ10im - ρ01im`. -/
public theorem ry_from_offdiagonal (r : BlochVector) : rho10im r - rho01im r = r.ry := by
  unfold rho10im rho01im
  ring

/-- Eq. (15): Hilbert-Schmidt norm (purity) formula,
`Tr ρ1^2 = ρ00^2 + ρ11^2 + 2 (Re ρ01)^2 + 2 (Im ρ01)^2 = (1 + rx^2 + ry^2 + rz^2) / 2`. -/
public theorem bloch_purity (r : BlochVector) :
    rho00 r ^ 2 + rho11 r ^ 2 + 2 * (rho01re r ^ 2 + rho01im r ^ 2)
      = (1 + (r.rx ^ 2 + r.ry ^ 2 + r.rz ^ 2)) / 2 := by
  unfold rho00 rho11 rho01re rho01im
  ring

/-- Eq. (15): determinant formula `det ρ1 = (1 - rx^2 - ry^2 - rz^2) / 4`. -/
public theorem bloch_det (r : BlochVector) :
    rho00 r * rho11 r - (rho01re r ^ 2 + rho01im r ^ 2)
      = (1 - (r.rx ^ 2 + r.ry ^ 2 + r.rz ^ 2)) / 4 := by
  unfold rho00 rho11 rho01re rho01im
  ring

/-- Eq. (15): for a pure state, `rx^2 + ry^2 + rz^2 = 1`, the purity saturates at one. -/
public theorem bloch_pure_purity (r : BlochVector)
    (h : r.rx ^ 2 + r.ry ^ 2 + r.rz ^ 2 = 1) :
    rho00 r ^ 2 + rho11 r ^ 2 + 2 * (rho01re r ^ 2 + rho01im r ^ 2) = 1 := by
  rw [bloch_purity r, h]
  norm_num

/-- Eq. (15): positivity of the diagonal entry `ρ00` when `rz ≥ -1`. -/
public theorem rho00_nonneg (r : BlochVector) (h : -1 ≤ r.rz) : 0 ≤ rho00 r := by
  unfold rho00
  linarith

/-- Eq. (15): positivity of the diagonal entry `ρ11` when `rz ≤ 1`. -/
public theorem rho11_nonneg (r : BlochVector) (h : r.rz ≤ 1) : 0 ≤ rho11 r := by
  unfold rho11
  linarith

/-- Eq. (16): after `Ux1` the `y` component is read off the diagonal,
`ry = ρ'_11 - ρ'_00`. -/
public theorem ry_from_rotated_diagonal (r : BlochVector) :
    rhoX11 r - rhoX00 r = r.ry := by
  unfold rhoX11 rhoX00
  ring

/-- Eq. (16): after `Ux1` the `z` component sits in the rotated coherence,
`rz = -2 Im ρ'_01`. -/
public theorem rz_from_rotated_imag (r : BlochVector) :
    -2 * rhoX01im r = r.rz := by
  unfold rhoX01im
  ring

/-- Eq. (16): the `Ux1` rotation preserves the trace, `ρ'_00 + ρ'_11 = 1`. -/
public theorem rhoX_trace_one (r : BlochVector) : rhoX00 r + rhoX11 r = 1 := by
  unfold rhoX00 rhoX11
  ring

/-- Eq. (16): the `Ux1` rotation preserves the purity,
`Tr ρ'^2 = (1 + rx^2 + ry^2 + rz^2) / 2`. -/
public theorem rhoX_purity (r : BlochVector) :
    rhoX00 r ^ 2 + rhoX11 r ^ 2 + 2 * (rhoX01re r ^ 2 + rhoX01im r ^ 2)
      = (1 + (r.rx ^ 2 + r.ry ^ 2 + r.rz ^ 2)) / 2 := by
  unfold rhoX00 rhoX11 rhoX01re rhoX01im
  ring

/-- Eq. (17): after `Uy1` the `x` component is read off the diagonal,
`rx = ρ''_00 - ρ''_11`. -/
public theorem rx_from_rotated_diagonal (r : BlochVector) :
    rhoY00 r - rhoY11 r = r.rx := by
  unfold rhoY00 rhoY11
  ring

/-- Eq. (17): after `Uy1` the `y` component sits in the rotated coherence,
`ry = -2 Im ρ''_01`. -/
public theorem ry_from_rotated_imag (r : BlochVector) :
    -2 * rhoY01im r = r.ry := by
  unfold rhoY01im
  ring

/-- Eq. (17): the `Uy1` rotation preserves the trace, `ρ''_00 + ρ''_11 = 1`. -/
public theorem rhoY_trace_one (r : BlochVector) : rhoY00 r + rhoY11 r = 1 := by
  unfold rhoY00 rhoY11
  ring

/-- Eq. (17): the `Uy1` rotation preserves the purity,
`Tr ρ''^2 = (1 + rx^2 + ry^2 + rz^2) / 2`. -/
public theorem rhoY_purity (r : BlochVector) :
    rhoY00 r ^ 2 + rhoY11 r ^ 2 + 2 * (rhoY01re r ^ 2 + rhoY01im r ^ 2)
      = (1 + (r.rx ^ 2 + r.ry ^ 2 + r.rz ^ 2)) / 2 := by
  unfold rhoY00 rhoY11 rhoY01re rhoY01im
  ring

/-- Eq. (15): the `(0,0)` entry of the reconstructed operator `ρ1`. -/
public theorem blochState_apply_zero_zero (r : BlochVector) :
    blochState r 0 0 = (1 + (r.rz : ℂ)) / 2 := by
  simp [blochState]

/-- Eq. (15): the `(0,1)` entry `ρ01 = (rx - i ry) / 2` of the reconstructed operator. -/
public theorem blochState_apply_zero_one (r : BlochVector) :
    blochState r 0 1 = ((r.rx : ℂ) - Complex.I * (r.ry : ℂ)) / 2 := by
  simp [blochState]

/-- Eq. (15): the `(1,0)` entry `ρ10 = (rx + i ry) / 2` of the reconstructed operator. -/
public theorem blochState_apply_one_zero (r : BlochVector) :
    blochState r 1 0 = ((r.rx : ℂ) + Complex.I * (r.ry : ℂ)) / 2 := by
  simp [blochState]

/-- Eq. (15): the `(1,1)` entry of the reconstructed operator `ρ1`. -/
public theorem blochState_apply_one_one (r : BlochVector) :
    blochState r 1 1 = (1 - (r.rz : ℂ)) / 2 := by
  simp [blochState]

/-- Eq. (15): the reconstructed operator has unit trace, `Tr ρ1 = 1`. -/
public theorem blochState_trace (r : BlochVector) : Matrix.trace (blochState r) = 1 := by
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, blochState_apply_zero_zero,
    blochState_apply_one_one]
  ring

/-- Eq. (9): the empty-cavity transmission is nonnegative. -/
public theorem emptyCavityPhotonNumber_nonneg (wd wr kappa eps : ℝ) :
    0 ≤ emptyCavityPhotonNumber wd wr kappa eps := by
  unfold emptyCavityPhotonNumber
  apply div_nonneg
  · positivity
  · positivity

/-- Eq. (9): on resonance `ωd = ωr` the transmission equals `ǫ^2 / (κ/2)^2`. -/
public theorem emptyCavityPhotonNumber_resonance (wr kappa eps : ℝ) :
    emptyCavityPhotonNumber wr wr kappa eps = eps ^ 2 / (kappa / 2) ^ 2 := by
  simp [emptyCavityPhotonNumber]

/-- Eq. (15): a Pauli variance `1 - m^2` is nonnegative for a physical mean `-1 ≤ m ≤ 1`. -/
public theorem pauliVariance_nonneg (m : ℝ) (h : -1 ≤ m ∧ m ≤ 1) :
    0 ≤ pauliVariance m := by
  have h1 : (0 : ℝ) ≤ 1 - m := by linarith [h.1]
  have h2 : (0 : ℝ) ≤ 1 + m := by linarith [h.2]
  have h3 : (0 : ℝ) ≤ (1 - m) * (1 + m) := mul_nonneg h1 h2
  unfold pauliVariance
  nlinarith [h3]

/-- Eq. (15): a Pauli variance is bounded by one, `1 - m^2 ≤ 1`. -/
public theorem pauliVariance_le_one (m : ℝ) : pauliVariance m ≤ 1 := by
  unfold pauliVariance
  nlinarith [sq_nonneg m]

/-- Eq. (15): the three Pauli variances sum to `3 - (rx^2 + ry^2 + rz^2)`. -/
public theorem sum_pauli_variances (r : BlochVector) :
    pauliVariance r.rx + pauliVariance r.ry + pauliVariance r.rz
      = 3 - (r.rx ^ 2 + r.ry ^ 2 + r.rz ^ 2) := by
  unfold pauliVariance
  ring

/-- Eq. (15): for a pure state the three Pauli variances sum to two. -/
public theorem sum_pauli_variances_pure (r : BlochVector)
    (h : r.rx ^ 2 + r.ry ^ 2 + r.rz ^ 2 = 1) :
    pauliVariance r.rx + pauliVariance r.ry + pauliVariance r.rz = 2 := by
  rw [sum_pauli_variances r, h]
  norm_num

/-- Sec. III B: a single-qubit density matrix is fixed by `2^2 - 1 = 3` real parameters. -/
public theorem densityMatrixParameters_two : densityMatrixParameters 2 = 3 := by
  norm_num [densityMatrixParameters]

/-- Sec. IV: a two-qubit density matrix has `4^2 - 1 = 15` real parameters. -/
public theorem densityMatrixParameters_four : densityMatrixParameters 4 = 15 := by
  norm_num [densityMatrixParameters]

/-- Sec. III B: for one qubit the QND scheme needs three kinds, matching the three real
parameters of the density matrix, so there is no efficiency gain. -/
public theorem singleQubit_no_gain : singleQubitQNDKinds = densityMatrixParameters 2 := by
  norm_num [singleQubitQNDKinds, densityMatrixParameters]

/-- Sec. IV: the QND proposal needs fewer measurement kinds than the DP scheme, `6 < 15`. -/
public theorem twoQubit_efficiency : twoQubitQNDKinds < twoQubitDPKinds := by
  norm_num [twoQubitQNDKinds, twoQubitDPKinds]

/-- Sec. IV: the QND proposal saves nine measurement kinds for two qubits, `15 - 6 = 9`. -/
public theorem twoQubit_saving : twoQubitDPKinds - twoQubitQNDKinds = 9 := by
  norm_num [twoQubitQNDKinds, twoQubitDPKinds]

/-- Sec. IV: each QND measurement kind fixes `d - 1` diagonal parameters, and `d + 1` kinds
cover the `d^2 - 1` real parameters, i.e. `(d - 1) * (d + 1) = d^2 - 1`. -/
public theorem parameters_per_kind (d : ℝ) : (d - 1) * (d + 1) = d ^ 2 - 1 := by
  ring

/-- Efficiency comparison: for `d ≥ 3` and `m > 0` the QND sampling cost `(d + 1) * m` is
strictly below the DP cost `(d^2 - 1) * m`, with `d = 2^N` for `N ≥ 2` qubits. -/
public theorem sampling_cost_comparison (d m : ℝ) (hd : 3 ≤ d) (hm : 0 < m) :
    (d + 1) * m < (d ^ 2 - 1) * m := by
  have h1 : (0 : ℝ) < d - 2 := by linarith
  have h2 : (0 : ℝ) < d + 1 := by linarith
  have hprod : (0 : ℝ) < (d - 2) * (d + 1) := mul_pos h1 h2
  have hdiff : d ^ 2 - 1 - (d + 1) = (d - 2) * (d + 1) := by ring
  have hlt : d + 1 < d ^ 2 - 1 := by nlinarith [hprod, hdiff]
  exact mul_lt_mul_of_pos_right hlt hm

/-- Sec. III B worked example: `rx = 0.6`, `ry = 0.5`, `rz = 0.6` give `ρ00 = 0.8`,
`ρ11 = 0.2`, `Re ρ01 = 0.3` and `Im ρ01 = -0.25`, i.e.
`ρ1 = 0.8 |0⟩⟨0| + (0.3 - 0.25 i) |0⟩⟨1| + (0.3 + 0.25 i) |1⟩⟨0| + 0.2 |1⟩⟨1|`. -/
public theorem example_bloch_entries :
    rho00 ⟨3 / 5, 1 / 2, 3 / 5⟩ = 4 / 5 ∧
    rho11 ⟨3 / 5, 1 / 2, 3 / 5⟩ = 1 / 5 ∧
    rho01re ⟨3 / 5, 1 / 2, 3 / 5⟩ = 3 / 10 ∧
    rho01im ⟨3 / 5, 1 / 2, 3 / 5⟩ = -(1 / 4) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [rho00, rho11, rho01re, rho01im]

end
