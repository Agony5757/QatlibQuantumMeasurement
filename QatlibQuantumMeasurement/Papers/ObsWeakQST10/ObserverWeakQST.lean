module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.ObsWeakQST10

/-! ## Pauli matrices

The two-level system of Section 2 of Leghtas--Mirrahimi--Rouchon,
arXiv:1007.3911v1, is described by the Pauli matrices.  All matrix
identities below are stated for the fixed dimension `Fin 2`. -/

/-- The Pauli matrix `σx`. -/
public def sigmaX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- The Pauli matrix `σy`. -/
public def sigmaY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]

/-- The Pauli matrix `σz`. -/
public def sigmaZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-! ## Auxiliary scalar identities for the imaginary unit -/

/-- Auxiliary scalar identity `(-i) * i = 1`, used in the Pauli algebra of Section 2. -/
public theorem neg_I_mul_I : (-Complex.I) * Complex.I = 1 := by
  rw [neg_mul Complex.I Complex.I, Complex.I_mul_I]
  ring

/-- Auxiliary scalar identity `i * (-i) = 1`, used in the Pauli algebra of Section 2. -/
public theorem I_mul_neg_I : Complex.I * (-Complex.I) = 1 := by
  rw [mul_neg Complex.I Complex.I, Complex.I_mul_I]
  ring

/-- Auxiliary scalar identity `(-i) * (-i) = -1`, used in the Pauli algebra of Section 2. -/
public theorem neg_I_mul_neg_I : (-Complex.I) * (-Complex.I) = -1 := by
  rw [neg_mul_neg, Complex.I_mul_I]

/-! ## Pauli algebra -/

/-- Pauli algebra: `σx * σx = 1`. -/
public theorem sigmaX_mul_sigmaX : sigmaX * sigmaX = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sigmaX, Matrix.mul_apply, Fin.sum_univ_two]

/-- Pauli algebra: `σy * σy = 1`. -/
public theorem sigmaY_mul_sigmaY : sigmaY * sigmaY = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sigmaY, Matrix.mul_apply, Fin.sum_univ_two]

/-- Pauli algebra: `σz * σz = 1`. -/
public theorem sigmaZ_mul_sigmaZ : sigmaZ * sigmaZ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sigmaZ, Matrix.mul_apply, Fin.sum_univ_two]

/-- Pauli algebra: `σx * σy = i σz`. -/
public theorem sigmaX_mul_sigmaY : sigmaX * sigmaY = Complex.I • sigmaZ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sigmaX, sigmaY, sigmaZ, Matrix.mul_apply, Matrix.smul_apply, Fin.sum_univ_two]

/-- Pauli algebra: `σy * σx = -i σz`. -/
public theorem sigmaY_mul_sigmaX : sigmaY * sigmaX = (-Complex.I) • sigmaZ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sigmaX, sigmaY, sigmaZ, Matrix.mul_apply, Matrix.smul_apply, Fin.sum_univ_two]

/-- Pauli algebra: `σz * σx = i σy`. -/
public theorem sigmaZ_mul_sigmaX : sigmaZ * sigmaX = Complex.I • sigmaY := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sigmaX, sigmaY, sigmaZ, Matrix.mul_apply, Matrix.smul_apply, Fin.sum_univ_two,
      Complex.I_mul_I]

/-- Pauli algebra: `σx * σz = -i σy`. -/
public theorem sigmaX_mul_sigmaZ : sigmaX * sigmaZ = (-Complex.I) • sigmaY := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sigmaX, sigmaY, sigmaZ, Matrix.mul_apply, Matrix.smul_apply, Fin.sum_univ_two]

/-- Pauli algebra: `σy * σz = i σx`. -/
public theorem sigmaY_mul_sigmaZ : sigmaY * sigmaZ = Complex.I • sigmaX := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sigmaX, sigmaY, sigmaZ, Matrix.mul_apply, Matrix.smul_apply, Fin.sum_univ_two]

/-- Pauli algebra: `σz * σy = -i σx`. -/
public theorem sigmaZ_mul_sigmaY : sigmaZ * sigmaY = (-Complex.I) • sigmaX := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sigmaX, sigmaY, sigmaZ, Matrix.mul_apply, Matrix.smul_apply, Fin.sum_univ_two]

/-! ## Trace identities for the Pauli matrices -/

/-- `σx` is traceless. -/
public theorem trace_sigmaX : sigmaX.trace = 0 := by
  simp [sigmaX, Matrix.trace, Fin.sum_univ_two]

/-- `σy` is traceless. -/
public theorem trace_sigmaY : sigmaY.trace = 0 := by
  simp [sigmaY, Matrix.trace, Fin.sum_univ_two]

/-- `σz` is traceless. -/
public theorem trace_sigmaZ : sigmaZ.trace = 0 := by
  simp [sigmaZ, Matrix.trace, Fin.sum_univ_two]

/-- Pauli orthogonality: `Tr(σx * σx) = 2`. -/
public theorem trace_sigmaX_mul_sigmaX : (sigmaX * sigmaX).trace = 2 := by
  simp [sigmaX, Matrix.trace, Fin.sum_univ_two]; ring

/-- Pauli orthogonality: `Tr(σy * σy) = 2`. -/
public theorem trace_sigmaY_mul_sigmaY : (sigmaY * sigmaY).trace = 2 := by
  simp [sigmaY, Matrix.trace, Fin.sum_univ_two]; ring

/-- Pauli orthogonality: `Tr(σz * σz) = 2`. -/
public theorem trace_sigmaZ_mul_sigmaZ : (sigmaZ * sigmaZ).trace = 2 := by
  simp [sigmaZ, Matrix.trace, Fin.sum_univ_two]; ring

/-- Pauli orthogonality: `Tr(σx * σy) = 0`. -/
public theorem trace_sigmaX_mul_sigmaY : (sigmaX * sigmaY).trace = 0 := by
  simp [sigmaX, sigmaY, Matrix.trace, Fin.sum_univ_two]

/-- Pauli orthogonality: `Tr(σy * σz) = 0`. -/
public theorem trace_sigmaY_mul_sigmaZ : (sigmaY * sigmaZ).trace = 0 := by
  simp [sigmaY, sigmaZ, Matrix.trace, Fin.sum_univ_two]

/-- Pauli orthogonality: `Tr(σz * σx) = 0`. -/
public theorem trace_sigmaZ_mul_sigmaX : (sigmaZ * sigmaX).trace = 0 := by
  simp [sigmaZ, sigmaX, Matrix.trace, Fin.sum_univ_two]

/-! ## Trace preservation of the observer terms -/

/-- The commutator term of (1) is traceless: `Tr([H, A]) = 0`. -/
public theorem trace_commutator (H A : Matrix (Fin 2) (Fin 2) ℂ) :
    (H * A - A * H).trace = 0 := by
  rw [Matrix.trace_sub, Matrix.trace_mul_comm H A, sub_self]

/-- The dissipator of (1) preserves the trace: `Tr(σz A σz) = Tr A`. -/
public theorem trace_sigmaZ_mul_mul_sigmaZ (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (sigmaZ * A * sigmaZ).trace = A.trace := by
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm sigmaZ (A * sigmaZ), Matrix.mul_assoc,
    sigmaZ_mul_sigmaZ, Matrix.mul_one]

/-- The dissipator `A ↦ σz A σz - A` is traceless, the trace part of Remark 1. -/
public theorem trace_dissipator (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (sigmaZ * A * sigmaZ - A).trace = 0 := by
  rw [Matrix.trace_sub, trace_sigmaZ_mul_mul_sigmaZ, sub_self]

/-- The feedback term `Z σz` of (3) is traceless. -/
public theorem trace_feedback (Z : ℂ) : (Z • sigmaZ).trace = 0 := by
  simp [sigmaZ, Matrix.trace, Fin.sum_univ_two]

/-! ## Bloch parametrization and reconstruction identities -/

/-- Bloch parametrization of a two-level density matrix, used to read off (2). -/
public noncomputable def blochState (x y z : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((1 : ℂ) + (z : ℂ)) / 2, (((x : ℂ) - Complex.I * (y : ℂ)) / 2);
     (((x : ℂ) + Complex.I * (y : ℂ)) / 2), ((1 : ℂ) - (z : ℂ)) / 2]

/-- The Bloch matrix has trace one. -/
public theorem trace_blochState (x y z : ℝ) : (blochState x y z).trace = 1 := by
  simp [blochState, Matrix.trace, Fin.sum_univ_two]; ring

/-- Measurement identity (2): `Tr(σz ρ) = z` for the Bloch matrix. -/
public theorem trace_sigmaZ_mul_blochState (x y z : ℝ) :
    (sigmaZ * blochState x y z).trace = (z : ℂ) := by
  simp [sigmaZ, blochState, Matrix.trace, Fin.sum_univ_two]; ring

/-- Bloch reconstruction of the `x` coordinate: `Tr(σx ρ) = x`. -/
public theorem trace_sigmaX_mul_blochState (x y z : ℝ) :
    (sigmaX * blochState x y z).trace = (x : ℂ) := by
  simp [sigmaX, blochState, Matrix.trace, Fin.sum_univ_two]; ring

/-- Bloch reconstruction of the `y` coordinate: `Tr(σy ρ) = y`. -/
public theorem trace_sigmaY_mul_blochState (x y z : ℝ) :
    (sigmaY * blochState x y z).trace = (y : ℂ) := by
  simp [sigmaY, blochState, Matrix.trace, Fin.sum_univ_two]
  ring_nf
  simp [pow_two, Complex.I_mul_I]

/-! ## Traceless Bloch matrices and the Lyapunov function -/

/-- The traceless Bloch matrix `A = (x σx + y σy + z σz)/2`. -/
public noncomputable def tracelessBloch (x y z : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(z : ℂ) / 2, (((x : ℂ) - Complex.I * (y : ℂ)) / 2);
     (((x : ℂ) + Complex.I * (y : ℂ)) / 2), (-(z : ℂ) / 2)]

/-- `Tr A = 0` for the traceless Bloch matrix. -/
public theorem trace_tracelessBloch (x y z : ℝ) : (tracelessBloch x y z).trace = 0 := by
  simp [tracelessBloch, Matrix.trace, Fin.sum_univ_two]; ring

/-- The Lyapunov function `V = Tr(A²)` of (5) on traceless Bloch matrices. -/
public noncomputable def lyapunovValue (x y z : ℝ) : ℝ :=
  (x * x + y * y + z * z) / 2

/-- `V` is positive definite: `V(x,y,z) ≥ 0`. -/
public theorem lyapunovValue_nonneg (x y z : ℝ) : 0 ≤ lyapunovValue x y z := by
  unfold lyapunovValue
  have h : 0 ≤ x * x + y * y + z * z := by
    linarith [mul_self_nonneg x, mul_self_nonneg y, mul_self_nonneg z]
  linarith

/-- Bilinear trace formula `Tr(A A') = (x x' + y y' + z z')/2` for traceless Bloch matrices. -/
public theorem trace_traceless_mul_traceless (x y z x2 y2 z2 : ℝ) :
    (tracelessBloch x y z * tracelessBloch x2 y2 z2).trace
      = (((x : ℂ) * (x2 : ℂ) + (y : ℂ) * (y2 : ℂ) + (z : ℂ) * (z2 : ℂ)) / 2) := by
  simp [tracelessBloch, Matrix.trace, Fin.sum_univ_two]
  ring_nf
  simp [pow_two, Complex.I_mul_I]
  ring

/-- `Tr(A²) = (x² + y² + z²)/2` for the traceless Bloch matrix, cf. (5). -/
public theorem trace_tracelessBloch_sq (x y z : ℝ) :
    (tracelessBloch x y z * tracelessBloch x y z).trace
      = (((x : ℂ) * (x : ℂ) + (y : ℂ) * (y : ℂ) + (z : ℂ) * (z : ℂ)) / 2) := by
  simpa using trace_traceless_mul_traceless x y z x y z

/-- The complex trace of `A²` is the real Lyapunov value `V`. -/
public theorem trace_tracelessBloch_sq_eq_lyapunov (x y z : ℝ) :
    (tracelessBloch x y z * tracelessBloch x y z).trace
      = ((lyapunovValue x y z : ℝ) : ℂ) := by
  rw [trace_tracelessBloch_sq]
  unfold lyapunovValue
  simp

/-- `Tr(σz A) = z` for the traceless Bloch matrix, the `Z` of (5). -/
public theorem trace_sigmaZ_mul_tracelessBloch (x y z : ℝ) :
    (sigmaZ * tracelessBloch x y z).trace = (z : ℂ) := by
  simp [sigmaZ, tracelessBloch, Matrix.trace, Fin.sum_univ_two]; ring

/-- `Tr(σz A σz A) = (z² - x² - y²)/2` for the traceless Bloch matrix. -/
public theorem trace_sigmaZ_mul_traceless_mul_sigmaZ_mul_self (x y z : ℝ) :
    ((sigmaZ * tracelessBloch x y z * sigmaZ) * tracelessBloch x y z).trace
      = (((z : ℂ) * (z : ℂ) - (x : ℂ) * (x : ℂ) - (y : ℂ) * (y : ℂ)) / 2) := by
  simp [sigmaZ, tracelessBloch, Matrix.trace, Fin.sum_univ_two]
  ring_nf
  simp [pow_two, Complex.I_mul_I]
  ring

/-- Lyapunov trace identity behind (6)-(7): `Tr(σz A σz A) + Tr(A²) = (Tr(σz A))²`. -/
public theorem lyapunov_identity (x y z : ℝ) :
    ((sigmaZ * tracelessBloch x y z * sigmaZ) * tracelessBloch x y z).trace
      + (tracelessBloch x y z * tracelessBloch x y z).trace
      = (sigmaZ * tracelessBloch x y z).trace * (sigmaZ * tracelessBloch x y z).trace := by
  rw [trace_sigmaZ_mul_traceless_mul_sigmaZ_mul_self, trace_tracelessBloch_sq,
    trace_sigmaZ_mul_tracelessBloch]
  ring

/-- Equation (6): the forward Lyapunov rate equals `-4 Gamma V - 2 gamma Z²`. -/
public theorem forward_lyapunov_rate (Gamma gamma x y z : ℝ) :
    2 * (Gamma * (z * z - 2 * lyapunovValue x y z) - (Gamma + gamma) * (z * z))
      = -4 * Gamma * lyapunovValue x y z - 2 * gamma * (z * z) := by
  unfold lyapunovValue
  ring

/-- Equation (7): the backward Lyapunov rate equals `4 Gamma V - 2 gamma Z²`. -/
public theorem backward_lyapunov_rate (Gamma gamma x y z : ℝ) :
    2 * (-Gamma * (z * z - 2 * lyapunovValue x y z) + (Gamma - gamma) * (z * z))
      = 4 * Gamma * lyapunovValue x y z - 2 * gamma * (z * z) := by
  unfold lyapunovValue
  ring

/-! ## Discrete monotonicity behind (8) and Theorem 1 -/

/-- Telescoping identity for the Lyapunov increments of (8). -/
public theorem lyapunov_telescope (V : ℕ → ℝ) (N : ℕ) :
    (∑ k ∈ Finset.range N, (V (k + 1) - V k)) = V N - V 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      ring

/-- The discrete Lyapunov inequality (8): if each increment is `-2 gamma (a_k + b_k)` with
`a_k, b_k ≥ 0`, then `V (k+1) ≤ V k`. -/
public theorem lyapunov_step_nonpos (V a b : ℕ → ℝ) (gam : ℝ)
    (hgam : 0 ≤ gam) (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k)
    (hstep : ∀ k, V (k + 1) - V k = -2 * gam * (a k + b k)) :
    ∀ k, V (k + 1) ≤ V k := by
  intro k
  have hnonneg : 0 ≤ 2 * gam * (a k + b k) :=
    mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * gam) (add_nonneg (ha k) (hb k))
  have hk : V (k + 1) = V k - 2 * gam * (a k + b k) := by
    linarith [hstep k]
  rw [hk]
  linarith

/-- Summing (8) gives `2 gamma ∑_{k<N} (a_k + b_k) ≤ V 0`. -/
public theorem lyapunov_sum_bound (V a b : ℕ → ℝ) (gam : ℝ)
    (hV : ∀ k, 0 ≤ V k)
    (hstep : ∀ k, V (k + 1) - V k = -2 * gam * (a k + b k)) (N : ℕ) :
    2 * gam * (∑ k ∈ Finset.range N, (a k + b k)) ≤ V 0 := by
  have htel : (∑ k ∈ Finset.range N, (V (k + 1) - V k)) = V N - V 0 :=
    lyapunov_telescope V N
  have hcongr : (∑ k ∈ Finset.range N, (V (k + 1) - V k))
      = ∑ k ∈ Finset.range N, (-2 * gam * (a k + b k)) := by
    apply Finset.sum_congr rfl
    intro k _
    exact hstep k
  have hsum : (∑ k ∈ Finset.range N, (-2 * gam * (a k + b k)))
      = -2 * gam * (∑ k ∈ Finset.range N, (a k + b k)) := by
    rw [Finset.mul_sum]
  have hmain : -2 * gam * (∑ k ∈ Finset.range N, (a k + b k)) = V N - V 0 := by
    rw [← hsum, ← hcongr, htel]
  have hVN : 0 ≤ V N := hV N
  linarith
