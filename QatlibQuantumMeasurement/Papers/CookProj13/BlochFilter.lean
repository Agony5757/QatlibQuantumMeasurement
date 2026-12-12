module

public import QatlibQuantumMeasurement.Papers.PauliSample20.PauliSampleComplexity
import Mathlib.Tactic.Ring

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.CookProj13

open Matrix
open QatlibQuantumMeasurement.Papers.PauliSample20 (pauliX pauliY pauliZ pauliZ_mul_self)

/-- The source-normalized dissipator of Eq. (4.5). -/
noncomputable def dissipator {d : Type*} [Fintype d] (L ρ : Matrix d d ℂ) : Matrix d d ℂ :=
  L * ρ * Lᴴ - (1 / 2 : ℂ) • (Lᴴ * L * ρ) - (1 / 2 : ℂ) • (ρ * (Lᴴ * L))

/-- The deterministic coefficient of the finite matrix Itô equation (4.4). -/
noncomputable def drift {d : Type*} [Fintype d] (H L ρ : Matrix d d ℂ) : Matrix d d ℂ :=
  (-Complex.I) • (H * ρ - ρ * H) + dissipator L ρ

/-- The centered conditioning map of Eq. (4.6). -/
def innovation {d : Type*} [Fintype d] (L ρ : Matrix d d ℂ) : Matrix d d ℂ :=
  L * ρ + ρ * Lᴴ - (((L + Lᴴ) * ρ).trace) • ρ

/-- The trace in the source innovation is the trace of its two linear terms. -/
theorem innovation_centered {d : Type*} [Fintype d] (L ρ : Matrix d d ℂ) :
    innovation L ρ = L * ρ + ρ * Lᴴ - (L * ρ + ρ * Lᴴ).trace • ρ := by
  rw [innovation, Matrix.trace_add, add_mul, Matrix.trace_add, Matrix.trace_mul_comm Lᴴ ρ]

/-- The drift coefficient is traceless for every finite state matrix. -/
theorem drift_trace_zero {d : Type*} [Fintype d] (H L ρ : Matrix d d ℂ) : (drift H L ρ).trace = 0 := by
  simp only [drift, dissipator, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
  rw [Matrix.trace_mul_comm H ρ, Matrix.trace_mul_cycle L ρ Lᴴ, Matrix.trace_mul_comm ρ (Lᴴ * L)]
  ring

/-- Centering makes the innovation traceless on trace-one states. -/
theorem innovation_trace_zero {d : Type*} [Fintype d] (L ρ : Matrix d d ℂ) (hρ : ρ.trace = 1) :
    (innovation L ρ).trace = 0 := by
  rw [innovation_centered, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, hρ, mul_one, sub_self]

/-- The Bloch tangent associated with a real three-vector. -/
noncomputable def blochTangent (x : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (((1 / 2 : ℝ) : ℂ)) • ((x 0 : ℂ) • pauliX + (x 1 : ℂ) • pauliY + (x 2 : ℂ) • pauliZ)

/-- The affine Bloch density in the source Pauli convention. -/
noncomputable def blochState (x : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (((1 / 2 : ℝ) : ℂ)) • 1 + blochTangent x

/-- The single-qubit control Hamiltonian of Eq. (4.8). -/
noncomputable def hamiltonian (f : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ := blochTangent f

/-- The actual single-qubit Faraday coupling in Eq. (4.7). -/
noncomputable def coupling (κ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := ((Real.sqrt κ / 2 : ℝ) : ℂ) • pauliZ

/-- The deterministic Bloch coefficients in Eq. (4.108). -/
noncomputable def blochDrift (κ : ℝ) (f x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![f 1 * x 2 - f 2 * x 1 - κ * x 0 / 2,
    f 2 * x 0 - f 0 * x 2 - κ * x 1 / 2,
    f 0 * x 1 - f 1 * x 0]

/-- The innovation Bloch coefficients shared by Eqs. (4.105) and (4.108). -/
noncomputable def blochNoise (κ : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-Real.sqrt κ * x 0 * x 2, -Real.sqrt κ * x 1 * x 2, Real.sqrt κ * (1 - x 2 ^ 2)]

/-- The finite Bloch model uses trace-one states. -/
theorem bloch_state_trace (x : Fin 3 → ℝ) : (blochState x).trace = 1 := by
  simp [blochState, blochTangent, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
    Matrix.trace_one, PauliSample20.trace_pauliX, PauliSample20.trace_pauliY, PauliSample20.trace_pauliZ]

private theorem coupling_adjoint (κ : ℝ) : (coupling κ)ᴴ = coupling κ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coupling, pauliZ, Matrix.smul_apply, smul_eq_mul, Complex.conj_ofReal]

private theorem coupling_sq (κ : ℝ) (hκ : 0 ≤ κ) :
    ((Real.sqrt κ / 2 : ℝ) : ℂ) * ((Real.sqrt κ / 2 : ℝ) : ℂ) = ((κ / 4 : ℝ) : ℂ) := by
  rw [← Complex.ofReal_mul]
  congr 1
  calc
    _ = (Real.sqrt κ) ^ 2 / 4 := by ring
    _ = _ := by rw [Real.sq_sqrt hκ]

/-- The Faraday dissipator is exact Z dephasing, with the source coefficient κ/4. -/
theorem faraday_dissipator (κ : ℝ) (hκ : 0 ≤ κ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    dissipator (coupling κ) ρ = ((κ / 4 : ℝ) : ℂ) • (pauliZ * ρ * pauliZ - ρ) := by
  rw [dissipator, coupling_adjoint]
  simp only [coupling, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pauliZ_mul_self, one_mul, mul_one,
    coupling_sq κ hκ, smul_sub]
  rw [← sub_add_eq_sub_sub]
  congr 1
  rw [← add_smul]
  congr 1
  ring

/-- The drift in Eq. (4.108) is obtained by evaluating the actual
Hamiltonian commutator and Faraday dissipator on the Bloch density. -/
theorem qubit_drift (κ : ℝ) (hκ : 0 ≤ κ) (f x : Fin 3 → ℝ) :
    drift (hamiltonian f) (coupling κ) (blochState x) = blochTangent (blochDrift κ f x) := by
  rw [drift, faraday_dissipator κ hκ]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [hamiltonian, blochState, blochTangent, blochDrift, pauliX, pauliY, pauliZ,
      Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
      Complex.mul_re, Complex.mul_im] <;> ring

/-- The single-qubit centered conditioning map has the exact transverse
and longitudinal diffusion coefficients of Eq. (4.108). -/
theorem qubit_innovation (κ : ℝ) (x : Fin 3 → ℝ) :
    innovation (coupling κ) (blochState x) = blochTangent (blochNoise κ x) := by
  rw [innovation, coupling_adjoint]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [blochState, blochTangent, blochNoise, coupling, pauliX, pauliY, pauliZ,
      Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.trace, Fin.sum_univ_two, Matrix.smul_apply,
      smul_eq_mul, Complex.mul_re, Complex.mul_im, pow_two] <;> ring

end QatlibQuantumMeasurement.Papers.CookProj13
