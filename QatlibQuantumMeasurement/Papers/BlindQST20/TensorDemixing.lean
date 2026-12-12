module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

open scoped Matrix

namespace QatlibQuantumMeasurement.Papers.BlindQST20

@[expose] public section

/-!
# Semi-device-dependent blind quantum tomography (2006.03069v1)

Algebraic core of Roth, Wilkens, Hangleiter and Eisert, *Semi-device-dependent blind
quantum tomography*: the bilinear measurement model `y = B_ξ(ρ) = A(ξ ⊗ ρ)` of Eq. (1),
the de-mixing relaxation `y = A(∑ i, ξ i · e_i ⊗ ρ i)` of Eq. (2), the scaling gauge
freedom of both models, the sparsity structure of the calibration vector, the parameter
count and linear constraint structure of Sec. I, the Pauli correlation data `Tr(ρ W)` of
Eq. (3), and the injectivity consequence of the restricted isometry property of Sec. V.
-/

/-! ## The bilinear measurement model of Eq. (1) -/

/-- `ξ` is supported on `S`: every calibration parameter outside `S` vanishes. Together
with `S.card ≤ s` this is the `s`-sparsity assumption of Sec. I A. -/
public def SupportedOn {n : ℕ} (xi : Fin n → ℂ) (S : Finset (Fin n)) : Prop :=
  ∀ i, i ∉ S → xi i = 0

/-- The tensor `ξ ⊗ ρ` of Eq. (1), written as the array `(i, a, b) ↦ ξ i * ρ a b`. -/
public def tensorOf {n d : ℕ} (xi : Fin n → ℂ) (rho : Matrix (Fin d) (Fin d) ℂ) :
    (Fin n × Fin d × Fin d) → ℂ :=
  fun p => xi p.1 * rho p.2.1 p.2.2

/-- The measurement model of Eq. (1), `y = B_ξ(ρ) = A(ξ ⊗ ρ)`: the linear measurement
map `A` applied to the tensor `ξ ⊗ ρ`. The data depend linearly on the calibration
vector `ξ` for fixed `ρ` and linearly on `ρ` for fixed `ξ`, as assumed in Sec. I. -/
public def blindData {n d m : ℕ} (A : ((Fin n × Fin d × Fin d) → ℂ) →ₗ[ℂ] (Fin m → ℂ))
    (xi : Fin n → ℂ) (rho : Matrix (Fin d) (Fin d) ℂ) : Fin m → ℂ :=
  A (tensorOf xi rho)

/-- Eq. (1): the tensor `ξ ⊗ ·` is additive in the state. -/
public theorem tensorOf_add_state {n d : ℕ} (xi : Fin n → ℂ)
    (rho sigma : Matrix (Fin d) (Fin d) ℂ) :
    tensorOf xi (rho + sigma) = tensorOf xi rho + tensorOf xi sigma := by
  funext p
  simp only [tensorOf, Pi.add_apply, Matrix.add_apply, mul_add]

/-- Eq. (1): the tensor `ξ ⊗ ·` is homogeneous in the state. -/
public theorem tensorOf_smul_state {n d : ℕ} (xi : Fin n → ℂ)
    (rho : Matrix (Fin d) (Fin d) ℂ) (c : ℂ) :
    tensorOf xi (c • rho) = c • tensorOf xi rho := by
  funext p
  simp only [tensorOf, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Eq. (1): the tensor `· ⊗ ρ` is additive in the calibration vector. -/
public theorem tensorOf_add_param {n d : ℕ} (xi xi' : Fin n → ℂ)
    (rho : Matrix (Fin d) (Fin d) ℂ) :
    tensorOf (xi + xi') rho = tensorOf xi rho + tensorOf xi' rho := by
  funext p
  simp only [tensorOf, Pi.add_apply, add_mul]

/-- Eq. (1): the tensor `· ⊗ ρ` is homogeneous in the calibration vector. -/
public theorem tensorOf_smul_param {n d : ℕ} (xi : Fin n → ℂ) (c : ℂ)
    (rho : Matrix (Fin d) (Fin d) ℂ) :
    tensorOf (c • xi) rho = c • tensorOf xi rho := by
  funext p
  simp only [tensorOf, Pi.smul_apply, smul_eq_mul]
  ring

/-- Eq. (1): `B_ξ` is additive in the state. -/
public theorem blindData_add_state {n d m : ℕ}
    (A : ((Fin n × Fin d × Fin d) → ℂ) →ₗ[ℂ] (Fin m → ℂ))
    (xi : Fin n → ℂ) (rho sigma : Matrix (Fin d) (Fin d) ℂ) :
    blindData A xi (rho + sigma) = blindData A xi rho + blindData A xi sigma := by
  have h := tensorOf_add_state xi rho sigma
  simp only [blindData, h, map_add]

/-- Eq. (1): `B_ξ` is homogeneous in the state. -/
public theorem blindData_smul_state {n d m : ℕ}
    (A : ((Fin n × Fin d × Fin d) → ℂ) →ₗ[ℂ] (Fin m → ℂ))
    (xi : Fin n → ℂ) (rho : Matrix (Fin d) (Fin d) ℂ) (c : ℂ) :
    blindData A xi (c • rho) = c • blindData A xi rho := by
  have h := tensorOf_smul_state xi rho c
  simp only [blindData, h, map_smul]

/-- Eq. (1): `B_·(ρ)` is additive in the calibration vector. -/
public theorem blindData_add_param {n d m : ℕ}
    (A : ((Fin n × Fin d × Fin d) → ℂ) →ₗ[ℂ] (Fin m → ℂ))
    (xi xi' : Fin n → ℂ) (rho : Matrix (Fin d) (Fin d) ℂ) :
    blindData A (xi + xi') rho = blindData A xi rho + blindData A xi' rho := by
  have h := tensorOf_add_param xi xi' rho
  simp only [blindData, h, map_add]

/-- Eq. (1): `B_·(ρ)` is homogeneous in the calibration vector. -/
public theorem blindData_smul_param {n d m : ℕ}
    (A : ((Fin n × Fin d × Fin d) → ℂ) →ₗ[ℂ] (Fin m → ℂ))
    (xi : Fin n → ℂ) (c : ℂ) (rho : Matrix (Fin d) (Fin d) ℂ) :
    blindData A (c • xi) rho = c • blindData A xi rho := by
  have h := tensorOf_smul_param xi c rho
  simp only [blindData, h, map_smul]

/-- Eq. (1): the model vanishes on the zero state. -/
public theorem blindData_zero_state {n d m : ℕ}
    (A : ((Fin n × Fin d × Fin d) → ℂ) →ₗ[ℂ] (Fin m → ℂ))
    (xi : Fin n → ℂ) :
    blindData A xi (0 : Matrix (Fin d) (Fin d) ℂ) = 0 := by
  have h : tensorOf xi (0 : Matrix (Fin d) (Fin d) ℂ) = 0 := by
    funext p
    simp [tensorOf]
  simp only [blindData, h, map_zero]

/-- Eq. (1): the model vanishes on the zero calibration vector. -/
public theorem blindData_zero_param {n d m : ℕ}
    (A : ((Fin n × Fin d × Fin d) → ℂ) →ₗ[ℂ] (Fin m → ℂ))
    (rho : Matrix (Fin d) (Fin d) ℂ) :
    blindData A (0 : Fin n → ℂ) rho = 0 := by
  have h : tensorOf (0 : Fin n → ℂ) rho = 0 := by
    funext p
    simp [tensorOf]
  simp only [blindData, h, map_zero]

/-! ## Gauge freedom of the scaling `(ξ, ρ) ↦ (c ξ, c⁻¹ ρ)` -/

/-- Eq. (1): the tensor is invariant under the joint rescaling
`(ξ, ρ) ↦ (c ξ, c⁻¹ ρ)`. -/
public theorem tensorOf_gauge {n d : ℕ} (xi : Fin n → ℂ)
    (rho : Matrix (Fin d) (Fin d) ℂ) {c : ℂ} (hc : c ≠ 0) :
    tensorOf (c • xi) (c⁻¹ • rho) = tensorOf xi rho := by
  funext p
  have hcc : c * c⁻¹ = 1 := mul_inv_cancel₀ hc
  simp only [tensorOf, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
  calc c * xi p.1 * (c⁻¹ * rho p.2.1 p.2.2)
      = (c * c⁻¹) * (xi p.1 * rho p.2.1 p.2.2) := by ring
    _ = xi p.1 * rho p.2.1 p.2.2 := by rw [hcc, one_mul]

/-- Gauge freedom of Eq. (1): `(ξ, ρ)` and `(c ξ, c⁻¹ ρ)` produce identical data for
every `c ≠ 0`; the parameterisation is only defined up to this scaling. -/
public theorem blindData_gauge {n d m : ℕ}
    (A : ((Fin n × Fin d × Fin d) → ℂ) →ₗ[ℂ] (Fin m → ℂ))
    (xi : Fin n → ℂ) (rho : Matrix (Fin d) (Fin d) ℂ) {c : ℂ} (hc : c ≠ 0) :
    blindData A (c • xi) (c⁻¹ • rho) = blindData A xi rho := by
  have h := tensorOf_gauge xi rho hc
  simp only [blindData, h]

/-- Gauge freedom of Eq. (1): the solution set of `B_ξ(ρ) = y` is invariant under the
scaling `(ξ, ρ) ↦ (c ξ, c⁻¹ ρ)`. -/
public theorem solution_gauge_invariant {n d m : ℕ}
    (A : ((Fin n × Fin d × Fin d) → ℂ) →ₗ[ℂ] (Fin m → ℂ))
    (xi : Fin n → ℂ) (rho : Matrix (Fin d) (Fin d) ℂ) (y : Fin m → ℂ)
    (hy : blindData A xi rho = y) {c : ℂ} (hc : c ≠ 0) :
    blindData A (c • xi) (c⁻¹ • rho) = y := by
  rw [blindData_gauge A xi rho hc, hy]

/-- Gauge fixing: rescaling makes the `i0`-th calibration parameter equal to `1`. -/
public theorem gauge_fixing {n : ℕ} (xi : Fin n → ℂ) (i0 : Fin n) (h : xi i0 ≠ 0) :
    ((xi i0)⁻¹ • xi) i0 = 1 := by
  simp [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ h]

/-- Gauge fixing of Eq. (1): the gauge representative with calibration `(ξ i0)⁻¹ ξ` and
state `(ξ i0) ρ` produces the same data as `(ξ, ρ)`. -/
public theorem blindData_gauge_fixed {n d m : ℕ}
    (A : ((Fin n × Fin d × Fin d) → ℂ) →ₗ[ℂ] (Fin m → ℂ))
    (xi : Fin n → ℂ) (rho : Matrix (Fin d) (Fin d) ℂ) (i0 : Fin n) (h : xi i0 ≠ 0) :
    blindData A ((xi i0)⁻¹ • xi) ((xi i0) • rho) = blindData A xi rho := by
  have hg := blindData_gauge A xi rho (c := (xi i0)⁻¹) (inv_ne_zero h)
  rw [inv_inv] at hg
  exact hg

/-! ## The de-mixing relaxation of Eq. (2) -/

/-- The `i`-th summand `ξ i · e_i ⊗ ρ i` of the de-mixing model (2), as an array on
`(block, row, column)` indices. -/
public def blockTensor {n d : ℕ} (i : Fin n) (c : ℂ) (rho : Matrix (Fin d) (Fin d) ℂ) :
    (Fin n × Fin d × Fin d) → ℂ :=
  fun p => if p.1 = i then c * rho p.2.1 p.2.2 else 0

/-- The de-mixing signal `∑ i, ξ i · e_i ⊗ ρ i` of Eq. (2), as a sum of single-block
contributions. -/
public def demixTensor {n d : ℕ} (xi : Fin n → ℂ)
    (rhos : Fin n → Matrix (Fin d) (Fin d) ℂ) :
    (Fin n × Fin d × Fin d) → ℂ :=
  ∑ i, blockTensor i (xi i) (rhos i)

/-- The de-mixing data of Eq. (2), `y = A (∑ i, ξ i · e_i ⊗ ρ i)`. -/
public def demixData {n d m : ℕ} (A : ((Fin n × Fin d × Fin d) → ℂ) →ₗ[ℂ] (Fin m → ℂ))
    (xi : Fin n → ℂ) (rhos : Fin n → Matrix (Fin d) (Fin d) ℂ) : Fin m → ℂ :=
  A (demixTensor xi rhos)

/-- Eq. (2) entrywise: the `(i, a, b)` entry of the de-mixing signal is `ξ i * (ρ i) a b`. -/
public theorem demixTensor_apply {n d : ℕ} (xi : Fin n → ℂ)
    (rhos : Fin n → Matrix (Fin d) (Fin d) ℂ) (k : Fin n) (a b : Fin d) :
    demixTensor xi rhos (k, a, b) = xi k * rhos k a b := by
  simp only [demixTensor, blockTensor, Finset.sum_apply]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

/-- Eq. (2): the de-mixing data splits as a sum of `n` single-block contributions, using
linearity of the measurement map `A`. -/
public theorem demixData_eq_sum {n d m : ℕ}
    (A : ((Fin n × Fin d × Fin d) → ℂ) →ₗ[ℂ] (Fin m → ℂ))
    (xi : Fin n → ℂ) (rhos : Fin n → Matrix (Fin d) (Fin d) ℂ) :
    demixData A xi rhos = ∑ i, A (blockTensor i (xi i) (rhos i)) := by
  simp only [demixData, demixTensor, map_sum]

/-- Eq. (1) is the special case of Eq. (2) in which all low-rank components coincide. -/
public theorem demixData_const {n d m : ℕ}
    (A : ((Fin n × Fin d × Fin d) → ℂ) →ₗ[ℂ] (Fin m → ℂ))
    (xi : Fin n → ℂ) (rho : Matrix (Fin d) (Fin d) ℂ) :
    demixData A xi (fun _ => rho) = blindData A xi rho := by
  have h : demixTensor xi (fun _ => rho) = tensorOf xi rho := by
    funext p
    obtain ⟨i, a, b⟩ := p
    rw [demixTensor_apply]
    simp [tensorOf]
  simp only [demixData, blindData, h]

/-- Sparsity: entries of the de-mixing signal in blocks outside the support `S` of `ξ`
vanish, so only the `S.card` contributing calibration parameters matter. -/
public theorem demixTensor_apply_eq_zero_of_not_mem {n d : ℕ} {xi : Fin n → ℂ}
    {S : Finset (Fin n)} (hS : SupportedOn xi S)
    (rhos : Fin n → Matrix (Fin d) (Fin d) ℂ) {k : Fin n} (hk : k ∉ S) (a b : Fin d) :
    demixTensor xi rhos (k, a, b) = 0 := by
  rw [demixTensor_apply, hS k hk, zero_mul]

/-- Sparsity: if `ξ` is supported on `S`, only the blocks indexed by `S` contribute to the
de-mixing data of Eq. (2). -/
public theorem demixData_eq_sum_of_supported {n d m : ℕ}
    (A : ((Fin n × Fin d × Fin d) → ℂ) →ₗ[ℂ] (Fin m → ℂ))
    {xi : Fin n → ℂ} {S : Finset (Fin n)} (hS : SupportedOn xi S)
    (rhos : Fin n → Matrix (Fin d) (Fin d) ℂ) :
    demixData A xi rhos = ∑ i ∈ S, A (blockTensor i (xi i) (rhos i)) := by
  rw [demixData_eq_sum]
  symm
  refine Finset.sum_subset (Finset.subset_univ S) ?_
  intro i _ hi
  have hz : blockTensor i (xi i) (rhos i) = 0 := by
    funext p
    by_cases hp : p.1 = i
    · simp [blockTensor, hp, hS i hi]
    · simp [blockTensor, hp]
  simp [hz]

/-- The de-mixing model (2) inherits the gauge freedom of Eq. (1): rescaling all
calibration parameters by `c` and all components by `c⁻¹` leaves the data invariant. -/
public theorem demixData_gauge {n d m : ℕ}
    (A : ((Fin n × Fin d × Fin d) → ℂ) →ₗ[ℂ] (Fin m → ℂ))
    (xi : Fin n → ℂ) (rhos : Fin n → Matrix (Fin d) (Fin d) ℂ) {c : ℂ} (hc : c ≠ 0) :
    demixData A (c • xi) (fun i => c⁻¹ • rhos i) = demixData A xi rhos := by
  have h : demixTensor (c • xi) (fun i => c⁻¹ • rhos i) = demixTensor xi rhos := by
    funext p
    obtain ⟨i, a, b⟩ := p
    rw [demixTensor_apply, demixTensor_apply]
    simp only [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
    have hcc : c * c⁻¹ = 1 := mul_inv_cancel₀ hc
    calc c * xi i * (c⁻¹ * rhos i a b)
        = (c * c⁻¹) * (xi i * rhos i a b) := by ring
      _ = xi i * rhos i a b := by rw [hcc, one_mul]
  simp only [demixData, h]
