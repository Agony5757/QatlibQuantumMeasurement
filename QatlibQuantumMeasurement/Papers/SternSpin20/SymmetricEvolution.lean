module

public import QatlibQuantumMeasurement.Papers.SternSpin20.DetectorSymmetry
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.SternSpin20

open Filter
open scoped BigOperators Topology

abbrev SpatialOperator := (Screen → ℂ) →ₗ[ℂ] (Screen → ℂ)

/-- A spatial operator commutes with every reflection of the detector plane.
The kinetic and free evolution operators are spin-independent and are lifted
entrywise below. -/
def ReflectionInvariant (K : SpatialOperator) : Prop :=
  ∀ (u v : ℝ), u ^ 2 + v ^ 2 = 1 → ∀ (f : Screen → ℂ) (q : Screen),
    K (fun r => f (reflect u v r)) q = K f (reflect u v q)

/-- Apply the same spin-independent spatial operator to each spin entry. -/
noncomputable def spatialLift (K : SpatialOperator) (A : Amplitude) : Amplitude :=
  fun q i j => K (fun r => A r i j) q

/-- The combined spatial and spin reflection symmetry of the evolving
matrix amplitude. -/
def ReflectionSymmetric (u v : ℝ) (A : Amplitude) : Prop :=
  ∀ q : Screen, fieldMatrix (u, v) * A (reflect u v q) = A q * fieldMatrix (u, v)

private theorem spatialLift_mul_left (K : SpatialOperator) (M : SpinMatrix)
    (A : Amplitude) (q : Screen) :
    spatialLift K (fun r => M * A r) q = M * spatialLift K A q := by
  ext i j
  simp only [spatialLift, Matrix.mul_apply]
  rw [show (fun r => ∑ l, M i l * A r l j) =
    ∑ l, M i l • (fun r => A r l j) by
      ext r
      simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]]
  simp [Pi.smul_apply, smul_eq_mul]

private theorem spatialLift_mul_right (K : SpatialOperator) (M : SpinMatrix)
    (A : Amplitude) (q : Screen) :
    spatialLift K (fun r => A r * M) q = spatialLift K A q * M := by
  ext i j
  simp only [spatialLift, Matrix.mul_apply]
  rw [show (fun r => ∑ l, A r i l * M l j) =
    ∑ l, M l j • (fun r => A r i l) by
      ext r
      simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]]
  simp [Pi.smul_apply, smul_eq_mul, mul_comm]

private theorem spatialLift_reflect (K : SpatialOperator) (hK : ReflectionInvariant K)
    (u v : ℝ) (hUnit : u ^ 2 + v ^ 2 = 1) (A : Amplitude) (hA : ReflectionSymmetric u v A) :
    ReflectionSymmetric u v (spatialLift K A) := by
  intro q
  have hApply : spatialLift K A (reflect u v q) =
      spatialLift K (fun r => A (reflect u v r)) q := by
    ext i j
    exact (hK u v hUnit (fun r => A r i j) q).symm
  rw [hApply, ← spatialLift_mul_left, ← spatialLift_mul_right]
  exact congrArg (fun F => spatialLift K F q) (funext hA)

private theorem symmetric_add {u v : ℝ} {A B : Amplitude} (hA : ReflectionSymmetric u v A)
    (hB : ReflectionSymmetric u v B) : ReflectionSymmetric u v (A + B) := by
  intro q
  rw [Pi.add_apply, Pi.add_apply, mul_add, add_mul, hA q, hB q]

private theorem symmetric_smul {u v : ℝ} {A : Amplitude} (hA : ReflectionSymmetric u v A)
    (c : ℂ) : ReflectionSymmetric u v (c • A) := by
  intro q
  rw [Pi.smul_apply, Pi.smul_apply, Matrix.mul_smul, Matrix.smul_mul, hA q]

/-- The Eq. (A1) Hamiltonian on the matrix-valued wavefunction, with the
spin-independent operator representing the spatial kinetic term `P²`. -/
noncomputable def magneticStep (kinetic : SpatialOperator) (g₁ g₂ : ℝ) (A : Amplitude) :
    Amplitude :=
  (g₂ : ℂ) • spatialLift kinetic A + (g₁ : ℂ) • (fun q => fieldMatrix q * A q)

private theorem magneticStep_reflect (kinetic : SpatialOperator) (hK : ReflectionInvariant kinetic)
    (g₁ g₂ u v : ℝ) (hUnit : u ^ 2 + v ^ 2 = 1) (A : Amplitude)
    (hA : ReflectionSymmetric u v A) :
    ReflectionSymmetric u v (magneticStep kinetic g₁ g₂ A) := by
  refine symmetric_add (symmetric_smul (spatialLift_reflect kinetic hK u v hUnit A hA) _) ?_
  apply symmetric_smul
  intro q
  change fieldMatrix (u, v) * (fieldMatrix (reflect u v q) * A (reflect u v q)) =
    (fieldMatrix q * A q) * fieldMatrix (u, v)
  rw [← mul_assoc, fieldMatrix_reflect u v hUnit q, mul_assoc, hA q, ← mul_assoc]

/-- The matrix amplitude obtained by applying the k-th source Hamiltonian
power to the circular Gaussian input. -/
noncomputable def magneticPower (kinetic : SpatialOperator) (g₁ g₂ : ℝ) : ℕ → Amplitude
  | 0 => fun q => (circularGaussian q : ℂ) • (1 : SpinMatrix)
  | k + 1 => magneticStep kinetic g₁ g₂ (magneticPower kinetic g₁ g₂ k)

/-- Each Hamiltonian power preserves the combined symmetry by induction
from the circular preparation. -/
theorem magneticPower_reflect (kinetic : SpatialOperator) (hK : ReflectionInvariant kinetic)
    (g₁ g₂ u v : ℝ) (hUnit : u ^ 2 + v ^ 2 = 1) (k : ℕ) :
    ReflectionSymmetric u v (magneticPower kinetic g₁ g₂ k) := by
  induction k with
  | zero =>
    intro q
    simp only [magneticPower, circularGaussian_reflect u v hUnit, Matrix.mul_smul, Matrix.smul_mul,
      mul_one, one_mul]
  | succ k ih =>
    exact magneticStep_reflect kinetic hK g₁ g₂ u v hUnit _ ih

/-- The first n terms of the source interaction propagator series in Eq. (A4),
evaluated on the symmetric preparation. -/
noncomputable def magneticTaylor (kinetic : SpatialOperator) (g₁ g₂ : ℝ) (n : ℕ) :
    Amplitude :=
  ∑ k ∈ Finset.range n, ((-Complex.I) ^ k / (Nat.factorial k : ℂ)) •
    magneticPower kinetic g₁ g₂ k

private theorem magneticTaylor_reflect (kinetic : SpatialOperator) (hK : ReflectionInvariant kinetic)
    (g₁ g₂ u v : ℝ) (hUnit : u ^ 2 + v ^ 2 = 1) (n : ℕ) :
    ReflectionSymmetric u v (magneticTaylor kinetic g₁ g₂ n) := by
  induction n with
  | zero =>
    intro q
    simp [magneticTaylor]
  | succ n ih =>
    unfold magneticTaylor
    rw [Finset.sum_range_succ]
    exact symmetric_add ih (symmetric_smul (magneticPower_reflect kinetic hK g₁ g₂ u v hUnit n) _)

/-- Apply the source post-magnet spin-independent free propagation to each
Taylor approximation. -/
noncomputable def detectorTaylor (kinetic free : SpatialOperator) (g₁ g₂ : ℝ) (n : ℕ) :
    Amplitude := spatialLift free (magneticTaylor kinetic g₁ g₂ n)

private theorem detectorTaylor_reflect (kinetic free : SpatialOperator)
    (hK : ReflectionInvariant kinetic) (hF : ReflectionInvariant free)
    (g₁ g₂ u v : ℝ) (hUnit : u ^ 2 + v ^ 2 = 1) (n : ℕ) :
    ReflectionSymmetric u v (detectorTaylor kinetic free g₁ g₂ n) :=
  spatialLift_reflect free hF u v hUnit _ (magneticTaylor_reflect kinetic hK g₁ g₂ u v hUnit n)

private theorem point_on_unit_line (q : Screen) :
    ∃ u v t : ℝ, u ^ 2 + v ^ 2 = 1 ∧ q = (t * u, t * v) := by
  rcases q with ⟨x, z⟩
  by_cases h : x = 0 ∧ z = 0
  · exact ⟨1, 0, 0, by norm_num, by simp [h.1, h.2]⟩
  let r := Real.sqrt (x ^ 2 + z ^ 2)
  have hPositive : 0 < x ^ 2 + z ^ 2 := by
    by_contra! hNonpos
    exact h ⟨by nlinarith [sq_nonneg z], by nlinarith [sq_nonneg x]⟩
  have hr : r ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hPositive)
  have hSq : r ^ 2 = x ^ 2 + z ^ 2 := Real.sq_sqrt (le_of_lt hPositive)
  refine ⟨x / r, z / r, r, ?_, ?_⟩
  · field_simp [hr]
    nlinarith
  · apply Prod.ext
    · change x = r * (x / r)
      field_simp [hr]
    · change z = r * (z / r)
      field_simp [hr]

private theorem intensity_of_reflections (A : Amplitude)
    (hSym : ∀ u v : ℝ, u ^ 2 + v ^ 2 = 1 → ReflectionSymmetric u v A)
    (q : Screen) (s₁ s₂ s₂' s₃ : ℝ) : intensity (A q) s₁ s₂ s₃ = intensity (A q) s₁ s₂' s₃ := by
  obtain ⟨u, v, t, hUnit, rfl⟩ := point_on_unit_line q
  apply intensity_independent_of_s₂ u v hUnit
  simpa only [reflect_on_line u v t hUnit] using hSym u v hUnit (t * u, t * v)

/-- Every truncated source propagator, including spin-independent free
evolution, has spatial intensities independent of the second Bloch component. -/
theorem detectorTaylor_ignores_s₂ (kinetic free : SpatialOperator)
    (hK : ReflectionInvariant kinetic) (hF : ReflectionInvariant free) (g₁ g₂ : ℝ) (n : ℕ)
    (q : Screen) (s₁ s₂ s₂' s₃ : ℝ) :
    intensity (detectorTaylor kinetic free g₁ g₂ n q) s₁ s₂ s₃ =
      intensity (detectorTaylor kinetic free g₁ g₂ n q) s₁ s₂' s₃ :=
  intensity_of_reflections _ (fun u v hUnit => detectorTaylor_reflect kinetic free hK hF g₁ g₂ u v hUnit n)
    q s₁ s₂ s₂' s₃

/-- Pointwise limits of the propagated series inherit the source
indistinguishability. This takes convergence as a hypothesis. -/
theorem detectorLimit_ignores_s₂ (kinetic free : SpatialOperator)
    (hK : ReflectionInvariant kinetic) (hF : ReflectionInvariant free) (g₁ g₂ : ℝ)
    (detector : Amplitude)
    (hLimit : ∀ q : Screen, Tendsto (fun n => detectorTaylor kinetic free g₁ g₂ n q) atTop (𝓝 (detector q)))
    (q : Screen) (s₁ s₂ s₂' s₃ : ℝ) :
    intensity (detector q) s₁ s₂ s₃ = intensity (detector q) s₁ s₂' s₃ := by
  apply intensity_of_reflections
  intro u v hUnit r
  let S := fieldMatrix (u, v)
  have hConst : Tendsto (fun _ : ℕ => S) atTop (𝓝 S) := tendsto_const_nhds
  have hLeft := hConst.mul (hLimit (reflect u v r))
  have hRight := (hLimit r).mul hConst
  exact tendsto_nhds_unique
    (hLeft.congr fun n => detectorTaylor_reflect kinetic free hK hF g₁ g₂ u v hUnit n r) hRight

end QatlibQuantumMeasurement.Papers.SternSpin20
