module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Linarith

/-!
# Recovery stability on normalized feasible differences

Zhang, Zhu and Zeng, arXiv:2305.10811v1, Section V.A, Theorems 1–2.
The feasible set can impose the pure-state rank constraint or omit it.
The positive gain on an enclosing direction set is a separate hypothesis.
-/

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.UDStability23

open scoped Matrix.Norms.Frobenius ComplexOrder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Unit directions from the target to all distinct feasible competitors. -/
def secants (S : Set E) (σ : E) : Set E :=
  {v | ∃ Y ∈ S, Y ≠ σ ∧ v = ‖Y - σ‖⁻¹ • (Y - σ)}

/-- The restricted lower measurement gain in Eq. (5). -/
noncomputable def gain (M : E →ₗ[ℝ] F) (K : Set E) : ℝ :=
  sInf ((fun x => ‖M x‖) '' K)

/-- Every feasible nonzero difference contributes a unit-norm direction. -/
theorem secant_norm {S : Set E} {σ v : E} (hv : v ∈ secants S σ) : ‖v‖ = 1 := by
  obtain ⟨Y, _, hne, rfl⟩ := hv
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))]

/-- The infimum is below each observed norm, without requiring attainment. -/
theorem gain_le (M : E →ₗ[ℝ] F) {K : Set E} {x : E} (hx : x ∈ K) :
    gain M K ≤ ‖M x‖ := by
  unfold gain
  refine csInf_le ?_ (Set.mem_image_of_mem _ hx)
  exact ⟨0, by rintro _ ⟨y, _, rfl⟩; exact norm_nonneg _⟩

/-- Theorem 1's perturbation estimate for a nonempty set of directions. -/
theorem gain_perturbation (M N : E →ₗ[ℝ] F) {K : Set E} (hne : K.Nonempty)
    {ε : ℝ} (err : ∀ x ∈ K, ‖M x - N x‖ ≤ ε) :
    gain M K - ε ≤ gain N K := by
  apply le_csInf (hne.image _)
  rintro _ ⟨x, hx, rfl⟩
  have tri := norm_add_le (M x - N x) (N x)
  rw [sub_add_cancel] at tri
  linarith [gain_le M hx, err x hx]

/-- Scale the unit-direction bound back to an arbitrary feasible difference,
including the point where the normalized difference is undefined. -/
theorem difference_bound (M : E →ₗ[ℝ] F) {K S : Set E} {σ Y : E}
    (cover : secants S σ ⊆ K) (hY : Y ∈ S) :
    gain M K * ‖Y - σ‖ ≤ ‖M Y - M σ‖ := by
  by_cases h : Y = σ
  · simp [h]
  have pos := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have hg := gain_le M (cover (show ‖Y - σ‖⁻¹ • (Y - σ) ∈ secants S σ from
    ⟨Y, hY, h, rfl⟩))
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr pos.le),
    map_sub, inv_mul_eq_div] at hg
  exact (le_div_iff₀ pos).mp hg

/-- Strictly positive restricted gain gives uniqueness at the target. -/
theorem unique_of_gain (M : E →ₗ[ℝ] F) {K S : Set E} {σ Y : E}
    (cover : secants S σ ⊆ K) (hg : 0 < gain M K) (hY : Y ∈ S)
    (same : M Y = M σ) : Y = σ := by
  by_contra h
  have bound := difference_bound M cover hY
  rw [same, sub_self, norm_zero] at bound
  exact (not_lt_of_ge bound) (mul_pos hg (norm_pos_iff.mpr (sub_ne_zero.mpr h)))

/-- A measurement perturbation smaller than the restricted gain preserves
unique recovery even when the infimum is not attained. -/
theorem stable_unique (M N : E →ₗ[ℝ] F) {K S : Set E} {σ Y : E}
    (cover : secants S σ ⊆ K) {ε : ℝ} (small : ε < gain M K)
    (err : ∀ x ∈ K, ‖M x - N x‖ ≤ ε) (hY : Y ∈ S) (same : N Y = N σ) :
    Y = σ := by
  by_cases h : Y = σ
  · exact h
  have hne : K.Nonempty := ⟨_, cover ⟨Y, hY, h, rfl⟩⟩
  exact unique_of_gain N cover ((sub_pos.mpr small).trans_le (gain_perturbation M N hne err))
    hY same

/-- Theorem 2 before division by the data error. This form applies also
to perfect fits with noiseless observations. -/
theorem recovery_bound (M : E →ₗ[ℝ] F) {K S : Set E} {σ Y : E}
    (cover : secants S σ ⊆ K) (hg : 0 < gain M K) (hY : Y ∈ S) (b : F) :
    ‖Y - σ‖ ≤ (‖M Y - b‖ + ‖b - M σ‖) / gain M K := by
  apply (le_div_iff₀ hg).mpr
  rw [mul_comm]
  refine (difference_bound M cover hY).trans ?_
  simpa only [sub_add_sub_cancel] using norm_add_le (M Y - b) (b - M σ)

/-- Eq. (5) with the original positive stability-ratio denominator. -/
theorem stability_ratio (M : E →ₗ[ℝ] F) {K S : Set E} {σ Y : E}
    (cover : secants S σ ⊆ K) (hg : 0 < gain M K) (hY : Y ∈ S) (b : F)
    (hd : 0 < ‖M Y - b‖ + ‖b - M σ‖) :
    ‖Y - σ‖ / (‖M Y - b‖ + ‖b - M σ‖) ≤ (gain M K)⁻¹ := by
  rw [div_le_iff₀ hd, inv_mul_eq_div]
  exact recovery_bound M cover hg hY b

/-- For a residual minimizer, the target itself supplies a feasible
comparison point and gives twice the noise norm as numerator. -/
theorem minimizer_bound (M : E →ₗ[ℝ] F) {K S : Set E} {σ Y : E}
    (cover : secants S σ ⊆ K) (hg : 0 < gain M K) (hY : Y ∈ S) (hσ : σ ∈ S)
    (b : F) (best : ∀ X ∈ S, ‖M Y - b‖ ≤ ‖M X - b‖) :
    ‖Y - σ‖ ≤ 2 * ‖b - M σ‖ / gain M K := by
  refine (recovery_bound M cover hg hY b).trans (div_le_div_of_nonneg_right ?_ hg.le)
  rw [two_mul]
  exact add_le_add_left ((best σ hσ).trans_eq (norm_sub_rev _ _)) _

variable {n m : Type*} [Fintype n] [Fintype m]

/-- The real-linear measurement map on matrices with Frobenius norm.
On density matrices and Hermitian observables these are the real Born means. -/
noncomputable def measure (A : m → Matrix n n ℂ) :
    Matrix n n ℂ →ₗ[ℝ] EuclideanSpace ℝ m where
  toFun X := WithLp.toLp 2 fun j => (A j * X).trace.re
  map_add' X Y := by
    ext j
    simp [Matrix.mul_add, Matrix.trace_add]
  map_smul' r X := by
    ext j
    simp [Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul]

/-- Eq. (4) with the UDA feasible set. The measurement residual of an
exact minimizer controls the Frobenius error through the Euclidean noise. -/
theorem density_recovery (A : m → Matrix n n ℂ) (σ Y : Matrix n n ℂ)
    (hσ : σ.PosSemidef ∧ σ.trace = 1) (hY : Y.PosSemidef ∧ Y.trace = 1)
    (K : Set (Matrix n n ℂ))
    (cover : secants {X : Matrix n n ℂ | X.PosSemidef ∧ X.trace = 1} σ ⊆ K)
    (hg : 0 < gain (measure A) K) (f : EuclideanSpace ℝ m)
    (best : ∀ X : Matrix n n ℂ, X.PosSemidef ∧ X.trace = 1 →
      ‖measure A Y - (measure A σ + f)‖ ≤ ‖measure A X - (measure A σ + f)‖) :
    ‖Y - σ‖ ≤ 2 * ‖f‖ / gain (measure A) K := by
  simpa only [add_sub_cancel_left] using
    minimizer_bound (measure A) cover hg hY hσ (measure A σ + f) best

end QatlibQuantumMeasurement.Papers.UDStability23
