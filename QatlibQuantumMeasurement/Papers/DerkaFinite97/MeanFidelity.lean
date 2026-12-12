module

public import QatlibQuantumMeasurement.Papers.DerkaFinite97.AngularDesign
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Ring

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.DerkaFinite97

open Matrix MeasureTheory
open scoped ComplexConjugate

/-- Squared single-qubit overlap, the guess fidelity in Eq. (1). -/
def overlapSq (v u : Spinor) : ℝ := Complex.normSq (star v ⬝ᵥ u)

/-- The rotational invariance of the qubit input law, with the uniform
north-pole overlap marginal of the isotropic Bloch-sphere model. -/
def IsotropicQubit (μ : Measure Spinor) : Prop :=
  (∀ U : Matrix.unitaryGroup (Fin 2) ℂ, μ.map (fun v => (U : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v) = μ) ∧
    μ.map (fun v => Complex.normSq (v 0)) = volume.restrict (Set.Icc (0 : ℝ) 1)

private theorem unitary_first_row (v : Spinor) (hv : star v ⬝ᵥ v = 1) :
    ∃ U : Matrix.unitaryGroup (Fin 2) ℂ, ∀ u : Spinor,
      ((U : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ u) 0 = star v ⬝ᵥ u := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := !![conj (v 0), conj (v 1); -v 1, v 0]
  have hv' : conj (v 0) * v 0 + conj (v 1) * v 1 = 1 := by
    simpa [dotProduct, Fin.sum_univ_two, Pi.star_apply] using hv
  have hM : M ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j
    all_goals simp [M, Matrix.mul_apply, Fin.sum_univ_two]
    all_goals first | exact hv' | simpa only [add_comm, mul_comm] using hv' | ring
  refine ⟨⟨M, hM⟩, fun u => ?_⟩
  simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.star_apply]

/-- Isotropy transfers the reference overlap law to every normalized guess. -/
theorem overlap_law (μ : Measure Spinor) (hμ : IsotropicQubit μ) (v : Spinor) (hv : star v ⬝ᵥ v = 1) :
    μ.map (overlapSq v) = volume.restrict (Set.Icc (0 : ℝ) 1) := by
  obtain ⟨U, hU⟩ := unitary_first_row v hv
  let transform := fun u : Spinor => (U : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ u
  have ht : Measurable transform := by
    unfold transform Matrix.mulVec dotProduct
    fun_prop
  have hf : Measurable (fun u : Spinor => Complex.normSq (u 0)) := by fun_prop
  have he : (fun u : Spinor => Complex.normSq (u 0)) ∘ transform = overlapSq v := by
    funext u
    simp [transform, overlapSq, hU]
  rw [← he, ← Measure.map_map hf ht, hμ.1 U, hμ.2]

/-- The uniform-overlap moment for a normalized guess on the Bloch sphere. -/
theorem overlap_moment (μ : Measure Spinor) (hμ : IsotropicQubit μ) (v : Spinor)
    (hv : star v ⬝ᵥ v = 1) (n : ℕ) :
    (∫ u, overlapSq v u ^ n ∂μ) = (1 : ℝ) / ((n + 1 : ℕ) : ℝ) := by
  have hm : Measurable (overlapSq v) := by
    unfold overlapSq dotProduct
    fun_prop
  calc
    _ = ∫ t : ℝ, t ^ n ∂(μ.map (overlapSq v)) := by
      symm
      exact integral_map hm.aemeasurable (by fun_prop)
    _ = _ := by
      rw [overlap_law μ hμ v hv, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), integral_pow]
      simp

private theorem trace_projector_mul {D : Type*} [Fintype D] (v u : D → ℂ) :
    (projector v * projector u).trace = (Complex.normSq (star v ⬝ᵥ u) : ℂ) := by
  rw [projector, projector, Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul, Matrix.trace_smul, Matrix.trace_vecMulVec,
    smul_eq_mul, dotProduct_star, dotProduct_comm u (star v)]
  exact Complex.mul_conj _

/-- The matrix trace of the physical outcome effect equals its weight
times the Nth power of the single-qubit squared overlap. -/
theorem angular_born {R : Type*} (N : ℕ) (θ w : R → ℝ) (r : R) (s : Fin (N + 1)) (u : Spinor) :
    ((effect N θ w r s * projector (symmetricKet N u)).trace).re =
      (w r / (N + 1 : ℕ)) * overlapSq (guess N (θ r) s) u ^ N := by
  rw [effect, Matrix.smul_mul, Matrix.trace_smul, trace_projector_mul, smul_eq_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.ofReal_re, symmetric_overlap, map_pow, overlapSq]

/-- Eq. (1) for the finite angular POVM and its actual rotated guesses. -/
noncomputable def meanFidelity {R : Type*} [Fintype R] (N : ℕ) (θ w : R → ℝ) (μ : Measure Spinor) : ℝ :=
  ∑ r, ∑ s : Fin (N + 1), ∫ u,
    ((effect N θ w r s * projector (symmetricKet N u)).trace).re * overlapSq (guess N (θ r) s) u ∂μ

/-- The finite angular design reaches mean fidelity (N+1)/(N+2)
under (12) and the isotropic qubit input law. -/
theorem angular_mean_fidelity {R : Type*} [Fintype R] (N : ℕ) (θ w : R → ℝ)
    (hp : PolarComplete N θ w) (μ : Measure Spinor) (hμ : IsotropicQubit μ) :
    meanFidelity N θ w μ = ((N + 1 : ℕ) : ℝ) / ((N + 2 : ℕ) : ℝ) := by
  have step (r : R) (s : Fin (N + 1)) :
      (∫ u, ((effect N θ w r s * projector (symmetricKet N u)).trace).re *
        overlapSq (guess N (θ r) s) u ∂μ) = (w r / (N + 1 : ℕ)) * ((1 : ℝ) / (N + 2 : ℕ)) := by
    simp_rw [angular_born, mul_assoc, ← pow_succ]
    rw [integral_const_mul, overlap_moment μ hμ _ (guess_normalized N (θ r) s) (N + 1)]
  unfold meanFidelity
  simp only [step, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hN : ((N + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
  have hc (r : R) : ((N + 1 : ℕ) : ℝ) * (w r / ((N + 1 : ℕ) : ℝ)) = w r := by
    rw [mul_comm, div_mul_cancel₀ _ hN]
  simp_rw [← mul_assoc, hc, ← Finset.sum_mul, angular_weight_sum N θ w hp]
  ring

end QatlibQuantumMeasurement.Papers.DerkaFinite97
