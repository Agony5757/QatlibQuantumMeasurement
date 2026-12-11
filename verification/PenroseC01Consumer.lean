module

import QatlibQuantumMeasurement.Concepts.MoorePenrose
import QatlibQuantumMeasurement.Papers.MotkaWillful21.RankCounterexample
import QatlibQuantumMeasurement.Papers.MotkaWillful21.ReverseOrder

namespace PenroseC01Consumer

open QatlibQuantumMeasurement.Concepts.MoorePenrose
open QatlibQuantumMeasurement.Papers.MotkaWillful21

/-- The diagonal matrix with entries `a` and `b`. -/
private def d2 (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal fun i => if i = 0 then a else b

private theorem d2_mul (a b c e : ℝ) : d2 a b * d2 c e = d2 (a * c) (b * e) := by
  unfold d2
  rw [Matrix.diagonal_mul_diagonal]
  apply congrArg Matrix.diagonal
  funext i
  fin_cases i <;> simp

private theorem d2_one : d2 1 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [d2]

/-- Pattern matrix diag(1, 2): two outcomes read from the two probes. -/
private def patternMat : Matrix (Fin 2) (Fin 2) ℝ := d2 1 2

/-- Probe matrix diag(3, 4): two signal parameters read from the two probes. -/
private def probeMat : Matrix (Fin 2) (Fin 2) ℝ := d2 3 4

private noncomputable def patternInvMat : Matrix (Fin 2) (Fin 2) ℝ := d2 1 (1 / 2)

private noncomputable def probeInvMat : Matrix (Fin 2) (Fin 2) ℝ := d2 (1 / 3) (1 / 4)

/-- The common reconstruction map diag(3, 2). -/
private def reconMat : Matrix (Fin 2) (Fin 2) ℝ := d2 3 2

/-- The detector-first design `F R⁺` is diag(1/3, 1/2). -/
private noncomputable def detMat : Matrix (Fin 2) (Fin 2) ℝ := d2 (1 / 3) (1 / 2)

private theorem patternInv_right : patternMat * patternInvMat = 1 := by
  rw [patternMat, patternInvMat, d2_mul]
  convert d2_one using 1
  all_goals norm_num

private theorem patternInv_left : patternInvMat * patternMat = 1 := by
  rw [patternMat, patternInvMat, d2_mul]
  convert d2_one using 1
  all_goals norm_num

private theorem probeInv_right : probeMat * probeInvMat = 1 := by
  rw [probeMat, probeInvMat, d2_mul]
  convert d2_one using 1
  all_goals norm_num

private theorem probeInv_left : probeInvMat * probeMat = 1 := by
  rw [probeMat, probeInvMat, d2_mul]
  convert d2_one using 1
  all_goals norm_num

private theorem detInv_right : detMat * reconMat = 1 := by
  rw [detMat, reconMat, d2_mul]
  convert d2_one using 1
  all_goals norm_num

private theorem detInv_left : reconMat * detMat = 1 := by
  rw [detMat, reconMat, d2_mul]
  convert d2_one using 1
  all_goals norm_num

private theorem probe_patternInv : probeMat * patternInvMat = reconMat := by
  rw [probeMat, patternInvMat, d2_mul, reconMat]
  congr 1
  all_goals norm_num

private theorem pattern_probeInv : patternMat * probeInvMat = detMat := by
  rw [patternMat, probeInvMat, d2_mul, detMat]
  congr 1
  all_goals norm_num

private noncomputable def pattern : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Matrix.toEuclideanLin patternMat

private noncomputable def probe : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Matrix.toEuclideanLin probeMat

private noncomputable def patternInv : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Matrix.toEuclideanLin patternInvMat

private noncomputable def probeInv : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Matrix.toEuclideanLin probeInvMat

private noncomputable def recon : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Matrix.toEuclideanLin reconMat

private theorem pattern_comp_patternInv : pattern ∘ₗ patternInv = LinearMap.id := by
  show Matrix.toEuclideanLin patternMat ∘ₗ Matrix.toEuclideanLin patternInvMat = _
  rw [← Matrix.toLpLin_mul_same, patternInv_right, Matrix.toLpLin_one]

private theorem patternInv_comp_pattern : patternInv ∘ₗ pattern = LinearMap.id := by
  show Matrix.toEuclideanLin patternInvMat ∘ₗ Matrix.toEuclideanLin patternMat = _
  rw [← Matrix.toLpLin_mul_same, patternInv_left, Matrix.toLpLin_one]

private theorem probe_comp_probeInv : probe ∘ₗ probeInv = LinearMap.id := by
  show Matrix.toEuclideanLin probeMat ∘ₗ Matrix.toEuclideanLin probeInvMat = _
  rw [← Matrix.toLpLin_mul_same, probeInv_right, Matrix.toLpLin_one]

private theorem probeInv_comp_probe : probeInv ∘ₗ probe = LinearMap.id := by
  show Matrix.toEuclideanLin probeInvMat ∘ₗ Matrix.toEuclideanLin probeMat = _
  rw [← Matrix.toLpLin_mul_same, probeInv_left, Matrix.toLpLin_one]

private theorem pattern_comp_probeInv : pattern ∘ₗ probeInv = Matrix.toEuclideanLin detMat := by
  show Matrix.toEuclideanLin patternMat ∘ₗ Matrix.toEuclideanLin probeInvMat = _
  rw [← Matrix.toLpLin_mul_same, pattern_probeInv]

private theorem probe_comp_patternInv : probe ∘ₗ patternInv = recon := by
  show Matrix.toEuclideanLin probeMat ∘ₗ Matrix.toEuclideanLin patternInvMat = _
  rw [← Matrix.toLpLin_mul_same, probe_patternInv]
  rfl

private theorem pattern_injective : Function.Injective pattern :=
  (show Function.LeftInverse patternInv pattern from fun x => by
    have h := LinearMap.congr_fun patternInv_comp_pattern x
    simpa using h).injective

private theorem probe_injective : Function.Injective probe :=
  (show Function.LeftInverse probeInv probe from fun x => by
    have h := LinearMap.congr_fun probeInv_comp_probe x
    simpa using h).injective

private theorem pinv_pattern : pinv pattern = patternInv :=
  pinv_eq_of_bijective pattern_comp_patternInv patternInv_comp_pattern

private theorem pinv_probe : pinv probe = probeInv :=
  pinv_eq_of_bijective probe_comp_probeInv probeInv_comp_probe

private theorem pinv_det : pinv (Matrix.toEuclideanLin detMat) = recon :=
  pinv_eq_of_bijective (by
    show Matrix.toEuclideanLin detMat ∘ₗ Matrix.toEuclideanLin reconMat = _
    rw [← Matrix.toLpLin_mul_same, detInv_right, Matrix.toLpLin_one]) (by
    show Matrix.toEuclideanLin reconMat ∘ₗ Matrix.toEuclideanLin detMat = _
    rw [← Matrix.toLpLin_mul_same, detInv_left, Matrix.toLpLin_one])

/-- For the pattern matrix diag(1, 2) and the probe matrix diag(3, 4), the
detector-first estimate and the data-pattern estimate of any data vector `y`
both equal diag(3, 2) y. -/
theorem both_reconstructions (y : EuclideanSpace ℝ (Fin 2)) :
    pinv (pattern ∘ₗ pinv probe) y = recon y ∧ probe (pinv pattern y) = recon y := by
  have hEq := detectorEqPattern pattern probe pattern_injective probe_injective y
  rw [pinv_probe, pinv_pattern] at hEq
  refine ⟨?_, ?_⟩
  · rw [show pattern ∘ₗ pinv probe = pattern ∘ₗ probeInv by rw [pinv_probe],
      pattern_comp_probeInv, pinv_det]
  · rw [pinv_pattern]
    have h := LinearMap.congr_fun probe_comp_patternInv y
    simpa using h

/-- With ordinary inverses the identity is the reverse order of regular
inverses, and the common map is again diag(3, 2). -/
theorem regular_case :
    pinv (pattern ∘ₗ probeInv) = recon := by
  rw [reverseOrderBijective pattern probe pattern_comp_patternInv patternInv_comp_pattern
    probe_comp_probeInv probeInv_comp_probe, probe_comp_patternInv]

/-- The full-rank hypothesis cannot be dropped: the rank-one pattern matrix
keeps the two reconstructions apart. -/
theorem rank_needed :
    pinv (Matrix.toEuclideanLin rankFailPattern ∘ₗ
        pinv (Matrix.toEuclideanLin rankFailProbe)) ≠
      Matrix.toEuclideanLin rankFailProbe ∘ₗ pinv (Matrix.toEuclideanLin rankFailPattern) :=
  reverseOrderNeedsRank

/-- The common reconstruction sends the first unit data vector to three times
that vector. -/
theorem recon_first_basis :
    recon (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 3 := by
  show Matrix.toEuclideanLin reconMat (EuclideanSpace.single 0 1) = _
  rw [Matrix.toLpLin_apply, PiLp.ofLp_single, reconMat, d2, Matrix.diagonal_mulVec_single,
    PiLp.toLp_single]
  congr 1
  norm_num

/-- The data-pattern estimate of the first unit data vector is three times
that vector, and the detector-first estimate returns the same parameters. -/
theorem estimates_first_basis :
    probe (pinv pattern (EuclideanSpace.single 0 1)) = EuclideanSpace.single 0 3
      ∧ pinv (pattern ∘ₗ pinv probe) (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 3 := by
  obtain ⟨h1, h2⟩ := both_reconstructions (EuclideanSpace.single 0 1)
  rw [recon_first_basis] at h1 h2
  exact ⟨h2, h1⟩

end PenroseC01Consumer
