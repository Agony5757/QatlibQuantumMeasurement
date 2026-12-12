module

import QatlibQuantumMeasurement.Papers.AubryHomodyne08.GaussianNoise

namespace QatlibQuantumMeasurement.Verification.AubryHomodyne08

open MeasureTheory ProbabilityTheory QatlibQuantumMeasurement.Papers.AubryHomodyne08

private noncomputable def vacuum : Measure ℝ := gaussianReal 0 (1 / 2)

/-- Vacuum quadrature at efficiency 1/2 keeps its raw Gaussian spectrum.
The correction applied to the rescaled observations recovers the clean
vacuum characteristic function at every frequency. -/
theorem vacuum_at_half_efficiency (t : ℝ) :
    charFun (noisyLaw (1 / 2) vacuum) t = charFun vacuum t ∧
      multiplier (1 / 2) t * charFun (rescaledLaw (1 / 2) vacuum) t =
        Complex.exp (-((t : ℂ) ^ 2 / 4)) := by
  let : IsFiniteMeasure vacuum := by unfold vacuum; infer_instance
  have hv (x : ℝ) : charFun vacuum x = Complex.exp (-((x : ℂ) ^ 2 / 4)) := by
    rw [vacuum, charFun_gaussianReal]
    congr 1
    norm_num
    ring
  constructor
  · rw [noisy_char_eq8 _ (by norm_num), hv, hv, ← Complex.exp_add]
    congr 1
    have hs : ((Real.sqrt (1 / 2) : ℝ) : ℂ) ^ 2 = 1 / 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      norm_num
    push_cast
    rw [mul_pow, hs]
    ring
  · rw [corrected_char _ (by norm_num) (by norm_num), hv]

end QatlibQuantumMeasurement.Verification.AubryHomodyne08
