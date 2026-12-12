import Mathlib.MeasureTheory.Integral.Bochner.Set
import QatlibQuantumMeasurement.Papers.LeastSqQST97.HarmonicDual

open Set MeasureTheory Matrix QatlibQuantumMeasurement.Papers.LeastSqQST97

private noncomputable def window : ℝ → ℝ :=
  (Ioc (0 : ℝ) 1).indicator fun _ => 1

private theorem window_pair (a b : Fin 1) (x : ℝ) :
    harmonicPair (fun _ => window) 1 a x *
      harmonicPair (fun _ => window) 1 b x = window x := by
  by_cases hx : x ∈ Ioc (0 : ℝ) 1 <;> simp [harmonicPair, window, hx]

private theorem window_integrable : Integrable window := by
  unfold window
  rw [integrable_indicator_iff measurableSet_Ioc]
  exact integrableOn_const (by simp [Real.volume_Ioc]) (by simp)

example :
    (∫ x, (harmonicKernel (fun _ => window) 1 (0 : Fin 1) x : ℂ) *
      harmonicFourierBlock (fun _ => window) (fun _ _ => Complex.I) 1 1 x) = Complex.I := by
  apply harmonic_reconstruct
  · intro a b
    simpa only [window_pair] using window_integrable
  · have hgram : harmonicGram (N := 1) (fun _ => window) 1 = 1 := by
      ext a b
      fin_cases a
      fin_cases b
      change (∫ x, harmonicPair (fun _ => window) 1 (0 : Fin 1) x *
        harmonicPair (fun _ => window) 1 (0 : Fin 1) x) = 1
      simp_rw [window_pair]
      norm_num [window, integral_indicator measurableSet_Ioc, setIntegral_const, Real.volume_Ioc]
    rw [hgram, Matrix.det_one]
    exact isUnit_one
