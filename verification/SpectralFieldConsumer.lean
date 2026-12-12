import QatlibQuantumMeasurement.Papers.SpectralTomo13.StationaryMoments

open QatlibQuantumMeasurement.Papers.SpectralTomo13

example : covariance 2 2 0 0 ≠ covariance 2 2 0 (1 / 2) ∧
    homodyne (covariance 2 2 0 0) = homodyne (covariance 2 2 0 (1 / 2)) := by
  exact ⟨covariance_ne_of_hidden_ne _ _ _ _ _ (by norm_num), homodyne_blind ..⟩

example : resonator 1 Complex.I 2 2 0 (1 / 2) -
    resonator 1 Complex.I 2 2 0 0 = 1 := by
  norm_num [resonator, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
