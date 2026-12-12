module

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.NormNum
import QatlibQuantumMeasurement.Papers.DeBurgh08.PlatonicFisher

open QatlibQuantumMeasurement.Papers.DeBurgh08

/-- Appendix A Eqs. (A1)–(A3): pure-state fidelity attains `1` at `η̂ = η` with vanishing gradient
and exact diagonal Hessian `H(π/2) = diag(-1/2, -1/2)`. -/
example : pureFidelity (Real.pi / 2) 0 (Real.pi / 2) 0 = 1 :=
  pureFidelity_self (Real.pi / 2) 0

example : HasDerivAt (fun θ' => pureFidelity (Real.pi / 2) 0 θ' 0) 0 (Real.pi / 2) :=
  hasDerivAt_pureFidelity_theta_self (Real.pi / 2) 0

example :
    HasDerivAt (fun φ' => deriv (fun t => pureFidelity (Real.pi / 2) 0 (Real.pi / 2) t) φ')
      (-1 / 2 : ℝ) 0 := by
  simpa [Real.sin_pi_div_two] using hasDerivAt_deriv_pureFidelity_phi_phi (Real.pi / 2) 0

/-- Sec. IV: all four antipodal Platonic measurement sets satisfy exact spherical 2-design isotropy. -/
example :
    IsSphericalTwoDesignAxes cubeAxes ∧
      IsSphericalTwoDesignAxes octaAxes ∧
      IsSphericalTwoDesignAxes dodecaAxes ∧
      IsSphericalTwoDesignAxes icosaAxes :=
  ⟨cubeAxes_isSphericalTwoDesign, octaAxes_isSphericalTwoDesign,
    dodecaAxes_isSphericalTwoDesign, icosaAxes_isSphericalTwoDesign⟩

/-- Appendix A Eq. (A10): point-fidelity Cramér–Rao bound for any unbiased covariance matrix
`V ≥ (1 / 𝒩) I⁻¹`. -/
example (V Iinv : Matrix (Fin 2) (Fin 2) ℝ)
    (hcrb : ∀ v : Fin 2 → ℝ,
      0 ≤ ∑ a : Fin 2, ∑ b : Fin 2, v a * (V a b - (1 / (10 : ℝ)) * Iinv a b) * v b) :
    1 + (1 / 2) * (fidelityHessian (Real.pi / 3) * V).trace ≤
      1 + (1 / (2 * (10 : ℝ))) * (fidelityHessian (Real.pi / 3) * Iinv).trace :=
  pointFidelity_cramerRao_bound (Real.pi / 3) 10 (by norm_num) V Iinv hcrb

/-- Sec. V & Appendix A Eq. (A11): exact Haar-averaged cube Cramér–Rao coefficient equals `13 / 12`. -/
example :
    ∫ θ in (0 : ℝ)..Real.pi,
        ((∫ φ in (0 : ℝ)..(2 * Real.pi), cubePointCoeff θ φ) / (2 * Real.pi)) *
          (Real.sin θ / 2) =
      13 / 12 :=
  cube_haar_average_cramerRao_coeff

/-- Appendix B Eqs. (B7)–(B8): exact single-qubit Quantum Chernoff prior normalization constant
`C = 4 / (π - 2)`. -/
example :
    ∫ r in (0 : ℝ)..1, chernoffRadialDensity (4 / (Real.pi - 2)) r = 1 :=
  chernoffRadialDensity_normalized
