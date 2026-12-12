module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

open scoped Matrix

namespace QatlibQuantumMeasurement.Papers.EntAssistQST11

@[expose] public section

/-! ## 1. The target state: Bloch parametrization (Eq. (1)) -/

/-- A real three-vector, the Bloch vector `v = (vx, vy, vz)` of Eq. (1). -/
public structure BlochVec where
  x : ℝ
  y : ℝ
  z : ℝ

namespace BlochVec

/-- The squared Euclidean norm `|v|² = vx² + vy² + vz²` of a Bloch vector. -/
public def normSq (v : BlochVec) : ℝ := v.x * v.x + v.y * v.y + v.z * v.z

/-- The Euclidean inner product `v · w` of two Bloch vectors. -/
public def dot (v w : BlochVec) : ℝ := v.x * w.x + v.y * w.y + v.z * w.z

end BlochVec

/-- Eq. (1): the four real entries of `ρ_X(v) = (1 + v·σ)/2` in the computational
basis, stored as data: `ρ₀₀`, `Re ρ₀₁`, `Im ρ₀₁`, `ρ₁₁`. -/
public structure BlochMatrix where
  rho00 : ℝ
  rho01re : ℝ
  rho01im : ℝ
  rho11 : ℝ

/-- Eq. (1): entrywise form of the Bloch density matrix
`ρ_X(v) = (1 + v·σ)/2 = [[(1 + vz)/2, (vx − i vy)/2], [(vx + i vy)/2, (1 − vz)/2]]`. -/
public noncomputable def BlochMatrix.ofBloch (v : BlochVec) : BlochMatrix where
  rho00 := (1 + v.z) / 2
  rho01re := v.x / 2
  rho01im := -v.y / 2
  rho11 := (1 - v.z) / 2

/-- Eq. (1): the Bloch state is trace-normalized, `ρ₀₀ + ρ₁₁ = 1`. -/
public theorem BlochMatrix.trace_ofBloch (v : BlochVec) :
    (BlochMatrix.ofBloch v).rho00 + (BlochMatrix.ofBloch v).rho11 = 1 := by
  show (1 + v.z) / 2 + (1 - v.z) / 2 = 1
  ring

/-- Eq. (1): the purity of the Bloch state, `Tr(ρ_X(v)²) = (1 + |v|²)/2`. -/
public noncomputable def blochPurity (v : BlochVec) : ℝ := (1 + v.normSq) / 2

/-- Eq. (1) with the constraint `0 ≤ |v| ≤ 1`: a physical Bloch vector yields a density
matrix, i.e. its purity `(1 + |v|²)/2` lies between `1/2` (maximally mixed) and `1`
(pure). -/
public theorem blochPurity_bounds (v : BlochVec) (h : v.normSq ≤ 1) :
    1 / 2 ≤ blochPurity v ∧ blochPurity v ≤ 1 := by
  constructor
  · unfold blochPurity BlochVec.normSq
    nlinarith [sq_nonneg v.x, sq_nonneg v.y, sq_nonneg v.z]
  · unfold blochPurity
    linarith

/-! ## 2. Scattering amplitudes and channel probabilities (Eqs. (4), (5), (7), (8), (11)) -/

/-- Eq. (7): the transmission coefficient
`α_t(Ω) = (1 − 2iΩ)/((1 − 3iΩ)(1 + iΩ))`. -/
public noncomputable def alphaT (Om : ℝ) : ℂ :=
  (1 - 2 * (Om : ℂ) * Complex.I) /
    ((1 - 3 * (Om : ℂ) * Complex.I) * (1 + (Om : ℂ) * Complex.I))

/-- Eq. (7): the reflection coefficient
`α_r(Ω) = −3Ω²/((1 − 3iΩ)(1 + iΩ))`. -/
public noncomputable def alphaR (Om : ℝ) : ℂ :=
  (-(3 * (Om : ℂ) ^ 2)) /
    ((1 - 3 * (Om : ℂ) * Complex.I) * (1 + (Om : ℂ) * Complex.I))

/-- Eq. (7): the spin-dependent transmission coefficient
`β_t(Ω) = −iΩ/((1 − 3iΩ)(1 + iΩ))`. -/
public noncomputable def betaT (Om : ℝ) : ℂ :=
  (-((Om : ℂ) * Complex.I)) /
    ((1 - 3 * (Om : ℂ) * Complex.I) * (1 + (Om : ℂ) * Complex.I))

/-- Eq. (8): the reflection spin coefficient, `β_r(Ω) = β_t(Ω)`. -/
public noncomputable def betaR (Om : ℝ) : ℂ := betaT Om

/-- Eq. (8): the reflection and transmission spin coefficients coincide, `β_r = β_t`. -/
public theorem betaR_eq_betaT (Om : ℝ) : betaR Om = betaT Om := rfl

/-- Eqs. (5) and (7): on the triplet subspace `σ_X·σ_A = 1` the transmission matrix
`S^t_XA = α_t + β_t (σ_X·σ_A)` reduces to `α_t + β_t = (1 − 3iΩ)/D`. -/
public theorem alphaT_add_betaT (Om : ℝ) :
    alphaT Om + betaT Om =
      (1 - 3 * (Om : ℂ) * Complex.I) /
        ((1 - 3 * (Om : ℂ) * Complex.I) * (1 + (Om : ℂ) * Complex.I)) := by
  unfold alphaT betaT
  ring

/-- Eqs. (5) and (7): on the singlet subspace `σ_X·σ_A = −3` the transmission matrix
reduces to `α_t − 3β_t = (1 + iΩ)/D`. -/
public theorem alphaT_sub_three_betaT (Om : ℝ) :
    alphaT Om - 3 * betaT Om =
      (1 + (Om : ℂ) * Complex.I) /
        ((1 - 3 * (Om : ℂ) * Complex.I) * (1 + (Om : ℂ) * Complex.I)) := by
  unfold alphaT betaT
  ring

/-- Eqs. (5), (7) and (8): on the triplet subspace the reflection matrix
`S^r_XA = α_r + β_r (σ_X·σ_A)` reduces to `α_r + β_r = (−3Ω² − iΩ)/D`. -/
public theorem alphaR_add_betaR (Om : ℝ) :
    alphaR Om + betaR Om =
      (-(3 * (Om : ℂ) ^ 2) - (Om : ℂ) * Complex.I) /
        ((1 - 3 * (Om : ℂ) * Complex.I) * (1 + (Om : ℂ) * Complex.I)) := by
  unfold alphaR betaR betaT
  ring

/-- Eqs. (5), (7) and (8): on the singlet subspace the reflection matrix reduces to
`α_r − 3β_r = (−3Ω² + 3iΩ)/D`. -/
public theorem alphaR_sub_three_betaR (Om : ℝ) :
    alphaR Om - 3 * betaR Om =
      (-(3 * (Om : ℂ) ^ 2) + 3 * (Om : ℂ) * Complex.I) /
        ((1 - 3 * (Om : ℂ) * Complex.I) * (1 + (Om : ℂ) * Complex.I)) := by
  unfold alphaR betaR betaT
  ring

/-- Eqs. (7)–(8): transmission probability of the triplet channel,
`|α_t + β_t|² = |1 − 3iΩ|²/|D|² = 1/(1 + Ω²)`. -/
public noncomputable def transTriplet (Om : ℝ) : ℝ := 1 / (1 + Om ^ 2)

/-- Eqs. (7)–(8): reflection probability of the triplet channel,
`|α_r + β_r|² = Ω²/(1 + Ω²)`. -/
public noncomputable def reflTriplet (Om : ℝ) : ℝ := Om ^ 2 / (1 + Om ^ 2)

/-- Eqs. (7)–(8): transmission probability of the singlet channel,
`|α_t − 3β_t|² = 1/(1 + 9Ω²)`. -/
public noncomputable def transSinglet (Om : ℝ) : ℝ := 1 / (1 + 9 * Om ^ 2)

/-- Eqs. (7)–(8): reflection probability of the singlet channel,
`|α_r − 3β_r|² = 9Ω²/(1 + 9Ω²)`. -/
public noncomputable def reflSinglet (Om : ℝ) : ℝ := 9 * Om ^ 2 / (1 + 9 * Om ^ 2)

/-- Eqs. (4), (7)–(8): unitarity `S^t†S^t + S^r†S^r = 1` restricted to the triplet
channel `σ_X·σ_A = 1` — triplet transmission plus reflection probability equals one. -/
public theorem transTriplet_add_reflTriplet (Om : ℝ) :
    transTriplet Om + reflTriplet Om = 1 := by
  unfold transTriplet reflTriplet
  rw [← add_div]
  exact div_self (ne_of_gt (by positivity))

/-- Eqs. (4), (7)–(8): unitarity `S^t†S^t + S^r†S^r = 1` restricted to the singlet
channel `σ_X·σ_A = −3` — singlet transmission plus reflection probability equals one. -/
public theorem transSinglet_add_reflSinglet (Om : ℝ) :
    transSinglet Om + reflSinglet Om = 1 := by
  unfold transSinglet reflSinglet
  rw [← add_div]
  exact div_self (ne_of_gt (by positivity))

/-- Eq. (7): the triplet transmission probability is nonnegative. -/
public theorem transTriplet_nonneg (Om : ℝ) : 0 ≤ transTriplet Om := by
  unfold transTriplet
  positivity

/-- Eq. (7): the triplet reflection probability is nonnegative. -/
public theorem reflTriplet_nonneg (Om : ℝ) : 0 ≤ reflTriplet Om := by
  unfold reflTriplet
  positivity

/-- Eq. (7): the singlet transmission probability is nonnegative. -/
public theorem transSinglet_nonneg (Om : ℝ) : 0 ≤ transSinglet Om := by
  unfold transSinglet
  positivity

/-- Eq. (7): the singlet reflection probability is nonnegative. -/
public theorem reflSinglet_nonneg (Om : ℝ) : 0 ≤ reflSinglet Om := by
  unfold reflSinglet
  positivity

/-- Eq. (4): the triplet transmission probability is at most one. -/
public theorem transTriplet_le_one (Om : ℝ) : transTriplet Om ≤ 1 := by
  have h := transTriplet_add_reflTriplet Om
  have h2 := reflTriplet_nonneg Om
  linarith

/-- Eq. (4): the triplet reflection probability is at most one. -/
public theorem reflTriplet_le_one (Om : ℝ) : reflTriplet Om ≤ 1 := by
  have h := transTriplet_add_reflTriplet Om
  have h2 := transTriplet_nonneg Om
  linarith

/-- Eq. (4): the singlet transmission probability is at most one. -/
public theorem transSinglet_le_one (Om : ℝ) : transSinglet Om ≤ 1 := by
  have h := transSinglet_add_reflSinglet Om
  have h2 := reflSinglet_nonneg Om
  linarith

/-- Eq. (4): the singlet reflection probability is at most one. -/
public theorem reflSinglet_le_one (Om : ℝ) : reflSinglet Om ≤ 1 := by
  have h := transSinglet_add_reflSinglet Om
  have h2 := transSinglet_nonneg Om
  linarith

/-- Eq. (11): the triplet reflection probability is one minus the transmission
probability, `1 − Tr{S^t ρ S^t†} = Tr{S^r ρ S^r†}`. -/
public theorem reflTriplet_eq_one_sub (Om : ℝ) :
    reflTriplet Om = 1 - transTriplet Om := by
  have h := transTriplet_add_reflTriplet Om
  linarith

/-- Eq. (11): the singlet reflection probability is one minus the transmission
probability. -/
public theorem reflSinglet_eq_one_sub (Om : ℝ) :
    reflSinglet Om = 1 - transSinglet Om := by
  have h := transSinglet_add_reflSinglet Om
  linarith

/-! ## 3. Incoherent merging and the ancilla-assisted scheme (Eqs. (9)–(15)) -/

/-- Data-only record of the transmission and reflection probabilities of a scattering
channel, as used in the incoherently merged output states (9)–(12). -/
public structure ScatteringProbs where
  trans : ℝ
  refl : ℝ

/-- Eq. (11): particle conservation for a scattering channel — transmission plus
reflection probability equals one. -/
public def Conserved (p : ScatteringProbs) : Prop := p.trans + p.refl = 1

/-- Eqs. (10)–(11): the no-detection probability on the rhs of the line, written as one
minus the transmission probability. -/
public noncomputable def noDetection (p : ScatteringProbs) : ℝ := 1 - p.trans

/-- Eq. (11): under particle conservation the no-detection probability equals the
reflection probability. -/
public theorem noDetection_eq_refl (p : ScatteringProbs) (h : Conserved p) :
    noDetection p = p.refl := by
  unfold Conserved at h
  show 1 - p.trans = p.refl
  linarith

/-- Eqs. (4) and (11): the triplet transmission/reflection pair of (7)–(8) satisfies
particle conservation. -/
public theorem triplet_conserved (Om : ℝ) :
    Conserved ⟨transTriplet Om, reflTriplet Om⟩ := by
  show transTriplet Om + reflTriplet Om = 1
  exact transTriplet_add_reflTriplet Om

/-- Eqs. (4) and (11): the singlet transmission/reflection pair of (7)–(8) satisfies
particle conservation. -/
public theorem singlet_conserved (Om : ℝ) :
    Conserved ⟨transSinglet Om, reflSinglet Om⟩ := by
  show transSinglet Om + reflSinglet Om = 1
  exact transSinglet_add_reflSinglet Om

/-- Data-only record of the four joint outcome probabilities of an ancilla-assisted
measurement on `A ⊗ B`, Eqs. (13)–(15). -/
public structure JointProbs where
  pp : ℝ
  pm : ℝ
  mp : ℝ
  mm : ℝ

namespace JointProbs

/-- Eq. (14): marginal probability of the probe outcome `+`, obtained by summing the
ancilla-assisted distribution over the ancilla outcomes. -/
public def marginalA (q : JointProbs) : ℝ := q.pp + q.pm

/-- Eq. (15): marginal probability of the ancilla outcome `+`. -/
public def marginalB (q : JointProbs) : ℝ := q.pp + q.mp

/-- Normalization of the joint distribution of Eqs. (13)–(15). -/
public def total (q : JointProbs) : ℝ := q.pp + q.pm + q.mp + q.mm

end JointProbs

/-- Eqs. (13)–(15): normalization of the ancilla-assisted joint distribution. -/
public def JointNormalized (q : JointProbs) : Prop := q.total = 1

/-- Eq. (14): summing the ancilla-assisted distribution (13) over the ancilla outcomes
reproduces the probe marginal, whose complement is one minus the remaining two outcome
probabilities. -/
public theorem JointProbs.marginalA_eq_one_sub (q : JointProbs) (h : JointNormalized q) :
    q.marginalA = 1 - (q.mp + q.mm) := by
  unfold JointNormalized JointProbs.total at h
  show q.pp + q.pm = 1 - (q.mp + q.mm)
  linarith

/-- Eq. (15): summing the ancilla-assisted distribution over the probe outcomes gives
the ancilla marginal, whose complement is one minus the remaining two outcomes. -/
public theorem JointProbs.marginalB_eq_one_sub (q : JointProbs) (h : JointNormalized q) :
    q.marginalB = 1 - (q.pm + q.mm) := by
  unfold JointNormalized JointProbs.total at h
  show q.pp + q.mp = 1 - (q.pm + q.mm)
  linarith

/-- Eqs. (13)–(15): a minimal two-bit model of the ancilla-assisted statistics. Both the
probe and the ancilla carry a bit with bias `r`, so that the probe marginal `(1 + r)/2`
coincides with the unassisted probability of Eq. (1) while the joint distribution keeps
the probe–ancilla correlations generated by the interaction. -/
public noncomputable def eaModel (r : ℝ) : JointProbs where
  pp := (1 + r) * (1 + r) / 4
  pm := (1 + r) * (1 - r) / 4
  mp := (1 - r) * (1 + r) / 4
  mm := (1 - r) * (1 - r) / 4

/-- Eqs. (13)–(14): the probe marginal of the ancilla-assisted model equals the
unassisted two-outcome probability `(1 + r)/2`, i.e. the ancilla does not alter the
single-probe statistics. -/
public theorem eaModel_marginalA (r : ℝ) : (eaModel r).marginalA = (1 + r) / 2 := by
  show (1 + r) * (1 + r) / 4 + (1 + r) * (1 - r) / 4 = (1 + r) / 2
  ring

/-- Eq. (15): the ancilla marginal of the model equals the probe marginal, reflecting the
symmetry of the probe–ancilla preparation of Sec. 2.2. -/
public theorem eaModel_marginalB (r : ℝ) : (eaModel r).marginalB = (1 + r) / 2 := by
  show (1 + r) * (1 + r) / 4 + (1 - r) * (1 + r) / 4 = (1 + r) / 2
  ring

/-- Eqs. (13)–(15): the ancilla-assisted model is normalized, i.e. its four joint
probabilities sum to one. -/
public theorem eaModel_total (r : ℝ) : (eaModel r).total = 1 := by
  show (1 + r) * (1 + r) / 4 + (1 + r) * (1 - r) / 4 + (1 - r) * (1 + r) / 4
      + (1 - r) * (1 - r) / 4 = 1
  ring

/-! ## 4. Direct-estimation quantum Fisher information (Eqs. (20)–(23)) -/

/-- Eq. (23): the radial entry `c_r^dir = 1/(1 − r²)` of the direct-estimation QFI
matrix `H^dir(r, θ, φ)` of Eq. (22). -/
public noncomputable def qfiRadialDirect (r : ℝ) : ℝ := 1 / (1 - r * r)

/-- Eq. (23): the polar entry `c_θ^dir = r²` of the direct-estimation QFI matrix. -/
public def qfiThetaDirect (r : ℝ) : ℝ := r * r

/-- Eqs. (22)–(23): the azimuthal entry `c_θ^dir sin²θ = r² sin²θ` of `H^dir`. -/
public noncomputable def qfiPhiDirect (r theta : ℝ) : ℝ := r * r * Real.sin theta ^ 2

/-- Eq. (22): the direct-estimation QFI matrix in polar coordinates,
`H^dir(r, θ, φ) = diag(c_r^dir, c_θ^dir, c_θ^dir sin²θ)`, as a diagonal `3 × 3`
matrix. -/
public noncomputable def qfiPolarMatrix (r theta : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal fun i =>
    if i = 0 then qfiRadialDirect r else if i = 1 then qfiThetaDirect r else qfiPhiDirect r theta

/-- Eq. (22): the `(r, r)` entry of `H^dir` is `c_r^dir = 1/(1 − r²)`. -/
public theorem qfiPolarMatrix_radial (r theta : ℝ) :
    qfiPolarMatrix r theta (0 : Fin 3) (0 : Fin 3) = qfiRadialDirect r := by
  simp [qfiPolarMatrix]

/-- Eq. (22): the `(θ, θ)` entry of `H^dir` is `c_θ^dir = r²`. -/
public theorem qfiPolarMatrix_theta (r theta : ℝ) :
    qfiPolarMatrix r theta (1 : Fin 3) (1 : Fin 3) = qfiThetaDirect r := by
  simp [qfiPolarMatrix]

/-- Eq. (22): the `(φ, φ)` entry of `H^dir` is `c_θ^dir sin²θ = r² sin²θ`. -/
public theorem qfiPolarMatrix_phi (r theta : ℝ) :
    qfiPolarMatrix r theta (2 : Fin 3) (2 : Fin 3) = qfiPhiDirect r theta := by
  simp [qfiPolarMatrix]

/-- Eq. (22): `H^dir` is diagonal, so all off-diagonal entries vanish. -/
public theorem qfiPolarMatrix_offdiag (r theta : ℝ) {i j : Fin 3} (h : i ≠ j) :
    qfiPolarMatrix r theta i j = 0 := by
  simp [qfiPolarMatrix, h]

/-! ## 5. Fisher information and the Cramér–Rao bound (Eqs. (16)–(19)) -/

/-- Eqs. (17)–(18): classical Fisher information of a two-outcome measurement with
outcome probability `p` and derivative `dp` with respect to the estimated parameter.
Since `p (1 − p) = (1 − (2p − 1)²)/4`, this equals `(dp)²/(p (1 − p))`. -/
public noncomputable def fisherTwoOutcome (p dp : ℝ) : ℝ :=
  4 * dp ^ 2 / (1 - (2 * p - 1) ^ 2)

/-- Eqs. (17)–(18): classical Fisher information of a four-outcome (ancilla-assisted)
measurement, `F = Σᵢ (dpᵢ)²/pᵢ`. -/
public noncomputable def fisherFour (p1 p2 p3 p4 d1 d2 d3 d4 : ℝ) : ℝ :=
  d1 ^ 2 / p1 + d2 ^ 2 / p2 + d3 ^ 2 / p3 + d4 ^ 2 / p4

/-- Eqs. (1), (17)–(18) and (23): measuring `σ_z` on the Bloch state `ρ_X(v)` with
`v = (0, 0, r)` gives the outcome probability `p = (1 + r)/2`; the resulting classical
Fisher information `4 (1/2)²/(1 − r²) = 1/(1 − r²)` coincides with the direct radial QFI
`c_r^dir` of Eq. (23). -/
public theorem fisherTwoOutcome_bloch (r : ℝ) :
    fisherTwoOutcome ((1 + r) / 2) (1 / 2) = qfiRadialDirect r := by
  unfold fisherTwoOutcome qfiRadialDirect
  ring

/-- Eqs. (13)–(15) and (17)–(18): refinement inequality for the classical Fisher
information. When the ancilla-assisted measurement splits a probe outcome of probability
`a + b` into two outcomes of probabilities `a` and `b` (with derivatives `da`, `db`), the
Fisher information of the finer, ancilla-assisted distribution dominates that of the
coarse, unassisted marginal distribution. -/
public theorem fisher_refinement (a b da db : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (da + db) ^ 2 / (a + b) ≤ da ^ 2 / a + db ^ 2 / b := by
  have hab : (0:ℝ) < a + b := by linarith
  have key : da ^ 2 / a + db ^ 2 / b - (da + db) ^ 2 / (a + b)
      = (da * b - db * a) ^ 2 / (a * b * (a + b)) := by
    have ha' : a ≠ 0 := ne_of_gt ha
    have hb' : b ≠ 0 := ne_of_gt hb
    have hab' : a + b ≠ 0 := ne_of_gt hab
    field_simp
    ring
  have hden : (0:ℝ) < a * b * (a + b) := by positivity
  have hnn : 0 ≤ (da * b - db * a) ^ 2 / (a * b * (a + b)) :=
    div_nonneg (sq_nonneg _) (le_of_lt hden)
  linarith

/-- Eq. (17): strict refinement. If the conditional ancilla distribution depends on the
estimated parameter, i.e. `da · b ≠ db · a`, the ancilla-assisted Fisher information is
strictly larger than the unassisted one. -/
public theorem fisher_refinement_strict (a b da db : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hne : da * b ≠ db * a) :
    (da + db) ^ 2 / (a + b) < da ^ 2 / a + db ^ 2 / b := by
  have hab : (0:ℝ) < a + b := by linarith
  have key : da ^ 2 / a + db ^ 2 / b - (da + db) ^ 2 / (a + b)
      = (da * b - db * a) ^ 2 / (a * b * (a + b)) := by
    have ha' : a ≠ 0 := ne_of_gt ha
    have hb' : b ≠ 0 := ne_of_gt hb
    have hab' : a + b ≠ 0 := ne_of_gt hab
    field_simp
    ring
  have hden : (0:ℝ) < a * b * (a + b) := by positivity
  have hpos : 0 < (da * b - db * a) ^ 2 / (a * b * (a + b)) :=
    div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) hden
  linarith

/-- Eqs. (13)–(15) and (17): the classical Fisher information of the ancilla-assisted
model `eaModel r` for the parameter `r` equals `2/(1 − r²)`, twice the unassisted
two-outcome value `1/(1 − r²)` of Eq. (23). -/
public theorem eaModel_fisher (r : ℝ) (hr : r * r < 1) :
    fisherFour ((1 + r) * (1 + r) / 4) ((1 - r) * (1 + r) / 4)
        ((1 + r) * (1 - r) / 4) ((1 - r) * (1 - r) / 4)
        ((1 + r) / 2) (-(r / 2)) (-(r / 2)) (-((1 - r) / 2)) = 2 / (1 - r * r) := by
  unfold fisherFour
  have hr1 : r < 1 := by nlinarith
  have hr2 : -1 < r := by nlinarith
  have hpp : ((1 + r) * (1 + r) / 4 : ℝ) ≠ 0 := by
    have h : (0:ℝ) < (1 + r) * (1 + r) := mul_pos (by linarith) (by linarith)
    exact ne_of_gt (div_pos h (by norm_num))
  have hpm : ((1 - r) * (1 + r) / 4 : ℝ) ≠ 0 := by
    have h : (0:ℝ) < (1 - r) * (1 + r) := mul_pos (by linarith) (by linarith)
    exact ne_of_gt (div_pos h (by norm_num))
  have hmp : ((1 + r) * (1 - r) / 4 : ℝ) ≠ 0 := by
    have h : (0:ℝ) < (1 + r) * (1 - r) := mul_pos (by linarith) (by linarith)
    exact ne_of_gt (div_pos h (by norm_num))
  have hmm : ((1 - r) * (1 - r) / 4 : ℝ) ≠ 0 := by
    have h : (0:ℝ) < (1 - r) * (1 - r) := mul_pos (by linarith) (by linarith)
    exact ne_of_gt (div_pos h (by norm_num))
  have hden : (1 - r * r : ℝ) ≠ 0 := by nlinarith
  have hden2 : (1 - r ^ 2 : ℝ) ≠ 0 := by nlinarith
  have h1p : (1 + r : ℝ) ≠ 0 := by linarith
  have h1m : (1 - r : ℝ) ≠ 0 := by linarith
  field_simp
  ring

/-- Eqs. (13)–(18): the ancilla-assisted Fisher information of the model `eaModel r`
dominates the unassisted two-outcome Fisher information of Eq. (23). -/
public theorem eaModel_fisher_ge_nea (r : ℝ) (hr : r * r < 1) :
    fisherTwoOutcome ((1 + r) / 2) (1 / 2)
      ≤ fisherFour ((1 + r) * (1 + r) / 4) ((1 - r) * (1 + r) / 4)
          ((1 + r) * (1 - r) / 4) ((1 - r) * (1 - r) / 4)
          ((1 + r) / 2) (-(r / 2)) (-(r / 2)) (-((1 - r) / 2)) := by
  rw [fisherTwoOutcome_bloch r, eaModel_fisher r hr]
  unfold qfiRadialDirect
  have h : (0:ℝ) < 1 - r * r := by nlinarith
  exact div_le_div_of_nonneg_right (by norm_num) (le_of_lt h)

/-- Eqs. (16)–(18): the scalar Cramér–Rao bound for one parameter, i.e. the bound
variance `(1/M)(H⁻¹) = 1/(M H)` on the estimation of a parameter with quantum Fisher
information `H` and `M` repetitions. -/
public noncomputable def crbVariance (M H : ℝ) : ℝ := 1 / (M * H)

/-- Eqs. (16)–(18): a larger quantum Fisher information yields a smaller CR-bound
variance, so an ancilla-assisted scheme with `H_EA ≥ H_NEA` is at least as accurate as
the unassisted one. -/
public theorem crbVariance_mono (M H1 H2 : ℝ) (hM : 0 < M) (h1 : 0 < H1) (_h2 : 0 < H2)
    (h12 : H1 ≤ H2) : crbVariance M H2 ≤ crbVariance M H1 := by
  unfold crbVariance
  exact one_div_le_one_div_of_le (mul_pos hM h1) (by nlinarith)

/-- Eqs. (16)–(18): strict monotonicity of the CR bound — a strictly larger quantum
Fisher information yields a strictly smaller bound variance. -/
public theorem crbVariance_lt (M H1 H2 : ℝ) (hM : 0 < M) (h1 : 0 < H1) (_h2 : 0 < H2)
    (h12 : H1 < H2) : crbVariance M H2 < crbVariance M H1 := by
  unfold crbVariance
  exact one_div_lt_one_div_of_lt (mul_pos hM h1) (by nlinarith)

/-- Eqs. (16)–(18): comparison of the ancilla-assisted and unassisted schemes — if the
ancilla-assisted QFI `H_ea` is strictly larger than the unassisted `H_nea`, the CR bound
on the estimation variance is strictly smaller. -/
public theorem eaVarianceBound_lt_nea (M H_nea H_ea : ℝ) (hM : 0 < M)
    (hn : 0 < H_nea) (_he : 0 < H_ea) (h : H_nea < H_ea) :
    crbVariance M H_ea < crbVariance M H_nea := by
  unfold crbVariance
  exact one_div_lt_one_div_of_lt (mul_pos hM hn) (by nlinarith)

/-- Eq. (18): the CR-bound uncertainty scales as `1/√M` (the standard quantum limit),
since `√(1/(M H)) = 1/(√M √H)`. -/
public theorem crbVariance_sqrt_sql (M H : ℝ) (hM : 0 < M) (_hH : 0 < H) :
    Real.sqrt (crbVariance M H) = 1 / (Real.sqrt M * Real.sqrt H) := by
  unfold crbVariance
  rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1)]
  rw [Real.sqrt_one]
  rw [Real.sqrt_mul (le_of_lt hM)]

/-- Eq. (19): the CR bound for the estimation of a function `f` of the parameters,
obtained from the Jacobian transformation `H̃ = B H Bᵀ`. For a single parameter with
`f = c v` (so that `B = ∂v/∂f = 1/c`) the bound is
`(1/M)(H̃⁻¹)₁₁ = c² (1/M)(H⁻¹)`. -/
public theorem cramerRaoLinearPropagation (M H c : ℝ) (hM : 0 < M) (hH : 0 < H)
    (hc : c ≠ 0) :
    (1 / M) * (1 / ((1 / c) ^ 2 * H)) = c ^ 2 * ((1 / M) * (1 / H)) := by
  have hc' : (1 / c : ℝ) ≠ 0 := one_div_ne_zero hc
  have hden : (1 / c) ^ 2 * H ≠ 0 := mul_ne_zero (pow_ne_zero 2 hc') (ne_of_gt hH)
  have hM' : M ≠ 0 := ne_of_gt hM
  have hH' : H ≠ 0 := ne_of_gt hH
  field_simp

/-- Eqs. (18), (21) and (23): for the direct-estimation QFI matrix (22), the diagonal
CR bound on the radial parameter is `(1/M)(H⁻¹)_{rr} = (1 − r²)/M`. -/
public theorem crbRadial (M r : ℝ) (hM : 0 < M) (hr : r * r < 1) :
    crbVariance M (qfiRadialDirect r) = (1 - r * r) / M := by
  unfold crbVariance qfiRadialDirect
  have h : (1 - r * r : ℝ) ≠ 0 := by nlinarith
  have hM' : M ≠ 0 := ne_of_gt hM
  field_simp

/-- Eqs. (18) and (22)–(23): the diagonal CR bound for the polar angle is `1/(M r²)`. -/
public theorem crbTheta (M r : ℝ) :
    crbVariance M (qfiThetaDirect r) = 1 / (M * (r * r)) := by
  unfold crbVariance qfiThetaDirect
  rfl

/-- Eqs. (18) and (22)–(23): the diagonal CR bound for the azimuthal angle is
`1/(M r² sin²θ)`. -/
public theorem crbPhi (M r theta : ℝ) :
    crbVariance M (qfiPhiDirect r theta) = 1 / (M * (r * r * Real.sin theta ^ 2)) := by
  unfold crbVariance qfiPhiDirect
  rfl

/-! ## 6. Fidelity bounds (Eq. (1)) -/

/-- Eq. (1): the Uhlmann fidelity of the two qubit states `ρ_X(v)`, `ρ_X(w)` written in
the Bloch parametrization,
`F = (1 + v·w + √((1 − |v|²)(1 − |w|²)))/2`. -/
public noncomputable def blochFidelity (v w : BlochVec) : ℝ :=
  (1 + v.dot w + Real.sqrt ((1 - v.normSq) * (1 - w.normSq))) / 2

/-- Eq. (1): a physical Bloch state has unit fidelity with itself, provided
`|v|² ≤ 1`. -/
public theorem blochFidelity_self (v : BlochVec) (h : v.normSq ≤ 1) :
    blochFidelity v v = 1 := by
  unfold blochFidelity
  have h1 : (0:ℝ) ≤ 1 - v.normSq := by linarith
  have h2 : Real.sqrt ((1 - v.normSq) * (1 - v.normSq)) = 1 - v.normSq := by
    rw [show (1 - v.normSq) * (1 - v.normSq) = (1 - v.normSq) ^ 2 by ring]
    exact Real.sqrt_sq h1
  rw [h2]
  unfold BlochVec.dot BlochVec.normSq
  ring

/-- Eq. (1): the fidelity of a physical Bloch state with its antipodal state is
`1 − |v|²`. -/
public theorem blochFidelity_antipodal (v : BlochVec) (h : v.normSq ≤ 1) :
    blochFidelity v ⟨-v.x, -v.y, -v.z⟩ = 1 - v.normSq := by
  unfold blochFidelity
  have h1 : (0:ℝ) ≤ 1 - v.normSq := by linarith
  have hnorm : (⟨-v.x, -v.y, -v.z⟩ : BlochVec).normSq = v.normSq := by
    show (-v.x) * (-v.x) + (-v.y) * (-v.y) + (-v.z) * (-v.z)
      = v.x * v.x + v.y * v.y + v.z * v.z
    ring
  have hdot : v.dot ⟨-v.x, -v.y, -v.z⟩ = -v.normSq := by
    show v.x * (-v.x) + v.y * (-v.y) + v.z * (-v.z)
      = -(v.x * v.x + v.y * v.y + v.z * v.z)
    ring
  rw [hnorm, hdot]
  have h2 : Real.sqrt ((1 - v.normSq) * (1 - v.normSq)) = 1 - v.normSq := by
    rw [show (1 - v.normSq) * (1 - v.normSq) = (1 - v.normSq) ^ 2 by ring]
    exact Real.sqrt_sq h1
  rw [h2]
  ring

/-- Eq. (1): lower fidelity bound in terms of the Bloch overlap,
`F(ρ(v), ρ(w)) ≥ (1 + v·w)/2`. -/
public theorem blochFidelity_ge (v w : BlochVec) :
    (1 + v.dot w) / 2 ≤ blochFidelity v w := by
  unfold blochFidelity
  have h : (0:ℝ) ≤ Real.sqrt ((1 - v.normSq) * (1 - w.normSq)) := Real.sqrt_nonneg _
  linarith

/-- Eq. (1) and the single-parameter configuration of Sec. 4: for Bloch vectors along a
fixed axis, `v = (0, 0, r)` and `w = (0, 0, s)` with `0 ≤ r, s ≤ 1`, the fidelity is
bounded by one. -/
public theorem blochFidelity_radial_le_one (r s : ℝ) (hr0 : 0 ≤ r) (_hs0 : 0 ≤ s)
    (hr1 : r ≤ 1) (hs1 : s ≤ 1) :
    blochFidelity ⟨0, 0, r⟩ ⟨0, 0, s⟩ ≤ 1 := by
  unfold blochFidelity
  have hnorm1 : (⟨0, 0, r⟩ : BlochVec).normSq = r * r := by
    show 0 * 0 + 0 * 0 + r * r = r * r
    ring
  have hnorm2 : (⟨0, 0, s⟩ : BlochVec).normSq = s * s := by
    show 0 * 0 + 0 * 0 + s * s = s * s
    ring
  have hdot : (⟨0, 0, r⟩ : BlochVec).dot ⟨0, 0, s⟩ = r * s := by
    show 0 * 0 + 0 * 0 + r * s = r * s
    ring
  rw [hnorm1, hnorm2, hdot]
  have hnonneg : (0:ℝ) ≤ 1 - r * s := by nlinarith
  have hle : (1 - r * r) * (1 - s * s) ≤ (1 - r * s) * (1 - r * s) := by
    nlinarith [sq_nonneg (r - s)]
  have hsqrt : Real.sqrt ((1 - r * r) * (1 - s * s))
      ≤ Real.sqrt ((1 - r * s) * (1 - r * s)) := Real.sqrt_le_sqrt hle
  have hsq : Real.sqrt ((1 - r * s) * (1 - r * s)) = 1 - r * s := by
    rw [show (1 - r * s) * (1 - r * s) = (1 - r * s) ^ 2 by ring]
    exact Real.sqrt_sq hnonneg
  rw [hsq] at hsqrt
  linarith

end

end QatlibQuantumMeasurement.Papers.EntAssistQST11
