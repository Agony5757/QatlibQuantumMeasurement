module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Optimal pure-state qubit tomography via sequential weak measurements

Algebraic and analytic core of arXiv:1805.01012v1 (Shojaee, Jackson, Riofrio,
Kalev and Deutsch).  The declarations follow the numbered equations of the
fixed edition: the Gaussian weak-measurement Kraus kernel and its backaction,
the isotropic averaging of the quadratic squeezing term, the coherency
parameter of the sequential POVM, the Massar-Popescu fidelity bound, and the
Bloch-vector reconstruction map.

The file stays at the scalar and three-vector level: no Hilbert-space model,
no representation theory of `SU(2)` and no stochastic calculus is assumed.
-/

namespace QatlibQuantumMeasurement.Papers.OptSeqWeak18

@[expose] public section

/-! ## Weak-measurement Kraus backaction (Eq. (3)) -/

/-- Eq. (3): Gaussian kernel of a weak measurement of the collective spin
component `J_u`, with measurement rate `kappa`, duration `dt`, and continuous
outcome `m`. -/
public noncomputable def krausWeight (kappa dt m x : ℝ) : ℝ :=
  Real.exp (-(kappa * dt / 4) * (x - m) ^ 2)

/-- Eq. (3): the Gaussian Kraus weight is strictly positive for every outcome `m`. -/
public theorem krausWeight_pos (kappa dt m x : ℝ) : 0 < krausWeight kappa dt m x := by
  unfold krausWeight
  exact Real.exp_pos _

/-- Eq. (3): for nonnegative measurement strength `kappa * dt` the Kraus weight is
at most one. -/
public theorem krausWeight_le_one (kappa dt m x : ℝ) (h : 0 ≤ kappa * dt) :
    krausWeight kappa dt m x ≤ 1 := by
  unfold krausWeight
  calc
    Real.exp (-(kappa * dt / 4) * (x - m) ^ 2) ≤ Real.exp 0 := by
      apply Real.exp_le_exp.mpr
      have hsq : 0 ≤ (x - m) ^ 2 := sq_nonneg _
      nlinarith [mul_nonneg h hsq]
    _ = 1 := Real.exp_zero

/-- Eq. (3): Gaussian conditioning of the measured quadrature.  A weak
measurement of strength `a` updates a prior variance `V` to `V / (1 + 2 a V)`. -/
public noncomputable def postMeasVar (V a : ℝ) : ℝ := V / (1 + 2 * a * V)

/-- Eq. (3): the post-measurement variance is positive. -/
public theorem postMeasVar_pos (V a : ℝ) (hV : 0 < V) (ha : 0 < a) :
    0 < postMeasVar V a := by
  have haV : 0 < a * V := mul_pos ha hV
  have hden : 0 < 1 + 2 * a * V := by nlinarith
  unfold postMeasVar
  exact div_pos hV hden

/-- Eq. (3): the weak measurement squeezes the measured quadrature,
`postMeasVar V a < V`. -/
public theorem postMeasVar_lt_prior (V a : ℝ) (hV : 0 < V) (ha : 0 < a) :
    postMeasVar V a < V := by
  have haV : 0 < a * V := mul_pos ha hV
  have hden : 0 < 1 + 2 * a * V := by nlinarith
  have hVV : 0 < V * V := mul_pos hV hV
  have h2a : 0 < 2 * a := by linarith
  have h2 : 0 < 2 * a * (V * V) := mul_pos h2a hVV
  unfold postMeasVar
  rw [div_lt_iff₀ hden]
  nlinarith

/-- Eq. (3) and the resolution estimate below Eq. (19): the post-measurement
variance is bounded by the measurement resolution `1 / (2 a)`. -/
public theorem postMeasVar_lt_resolution (V a : ℝ) (hV : 0 < V) (ha : 0 < a) :
    postMeasVar V a < 1 / (2 * a) := by
  have haV : 0 < a * V := mul_pos ha hV
  have hden : 0 < 1 + 2 * a * V := by nlinarith
  have h2a : 0 < 2 * a := by linarith
  unfold postMeasVar
  rw [div_lt_div_iff₀ hden h2a]
  linarith

/-! ## Massar-Popescu bound (Ref. [1]) -/

/-- Massar-Popescu optimal average fidelity `(N + 1) / (N + 2)` for `N` copies [1]. -/
public noncomputable def mpFidelity (N : ℕ) : ℝ := ((N : ℝ) + 1) / ((N : ℝ) + 2)

/-- Massar-Popescu optimal average infidelity `(N + 2)^{-1}` for `N` copies [1]. -/
public noncomputable def mpInfidelity (N : ℕ) : ℝ := 1 / ((N : ℝ) + 2)

/-- Massar-Popescu bound [1]: average fidelity plus average infidelity equals one. -/
public theorem mp_fidelity_add_infidelity (N : ℕ) :
    mpFidelity N + mpInfidelity N = 1 := by
  have h : (0 : ℝ) < (N : ℝ) + 2 := by positivity
  unfold mpFidelity mpInfidelity
  field_simp [ne_of_gt h]
  ring

/-- Massar-Popescu bound [1]: the optimal infidelity is positive. -/
public theorem mp_infidelity_pos (N : ℕ) : 0 < mpInfidelity N := by
  unfold mpInfidelity
  positivity

/-- Massar-Popescu bound [1]: the optimal infidelity is at most one half, hence
the optimal fidelity is at least one half for every `N`. -/
public theorem mp_infidelity_le_half (N : ℕ) : mpInfidelity N ≤ 1 / 2 := by
  have h : (0 : ℝ) < (N : ℝ) + 2 := by positivity
  unfold mpInfidelity
  rw [div_le_iff₀ h]
  have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  linarith

/-- Massar-Popescu bound [1]: the optimal fidelity is at least one half. -/
public theorem mp_fidelity_ge_half (N : ℕ) : 1 / 2 ≤ mpFidelity N := by
  have h1 := mp_fidelity_add_infidelity N
  have h2 := mp_infidelity_le_half N
  linarith

/-- Massar-Popescu bound [1]: the optimal fidelity is strictly below one for
finite `N`. -/
public theorem mp_fidelity_lt_one (N : ℕ) : mpFidelity N < 1 := by
  have h : (0 : ℝ) < (N : ℝ) + 2 := by positivity
  unfold mpFidelity
  rw [div_lt_iff₀ h]
  linarith

/-- Massar-Popescu bound [1]: the optimal infidelity decreases strictly with the
number of copies, `(N + 3)^{-1} < (N + 2)^{-1}`. -/
public theorem mp_infidelity_strictAnti (N : ℕ) :
    mpInfidelity (N + 1) < mpInfidelity N := by
  unfold mpInfidelity
  have hcast : ((N + 1 : ℕ) : ℝ) + 2 = (N : ℝ) + 3 := by
    rw [Nat.cast_add, Nat.cast_one]
    ring
  rw [hcast]
  have h1 : (0 : ℝ) < (N : ℝ) + 3 := by positivity
  have h2 : (0 : ℝ) < (N : ℝ) + 2 := by positivity
  rw [div_lt_div_iff₀ h1 h2]
  linarith

/-! ## Coherency parameter of the sequential POVM (Eq. (18)) -/

/-- Eq. (18): the coherency parameter `C = |Tr(J E_r)|^2 / (J^2 (Tr E_r)^2)`,
in the scalar reduction used in the proof. -/
public noncomputable def coherency (j t x : ℝ) : ℝ := x ^ 2 / (j ^ 2 * t ^ 2)

/-- Eq. (18): the upper bound `C = 1` is attained when `Tr(J E_r) = J Tr(E_r)`,
the rank-one spin-coherent-state case. -/
public theorem coherency_eq_one_of_mean (j t : ℝ) (h : j * t ≠ 0) :
    coherency j t (j * t) = 1 := by
  have hj : j ≠ 0 := by
    intro hj
    exact h (by simp [hj])
  have ht : t ≠ 0 := by
    intro ht
    exact h (by simp [ht])
  have hden : j ^ 2 * t ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hj) (pow_ne_zero 2 ht)
  unfold coherency
  have hsq : (j * t) ^ 2 = j ^ 2 * t ^ 2 := by ring
  rw [hsq]
  exact div_self hden

/-- Eq. (18): the coherency parameter never exceeds one whenever
`|Tr(J E_r)| ≤ J Tr(E_r)`. -/
public theorem coherency_le_one (j t x : ℝ) (hjt : 0 < j * t)
    (hx : x ^ 2 ≤ (j * t) ^ 2) : coherency j t x ≤ 1 := by
  have hsq : j ^ 2 * t ^ 2 = (j * t) ^ 2 := by ring
  have hden : 0 < j ^ 2 * t ^ 2 := by
    rw [hsq]
    exact pow_pos hjt 2
  unfold coherency
  rw [div_le_iff₀ hden]
  nlinarith [hx]

/-- Eq. (19): the limiting form `C = 1 - 2 / (e^{2 alpha} (N + 1))` of the
coherency parameter for `N` qubits. -/
public noncomputable def coherencyLimit (N : ℕ) (alpha : ℝ) : ℝ :=
  1 - 2 / (Real.exp (2 * alpha) * ((N : ℝ) + 1))

/-- Eq. (19): at finite `alpha` the limiting coherency parameter is strictly
below one. -/
public theorem coherencyLimit_lt_one (N : ℕ) (alpha : ℝ) :
    coherencyLimit N alpha < 1 := by
  unfold coherencyLimit
  have h : 0 < 2 / (Real.exp (2 * alpha) * ((N : ℝ) + 1)) := by positivity
  linarith

/-- Eq. (19): the limiting coherency parameter increases monotonically with `alpha`. -/
public theorem coherencyLimit_mono (N : ℕ) {a b : ℝ} (h : a ≤ b) :
    coherencyLimit N a ≤ coherencyLimit N b := by
  have hexp : Real.exp (2 * a) ≤ Real.exp (2 * b) := by
    apply Real.exp_le_exp.mpr
    linarith
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hDa : 0 < Real.exp (2 * a) * ((N : ℝ) + 1) := by positivity
  have hDb : 0 < Real.exp (2 * b) * ((N : ℝ) + 1) := by positivity
  have hmul : Real.exp (2 * a) * ((N : ℝ) + 1)
      ≤ Real.exp (2 * b) * ((N : ℝ) + 1) :=
    mul_le_mul_of_nonneg_right hexp (le_of_lt hN)
  have hle : 2 / (Real.exp (2 * b) * ((N : ℝ) + 1))
      ≤ 2 / (Real.exp (2 * a) * ((N : ℝ) + 1)) := by
    rw [div_le_div_iff₀ hDb hDa]
    nlinarith [hmul]
  unfold coherencyLimit
  linarith

/-! ## Bloch-vector reconstruction (Eq. (2)) -/

/-- A real three-vector, used for Bloch vectors, spin directions and
measurement axes. -/
public structure Vec3 where
  x : ℝ
  y : ℝ
  z : ℝ

namespace Vec3

/-- Euclidean inner product of two three-vectors. -/
public def dot (u v : Vec3) : ℝ := u.x * v.x + u.y * v.y + u.z * v.z

/-- Scalar multiplication of a three-vector. -/
public def smul (c : ℝ) (v : Vec3) : Vec3 := ⟨c * v.x, c * v.y, c * v.z⟩

/-- Squared Euclidean norm, `v · v`. -/
public def normSq (v : Vec3) : ℝ := dot v v

/-- Eq. (2): Bloch-vector reconstruction `v / |v|` from the measured mean spin `v`. -/
public noncomputable def normalize (v : Vec3) : Vec3 :=
  smul ((Real.sqrt (normSq v))⁻¹) v

/-- Bilinearity of the Euclidean inner product. -/
public theorem dot_smul_smul (c d : ℝ) (u v : Vec3) :
    dot (smul c u) (smul d v) = c * d * dot u v := by
  simp only [dot, smul]
  ring

/-- Squared norm scales quadratically under scalar multiplication. -/
public theorem normSq_smul (c : ℝ) (v : Vec3) :
    normSq (smul c v) = c ^ 2 * normSq v := by
  simp only [normSq, dot, smul]
  ring

/-- The squared Euclidean norm is nonnegative. -/
public theorem dot_self_nonneg (v : Vec3) : 0 ≤ dot v v := by
  unfold dot
  nlinarith [sq_nonneg v.x, sq_nonneg v.y, sq_nonneg v.z]

/-- Eq. (2): the reconstructed Bloch direction `v / |v|` has unit squared norm. -/
public theorem normSq_normalize (v : Vec3) (hv : 0 < normSq v) :
    normSq (normalize v) = 1 := by
  unfold normalize
  rw [normSq_smul]
  have hc : ((Real.sqrt (normSq v))⁻¹) ^ 2 = (normSq v)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (le_of_lt hv)]
  rw [hc, inv_mul_cancel₀ (ne_of_gt hv)]

end Vec3

/-- Pure-qubit fidelity `F = (1 + n · m) / 2` for Bloch vectors `n` and `m`. -/
public noncomputable def blochFidelity (n m : Vec3) : ℝ := (1 + Vec3.dot n m) / 2

/-- Eq. (2): Cauchy-Schwarz inequality for the Bloch reconstruction,
`(n · m)^2 ≤ 1` for unit Bloch vectors. -/
public theorem bloch_dot_sq_le (n m : Vec3) (hn : Vec3.dot n n = 1)
    (hm : Vec3.dot m m = 1) : (Vec3.dot n m) ^ 2 ≤ 1 := by
  unfold Vec3.dot at *
  have hnn : n.x ^ 2 + n.y ^ 2 + n.z ^ 2 = 1 := by nlinarith [hn]
  have hmm : m.x ^ 2 + m.y ^ 2 + m.z ^ 2 = 1 := by nlinarith [hm]
  have hlag :
      (n.x * m.x + n.y * m.y + n.z * m.z) ^ 2
        + (n.x * m.y - n.y * m.x) ^ 2
        + (n.x * m.z - n.z * m.x) ^ 2
        + (n.y * m.z - n.z * m.y) ^ 2
        = (n.x ^ 2 + n.y ^ 2 + n.z ^ 2) * (m.x ^ 2 + m.y ^ 2 + m.z ^ 2) := by
    ring
  rw [hnn, hmm, mul_one] at hlag
  nlinarith [hlag, sq_nonneg (n.x * m.y - n.y * m.x),
    sq_nonneg (n.x * m.z - n.z * m.x), sq_nonneg (n.y * m.z - n.z * m.y)]

/-- Eq. (2): for unit Bloch vectors the overlap lies in `[-1, 1]`. -/
public theorem bloch_dot_abs_le_one (n m : Vec3) (hn : Vec3.dot n n = 1)
    (hm : Vec3.dot m m = 1) : -1 ≤ Vec3.dot n m ∧ Vec3.dot n m ≤ 1 := by
  have h := bloch_dot_sq_le n m hn hm
  constructor <;> nlinarith [h, sq_nonneg (Vec3.dot n m)]

/-- Pure-qubit fidelity is nonnegative for unit Bloch vectors. -/
public theorem bloch_fidelity_nonneg (n m : Vec3) (hn : Vec3.dot n n = 1)
    (hm : Vec3.dot m m = 1) : 0 ≤ blochFidelity n m := by
  obtain ⟨h1, _⟩ := bloch_dot_abs_le_one n m hn hm
  unfold blochFidelity
  linarith

/-- Pure-qubit fidelity is at most one for unit Bloch vectors. -/
public theorem bloch_fidelity_le_one (n m : Vec3) (hn : Vec3.dot n n = 1)
    (hm : Vec3.dot m m = 1) : blochFidelity n m ≤ 1 := by
  obtain ⟨_, h2⟩ := bloch_dot_abs_le_one n m hn hm
  unfold blochFidelity
  linarith

/-- Eq. (5): for the isotropic frame of coordinate directions, the average
`(1/3) (J_x^2 + J_y^2 + J_z^2)` of the squared spin components equals
`J · J / 3`, so the quadratic squeezing term is proportional to the Casimir. -/
public theorem isotropic_squeezing_average (J : Vec3) :
    (J.x ^ 2 + J.y ^ 2 + J.z ^ 2) / 3 = Vec3.dot J J / 3 := by
  unfold Vec3.dot
  ring

end

end QatlibQuantumMeasurement.Papers.OptSeqWeak18
