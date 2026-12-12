module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Efficiency of quantum tomography based on photon detection

Algebraic and analytic core of Yu. I. Bogdanov and S. P. Kulik, *The efficiency of quantum
tomography based on photon detection* (arXiv:1311.1410v1): the binomial detection-efficiency
loss map for photon counting, the Bernoulli attenuation inversion, and the information/error
scaling of the reconstruction.
-/

namespace QatlibQuantumMeasurement.Papers.PhotonEffQST13

/-! ## The binomial detection-efficiency loss map -/

/-- Binomial detection-efficiency kernel: the probability that `n` of `k` photons are registered
by a detector of efficiency `eta`. This is the kernel of the loss map induced by the non-unit
detector efficiencies `eta_1`, `eta_2` of 1311.1410v1 (Introduction). -/
public def binKernel (n k : ℕ) (eta : ℝ) : ℝ :=
  (Nat.choose k n : ℝ) * eta ^ n * (1 - eta) ^ (k - n)

/-- The detection-efficiency kernel is nonnegative for a physical efficiency `0 ≤ eta ≤ 1`
(1311.1410v1, Introduction: the detectors have non-unit efficiencies). -/
public theorem binKernel_nonneg {n k : ℕ} {eta : ℝ} (h0 : 0 ≤ eta) (h1 : eta ≤ 1) :
    0 ≤ binKernel n k eta := by
  unfold binKernel
  have hc : (0 : ℝ) ≤ (Nat.choose k n : ℝ) := by positivity
  have he : (0 : ℝ) ≤ eta ^ n := pow_nonneg h0 n
  have ho : (0 : ℝ) ≤ (1 - eta) ^ (k - n) := pow_nonneg (by linarith) (k - n)
  exact mul_nonneg (mul_nonneg hc he) ho

/-- The kernel vanishes above the photon number, `k < n`, in accordance with the finite support of
the photon-count statistics of 1311.1410v1 (Introduction). -/
public theorem binKernel_eq_zero_of_lt {n k : ℕ} (h : k < n) (eta : ℝ) :
    binKernel n k eta = 0 := by
  unfold binKernel
  rw [Nat.choose_eq_zero_of_lt h]
  simp

/-- Generating function of the detection-efficiency kernel: the loss map acts on the
photon-number generating function by the affine substitution `z ↦ eta * z + (1 - eta)`,
`∑_n binKernel n k eta * z^n = (eta * z + (1 - eta))^k` (1311.1410v1, Introduction). -/
public theorem binKernel_gf (k : ℕ) (eta z : ℝ) :
    ∑ n ∈ Finset.range (k + 1), binKernel n k eta * z ^ n
      = (eta * z + (1 - eta)) ^ k := by
  rw [add_pow]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  simp only [binKernel, mul_pow]
  ring

/-- Normalization of the kernel, `∑_n binKernel n k eta = 1`: the detection-efficiency loss map
preserves the total probability of the photon-count statistics (1311.1410v1, Introduction). -/
public theorem binKernel_sum_eq_one (k : ℕ) (eta : ℝ) :
    ∑ n ∈ Finset.range (k + 1), binKernel n k eta = 1 := by
  have h := binKernel_gf k eta 1
  simp only [one_pow, mul_one] at h
  rw [show eta + (1 - eta) = 1 by ring, one_pow] at h
  exact h

/-- Normalization on a padded range: for `j ≤ k` all terms with `n > j` vanish, hence the kernel
still sums to one over `n = 0, …, k` (1311.1410v1, Introduction). -/
public theorem binKernel_sum_eq_one_of_le {j k : ℕ} (hj : j ≤ k) (eta : ℝ) :
    ∑ n ∈ Finset.range (k + 1), binKernel n j eta = 1 := by
  have hsub : Finset.range (j + 1) ⊆ Finset.range (k + 1) := by
    intro x hx
    rw [Finset.mem_range] at hx ⊢
    exact Nat.lt_of_lt_of_le hx (Nat.succ_le_succ hj)
  refine (Finset.sum_subset hsub ?_).symm.trans (binKernel_sum_eq_one j eta)
  intro n _ hn
  have hlt : j < n := Nat.lt_of_succ_le (Nat.le_of_not_lt (by simpa using hn))
  exact binKernel_eq_zero_of_lt hlt eta

/-- The detection-efficiency loss map: the observed photon-count distribution of a true
distribution `p` supported on `{0, …, k}`, for a detector of efficiency `eta`
(1311.1410v1, Introduction). -/
public def lossMap (eta : ℝ) (k : ℕ) (p : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), binKernel n j eta * p j

/-- The loss map is stochastic: it maps a normalized photon-count distribution to a normalized
observed distribution, matching the "no loss of representatives" normalization in the information
discussion of 1311.1410v1 (after eq. (2)). -/
public theorem lossMap_sum_eq_one {k : ℕ} {eta : ℝ} {p : ℕ → ℝ}
    (hp : ∑ j ∈ Finset.range (k + 1), p j = 1) :
    ∑ n ∈ Finset.range (k + 1), lossMap eta k p n = 1 := by
  simp only [lossMap]
  rw [Finset.sum_comm]
  have hterm : ∀ j ∈ Finset.range (k + 1),
      ∑ n ∈ Finset.range (k + 1), binKernel n j eta * p j = p j := by
    intro j hj
    rw [← Finset.sum_mul,
      binKernel_sum_eq_one_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) eta, one_mul]
  rw [Finset.sum_congr rfl hterm, hp]

/-! ## Bernoulli attenuation and its inversion -/

/-- Two-outcome (single-photon) action of the detection-efficiency loss map: the true outcome
frequencies `(p0, p1)` become `(p0 + (1 - eta) * p1, eta * p1)` (1311.1410v1, Introduction:
reduced photon-count statistics with non-unit detector efficiency). -/
public def bernoulliLoss (eta p0 p1 : ℝ) : ℝ × ℝ := (p0 + (1 - eta) * p1, eta * p1)

/-- The Bernoulli inverse of the loss map: recovering the pre-detection frequencies from the
observed ones (1311.1410v1, inversion of the detector-efficiency loss). -/
public noncomputable def bernoulliInverse (eta q0 q1 : ℝ) : ℝ × ℝ :=
  (q0 - (1 - eta) * q1 * eta⁻¹, q1 * eta⁻¹)

/-- An ideal detector, `eta = 1`, does not change the two-outcome statistics (1311.1410v1,
comparison of the ideal-detector and non-ideal-detector cases of Fig. 2). -/
public theorem bernoulliLoss_one (p0 p1 : ℝ) : bernoulliLoss 1 p0 p1 = (p0, p1) := by
  simp [bernoulliLoss]

/-- A completely inefficient detector, `eta = 0`, maps both outcomes onto the vacuum channel: only
the total probability `p0 + p1` survives (1311.1410v1, non-ideal detector case). -/
public theorem bernoulliLoss_zero (p0 p1 : ℝ) :
    bernoulliLoss 0 p0 p1 = (p0 + p1, 0) := by
  simp [bernoulliLoss]

/-- Composition of the Bernoulli loss maps: thinning twice with efficiencies `eta1` and `eta2` is
thinning once with efficiency `eta1 * eta2`, so the detection-efficiency loss forms a
multiplicative one-parameter semigroup (1311.1410v1, Introduction: non-unit detector
efficiencies). -/
public theorem bernoulliLoss_comp (eta1 eta2 p0 p1 : ℝ) :
    bernoulliLoss eta2 (bernoulliLoss eta1 p0 p1).1 (bernoulliLoss eta1 p0 p1).2
      = bernoulliLoss (eta1 * eta2) p0 p1 := by
  simp only [bernoulliLoss]
  rw [Prod.mk.injEq]
  constructor
  · ring
  · ring

/-- Inversion of the Bernoulli loss map: for `eta ≠ 0` the observed two-outcome statistics are
mapped back exactly onto the pre-detection ones,
`bernoulliLoss eta (bernoulliInverse eta q) = q` (1311.1410v1, inversion of the
detector-efficiency loss). -/
public theorem bernoulliLoss_bernoulliInverse {eta q0 q1 : ℝ} (heta : eta ≠ 0) :
    bernoulliLoss eta (bernoulliInverse eta q0 q1).1 (bernoulliInverse eta q0 q1).2
      = (q0, q1) := by
  simp only [bernoulliLoss, bernoulliInverse]
  rw [Prod.mk.injEq]
  constructor
  · ring
  · calc eta * (q1 * eta⁻¹) = (eta * eta⁻¹) * q1 := by ring
      _ = 1 * q1 := by rw [mul_inv_cancel₀ heta]
      _ = q1 := by ring

/-- Uniqueness of the inversion: for `eta ≠ 0` the Bernoulli loss map is injective, so the
pre-detection frequencies are uniquely determined by the observed ones (1311.1410v1, inversion of
the detector-efficiency loss). -/
public theorem bernoulliLoss_injective {eta : ℝ} (heta : eta ≠ 0) {p0 p1 q0 q1 : ℝ}
    (h : bernoulliLoss eta p0 p1 = bernoulliLoss eta q0 q1) : p0 = q0 ∧ p1 = q1 := by
  simp only [bernoulliLoss, Prod.mk.injEq] at h
  obtain ⟨h0, h1⟩ := h
  have h2 : p1 = q1 := mul_left_cancel₀ heta h1
  rw [h2] at h0
  exact ⟨by linarith, h2⟩

/-! ## Quantum efficiency and the information budget -/

/-- Quantum efficiency of a tomography protocol, `e_P = (1 - F_min) / (1 - F)`: the ratio of the
minimal possible average fidelity loss to the observed one (1311.1410v1, discussion of Fig. 2). -/
public noncomputable def protocolEfficiency (Fmin F : ℝ) : ℝ := (1 - Fmin) / (1 - F)

/-- The quantum efficiency is nonnegative whenever the observed fidelity does not exceed one
(1311.1410v1, definition of `e_P` in the discussion of Fig. 2). -/
public theorem protocolEfficiency_nonneg {Fmin F : ℝ} (hF : F < 1) (h : Fmin ≤ 1) :
    0 ≤ protocolEfficiency Fmin F := by
  unfold protocolEfficiency
  exact div_nonneg (by linarith) (by linarith)

/-- The quantum efficiency is bounded by one, `e_P ≤ 1`, once the observed fidelity does not
exceed the theoretical optimal fidelity, `F ≤ Fmin < 1` (so the minimal fidelity loss `1 - Fmin`
is at most the observed loss `1 - F`); this is the quantum generalization of the Rao–Cramér
inequality stated in 1311.1410v1. -/
public theorem protocolEfficiency_le_one {Fmin F : ℝ} (hF : F < 1) (h : F ≤ Fmin) :
    protocolEfficiency Fmin F ≤ 1 := by
  unfold protocolEfficiency
  rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 - F)]
  linarith

/-- Number `ν_H = (2s - r) r` of strictly positive eigenvalues of the information matrix `H` of
eq. (2), for a state of rank `r` in dimension `s` (1311.1410v1, discussion after eq. (2)). -/
public def infoRank (s r : ℤ) : ℤ := (2 * s - r) * r

/-- Number of degrees of freedom `ν = ν_H - 1 = (2s - r) r - 1` of the quantum state
(1311.1410v1, discussion after eq. (2)). -/
public def dof (s r : ℤ) : ℤ := infoRank s r - 1

/-- The information rank is at least one, `1 ≤ (2s - r) r` for `1 ≤ r ≤ s`: a complete protocol
has at least the normalization eigenvalue of 1311.1410v1 (discussion after eq. (2)). -/
public theorem one_le_infoRank {s r : ℤ} (hr : 1 ≤ r) (hrs : r ≤ s) : 1 ≤ infoRank s r := by
  have h1 : r ≤ 2 * s - r := by linarith
  have hrr : (1 : ℤ) ≤ r * r := by
    calc (1 : ℤ) = 1 * 1 := by ring
      _ ≤ r * r := mul_le_mul hr hr (by norm_num) (by linarith)
  have hprod : r * r ≤ (2 * s - r) * r := mul_le_mul_of_nonneg_right h1 (by linarith)
  have hunfold : infoRank s r = (2 * s - r) * r := rfl
  linarith

/-- The number of degrees of freedom is nonnegative, `0 ≤ (2s - r) r - 1` for `1 ≤ r ≤ s`
(1311.1410v1, discussion after eq. (2)). -/
public theorem dof_nonneg {s r : ℤ} (hr : 1 ≤ r) (hrs : r ≤ s) : 0 ≤ dof s r := by
  have h := one_le_infoRank hr hrs
  have hunfold : dof s r = infoRank s r - 1 := rfl
  linarith

/-- Information budget of an ideal protocol: the total information `2 n m s` of eq. (2) minus the
normalization eigenvalue `2 n m` leaves `2 n m (s - 1)` for the `ν = (2s - r) r - 1` degrees of
freedom (1311.1410v1, discussion after eq. (2)). -/
public theorem totalInfo_split (n m s : ℤ) :
    2 * n * m * s - 2 * n * m = 2 * n * m * (s - 1) := by
  ring

/-! ## Statistical error scaling -/

/-- The mean-squared reconstruction error bound `1 / I` is antitone in the total information `I`:
the information contained in the quantum measurement quantifies the reconstruction errors
(1311.1410v1, discussion after eq. (2)). -/
public theorem invInfo_antitone {I1 I2 : ℝ} (h1 : 0 < I1) (h2 : I1 ≤ I2) :
    (1 : ℝ) / I2 ≤ 1 / I1 := by
  rw [div_le_div_iff₀ (by linarith : (0 : ℝ) < I2) h1]
  linarith

/-- The reconstruction standard error `√(1 / I)` is antitone in the total information `I`
(1311.1410v1, discussion after eq. (2)). -/
public theorem sqrtInvInfo_antitone {I1 I2 : ℝ} (h1 : 0 < I1) (h2 : I1 ≤ I2) :
    Real.sqrt (1 / I2) ≤ Real.sqrt (1 / I1) :=
  Real.sqrt_le_sqrt (invInfo_antitone h1 h2)

/-- Statistical error scaling with the sample size: for total information `2 n m s`, increasing the
number of representatives `n` per local-oscillator phase never increases the reconstruction error
bound `√(1 / (2 n m s))` (1311.1410v1, closing questions of the Introduction). -/
public theorem error_decreases_in_sample {m s n1 n2 : ℝ} (hm : 0 < m) (hs : 0 < s)
    (hn1 : 0 < n1) (hn : n1 ≤ n2) :
    Real.sqrt (1 / (2 * n2 * m * s)) ≤ Real.sqrt (1 / (2 * n1 * m * s)) := by
  refine Real.sqrt_le_sqrt (invInfo_antitone ?_ ?_)
  · exact mul_pos (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hn1) hm) hs
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hn (by norm_num : (0 : ℝ) ≤ 2)) hm.le) hs.le

/-! ## Chi-squared adequacy criterion -/

/-- The Pearson chi-squared parameter of eq. (3),
`χ²_ad = ∑_j (n_j^obs - n_j^exp)^2 / n_j^exp`. -/
public noncomputable def chiSquared (nbar : ℕ) (nobs nexp : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range nbar, (nobs j - nexp j) ^ 2 / nexp j

/-- The chi-squared parameter is nonnegative, so it is a legitimate goodness-of-fit statistic
(eq. (3) of 1311.1410v1). -/
public theorem chiSquared_nonneg (nbar : ℕ) (nobs nexp : ℕ → ℝ) (h : ∀ j, 0 < nexp j) :
    0 ≤ chiSquared nbar nobs nexp := by
  unfold chiSquared
  exact Finset.sum_nonneg (fun j _ => div_nonneg (sq_nonneg (nobs j - nexp j)) (h j).le)

/-- Degrees of freedom `ν_ad = nbar - m` of the chi-squared test comparing the exact theory with
experiment (1311.1410v1, "Criterion of adequacy of QT experiment"). -/
public def adExactTheory (nbar m : ℤ) : ℤ := nbar - m

/-- Degrees of freedom `ν_ad = nbar - m - ν` of the chi-squared test comparing the reconstructed
model with experiment (1311.1410v1, "Criterion of adequacy of QT experiment"). -/
public def adModel (nbar m nu : ℤ) : ℤ := nbar - m - nu

/-- Degrees of freedom `ν_ad = ν` of the chi-squared test comparing the exact theory with the
reconstruction (1311.1410v1, "Criterion of adequacy of QT experiment"). -/
public def adTheoryModel (nu : ℤ) : ℤ := nu

/-- The three formulations of the adequacy criterion differ exactly by the number `ν` of state
parameters estimated from the data,
`ν_ad(theory, experiment) = ν_ad(model, experiment) + ν`
(1311.1410v1, "Criterion of adequacy of QT experiment"). -/
public theorem adExactTheory_eq_adModel_add (nbar m nu : ℤ) :
    adExactTheory nbar m = adModel nbar m nu + adTheoryModel nu := by
  unfold adExactTheory adModel adTheoryModel
  ring

/-- The chi-squared degrees of freedom of the model-versus-experiment test are nonnegative as soon
as the parameters fit into the grouped data, `m + ν ≤ nbar` (1311.1410v1, "Criterion of adequacy
of QT experiment"). -/
public theorem adModel_nonneg {nbar m nu : ℤ} (h : m + nu ≤ nbar) :
    0 ≤ adModel nbar m nu := by
  unfold adModel
  linarith

/-- Information per degree of freedom when the total information is spread uniformly,
`2 n m (s - 1) / ((2s - r) r - 1)`, the "ideal distribution" of 1311.1410v1 (discussion after
eq. (2)). -/
public noncomputable def idealInfoPerDof (n m s r : ℝ) : ℝ :=
  2 * n * m * (s - 1) / ((2 * s - r) * r - 1)

/-- In a complete protocol every degree of freedom carries strictly positive information: the
uniform information per degree of freedom is positive (1311.1410v1: "it is the best case when the
information is uniformly distributed over all degrees of freedom"). -/
public theorem idealInfoPerDof_pos {n m s r : ℝ} (hn : 0 < n) (hm : 0 < m) (hs : 1 < s)
    (hr : 1 ≤ r) (hrs : r ≤ s) : 0 < idealInfoPerDof n m s r := by
  unfold idealInfoPerDof
  have hden : (0 : ℝ) < (2 * s - r) * r - 1 := by
    nlinarith
  have hnum : (0 : ℝ) < 2 * n * m * (s - 1) :=
    mul_pos (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hn) hm)
      (by linarith : (0 : ℝ) < s - 1)
  exact div_pos hnum hden

end QatlibQuantumMeasurement.Papers.PhotonEffQST13
