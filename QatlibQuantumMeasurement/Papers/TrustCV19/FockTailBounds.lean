module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# TrustCV19: trust for continuous-variable quantum states (1905.12700v1)

Algebraic core of the heterodyne-tomography paper: the energy bound `K_A` of
Eq. (5), the Gaussian envelope of the estimator functions of Eq. (4), the
sample-mean estimators of Eqs. (8) and (13), the Hoeffding and union-bound
failure sums of Eqs. (10)-(12), and the Fock-tail (energy-cutoff) bounds used
in the support-estimation step of Section V.
-/

namespace QatlibQuantumMeasurement.Papers.TrustCV19

/-! ## The energy bound of Eq. (5) -/

/-- Eq. (5): the energy bound `K_A = ∑_{k,l=0}^{E} sqrt (|A k l| (k+1) (l+1))` attached to
an operator with Fock-basis matrix elements `A k l`. -/
public noncomputable def energyBound (A : ℕ → ℕ → ℝ) (E : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (E + 1), ∑ l ∈ Finset.range (E + 1), Real.sqrt (|A k l| * ((k : ℝ) + 1) * ((l : ℝ) + 1))

/-- Eq. (5): the energy bound `K_A` is nonnegative. -/
public theorem energyBound_nonneg (A : ℕ → ℕ → ℝ) (E : ℕ) : 0 ≤ energyBound A E := by
  unfold energyBound
  exact Finset.sum_nonneg (fun k _ => Finset.sum_nonneg (fun l _ => Real.sqrt_nonneg _))

/-- Eq. (5): `K_A` is monotone in the absolute values of the matrix elements. -/
public theorem energyBound_le_of_abs_le {A B : ℕ → ℕ → ℝ} {E : ℕ}
    (h : ∀ k l, |A k l| ≤ |B k l|) : energyBound A E ≤ energyBound B E := by
  unfold energyBound
  refine Finset.sum_le_sum (fun k _ => Finset.sum_le_sum (fun l _ => ?_))
  refine Real.sqrt_le_sqrt ?_
  have h1 : |A k l| * ((k : ℝ) + 1) ≤ |B k l| * ((k : ℝ) + 1) :=
    mul_le_mul_of_nonneg_right (h k l) (by positivity)
  exact mul_le_mul_of_nonneg_right h1 (by positivity)

/-- Eqs. (5) and (6): raising the energy cutoff `E` can only increase the energy bound. -/
public theorem energyBound_mono_energy {A : ℕ → ℕ → ℝ} {E E' : ℕ} (h : E ≤ E') :
    energyBound A E ≤ energyBound A E' := by
  have hsub : Finset.range (E + 1) ⊆ Finset.range (E' + 1) := by
    intro k hk
    simp only [Finset.mem_range] at hk ⊢
    omega
  unfold energyBound
  calc ∑ k ∈ Finset.range (E + 1), ∑ l ∈ Finset.range (E + 1), Real.sqrt (|A k l| * ((k : ℝ) + 1) * ((l : ℝ) + 1))
      ≤ ∑ k ∈ Finset.range (E' + 1), ∑ l ∈ Finset.range (E + 1), Real.sqrt (|A k l| * ((k : ℝ) + 1) * ((l : ℝ) + 1)) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
        intro k _ _
        exact Finset.sum_nonneg (fun l _ => Real.sqrt_nonneg _)
    _ ≤ ∑ k ∈ Finset.range (E' + 1), ∑ l ∈ Finset.range (E' + 1), Real.sqrt (|A k l| * ((k : ℝ) + 1) * ((l : ℝ) + 1)) := by
        refine Finset.sum_le_sum (fun k _ => ?_)
        refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
        intro l _ _
        exact Real.sqrt_nonneg _

/-! ## The energy-cutoff arithmetic of Eq. (7) -/

/-- Eq. (7): the energy-cutoff arithmetic `∑_{k=0}^{E} (k+1) = (E+1)(E+2)/2`, stated
without division as `2 ∑_{k=0}^{E} (k+1) = (E+1)(E+2)`. -/
public theorem two_mul_sum_range_add_one (E : ℕ) :
    2 * (∑ k ∈ Finset.range (E + 1), ((k : ℝ) + 1)) = ((E : ℝ) + 1) * ((E : ℝ) + 2) := by
  induction E with
  | zero => simp
  | succ n ih =>
    have hc : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_one]
    rw [Finset.sum_range_succ]
    simp only [hc]
    nlinarith [ih]

/-! ## The Gaussian envelope of Eq. (4) -/

/-- Eq. (4): the Gaussian envelope `exp ((1 - 1/eta) |z|^2)` of the estimator function
`f_A (z, eta)`, for a phase-space sample `z` and a parameter `0 < eta < 1`. -/
public noncomputable def gaussianEnvelope (eta : ℝ) (z : ℂ) : ℝ :=
  Real.exp ((1 - 1 / eta) * Complex.normSq z)

/-- Eq. (4): the Gaussian envelope is strictly positive. -/
public theorem gaussianEnvelope_pos (eta : ℝ) (z : ℂ) : 0 < gaussianEnvelope eta z := by
  unfold gaussianEnvelope
  exact Real.exp_pos _

/-- Eq. (4): for `0 < eta ≤ 1` the Gaussian envelope is bounded by `1`, so that the
polynomial prefactor of `f_A` is the only unbounded ingredient of the estimator. -/
public theorem gaussianEnvelope_le_one {eta : ℝ} (h0 : 0 < eta) (h1 : eta ≤ 1) (z : ℂ) :
    gaussianEnvelope eta z ≤ 1 := by
  have hnorm : (0 : ℝ) ≤ Complex.normSq z := Complex.normSq_nonneg z
  have hcoef : 1 - 1 / eta ≤ 0 := by
    have hone : (1 : ℝ) ≤ 1 / eta := by
      rw [le_div_iff₀ h0]
      simpa using h1
    linarith
  have hexp : (1 - 1 / eta) * Complex.normSq z ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hcoef hnorm
  unfold gaussianEnvelope
  calc Real.exp ((1 - 1 / eta) * Complex.normSq z) ≤ Real.exp 0 := Real.exp_le_exp.mpr hexp
    _ = 1 := Real.exp_zero

/-! ## The sample-mean estimators of Eqs. (8) and (13) -/

/-- Eqs. (8) and (13): the sample mean `(1/N) ∑_{i=1}^{N} f (α i)` of a bounded
post-processing function over `N` heterodyne samples `α`. -/
public noncomputable def sampleMean (f : ℂ → ℝ) (N : ℕ) (α : Fin N → ℂ) : ℝ :=
  (∑ i : Fin N, f (α i)) / (N : ℝ)

/-- Eq. (13): the heterodyne estimator `F̃_ρ^ε (α)` of the fidelity, obtained from the
estimator function `f` evaluated at `eta = ε / K_ρ` on each sample. -/
public noncomputable def heterodyneEstimate (f : ℂ → ℝ → ℝ) (Kc eps : ℝ) (N : ℕ)
    (α : Fin N → ℂ) : ℝ :=
  sampleMean (fun z => f z (eps / Kc)) N α

/-- Eqs. (8) and (13): if the post-processing function is bounded by `B` on the samples,
then so is the sample mean, which is the boundedness hypothesis behind Hoeffding's
inequality in Theorem 2. -/
public theorem abs_sampleMean_le {f : ℂ → ℝ} {N : ℕ} {α : Fin N → ℂ} {B : ℝ}
    (hN : 0 < N) (hf : ∀ i, |f (α i)| ≤ B) : |sampleMean f N α| ≤ B := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsum : |∑ i : Fin N, f (α i)| ≤ (N : ℝ) * B := by
    calc |∑ i : Fin N, f (α i)| ≤ ∑ i : Fin N, |f (α i)| :=
          Finset.abs_sum_le_sum_abs (s := Finset.univ) (f := fun i => f (α i))
      _ ≤ ∑ _i : Fin N, B := Finset.sum_le_sum (fun i _ => hf i)
      _ = (N : ℝ) * B := by simp
  unfold sampleMean
  rw [abs_div, abs_of_pos hNpos, div_le_iff₀ hNpos]
  calc |∑ i : Fin N, f (α i)| ≤ (N : ℝ) * B := hsum
    _ = B * (N : ℝ) := by ring

/-- Eqs. (8) and (13): the normalised heterodyne estimator is bounded by `1` whenever
`|f (α i, ε / K)| ≤ 1` on every sample. -/
public theorem abs_heterodyneEstimate_le_one {f : ℂ → ℝ → ℝ} {Kc eps : ℝ} {N : ℕ}
    {α : Fin N → ℂ} (hN : 0 < N) (hf : ∀ i, |f (α i) (eps / Kc)| ≤ 1) :
    |heterodyneEstimate f Kc eps N α| ≤ 1 := by
  unfold heterodyneEstimate
  exact abs_sampleMean_le hN hf

/-- Cor. 1, Eq. (7): an estimate together with an error bound yields a certified lower
bound `est - err` and upper bound `est + err` on the fidelity `F (ρ, σ)`. -/
public theorem fidelityWitness {F est err : ℝ} (h : |F - est| ≤ err) :
    est - err ≤ F ∧ F ≤ est + err := by
  have h1 : -err ≤ F - est := (abs_le.mp h).1
  have h2 : F - est ≤ err := (abs_le.mp h).2
  constructor
  · linarith
  · linarith

/-- Theorem 1, Eq. (6): an estimator error bounded by `eta * K_A` stays bounded by
`eta * S` for any larger energy bound `S ≥ K_A` and `0 ≤ eta`. -/
public theorem error_le_mul_of_le {err Kc S eta : ℝ} (heta : 0 ≤ eta) (hK : Kc ≤ S)
    (h : |err| ≤ eta * Kc) : |err| ≤ eta * S :=
  le_trans h (mul_le_mul_of_nonneg_left hK heta)

/-! ## Fock tails and energy-cutoff truncation (Section V) -/

/-- Section V, support estimation (Eq. (16)): the Fock tail above the energy cutoff `E`,
i.e. the mass of the samples with `|α|^2 > E` counted by the support-estimation step. -/
public noncomputable def fockTail (p : ℕ → ℝ) (E N : ℕ) : ℝ :=
  ∑ n ∈ (Finset.range (N + 1)).filter (fun n => E < n), p n

/-- The mean Fock energy `∑_{n} n p n` of a distribution truncated at `N`. -/
public noncomputable def meanEnergy (p : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range (N + 1), (n : ℝ) * p n

/-- The energy-cutoff truncation of a Fock distribution at level `E`. -/
public noncomputable def fockTruncate (p : ℕ → ℝ) (E n : ℕ) : ℝ :=
  if n ≤ E then p n else 0

/-- Section V, support estimation: `(E+1)` times the Fock tail is bounded by the mean
Fock energy, the energy-cutoff (Markov) bound used to control the truncated support. -/
public theorem fockTail_mul_le_meanEnergy (p : ℕ → ℝ) (hp : ∀ n, 0 ≤ p n) (E N : ℕ) :
    ((E : ℝ) + 1) * fockTail p E N ≤ meanEnergy p N := by
  unfold meanEnergy
  calc ((E : ℝ) + 1) * fockTail p E N
      = ∑ n ∈ (Finset.range (N + 1)).filter (fun n => E < n), ((E : ℝ) + 1) * p n := by
        unfold fockTail
        rw [Finset.mul_sum]
    _ ≤ ∑ n ∈ (Finset.range (N + 1)).filter (fun n => E < n), (n : ℝ) * p n := by
        refine Finset.sum_le_sum (fun n hn => ?_)
        have hEn : E < n := (Finset.mem_filter.mp hn).2
        have hn' : ((E : ℝ) + 1) ≤ (n : ℝ) := by
          have h1 : (((E + 1 : ℕ)) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.succ_le_of_lt hEn)
          simpa using h1
        exact mul_le_mul_of_nonneg_right hn' (hp n)
    _ ≤ ∑ n ∈ Finset.range (N + 1), (n : ℝ) * p n := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
        · intro n hn
          simp only [Finset.mem_filter] at hn
          exact hn.1
        · intro n _ _
          exact mul_nonneg (Nat.cast_nonneg n) (hp n)

/-- Fock-diagonal trace distance `(1/2) ∑ |p n - q n|` between two Fock distributions,
the trace distance of the corresponding diagonal density operators. -/
public noncomputable def diagonalTraceDistance (p q : ℕ → ℝ) (N : ℕ) : ℝ :=
  (1 / 2) * ∑ n ∈ Finset.range (N + 1), |p n - q n|

/-- Section V, energy-cutoff truncation: the trace distance between a Fock distribution
and its truncation at `E` equals half the Fock tail above `E`. -/
public theorem diagonalTraceDistance_truncate (p : ℕ → ℝ) (hp : ∀ n, 0 ≤ p n) (E N : ℕ) :
    diagonalTraceDistance p (fockTruncate p E) N = (1 / 2) * fockTail p E N := by
  have hsum : (∑ n ∈ Finset.range (N + 1), |p n - fockTruncate p E n|)
      = ∑ n ∈ (Finset.range (N + 1)).filter (fun n => E < n), p n := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    by_cases h : E < n
    · have hle : ¬ n ≤ E := Nat.not_le.mpr h
      simp [fockTruncate, h, hle, abs_of_nonneg (hp n)]
    · have hle : n ≤ E := Nat.le_of_not_lt h
      simp [fockTruncate, h, hle]
  unfold diagonalTraceDistance fockTail
  rw [hsum]

/-- Section V, energy-cutoff truncation: truncating a Fock distribution at the energy
cutoff `E` changes the Fock-diagonal trace distance by at most `meanEnergy / (2 (E+1))`. -/
public theorem diagonalTraceDistance_truncate_le (p : ℕ → ℝ) (hp : ∀ n, 0 ≤ p n) (E N : ℕ) :
    diagonalTraceDistance p (fockTruncate p E) N ≤ meanEnergy p N / (2 * ((E : ℝ) + 1)) := by
  rw [diagonalTraceDistance_truncate p hp E N]
  have h := fockTail_mul_le_meanEnergy p hp E N
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * ((E : ℝ) + 1))]
  nlinarith [h]

/-! ## Hoeffding and union-bound failure probabilities, Eqs. (10)-(12) -/

/-- Eq. (10): the Hoeffding failure probability `4 exp (-N ε'^2 / ((2 + k + l) C_kl))`
attached to a single matrix element `σ_kl` estimated from `N` samples. -/
public noncomputable def hoeffdingFailure (C eps : ℝ) (k l N : ℕ) : ℝ :=
  4 * Real.exp (-((N : ℝ) * eps ^ 2) / (C * ((k : ℝ) + (l : ℝ) + 2)))

/-- Eq. (10): the Hoeffding failure probability is strictly positive. -/
public theorem hoeffdingFailure_pos (C eps : ℝ) (k l N : ℕ) :
    0 < hoeffdingFailure C eps k l N := by
  unfold hoeffdingFailure
  exact mul_pos (by norm_num) (Real.exp_pos _)

/-- Eq. (12): the union-bound failure sum over the triangle `0 ≤ k ≤ l ≤ E` of Theorem 3. -/
public noncomputable def unionFailure (p : ℕ → ℕ → ℝ) (E : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (E + 1), ∑ l ∈ (Finset.range (E + 1)).filter (fun l => k ≤ l), p k l

/-- Theorem 3, Eq. (12): the triangular union-bound failure sum is at most the sum over
the full square `0 ≤ k, l ≤ E`, since all failure probabilities are nonnegative. -/
public theorem unionFailure_le_square {p : ℕ → ℕ → ℝ} (hp : ∀ k l, 0 ≤ p k l) (E : ℕ) :
    unionFailure p E ≤ ∑ k ∈ Finset.range (E + 1), ∑ l ∈ Finset.range (E + 1), p k l := by
  unfold unionFailure
  refine Finset.sum_le_sum (fun k _ => ?_)
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro l hl
    simp only [Finset.mem_filter] at hl
    exact hl.1
  · intro l _ _
    exact hp k l

end QatlibQuantumMeasurement.Papers.TrustCV19
