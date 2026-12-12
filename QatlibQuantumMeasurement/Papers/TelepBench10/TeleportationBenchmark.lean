module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Teleportation benchmarks: algebraic core

Formalization of the algebraic core of arXiv:1004.1843v1 (Guta, Bowles, Adesso),
fixed edition 1004.1843v1: the geometric population sums and the closed-form risk of
Lemma 3.2 for displaced thermal states, the stochastic ordering of Definition 3.3 and
Lemma 3.4, the single-crossing trace-distance identity behind Theorem 3.1, the finite
maximum-risk formulation of Eq. (2), and the classical benchmark-fidelity
certification thresholds for i.i.d. copies.
-/

namespace QatlibQuantumMeasurement.Papers.TelepBench10

noncomputable section

/-- Input thermal population `q_i = (1 - s) s^i` of the displaced thermal state
`Φ = ∑ k, (1 - s) s^k |k><k|` of Section 3 of the fixed edition. -/
public def thermalWeight (s : ℝ) (i : ℕ) : ℝ :=
  (1 - s) * s ^ i

/-- Partial population sum `∑_{i=0}^{m} q_i` of the thermal state, the finite sum
appearing in the proof of Lemma 3.2. -/
public def thermalTail (s : ℝ) (m : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (m + 1), thermalWeight s i

/-- Output thermal parameter `s~ = (2 - s)^{-1}` of the state `Φ~` obtained by
heterodyne measurement followed by coherent-state repreparation, Section 3. -/
public def outputSqueezing (s : ℝ) : ℝ :=
  (2 - s)⁻¹

/-- Output thermal population `p_i = (1 - s~) s~^i` of the measure-and-prepare
output `Φ~`, Section 3. -/
public def outputWeight (s : ℝ) (i : ℕ) : ℝ :=
  thermalWeight (outputSqueezing s) i

/-- Benchmark risk `R*(s, m) = 2 (s~^{m+1} - s^{m+1})` of the heterodyne
measure-and-prepare scheme; for the crossing index `m = m0` this is the closed form
`2 (2 - s)^{-m0-1} - 2 s^{m0+1}` of Lemma 3.2. -/
public def heterodyneRisk (s : ℝ) (m : ℕ) : ℝ :=
  2 * (outputSqueezing s ^ (m + 1) - s ^ (m + 1))

/-- Real crossing exponent `m0 = - log (2 - s) / log (s (2 - s))` of Lemma 3.2,
the solution of `p_i = q_i` for the two geometric populations. -/
public def crossingIndex (s : ℝ) : ℝ :=
  (- Real.log (2 - s)) / Real.log (s * (2 - s))

/-- Classical measure-and-prepare benchmark fidelity `(n + 1)/(n + d)`: the optimal
fidelity for estimating one `d`-dimensional state from `n` identically prepared
copies (`2/3` for a single qubit), the threshold in the certification test of
Section 1. -/
public def benchmarkFidelity (d n : ℕ) : ℝ :=
  ((n : ℝ) + 1) / ((n : ℝ) + d)

/-- Certification predicate of Section 1: a measured fidelity strictly above the
classical measure-and-prepare benchmark certifies a genuine quantum experiment. -/
public def certifiesEntanglement (d n : ℕ) (F : ℝ) : Prop :=
  benchmarkFidelity d n < F

/-- Certification test for displaced thermal states: an experiment whose trace-norm
risk is below the optimal measure-and-prepare risk `R*(s)` of Lemma 3.2 beats every
measure-and-prepare scheme. -/
public def certifiesThermalBenchmark (s : ℝ) (m : ℕ) (risk : ℝ) : Prop :=
  risk < heterodyneRisk s m

/-- Trace-norm distance `kp - qk_1` of two diagonal states truncated at `N`, i.e.
the `l1` distance of their population vectors, as in the proof of Lemma 3.2. -/
public def diagonalTraceDistance (p q : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ i ∈ Finset.range N, |p i - q i|

/-- Definition 3.3: `p` is stochastically smaller than `q` when every partial sum
of `p` dominates the corresponding partial sum of `q`. -/
public def StochasticallySmaller (p q : ℕ → ℝ) : Prop :=
  ∀ m : ℕ, (∑ i ∈ Finset.range (m + 1), q i) ≤ ∑ i ∈ Finset.range (m + 1), p i

/-- Maximum of a finite list of risk values: the discrete form of the supremum over
parameters in the maximum risk of Eq. (2). -/
public def finiteMax {ι : Type*} (R : ι → ℝ) (l : List ι) : ℝ :=
  l.foldr (fun i acc => max (R i) acc) 0

/-- Repetition fidelity `(cos α)^{2n}` of `n` reprepared copies discussed after
Eq. (3). -/
public def repetitionFidelity (a : ℝ) (n : ℕ) : ℝ :=
  a ^ (2 * n)

/-- Positivity of the input thermal populations `q_i = (1 - s) s^i` of Section 3
for `0 ≤ s ≤ 1`. -/
public theorem thermalWeight_nonneg {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (i : ℕ) :
    0 ≤ thermalWeight s i := by
  unfold thermalWeight
  exact mul_nonneg (sub_nonneg.mpr hs1) (pow_nonneg hs i)

/-- Geometric partial-sum identity `∑_{i=0}^{m} (1 - s) s^i = 1 - s^{m+1}` used in
the proof of Lemma 3.2. -/
public theorem thermalTail_eq (s : ℝ) (m : ℕ) :
    thermalTail s m = 1 - s ^ (m + 1) := by
  induction m with
  | zero =>
      unfold thermalTail thermalWeight
      simp
  | succ m ih =>
      have hstep : thermalTail s (m + 1) = thermalTail s m + thermalWeight s (m + 1) := by
        simpa [thermalTail, thermalWeight] using
          (Finset.sum_range_succ (fun i => (1 - s) * s ^ i) (m + 1))
      rw [hstep, ih]
      unfold thermalWeight
      simp only [pow_succ]
      ring

/-- Nonnegativity of the thermal partial sums for `0 ≤ s ≤ 1`, Section 3. -/
public theorem thermalTail_nonneg {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (m : ℕ) :
    0 ≤ thermalTail s m := by
  rw [thermalTail_eq]
  have hpow : s ^ (m + 1) ≤ 1 := by
    simpa using pow_le_pow_left₀ hs hs1 (m + 1)
  linarith

/-- Monotonicity in the squeezing parameter: for `0 ≤ s ≤ t ≤ 1` the partial sum
`thermalTail t m` is dominated by `thermalTail s m`, i.e. the geometric populations
become stochastically larger as `s` increases (Section 3). -/
public theorem thermalTail_antitone {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (_ht : t ≤ 1)
    (m : ℕ) : thermalTail t m ≤ thermalTail s m := by
  rw [thermalTail_eq, thermalTail_eq]
  have hpow : s ^ (m + 1) ≤ t ^ (m + 1) := pow_le_pow_left₀ hs hst (m + 1)
  linarith

/-- Positivity of the output thermal parameter `s~ = (2 - s)^{-1}` for
`0 ≤ s ≤ 1`, Section 3. -/
public theorem outputSqueezing_pos {s : ℝ} (_hs : 0 ≤ s) (hs1 : s ≤ 1) :
    0 < outputSqueezing s := by
  unfold outputSqueezing
  rw [inv_pos]
  linarith

/-- Upper bound `s~ ≤ 1` for `0 ≤ s ≤ 1`, Section 3. -/
public theorem outputSqueezing_le_one {s : ℝ} (_hs : 0 ≤ s) (hs1 : s ≤ 1) :
    outputSqueezing s ≤ 1 := by
  have hpos : (0 : ℝ) < 2 - s := by linarith
  unfold outputSqueezing
  rw [← one_div, div_le_iff₀ hpos]
  linarith

/-- Strict bound `s~ < 1` for `0 ≤ s < 1`, Section 3. -/
public theorem outputSqueezing_lt_one {s : ℝ} (_hs : 0 ≤ s) (hs1 : s < 1) :
    outputSqueezing s < 1 := by
  have hpos : (0 : ℝ) < 2 - s := by linarith
  unfold outputSqueezing
  rw [← one_div, div_lt_iff₀ hpos]
  linarith

/-- Lower bound `1/2 ≤ s~` for `0 ≤ s ≤ 1`, Section 3. -/
public theorem half_le_outputSqueezing {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    (1 : ℝ) / 2 ≤ outputSqueezing s := by
  have hpos : (0 : ℝ) < 2 - s := by linarith
  unfold outputSqueezing
  rw [← one_div, le_div_iff₀ hpos]
  linarith

/-- The output thermal parameter strictly exceeds the input one, `s < s~` for
`0 ≤ s < 1`: the heterodyne measure-and-prepare map adds noise, Section 3. -/
public theorem lt_outputSqueezing {s : ℝ} (_hs : 0 ≤ s) (hs1 : s < 1) :
    s < outputSqueezing s := by
  have hpos : (0 : ℝ) < 2 - s := by linarith
  unfold outputSqueezing
  rw [← one_div, lt_div_iff₀ hpos]
  nlinarith [sq_nonneg (1 - s)]

/-- Monotonicity of the output squeezing `s~ = (2 - s)^{-1}` in `s` on the physical
interval, Section 3. -/
public theorem outputSqueezing_mono {s t : ℝ} (_hs : 0 ≤ s) (hst : s ≤ t) (ht : t < 2) :
    outputSqueezing s ≤ outputSqueezing t := by
  have hs2 : (0 : ℝ) < 2 - s := by linarith
  have ht2 : (0 : ℝ) < 2 - t := by linarith
  unfold outputSqueezing
  rw [← one_div, ← one_div, div_le_div_iff₀ hs2 ht2]
  linarith

/-- Identity `1 - s~ = (1 - s)/(2 - s)` for the output population weight, Section 3. -/
public theorem one_sub_outputSqueezing {s : ℝ} (h : 2 - s ≠ 0) :
    1 - outputSqueezing s = (1 - s) / (2 - s) := by
  unfold outputSqueezing
  field_simp [h]
  ring

/-- Positivity of the real crossing exponent `m0 = - log (2 - s) / log (s (2 - s))`
for `0 < s < 1`, Lemma 3.2. -/
public theorem crossingIndex_pos {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    0 < crossingIndex s := by
  unfold crossingIndex
  have h2 : (1 : ℝ) < 2 - s := by linarith
  have hnum : 0 < Real.log (2 - s) := Real.log_pos h2
  have hspos : 0 < s * (2 - s) := mul_pos hs (by linarith)
  have hlt1 : s * (2 - s) < 1 := by nlinarith [sq_nonneg (1 - s)]
  have hden : Real.log (s * (2 - s)) < 0 := Real.log_neg hspos hlt1
  exact div_pos_of_neg_of_neg (by linarith) hden

/-- Lemma 3.2, deficit form: `R*(s, m) = 2 (∑_{i=0}^{m} q_i - ∑_{i=0}^{m} p_i)`,
twice the population deficit of the two geometric distributions. -/
public theorem heterodyneRisk_eq (s : ℝ) (m : ℕ) :
    heterodyneRisk s m = 2 * (thermalTail s m - thermalTail (outputSqueezing s) m) := by
  unfold heterodyneRisk
  rw [thermalTail_eq, thermalTail_eq]
  ring

/-- Lemma 3.2, closed form `R*(s) = 2 (2 - s)^{-m-1} - 2 s^{m+1}`. -/
public theorem lemma32_closed_form (s : ℝ) (m : ℕ) :
    heterodyneRisk s m = 2 * (((2 - s) ^ (m + 1))⁻¹ - s ^ (m + 1)) := by
  unfold heterodyneRisk outputSqueezing
  rw [inv_pow]

/-- Positivity of the benchmark risk `R*(s) > 0` for `0 ≤ s < 1` (Lemma 3.2 with
`s~ > s`): every measure-and-prepare scheme has strictly positive trace-norm risk. -/
public theorem heterodyneRisk_pos {s : ℝ} (hs : 0 ≤ s) (hs1 : s < 1) (m : ℕ) :
    0 < heterodyneRisk s m := by
  unfold heterodyneRisk
  have hlt : s < outputSqueezing s := lt_outputSqueezing hs hs1
  have hpow : s ^ (m + 1) < outputSqueezing s ^ (m + 1) :=
    pow_lt_pow_left₀ hlt hs (Nat.succ_ne_zero m)
  linarith

/-- The benchmark risk never exceeds the maximal trace distance `2`, Section 3. -/
public theorem heterodyneRisk_le_two {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (m : ℕ) :
    heterodyneRisk s m ≤ 2 := by
  unfold heterodyneRisk
  have hs' : 0 ≤ outputSqueezing s := (outputSqueezing_pos hs hs1).le
  have h1 : outputSqueezing s ^ (m + 1) ≤ 1 := by
    simpa using pow_le_pow_left₀ hs' (outputSqueezing_le_one hs hs1) (m + 1)
  have h2 : 0 ≤ s ^ (m + 1) := pow_nonneg hs (m + 1)
  linarith

/-- Nonnegativity of the repetition fidelity `(cos α)^{2n}` of Eq. after (3). -/
public theorem repetitionFidelity_nonneg {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    0 ≤ repetitionFidelity a n := by
  unfold repetitionFidelity
  exact pow_nonneg ha (2 * n)

/-- Monotonicity in the copy count: for `0 ≤ a ≤ 1` the repetition fidelity
`(cos α)^{2n}` is nonincreasing in `n`, Eq. after (3). -/
public theorem repetitionFidelity_antitone {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (n : ℕ) :
    repetitionFidelity a (n + 1) ≤ repetitionFidelity a n := by
  unfold repetitionFidelity
  have h2 : a ^ 2 ≤ 1 := by
    simpa [pow_two] using mul_self_le_mul_self ha ha1
  have hpow : a ^ (2 * (n + 1)) = a ^ (2 * n) * a ^ 2 := by
    rw [show 2 * (n + 1) = 2 * n + 2 by ring, pow_add]
  rw [hpow]
  calc a ^ (2 * n) * a ^ 2 ≤ a ^ (2 * n) * 1 :=
        mul_le_mul_of_nonneg_left h2 (pow_nonneg ha (2 * n))
    _ = a ^ (2 * n) := mul_one _

/-- Definition 3.3 is reflexive. -/
public theorem stochasticallySmaller_refl (p : ℕ → ℝ) :
    StochasticallySmaller p p := by
  unfold StochasticallySmaller
  intro m
  exact le_rfl

/-- Definition 3.3 is transitive. -/
public theorem stochasticallySmaller_trans {p q r : ℕ → ℝ}
    (hpq : StochasticallySmaller p q) (hqr : StochasticallySmaller q r) :
    StochasticallySmaller p r := by
  unfold StochasticallySmaller at *
  intro m
  exact le_trans (hqr m) (hpq m)

/-- Lemma 3.4, thermal form: the output population of the optimal (vacuum) channel
is stochastically smaller than any thermal output population with parameter
`t ≥ s~`. -/
public theorem lemma34_stochastic_order {s t : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hst : outputSqueezing s ≤ t) (ht1 : t ≤ 1) :
    StochasticallySmaller (outputWeight s) (thermalWeight t) := by
  unfold StochasticallySmaller
  intro m
  have h := thermalTail_antitone (outputSqueezing_pos hs hs1).le hst ht1 m
  simpa [thermalTail, outputWeight] using h

/-- Single-crossing identity for the trace distance: if two populations have equal
total mass on a finite window and cross once at `m`, the `l1` distance is twice the
population deficit below the crossing point, the key step of Lemma 3.2. -/
public theorem diagonalTraceDistance_eq_two_mul_deficit
    (p q : ℕ → ℝ) (m k : ℕ)
    (hsum : (∑ i ∈ Finset.range (m + 1 + k), p i)
      = ∑ i ∈ Finset.range (m + 1 + k), q i)
    (hlow : ∀ i, i ≤ m → p i ≤ q i)
    (hhigh : ∀ i, m < i → q i ≤ p i) :
    diagonalTraceDistance p q (m + 1 + k)
      = 2 * ∑ i ∈ Finset.range (m + 1), (q i - p i) := by
  unfold diagonalTraceDistance
  conv_lhs => rw [Finset.sum_range_add (fun i => |p i - q i|) (m + 1) k]
  have hlow_abs : (∑ i ∈ Finset.range (m + 1), |p i - q i|)
      = ∑ i ∈ Finset.range (m + 1), (q i - p i) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hle : p i - q i ≤ 0 := sub_nonpos.mpr (hlow i hi')
    rw [abs_of_nonpos hle]
    ring
  have hhigh_abs : (∑ i ∈ Finset.range k, |p (m + 1 + i) - q (m + 1 + i)|)
      = ∑ i ∈ Finset.range k, (p (m + 1 + i) - q (m + 1 + i)) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hlt : m < m + 1 + i :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self m) (Nat.le_add_right (m + 1) i)
    have hnn : 0 ≤ p (m + 1 + i) - q (m + 1 + i) :=
      sub_nonneg.mpr (hhigh (m + 1 + i) hlt)
    rw [abs_of_nonneg hnn]
  have hsplit :
      (∑ i ∈ Finset.range (m + 1), p i) + (∑ i ∈ Finset.range k, p (m + 1 + i))
        = (∑ i ∈ Finset.range (m + 1), q i) + (∑ i ∈ Finset.range k, q (m + 1 + i)) := by
    rw [← Finset.sum_range_add (fun i => p i) (m + 1) k,
      ← Finset.sum_range_add (fun i => q i) (m + 1) k]
    simpa using hsum
  have hLH : (∑ i ∈ Finset.range (m + 1), (q i - p i))
      = ∑ i ∈ Finset.range k, (p (m + 1 + i) - q (m + 1 + i)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    linarith
  rw [hlow_abs, hhigh_abs, hLH]
  ring

/-- Lemma 3.2 trace-norm computation, finite-window conditional form: if the output
and input populations have equal total mass on a window of length `m + 1 + k` and
cross once at `m`, then the trace distance equals the benchmark risk `R*(s, m)`. In
the paper the window is all of `ℕ`, where both geometric series sum to one. -/
public theorem lemma32_traceDistance_of_crossing
    (s : ℝ) (m k : ℕ)
    (hsum : (∑ i ∈ Finset.range (m + 1 + k), outputWeight s i)
      = ∑ i ∈ Finset.range (m + 1 + k), thermalWeight s i)
    (hlow : ∀ i, i ≤ m → outputWeight s i ≤ thermalWeight s i)
    (hhigh : ∀ i, m < i → thermalWeight s i ≤ outputWeight s i) :
    diagonalTraceDistance (outputWeight s) (thermalWeight s) (m + 1 + k)
      = heterodyneRisk s m := by
  rw [diagonalTraceDistance_eq_two_mul_deficit (outputWeight s) (thermalWeight s)
    m k hsum hlow hhigh]
  rw [heterodyneRisk_eq]
  congr 1
  rw [Finset.sum_sub_distrib]
  simp [thermalTail, outputWeight]

/-- Eq. (2), finite form: every entry of a finite list is bounded by its maximum. -/
public theorem le_finiteMax {ι : Type*} (R : ι → ℝ) {l : List ι} {i : ι}
    (hi : i ∈ l) : R i ≤ finiteMax R l := by
  induction l with
  | nil => cases hi
  | cons a as ih =>
      show R i ≤ max (R a) (finiteMax R as)
      rcases List.mem_cons.mp hi with rfl | hmem
      · exact le_max_left _ _
      · exact le_trans (ih hmem) (le_max_right _ _)

/-- Eq. (2), finite form: a bound valid on a finite parameter list bounds its
maximum risk. -/
public theorem finiteMax_le {ι : Type*} (R : ι → ℝ) (l : List ι) {B : ℝ}
    (h0 : 0 ≤ B) (h : ∀ i ∈ l, R i ≤ B) : finiteMax R l ≤ B := by
  induction l with
  | nil => simpa [finiteMax] using h0
  | cons a as ih =>
      show max (R a) (finiteMax R as) ≤ B
      exact max_le (h a (by simp)) (ih (fun i hi => h i (by simp [hi])))

/-- Eq. (2), finite form: the finite maximum is monotone in the risk profile. -/
public theorem finiteMax_mono {ι : Type*} {R S : ι → ℝ} (l : List ι)
    (h : ∀ i ∈ l, R i ≤ S i) : finiteMax R l ≤ finiteMax S l := by
  induction l with
  | nil => simp [finiteMax]
  | cons a as ih =>
      show max (R a) (finiteMax R as) ≤ max (S a) (finiteMax S as)
      exact max_le
        (le_trans (h a (by simp)) (le_max_left _ _))
        (le_trans (ih (fun i hi => h i (by simp [hi]))) (le_max_right _ _))

/-- Theorem 3.1 in finite form: the risk of the optimal measure-and-prepare scheme
`L*` is pointwise dominated by the risk of any scheme `L`, hence its maximum risk
`Rmax(L*)` is at most `Rmax(L)` (Eq. (2)). -/
public theorem theorem31_minimax {ι : Type*} (l : List ι) (Rstar RL : ι → ℝ)
    (hpoint : ∀ i ∈ l, Rstar i ≤ RL i) :
    finiteMax Rstar l ≤ finiteMax RL l :=
  finiteMax_mono (R := Rstar) (S := RL) l hpoint

/-- Positivity of the classical benchmark fidelity `(n+1)/(n+d)` for `d > 0`,
Section 1. -/
public theorem benchmarkFidelity_pos (d n : ℕ) (hd : 0 < d) :
    0 < benchmarkFidelity d n := by
  unfold benchmarkFidelity
  have hd' : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hnum : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hden : (0 : ℝ) < (n : ℝ) + d := by linarith
  exact div_pos hnum hden

/-- The classical benchmark fidelity is strictly below `1` for `d > 1`, so a
perfect fidelity certifies entanglement (Section 1). -/
public theorem benchmarkFidelity_lt_one (d n : ℕ) (hd : 1 < d) :
    benchmarkFidelity d n < 1 := by
  unfold benchmarkFidelity
  have hd' : (1 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hden : (0 : ℝ) < (n : ℝ) + d := by linarith
  rw [div_lt_iff₀ hden]
  nlinarith

/-- Monotonicity in the copy count: the benchmark fidelity `(n+1)/(n+d)` is
nondecreasing in `n` for `d > 0` (Section 2, benchmark for i.i.d. states). -/
public theorem benchmarkFidelity_mono_copy (d n : ℕ) (hd : 0 < d) :
    benchmarkFidelity d n ≤ benchmarkFidelity d (n + 1) := by
  unfold benchmarkFidelity
  simp only [Nat.cast_add, Nat.cast_one]
  have hd' : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have h1 : (0 : ℝ) < (n : ℝ) + d := by linarith
  have h2 : (0 : ℝ) < (n : ℝ) + 1 + d := by linarith
  rw [div_le_div_iff₀ h1 h2]
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hd)
  nlinarith

/-- Monotonicity in the dimension parameter: the benchmark fidelity
`(n+1)/(n+d)` is nonincreasing in `d` (Section 1, certification threshold). -/
public theorem benchmarkFidelity_antitone_dim {d₁ d₂ n : ℕ} (h : d₁ ≤ d₂) (hd : 0 < d₁) :
    benchmarkFidelity d₂ n ≤ benchmarkFidelity d₁ n := by
  unfold benchmarkFidelity
  have hd' : (0 : ℝ) < (d₁ : ℝ) := Nat.cast_pos.mpr hd
  have h12 : (d₁ : ℝ) ≤ (d₂ : ℝ) := Nat.cast_le.mpr h
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hn1 : (0 : ℝ) ≤ (n : ℝ) + 1 := by linarith
  have h1 : (0 : ℝ) < (n : ℝ) + d₂ := by linarith
  have h2 : (0 : ℝ) < (n : ℝ) + d₁ := by linarith
  rw [div_le_div_iff₀ h1 h2]
  nlinarith [mul_nonneg hn1 (sub_nonneg.mpr h12)]

/-- Gap to unit fidelity: `1 - (n+1)/(n+d) = (d-1)/(n+d)`, the classical error
probability of the certification threshold (Section 1). -/
public theorem benchmarkFidelity_gap (d n : ℕ) (hd : 0 < d) :
    1 - benchmarkFidelity d n = ((d : ℝ) - 1) / ((n : ℝ) + d) := by
  unfold benchmarkFidelity
  have hd' : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hden : (0 : ℝ) < (n : ℝ) + d := by linarith
  have hne : ((n : ℝ) + d) ≠ 0 := ne_of_gt hden
  field_simp [hne]
  ring

/-- The single-qubit benchmark fidelity is `2/3`, the classical teleportation
threshold of Section 1 (`n = 1`, `d = 2`). -/
public theorem benchmarkFidelity_one_qubit : benchmarkFidelity 2 1 = 2 / 3 := by
  unfold benchmarkFidelity
  norm_num

/-- The certification test of Section 1: a fidelity certifies entanglement exactly
when it exceeds the classical benchmark. -/
public theorem certifiesEntanglement_iff (d n : ℕ) (F : ℝ) :
    certifiesEntanglement d n F ↔ benchmarkFidelity d n < F :=
  Iff.rfl

/-- Monotonicity of entanglement certification in the measured fidelity. -/
public theorem certifiesEntanglement_mono {d n : ℕ} {F G : ℝ}
    (h : certifiesEntanglement d n F) (hFG : F ≤ G) :
    certifiesEntanglement d n G := by
  unfold certifiesEntanglement at *
  exact lt_of_lt_of_le h hFG

/-- Monotonicity in the copy count: a fidelity certifying `n + 1` copies also
certifies `n` copies, since the classical benchmark is increasing in `n` (Section 2,
benchmark for i.i.d. states). -/
public theorem certifiesEntanglement_of_succ {d n : ℕ} (hd : 0 < d) {F : ℝ}
    (h : certifiesEntanglement d (n + 1) F) : certifiesEntanglement d n F := by
  unfold certifiesEntanglement at *
  exact lt_of_le_of_lt (benchmarkFidelity_mono_copy d n hd) h

/-- The benchmark fidelity itself does not certify: the certification inequality of
Section 1 is strict. -/
public theorem not_certifies_self (d n : ℕ) :
    ¬ certifiesEntanglement d n (benchmarkFidelity d n) := by
  unfold certifiesEntanglement
  exact lt_irrefl _

/-- Monotonicity of thermal certification in the measured risk: a lower trace-norm
risk is at least as good against the benchmark `R*(s)` of Lemma 3.2. -/
public theorem certifiesThermalBenchmark_mono {s : ℝ} {m : ℕ} {r r' : ℝ}
    (h : certifiesThermalBenchmark s m r) (hr : r' ≤ r) :
    certifiesThermalBenchmark s m r' := by
  unfold certifiesThermalBenchmark at *
  exact lt_of_le_of_lt hr h

/-- Vanishing risk certifies the displaced-thermal benchmark for `0 ≤ s < 1`, since
`R*(s) > 0` by Lemma 3.2. -/
public theorem certifiesThermalBenchmark_zero {s : ℝ} (hs : 0 ≤ s) (hs1 : s < 1) (m : ℕ) :
    certifiesThermalBenchmark s m 0 := by
  unfold certifiesThermalBenchmark
  exact heterodyneRisk_pos hs hs1 m

end

end QatlibQuantumMeasurement.Papers.TelepBench10
