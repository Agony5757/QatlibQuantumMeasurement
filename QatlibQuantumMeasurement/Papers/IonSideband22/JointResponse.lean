module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# All-down response of a joint sideband scan

[IonSideband22], arXiv:2205.11444v1, Eqs. (3)–(4). Each occupation
block starts in the down spin. Independent ideal Rabi rotations give a
tensor-product amplitude. The common pulse length is shared across modes.
-/

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.IonSideband22

open Real
noncomputable section

variable {d : ℕ}

/-- Rabi angle for occupation k of a single mode. -/
def angle (Ω t : ℝ) (k : ℕ) : ℝ := √((k : ℝ) + 1) * Ω * t

/-- Magnitudes up to signs and local phases for the two spin outcomes.
The false bit represents the unexcited spin. -/
def branch (a : ℝ) (up : Bool) : ℝ := if up then sin a else cos a

/-- Conditional amplitude up to local phases after the independent
blue-sideband rotations of the d addressed ions. -/
def amplitude (Ω : Fin d → ℝ) (t : ℝ) (k : Fin d → ℕ) (b : Fin d → Bool) : ℝ :=
  ∏ j, branch (angle (Ω j) t (k j)) (b j)

/-- Squared amplitudes of all bit strings sum to one, without truncating
the allowed occupations of any mode. -/
theorem spin_normalized (Ω : Fin d → ℝ) (t : ℝ) (k : Fin d → ℕ) :
    ∑ b : Fin d → Bool, amplitude Ω t k b ^ 2 = 1 := by
  simp only [amplitude, ← Finset.prod_pow]
  rw [← Fintype.prod_sum (fun j (b : Bool) => branch (angle (Ω j) t (k j)) b ^ 2)]
  simp [branch, Real.sin_sq_add_cos_sq]

/-- The product basis function used in the population fit of Eq. (4). -/
def response (Ω : Fin d → ℝ) (t : ℝ) (k : Fin d → ℕ) : ℝ :=
  ∏ j, cos (angle (Ω j) t (k j)) ^ 2

/-- All-down projection removes every excited branch. -/
theorem down_weight (Ω : Fin d → ℝ) (t : ℝ) (k : Fin d → ℕ) :
    amplitude Ω t k (fun _ => false) ^ 2 = response Ω t k := by
  simp [amplitude, response, branch, Finset.prod_pow]

/-- The all-down conditional probability is between zero and one. -/
theorem response_range (Ω : Fin d → ℝ) (t : ℝ) (k : Fin d → ℕ) :
    response Ω t k ∈ Set.Icc (0 : ℝ) 1 := by
  rw [← down_weight]
  refine ⟨sq_nonneg _, ?_⟩
  exact (Finset.single_le_sum (f := fun b => amplitude Ω t k b ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ (fun _ => false))).trans_eq (spin_normalized Ω t k)

/-- A spin marginal obtained by mixing the conditional Born weights
with the input joint Fock populations. -/
def spinLaw (P : (Fin d → ℕ) → ℝ) (Ω : Fin d → ℝ) (t : ℝ) (b : Fin d → Bool) : ℝ :=
  ∑' k, P k * amplitude Ω t k b ^ 2

/-- The all-down probability in Eq. (4) is the sum of a convergent
series over all occupations, for any normalized nonnegative population. -/
theorem all_down {P : (Fin d → ℕ) → ℝ} (hp : ∀ k, 0 ≤ P k) (hs : HasSum P 1)
    (Ω : Fin d → ℝ) (t : ℝ) :
    HasSum (fun k => P k * response Ω t k) (spinLaw P Ω t (fun _ => false)) := by
  have h : Summable (fun k => P k * response Ω t k) :=
    Summable.of_nonneg_of_le (fun k => mul_nonneg (hp k) (response_range Ω t k).1)
      (fun k => mul_le_of_le_one_right (hp k) (response_range Ω t k).2) hs.summable
  simpa only [spinLaw, down_weight] using h.hasSum

/-- At zero pulse duration every normalized initial occupation law gives
the all-down outcome with certainty. -/
theorem zero_pulse {P : (Fin d → ℕ) → ℝ} (hs : HasSum P 1) (Ω : Fin d → ℝ) :
    spinLaw P Ω 0 (fun _ => false) = 1 := by
  simp [spinLaw, amplitude, branch, angle, hs.tsum_eq]

/-- The absolute bias from discarding occupations outside any finite
cutoff is at most the discarded population, uniformly in the pulse time. -/
theorem cutoff_error {P : (Fin d → ℕ) → ℝ} (hp : ∀ k, 0 ≤ P k) (hs : HasSum P 1)
    (Ω : Fin d → ℝ) (t : ℝ) (S : Finset (Fin d → ℕ)) :
    |spinLaw P Ω t (fun _ => false) - ∑ k ∈ S, P k * response Ω t k| ≤
      1 - ∑ k ∈ S, P k := by
  have h := all_down hp hs Ω t
  have h1 := sum_le_hasSum S (fun k _ => mul_nonneg (hp k) (response_range Ω t k).1) h
  have h2 := sum_le_hasSum S (fun k _ =>
    sub_nonneg.mpr (mul_le_of_le_one_right (hp k) (response_range Ω t k).2)) (hs.sub h)
  simp only [Finset.sum_sub_distrib] at h2
  rw [abs_of_nonneg (sub_nonneg.mpr h1)]
  linarith

/-- Two equally driven modes cannot distinguish an exchanged pair of
Fock populations using only the common-time all-down curve. -/
theorem swap_collision (ω t : ℝ) (m n : ℕ) :
    response (fun _ : Fin 2 => ω) t (fun j => if j = 0 then m else n) =
    response (fun _ : Fin 2 => ω) t (fun j => if j = 0 then n else m) := by
  simp [response, Fin.prod_univ_two, mul_comm]

end
end QatlibQuantumMeasurement.Papers.IonSideband22
