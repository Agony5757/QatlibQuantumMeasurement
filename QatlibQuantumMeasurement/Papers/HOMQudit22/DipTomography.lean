module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Recovering qudit coherences from Hong–Ou–Mandel dips

[HOMQudit22], arXiv:2205.11160v1, p. 2, Eqs. (2)–(10). We start with
the independent-input factorial moments of the low-efficiency model. The
common background cancels even when the mode overlap is imperfect.
-/

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.HOMQudit22

open scoped ComplexConjugate
noncomputable section

/-- Detector product, mean populations, factorial correlations and the
common matched fraction in Eqs. (3) and (7). -/
structure Setup where
  η : ℝ
  signal : ℝ
  probe : ℝ
  gs : ℝ
  gp : ℝ
  matched : ℝ

/-- Eq. (7) on a mode of weight p, with a common dark-count offset. -/
def coincidence (s : Setup) (p dark : ℝ) : ℝ :=
  dark + s.η / 4 * (s.signal ^ 2 * s.gs + s.probe ^ 2 * s.gp +
    2 * s.signal * s.probe * (1 - s.matched * p))

/-- Eq. (9) at infinite delay minus Eq. (7) at zero delay. -/
def dip (s : Setup) (p dark : ℝ) : ℝ := coincidence s 0 dark - coincidence s p dark

/-- Common contrast multiplying the unknown probability in Eq. (10). -/
def gain (s : Setup) : ℝ := s.η * s.signal * s.probe * s.matched / 2

/-- Neither factorial moment nor a delay-independent dark count contributes
to the dip. The surviving contrast includes the matched-mode fraction. -/
theorem depth (s : Setup) (p dark : ℝ) : dip s p dark = gain s * p := by
  unfold dip coincidence gain
  ring

/-- Complete distinguishability gives identical data for all input modes. -/
theorem blind (s : Setup) (h : s.matched = 0) (p dark : ℝ) : dip s p dark = 0 := by
  simp [depth, gain, h]

variable {ι : Type*} [Fintype ι]

/-- The real part of the quadratic form for the probe vector in Eq. (5). -/
def overlap (ρ : ι → ι → ℂ) (v : ι → ℂ) : ℝ :=
  (∑ i, conj (v i) * ∑ j, ρ i j * v j).re

/-- The sum of all basis dips calibrates the gain without prior photon
statistics, provided the state has unit trace. -/
theorem diagonal_sum (s : Setup) (ρ : ι → ι → ℂ) (h : ∑ i, (ρ i i).re = 1)
    (bg : ι → ℝ) : ∑ i, dip s (ρ i i).re (bg i) = gain s := by
  simp_rw [depth]
  rw [← Finset.mul_sum, h, mul_one]

/-- Normalize any additional dip by the measured basis total. -/
theorem self_calibrate {s : Setup} (hs : gain s ≠ 0) (ρ : ι → ι → ℂ)
    (h : ∑ i, (ρ i i).re = 1) (bg : ι → ℝ) (p dark : ℝ) :
    dip s p dark / (∑ i, dip s (ρ i i).re (bg i)) = p := by
  rw [diagonal_sum s ρ h, depth]
  field_simp

variable [DecidableEq ι]

/-- The two-arm numerator eᵢ + z eⱼ. For distinct ports and |z| = 1 the
normalized Born weight divides its quadratic form by two. -/
def pair (i j : ι) (z : ℂ) (k : ι) : ℂ :=
  (if k = i then 1 else 0) + (if k = j then z else 0)

/-- Compress the full d-dimensional quadratic form onto a chosen pair
of basis coordinates before taking its real part. -/
theorem pair_overlap (ρ : ι → ι → ℂ) (i j : ι) (z : ℂ) :
    overlap ρ (pair i j z) =
      (ρ i i + ρ i j * z + conj z * (ρ j i + ρ j j * z)).re := by
  have h (a : ι) : ∑ k, ρ a k * pair i j z k = ρ a i + ρ a j * z := by
    simp [pair, mul_add, Finset.sum_add_distrib, mul_ite]
  unfold overlap
  simp_rw [h]
  have hc (k : ι) : conj (pair i j z k) =
      (if k = i then 1 else 0) + (if k = j then conj z else 0) := by
    by_cases hk : k = j <;> simp [pair, hk]
  simp_rw [hc, add_mul, ite_mul]
  rw [Finset.sum_add_distrib]
  simp

/-- A diagonal-polarization probe reads the real coherence above the
two diagonal populations. -/
theorem diagonal_probe (ρ : ι → ι → ℂ) (i j : ι) (h : ρ j i = conj (ρ i j)) :
    overlap ρ (pair i j 1) / 2 =
      ((ρ i i).re + (ρ j j).re) / 2 + (ρ i j).re := by
  rw [pair_overlap, h]
  simp
  ring

/-- Choosing the circular phase −i makes the excess over the diagonal
average equal to the imaginary coherence. -/
theorem circular_probe (ρ : ι → ι → ℂ) (i j : ι) (h : ρ j i = conj (ρ i j)) :
    overlap ρ (pair i j (-Complex.I)) / 2 =
      ((ρ i i).re + (ρ j j).re) / 2 + (ρ i j).im := by
  rw [pair_overlap, h]
  simp
  ring

/-- Reconstruct a complex entry from two basis dips and two phase probes.
The scalar total is the sum of all basis dips. -/
def decode (total pi pj pd pr : ℝ) : ℂ :=
  ⟨(pd - (pi + pj) / 2) / total, (pr - (pi + pj) / 2) / total⟩

/-- With common nonzero contrast and unit trace, the measured depths for
the H,V,D,R probes recover the entire selected off-diagonal entry.
The four backgrounds may differ between probes. -/
theorem recover_entry {s : Setup} (hs : gain s ≠ 0) (ρ : ι → ι → ℂ)
    (ht : ∑ i, (ρ i i).re = 1) (i j : ι) (h : ρ j i = conj (ρ i j))
    (bg : ι → ℝ) (d r : ℝ) :
    decode (∑ k, dip s (ρ k k).re (bg k))
      (dip s (ρ i i).re (bg i)) (dip s (ρ j j).re (bg j))
      (dip s (overlap ρ (pair i j 1) / 2) d)
      (dip s (overlap ρ (pair i j (-Complex.I)) / 2) r) = ρ i j := by
  rw [diagonal_sum s ρ ht, diagonal_probe ρ i j h, circular_probe ρ i j h]
  simp only [depth, decode]
  apply Complex.ext <;> dsimp <;> field_simp <;> ring

end
end QatlibQuantumMeasurement.Papers.HOMQudit22
