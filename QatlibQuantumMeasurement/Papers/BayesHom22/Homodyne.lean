module

public import QatlibQuantumMeasurement.Papers.PhotonEffQST13.PhotonDetectionEff
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Fixed arXiv:2202.03499v1, p. 3. We use the existing photon-counting
kernel, lift it to off-diagonal Fock amplitudes, and evaluate the finite
quadrature Born form in the paper's physicists' Hermite convention. -/

@[expose] public noncomputable section

namespace QatlibQuantumMeasurement.Papers.BayesHom22

open QatlibQuantumMeasurement.Papers.PhotonEffQST13
open scoped ComplexConjugate Real
open Finset

/-- Fock coefficients indexed by photon numbers. Only indices through the
chosen cutoff N are read. -/
abbrev State := ℕ → ℕ → ℂ

/-- Generalized Bernoulli amplitude for m transmitted and k lost photons. -/
def amplitude (η : ℝ) (m k : ℕ) : ℝ := Real.sqrt (binKernel m (m + k) η)

/-- Loss map in Eq. (3), summing only over indices inside both cutoffs. -/
def lossy (N : ℕ) (η : ℝ) (ρ : State) (m n : ℕ) : ℂ :=
  ∑ k ∈ range (min (N - m) (N - n) + 1),
    (amplitude η m k : ℂ) * amplitude η n k * ρ (m + k) (n + k)

/-- Physicists' Hermite polynomial evaluated at the observed quadrature. -/
def hermite (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 2 * x
  | n + 2 => 2 * x * hermite x (n + 1) - 2 * (n + 1 : ℕ) * hermite x n

/-- Single-mode quadrature amplitude in units with vacuum variance one half. -/
def wave (x θ : ℝ) (n : ℕ) : ℂ :=
  (hermite x n : ℂ) / Real.sqrt (Real.sqrt π * n.factorial * 2 ^ n) *
    Complex.exp (-(x : ℂ) ^ 2 / 2 + Complex.I * n * θ)

/-- Homodyne Born form in the finite Fock basis, after applying loss. -/
def density (N : ℕ) (η : ℝ) (ρ : State) (x θ : ℝ) : ℂ :=
  ∑ m ∈ range (N + 1), ∑ n ∈ range (N + 1),
    lossy N η ρ m n * (conj (wave x θ m) * wave x θ n)

variable (N : ℕ) (η : ℝ) (ρ : State)

/-- A diagonal term of the lossy matrix is exactly the binomial mixture
of all photon numbers above the observed one. -/
theorem diagonal_mix (h₀ : 0 ≤ η) (h₁ : η ≤ 1) {m : ℕ} (hm : m ≤ N) :
    lossy N η ρ m m = ∑ j ∈ range (N + 1), (binKernel m j η : ℂ) * ρ j j := by
  let f := fun j => (binKernel m j η : ℂ) * ρ j j
  have hz : ∑ j ∈ range m, f j = 0 := by
    refine sum_eq_zero fun j hj => ?_
    simp [f, binKernel_eq_zero_of_lt (mem_range.mp hj) η]
  have hs := sum_range_add f m (N - m + 1)
  rw [show m + (N - m + 1) = N + 1 by omega, hz, zero_add] at hs
  rw [lossy, min_self, hs]
  refine sum_congr rfl fun k _ => ?_
  rw [← Complex.ofReal_mul, ← pow_two, amplitude,
    Real.sq_sqrt (binKernel_nonneg h₀ h₁)]

/-- At any finite cutoff, the generalized Bernoulli transformation
preserves trace, including at both endpoint efficiencies. -/
theorem trace_preserved (h₀ : 0 ≤ η) (h₁ : η ≤ 1) :
    ∑ m ∈ range (N + 1), lossy N η ρ m m = ∑ j ∈ range (N + 1), ρ j j := by
  have h (m : ℕ) (hm : m ∈ range (N + 1)) :=
    diagonal_mix N η ρ h₀ h₁ (Nat.le_of_lt_succ (mem_range.mp hm))
  rw [sum_congr rfl h, sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [← sum_mul, ← Complex.ofReal_sum, binKernel_sum_eq_one_of_le
    (Nat.le_of_lt_succ (mem_range.mp hj)), Complex.ofReal_one, one_mul]

/-- Perfect efficiency leaves every Fock coherence unchanged. -/
theorem perfect_efficiency (m n : ℕ) : lossy N 1 ρ m n = ρ m n := by
  unfold lossy
  rw [sum_eq_single 0]
  · simp [amplitude, binKernel]
  · intro k _ hk
    simp [amplitude, binKernel, zero_pow hk]
  · simp

/-- The loss map preserves the Hermitian relation between opposite entries. -/
theorem loss_hermitian (hρ : ∀ i j, conj (ρ i j) = ρ j i) (m n : ℕ) :
    conj (lossy N η ρ m n) = lossy N η ρ n m := by
  unfold lossy
  rw [map_sum, min_comm]
  refine sum_congr rfl fun k _ => ?_
  simp only [map_mul, Complex.conj_ofReal, hρ]
  ring

/-- Multiplying normalized quadrature waves gives the Hermite kernel,
including the n−m phase and combined factorial normalization in Eq. (4). -/
theorem wave_product (x θ : ℝ) (m n : ℕ) :
    conj (wave x θ m) * wave x θ n =
      (hermite x m : ℂ) * hermite x n /
        Real.sqrt (π * m.factorial * n.factorial * 2 ^ (m + n)) *
        Complex.exp (Complex.I * ((n : ℂ) - m) * θ - (x : ℂ) ^ 2) := by
  have hd : Real.sqrt (Real.sqrt π * m.factorial * 2 ^ m) *
      Real.sqrt (Real.sqrt π * n.factorial * 2 ^ n) =
      Real.sqrt (π * m.factorial * n.factorial * 2 ^ (m + n)) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    rw [pow_add]
    calc
      _ = Real.sqrt π ^ 2 * m.factorial * n.factorial * (2 ^ m * 2 ^ n) := by ring
      _ = _ := by rw [Real.sq_sqrt Real.pi_pos.le]
  simp only [wave, map_mul, map_div₀, Complex.conj_ofReal, ← Complex.exp_conj, map_add,
    map_neg, map_pow, map_ofNat, Complex.conj_I, map_natCast]
  rw [mul_mul_mul_comm, div_mul_div_comm, ← Complex.ofReal_mul, ← Complex.ofReal_mul, hd, ← Complex.exp_add]
  congr 2
  ring

/-- The lossy quadrature Born form expands to Eq. (4) for any finite
cutoff, phase and measured quadrature. -/
theorem homodyne_expansion (x θ : ℝ) :
    density N η ρ x θ =
      ∑ m ∈ range (N + 1), ∑ n ∈ range (N + 1),
        lossy N η ρ m n * ((hermite x m : ℂ) * hermite x n /
          Real.sqrt (π * m.factorial * n.factorial * 2 ^ (m + n)) *
          Complex.exp (Complex.I * ((n : ℂ) - m) * θ - (x : ℂ) ^ 2)) := by
  simp only [density, wave_product]

/-- Hermitian input gives a real-valued homodyne signal at every phase. -/
theorem density_real (hρ : ∀ i j, conj (ρ i j) = ρ j i) (x θ : ℝ) :
    conj (density N η ρ x θ) = density N η ρ x θ := by
  simp only [density, map_sum, map_mul, loss_hermitian N η ρ hρ, starRingEnd_self_apply]
  rw [sum_comm]
  refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
  ring

end QatlibQuantumMeasurement.Papers.BayesHom22
