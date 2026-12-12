module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The full-ring Gram blocks for excitation-counting tomography

Fock number cutoff, the number-basis sensing columns, and the full-ring
pinching calculation in arXiv:1606.07554v1, main text and Appendix D.
-/

namespace QatlibQuantumMeasurement.Papers.ExcRing16

open scoped BigOperators

/-- The finite generalized Laguerre sum for the paper’s indices `(m,n-m)`. -/
public noncomputable def laguerre (m n : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), (Nat.choose n (m - j) : ℝ) * (-x) ^ j / j.factorial

/-- The radial part of the displaced number-counting column for
`|m₁⟩⟨m₂|` at outcome `n`. The displacement radius is positive in use. -/
public noncomputable def radial (r : ℝ) (n m₁ m₂ : ℕ) : ℝ :=
  r ^ (2 * n) * Real.exp (-r ^ 2) * Real.sqrt ((m₁.factorial : ℝ) * m₂.factorial) /
    ((n.factorial : ℝ) * (-r) ^ m₁ * (-r) ^ m₂) *
      laguerre m₁ n (r ^ 2) * laguerre m₂ n (r ^ 2)

/-- The coherence index of the cutoff Fock matrix unit in the phase convention
of the printed number-basis sensing coefficients. -/
public def frequency {c : ℕ} (a : Fin (c + 1) × Fin (c + 1)) : ℤ :=
  (a.2.val : ℤ) - a.1.val

/-- One column entry of the excitation-counting sensing map, at one phase
of the full ring with rotation generator `ζ`. -/
public noncomputable def column {c : ℕ} (r : ℝ) (n : ℕ) (ζ : ℂ)
    (a : Fin (c + 1) × Fin (c + 1)) (j : ℕ) : ℂ :=
  (radial r n a.1 a.2 : ℂ) * (ζ ^ frequency a) ^ j

private theorem unit_star {ζ : ℂ} {N : ℕ} (hζ : IsPrimitiveRoot ζ N) (hN : 0 < N) :
    star ζ = ζ⁻¹ := by
  have hζ₀ := hζ.ne_zero hN.ne'
  apply mul_left_cancel₀ hζ₀
  rw [mul_inv_cancel₀ hζ₀, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    hζ.norm'_eq_one hN.ne']
  norm_num

/-- Every nonzero coherence separation smaller than the ring size
has zero full-ring phase sum. -/
public theorem phase_sum_zero {ζ : ℂ} {N : ℕ} (hζ : IsPrimitiveRoot ζ N)
    {q : ℤ} (hq : q ≠ 0) (hsmall : q.natAbs < N) :
    (∑ j ∈ Finset.range N, (ζ ^ q) ^ j) = 0 := by
  have hnontrivial : ζ ^ q ≠ 1 := by
    intro eq
    exact hq (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ((hζ.zpow_eq_one_iff_dvd q).mp eq)
      (by simpa using hsmall))
  have hroot : (ζ ^ q) ^ N = 1 := by
    rw [← zpow_natCast (ζ ^ q) N, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
      hζ.pow_eq_one, one_zpow]
  apply mul_right_cancel₀ (sub_ne_zero.mpr hnontrivial)
  rw [geom_sum_mul, hroot, sub_self, zero_mul]

/-- The source's Gram contribution at one resolved number outcome. -/
public noncomputable def gramContribution {c : ℕ} (r : ℝ) (n : ℕ) (ζ : ℂ)
    (a b : Fin (c + 1) × Fin (c + 1)) : ℂ :=
  ∑ j ∈ Finset.range (2 * c + 1), star (column r n ζ a j) * column r n ζ b j

/-- The source's full ring kills every different-coherence Gram entry.
A diagonal block retains the radial overlap times the number of phases. -/
public theorem ring_gram {c : ℕ} (r : ℝ) (n : ℕ) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (2 * c + 1)) (a b : Fin (c + 1) × Fin (c + 1)) :
    gramContribution r n ζ a b =
      if frequency a = frequency b then
        ((2 * c + 1 : ℕ) : ℂ) * (radial r n a.1 a.2 : ℂ) * (radial r n b.1 b.2 : ℂ)
      else 0 := by
  have hN : 0 < 2 * c + 1 := by omega
  have hζ₀ := hζ.ne_zero hN.ne'
  have hstar := unit_star hζ hN
  have term (j : ℕ) :
      star (column r n ζ a j) * column r n ζ b j =
        (radial r n a.1 a.2 : ℂ) * (radial r n b.1 b.2 : ℂ) *
          (ζ ^ (frequency b - frequency a)) ^ j := by
    have hreal (x : ℝ) : star (x : ℂ) = x := Complex.conj_ofReal x
    simp only [column, star_mul, star_pow, star_zpow₀, hstar, inv_zpow', hreal]
    calc
      _ = (radial r n a.1 a.2 : ℂ) * (radial r n b.1 b.2 : ℂ) *
            ((ζ ^ (-frequency a)) ^ j * (ζ ^ frequency b) ^ j) := by ring
      _ = _ := by rw [← mul_pow, ← zpow_add₀ hζ₀, neg_add_eq_sub]
  unfold gramContribution
  simp_rw [term]
  rw [← Finset.mul_sum]
  split_ifs with h
  · simp [h, Finset.sum_const, nsmul_eq_mul]
    ring
  · rw [phase_sum_zero hζ (sub_ne_zero.mpr (fun eq => h eq.symm)), mul_zero]
    have a₁ := a.1.isLt
    have a₂ := a.2.isLt
    have b₁ := b.1.isLt
    have b₂ := b.2.isLt
    unfold frequency
    omega

/-- Summing over the detector's resolved number outcomes preserves the
full-ring block decomposition of the actual sensing Gram matrix. -/
public theorem resolved_ring_blocks {c : ℕ} (r : ℝ) (countCutoff : ℕ) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (2 * c + 1)) (a b : Fin (c + 1) × Fin (c + 1))
    (h : frequency a ≠ frequency b) :
    (∑ n ∈ Finset.range (countCutoff + 1), gramContribution r n ζ a b) = 0 := by
  simp [ring_gram r _ hζ a b, h]

end QatlibQuantumMeasurement.Papers.ExcRing16
