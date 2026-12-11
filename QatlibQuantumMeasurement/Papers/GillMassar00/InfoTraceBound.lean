module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Gill–Massar, *State estimation for large ensembles* (quant-ph/9902063v1)

Finite-dimensional core of Theorem I, Eq. (26), pp. 6–7, in the normal form used in the
proof in Section V B, pp. 8–9.

* The state at the reference point is `ρ(θ₀) = |1⟩⟨1|` (Eq. (34), p. 9); the Hilbert space
  is `ℂ^(m+1)`, so index `0` is the reference vector `|1⟩` and the paper's dimension `d` is
  `m + 1`.
* The `2(d-1) = 2m` tangent operators are `ρ_{,k+} = |1⟩⟨k| + |k⟩⟨1|` and
  `ρ_{,k-} = i|1⟩⟨k| - i|k⟩⟨1|` for `k = 2,…,d` (Eq. (35), p. 9); they are encoded by
  `Fin.succ j` with `j : Fin m`.
* The s.l.d. information matrix is `F = 4·1` in this frame (Eq. (36), p. 9), hence
  `(F⁻¹)_{k±,k±} = 1/4`.
* The measurement is a finite rank-one POVM `E_ξ = |ψ_ξ⟩⟨ψ_ξ|` with
  `|ψ_ξ⟩ = Σ_k a_{ξk}|k⟩` (Eq. (37), p. 9), encoded by the amplitude map `amp`.

The trace functional `tr F⁻¹ I(E_ξ, θ)` of Eq. (38), p. 9, is evaluated exactly: each `±`
pair of tangent directions contributes `|a_{ξk}|²`, and completeness `Σ_ξ |a_{ξk}|² = 1`
gives `tr F⁻¹ I = d - 1 = m` for `N = 1`, the sharp value of the Gill–Massar inequality
(26).  In the paper the inequality for arbitrary finite POVMs follows from this
computation by refining to rank-one POVMs and using that the Fisher information can only
increase under refinement (footnote 2, p. 8); that refinement step is recorded as an open
gap in the companion JSON index.
-/

namespace QatlibQuantumMeasurement.Papers.GillMassar00

/-! ## Real bilinear forms on `ℂ` and the evaluation of Eq. (38) -/

/-- The squared modulus `|z|² = (re z)² + (im z)²`, kept as an explicit real polynomial so
that the identities behind Eq. (38), p. 9, become polynomial identities over `ℝ`. -/
public def absSq (z : ℂ) : ℝ := z.re ^ 2 + z.im ^ 2

/-- The real part of `conj z * w`, i.e. the Euclidean inner product of `z` and `w`; this is
the quantity appearing in the `+` matrix element of Eq. (35), p. 9. -/
public def reProd (z w : ℂ) : ℝ := z.re * w.re + z.im * w.im

/-- The imaginary part of `conj z * w`, i.e. the symplectic form appearing in the `-`
matrix element of Eq. (35), p. 9. -/
public def imProd (z w : ℂ) : ℝ := z.re * w.im - z.im * w.re

/-- Eq. (38), p. 9: every summand of `tr F⁻¹ I(E_ξ, θ)` is non-negative because
`|z|² = (re z)² + (im z)² ≥ 0`. -/
public theorem absSq_nonneg (z : ℂ) : 0 ≤ absSq z := by
  unfold absSq
  nlinarith [sq_nonneg z.re, sq_nonneg z.im]

/-- Eq. (38), p. 9 (algebraic evaluation): Lagrange's two-square identity
`(ac+be)² + (ae-bc)² = (a²+b²)(c²+e²)`, which evaluates the braces of Eq. (38). -/
public theorem lagrange_identity (a b c e : ℝ) :
    (a * c + b * e) ^ 2 + (a * e - b * c) ^ 2 = (a ^ 2 + b ^ 2) * (c ^ 2 + e ^ 2) := by
  ring

/-- Footnote 2, p. 8 (Cauchy–Schwarz step): the two-dimensional Cauchy–Schwarz inequality
`(ac+be)² ≤ (a²+b²)(c²+e²)`, a consequence of Lagrange's identity; this is the inequality
behind the monotonicity of the Fisher information under refinement. -/
public theorem cauchy_schwarz_two (a b c e : ℝ) :
    (a * c + b * e) ^ 2 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + e ^ 2) := by
  rw [← lagrange_identity a b c e]
  nlinarith [sq_nonneg (a * e - b * c)]

/-- Eq. (36), p. 9: in the tangent frame of Eq. (35) the s.l.d. information matrix is
`F = 4·1`, so the inverse weight multiplying each squared matrix element in Eq. (38) is
`1/4`; concretely `(1/4)(2x)² = x²` for every real `x`. -/
public theorem sld_weight_simplification (x : ℝ) : (1 / 4) * (2 * x) ^ 2 = x ^ 2 := by
  ring

/-- Eq. (38), p. 9: for amplitudes `u = a_{ξ1}`, `v = a_{ξk}` the two bracket terms add up
to `|a_{ξ1}|²·|a_{ξk}|²`, i.e. `(Re(conj u * v))² + (Im(conj u * v))² = |u|²|v|²`. -/
public theorem fisher_numerator (u v : ℂ) :
    reProd u v ^ 2 + imProd u v ^ 2 = absSq u * absSq v := by
  unfold reProd imProd absSq
  exact lagrange_identity u.re u.im v.re v.im

/-- Eq. (38) with Eq. (36), p. 9: inserting the inverse s.l.d. weights
`(F⁻¹)_{k±,k±} = 1/4` gives `(1/4)(X² + Y²) = |a_{ξ1}|²·|a_{ξk}|²`, where
`X = a*_{ξ1}a_{ξk} + a*_{ξk}a_{ξ1}` and `Y = i a*_{ξ1}a_{ξk} - i a*_{ξk}a_{ξ1}` are the
`±` matrix elements of the tangent operators (35). -/
public theorem fisher_numerator_quarter (u v : ℂ) :
    (1 / 4) * ((2 * reProd u v) ^ 2 + (2 * imProd u v) ^ 2) = absSq u * absSq v := by
  have h := fisher_numerator u v
  have h2 : (1 / 4 : ℝ) * ((2 * reProd u v) ^ 2 + (2 * imProd u v) ^ 2)
      = reProd u v ^ 2 + imProd u v ^ 2 := by
    ring
  rw [h2, h]

/-- Eq. (38), p. 9: dividing the `±` contribution of one outcome by
`p(ξ|θ) = |a_{ξ1}|² ≠ 0` leaves exactly `|a_{ξk}|²`. -/
public theorem fisher_contribution (u v : ℂ) (hu : absSq u ≠ 0) :
    (1 / 4) * ((2 * reProd u v) ^ 2 + (2 * imProd u v) ^ 2) / absSq u = absSq v := by
  rw [fisher_numerator_quarter u v]
  field_simp

/-! ## Finite rank-one POVMs in the normal form of Section V B -/

/-- The amplitudes of a finite rank-one POVM `E_ξ = |ψ_ξ⟩⟨ψ_ξ|` with
`|ψ_ξ⟩ = Σ_k a_{ξk}|k⟩` (Eq. (37), p. 9), in the basis of Eq. (34) in which
`ρ(θ₀) = |1⟩⟨1|`: the Hilbert space is `ℂ^(m+1)`, `amp ξ 0 = a_{ξ1}`, and
`amp ξ (j+1) = a_{ξ,j+2}` for `j : Fin m`. -/
public structure AmplitudeData (m n : ℕ) where
  /-- The coefficients `a_{ξk}` of Eq. (37). -/
  amp : Fin n → Fin (m + 1) → ℂ

/-- Eq. (16), p. 5, for `ρ = |1⟩⟨1|` and a rank-one element: the outcome probability is
`p(ξ|θ) = tr ρ E_ξ = |a_{ξ1}|²`. -/
public def outcomeProbability {m n : ℕ} (A : AmplitudeData m n) (ξ : Fin n) : ℝ :=
  absSq (A.amp ξ 0)

/-- Completeness `Σ_ξ E_ξ = I` (p. 9) in the component form
`Σ_ξ conj(a_{ξk'}) a_{ξk} = δ_{k'k}`; the formalization uses its diagonal part
`Σ_ξ |a_{ξk}|² = 1` for every `k`, which is what enters Eq. (38). -/
public def IsComplete {m n : ℕ} (A : AmplitudeData m n) : Prop :=
  ∀ k : Fin (m + 1), (∑ ξ : Fin n, absSq (A.amp ξ k)) = 1

/-- The hypothesis `p(ξ|θ) = |a_{ξ1}|² ≠ 0` for every outcome, needed for the Fisher
information (19) and hence for Eq. (38) to be defined. -/
public def HasPositiveProbability {m n : ℕ} (A : AmplitudeData m n) : Prop :=
  ∀ ξ : Fin n, outcomeProbability A ξ ≠ 0

/-- Sub-normalization `Σ_ξ |a_{ξk}|² ≤ 1`, satisfied by the rank-one pieces of a family
dominated by `I` (a coarsening of a POVM, as in footnote 2, p. 8). -/
public def IsSubNormalized {m n : ℕ} (A : AmplitudeData m n) : Prop :=
  ∀ k : Fin (m + 1), (∑ ξ : Fin n, absSq (A.amp ξ k)) ≤ 1

/-- The `+` contribution `(1/4)(∂_{k+} p)²/p` of outcome `ξ` and tangent direction
`ρ_{,k+} = |1⟩⟨k| + |k⟩⟨1|` of Eq. (35) to `tr F⁻¹ I(E_ξ, θ)` of Eq. (38): the weight
`1/4` is `(F⁻¹)_{k+,k+}` from Eq. (36) and
`∂_{k+} p = a*_{ξ1}a_{ξk} + a*_{ξk}a_{ξ1}`. -/
public noncomputable def fisherPlus {m n : ℕ} (A : AmplitudeData m n) (ξ : Fin n) (j : Fin m) : ℝ :=
  reProd (A.amp ξ 0) (A.amp ξ (Fin.succ j)) ^ 2 / outcomeProbability A ξ

/-- The `-` contribution `(1/4)(∂_{k-} p)²/p` of outcome `ξ` and tangent direction
`ρ_{,k-} = i|1⟩⟨k| - i|k⟩⟨1|` of Eq. (35), with
`∂_{k-} p = i a*_{ξ1}a_{ξk} - i a*_{ξk}a_{ξ1}`. -/
public noncomputable def fisherMinus {m n : ℕ} (A : AmplitudeData m n) (ξ : Fin n) (j : Fin m) : ℝ :=
  imProd (A.amp ξ 0) (A.amp ξ (Fin.succ j)) ^ 2 / outcomeProbability A ξ

/-- The left-hand side `tr F⁻¹ I(E_ξ, θ)` of Theorem I, Eq. (26), pp. 6–7, at `N = 1`, in
the normal form of Eq. (38), p. 9. -/
public noncomputable def fisherTrace {m n : ℕ} (A : AmplitudeData m n) : ℝ :=
  ∑ ξ : Fin n, ∑ j : Fin m, (fisherPlus A ξ j + fisherMinus A ξ j)

/-! ## The trace identity and the Gill–Massar bound -/

/-- Eq. (16), p. 5: the outcome probability `p(ξ|θ) = |a_{ξ1}|²` is non-negative. -/
public theorem outcomeProbability_nonneg {m n : ℕ} (A : AmplitudeData m n) (ξ : Fin n) :
    0 ≤ outcomeProbability A ξ := by
  unfold outcomeProbability
  exact absSq_nonneg (A.amp ξ 0)

/-- Eq. (38), p. 9, per outcome: for each `k = j + 2 ≥ 2`, the `±` pair of tangent
directions of Eq. (35) contributes exactly `|a_{ξk}|²` to `tr F⁻¹ I`. -/
public theorem eq38_pair {m n : ℕ} (A : AmplitudeData m n) (ξ : Fin n) (j : Fin m)
    (hp : outcomeProbability A ξ ≠ 0) :
    fisherPlus A ξ j + fisherMinus A ξ j = absSq (A.amp ξ (Fin.succ j)) := by
  have hnum : reProd (A.amp ξ 0) (A.amp ξ (Fin.succ j)) ^ 2
      + imProd (A.amp ξ 0) (A.amp ξ (Fin.succ j)) ^ 2
      = absSq (A.amp ξ 0) * absSq (A.amp ξ (Fin.succ j)) :=
    fisher_numerator (A.amp ξ 0) (A.amp ξ (Fin.succ j))
  have hp' : absSq (A.amp ξ 0) ≠ 0 := hp
  unfold fisherPlus fisherMinus outcomeProbability
  rw [← add_div, hnum]
  field_simp

/-- Eq. (38), p. 9: `tr F⁻¹ I(E_ξ, θ) ≥ 0` at `N = 1`, since it is a finite sum of squares
divided by the positive outcome probabilities; this is the non-negativity of both blocks
used after Eq. (32), p. 8. -/
public theorem fisherTrace_nonneg {m n : ℕ} (A : AmplitudeData m n)
    (hp : HasPositiveProbability A) : 0 ≤ fisherTrace A := by
  have hnonneg : ∀ (ξ : Fin n) (j : Fin m), 0 ≤ fisherPlus A ξ j + fisherMinus A ξ j := by
    intro ξ j
    have h := eq38_pair A ξ j (hp ξ)
    have h2 : 0 ≤ absSq (A.amp ξ (Fin.succ j)) := absSq_nonneg _
    linarith
  unfold fisherTrace
  exact Finset.sum_nonneg (fun ξ _ => Finset.sum_nonneg (fun j _ => hnonneg ξ j))

/-- Theorem I, Eq. (26), pp. 6–7, at `N = 1` in the normal form of Section V B: for a
finite rank-one POVM `E_ξ = |ψ_ξ⟩⟨ψ_ξ|` (Eq. (37)) satisfying completeness
`Σ_ξ |a_{ξk}|² = 1` and positivity of all `p(ξ|θ) = |a_{ξ1}|²`, in the full `2(d-1)`
tangent frame of Eq. (35) with `F = 4·1` (Eq. (36)), the trace functional of Eq. (38) takes
the sharp value `tr F⁻¹ I(E_ξ, θ) = d - 1`, here `d = m + 1`. -/
public theorem eq38_trace {m n : ℕ} (A : AmplitudeData m n) (hc : IsComplete A)
    (hp : HasPositiveProbability A) : fisherTrace A = (m : ℝ) := by
  have hstep : ∀ ξ : Fin n, (∑ j : Fin m, (fisherPlus A ξ j + fisherMinus A ξ j))
      = ∑ j : Fin m, absSq (A.amp ξ (Fin.succ j)) :=
    fun ξ => Finset.sum_congr rfl (fun j _ => eq38_pair A ξ j (hp ξ))
  unfold fisherTrace
  calc (∑ ξ : Fin n, ∑ j : Fin m, (fisherPlus A ξ j + fisherMinus A ξ j))
      = ∑ ξ : Fin n, ∑ j : Fin m, absSq (A.amp ξ (Fin.succ j)) :=
        Finset.sum_congr rfl (fun ξ _ => hstep ξ)
    _ = ∑ j : Fin m, ∑ ξ : Fin n, absSq (A.amp ξ (Fin.succ j)) := Finset.sum_comm
    _ = ∑ j : Fin m, (1 : ℝ) :=
        Finset.sum_congr rfl (fun j _ => hc (Fin.succ j))
    _ = (m : ℝ) := by simp

/-- Theorem I, Eq. (26), pp. 6–7, written in the dimension form `tr F⁻¹ I = d - 1` with
`d = m + 1`, at `N = 1`. -/
public theorem eq26_dimension_form {m n : ℕ} (A : AmplitudeData m n) (hc : IsComplete A)
    (hp : HasPositiveProbability A) : fisherTrace A = ((m + 1 : ℕ) : ℝ) - 1 := by
  have h := eq38_trace A hc hp
  have hcast : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]
    ring
  rw [h, hcast]

/-- Theorem I, Eq. (26), p. 6, for a single qubit (`d = 2`, `m = 1`): with the Bloch-sphere
tangent frame `ρ_{,2+} = σ_x`, `ρ_{,2-} = -σ_y` of Eq. (35) and `F = 4·1` (Eq. (36)), a
rank-one POVM saturates the bound, `tr F⁻¹ I(E_ξ, θ) = 1 = d - 1`. -/
public theorem qubit_eq26 {n : ℕ} (A : AmplitudeData 1 n) (hc : IsComplete A)
    (hp : HasPositiveProbability A) : fisherTrace A = 1 := by
  have h := eq38_trace A hc hp
  simpa using h

/-- Eq. (32), p. 8, in the diagonal normal form: enlarging the parameter set can only
increase `tr F⁻¹ I`, because every added `±` direction contributes a non-negative amount;
hence for any subset `S` of the `d - 1` off-diagonal directions the partial trace is at
most `d - 1`. -/
public theorem eq32_subset_bound {m n : ℕ} (A : AmplitudeData m n) (hc : IsComplete A)
    (hp : HasPositiveProbability A) (S : Finset (Fin m)) :
    (∑ ξ : Fin n, ∑ j ∈ S, (fisherPlus A ξ j + fisherMinus A ξ j)) ≤ (m : ℝ) := by
  have hnonneg : ∀ (ξ : Fin n) (j : Fin m), 0 ≤ fisherPlus A ξ j + fisherMinus A ξ j := by
    intro ξ j
    have h := eq38_pair A ξ j (hp ξ)
    have h2 : 0 ≤ absSq (A.amp ξ (Fin.succ j)) := absSq_nonneg _
    linarith
  have hmono : (∑ ξ : Fin n, ∑ j ∈ S, (fisherPlus A ξ j + fisherMinus A ξ j))
      ≤ ∑ ξ : Fin n, ∑ j : Fin m, (fisherPlus A ξ j + fisherMinus A ξ j) := by
    refine Finset.sum_le_sum (fun ξ _ => ?_)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (fun j _ _ => hnonneg ξ j)
  have hfull : (∑ ξ : Fin n, ∑ j : Fin m, (fisherPlus A ξ j + fisherMinus A ξ j))
      = (m : ℝ) := eq38_trace A hc hp
  linarith

/-- Theorem I, Eq. (26), pp. 6–7, for a rank-one family that only satisfies the
sub-normalization `Σ_ξ |a_{ξk}|² ≤ 1` (the rank-one pieces of a coarsened POVM, footnote 2,
p. 8): `tr F⁻¹ I(E_ξ, θ) ≤ d - 1`, here `d = m + 1`. -/
public theorem eq26_subnormalized_bound {m n : ℕ} (A : AmplitudeData m n)
    (hc : IsSubNormalized A) (hp : HasPositiveProbability A) :
    fisherTrace A ≤ (m : ℝ) := by
  have hstep : ∀ ξ : Fin n, (∑ j : Fin m, (fisherPlus A ξ j + fisherMinus A ξ j))
      = ∑ j : Fin m, absSq (A.amp ξ (Fin.succ j)) :=
    fun ξ => Finset.sum_congr rfl (fun j _ => eq38_pair A ξ j (hp ξ))
  have hcongr : fisherTrace A = ∑ j : Fin m, ∑ ξ : Fin n, absSq (A.amp ξ (Fin.succ j)) := by
    unfold fisherTrace
    calc (∑ ξ : Fin n, ∑ j : Fin m, (fisherPlus A ξ j + fisherMinus A ξ j))
        = ∑ ξ : Fin n, ∑ j : Fin m, absSq (A.amp ξ (Fin.succ j)) :=
          Finset.sum_congr rfl (fun ξ _ => hstep ξ)
      _ = ∑ j : Fin m, ∑ ξ : Fin n, absSq (A.amp ξ (Fin.succ j)) := Finset.sum_comm
  have hbound : (∑ j : Fin m, ∑ ξ : Fin n, absSq (A.amp ξ (Fin.succ j)))
      ≤ ∑ j : Fin m, (1 : ℝ) :=
    Finset.sum_le_sum (fun j _ => hc (Fin.succ j))
  have hone : (∑ j : Fin m, (1 : ℝ)) = (m : ℝ) := by simp
  linarith

end QatlibQuantumMeasurement.Papers.GillMassar00
