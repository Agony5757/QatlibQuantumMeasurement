module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Five measurement bases determine pure quantum states on any dimension

Algebraic core of arXiv:1411.2789v1 (D. Goyeneche, G. Canas, S. Etcheverry, E. S. Gomez,
G. B. Xavier, G. Lima, A. Delgado).

The file formalises the algebraic and phase-retrieval content of the fixed edition:

* Eq. (2): the generalised Gell-Mann generators `T_{k,m}` and `T~_{k,m}`;
* Eq. (3): the coherence identity `2 c_m * star c_k = Tr (rho * T_{k,m}) + i Tr (rho * T~_{k,m})`;
* Eq. (5): the phase-retrieval system `2 c_k * star c_{k+1} = Lambda_k`;
* Eq. (6): the recursive reconstruction of the amplitudes and the normalisation quadratic
  that fixes `c_0`;
* the degenerate families of the null-measure set `Omega` (vanishing coefficients);
* the purity certification criterion `|rho_{k,l}|^2 = |rho_{k,k}| |rho_{l,l}|`;
* Eq. (1): trace normalisation of the Bloch expansion with traceless generators;
* Eq. (7): the noisy state `rho = (1 - lam) |Psi><Psi| + (lam/d) I` and its trace;
* the visibility relation `V = (4 - 4 lam) / (4 - 3 lam)` used to calibrate `lam`.
-/

namespace QatlibQuantumMeasurement.Papers.FiveBasesPure14

/-! ## Rank-one matrices, generators, and the trace -/

/-- The rank-one matrix `|k><m|`, with entry `1` in row `k` and column `m`. -/
public def ketBra {d : ℕ} (k m : Fin d) : Matrix (Fin d) (Fin d) ℂ :=
  fun i j => if i = k ∧ j = m then 1 else 0

/-- `T_{k,m} = |k><m| + |m><k|`, the symmetric off-diagonal generator of Eq. (2). -/
public def gellMannSym {d : ℕ} (k m : Fin d) : Matrix (Fin d) (Fin d) ℂ :=
  ketBra k m + ketBra m k

/-- `T~_{k,m} = -i |k><m| + i |m><k|`, the antisymmetric off-diagonal generator of Eq. (2). -/
public def gellMannAsym {d : ℕ} (k m : Fin d) : Matrix (Fin d) (Fin d) ℂ :=
  -Complex.I • ketBra k m + Complex.I • ketBra m k

/-- The rank-one state `|Psi><Psi|` with amplitudes `c`, entering Eq. (3). -/
public def pureStateMatrix {d : ℕ} (c : Fin d → ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  fun k m => c k * star (c m)

/-- The trace `Tr` of Eqs. (1) and (3), the sum of the diagonal entries. -/
public def tr {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : ℂ :=
  ∑ i, A i i

/-- Trace linearity, used to evaluate Eq. (1). -/
public theorem tr_add {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    tr (A + B) = tr A + tr B := by
  simp [tr, Finset.sum_add_distrib]

/-- Trace linearity in the scalar, used to evaluate Eq. (1). -/
public theorem tr_smul {d : ℕ} (a : ℂ) (A : Matrix (Fin d) (Fin d) ℂ) :
    tr (a • A) = a * tr A := by
  simp [tr, Finset.mul_sum]

/-- Trace of a finite sum of generators, used to evaluate Eq. (1). -/
public theorem tr_sum {d n : ℕ} (F : Fin n → Matrix (Fin d) (Fin d) ℂ) :
    tr (∑ j, F j) = ∑ j, tr (F j) := by
  simp only [tr, Matrix.sum_apply]
  exact Finset.sum_comm

/-- `Tr I = d`, the normalisation of Eq. (1). -/
public theorem tr_one {d : ℕ} : tr (1 : Matrix (Fin d) (Fin d) ℂ) = (d : ℂ) := by
  simp [tr]

/-! ## Eq. (3): coherence from the two generators -/

/-- The projective-measurement bridge `Tr(|Psi><Psi| |p><q|) = c_q * star c_p`, from which
Eq. (3) is obtained. -/
public theorem pureStateMatrix_mul_ketBra_tr {d : ℕ} (c : Fin d → ℂ) (p q : Fin d) :
    tr (pureStateMatrix c * ketBra p q) = c q * star (c p) := by
  have hinner : ∀ i : Fin d,
      (∑ l, (c i * star (c l)) * (if l = p ∧ i = q then 1 else 0))
        = if i = q then c i * star (c p) else 0 := by
    intro i
    by_cases hiq : i = q
    · rw [hiq]
      rw [Finset.sum_eq_single p]
      · simp
      · intro b _ hb
        simp [hb]
      · intro hp
        exact absurd (Finset.mem_univ p) hp
    · simp [hiq]
  have hsum : (∑ i, ∑ l, (c i * star (c l)) * (if l = p ∧ i = q then 1 else 0))
      = c q * star (c p) := by
    calc (∑ i, ∑ l, (c i * star (c l)) * (if l = p ∧ i = q then 1 else 0))
        = ∑ i, (if i = q then c i * star (c p) else 0) := by
          apply Finset.sum_congr rfl
          intro i _
          exact hinner i
      _ = c q * star (c p) := by
          rw [Finset.sum_eq_single q]
          · simp
          · intro b _ hb
            simp [hb]
          · intro hq
            exact absurd (Finset.mem_univ q) hq
  simp only [tr, Matrix.mul_apply, pureStateMatrix, ketBra]
  exact hsum

/-- Eq. (3), symmetric part: `Tr(|Psi><Psi| T_{k,m}) = c_m * star c_k + c_k * star c_m`. -/
public theorem tr_gellMannSym {d : ℕ} (c : Fin d → ℂ) (k m : Fin d) :
    tr (pureStateMatrix c * gellMannSym k m) = c m * star (c k) + c k * star (c m) := by
  simp only [gellMannSym, Matrix.mul_add, tr_add, pureStateMatrix_mul_ketBra_tr]

/-- Eq. (3), antisymmetric part:
`Tr(|Psi><Psi| T~_{k,m}) = -i c_m * star c_k + i c_k * star c_m`. -/
public theorem tr_gellMannAsym {d : ℕ} (c : Fin d → ℂ) (k m : Fin d) :
    tr (pureStateMatrix c * gellMannAsym k m)
      = -Complex.I * (c m * star (c k)) + Complex.I * (c k * star (c m)) := by
  simp only [gellMannAsym, Matrix.mul_add, Matrix.mul_smul, tr_add, tr_smul,
    pureStateMatrix_mul_ketBra_tr]

/-- The scalar identity behind Eq. (3): for `i * i = -1` the two generator traces combine to
`(z + w) + i * (-i * z + i * w) = 2 * z`. -/
public theorem gellMann_coherence_combination {R : Type*} [CommRing R] (i z w : R)
    (hi : i * i = -1) : (z + w) + i * (-i * z + i * w) = 2 * z := by
  have h : i * (-i * z + i * w) = -(i * i) * z + (i * i) * w := by ring
  rw [h, hi]
  ring

/-- Eq. (3) of the fixed edition: for the pure state `|Psi> = sum_k c_k |k>`,
`2 c_m * star c_k = Tr(|Psi><Psi| T_{k,m}) + i Tr(|Psi><Psi| T~_{k,m})`. -/
public theorem eq3_coherence {d : ℕ} (c : Fin d → ℂ) (k m : Fin d) :
    2 * (c m * star (c k))
      = tr (pureStateMatrix c * gellMannSym k m)
        + Complex.I * tr (pureStateMatrix c * gellMannAsym k m) := by
  rw [tr_gellMannSym, tr_gellMannAsym]
  exact (gellMann_coherence_combination Complex.I (c m * star (c k))
    (c k * star (c m)) Complex.I_mul_I).symm

/-! ## Eq. (5): phase retrieval -/

/-- Eq. (5) fixes the product of the moduli: `2 c * star d = Lambda` implies
`Lambda * star Lambda = 4 (c * star c) (d * star d)`. -/
public theorem eq5_modulus {c d lam : ℂ} (h : 2 * c * star d = lam) :
    lam * star lam = 4 * (c * star c) * (d * star d) := by
  have h2 : star (2 : ℂ) = 2 := by simp
  have hs : star lam = 2 * star c * d := by
    rw [← h]
    simp only [star_mul, star_star, h2]
    ring
  rw [hs, ← h]
  ring

/-- Eq. (5) is recursively solvable: if `2 c * star d = Lambda` and `c` is nonzero, then
`d = star Lambda / (2 * star c)`, the recursion used in Eq. (6). -/
public theorem eq5_amplitude {c d lam : ℂ} (h : 2 * c * star d = lam) (hc : c ≠ 0) :
    d = star lam / (2 * star c) := by
  have h2 : star (2 : ℂ) = 2 := by simp
  have hs : star lam = 2 * star c * d := by
    rw [← h]
    simp only [star_mul, star_star, h2]
    ring
  have hc' : star c ≠ 0 := by
    intro hz
    apply hc
    have := congrArg star hz
    simpa using this
  have hden : (2 : ℂ) * star c ≠ 0 := mul_ne_zero (two_ne_zero : (2 : ℂ) ≠ 0) hc'
  rw [eq_div_iff hden]
  exact (mul_comm d (2 * star c)).trans hs.symm

/-- Eq. (6) is injective on the ladder: two amplitude families satisfying Eq. (5) with the
same `Lambda`'s, nonzero amplitudes and the same `c_0` coincide. -/
public theorem eq5_amplitudes_unique {lam c e : ℕ → ℂ}
    (hc : ∀ k, 2 * c k * star (c (k + 1)) = lam k)
    (he : ∀ k, 2 * e k * star (e (k + 1)) = lam k)
    (hne : ∀ k, c k ≠ 0) (h0 : c 0 = e 0) : ∀ n, c n = e n := by
  intro n
  induction n with
  | zero => exact h0
  | succ k ih =>
      have hck : c (k + 1) = star (lam k) / (2 * star (c k)) := eq5_amplitude (hc k) (hne k)
      have hek : e (k + 1) = star (lam k) / (2 * star (e k)) :=
        eq5_amplitude (he k) (by rw [← ih]; exact hne k)
      rw [hck, hek, ih]

/-! ## Eq. (6): recursive reconstruction -/

/-- Eq. (6): recursion rebuilding the amplitudes from the measured `Lambda_k`, starting
from `c_0`; each step inverts Eq. (5) as `c_{k+1} = star Lambda_k / (2 * star c_k)`. -/
public noncomputable def reconstructedAmplitude (lam : ℕ → ℂ) (c0 : ℂ) : ℕ → ℂ
  | 0 => c0
  | Nat.succ k => star (lam k) / (2 * star (reconstructedAmplitude lam c0 k))

/-- The base case of the recursion of Eq. (6). -/
public theorem reconstructedAmplitude_zero (lam : ℕ → ℂ) (c0 : ℂ) :
    reconstructedAmplitude lam c0 0 = c0 := rfl

/-- The recursion step of Eq. (6). -/
public theorem reconstructedAmplitude_succ (lam : ℕ → ℂ) (c0 : ℂ) (k : ℕ) :
    reconstructedAmplitude lam c0 (k + 1) =
      star (lam k) / (2 * star (reconstructedAmplitude lam c0 k)) := rfl

/-- The recursion step inverts Eq. (5): `c_{k+1} = star Lambda_k / (2 * star c_k)`
satisfies `2 c_k * star c_{k+1} = Lambda_k`. -/
public theorem step_spec (lam z : ℂ) (hz : z ≠ 0) :
    2 * z * star (star lam / (2 * star z)) = lam := by
  have h2 : star (2 : ℂ) = 2 := by simp
  have hden : star (2 * star z) = 2 * z := by
    calc star (2 * star z) = star (star z) * star (2 : ℂ) := by rw [star_mul]
      _ = z * 2 := by rw [star_star, h2]
      _ = 2 * z := by ring
  have hstar : star (star lam / (2 * star z)) = lam / (2 * z) := by
    rw [star_div₀, star_star, hden]
  rw [hstar]
  have h2z : (2 : ℂ) * z ≠ 0 := mul_ne_zero (two_ne_zero : (2 : ℂ) ≠ 0) hz
  field_simp [h2z]

/-- Eq. (6) reproduces Eq. (5): the amplitudes rebuilt by the recursion satisfy
`2 c_k * star c_{k+1} = Lambda_k` at every step. -/
public theorem reconstructedAmplitude_spec (lam : ℕ → ℂ) (c0 : ℂ)
    (hne : ∀ k, reconstructedAmplitude lam c0 k ≠ 0) (k : ℕ) :
    2 * reconstructedAmplitude lam c0 k
        * star (reconstructedAmplitude lam c0 (k + 1)) = lam k := by
  rw [reconstructedAmplitude_succ]
  exact step_spec (lam k) (reconstructedAmplitude lam c0 k) (hne k)

/-- The normalisation condition fixes `c_0` of Eq. (6): for `d = 2`, Eq. (5) at `k = 0`
together with `c_0 * star c_0 + c_1 * star c_1 = 1` gives the quadratic
`4 (c_0 star c_0)^2 - 4 (c_0 star c_0) + Lambda_0 star Lambda_0 = 0`. -/
public theorem normalization_determines_c0 (c0 c1 lam0 : ℂ)
    (hnorm : c0 * star c0 + c1 * star c1 = 1)
    (h5 : 2 * c0 * star c1 = lam0) :
    4 * (c0 * star c0) * (c0 * star c0) - 4 * (c0 * star c0) + lam0 * star lam0 = 0 := by
  have hmod : lam0 * star lam0 = 4 * (c0 * star c0) * (c1 * star c1) := eq5_modulus h5
  have hcc : c1 * star c1 = 1 - c0 * star c0 := by
    rw [← hnorm]
    ring
  rw [hmod, hcc]
  ring

/-! ## Degenerate families of the set `Omega` -/

/-- A single vanishing amplitude is replaced by the normalisation condition: in `d = 2`,
`c_0 = 0` and `c_0 star c_0 + c_1 star c_1 = 1` force `c_1 star c_1 = 1`, so the state is
still determined up to a phase. -/
public theorem single_zero_normalization (c0 c1 : ℂ) (h0 : c0 = 0)
    (hn : c0 * star c0 + c1 * star c1 = 1) : c1 * star c1 = 1 := by
  rw [h0] at hn
  simpa using hn

/-- Two consecutive vanishing amplitudes force the corresponding `Lambda` to vanish: the
equation at that link carries no information (discussion after Eq. (6)). -/
public theorem consecutive_zeros_lambda_zero (c d lam : ℂ) (h : 2 * c * star d = lam)
    (hc : c = 0) (hd : d = 0) : lam = 0 := by
  rw [← h, hc, hd]
  simp

/-- Two non-consecutive vanishing amplitudes make the two adjacent equations vacuous: the
coefficient between them is a free parameter and the four bases do not single out the state
(the null-measure set `Omega` of the discussion after Eq. (6)). -/
public theorem nonconsecutive_zeros_free (cl cl1 cl2 : ℂ) (hl : cl = 0) (hl2 : cl2 = 0) :
    2 * cl * star cl1 = 0 ∧ 2 * cl1 * star cl2 = 0 := by
  rw [hl, hl2]
  simp

/-! ## Purity certification -/

/-- Purity certification of the paragraph preceding Eq. (7): a rank-one state
`rho = |Psi><Psi|` satisfies `|rho_{k,l}|^2 = |rho_{k,k}| |rho_{l,l}|`, i.e.
`rho_{k,l} * star rho_{k,l} = rho_{k,k} * rho_{l,l}` for all `k, l`. -/
public theorem purity_criterion {d : ℕ} (c : Fin d → ℂ) (k l : Fin d) :
    pureStateMatrix c k l * star (pureStateMatrix c k l)
      = pureStateMatrix c k k * pureStateMatrix c l l := by
  simp only [pureStateMatrix, star_mul, star_star]
  ring

/-- `Tr|Psi><Psi| = sum_k c_k * star c_k`. -/
public theorem pureStateMatrix_tr {d : ℕ} (c : Fin d → ℂ) :
    tr (pureStateMatrix c) = ∑ k, c k * star (c k) := by
  simp [tr, pureStateMatrix]

/-- A normalised pure state has unit trace. -/
public theorem pureStateMatrix_tr_one {d : ℕ} (c : Fin d → ℂ)
    (h : ∑ k, c k * star (c k) = 1) : tr (pureStateMatrix c) = 1 := by
  rw [pureStateMatrix_tr, h]

/-- The reconstruction of Eq. (6) is defined up to a global phase: multiplying every
amplitude by a unit complex number leaves `|Psi><Psi|` unchanged, so the fidelity
`|sum_k star c_k * c'_k|` of the paper is phase invariant. -/
public theorem pureStateMatrix_phase_invariant {d : ℕ} (c : Fin d → ℂ) (u : ℂ)
    (hu : u * star u = 1) :
    pureStateMatrix (fun k => u * c k) = pureStateMatrix c := by
  funext k m
  simp only [pureStateMatrix, star_mul]
  calc (u * c k) * (star (c m) * star u) = (u * star u) * (c k * star (c m)) := by ring
    _ = c k * star (c m) := by rw [hu, one_mul]

/-! ## Eq. (1): trace normalisation of the Bloch expansion -/

/-- Eq. (1): the Bloch expansion `rho = (1/d) I + sqrt((d-1)/2d) sum_j r_j T_j` has unit
trace whenever every generator `T_j` is traceless. -/
public theorem bloch_expansion_tr {n d : ℕ} (hd : 0 < d)
    (T : Fin n → Matrix (Fin d) (Fin d) ℂ) (hT : ∀ j, tr (T j) = 0)
    (r : Fin n → ℂ) (kappa : ℂ) :
    tr ((1 / (d : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ) + kappa • ∑ j, r j • T j) = 1 := by
  have hd' : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hd)
  have hzero : tr (∑ j, r j • T j) = 0 := by
    rw [tr_sum]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    rw [tr_smul, hT j, mul_zero]
  simp only [tr_add, tr_smul, hzero, mul_zero, add_zero, tr_one]
  rw [one_div, inv_mul_cancel₀ hd']

/-! ## Eq. (7): the noisy state -/

/-- Eq. (7): the noisy state `rho = (1 - lam) |Psi><Psi| + (lam/d) I` produced by the
experimental setup. -/
public noncomputable def noisyState {d : ℕ} (lam : ℝ) (c : Fin d → ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  (1 - (lam : ℂ)) • pureStateMatrix c + ((lam : ℂ) / (d : ℂ)) • 1

/-- The noisy state of Eq. (7) is normalised: `Tr rho = 1`. -/
public theorem noisyState_tr {d : ℕ} (hd : 0 < d) (lam : ℝ) (c : Fin d → ℂ)
    (h : tr (pureStateMatrix c) = 1) : tr (noisyState lam c) = 1 := by
  have hd' : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hd)
  simp only [noisyState, tr_add, tr_smul, h, tr_one, mul_one, div_eq_mul_inv, mul_assoc,
    inv_mul_cancel₀ hd']
  ring

/-! ## Eq. (5): the measured combination `Lambda_k` -/

/-- The measured combination `Lambda_k` of Eq. (5): with `p_{k,+}` (`p~_{k,+}`) the
probability of projecting onto the `+1` eigenvector of `T_{k,k+1}` (`T~_{k,k+1}`),
`Lambda_k = sqrt((d-1)/(2d)) [(p_{k,+} - p_{k,-}) + i (p~_{k,+} - p~_{k,-})]`. -/
public noncomputable def Lambda (d : ℕ) (pp pm ptp ptm : ℝ) : ℂ :=
  (Real.sqrt (((d : ℝ) - 1) / (2 * (d : ℝ))) : ℂ) *
    (((pp - pm : ℝ) : ℂ) + ((ptp - ptm : ℝ) : ℂ) * Complex.I)

/-- Eq. (5) is odd under exchanging the `+1` and `-1` outcome probabilities:
`Lambda_k(p_+ <-> p_-) = - Lambda_k`. -/
public theorem lambda_exchange_symmetry (d : ℕ) (pp pm ptp ptm : ℝ) :
    Lambda d pm pp ptm ptp = -Lambda d pp pm ptp ptm := by
  unfold Lambda
  simp only [Complex.ofReal_sub]
  ring

/-! ## Visibility calibration -/

/-- The visibility relation used to extract `lam` from the measured visibility,
`V = (4 - 4 lam) / (4 - 3 lam)`, in cross-multiplied form. -/
public theorem visibility_relation (lam V : ℝ) (hV : V = (4 - 4 * lam) / (4 - 3 * lam))
    (hlam : 4 - 3 * lam ≠ 0) : V * (4 - 3 * lam) = 4 - 4 * lam := by
  rw [hV]
  exact div_mul_cancel₀ _ hlam

/-- The visibility relation solved for the mixing parameter:
`lam = (4 - 4 V) / (4 - 3 V)`, as used to obtain `lam = 0.037 +- 0.033` from
`V = 0.99 +- 0.009`. -/
public theorem visibility_solve (lam V : ℝ) (hV : V = (4 - 4 * lam) / (4 - 3 * lam))
    (hlam : 4 - 3 * lam ≠ 0) (hVd : 4 - 3 * V ≠ 0) :
    lam = (4 - 4 * V) / (4 - 3 * V) := by
  have h1 : V * (4 - 3 * lam) = 4 - 4 * lam := visibility_relation lam V hV hlam
  rw [eq_div_iff hVd]
  linarith

end QatlibQuantumMeasurement.Papers.FiveBasesPure14

end
