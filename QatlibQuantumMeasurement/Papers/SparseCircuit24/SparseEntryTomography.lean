module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Logic.Relation
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Efficient Circuit-Based Quantum State Tomography via Sparse Entry Optimization

Complete formalization of the analytical results of
*Efficient Circuit-Based Quantum State Tomography via Sparse Entry Optimization* by
Chi-Kwong Li, Kevin Yipu Wu, and Zherui Zhang (arXiv:2407.20298v1, 29 Jul 2024):

* **Sec. 2.1 (Prop. 2.1, pp. 3–4)**: Exact single-qubit Hadamard (`H_k`) and phase-Hadamard
  (`V_k = H_k D_k`) interference recovery of complex amplitude pairs, unitarity of `H_k, V_k`,
  and full `n`-qubit reconstruction up to global phase for states with no zero entries from
  `|ψ⟩, H_0|ψ⟩, …, H_{n-1}|ψ⟩, V_0|ψ⟩, …, V_{n-1}|ψ⟩`.
* **Appendix A.1.3 Confirmed Erratum (`e001`, p. 18)**: Exact corrected amplitude-inference system
  and explicit counterexample (`d = i, k = 1`) showing the printed `k_r` sign flip and the
  `1/2` and `+ → -` misprints in the displayed four-equation system.
* **Sec. 2.1 (Prop. 2.2, p. 4)**: CNOT-chain Hamming-distance reduction (`m - 1` CNOT gates reduce
  any pair at Hamming distance `m ≥ 1` to Hamming distance `1`), exact relative-phase recovery
  isolated from all other nonzero amplitudes using `2(m - 1)` CNOT gates, and impossibility of
  recovering relative phase with single-qubit `H_k, V_k` gates whenever `h(i, j) ≥ 2`.
* **Sec. 2.1 (Prop. 2.3, p. 5)**: Spanning-tree tomography for any `n`-qubit state with `k` nonzero
  entries: `m = k - 1 ≤ k` pairs `(H_{u_e} R_e, V_{u_e} R_e)` uniquely recover `|ψ⟩` up to global
  phase using exactly `2 ∑_{j=1}^n (j - 1) p_j = 2 (weight(T) - (k - 1))` CNOT gates.
* **Sec. 2.2 (Thm. 2.4(a)–(b), pp. 6–7) & Confirmed Erratum (`e002`, p. 6)**:
  (a) Every subset of `{0,1}^n` with `k > 2^n - n` vertices is Hamming-1 connected, yielding a
  spanning tree of weight `k - 1` and CNOT-free tomography;
  (b) For `3 ≤ k ≤ n` with `n = kq + r` (`0 ≤ r < k`), explicit `k`-vertex family (correcting the
  paper's `(q-1)k` typo to `(k-1)q`) whose MST has exact weight `2q(k - 1) + r` (`k - 2` edges of
  weight `2q`, `1` edge of weight `2q + r`), and confirmation of `e002` that Prop. 2.3 uses
  `4(k - 1)q - 2(k - 1) + 2r < 4(k - 1)q` CNOT gates whenever `r < k - 1`.
* **Sec. 2.2 (Prop. 2.5, p. 8)**: Hamming sphere-packing bound `k · ∑_{j=0}^t C(n, j) ≤ 2^n`
  (`t = ⌊(d-1)/2⌋`), MST lower bound `d(k - 1)`, and exact attainment by binary Hamming codes
  `(n, k, d) = (2^r - 1, 2^{n-r}, 3)` (`r ≥ 2`) with exact MST weight `3(k - 1)`.
* **Sec. 4 & Sec. 5 (pp. 10–11)**: Maximally entangled state preparation circuit
  `T_n = C(2n-1, n-1) ⋯ C(n, 0) (H^{⊗n} ⊗ I_N)` producing `|Ψ_n⟩ = 2^{-n/2} ∑_x |x, x⟩`,
  Choi–Jamiołkowski process tomography `(I_N ⊗ W)|Ψ_n⟩`, and pure-state Hilbert–Schmidt vs fidelity
  identity `‖|φ⟩⟨φ| - |ψ⟩⟨ψ|‖_F^2 = 2(1 - |⟨φ|ψ⟩|^2)`.
-/

namespace QatlibQuantumMeasurement.Papers.SparseCircuit24

section

open scoped BigOperators

/-! ## Section 1: Bitstring Operations, Hamming Distance & Single-Qubit / CNOT Gates -/

/-- Flip bit `k` of an `n`-bit string `x : Fin n → Bool`. -/
public def flipBit {n : ℕ} (k : Fin n) (x : Fin n → Bool) : Fin n → Bool :=
  Function.update x k (!x k)

/-- Hamming distance `h(x, y)` between two `n`-bit strings. -/
public def hammingDist {n : ℕ} (x y : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun k : Fin n => x k ≠ y k).card

/-- Single-qubit Hadamard gate `H_k` acting on qubit `k` of an `n`-qubit pure state `ψ`,
with `H = (1/√2) [[1, 1], [1, -1]]` (Sec. 2, p. 3). -/
public noncomputable def applyH {n : ℕ} (k : Fin n) (ψ : (Fin n → Bool) → ℂ)
    (x : Fin n → Bool) : ℂ :=
  if x k = false then
    (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (ψ x + ψ (flipBit k x))
  else
    (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (ψ (flipBit k x) - ψ x)

/-- Single-qubit phase-Hadamard gate `V_k = H_k D_k` acting on qubit `k` of an `n`-qubit state `ψ`,
with `V = (1/√2) [[1, i], [1, -i]]` (Sec. 2, p. 3). -/
public noncomputable def applyV {n : ℕ} (k : Fin n) (ψ : (Fin n → Bool) → ℂ)
    (x : Fin n → Bool) : ℂ :=
  if x k = false then
    (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (ψ x + Complex.I * ψ (flipBit k x))
  else
    (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (ψ (flipBit k x) - Complex.I * ψ x)

/-- Basis permutation induced by a single `CNOT(ctrl → tgt)` gate: `x_tgt ↦ x_tgt ⊕ x_ctrl`. -/
public def cnotStep {n : ℕ} (ctrl tgt : Fin n) (x : Fin n → Bool) : Fin n → Bool :=
  Function.update x tgt (xor (x tgt) (x ctrl))

/-- Basis permutation induced by a list `L` of `(ctrl, tgt)` CNOT gates (applied right-to-left). -/
public def evalCnotChain {n : ℕ} (L : List (Fin n × Fin n)) (x : Fin n → Bool) : Fin n → Bool :=
  L.foldr (fun g y => cnotStep g.1 g.2 y) x

/-- Unitary state action `R_L |ψ⟩` of a CNOT gate chain `L` on an `n`-qubit state `ψ`
(satisfying `(applyCnotChain L ψ) (evalCnotChain L x) = ψ x` when every gate has `ctrl ≠ tgt`). -/
public def applyCnotChain {n : ℕ} (L : List (Fin n × Fin n)) (ψ : (Fin n → Bool) → ℂ)
    (x : Fin n → Bool) : ℂ :=
  ψ (evalCnotChain L.reverse x)

private lemma flipBit_involutive {n : ℕ} (k : Fin n) (x : Fin n → Bool) :
    flipBit k (flipBit k x) = x := by
  funext j
  by_cases hj : j = k
  · subst hj; simp [flipBit]
  · simp [flipBit, hj]

private lemma flipBit_ne {n : ℕ} (k : Fin n) (x : Fin n → Bool) : flipBit k x ≠ x := by
  intro h
  have := congrFun h k
  simp [flipBit] at this

private lemma hammingDist_symm {n : ℕ} (x y : Fin n → Bool) :
    hammingDist x y = hammingDist y x := by
  unfold hammingDist
  congr 1; ext k; simp [ne_comm]

private lemma hammingDist_self {n : ℕ} (x : Fin n → Bool) : hammingDist x x = 0 := by
  simp [hammingDist]

private lemma hammingDist_eq_zero {n : ℕ} {x y : Fin n → Bool} :
    hammingDist x y = 0 ↔ x = y := by
  unfold hammingDist
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h; funext k; by_contra hne; exact h (Finset.mem_univ k) hne
  · intro h k _; simp [h]

private lemma hammingDist_flipBit {n : ℕ} (k : Fin n) (x : Fin n → Bool) :
    hammingDist x (flipBit k x) = 1 := by
  unfold hammingDist
  have hset : (Finset.univ.filter fun j : Fin n => x j ≠ flipBit k x j) = {k} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    by_cases hj : j = k
    · subst hj; simp [flipBit]
    · simp [flipBit, hj]
  rw [hset, Finset.card_singleton]

private lemma hammingDist_eq_one_iff {n : ℕ} {x y : Fin n → Bool} :
    hammingDist x y = 1 ↔ ∃ k : Fin n, y = flipBit k x := by
  constructor
  · intro h
    rw [hammingDist, Finset.card_eq_one] at h
    rcases h with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    funext j
    have hmem : ∀ j, (x j ≠ y j) ↔ j = k := by
      intro j
      have := Finset.ext_iff.mp hk j
      simpa using this
    by_cases hj : j = k
    · subst hj
      have hne : x j ≠ y j := (hmem j).mpr rfl
      cases hx : x j <;> cases hy : y j <;> simp_all [flipBit]
    · have heq : x j = y j := by
        by_contra hne; exact hj ((hmem j).mp hne)
      simp [flipBit, hj, heq]
  · rintro ⟨k, rfl⟩
    exact hammingDist_flipBit k x

private lemma hammingDist_triangle {n : ℕ} (x y z : Fin n → Bool) :
    hammingDist x z ≤ hammingDist x y + hammingDist y z := by
  unfold hammingDist
  calc
    (Finset.univ.filter fun k : Fin n => x k ≠ z k).card
      ≤ ((Finset.univ.filter fun k : Fin n => x k ≠ y k) ∪
          (Finset.univ.filter fun k : Fin n => y k ≠ z k)).card := by
        refine Finset.card_le_card ?_
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hk ⊢
        by_cases hxy : x k = y k
        · right; rwa [← hxy]
        · left; exact hxy
    _ ≤ _ := Finset.card_union_le _ _

private lemma cnotStep_involutive {n : ℕ} {ctrl tgt : Fin n} (h : ctrl ≠ tgt) (x : Fin n → Bool) :
    cnotStep ctrl tgt (cnotStep ctrl tgt x) = x := by
  funext j
  by_cases hj : j = tgt
  · subst hj
    simp only [cnotStep, Function.update_self, Function.update_of_ne h]
    cases x j <;> cases x ctrl <;> rfl
  · simp [cnotStep, hj]

private lemma evalCnotChain_append {n : ℕ} (L₁ L₂ : List (Fin n × Fin n)) (x : Fin n → Bool) :
    evalCnotChain (L₁ ++ L₂) x = evalCnotChain L₁ (evalCnotChain L₂ x) := by
  simp [evalCnotChain, List.foldr_append]

private lemma evalCnotChain_reverse_left {n : ℕ} (L : List (Fin n × Fin n))
    (hL : ∀ g ∈ L, g.1 ≠ g.2) (x : Fin n → Bool) :
    evalCnotChain L.reverse (evalCnotChain L x) = x := by
  induction L generalizing x with
  | nil => rfl
  | cons g t ih =>
    have hg : g.1 ≠ g.2 := hL g (by simp)
    have ht : ∀ g' ∈ t, g'.1 ≠ g'.2 := fun g' hg' => hL g' (by simp [hg'])
    simp only [List.reverse_cons, evalCnotChain_append]
    show evalCnotChain t.reverse (cnotStep g.1 g.2 (cnotStep g.1 g.2 (evalCnotChain t x))) = x
    rw [cnotStep_involutive hg, ih ht]

private lemma evalCnotChain_reverse_right {n : ℕ} (L : List (Fin n × Fin n))
    (hL : ∀ g ∈ L, g.1 ≠ g.2) (x : Fin n → Bool) :
    evalCnotChain L (evalCnotChain L.reverse x) = x := by
  have hrev : ∀ g ∈ L.reverse, g.1 ≠ g.2 := fun g hg => hL g (List.mem_reverse.mp hg)
  simpa [List.reverse_reverse] using evalCnotChain_reverse_left L.reverse hrev x

/-- **Unitarity of `H_k`, `V_k`, and CNOT Chains**:
all tomography circuits `(H_k, V_k, R_L)` preserve the squared `ℓ²`-norm of every `n`-qubit state,
and `(R_L ψ)(evalCnotChain L x) = ψ x`. -/
public theorem gates_preserve_norm {n : ℕ} (k : Fin n) (L : List (Fin n × Fin n))
    (hL : ∀ g ∈ L, g.1 ≠ g.2) (ψ : (Fin n → Bool) → ℂ) :
    (∑ x : Fin n → Bool, ‖applyH k ψ x‖ ^ 2) = (∑ x : Fin n → Bool, ‖ψ x‖ ^ 2) ∧
    (∑ x : Fin n → Bool, ‖applyV k ψ x‖ ^ 2) = (∑ x : Fin n → Bool, ‖ψ x‖ ^ 2) ∧
    (∑ x : Fin n → Bool, ‖applyCnotChain L ψ x‖ ^ 2) = (∑ x : Fin n → Bool, ‖ψ x‖ ^ 2) ∧
    (∀ x : Fin n → Bool, applyCnotChain L ψ (evalCnotChain L x) = ψ x) := by
  have hinv_norm : ‖(((Real.sqrt 2 : ℝ) : ℂ)⁻¹)‖ ^ 2 = (1 / 2 : ℝ) := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow,
      Real.sq_sqrt (by norm_num)]; norm_num
  have hsplit : ∀ f : (Fin n → Bool) → ℝ,
      (∑ x : Fin n → Bool, f x) =
        ∑ x ∈ Finset.univ.filter (fun y : Fin n → Bool => y k = false),
          (f x + f (flipBit k x)) := by
    intro f
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y : Fin n → Bool => y k = false) f]
    rw [Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_bij (fun x _ => flipBit k x) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      simp [flipBit, hx]
    · intro x₁ _ x₂ _ heq
      have := congrArg (flipBit k) heq
      simpa [flipBit_involutive] using this
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨flipBit k y, ?_, flipBit_involutive k y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, flipBit, Function.update_self]
      cases h : y k <;> simp_all
    · intro x _; rw [flipBit_involutive]
  have hH_pair : ∀ a b : ℂ,
      ‖(((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (a + b)‖ ^ 2 +
      ‖(((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (a - b)‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
    intro a b
    simp only [norm_mul, mul_pow, hinv_norm, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
    ring
  have hV_pair : ∀ a b : ℂ,
      ‖(((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (a + Complex.I * b)‖ ^ 2 +
      ‖(((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (a - Complex.I * b)‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
    intro a b
    simp only [norm_mul, mul_pow, hinv_norm, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hsplit (fun x => ‖applyH k ψ x‖ ^ 2), hsplit (fun x => ‖ψ x‖ ^ 2)]
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hx1 : flipBit k x k = true := by simp [flipBit, hx]
    simp only [applyH, hx, hx1, ↓reduceIte, Bool.true_eq_false, flipBit_involutive]
    exact hH_pair (ψ x) (ψ (flipBit k x))
  · rw [hsplit (fun x => ‖applyV k ψ x‖ ^ 2), hsplit (fun x => ‖ψ x‖ ^ 2)]
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hx1 : flipBit k x k = true := by simp [flipBit, hx]
    simp only [applyV, hx, hx1, ↓reduceIte, Bool.true_eq_false, flipBit_involutive]
    exact hV_pair (ψ x) (ψ (flipBit k x))
  · refine Finset.sum_bij (fun x _ => evalCnotChain L.reverse x)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · intro x₁ _ x₂ _ heq
      have := congrArg (evalCnotChain L) heq
      simpa [evalCnotChain_reverse_right L hL] using this
    · intro y _
      exact ⟨evalCnotChain L y, Finset.mem_univ _, evalCnotChain_reverse_left L hL y⟩
  · intro x
    simp [applyCnotChain, evalCnotChain_reverse_left L hL x]

/-! ## Section 2: Pairwise Amplitude Recovery, Appendix A.1.3 Erratum `e001`, & Prop. 2.1 -/

/-- **Exact Interference Identities & Corrected Appendix A.1.3 Recovery (pp. 3 & 18)**:
for any `n`-qubit state `ψ`, qubit `k`, and basis state `x₀` with `x₀ k = false` (`x₁ = flipBit k x₀`),
writing `d = ψ x₀`, `kval = ψ x₁`, and measurement probabilities
`mH0 = ‖(H_k ψ) x₀‖²`, `mH1 = ‖(H_k ψ) x₁‖²`, `mV0 = ‖(V_k ψ) x₀‖²`, `mV1 = ‖(V_k ψ) x₁‖²`:
1. The four probabilities equal `((d_r ± k_r)² + (d_c ± k_c)²)/2` and
   `((d_r ∓ k_c)² + (d_c ± k_r)²)/2`;
2. `mH0 - mH1 = 2 (d* k).re` and `mV1 - mV0 = 2 (d* k).im`;
3. Whenever `d ≠ 0`, `k_r` and `k_c` are recovered exactly by
   `k_r = (d_r (mH0 - mH1) - d_c (mV1 - mV0)) / (2 (d_r² + d_c²))` and
   `k_c = (d_c (mH0 - mH1) + d_r (mV1 - mV0)) / (2 (d_r² + d_c²))`;
4. **Confirmed Erratum `e001`**: on `(d, k) = (i, 1)`, the paper's printed Appendix A.1.3 formula
   `(d_c (mV1 - mV0) + d_r (mH0 - mH1)) / (2 (d_r² + d_c²))` returns `-1 ≠ 1`. -/
public theorem pairwise_interference_recovery_and_erratum_e001 {n : ℕ} (k : Fin n)
    (ψ : (Fin n → Bool) → ℂ) (x₀ : Fin n → Bool) (hx₀ : x₀ k = false) :
    let x₁ := flipBit k x₀
    let d := ψ x₀
    let kv := ψ x₁
    let mH0 := ‖applyH k ψ x₀‖ ^ 2
    let mH1 := ‖applyH k ψ x₁‖ ^ 2
    let mV0 := ‖applyV k ψ x₀‖ ^ 2
    let mV1 := ‖applyV k ψ x₁‖ ^ 2
    (mH0 = ((d.re + kv.re) ^ 2 + (d.im + kv.im) ^ 2) / 2 ∧
     mH1 = ((d.re - kv.re) ^ 2 + (d.im - kv.im) ^ 2) / 2 ∧
     mV0 = ((d.re - kv.im) ^ 2 + (d.im + kv.re) ^ 2) / 2 ∧
     mV1 = ((d.re + kv.im) ^ 2 + (d.im - kv.re) ^ 2) / 2) ∧
    (mH0 - mH1 = 2 * (star d * kv).re ∧
     mV1 - mV0 = 2 * (star d * kv).im) ∧
    (d ≠ 0 →
      kv.re = (d.re * (mH0 - mH1) - d.im * (mV1 - mV0)) / (2 * (d.re ^ 2 + d.im ^ 2)) ∧
      kv.im = (d.im * (mH0 - mH1) + d.re * (mV1 - mV0)) / (2 * (d.re ^ 2 + d.im ^ 2))) ∧
    -- Confirmed Erratum e001 witness: d = i (dr = 0, dc = 1), k = 1 (kr = 1, kc = 0)
    (let mH0' : ℝ := ((0 + 1) ^ 2 + (1 + 0) ^ 2) / 2
     let mH1' : ℝ := ((0 - 1) ^ 2 + (1 - 0) ^ 2) / 2
     let mV0' : ℝ := ((0 - 0) ^ 2 + (1 + 1) ^ 2) / 2
     let mV1' : ℝ := ((0 + 0) ^ 2 + (1 - 1) ^ 2) / 2
     (1 * (mV1' - mV0') + 0 * (mH0' - mH1')) / (2 * (0 ^ 2 + 1 ^ 2)) = -1 ∧
     (0 * (mH0' - mH1') - 1 * (mV1' - mV0')) / (2 * (0 ^ 2 + 1 ^ 2)) = 1) := by
  intro x₁ d kv mH0 mH1 mV0 mV1
  have hx₁ : x₁ k = true := by simp [x₁, flipBit, hx₀]
  have hinv : ‖(((Real.sqrt 2 : ℝ) : ℂ)⁻¹)‖ ^ 2 = (1 / 2 : ℝ) := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow,
      Real.sq_sqrt (by norm_num)]; norm_num
  have hmH0 : mH0 = ((d.re + kv.re) ^ 2 + (d.im + kv.im) ^ 2) / 2 := by
    change ‖applyH k ψ x₀‖ ^ 2 = _
    simp only [applyH, hx₀, ↓reduceIte]
    rw [norm_mul, mul_pow, hinv]
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im]
    dsimp only [d, kv, x₁]; ring
  have hmH1 : mH1 = ((d.re - kv.re) ^ 2 + (d.im - kv.im) ^ 2) / 2 := by
    change ‖applyH k ψ x₁‖ ^ 2 = _
    simp only [applyH, hx₁, Bool.true_eq_false, ↓reduceIte, x₁, flipBit_involutive]
    rw [norm_mul, mul_pow, hinv]
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    dsimp only [d, kv, x₁]; ring
  have hmV0 : mV0 = ((d.re - kv.im) ^ 2 + (d.im + kv.re) ^ 2) / 2 := by
    change ‖applyV k ψ x₀‖ ^ 2 = _
    simp only [applyV, hx₀, ↓reduceIte]
    rw [norm_mul, mul_pow, hinv]
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    dsimp only [d, kv, x₁]; ring
  have hmV1 : mV1 = ((d.re + kv.im) ^ 2 + (d.im - kv.re) ^ 2) / 2 := by
    change ‖applyV k ψ x₁‖ ^ 2 = _
    simp only [applyV, hx₁, Bool.true_eq_false, ↓reduceIte, x₁, flipBit_involutive]
    rw [norm_mul, mul_pow, hinv]
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    dsimp only [d, kv, x₁]; ring
  have hdiffH : mH0 - mH1 = 2 * (star d * kv).re := by
    rw [hmH0, hmH1]
    simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  have hdiffV : mV1 - mV0 = 2 * (star d * kv).im := by
    rw [hmV1, hmV0]
    simp only [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  refine ⟨⟨hmH0, hmH1, hmV0, hmV1⟩, ⟨hdiffH, hdiffV⟩, ?_, by norm_num⟩
  intro hd
  have hden : d.re ^ 2 + d.im ^ 2 ≠ 0 := by
    intro h0
    apply hd
    apply Complex.ext
    · simp only [Complex.zero_re]; nlinarith [sq_nonneg d.re, sq_nonneg d.im]
    · simp only [Complex.zero_im]; nlinarith [sq_nonneg d.re, sq_nonneg d.im]
  rw [hdiffH, hdiffV]
  simp only [Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  constructor <;> (field_simp; ring)

/-- Helper: agreeing on `H_k` and `V_k` probabilities at `x` and `flipBit k x` determines the
cross-term `star (ψ x) * ψ (flipBit k x)`. -/
private lemma cross_term_eq_of_HV_eq {n : ℕ} (k : Fin n) (ψ φ : (Fin n → Bool) → ℂ)
    (x : Fin n → Bool)
    (hH : ‖applyH k ψ x‖ ^ 2 = ‖applyH k φ x‖ ^ 2 ∧
          ‖applyH k ψ (flipBit k x)‖ ^ 2 = ‖applyH k φ (flipBit k x)‖ ^ 2)
    (hV : ‖applyV k ψ x‖ ^ 2 = ‖applyV k φ x‖ ^ 2 ∧
          ‖applyV k ψ (flipBit k x)‖ ^ 2 = ‖applyV k φ (flipBit k x)‖ ^ 2) :
    star (ψ x) * ψ (flipBit k x) = star (φ x) * φ (flipBit k x) := by
  by_cases hx : x k = false
  · have hψ := (pairwise_interference_recovery_and_erratum_e001 k ψ x hx).2.1
    have hφ := (pairwise_interference_recovery_and_erratum_e001 k φ x hx).2.1
    apply Complex.ext <;> linarith [hψ.1, hψ.2, hφ.1, hφ.2, hH.1, hH.2, hV.1, hV.2]
  · have hx1 : flipBit k x k = false := by
      simp only [flipBit, Function.update_self]
      cases h : x k <;> simp_all
    have hψ := (pairwise_interference_recovery_and_erratum_e001 k ψ (flipBit k x) hx1).2.1
    have hφ := (pairwise_interference_recovery_and_erratum_e001 k φ (flipBit k x) hx1).2.1
    simp only [flipBit_involutive] at hψ hφ
    have hswap : star (ψ (flipBit k x)) * ψ x = star (φ (flipBit k x)) * φ x := by
      apply Complex.ext <;> linarith [hψ.1, hψ.2, hφ.1, hφ.2, hH.1, hH.2, hV.1, hV.2]
    have := congrArg star hswap
    simpa [star_mul', star_star, mul_comm] using this

/-- Helper: propagate a unit global phase `u` across a single pair `(x, y)` whenever
`star (ψ x) * ψ y = star (φ x) * φ y` and `φ x ≠ 0`. -/
private lemma propagate_phase_of_cross_eq {a b c d u : ℂ} (hu : ‖u‖ = 1) (hc : c ≠ 0)
    (ha : a = u * c) (hcross : star a * b = star c * d) :
    b = u * d := by
  have hstar_u : star u * u = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; norm_num
  have hstar_c_ne : star c ≠ 0 := star_ne_zero.mpr hc
  rw [ha, star_mul'] at hcross
  have h1 : star c * (star u * b) = star c * d := by
    calc
      star c * (star u * b) = star u * star c * b := by ring
      _ = star c * d := hcross
  have h2 : star u * b = d := mul_left_cancel₀ hstar_c_ne h1
  calc
    b = (u * star u) * b := by
      have : u * star u = 1 := by rw [mul_comm]; exact hstar_u
      rw [this, one_mul]
    _ = u * (star u * b) := by ring
    _ = u * d := by rw [h2]

/-- **Proposition 2.1 of arXiv:2407.20298v1 (pp. 3–4)**:
any `n`-qubit pure state `ψ` with no zero entries is uniquely determined up to a unit global phase
`u` (`‖u‖ = 1`) by the computational-basis measurement probabilities of `ψ`, `H_0 ψ, …, H_{n-1} ψ`,
and `V_0 ψ, …, V_{n-1} ψ`. -/
public theorem prop2_1_no_zero_entries_uniqueness {n : ℕ} (ψ φ : (Fin n → Bool) → ℂ)
    (hφ : ∀ x, φ x ≠ 0)
    (hZ : ∀ x, ‖ψ x‖ ^ 2 = ‖φ x‖ ^ 2)
    (hH : ∀ k x, ‖applyH k ψ x‖ ^ 2 = ‖applyH k φ x‖ ^ 2)
    (hV : ∀ k x, ‖applyV k ψ x‖ ^ 2 = ‖applyV k φ x‖ ^ 2) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ x : Fin n → Bool, ψ x = u * φ x := by
  let x₀ : Fin n → Bool := fun _ => false
  let u : ℂ := ψ x₀ / φ x₀
  have hu_norm : ‖u‖ = 1 := by
    have hnorm_eq : ‖ψ x₀‖ = ‖φ x₀‖ := by
      have hsq := hZ x₀
      nlinarith [norm_nonneg (ψ x₀), norm_nonneg (φ x₀)]
    have hφ0 : ‖φ x₀‖ ≠ 0 := norm_ne_zero_iff.mpr (hφ x₀)
    simp [u, hnorm_eq, div_self hφ0]
  refine ⟨u, hu_norm, ?_⟩
  have hbase : ψ x₀ = u * φ x₀ := by
    dsimp only [u]; exact (div_mul_cancel₀ _ (hφ x₀)).symm
  -- Induct on Hamming distance from x₀
  suffices hdist : ∀ d : ℕ, ∀ x : Fin n → Bool, hammingDist x₀ x = d → ψ x = u * φ x by
    intro x; exact hdist (hammingDist x₀ x) x rfl
  intro d
  induction d with
  | zero =>
    intro x hx
    rw [hammingDist_eq_zero.mp hx] at hbase
    exact hbase
  | succ m ih =>
    intro x hx
    have hnonempty : (Finset.univ.filter fun k : Fin n => x₀ k ≠ x k).Nonempty := by
      rw [← Finset.card_pos]
      change 0 < hammingDist x₀ x
      omega
    rcases hnonempty with ⟨k, hk⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    let y := flipBit k x
    have hy_dist : hammingDist x₀ y = m := by
      have hset : (Finset.univ.filter fun j : Fin n => x₀ j ≠ y j) =
          (Finset.univ.filter fun j : Fin n => x₀ j ≠ x j).erase k := by
        ext j
        by_cases hj : j = k
        · subst hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
            ne_eq, not_true_eq_false, false_and, iff_false, not_not, y, flipBit,
            Function.update_self]
          cases h1 : x₀ j <;> cases h2 : x j <;> simp_all
        · simp [y, flipBit, hj]
      unfold hammingDist
      rw [hset, Finset.card_erase_of_mem (by simp [hk])]
      unfold hammingDist at hx
      omega
    have hy_eq : ψ y = u * φ y := ih y hy_dist
    have hcross : star (ψ y) * ψ (flipBit k y) = star (φ y) * φ (flipBit k y) :=
      cross_term_eq_of_HV_eq k ψ φ y ⟨hH k y, hH k (flipBit k y)⟩ ⟨hV k y, hV k (flipBit k y)⟩
    have hstep := propagate_phase_of_cross_eq hu_norm (hφ y) hy_eq hcross
    simpa [y, flipBit_involutive] using hstep

/-! ## Section 3: CNOT Distance Reduction, Prop. 2.2 & Spanning-Tree Prop. 2.3 -/

/-- Explicit evaluation of a fan-out CNOT chain with shared control `u` and distinct targets `t`. -/
private lemma evalCnotChain_fanout {n : ℕ} (u : Fin n) (t : List (Fin n))
    (hnd : t.Nodup) (hu : u ∉ t) (x : Fin n → Bool) (k : Fin n) :
    evalCnotChain (t.map fun v => (u, v)) x k =
      if k ∈ t then xor (x k) (x u) else x k := by
  induction t generalizing x k with
  | nil => simp [evalCnotChain]
  | cons v rest ih =>
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd hu
    rcases hnd with ⟨hv_not, hrest_nd⟩
    rcases hu with ⟨hu_ne_v, hu_not_rest⟩
    simp only [List.map_cons, evalCnotChain, List.foldr_cons]
    change cnotStep u v (evalCnotChain (rest.map fun w => (u, w)) x) k = _
    have h_at_u : evalCnotChain (rest.map fun w => (u, w)) x u = x u := by
      rw [ih hrest_nd hu_not_rest x u]; simp [hu_not_rest]
    by_cases hk : k = v
    · subst hk
      simp only [cnotStep, Function.update_self, h_at_u, List.mem_cons, true_or, ↓reduceIte]
      rw [ih hrest_nd hu_not_rest x k]; simp [hv_not]
    · simp only [cnotStep, Function.update_of_ne hk, List.mem_cons, hk, false_or]
      exact ih hrest_nd hu_not_rest x k

/-- **CNOT Hamming-Distance Reduction Lemma (Prop. 2.2 core, p. 4)**:
for any two distinct `n`-bit strings `i ≠ j` at Hamming distance `m = h(i, j) ≥ 1`, there exist a
list `L` of `m - 1` valid CNOT gates (`ctrl ≠ tgt`) and a qubit `u : Fin n` such that
`evalCnotChain L j = flipBit u (evalCnotChain L i)`. -/
public theorem cnot_hamming_reduction {n : ℕ} {i j : Fin n → Bool} (hij : i ≠ j) :
    ∃ (L : List (Fin n × Fin n)) (u : Fin n),
      L.length = hammingDist i j - 1 ∧
      (∀ g ∈ L, g.1 ≠ g.2) ∧
      evalCnotChain L j = flipBit u (evalCnotChain L i) := by
  let diff := Finset.univ.filter fun k : Fin n => i k ≠ j k
  have hdiff_ne : diff.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hij; funext k
    by_contra hne
    have : k ∈ diff := by simp [diff, hne]
    rw [h] at this; simp at this
  rcases hdiff_ne with ⟨u, hu⟩
  have hui : i u ≠ j u := (Finset.mem_filter.mp hu).2
  let targets := (diff.erase u).toList
  let L := targets.map fun v => (u, v)
  have hnd : targets.Nodup := Finset.nodup_toList _
  have hu_not : u ∉ targets := by simp [targets]
  refine ⟨L, u, ?_, ?_, ?_⟩
  · simp [L, targets, hammingDist, diff, Finset.card_erase_of_mem hu]
  · intro g hg
    simp only [L, List.mem_map] at hg
    rcases hg with ⟨v, hv, rfl⟩
    have hv' : v ∈ diff.erase u := Finset.mem_toList.mp hv
    exact (Finset.mem_erase.mp hv').1.symm
  · funext k
    rw [evalCnotChain_fanout u targets hnd hu_not j k]
    by_cases hk : k = u
    · rw [hk]
      simp only [hu_not, ↓reduceIte, flipBit, Function.update_self]
      rw [evalCnotChain_fanout u targets hnd hu_not i u]
      simp only [hu_not, ↓reduceIte]
      cases hi : i u <;> cases hj : j u <;> simp_all
    · simp only [flipBit, Function.update_of_ne hk]
      rw [evalCnotChain_fanout u targets hnd hu_not i k]
      by_cases hkt : k ∈ targets
      · simp only [hkt, ↓reduceIte]
        have hki : i k ≠ j k := (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_toList.mp hkt)).2).2
        cases hi : i k <;> cases hj : j k <;> cases hiu : i u <;> cases hju : j u <;> simp_all
      · simp only [hkt, ↓reduceIte]
        have hkeq : i k = j k := by
          by_contra hne
          apply hkt
          exact Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hk, by simp [diff, hne]⟩)
        exact hkeq.symm

/-- **Proposition 2.2 of arXiv:2407.20298v1 (p. 4) & Single-Qubit Impossibility**:
1. For ANY two distinct basis strings `i ≠ j` at Hamming distance `m`, there is a circuit `R_L` of
   `m - 1` CNOT gates and qubit `u` (total `2(m - 1)` CNOTs across `(H_u R_L, V_u R_L)`) whose
   measurements uniquely determine `star (ψ i) * ψ j` — even in the presence of arbitrarily many
   other nonzero amplitudes;
2. In particular, any two-nonzero-entry state supported on `{i, j}` is uniquely determined up to
   global phase from `|ψ⟩`, `H_u R_L |ψ⟩`, and `V_u R_L |ψ⟩`;
3. Conversely, whenever `h(i, j) ≥ 2`, rotating the relative phase between `|i⟩` and `|j⟩`
   (`ψ_θ = a |i⟩ + e^{iθ} b |j⟩`) leaves the probabilities of `|ψ_θ⟩`, `H_k |ψ_θ⟩`, and `V_k |ψ_θ⟩`
   identically independent of `θ` for every qubit `k`. -/
public theorem prop2_2_two_entry_cnot_recovery_and_impossibility {n : ℕ}
    {i j : Fin n → Bool} (hij : i ≠ j) :
    (∃ (L : List (Fin n × Fin n)) (u : Fin n),
      L.length = hammingDist i j - 1 ∧
      (∀ g ∈ L, g.1 ≠ g.2) ∧
      (∀ (ψ φ : (Fin n → Bool) → ℂ),
        (∀ x, ‖applyH u (applyCnotChain L ψ) x‖ ^ 2 = ‖applyH u (applyCnotChain L φ) x‖ ^ 2) →
        (∀ x, ‖applyV u (applyCnotChain L ψ) x‖ ^ 2 = ‖applyV u (applyCnotChain L φ) x‖ ^ 2) →
        star (ψ i) * ψ j = star (φ i) * φ j) ∧
      (∀ (ψ φ : (Fin n → Bool) → ℂ),
        (∀ x, x ≠ i → x ≠ j → ψ x = 0 ∧ φ x = 0) →
        ψ i ≠ 0 → φ i ≠ 0 →
        (∀ x, ‖ψ x‖ ^ 2 = ‖φ x‖ ^ 2) →
        (∀ x, ‖applyH u (applyCnotChain L ψ) x‖ ^ 2 = ‖applyH u (applyCnotChain L φ) x‖ ^ 2) →
        (∀ x, ‖applyV u (applyCnotChain L ψ) x‖ ^ 2 = ‖applyV u (applyCnotChain L φ) x‖ ^ 2) →
        ∃ w : ℂ, ‖w‖ = 1 ∧ ∀ x, ψ x = w * φ x)) ∧
    (2 ≤ hammingDist i j →
      ∀ (a b : ℂ) (θ₁ θ₂ : ℝ) (k : Fin n) (x : Fin n → Bool),
        let state : ℝ → (Fin n → Bool) → ℂ := fun θ y =>
          if y = i then a else if y = j then Complex.exp ((θ : ℂ) * Complex.I) * b else 0
        ‖state θ₁ x‖ ^ 2 = ‖state θ₂ x‖ ^ 2 ∧
        ‖applyH k (state θ₁) x‖ ^ 2 = ‖applyH k (state θ₂) x‖ ^ 2 ∧
        ‖applyV k (state θ₁) x‖ ^ 2 = ‖applyV k (state θ₂) x‖ ^ 2) := by
  constructor
  · rcases cnot_hamming_reduction hij with ⟨L, u, hlen, hL, hflip⟩
    have hcross_gen : ∀ (ψ φ : (Fin n → Bool) → ℂ),
        (∀ x, ‖applyH u (applyCnotChain L ψ) x‖ ^ 2 = ‖applyH u (applyCnotChain L φ) x‖ ^ 2) →
        (∀ x, ‖applyV u (applyCnotChain L ψ) x‖ ^ 2 = ‖applyV u (applyCnotChain L φ) x‖ ^ 2) →
        star (ψ i) * ψ j = star (φ i) * φ j := by
      intro ψ φ hH hV
      let xi := evalCnotChain L i
      have hcr := cross_term_eq_of_HV_eq u (applyCnotChain L ψ) (applyCnotChain L φ) xi
        ⟨hH xi, hH (flipBit u xi)⟩ ⟨hV xi, hV (flipBit u xi)⟩
      have hψi : applyCnotChain L ψ xi = ψ i := (gates_preserve_norm u L hL ψ).2.2.2 i
      have hφi : applyCnotChain L φ xi = φ i := (gates_preserve_norm u L hL φ).2.2.2 i
      have hψj : applyCnotChain L ψ (flipBit u xi) = ψ j := by
        rw [← hflip]; exact (gates_preserve_norm u L hL ψ).2.2.2 j
      have hφj : applyCnotChain L φ (flipBit u xi) = φ j := by
        rw [← hflip]; exact (gates_preserve_norm u L hL φ).2.2.2 j
      rwa [hψi, hφi, hψj, hφj] at hcr
    refine ⟨L, u, hlen, hL, hcross_gen, ?_⟩
    intro ψ φ hsupp hψi hφi hZ hH hV
    let w : ℂ := ψ i / φ i
    have hw_norm : ‖w‖ = 1 := by
      have hsq := hZ i
      have hnorm : ‖ψ i‖ = ‖φ i‖ := by nlinarith [norm_nonneg (ψ i), norm_nonneg (φ i)]
      have hφ0 : ‖φ i‖ ≠ 0 := norm_ne_zero_iff.mpr hφi
      simp [w, hnorm, div_self hφ0]
    refine ⟨w, hw_norm, ?_⟩
    intro x
    by_cases hxi : x = i
    · subst hxi; dsimp only [w]; exact (div_mul_cancel₀ _ hφi).symm
    · by_cases hxj : x = j
      · subst hxj
        exact propagate_phase_of_cross_eq hw_norm hφi
          (div_mul_cancel₀ _ hφi).symm (hcross_gen ψ φ hH hV)
      · rcases hsupp x hxi hxj with ⟨h1, h2⟩
        simp [h1, h2]
  · intro hge2 a b θ₁ θ₂ k x state
    have hphase_norm : ∀ θ : ℝ, ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 := fun θ =>
      Complex.norm_exp_ofReal_mul_I θ
    have hnot_both : ¬((x = i ∧ flipBit k x = j) ∨ (x = j ∧ flipBit k x = i)) := by
      rintro (⟨rfl, hfj⟩ | ⟨rfl, hfi⟩)
      · have h1 : hammingDist x j = 1 := by rw [← hfj]; exact hammingDist_flipBit k x
        omega
      · have h1 : hammingDist i x = 1 := by
          rw [hammingDist_symm, ← hfi]; exact hammingDist_flipBit k x
        omega
    have hnorm_state : ∀ y, ‖state θ₁ y‖ = ‖state θ₂ y‖ := by
      intro y
      dsimp only [state]
      split_ifs <;> simp [hphase_norm]
    refine ⟨by rw [hnorm_state x], ?_, ?_⟩
    · -- In applyH k (state θ) x, at most one of {x, flipBit k x} lies in {i, j}
      have hcase : (state θ₁ x = 0 ∧ state θ₂ x = 0) ∨
          (state θ₁ (flipBit k x) = 0 ∧ state θ₂ (flipBit k x) = 0) := by
        by_cases h1 : x = i ∨ x = j
        · right
          have h2 : flipBit k x ≠ i ∧ flipBit k x ≠ j := by
            constructor
            · intro hfi
              rcases h1 with rfl | rfl
              · exact flipBit_ne k _ hfi
              · exact hnot_both (Or.inr ⟨rfl, hfi⟩)
            · intro hfj
              rcases h1 with rfl | rfl
              · exact hnot_both (Or.inl ⟨rfl, hfj⟩)
              · exact flipBit_ne k _ hfj
          simp [state, h2.1, h2.2]
        · left
          push Not at h1
          simp [state, h1.1, h1.2]
      rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only [applyH, h1, h2]
        split_ifs <;> simp [hnorm_state]
      · simp only [applyH, h1, h2]
        split_ifs <;> simp [hnorm_state]
    · have hcase : (state θ₁ x = 0 ∧ state θ₂ x = 0) ∨
          (state θ₁ (flipBit k x) = 0 ∧ state θ₂ (flipBit k x) = 0) := by
        by_cases h1 : x = i ∨ x = j
        · right
          have h2 : flipBit k x ≠ i ∧ flipBit k x ≠ j := by
            constructor
            · intro hfi
              rcases h1 with rfl | rfl
              · exact flipBit_ne k _ hfi
              · exact hnot_both (Or.inr ⟨rfl, hfi⟩)
            · intro hfj
              rcases h1 with rfl | rfl
              · exact hnot_both (Or.inl ⟨rfl, hfj⟩)
              · exact flipBit_ne k _ hfj
          simp [state, h2.1, h2.2]
        · left
          push Not at h1
          simp [state, h1.1, h1.2]
      rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only [applyV, h1, h2]
        split_ifs <;> simp [hnorm_state]
      · simp only [applyV, h1, h2]
        split_ifs <;> simp [hnorm_state]

/-- **Proposition 2.3 of arXiv:2407.20298v1 (p. 5) — Spanning-Tree Sparse Tomography & Exact CNOT Budget**:
let `S ⊆ {0,1}^n` be a nonempty support of `k = |S|` basis strings and `E` any spanning edge list on
`S` (such as an MST `T` with `k - 1` edges and `p_j` edges of Hamming weight `j`).
Then there exists a family of `m = E.length` measurement pairs `{(H_{u_e} R_e, V_{u_e} R_e)}_{e ∈ E}`
such that:
1. Any two states `ψ, φ` supported on `S` with matching computational-basis probabilities on
   `ψ, H_{u_e} R_e ψ, V_{u_e} R_e ψ` agree up to a single unit global phase `u` (`‖u‖ = 1`);
2. The exact total number of CNOT gates across all `2m` circuits equals
   `2 * ∑_{e ∈ E} (h(e.1, e.2) - 1) = 2 * ((∑_{e ∈ E} h(e.1, e.2)) - m) = 2 * ∑_{j=1}^n (j - 1) p_j`. -/
public theorem prop2_3_spanning_tree_tomography_and_cnot_count {n : ℕ}
    (S : Finset (Fin n → Bool)) (hS : S.Nonempty)
    (E : List ((Fin n → Bool) × (Fin n → Bool)))
    (hE_valid : ∀ e ∈ E, e.1 ∈ S ∧ e.2 ∈ S ∧ e.1 ≠ e.2)
    (hE_conn : ∀ x ∈ S, ∀ y ∈ S,
      Relation.ReflTransGen (fun a b => (a, b) ∈ E ∨ (b, a) ∈ E) x y) :
    ∃ (circuits : Fin E.length → List (Fin n × Fin n) × Fin n),
      (∀ idx : Fin E.length,
        (circuits idx).1.length = hammingDist (E.get idx).1 (E.get idx).2 - 1 ∧
        (∀ g ∈ (circuits idx).1, g.1 ≠ g.2)) ∧
      (2 * ∑ idx : Fin E.length, (circuits idx).1.length =
        2 * ((E.map fun e => hammingDist e.1 e.2).sum - E.length) ∧
       2 * ∑ idx : Fin E.length, (circuits idx).1.length =
        2 * ∑ j ∈ Finset.Icc 1 n, (j - 1) * (E.filter fun e => hammingDist e.1 e.2 = j).length) ∧
      (∀ (ψ φ : (Fin n → Bool) → ℂ),
        (∀ x, x ∈ S ↔ ψ x ≠ 0) →
        (∀ x, ‖ψ x‖ ^ 2 = ‖φ x‖ ^ 2) →
        (∀ idx : Fin E.length, ∀ x,
          ‖applyH (circuits idx).2 (applyCnotChain (circuits idx).1 ψ) x‖ ^ 2 =
            ‖applyH (circuits idx).2 (applyCnotChain (circuits idx).1 φ) x‖ ^ 2) →
        (∀ idx : Fin E.length, ∀ x,
          ‖applyV (circuits idx).2 (applyCnotChain (circuits idx).1 ψ) x‖ ^ 2 =
            ‖applyV (circuits idx).2 (applyCnotChain (circuits idx).1 φ) x‖ ^ 2) →
        ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ x : Fin n → Bool, ψ x = u * φ x) := by
  have hchoice : ∀ idx : Fin E.length,
      ∃ p : List (Fin n × Fin n) × Fin n,
        p.1.length = hammingDist (E.get idx).1 (E.get idx).2 - 1 ∧
        (∀ g ∈ p.1, g.1 ≠ g.2) ∧
        evalCnotChain p.1 (E.get idx).2 = flipBit p.2 (evalCnotChain p.1 (E.get idx).1) := by
    intro idx
    have hne := (hE_valid (E.get idx) (List.get_mem E idx)).2.2
    rcases cnot_hamming_reduction hne with ⟨L, u, hlen, hL, hfl⟩
    exact ⟨(L, u), hlen, hL, hfl⟩
  choose circuits hcirc using hchoice
  refine ⟨circuits, fun idx => ⟨(hcirc idx).1, (hcirc idx).2.1⟩, ?_, ?_⟩
  · -- Exact CNOT sum identities
    have hsum_eq : (∑ idx : Fin E.length, (circuits idx).1.length) =
        (E.map fun e => hammingDist e.1 e.2 - 1).sum := by
      have h1 : (∑ idx : Fin E.length, (circuits idx).1.length) =
          ∑ idx : Fin E.length, (hammingDist (E.get idx).1 (E.get idx).2 - 1) :=
        Finset.sum_congr rfl fun idx _ => (hcirc idx).1
      rw [h1, ← List.sum_ofFn]
      congr 1
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2; simp
    have hsub_sum : ∀ (L' : List ((Fin n → Bool) × (Fin n → Bool))),
        (∀ e ∈ L', 1 ≤ hammingDist e.1 e.2) →
        (L'.map fun e => hammingDist e.1 e.2 - 1).sum =
          (L'.map fun e => hammingDist e.1 e.2).sum - L'.length := by
      intro L' hL'
      induction L' with
      | nil => simp
      | cons e t ih =>
        have he1 : 1 ≤ hammingDist e.1 e.2 := hL' e (by simp)
        have ht1 : ∀ e' ∈ t, 1 ≤ hammingDist e'.1 e'.2 := fun e' he' => hL' e' (by simp [he'])
        have ht_ge : t.length ≤ (t.map fun e' => hammingDist e'.1 e'.2).sum := by
          clear ih he1 hL'
          induction t with
          | nil => simp
          | cons a b ihb =>
            have ha := ht1 a (by simp)
            have hb := ihb (fun e' he' => ht1 e' (by simp [he']))
            simp only [List.length_cons, List.map_cons, List.sum_cons]
            omega
        simp only [List.map_cons, List.sum_cons, List.length_cons, ih ht1]
        omega
    have hge1 : ∀ e ∈ E, 1 ≤ hammingDist e.1 e.2 := by
      intro e he
      have hne := (hE_valid e he).2.2
      by_contra h0
      have hz : hammingDist e.1 e.2 = 0 := by omega
      exact hne (hammingDist_eq_zero.mp hz)
    have hle_n : ∀ e ∈ E, hammingDist e.1 e.2 ≤ n := by
      intro e _
      calc
        hammingDist e.1 e.2 ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
        _ = n := by simp
    have hhist : ∀ (L' : List ((Fin n → Bool) × (Fin n → Bool))),
        (∀ e ∈ L', 1 ≤ hammingDist e.1 e.2 ∧ hammingDist e.1 e.2 ≤ n) →
        (L'.map fun e => hammingDist e.1 e.2 - 1).sum =
          ∑ j ∈ Finset.Icc 1 n, (j - 1) * (L'.filter fun e => hammingDist e.1 e.2 = j).length := by
      intro L' hL'
      induction L' with
      | nil => simp
      | cons e t ih =>
        have he := hL' e (by simp)
        have ht : ∀ e' ∈ t, 1 ≤ hammingDist e'.1 e'.2 ∧ hammingDist e'.1 e'.2 ≤ n :=
          fun e' he' => hL' e' (by simp [he'])
        rw [List.map_cons, List.sum_cons, ih ht]
        have hstep : ∑ j ∈ Finset.Icc 1 n, (j - 1) *
            ((e :: t).filter fun e' => hammingDist e'.1 e'.2 = j).length =
            (∑ j ∈ Finset.Icc 1 n, if j = hammingDist e.1 e.2 then j - 1 else 0) +
            ∑ j ∈ Finset.Icc 1 n, (j - 1) * (t.filter fun e' => hammingDist e'.1 e'.2 = j).length := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : j = hammingDist e.1 e.2
          · subst hj; simp; ring
          · have hj' : ¬(hammingDist e.1 e.2 = j) := Ne.symm hj
            simp [hj, hj']
        rw [hstep, Finset.sum_ite_eq' (Finset.Icc 1 n) (hammingDist e.1 e.2)]
        have hmem : hammingDist e.1 e.2 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr he
        simp [hmem]
    constructor
    · rw [hsum_eq, hsub_sum E hge1]
    · rw [hsum_eq, hhist E (fun e he => ⟨hge1 e he, hle_n e he⟩)]
  · -- Global-phase uniqueness along the spanning edge list E
    intro ψ φ hsupp hZ hH hV
    have hφ_supp : ∀ x, x ∈ S ↔ φ x ≠ 0 := by
      intro x
      rw [hsupp x]
      have hsq := hZ x
      constructor
      · intro hψx hφx
        rw [hφx, norm_zero, zero_pow (by norm_num)] at hsq
        exact hψx (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
      · intro hφx hψx
        rw [hψx, norm_zero, zero_pow (by norm_num)] at hsq
        exact hφx (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq.symm))
    rcases hS with ⟨x₀, hx₀⟩
    have hφ0 : φ x₀ ≠ 0 := (hφ_supp x₀).mp hx₀
    let u : ℂ := ψ x₀ / φ x₀
    have hu_norm : ‖u‖ = 1 := by
      have hsq := hZ x₀
      have hn : ‖ψ x₀‖ = ‖φ x₀‖ := by nlinarith [norm_nonneg (ψ x₀), norm_nonneg (φ x₀)]
      have hne : ‖φ x₀‖ ≠ 0 := norm_ne_zero_iff.mpr hφ0
      simp [u, hn, div_self hne]
    have hedge_cross : ∀ e ∈ E, star (ψ e.1) * ψ e.2 = star (φ e.1) * φ e.2 := by
      intro e he
      rcases List.mem_iff_get.mp he with ⟨idx, rfl⟩
      let L := (circuits idx).1
      let q := (circuits idx).2
      have hL := (hcirc idx).2.1
      have hfl := (hcirc idx).2.2
      let xi := evalCnotChain L (E.get idx).1
      have hcr := cross_term_eq_of_HV_eq q (applyCnotChain L ψ) (applyCnotChain L φ) xi
        ⟨hH idx xi, hH idx (flipBit q xi)⟩ ⟨hV idx xi, hV idx (flipBit q xi)⟩
      have hψ1 : applyCnotChain L ψ xi = ψ (E.get idx).1 := (gates_preserve_norm q L hL ψ).2.2.2 _
      have hφ1 : applyCnotChain L φ xi = φ (E.get idx).1 := (gates_preserve_norm q L hL φ).2.2.2 _
      have hψ2 : applyCnotChain L ψ (flipBit q xi) = ψ (E.get idx).2 := by
        rw [← hfl]; exact (gates_preserve_norm q L hL ψ).2.2.2 _
      have hφ2 : applyCnotChain L φ (flipBit q xi) = φ (E.get idx).2 := by
        rw [← hfl]; exact (gates_preserve_norm q L hL φ).2.2.2 _
      rwa [hψ1, hφ1, hψ2, hφ2] at hcr
    refine ⟨u, hu_norm, ?_⟩
    intro x
    by_cases hx : x ∈ S
    · have hpath := hE_conn x₀ hx₀ x hx
      have hbase : ψ x₀ = u * φ x₀ := (div_mul_cancel₀ _ hφ0).symm
      clear hx
      induction hpath with
      | refl => exact hbase
      | @tail b c _ hbc ih =>
        rcases hbc with hdir | hrev
        · have hbS : b ∈ S := (hE_valid (b, c) hdir).1
          exact propagate_phase_of_cross_eq hu_norm ((hφ_supp b).mp hbS) ih
            (hedge_cross (b, c) hdir)
        · have hbS : b ∈ S := (hE_valid (c, b) hrev).2.1
          have hcr := congrArg star (hedge_cross (c, b) hrev)
          simp only [star_mul', star_star] at hcr
          have hcr' : star (ψ b) * ψ c = star (φ b) * φ c := by
            simpa only [mul_comm] using hcr
          exact propagate_phase_of_cross_eq hu_norm ((hφ_supp b).mp hbS) ih hcr'
    · have h1 : ψ x = 0 := by by_contra hne; exact hx ((hsupp x).mpr hne)
      have h2 : φ x = 0 := by by_contra hne; exact hx ((hφ_supp x).mpr hne)
      simp [h1, h2]

/-! ## Section 4: Spanning Tree Existence Helper & Theorem 2.4(a)–(b) + Erratum `e002` -/

/-- General finite-graph spanning-tree extractor: any connected nonempty finite vertex set `S`
under a symmetric relation `R` admits a spanning edge list `E` of length `S.card - 1` using only
edges in `R`. -/
private lemma exists_spanning_edge_list {α : Type*} [DecidableEq α]
    (S : Finset α) (R : α → α → Prop)
    (hS : S.Nonempty)
    (hconn : ∀ x ∈ S, ∀ y ∈ S, Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ R a b) x y) :
    ∃ E : List (α × α),
      E.length = S.card - 1 ∧
      (∀ e ∈ E, e.1 ∈ S ∧ e.2 ∈ S ∧ R e.1 e.2) ∧
      (∀ x ∈ S, ∀ y ∈ S, Relation.ReflTransGen (fun a b => (a, b) ∈ E ∨ (b, a) ∈ E) x y) := by
  -- Grow a connected tree subset `T ⊆ S` from a root `r ∈ S` one edge at a time
  suffices hgrow : ∀ m : ℕ, ∀ (T : Finset α) (E : List (α × α)),
      T ⊆ S → T.Nonempty → S.card - T.card = m →
      E.length = T.card - 1 →
      (∀ e ∈ E, e.1 ∈ T ∧ e.2 ∈ T ∧ R e.1 e.2) →
      (∀ x ∈ T, ∀ y ∈ T, Relation.ReflTransGen (fun a b => (a, b) ∈ E ∨ (b, a) ∈ E) x y) →
      ∃ E' : List (α × α),
        E'.length = S.card - 1 ∧
        (∀ e ∈ E', e.1 ∈ S ∧ e.2 ∈ S ∧ R e.1 e.2) ∧
        (∀ x ∈ S, ∀ y ∈ S, Relation.ReflTransGen (fun a b => (a, b) ∈ E' ∨ (b, a) ∈ E') x y) by
    rcases hS with ⟨r, hr⟩
    exact hgrow (S.card - 1) {r} [] (Finset.singleton_subset_iff.mpr hr)
      (Finset.singleton_nonempty r) (by simp) (by simp) (by simp)
      (by intro x hx y hy; simp only [Finset.mem_singleton] at hx hy; subst hx; subst hy; exact .refl)
  intro m
  induction m with
  | zero =>
    intro T E hTS _ hm hlen hEv hEc
    have hcard_le : T.card ≤ S.card := Finset.card_le_card hTS
    have hcard_eq : T.card = S.card := by omega
    have hTeq : T = S := Finset.eq_of_subset_of_card_le hTS (le_of_eq hcard_eq.symm)
    subst hTeq
    exact ⟨E, hlen, hEv, hEc⟩
  | succ m' ih =>
    intro T E hTS hTne hm hlen hEv hEc
    -- Since T.card < S.card, there exists z ∈ S \ T; find first edge crossing from T to S \ T
    have hST_ne : (S \ T).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have hsub : S ⊆ T := Finset.sdiff_eq_empty_iff_subset.mp hempty
      have hcard : S.card ≤ T.card := Finset.card_le_card hsub
      omega
    rcases hTne with ⟨r, hrT⟩
    rcases hST_ne with ⟨z, hz⟩
    have hzS : z ∈ S := (Finset.mem_sdiff.mp hz).1
    have hz_notT : z ∉ T := (Finset.mem_sdiff.mp hz).2
    have hpath := hconn r (hTS hrT) z hzS
    -- Extract a crossing edge (a, b) with a ∈ T, b ∈ S \ T, R a b
    have hcross : ∃ a b, a ∈ T ∧ b ∈ S ∧ b ∉ T ∧ R a b := by
      clear ih hEv hEc hlen hm hz hzS
      revert hz_notT
      induction hpath with
      | refl => intro h; exact absurd hrT h
      | @tail u v _ huv ihp =>
        intro hv_notT
        by_cases huT : u ∈ T
        · exact ⟨u, v, huT, huv.2.1, hv_notT, huv.2.2⟩
        · exact ihp huT
    rcases hcross with ⟨a, b, haT, hbS, hb_notT, hRab⟩
    let T' := insert b T
    let E' := (a, b) :: E
    have hT'S : T' ⊆ S := Finset.insert_subset_iff.mpr ⟨hbS, hTS⟩
    have hT'card : T'.card = T.card + 1 := Finset.card_insert_of_notMem hb_notT
    have hTcard_pos : 1 ≤ T.card := Finset.card_pos.mpr ⟨r, hrT⟩
    have hT'conn : ∀ x ∈ T', ∀ y ∈ T',
        Relation.ReflTransGen (fun u v => (u, v) ∈ E' ∨ (v, u) ∈ E') x y := by
      have hmono : ∀ u v,
          Relation.ReflTransGen (fun p q => (p, q) ∈ E ∨ (q, p) ∈ E) u v →
          Relation.ReflTransGen (fun p q => (p, q) ∈ E' ∨ (q, p) ∈ E') u v := by
        intro u v h
        induction h with
        | refl => exact .refl
        | @tail _ _ _ hpq ihp =>
          exact ihp.tail (hpq.elim (fun h1 => Or.inl (by simp [E', h1]))
            (fun h2 => Or.inr (by simp [E', h2])))
      have hab' : Relation.ReflTransGen (fun p q => (p, q) ∈ E' ∨ (q, p) ∈ E') a b :=
        .single (Or.inl (by simp [E']))
      have hba' : Relation.ReflTransGen (fun p q => (p, q) ∈ E' ∨ (q, p) ∈ E') b a :=
        .single (Or.inr (by simp [E']))
      intro x hx y hy
      rcases Finset.mem_insert.mp hx with rfl | hxT <;>
      rcases Finset.mem_insert.mp hy with rfl | hyT
      · exact .refl
      · exact hba'.trans (hmono a y (hEc a haT y hyT))
      · exact (hmono x a (hEc x hxT a haT)).trans hab'
      · exact hmono x y (hEc x hxT y hyT)
    refine ih T' E' hT'S (Finset.insert_nonempty b T) (by omega)
      (by simp [E', hT'card]; omega) ?_ hT'conn
    intro e he
    rcases List.mem_cons.mp he with rfl | heE
    · exact ⟨Finset.mem_insert_of_mem haT, Finset.mem_insert_self b T, hRab⟩
    · have h := hEv e heE
      exact ⟨Finset.mem_insert_of_mem h.1, Finset.mem_insert_of_mem h.2.1, h.2.2⟩

/-- **Theorem 2.4(a) of arXiv:2407.20298v1 (pp. 6–7)**:
for any `n ≥ 1` and any subset `S ⊆ {0,1}^n` of cardinality `k > 2^n - n`, the induced
Hamming-distance-1 subgraph on `S` is connected, so `S` admits a spanning tree `E` of `k - 1` edges
all having Hamming weight `1` (total MST weight `k - 1`, requiring **0 CNOT gates** under Prop. 2.3). -/
public theorem thm2_4a_high_support_hamming1_connected {n : ℕ} (hn : 1 ≤ n)
    (S : Finset (Fin n → Bool)) (hcard : 2 ^ n < S.card + n) :
    (∀ x ∈ S, ∀ y ∈ S,
      Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ hammingDist a b = 1) x y) ∧
    (∃ E : List ((Fin n → Bool) × (Fin n → Bool)),
      E.length = S.card - 1 ∧
      (∀ e ∈ E, e.1 ∈ S ∧ e.2 ∈ S ∧ hammingDist e.1 e.2 = 1) ∧
      (E.map fun e => hammingDist e.1 e.2).sum = S.card - 1 ∧
      (∀ x ∈ S, ∀ y ∈ S,
        Relation.ReflTransGen (fun a b => (a, b) ∈ E ∨ (b, a) ∈ E) x y)) := by
  have hconn_main : ∀ (m : ℕ), 1 ≤ m → ∀ (A : Finset (Fin m → Bool)),
      2 ^ m < A.card + m →
      ∀ x ∈ A, ∀ y ∈ A,
        Relation.ReflTransGen (fun a b => a ∈ A ∧ b ∈ A ∧ hammingDist a b = 1) x y := by
    intro m
    induction m with
    | zero => intro h; omega
    | succ m' ih =>
      intro _ A hA
      by_cases hm0 : m' = 0
      · subst hm0
        intro x hx y hy
        by_cases hxy : x = y
        · subst hxy; exact .refl
        · refine .single ⟨hx, hy, ?_⟩
          rw [hammingDist_eq_one_iff]
          let i0 : Fin (0 + 1) := ⟨0, by omega⟩
          have hall : ∀ j : Fin (0 + 1), j = i0 := fun j => Fin.ext (by omega)
          refine ⟨i0, ?_⟩
          funext j
          rw [hall j]
          have hne : x i0 ≠ y i0 := fun heq => hxy (by funext i; rw [hall i]; exact heq)
          cases hx0 : x i0 <;> cases hy0 : y i0 <;> simp_all [flipBit]
      · have hm_pos : 1 ≤ m' := by omega
        -- Split A by the last bit `Fin.last m'` into projections A0, A1 ⊆ (Fin m' → Bool)
        let ext0 : (Fin m' → Bool) → (Fin (m' + 1) → Bool) := fun v => Fin.snoc v false
        let ext1 : (Fin m' → Bool) → (Fin (m' + 1) → Bool) := fun v => Fin.snoc v true
        let proj : (Fin (m' + 1) → Bool) → (Fin m' → Bool) := fun x i => x i.castSucc
        have hext0_inj : Function.Injective ext0 := by
          intro v w h; funext i
          have := congrFun h i.castSucc
          simpa [ext0] using this
        have hext1_inj : Function.Injective ext1 := by
          intro v w h; funext i
          have := congrFun h i.castSucc
          simpa [ext1] using this
        have hproj_ext0 : ∀ v, proj (ext0 v) = v := fun v => by funext i; simp [proj, ext0]
        have hproj_ext1 : ∀ v, proj (ext1 v) = v := fun v => by funext i; simp [proj, ext1]
        have hext_bridge : ∀ v, hammingDist (ext0 v) (ext1 v) = 1 := by
          intro v
          rw [hammingDist_eq_one_iff]
          refine ⟨Fin.last m', ?_⟩
          funext j
          refine Fin.lastCases ?_ ?_ j
          · simp [ext0, ext1, flipBit]
          · intro i; simp [ext0, ext1, flipBit, Fin.castSucc_ne_last]
        have hext0_dist : ∀ v w, hammingDist (ext0 v) (ext0 w) = hammingDist v w := by
          intro v w
          unfold hammingDist
          refine Finset.card_bij (fun j hj => ⟨j.val, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            by_contra hge
            have hjl : j = Fin.last m' := Fin.ext (by have := j.isLt; simp [Fin.last]; omega)
            subst hjl; simp [ext0] at hj⟩) ?_ ?_ ?_
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            have hjlt : j.val < m' := by
              by_contra hge
              have hjl : j = Fin.last m' := Fin.ext (by have := j.isLt; simp [Fin.last]; omega)
              subst hjl; simp [ext0] at hj
            have hsnoc : ∀ u : Fin m' → Bool, ext0 u j = u ⟨j.val, hjlt⟩ := fun u =>
              congrFun (hproj_ext0 u) ⟨j.val, hjlt⟩
            rwa [hsnoc v, hsnoc w] at hj
          · intro j₁ _ j₂ _ heq
            exact Fin.ext (congrArg (Fin.val : Fin m' → ℕ) heq)
          · intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            refine ⟨i.castSucc, ?_, Fin.ext rfl⟩
            simp [ext0, hi]
        have hext1_dist : ∀ v w, hammingDist (ext1 v) (ext1 w) = hammingDist v w := by
          intro v w
          unfold hammingDist
          refine Finset.card_bij (fun j hj => ⟨j.val, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            by_contra hge
            have hjl : j = Fin.last m' := Fin.ext (by have := j.isLt; simp [Fin.last]; omega)
            subst hjl; simp [ext1] at hj⟩) ?_ ?_ ?_
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            have hjlt : j.val < m' := by
              by_contra hge
              have hjl : j = Fin.last m' := Fin.ext (by have := j.isLt; simp [Fin.last]; omega)
              subst hjl; simp [ext1] at hj
            have hsnoc : ∀ u : Fin m' → Bool, ext1 u j = u ⟨j.val, hjlt⟩ := fun u =>
              congrFun (hproj_ext1 u) ⟨j.val, hjlt⟩
            rwa [hsnoc v, hsnoc w] at hj
          · intro j₁ _ j₂ _ heq
            exact Fin.ext (congrArg (Fin.val : Fin m' → ℕ) heq)
          · intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            refine ⟨i.castSucc, ?_, Fin.ext rfl⟩
            simp [ext1, hi]
        let A0 : Finset (Fin m' → Bool) := Finset.univ.filter fun v => ext0 v ∈ A
        let A1 : Finset (Fin m' → Bool) := Finset.univ.filter fun v => ext1 v ∈ A
        have hA_split : A.card = A0.card + A1.card := by
          have hpart := (Finset.card_filter_add_card_filter_not (s := A)
            (p := fun x : Fin (m' + 1) → Bool => x (Fin.last m') = false)).symm
          rw [hpart]
          congr 1
          · refine Finset.card_bij (fun x _ => proj x) ?_ ?_ ?_
            · intro x hx
              simp only [Finset.mem_filter] at hx
              simp only [A0, Finset.mem_filter, Finset.mem_univ, true_and]
              have hx_eq : ext0 (proj x) = x := by
                funext j
                refine Fin.lastCases ?_ (fun i => by simp [ext0, proj]) j
                simp [ext0, hx.2]
              rw [hx_eq]; exact hx.1
            · intro x₁ hx₁ x₂ hx₂ heq
              simp only [Finset.mem_filter] at hx₁ hx₂
              funext j
              refine Fin.lastCases ?_ (fun i => congrFun heq i) j
              rw [hx₁.2, hx₂.2]
            · intro v hv
              simp only [A0, Finset.mem_filter, Finset.mem_univ, true_and] at hv
              exact ⟨ext0 v, by simp [hv, ext0], hproj_ext0 v⟩
          · refine Finset.card_bij (fun x _ => proj x) ?_ ?_ ?_
            · intro x hx
              simp only [Finset.mem_filter] at hx
              simp only [A1, Finset.mem_filter, Finset.mem_univ, true_and]
              have hx_t : x (Fin.last m') = true := by cases h : x (Fin.last m') <;> simp_all
              have hx_eq : ext1 (proj x) = x := by
                funext j
                refine Fin.lastCases ?_ (fun i => by simp [ext1, proj]) j
                simp [ext1, hx_t]
              rw [hx_eq]; exact hx.1
            · intro x₁ hx₁ x₂ hx₂ heq
              simp only [Finset.mem_filter] at hx₁ hx₂
              have h1 : x₁ (Fin.last m') = true := by cases h : x₁ (Fin.last m') <;> simp_all
              have h2 : x₂ (Fin.last m') = true := by cases h : x₂ (Fin.last m') <;> simp_all
              funext j
              refine Fin.lastCases ?_ (fun i => congrFun heq i) j
              rw [h1, h2]
            · intro v hv
              simp only [A1, Finset.mem_filter, Finset.mem_univ, true_and] at hv
              exact ⟨ext1 v, by simp [hv, ext1], hproj_ext1 v⟩
        have hlift0 : ∀ v w,
            Relation.ReflTransGen (fun a b => a ∈ A0 ∧ b ∈ A0 ∧ hammingDist a b = 1) v w →
            Relation.ReflTransGen (fun a b => a ∈ A ∧ b ∈ A ∧ hammingDist a b = 1) (ext0 v) (ext0 w) := by
          intro v w h
          induction h with
          | refl => exact .refl
          | @tail b c _ hbc ihp =>
            refine ihp.tail ⟨(Finset.mem_filter.mp hbc.1).2, (Finset.mem_filter.mp hbc.2.1).2, ?_⟩
            rw [hext0_dist]; exact hbc.2.2
        have hlift1 : ∀ v w,
            Relation.ReflTransGen (fun a b => a ∈ A1 ∧ b ∈ A1 ∧ hammingDist a b = 1) v w →
            Relation.ReflTransGen (fun a b => a ∈ A ∧ b ∈ A ∧ hammingDist a b = 1) (ext1 v) (ext1 w) := by
          intro v w h
          induction h with
          | refl => exact .refl
          | @tail b c _ hbc ihp =>
            refine ihp.tail ⟨(Finset.mem_filter.mp hbc.1).2, (Finset.mem_filter.mp hbc.2.1).2, ?_⟩
            rw [hext1_dist]; exact hbc.2.2
        have hcard_univ : (Finset.univ : Finset (Fin m' → Bool)).card = 2 ^ m' := by
          simp
        have hA0_le : A0.card ≤ 2 ^ m' := hcard_univ ▸ Finset.card_le_univ A0
        have hA1_le : A1.card ≤ 2 ^ m' := hcard_univ ▸ Finset.card_le_univ A1
        have hpow_succ : 2 ^ (m' + 1) = 2 ^ m' + 2 ^ m' := by ring
        have h2m_gt_m : m' < 2 ^ m' := Nat.lt_two_pow_self
        -- Helper: decompose any x ∈ A as ext0 (proj x) or ext1 (proj x)
        have hdecomp : ∀ x ∈ A, (x = ext0 (proj x) ∧ proj x ∈ A0) ∨ (x = ext1 (proj x) ∧ proj x ∈ A1) := by
          intro x hx
          cases hlast : x (Fin.last m')
          · left
            have heq : x = ext0 (proj x) := by
              funext j; refine Fin.lastCases ?_ (fun i => by simp [ext0, proj]) j
              simp [ext0, hlast]
            exact ⟨heq, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq ▸ hx⟩⟩
          · right
            have heq : x = ext1 (proj x) := by
              funext j; refine Fin.lastCases ?_ (fun i => by simp [ext1, proj]) j
              simp [ext1, hlast]
            exact ⟨heq, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq ▸ hx⟩⟩
        -- Case split: either one side is full (= 2^m'), or both sides satisfy IH and share a bridge
        by_cases hfull0 : A0.card = 2 ^ m'
        · have hA0_all : ∀ v, v ∈ A0 := by
            have hEq : A0 = Finset.univ :=
              Finset.eq_univ_of_card A0 (by rw [hfull0, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin])
            intro v; rw [hEq]; exact Finset.mem_univ v
          have hA0_conn := ih hm_pos A0 (by omega)
          intro x hx y hy
          have hto0 : ∀ z ∈ A, Relation.ReflTransGen (fun a b => a ∈ A ∧ b ∈ A ∧ hammingDist a b = 1)
              z (ext0 (proj z)) ∧
              Relation.ReflTransGen (fun a b => a ∈ A ∧ b ∈ A ∧ hammingDist a b = 1)
              (ext0 (proj z)) z := by
            intro z hz
            rcases hdecomp z hz with ⟨heq, _⟩ | ⟨heq, _⟩
            · rw [← heq]; exact ⟨.refl, .refl⟩
            · have h0in : ext0 (proj z) ∈ A := (Finset.mem_filter.mp (hA0_all (proj z))).2
              have hbr : hammingDist (ext0 (proj z)) z = 1 :=
                (congrArg (hammingDist (ext0 (proj z))) heq).trans (hext_bridge (proj z))
              exact ⟨.single ⟨hz, h0in, by rw [hammingDist_symm]; exact hbr⟩,
                     .single ⟨h0in, hz, hbr⟩⟩
          exact (hto0 x hx).1.trans ((hlift0 _ _ (hA0_conn _ (hA0_all _) _ (hA0_all _))).trans (hto0 y hy).2)
        · by_cases hfull1 : A1.card = 2 ^ m'
          · have hA1_all : ∀ v, v ∈ A1 := by
              have hEq : A1 = Finset.univ :=
                Finset.eq_univ_of_card A1 (by rw [hfull1, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin])
              intro v; rw [hEq]; exact Finset.mem_univ v
            have hA1_conn := ih hm_pos A1 (by omega)
            intro x hx y hy
            have hto1 : ∀ z ∈ A, Relation.ReflTransGen (fun a b => a ∈ A ∧ b ∈ A ∧ hammingDist a b = 1)
                z (ext1 (proj z)) ∧
                Relation.ReflTransGen (fun a b => a ∈ A ∧ b ∈ A ∧ hammingDist a b = 1)
                (ext1 (proj z)) z := by
              intro z hz
              rcases hdecomp z hz with ⟨heq, _⟩ | ⟨heq, _⟩
              · have h1in : ext1 (proj z) ∈ A := (Finset.mem_filter.mp (hA1_all (proj z))).2
                have hbr : hammingDist z (ext1 (proj z)) = 1 :=
                  (congrArg (fun a => hammingDist a (ext1 (proj z))) heq).trans (hext_bridge (proj z))
                exact ⟨.single ⟨hz, h1in, hbr⟩,
                       .single ⟨h1in, hz, by rw [hammingDist_symm]; exact hbr⟩⟩
              · rw [← heq]; exact ⟨.refl, .refl⟩
            exact (hto1 x hx).1.trans ((hlift1 _ _ (hA1_conn _ (hA1_all _) _ (hA1_all _))).trans (hto1 y hy).2)
          · -- Both sides strictly < 2^m', so both satisfy > 2^m' - m' and their sum > 2^m'
            have hA0_gt : 2 ^ m' < A0.card + m' := by omega
            have hA1_gt : 2 ^ m' < A1.card + m' := by omega
            have hA0_conn := ih hm_pos A0 hA0_gt
            have hA1_conn := ih hm_pos A1 hA1_gt
            have hbridge : ∃ v, v ∈ A0 ∧ v ∈ A1 := by
              have hinter : 0 < (A0 ∩ A1).card := by
                have hunion : (A0 ∪ A1).card ≤ 2 ^ m' := hcard_univ ▸ Finset.card_le_univ _
                have hadd := Finset.card_union_add_card_inter A0 A1
                omega
              rcases Finset.card_pos.mp hinter with ⟨v, hv⟩
              exact ⟨v, (Finset.mem_inter.mp hv).1, (Finset.mem_inter.mp hv).2⟩
            rcases hbridge with ⟨v, hv0, hv1⟩
            have hv0A : ext0 v ∈ A := (Finset.mem_filter.mp hv0).2
            have hv1A : ext1 v ∈ A := (Finset.mem_filter.mp hv1).2
            have h01 : Relation.ReflTransGen (fun a b => a ∈ A ∧ b ∈ A ∧ hammingDist a b = 1)
                (ext0 v) (ext1 v) := .single ⟨hv0A, hv1A, hext_bridge v⟩
            have h10 : Relation.ReflTransGen (fun a b => a ∈ A ∧ b ∈ A ∧ hammingDist a b = 1)
                (ext1 v) (ext0 v) := .single ⟨hv1A, hv0A, by rw [hammingDist_symm]; exact hext_bridge v⟩
            intro x hx y hy
            rcases hdecomp x hx with ⟨hx0, hpx0⟩ | ⟨hx1, hpx1⟩ <;>
            rcases hdecomp y hy with ⟨hy0, hpy0⟩ | ⟨hy1, hpy1⟩
            · rw [hx0, hy0]; exact hlift0 _ _ (hA0_conn _ hpx0 _ hpy0)
            · rw [hx0, hy1]
              exact (hlift0 _ _ (hA0_conn _ hpx0 v hv0)).trans (h01.trans (hlift1 _ _ (hA1_conn v hv1 _ hpy1)))
            · rw [hx1, hy0]
              exact (hlift1 _ _ (hA1_conn _ hpx1 v hv1)).trans (h10.trans (hlift0 _ _ (hA0_conn v hv0 _ hpy0)))
            · rw [hx1, hy1]; exact hlift1 _ _ (hA1_conn _ hpx1 _ hpy1)
  have hconn := hconn_main n hn S hcard
  have hS_ne : S.Nonempty := by
    have h2 : n < 2 ^ n := Nat.lt_two_pow_self
    exact Finset.card_pos.mp (by omega)
  rcases exists_spanning_edge_list S (fun a b => hammingDist a b = 1) hS_ne hconn with
    ⟨E, hlen, hEv, hEc⟩
  refine ⟨hconn, E, hlen, hEv, ?_, hEc⟩
  have hones : ∀ e ∈ E, hammingDist e.1 e.2 = 1 := fun e he => (hEv e he).2.2
  have hsum_ones : ∀ L : List ((Fin n → Bool) × (Fin n → Bool)),
      (∀ e ∈ L, hammingDist e.1 e.2 = 1) →
      (L.map fun e => hammingDist e.1 e.2).sum = L.length := by
    intro L
    induction L with
    | nil => simp
    | cons a b ih =>
      intro h
      simp only [List.map_cons, List.sum_cons, List.length_cons,
        h a (by simp), ih (fun e he => h e (by simp [he]))]
      omega
  rw [hsum_ones E hones, hlen]

/-- **Theorem 2.4(b) of arXiv:2407.20298v1 (pp. 6–7) & Confirmed Erratum `e002` (p. 6)**:
for any `3 ≤ k ≤ n` with `n = k * q + r` (`q = n / k ≥ 1`, `r = n % k < k`), the explicit
disjoint-block `k`-vertex family `ℓ_0, …, ℓ_{k-1} ∈ {0,1}^n` (with `ℓ_j` having `q` ones on
`[jq, (j+1)q)` for `j < k - 1`, and `ℓ_{k-1}` having `q + r` ones on `[(k-1)q, n)`, correcting
the paper's `(q-1)k` typo) satisfies:
1. `|S| = k`, `h(ℓ_u, ℓ_v) = 2q` for `u ≠ v < k - 1`, and `h(ℓ_u, ℓ_{k-1}) = 2q + r` for `u < k - 1`;
2. Every spanning edge list `E` of `k - 1` edges connecting `S` has total weight `≥ 2q(k - 1) + r`;
3. There exists a spanning tree `E*` of `k - 1` edges (`k - 2` of weight `2q`, `1` of weight `2q + r`)
   achieving exact MST weight `2q(k - 1) + r`;
4. **Confirmed Erratum `e002`**: under Prop. 2.3, the exact CNOT gate count for `E*` is
   `2(weight(E*) - (k - 1)) = 4(k - 1)q - 2(k - 1) + 2r`, which is strictly less than the paper's
   p. 6 lower-bound claim `4(k - 1)q` whenever `r < k - 1` (e.g., at `n = k = 3`: `4 < 8`). -/
public theorem thm2_4b_worst_case_mst_and_erratum_e002 {n k : ℕ} (hk : 3 ≤ k) (hkn : k ≤ n) :
    let q := n / k
    let r := n % k
    let ℓ : Fin k → (Fin n → Bool) := fun j i =>
      if j.val < k - 1 then decide (j.val * q ≤ i.val ∧ i.val < (j.val + 1) * q)
      else decide ((k - 1) * q ≤ i.val)
    let S : Finset (Fin n → Bool) := Finset.univ.image ℓ
    S.card = k ∧
    (∀ u v : Fin k, u ≠ v → u.val < k - 1 → v.val < k - 1 → hammingDist (ℓ u) (ℓ v) = 2 * q) ∧
    (∀ u : Fin k, u.val < k - 1 → hammingDist (ℓ u) (ℓ ⟨k - 1, by omega⟩) = 2 * q + r) ∧
    (∀ E : List ((Fin n → Bool) × (Fin n → Bool)),
      E.length = k - 1 →
      (∀ e ∈ E, e.1 ∈ S ∧ e.2 ∈ S ∧ e.1 ≠ e.2) →
      (∀ x ∈ S, ∀ y ∈ S, Relation.ReflTransGen (fun a b => (a, b) ∈ E ∨ (b, a) ∈ E) x y) →
      2 * q * (k - 1) + r ≤ (E.map fun e => hammingDist e.1 e.2).sum) ∧
    (∃ E : List ((Fin n → Bool) × (Fin n → Bool)),
      E.length = k - 1 ∧
      (∀ e ∈ E, e.1 ∈ S ∧ e.2 ∈ S ∧ e.1 ≠ e.2) ∧
      (∀ x ∈ S, ∀ y ∈ S, Relation.ReflTransGen (fun a b => (a, b) ∈ E ∨ (b, a) ∈ E) x y) ∧
      (E.map fun e => hammingDist e.1 e.2).sum = 2 * q * (k - 1) + r ∧
      (r < k - 1 → 2 * ((E.map fun e => hammingDist e.1 e.2).sum - E.length) < 4 * (k - 1) * q)) := by
  intro q r ℓ S
  have hqr : k * q + r = n := Nat.div_add_mod n k
  have hq_pos : 1 ≤ q := Nat.div_pos hkn (by omega)
  have hr_lt : r < k := Nat.mod_lt n (by omega)
  have hkq_le : (k - 1) * q + (q + r) = n := by
    have : (k - 1) * q + q = k * q := by
      cases k with | zero => omega | succ k' => simp [Nat.succ_mul]
    omega
  -- Helper: cardinality of an interval [a, b) inside Fin n
  have hcard_Ico : ∀ a b : ℕ, a ≤ b → b ≤ n →
      (Finset.univ.filter fun i : Fin n => a ≤ i.val ∧ i.val < b).card = b - a := by
    intro a b hab hbn
    have hbij : (Finset.univ.filter fun i : Fin n => a ≤ i.val ∧ i.val < b).card =
        (Finset.Ico a b).card := by
      refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_Ico.mpr hi
      · intro i₁ _ i₂ _ h; exact Fin.ext h
      · intro m hm
        rcases Finset.mem_Ico.mp hm with ⟨hma, hmb⟩
        exact ⟨⟨m, by omega⟩, by simp [hma, hmb], rfl⟩
    rw [hbij, Nat.card_Ico]
  -- Support of each ℓ j
  have hsupp_lt : ∀ u : Fin k, u.val < k - 1 →
      (Finset.univ.filter fun i : Fin n => ℓ u i = true).card = q := by
    intro u hu
    have h1 : (Finset.univ.filter fun i : Fin n => ℓ u i = true) =
        Finset.univ.filter fun i : Fin n => u.val * q ≤ i.val ∧ i.val < (u.val + 1) * q := by
      ext i; simp [ℓ, hu]
    rw [h1, hcard_Ico (u.val * q) ((u.val + 1) * q) (by nlinarith)
      (by have : (u.val + 1) * q ≤ (k - 1) * q := Nat.mul_le_mul_right q (by omega); omega)]
    have : (u.val + 1) * q - u.val * q = q := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    exact this
  have hsupp_last : (Finset.univ.filter fun i : Fin n => ℓ ⟨k - 1, by omega⟩ i = true).card = q + r := by
    have h1 : (Finset.univ.filter fun i : Fin n => ℓ ⟨k - 1, by omega⟩ i = true) =
        Finset.univ.filter fun i : Fin n => (k - 1) * q ≤ i.val ∧ i.val < n := by
      ext i; simp [ℓ]
    rw [h1, hcard_Ico ((k - 1) * q) n (by omega) le_rfl]
    omega
  -- Pairwise disjointness of supports of ℓ u and ℓ v for u ≠ v
  have hdisj : ∀ u v : Fin k, u ≠ v → ∀ i : Fin n, ¬(ℓ u i = true ∧ ℓ v i = true) := by
    intro u v huv i ⟨hu, hv⟩
    by_cases hu1 : u.val < k - 1 <;> by_cases hv1 : v.val < k - 1
    · simp only [ℓ, hu1, hv1, ↓reduceIte, decide_eq_true_eq] at hu hv
      have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (u.val + 1) * q ≤ v.val * q := Nat.mul_le_mul_right q (by omega)
        omega
      · have : (v.val + 1) * q ≤ u.val * q := Nat.mul_le_mul_right q (by omega)
        omega
    · simp only [ℓ, hu1, hv1, ↓reduceIte, decide_eq_true_eq] at hu hv
      have : (u.val + 1) * q ≤ (k - 1) * q := Nat.mul_le_mul_right q (by omega)
      omega
    · simp only [ℓ, hu1, hv1, ↓reduceIte, decide_eq_true_eq] at hu hv
      have : (v.val + 1) * q ≤ (k - 1) * q := Nat.mul_le_mul_right q (by omega)
      omega
    · exact huv (Fin.ext (by omega))
  -- For disjoint-support bitstrings, hammingDist = card(supp u) + card(supp v)
  have hdist_disj : ∀ u v : Fin k, u ≠ v →
      hammingDist (ℓ u) (ℓ v) =
        (Finset.univ.filter fun i : Fin n => ℓ u i = true).card +
        (Finset.univ.filter fun i : Fin n => ℓ v i = true).card := by
    intro u v huv
    unfold hammingDist
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      have hnot := hdisj u v huv i
      cases h1 : ℓ u i <;> cases h2 : ℓ v i <;> simp_all
    · rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
      exact hdisj u v huv i ⟨hi1, hi2⟩
  have hdist_uu : ∀ u v : Fin k, u ≠ v → u.val < k - 1 → v.val < k - 1 →
      hammingDist (ℓ u) (ℓ v) = 2 * q := by
    intro u v huv hu hv
    rw [hdist_disj u v huv, hsupp_lt u hu, hsupp_lt v hv]; ring
  have hdist_ulast : ∀ u : Fin k, u.val < k - 1 →
      hammingDist (ℓ u) (ℓ ⟨k - 1, by omega⟩) = 2 * q + r := by
    intro u hu
    have hne : u ≠ ⟨k - 1, by omega⟩ := fun h => by
      have := congrArg Fin.val h; simp at this; omega
    rw [hdist_disj u ⟨k - 1, by omega⟩ hne, hsupp_lt u hu, hsupp_last]; ring
  have hℓ_inj : Function.Injective ℓ := by
    intro u v heq
    by_contra hne
    have hd := hdist_disj u v hne
    have h0 : hammingDist (ℓ u) (ℓ v) = 0 := by rw [heq, hammingDist_self]
    rw [h0] at hd
    by_cases hu : u.val < k - 1
    · rw [hsupp_lt u hu] at hd; omega
    · have hueq : u = ⟨k - 1, by omega⟩ := Fin.ext (by simp; omega)
      rw [hueq, hsupp_last] at hd; omega
  have hS_card : S.card = k := by
    rw [Finset.card_image_of_injective _ hℓ_inj, Finset.card_fin]
  have hge_2q : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2 * q ≤ hammingDist x y := by
    intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨v, _, rfl⟩
    have huv : u ≠ v := fun h => hxy (congrArg ℓ h)
    by_cases hu : u.val < k - 1 <;> by_cases hv : v.val < k - 1
    · rw [hdist_uu u v huv hu hv]
    · have hveq : v = ⟨k - 1, by omega⟩ := Fin.ext (by simp; omega)
      rw [hveq, hdist_ulast u hu]; omega
    · have hueq : u = ⟨k - 1, by omega⟩ := Fin.ext (by simp; omega)
      rw [hueq, hammingDist_symm, hdist_ulast v hv]; omega
    · exact absurd (Fin.ext (by omega)) huv
  have hlast_dist : ∀ x ∈ S, x ≠ ℓ ⟨k - 1, by omega⟩ →
      hammingDist x (ℓ ⟨k - 1, by omega⟩) = 2 * q + r := by
    intro x hx hne
    rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
    have hu : u.val < k - 1 := by
      by_contra hge
      exact hne (congrArg ℓ (Fin.ext (by simp; omega)))
    exact hdist_ulast u hu
  refine ⟨hS_card, hdist_uu, hdist_ulast, ?_, ?_⟩
  · -- Lower bound for every spanning edge list of length k - 1
    intro E hlen hEv hEc
    let lastV := ℓ ⟨k - 1, by omega⟩
    let v0 := ℓ ⟨0, by omega⟩
    have hlast_mem : lastV ∈ S := Finset.mem_image_of_mem ℓ (Finset.mem_univ _)
    have hv0_mem : v0 ∈ S := Finset.mem_image_of_mem ℓ (Finset.mem_univ _)
    have hne0 : v0 ≠ lastV := fun h => by
      have := congrArg Fin.val (hℓ_inj h); simp at this; omega
    -- Connectedness from v0 to lastV implies at least one edge of E touches lastV
    have hex_touch : ∃ e ∈ E, e.1 = lastV ∨ e.2 = lastV := by
      have hpath := hEc v0 hv0_mem lastV hlast_mem
      generalize htarget : lastV = y at hpath
      cases hpath with
      | refl => exact absurd htarget.symm hne0
      | @tail b _ _ hbl =>
        subst htarget
        rcases hbl with h1 | h2
        · exact ⟨(b, lastV), h1, Or.inr rfl⟩
        · exact ⟨(lastV, b), h2, Or.inl rfl⟩
    rcases hex_touch with ⟨e₀, he₀, htouch⟩
    have he₀_wt : hammingDist e₀.1 e₀.2 = 2 * q + r := by
      have hv := hEv e₀ he₀
      rcases htouch with h1 | h2
      · rw [h1, hammingDist_symm]
        dsimp only [lastV] at h1 ⊢
        exact hlast_dist e₀.2 hv.2.1 (by rw [← h1]; exact hv.2.2.symm)
      · rw [h2]
        dsimp only [lastV] at h2 ⊢
        exact hlast_dist e₀.1 hv.1 (by rw [← h2]; exact hv.2.2)
    rcases List.append_of_mem he₀ with ⟨L₁, L₂, rfl⟩
    have hsum_ge : ∀ L' : List ((Fin n → Bool) × (Fin n → Bool)),
        (∀ e ∈ L', e.1 ∈ S ∧ e.2 ∈ S ∧ e.1 ≠ e.2) →
        2 * q * L'.length ≤ (L'.map fun e => hammingDist e.1 e.2).sum := by
      intro L' hL'
      induction L' with
      | nil => simp
      | cons e t ih =>
        have he := hL' e (by simp)
        have h1 := hge_2q e.1 he.1 e.2 he.2.1 he.2.2
        have h2 := ih (fun e' he' => hL' e' (by simp [he']))
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        nlinarith
    have h1 := hsum_ge L₁ (fun e he => hEv e (by simp [he]))
    have h2 := hsum_ge L₂ (fun e he => hEv e (by simp [he]))
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, he₀_wt]
    simp only [List.length_append, List.length_cons] at hlen
    nlinarith
  · -- Explicit star spanning tree centered at ℓ 0 achieving 2q(k - 1) + r
    let E : List ((Fin n → Bool) × (Fin n → Bool)) :=
      (List.finRange (k - 1)).map fun j => (ℓ ⟨0, by omega⟩, ℓ ⟨j.val + 1, by omega⟩)
    have hE_len : E.length = k - 1 := by simp [E]
    have hE_val : ∀ e ∈ E, e.1 ∈ S ∧ e.2 ∈ S ∧ e.1 ≠ e.2 := by
      intro e he
      simp only [E, List.mem_map] at he
      rcases he with ⟨j, _, rfl⟩
      refine ⟨Finset.mem_image_of_mem ℓ (Finset.mem_univ _),
              Finset.mem_image_of_mem ℓ (Finset.mem_univ _), ?_⟩
      intro h; have := congrArg Fin.val (hℓ_inj h); simp at this
    have hE_conn : ∀ x ∈ S, ∀ y ∈ S,
        Relation.ReflTransGen (fun a b => (a, b) ∈ E ∨ (b, a) ∈ E) x y := by
      have hto0 : ∀ u : Fin k,
          Relation.ReflTransGen (fun a b => (a, b) ∈ E ∨ (b, a) ∈ E) (ℓ ⟨0, by omega⟩) (ℓ u) ∧
          Relation.ReflTransGen (fun a b => (a, b) ∈ E ∨ (b, a) ∈ E) (ℓ u) (ℓ ⟨0, by omega⟩) := by
        intro u
        by_cases hu0 : u.val = 0
        · have heq : u = ⟨0, by omega⟩ := Fin.ext hu0
          rw [heq]; exact ⟨.refl, .refl⟩
        · have hmem : (ℓ ⟨0, by omega⟩, ℓ u) ∈ E := by
            simp only [E, List.mem_map]
            refine ⟨⟨u.val - 1, by omega⟩, List.mem_finRange _, ?_⟩
            congr 1; congr 1; exact Fin.ext (by simp; omega)
          exact ⟨.single (Or.inl hmem), .single (Or.inr hmem)⟩
      intro x hx y hy
      rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨v, _, rfl⟩
      exact (hto0 u).2.trans (hto0 v).1
    have hE_wt : (E.map fun e => hammingDist e.1 e.2).sum = 2 * q * (k - 1) + r := by
      have hmap : (E.map fun e => hammingDist e.1 e.2) =
          (List.finRange (k - 1)).map fun j =>
            if j.val + 1 < k - 1 then 2 * q else 2 * q + r := by
        simp only [E, List.map_map]
        refine List.map_congr_left fun j _ => ?_
        dsimp only [Function.comp_apply]
        by_cases hj : j.val + 1 < k - 1
        · simp only [hj, ↓reduceIte]
          exact hdist_uu ⟨0, by omega⟩ ⟨j.val + 1, by omega⟩
            (fun h => by have := congrArg Fin.val h; simp at this) (by simp; omega) (by simp; omega)
        · simp only [hj, ↓reduceIte]
          have heq : (⟨j.val + 1, by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ := Fin.ext (by simp; omega)
          rw [heq]
          exact hdist_ulast ⟨0, by omega⟩ (by simp; omega)
      rw [hmap]
      have hfin_sum : ((List.finRange (k - 1)).map fun j =>
          if j.val + 1 < k - 1 then 2 * q else 2 * q + r).sum =
          ∑ j : Fin (k - 1), (if j.val + 1 < k - 1 then 2 * q else 2 * q + r) := by
        rw [← Fin.sum_univ_def]
      rw [hfin_sum]
      have hsplit : (∑ j : Fin (k - 1), if j.val + 1 < k - 1 then 2 * q else 2 * q + r) =
          (∑ _j : Fin (k - 1), 2 * q) +
          ∑ j : Fin (k - 1), if j.val = k - 2 then r else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j.val + 1 < k - 1
        · have hj2 : j.val ≠ k - 2 := by omega
          simp only [hj, hj2, ↓reduceIte, add_zero]
        · have hj2 : j.val = k - 2 := by omega
          simp only [hj, ↓reduceIte]
          simp only [hj2, ↓reduceIte]
      rw [hsplit, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have hr_term : (∑ j : Fin (k - 1), if j.val = k - 2 then r else 0) = r := by
        have hconv : (∑ j : Fin (k - 1), if j.val = k - 2 then r else 0) =
            ∑ j : Fin (k - 1), if j = ⟨k - 2, by omega⟩ then r else 0 :=
          Finset.sum_congr rfl fun j _ => by
            by_cases h : j.val = k - 2
            · have heq : j = ⟨k - 2, by omega⟩ := Fin.ext h
              simp only [h, ↓reduceIte]
              simp only [heq, ↓reduceIte]
            · have hne : j ≠ ⟨k - 2, by omega⟩ := fun heq => h (congrArg Fin.val heq)
              simp only [h, hne, ↓reduceIte]
        rw [hconv, Finset.sum_ite_eq']
        simp
      rw [hr_term]; ring
    refine ⟨E, hE_len, hE_val, hE_conn, hE_wt, ?_⟩
    intro hr_lt'
    rw [hE_wt, hE_len]
    have hmul_eq : 2 * q * (k - 1) = 2 * (k - 1) * q := by ring
    have h4_eq : 4 * (k - 1) * q = 2 * (2 * q * (k - 1)) := by ring
    have hle : k - 1 ≤ 2 * q * (k - 1) := by nlinarith
    omega

/-! ## Section 5: Proposition 2.5 — Hamming Sphere-Packing Bound & Binary Hamming Code Attainment -/

/-- Cardinality of the Hamming ball of radius `t` in `{0,1}^n`:
`|{x : Fin n → Bool | h(c, x) ≤ t}| = ∑_{j=0}^t C(n, j)`. -/
public theorem hammingBall_card {n : ℕ} (c : Fin n → Bool) (t : ℕ) :
    (Finset.univ.filter fun x : Fin n → Bool => hammingDist c x ≤ t).card =
      ∑ j ∈ Finset.range (t + 1), n.choose j := by
  -- Bijection x ↦ diffSet(c, x) onto {A : Finset (Fin n) | A.card ≤ t}
  have hbij : (Finset.univ.filter fun x : Fin n → Bool => hammingDist c x ≤ t).card =
      ((Finset.univ : Finset (Finset (Fin n))).filter fun A => A.card ≤ t).card := by
    refine Finset.card_bij (fun x _ => Finset.univ.filter fun k => c k ≠ x k) ?_ ?_ ?_
    · intro x hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      exact (Finset.mem_filter.mp hx).2
    · intro x₁ _ x₂ _ heq
      funext k
      have hk := Finset.ext_iff.mp heq k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      cases hc : c k <;> cases h1 : x₁ k <;> cases h2 : x₂ k <;> simp_all
    · intro A hA
      have hAcard : A.card ≤ t := (Finset.mem_filter.mp hA).2
      let x : Fin n → Bool := fun k => if k ∈ A then !c k else c k
      have hdiff : (Finset.univ.filter fun k => c k ≠ x k) = A := by
        ext k; by_cases hk : k ∈ A <;> simp [x, hk]
      refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hdiff⟩
      simpa [hammingDist, hdiff] using hAcard
  rw [hbij]
  have hpart : ((Finset.univ : Finset (Finset (Fin n))).filter fun A => A.card ≤ t) =
      (Finset.range (t + 1)).biUnion (fun j => Finset.powersetCard j (Finset.univ : Finset (Fin n))) := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ]
    constructor
    · intro h; exact ⟨A.card, by omega, rfl⟩
    · rintro ⟨j, hj, hcard⟩; omega
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun j _ => by simp [Finset.card_powersetCard]
  · intro i _ j _ hij
    show Disjoint _ _
    rw [Finset.disjoint_left]
    intro A hi hj
    rw [Finset.mem_powersetCard] at hi hj
    exact hij (hi.2.symm.trans hj.2)

/-- **Proposition 2.5 (Part 1, Sphere-Packing Bound & MST Lower Bound, p. 8)**:
for any subset `S ⊆ {0,1}^n` of cardinality `k` with minimum pairwise Hamming distance `≥ d`
(`d ≥ 1`), setting `t = (d - 1) / 2`:
1. `k · (∑_{j=0}^t C(n, j)) ≤ 2^n` (Hamming bound);
2. Every spanning edge list `E` of `k - 1` distinct edges in `S` has total Hamming weight `≥ d(k - 1)`. -/
public theorem prop2_5_hamming_bound {n d : ℕ} (S : Finset (Fin n → Bool))
    (hmin : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → d ≤ hammingDist x y) :
    S.card * (∑ j ∈ Finset.range ((d - 1) / 2 + 1), n.choose j) ≤ 2 ^ n ∧
    (∀ E : List ((Fin n → Bool) × (Fin n → Bool)),
      E.length = S.card - 1 →
      (∀ e ∈ E, e.1 ∈ S ∧ e.2 ∈ S ∧ e.1 ≠ e.2) →
      d * (S.card - 1) ≤ (E.map fun e => hammingDist e.1 e.2).sum) := by
  let t := (d - 1) / 2
  let ball : (Fin n → Bool) → Finset (Fin n → Bool) := fun c =>
    Finset.univ.filter fun x => hammingDist c x ≤ t
  have hdisj : Set.PairwiseDisjoint (S : Set (Fin n → Bool)) ball := by
    intro c₁ hc₁ c₂ hc₂ hne
    show Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
    have htri := hammingDist_triangle c₁ x c₂
    rw [hammingDist_symm x c₂] at htri
    have hd := hmin c₁ hc₁ c₂ hc₂ hne
    have hpos : 1 ≤ hammingDist c₁ c₂ := by
      by_contra h0
      exact hne (hammingDist_eq_zero.mp (by omega))
    omega
  constructor
  · calc
      S.card * (∑ j ∈ Finset.range (t + 1), n.choose j)
        = ∑ c ∈ S, (ball c).card := by
          rw [Finset.sum_congr rfl fun c _ => hammingBall_card c t,
            Finset.sum_const, smul_eq_mul]
      _ = (S.biUnion ball).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (Finset.univ : Finset (Fin n → Bool)).card := Finset.card_le_univ _
      _ = 2 ^ n := by simp
  · intro E hlen hEv
    rw [← hlen]
    clear hlen
    induction E with
    | nil => simp
    | cons e tail ih =>
      have he := hEv e (by simp)
      have h1 := hmin e.1 he.1 e.2 he.2.1 he.2.2
      have h2 := ih (fun e' he' => hEv e' (by simp [he']))
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      nlinarith

/-- Parity-check matrix of the binary Hamming code of length `n = 2^r - 1` over `ZMod 2`:
column `i` is the binary expansion of `i + 1 ∈ {1, …, 2^r - 1}`. -/
public def hammingParityCheck (r : ℕ) :
    (Fin (2 ^ r - 1) → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2) where
  toFun x b := ∑ i : Fin (2 ^ r - 1), if Nat.testBit (i.val + 1) b.val then x i else 0
  map_add' x y := by
    funext b
    rw [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
  map_smul' c x := by
    funext b
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp

/-- Binary Hamming code `H_r ⊆ {0,1}^{2^r - 1}` as a `Finset` of bitstrings. -/
public def binaryHammingCode (r : ℕ) : Finset (Fin (2 ^ r - 1) → Bool) :=
  Finset.univ.filter fun x =>
    hammingParityCheck r (fun i => if x i then 1 else 0) = 0

/-- **Proposition 2.5 (Part 2, Binary Hamming Code Attainment & MST Weight `3(k - 1)`, p. 8)**:
for every `r ≥ 2`, setting `n = 2^r - 1` and `H_r = binaryHammingCode r`:
1. `|H_r| = 2^{n - r}`, achieving **exact equality** `|H_r| · (1 + n) = 2^n` in the Hamming bound;
2. Every two distinct codewords `x ≠ y ∈ H_r` satisfy `3 ≤ h(x, y)`;
3. `H_r` is connected by Hamming-distance-3 edges, hence admits a spanning tree `E` of `|H_r| - 1`
   edges with **exact MST weight `3(|H_r| - 1)`** (and no spanning tree has smaller weight). -/
public theorem prop2_5_hamming_code_attains_bound {r : ℕ} (hr : 2 ≤ r) :
    let n := 2 ^ r - 1
    let H := binaryHammingCode r
    H.card = 2 ^ (n - r) ∧
    H.card * (∑ j ∈ Finset.range ((3 - 1) / 2 + 1), n.choose j) = 2 ^ n ∧
    (∀ x ∈ H, ∀ y ∈ H, x ≠ y → 3 ≤ hammingDist x y) ∧
    (∃ E : List ((Fin n → Bool) × (Fin n → Bool)),
      E.length = H.card - 1 ∧
      (∀ e ∈ E, e.1 ∈ H ∧ e.2 ∈ H ∧ hammingDist e.1 e.2 = 3) ∧
      (E.map fun e => hammingDist e.1 e.2).sum = 3 * (H.card - 1) ∧
      (∀ x ∈ H, ∀ y ∈ H,
        Relation.ReflTransGen (fun a b => (a, b) ∈ E ∨ (b, a) ∈ E) x y)) := by
  intro n H
  have h2r_ge : 4 ≤ 2 ^ r := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
  have hr_le_n : r ≤ n := by
    have : r < 2 ^ r := Nat.lt_two_pow_self
    omega
  -- Helper conversion Bool ↔ ZMod 2
  have hzmod2_cases : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by
    intro c
    fin_cases c
    · left; rfl
    · right; rfl
  let toZ : (Fin n → Bool) → (Fin n → ZMod 2) := fun x i => if x i then 1 else 0
  have htoZ_bij : Function.Bijective toZ := by
    constructor
    · intro x y h
      funext i
      have hi := congrFun h i
      dsimp only [toZ] at hi
      cases hx : x i <;> cases hy : y i <;> simp_all
    · intro z
      refine ⟨fun i => decide (z i ≠ 0), ?_⟩
      funext i
      dsimp only [toZ]
      rcases hzmod2_cases (z i) with h | h <;> simp [h]
  have htoZ_xor : ∀ (x y : Fin n → Bool),
      toZ (fun i => xor (x i) (y i)) = toZ x + toZ y := by
    intro x y; funext i; dsimp only [toZ, Pi.add_apply]
    have hbool : ∀ a b : Bool,
        (if xor a b = true then (1 : ZMod 2) else 0) =
          (if a = true then (1 : ZMod 2) else 0) + (if b = true then (1 : ZMod 2) else 0) := by
      decide
    exact hbool (x i) (y i)
  -- Column vector of index i
  let col : Fin n → (Fin r → ZMod 2) := fun i b =>
    if Nat.testBit (i.val + 1) b.val then 1 else 0
  have hPC_single : ∀ i : Fin n, hammingParityCheck r (Pi.single i 1) = col i := by
    intro i; funext b
    simp only [hammingParityCheck, LinearMap.coe_mk, AddHom.coe_mk, col]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hcol_ne_zero : ∀ i : Fin n, col i ≠ 0 := by
    intro i h0
    have hlt : i.val + 1 < 2 ^ r := by omega
    have hne : i.val + 1 ≠ 0 := by omega
    have hzero : i.val + 1 = 0 := by
      apply Nat.eq_of_testBit_eq
      intro k
      simp only [Nat.zero_testBit]
      by_cases hkr : k < r
      · have hk := congrFun h0 ⟨k, hkr⟩
        simp only [col, Pi.zero_apply] at hk
        by_contra ht
        have htrue : Nat.testBit (i.val + 1) k = true := by cases h : Nat.testBit (i.val + 1) k <;> simp_all
        simp [htrue] at hk
      · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) (by omega)))
    exact hne hzero
  have hcol_inj : Function.Injective col := by
    intro i j hij
    have hlt_i : i.val + 1 < 2 ^ r := by omega
    have hlt_j : j.val + 1 < 2 ^ r := by omega
    have heq_val : i.val + 1 = j.val + 1 := by
      apply Nat.eq_of_testBit_eq
      intro k
      by_cases hkr : k < r
      · have hk := congrFun hij ⟨k, hkr⟩
        simp only [col] at hk
        cases h1 : Nat.testBit (i.val + 1) k <;> cases h2 : Nat.testBit (j.val + 1) k <;> simp_all
      · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt_i (Nat.pow_le_pow_right (by norm_num) (by omega))),
            Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt_j (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    exact Fin.ext (by omega)
  -- Surjectivity of hammingParityCheck r: standard basis vectors e_b come from index 2^b - 1
  have hPC_surj : Function.Surjective (hammingParityCheck r) := by
    intro y
    have h2b_lt : ∀ b : Fin r, 2 ^ b.val - 1 < n := by
      intro b
      have h1 : 2 ^ b.val < 2 ^ r := Nat.pow_lt_pow_right (by norm_num) b.isLt
      have h2 : 1 ≤ 2 ^ b.val := Nat.one_le_pow _ _ (by norm_num)
      omega
    have hcol_pow2 : ∀ b : Fin r, col ⟨2 ^ b.val - 1, h2b_lt b⟩ = Pi.single b 1 := by
      intro b; funext c
      have h1 : 1 ≤ 2 ^ b.val := Nat.one_le_pow _ _ (by norm_num)
      have heq : (2 ^ b.val - 1) + 1 = 2 ^ b.val := by omega
      simp only [col, heq, Nat.testBit_two_pow]
      by_cases hcb : c = b
      · subst hcb; simp
      · have hne : b.val ≠ c.val := fun h => hcb (Fin.ext h.symm)
        simp [hcb, hne]
    refine ⟨∑ b : Fin r, y b • Pi.single ⟨2 ^ b.val - 1, h2b_lt b⟩ 1, ?_⟩
    rw [map_sum]
    funext c
    simp only [map_smul, hPC_single, hcol_pow2, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single c]
    · simp
    · intro b _ hbc; simp [Pi.single_eq_of_ne (Ne.symm hbc)]
    · intro hc; exact absurd (Finset.mem_univ c) hc
  -- Cardinality of H via equal-size coset partition over all 2^r syndromes in Fin r → ZMod 2
  have hH_card : H.card = 2 ^ (n - r) := by
    have hfiber : ∀ y : Fin r → ZMod 2,
        (Finset.univ.filter fun x : Fin n → Bool => hammingParityCheck r (toZ x) = y).card = H.card := by
      intro y
      rcases hPC_surj y with ⟨zy, hzy⟩
      rcases htoZ_bij.2 zy with ⟨xy, hxy⟩
      rw [← hxy] at hzy
      refine Finset.card_bij (fun x _ => fun i => xor (x i) (xy i)) ?_ ?_ ?_
      · intro x hx
        have hpx : hammingParityCheck r (toZ x) = y := (Finset.mem_filter.mp hx).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        change hammingParityCheck r (toZ (fun i => xor (x i) (xy i))) = 0
        rw [htoZ_xor, map_add, hpx, hzy]
        funext b; simp only [Pi.add_apply, Pi.zero_apply]
        rcases hzmod2_cases (y b) with h | h <;> simp [h]; decide
      · intro x₁ _ x₂ _ heq
        funext i
        have hi := congrFun heq i
        cases hx1 : x₁ i <;> cases hx2 : x₂ i <;> cases hxy' : xy i <;> simp_all
      · intro w hw
        have hpw : hammingParityCheck r (toZ w) = 0 := (Finset.mem_filter.mp hw).2
        refine ⟨fun i => xor (w i) (xy i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rw [htoZ_xor, map_add, hpw, hzy, zero_add]
        · funext i; dsimp only; cases w i <;> cases xy i <;> rfl
    have hpart : (Finset.univ : Finset (Fin n → Bool)).card =
        ∑ y : Fin r → ZMod 2,
          (Finset.univ.filter fun x : Fin n → Bool => hammingParityCheck r (toZ x) = y).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    simp_rw [hfiber] at hpart
    rw [Finset.sum_const, Finset.card_univ, Finset.card_univ, Fintype.card_fun, Fintype.card_fun,
      ZMod.card, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin, smul_eq_mul] at hpart
    have hpow_eq : 2 ^ n = 2 ^ r * 2 ^ (n - r) := by
      rw [← pow_add, Nat.add_sub_of_le hr_le_n]
    have hmul : 2 ^ r * H.card = 2 ^ r * 2 ^ (n - r) := hpart.symm.trans hpow_eq
    exact Nat.eq_of_mul_eq_mul_left (by positivity) hmul
  -- Exact attainment of Hamming bound
  have hbound_eq : H.card * (∑ j ∈ Finset.range ((3 - 1) / 2 + 1), n.choose j) = 2 ^ n := by
    rw [hH_card]
    have hsum : (∑ j ∈ Finset.range ((3 - 1) / 2 + 1), n.choose j) = 2 ^ r := by
      rw [show (3 - 1) / 2 + 1 = 2 by norm_num, Finset.sum_range_succ, Finset.sum_range_one]
      simp [n]; omega
    rw [hsum, ← pow_add, Nat.sub_add_cancel hr_le_n]
  -- Helper: weight of x in H is 0 or ≥ 3
  let wt : (Fin n → Bool) → ℕ := fun x => (Finset.univ.filter fun i => x i = true).card
  have hH_add : ∀ x ∈ H, ∀ y ∈ H, (fun i => xor (x i) (y i)) ∈ H := by
    intro x hx y hy
    simp only [H, binaryHammingCode, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy ⊢
    change hammingParityCheck r (toZ (fun i => xor (x i) (y i))) = 0
    rw [htoZ_xor, map_add, hx, hy, add_zero]
  have hPC_expand : ∀ x : Fin n → Bool,
      hammingParityCheck r (toZ x) = ∑ i ∈ Finset.univ.filter (fun j => x j = true), col i := by
    intro x; funext b
    simp only [hammingParityCheck, LinearMap.coe_mk, AddHom.coe_mk, toZ, col, Finset.sum_apply]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => by cases x i <;> simp
  have hwt_ne_12 : ∀ x ∈ H, x ≠ (fun _ => false) → 3 ≤ wt x := by
    intro x hx hne0
    have hpc : ∑ i ∈ Finset.univ.filter (fun j => x j = true), col i = 0 := by
      rw [← hPC_expand x]; exact (Finset.mem_filter.mp hx).2
    have hpos : 0 < wt x := by
      by_contra h0
      have hzero : wt x = 0 := by omega
      apply hne0; funext i
      have hempty := Finset.card_eq_zero.mp hzero
      by_contra ht
      have : x i = true := by cases h : x i <;> simp_all
      have hmem : i ∈ Finset.univ.filter (fun j => x j = true) := by simp [this]
      rw [hempty] at hmem; simp at hmem
    by_contra hlt3
    have hcases : wt x = 1 ∨ wt x = 2 := by omega
    rcases hcases with h1 | h2
    · rcases Finset.card_eq_one.mp h1 with ⟨a, ha⟩
      rw [ha, Finset.sum_singleton] at hpc
      exact hcol_ne_zero a hpc
    · rcases Finset.card_eq_two.mp h2 with ⟨a, b, hab, hab_eq⟩
      rw [hab_eq, Finset.sum_pair hab] at hpc
      have heq_col : col a = col b := by
        funext c
        have hc := congrFun hpc c
        simp only [Pi.add_apply, Pi.zero_apply] at hc
        rcases hzmod2_cases (col a c) with h1 | h1 <;>
          rcases hzmod2_cases (col b c) with h2 | h2 <;> simp_all
      exact hab (hcol_inj heq_col)
  have hmin3 : ∀ x ∈ H, ∀ y ∈ H, x ≠ y → 3 ≤ hammingDist x y := by
    intro x hx y hy hxy
    let z : Fin n → Bool := fun i => xor (x i) (y i)
    have hzH : z ∈ H := hH_add x hx y hy
    have hz_ne : z ≠ fun _ => false := by
      intro h0; apply hxy; funext i
      have hi := congrFun h0 i
      dsimp only [z] at hi
      cases hx' : x i <;> cases hy' : y i <;> simp [hx', hy'] at hi ⊢
    have hwt_eq : wt z = hammingDist x y := by
      unfold wt hammingDist
      apply congrArg Finset.card
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, z]
      cases x i <;> cases y i <;> decide
    rw [← hwt_eq]
    exact hwt_ne_12 z hzH hz_ne
  -- Distance-3 connectedness of H: every codeword reduces to 0 via weight-3 codewords!
  have hzero_mem : (fun _ => false) ∈ H := by
    simp [H, binaryHammingCode, hammingParityCheck]
    rfl
  have hcol_xor_exists : ∀ a b : Fin n, a ≠ b →
      ∃ c : Fin n, c ≠ a ∧ c ≠ b ∧ col a + col b + col c = 0 := by
    intro a b hab
    let m : ℕ := (a.val + 1) ^^^ (b.val + 1)
    have hm_lt : m < 2 ^ r := Nat.xor_lt_two_pow (by omega) (by omega)
    have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      have hbits : a.val + 1 = b.val + 1 := by
        apply Nat.eq_of_testBit_eq
        intro k
        have hk := congrArg (fun t => Nat.testBit t k) hm0
        rw [show m = (a.val + 1) ^^^ (b.val + 1) from rfl, Nat.testBit_xor,
          Nat.zero_testBit] at hk
        cases h1 : Nat.testBit (a.val + 1) k <;> cases h2 : Nat.testBit (b.val + 1) k <;> simp_all
      exact hab (Fin.ext (by omega))
    let c : Fin n := ⟨m - 1, by omega⟩
    have hc_val : c.val + 1 = m := by dsimp only [c]; omega
    have hsum0 : col a + col b + col c = 0 := by
      funext k
      have htb : Nat.testBit m k.val = xor (Nat.testBit (a.val + 1) k.val) (Nat.testBit (b.val + 1) k.val) :=
        Nat.testBit_xor (a.val + 1) (b.val + 1) k.val
      simp only [Pi.add_apply, Pi.zero_apply, col, hc_val, htb]
      have h3 : ∀ u v : Bool,
          (if u = true then (1 : ZMod 2) else 0) + (if v = true then (1 : ZMod 2) else 0) +
            (if xor u v = true then (1 : ZMod 2) else 0) = 0 := by decide
      exact h3 _ _
    have hca : c ≠ a := by
      intro heq
      have hsum' : col a + col b + col a = 0 := by rwa [heq] at hsum0
      have hb0 : col b = 0 := by
        funext k
        have hk := congrFun hsum' k
        simp only [Pi.add_apply, Pi.zero_apply] at hk
        rcases hzmod2_cases (col a k) with h1 | h1 <;>
          rcases hzmod2_cases (col b k) with h2 | h2 <;> simp_all
        all_goals (exfalso; revert hk; decide)
      exact hcol_ne_zero b hb0
    have hcb : c ≠ b := by
      intro heq
      have hsum' : col a + col b + col b = 0 := by rwa [heq] at hsum0
      have ha0 : col a = 0 := by
        funext k
        have hk := congrFun hsum' k
        simp only [Pi.add_apply, Pi.zero_apply] at hk
        rcases hzmod2_cases (col a k) with h1 | h1 <;>
          rcases hzmod2_cases (col b k) with h2 | h2 <;> simp_all
        all_goals (exfalso; revert hk; decide)
      exact hcol_ne_zero a ha0
    exact ⟨c, hca, hcb, hsum0⟩
  have hreach_zero : ∀ w : ℕ, ∀ x ∈ H, wt x ≤ w →
      Relation.ReflTransGen (fun u v => u ∈ H ∧ v ∈ H ∧ hammingDist u v = 3) x (fun _ => false) := by
    intro w
    induction w with
    | zero =>
      intro x hx hwx
      have hx0 : x = fun _ => false := by
        funext i
        have hempty := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hwx)
        by_contra ht
        have : x i = true := by cases h : x i <;> simp_all
        have hmem : i ∈ Finset.univ.filter (fun j => x j = true) := by simp [this]
        rw [hempty] at hmem; simp at hmem
      rw [hx0]
    | succ w' ih =>
      intro x hx hwx
      by_cases hx0 : x = fun _ => false
      · rw [hx0]
      · have hge3 : 3 ≤ (Finset.univ.filter fun i => x i = true).card := hwt_ne_12 x hx hx0
        have h2lt : 1 < (Finset.univ.filter fun i => x i = true).card := by omega
        rcases Finset.one_lt_card.mp h2lt with ⟨a, ha, b, hb, hab⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        rcases hcol_xor_exists a b hab with ⟨c, hca, hcb, hsum0⟩
        -- Define weight-3 codeword w3 supported on {a, b, c}
        let w3 : Fin n → Bool := fun i => decide (i = a ∨ i = b ∨ i = c)
        have hw3_supp : (Finset.univ.filter fun i => w3 i = true) = ({a, b, c} : Finset (Fin n)) := by
          ext i; simp [w3]
        have hw3_H : w3 ∈ H := by
          simp only [H, binaryHammingCode, Finset.mem_filter, Finset.mem_univ, true_and]
          change hammingParityCheck r (toZ w3) = 0
          rw [hPC_expand, hw3_supp, Finset.sum_insert (by simp [hab, hca.symm]),
            Finset.sum_insert (by simp [hcb.symm]), Finset.sum_singleton]
          rw [← hsum0]; abel
        have hw3_wt : wt w3 = 3 := by
          unfold wt
          rw [hw3_supp, Finset.card_insert_of_notMem (by simp [hab, hca.symm]),
            Finset.card_insert_of_notMem (by simp [hcb.symm]), Finset.card_singleton]
        let x' : Fin n → Bool := fun i => xor (x i) (w3 i)
        have hx'H : x' ∈ H := hH_add x hx w3 hw3_H
        have hdist3 : hammingDist x x' = 3 := by
          have hset : (Finset.univ.filter fun i => x i ≠ x' i) =
              Finset.univ.filter fun i => w3 i = true := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, x']
            cases x i <;> cases w3 i <;> simp
          unfold hammingDist; rw [hset]; exact hw3_wt
        -- Show wt x' < wt x (in fact wt x' ≤ wt x - 1): a and b drop out, at most c enters!
        have hwt_lt : wt x' ≤ w' := by
          have hsub : (Finset.univ.filter fun i => x' i = true) ⊆
              insert c (((Finset.univ.filter fun i => x i = true).erase a).erase b) := by
            intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, x'] at hi
            by_cases hic : i = c
            · subst hic; exact Finset.mem_insert_self _ _
            · refine Finset.mem_insert_of_mem ?_
              have hia : i ≠ a := by
                intro h; subst h
                have : w3 i = true := by simp [w3]
                simp [ha, this] at hi
              have hib : i ≠ b := by
                intro h; subst h
                have : w3 i = true := by simp [w3]
                simp [hb, this] at hi
              have hw3i : w3 i = false := by simp [w3, hia, hib, hic]
              have hxi : x i = true := by rw [hw3i] at hi; simpa using hi
              exact Finset.mem_erase.mpr ⟨hib, Finset.mem_erase.mpr ⟨hia, by simp [hxi]⟩⟩
          have hcard_le := Finset.card_le_card hsub
          have hcard_rhs : (insert c (((Finset.univ.filter fun i => x i = true).erase a).erase b)).card ≤
              (Finset.univ.filter fun i => x i = true).card - 1 := by
            have h1 := Finset.card_insert_le c (((Finset.univ.filter fun i => x i = true).erase a).erase b)
            have ha_in : a ∈ Finset.univ.filter fun i => x i = true := by simp [ha]
            have hb_in : b ∈ (Finset.univ.filter fun i => x i = true).erase a :=
              Finset.mem_erase.mpr ⟨hab.symm, by simp [hb]⟩
            rw [Finset.card_erase_of_mem hb_in, Finset.card_erase_of_mem ha_in] at h1
            omega
          have hwx' : (Finset.univ.filter fun i => x i = true).card ≤ w' + 1 := hwx
          change (Finset.univ.filter fun i => x' i = true).card ≤ w'
          omega
        exact .head ⟨hx, hx'H, hdist3⟩ (ih x' hx'H hwt_lt)
  have hH_conn3 : ∀ x ∈ H, ∀ y ∈ H,
      Relation.ReflTransGen (fun u v => u ∈ H ∧ v ∈ H ∧ hammingDist u v = 3) x y := by
    have hsym : ∀ u v,
        Relation.ReflTransGen (fun a b => a ∈ H ∧ b ∈ H ∧ hammingDist a b = 3) u v →
        Relation.ReflTransGen (fun a b => a ∈ H ∧ b ∈ H ∧ hammingDist a b = 3) v u := by
      intro u v h
      induction h with
      | refl => exact .refl
      | @tail b c _ hbc ih =>
        exact .head ⟨hbc.2.1, hbc.1, by rw [hammingDist_symm]; exact hbc.2.2⟩ ih
    intro x hx y hy
    exact (hreach_zero (wt x) x hx le_rfl).trans (hsym y _ (hreach_zero (wt y) y hy le_rfl))
  rcases exists_spanning_edge_list H (fun a b => hammingDist a b = 3)
      ⟨fun _ => false, hzero_mem⟩ hH_conn3 with ⟨E, hlen, hEv, hEc⟩
  refine ⟨hH_card, hbound_eq, hmin3, E, hlen, hEv, ?_, hEc⟩
  have hthrees : ∀ e ∈ E, hammingDist e.1 e.2 = 3 := fun e he => (hEv e he).2.2
  rw [← hlen]
  clear hlen hEv hEc
  induction E with
  | nil => simp
  | cons e t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons,
      hthrees e (by simp), ih (fun e' he' => hthrees e' (by simp [he']))]
    ring

/-! ## Section 6: Process Tomography `|Ψ_n⟩` Circuit (Sec. 4, p. 10) & Fidelity Error (Sec. 5, p. 11) -/

/-- `n`-qubit all-Hadamard transform `H^{⊗n}` applied to the `|0⟩^{⊗n}` register, producing the
uniform superposition `2^{-n/2} ∑_x |x⟩`. -/
public noncomputable def hadamardAllZero (n : ℕ) : (Fin n → Bool) → ℂ :=
  fun _ => (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ n

/-- Maximally entangled `2n`-qubit Bell state `|Ψ_n⟩ = 2^{-n/2} ∑_x |x⟩|x⟩` (Sec. 4, p. 10). -/
public noncomputable def maxEntangledState (n : ℕ) :
    (Fin n → Bool) × (Fin n → Bool) → ℂ :=
  fun xy => if xy.1 = xy.2 then (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ n else 0

/-- **Sec. 4 (p. 10) Maximally Entangled State Preparation & Choi–Jamiołkowski Process Tomography**:
1. Starting from `|0⟩^{⊗2n}`, applying `H^{⊗n} ⊗ I_N` followed by the `n` parallel CNOT gates
   `C(i, n + i)` (`(x, y) ↦ (x, y ⊕ x)`) prepares `|Ψ_n⟩ = 2^{-n/2} ∑_x |x, x⟩` with unit norm;
2. Applying `I_N ⊗ W` to `|Ψ_n⟩` produces the pure state `(x, y) ↦ 2^{-n/2} W y x`, so recovering
   `(I_N ⊗ W)|Ψ_n⟩` up to global phase `u` (`‖u‖ = 1`) uniquely recovers the process matrix `W`
   up to the same global phase `u`. -/
public theorem process_tomography_choi_state_and_prep (n : ℕ) :
    -- 1. Preparation circuit action on |0⟩^{⊗2n}
    (∀ xy : (Fin n → Bool) × (Fin n → Bool),
      (let prep0 : (Fin n → Bool) × (Fin n → Bool) → ℂ := fun ab =>
         hadamardAllZero n ab.1 * (if ab.2 = (fun _ => false) then 1 else 0)
       let cnotInv : (Fin n → Bool) × (Fin n → Bool) → (Fin n → Bool) × (Fin n → Bool) :=
         fun ab => (ab.1, fun i => xor (ab.2 i) (ab.1 i))
       prep0 (cnotInv xy) = maxEntangledState n xy)) ∧
    -- 2. Unit normalization of |Ψ_n⟩
    (∑ xy : (Fin n → Bool) × (Fin n → Bool), ‖maxEntangledState n xy‖ ^ 2) = 1 ∧
    -- 3. Choi–Jamiołkowski state (I_N ⊗ W)|Ψ_n⟩ uniquely encodes W up to global phase
    (∀ (W₁ W₂ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ),
      let choi : Matrix (Fin n → Bool) (Fin n → Bool) ℂ →
          ((Fin n → Bool) × (Fin n → Bool) → ℂ) := fun W xy =>
        ∑ z : Fin n → Bool, W xy.2 z * maxEntangledState n (xy.1, z)
      (∀ xy, choi W₁ xy = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ n * W₁ xy.2 xy.1) ∧
      (∀ u : ℂ, (∀ xy, choi W₁ xy = u * choi W₂ xy) → W₁ = u • W₂)) := by
  have hinv_ne : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ n ≠ 0 := by
    apply pow_ne_zero
    apply inv_ne_zero
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
  refine ⟨?_, ?_, ?_⟩
  · intro ⟨x, y⟩
    dsimp only [hadamardAllZero, maxEntangledState]
    have hiff : (fun i => xor (y i) (x i)) = (fun _ => false) ↔ x = y := by
      constructor
      · intro h; funext i
        have hi := congrFun h i
        cases hx : x i <;> cases hy : y i <;> simp_all
      · intro h; subst h; funext i; cases x i <;> rfl
    by_cases hxy : x = y
    · simp [hxy]
    · have hne : (fun i => xor (y i) (x i)) ≠ (fun _ => false) := fun h => hxy (hiff.mp h)
      simp [hxy, hne]
  · rw [Fintype.sum_prod_type]
    have hrow : ∀ x : Fin n → Bool,
        (∑ y : Fin n → Bool, ‖maxEntangledState n (x, y)‖ ^ 2) = (2 : ℝ)⁻¹ ^ n := by
      intro x
      rw [Finset.sum_eq_single x]
      · simp only [maxEntangledState, ↓reduceIte, norm_pow, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
        rw [inv_pow, inv_pow, ← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt (by norm_num),
          ← inv_pow]
      · intro y _ hyx; simp [maxEntangledState, hyx.symm]
      · intro hx; exact absurd (Finset.mem_univ x) hx
    simp_rw [hrow]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul, inv_pow, Nat.cast_pow, Nat.cast_ofNat]
    have h2n : ((2 : ℝ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
    field_simp
  · intro W₁ W₂ choi
    have hchoi : ∀ W xy, choi W xy = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ n * W xy.2 xy.1 := by
      intro W ⟨x, y⟩
      dsimp only [choi, maxEntangledState]
      rw [Finset.sum_eq_single x]
      · simp [mul_comm]
      · intro z _ hzx; simp [hzx.symm]
      · intro hx; exact absurd (Finset.mem_univ x) hx
    refine ⟨hchoi W₁, ?_⟩
    intro u heq
    ext y x
    have h := heq (x, y)
    rw [hchoi W₁ (x, y), hchoi W₂ (x, y)] at h
    have h1 : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ n * W₁ y x =
        (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ n * (u * W₂ y x) := by
      calc
        (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ n * W₁ y x = u * ((((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ n * W₂ y x) := h
        _ = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ n * (u * W₂ y x) := by ring
    exact mul_left_cancel₀ hinv_ne h1

/-- **Sec. 5 (p. 11) Pure-State Fidelity vs Hilbert–Schmidt Matrix Error Identity**:
for any two unit pure states `ψ, φ : ι → ℂ`, the squared Frobenius (Euclidean) distance between
`|ψ⟩⟨ψ|` and `|φ⟩⟨φ|` equals `2 (1 - |⟨φ|ψ⟩|²)`; hence if `|⟨φ|ψ⟩|² = cos² θ`, then
`‖|ψ⟩⟨ψ| - |φ⟩⟨φ|‖_F = √2 |sin θ|`. -/
public theorem pure_state_frobenius_sq_eq_two_one_sub_fidelity {ι : Type*} [Fintype ι]
    (ψ φ : ι → ℂ)
    (hψ : (∑ i : ι, ‖ψ i‖ ^ 2) = 1) (hφ : (∑ i : ι, ‖φ i‖ ^ 2) = 1) :
    (∑ r : ι, ∑ c : ι, ‖ψ r * star (ψ c) - φ r * star (φ c)‖ ^ 2) =
      2 * (1 - ‖∑ i : ι, star (φ i) * ψ i‖ ^ 2) := by
  have hnorm_sub : ∀ a b : ℂ, ‖a - b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * (star a * b).re := by
    intro a b
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  simp_rw [hnorm_sub]
  have hsum1 : (∑ r : ι, ∑ c : ι, ‖ψ r * star (ψ c)‖ ^ 2) = 1 := by
    simp only [norm_mul, norm_star, mul_pow, ← Finset.mul_sum, hψ, mul_one]
  have hsum2 : (∑ r : ι, ∑ c : ι, ‖φ r * star (φ c)‖ ^ 2) = 1 := by
    simp only [norm_mul, norm_star, mul_pow, ← Finset.mul_sum, hφ, mul_one]
  have hcross : (∑ r : ι, ∑ c : ι, (star (ψ r * star (ψ c)) * (φ r * star (φ c))).re) =
      ‖∑ i : ι, star (φ i) * ψ i‖ ^ 2 := by
    have hC : (∑ r : ι, ∑ c : ι, star (ψ r * star (ψ c)) * (φ r * star (φ c))) =
        star (∑ i : ι, star (φ i) * ψ i) * (∑ i : ι, star (φ i) * ψ i) := by
      simp only [star_sum, star_mul', star_star]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => by ring
    have hre_sum : (∑ r : ι, ∑ c : ι, (star (ψ r * star (ψ c)) * (φ r * star (φ c))).re) =
        (∑ r : ι, ∑ c : ι, star (ψ r * star (ψ c)) * (φ r * star (φ c))).re := by
      simp [Complex.re_sum]
    rw [hre_sum, hC, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_re]
  have hsplit : (∑ r : ι, ∑ c : ι,
      (‖ψ r * star (ψ c)‖ ^ 2 + ‖φ r * star (φ c)‖ ^ 2 -
        2 * (star (ψ r * star (ψ c)) * (φ r * star (φ c))).re)) =
      (∑ r : ι, ∑ c : ι, ‖ψ r * star (ψ c)‖ ^ 2) +
      (∑ r : ι, ∑ c : ι, ‖φ r * star (φ c)‖ ^ 2) -
      2 * (∑ r : ι, ∑ c : ι, (star (ψ r * star (ψ c)) * (φ r * star (φ c))).re) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsplit, hsum1, hsum2, hcross]
  ring

end

end QatlibQuantumMeasurement.Papers.SparseCircuit24
