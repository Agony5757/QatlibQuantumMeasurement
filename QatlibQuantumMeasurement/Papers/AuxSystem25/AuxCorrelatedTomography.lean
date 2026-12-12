module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Efficient Quantum State Tomography with Auxiliary Systems

Formalization of the analytical theory of
*Efficient quantum state tomography with auxiliary systems* by Wenlong Zhao, Da Zhang,
Huili Zhang, Haifeng Yu, and Zhang-qi Yin (arXiv:2507.16532v1, 22 Jul 2025):

* **Section II B (Eqs. 13–17, B2, B5)**: Single Control (`H`), Phase Control (`CS`), and
  Double Control (`CCZ`) phase-modulation mechanisms and their exact equivalence with the
  classically controlled `S` and `CZ` gates driven by random classical auxiliary bits.
* **Section II A & Appendix B (Eqs. 4–5, 19–21, 23, B1–B17)**: General `n`-qubit / `n_f`-ancilla
  Self-Retaining Cancellation theory via `ZMod 2` character orthogonality: Condition I (balanced
  fourth-root counts), Conditions II/III & Negative Judgment Condition, bit-for-bit equality of
  Algorithm 1's `F = F₁ ⊕ F₂` mask with the physical gate phases, Eq. (B15), and the global
  Binary Gate Matrix linear-independence theorem deriving normalization, Eq. (5), and Eq. (23).
* **Section II B & Appendix C (Eqs. 2–3, 18, C1–C2)**: Explicit 2-qubit Eq. (2)–(3) verification,
  exact `ZMod 2` linear independence of the `n_f = 2n - 1` Hankel Gate Matrix for every nonempty
  row combination, and impossibility of any `n_f = n` single-gate matrix for `n ≥ 2`.
* **Section II A & Appendix A (Eqs. 5–12, A1–A11)**: Exact expectation `(1 - 2⁻ᴺ) α` and
  conditional variance `(1/4 - α²)/N_α` of the conditional estimator, variance dominance over
  direct frequency estimation, exact `1 : 4` and `1 : d` optimal allocations
  `min E‖ρ̂ - ρ‖_F² = (d² + d - 1 - 1/d)/N`, and `O(d³/ε²)` trace-distance sample complexity.
* **Section III B (Eqs. 22–37)**: Purity decomposition, Method 1 unbiased U-statistic, exact
  multinomial variance formula Eq. (26) & upper bound Eq. (28), Method 2 unbiased estimator
  Eqs. (33, 35) & exact variance Eq. (34) & Heisenberg-limit bound Eq. (37), plus **confirmed
  erratum `e001`** in Eq. (32) (missing factor of `2` in `2α² = 1/2 - 2 P₁' P₂'`).
-/

namespace QatlibQuantumMeasurement.Papers.AuxSystem25

open scoped BigOperators

/-! ## Section 0: Elementary `ZMod 2` & Fourth-Root Phase Atoms -/

/-- Sign atom `(-1)^z ∈ {1, -1} ⊂ ℂ` for `z : ZMod 2`. -/
public def signAt (z : ZMod 2) : ℂ := if z.val = 0 then 1 else -1

/-- Imaginary-unit atom `i^z ∈ {1, i} ⊂ ℂ` for `z : ZMod 2`. -/
public def iAt (z : ZMod 2) : ℂ := if z.val = 0 then 1 else Complex.I

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  match a with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr rfl

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  rcases zmod2_cases a with rfl | rfl <;> rfl

private lemma zmod2_eq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : a = b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    revert h <;> decide

private lemma zmod2_cancel_right {a b c : ZMod 2} (h : a + c = b + c) : a = b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    rcases zmod2_cases c with rfl | rfl <;> revert h <;> decide

private lemma zmod2_eq_of_triple {a b c : ZMod 2} (h : b + c + (a + b) = 0) : a = c := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    rcases zmod2_cases c with rfl | rfl <;> revert h <;> decide

private lemma zmod2_val_one : (1 : ZMod 2).val = 1 := rfl
private lemma zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := rfl

private lemma signAt_eq_pow (z : ZMod 2) : signAt z = (-1 : ℂ) ^ z.val := by
  rcases zmod2_cases z with rfl | rfl <;> simp [signAt, zmod2_val_one]

private lemma iAt_eq_pow (z : ZMod 2) : iAt z = Complex.I ^ z.val := by
  rcases zmod2_cases z with rfl | rfl <;> simp [iAt, zmod2_val_one]

private lemma star_iAt_eq_pow (z : ZMod 2) : star (iAt z) = (-Complex.I) ^ z.val := by
  rcases zmod2_cases z with rfl | rfl <;> simp [iAt, zmod2_val_one]

private lemma signAt_add (a b : ZMod 2) : signAt (a + b) = signAt a * signAt b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [signAt, zmod2_one_add_one]

private lemma signAt_sq (a : ZMod 2) : signAt a ^ 2 = 1 := by
  rcases zmod2_cases a with rfl | rfl <;> simp [signAt]

private lemma iAt_sq (a : ZMod 2) : iAt a ^ 2 = signAt a := by
  rcases zmod2_cases a with rfl | rfl <;> simp [iAt, signAt]

private lemma iAt_mul_self (a : ZMod 2) : iAt a * iAt a = signAt a := by
  rcases zmod2_cases a with rfl | rfl <;> simp [iAt, signAt]

private lemma star_iAt (a : ZMod 2) : star (iAt a) = signAt a * iAt a := by
  rcases zmod2_cases a with rfl | rfl <;> simp [iAt, signAt]

private lemma signAt_eq_or (a : ZMod 2) : signAt a = 1 ∨ signAt a = -1 := by
  rcases zmod2_cases a with rfl | rfl <;> simp [signAt]

private lemma iAt_eq_or (a : ZMod 2) : iAt a = 1 ∨ iAt a = Complex.I := by
  rcases zmod2_cases a with rfl | rfl <;> simp [iAt]

private lemma fourth_root_mul {w₁ w₂ : ℂ}
    (h₁ : w₁ = 1 ∨ w₁ = -1 ∨ w₁ = Complex.I ∨ w₁ = -Complex.I)
    (h₂ : w₂ = 1 ∨ w₂ = -1 ∨ w₂ = Complex.I ∨ w₂ = -Complex.I) :
    w₁ * w₂ = 1 ∨ w₁ * w₂ = -1 ∨ w₁ * w₂ = Complex.I ∨ w₁ * w₂ = -Complex.I := by
  rcases h₁ with rfl | rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl | rfl <;> simp

/-! ## Section 1: Quantum & Classical Phase Modulation Mechanisms (Eqs. 13–17, B2, B5) -/

/-- Single-qubit Hadamard matrix `H = (1/√2) [[1, 1], [1, -1]]`. -/
public noncomputable def hadamardMat : Matrix (ZMod 2) (ZMod 2) ℂ :=
  Matrix.of fun q i => ((1 / Real.sqrt 2 : ℝ) : ℂ) * signAt (q * i)

/-- Single Control phase factor `(-1)^(i_k q_k) (-1)^(j_k q_k)` from Eq. (16). -/
public def singleControlPhase (ik jk qk : ZMod 2) : ℂ :=
  ((-1 : ℂ) ^ (ik.val * qk.val)) * ((-1 : ℂ) ^ (jk.val * qk.val))

/-- Phase Control phase factor `i^(i_k f_m) (-i)^(j_k f_m)` from Eq. (14) (quantum `CS` gate). -/
public def phaseControlPhase (ik jk fm : ZMod 2) : ℂ :=
  (Complex.I ^ (ik.val * fm.val)) * ((-Complex.I) ^ (jk.val * fm.val))

/-- Double Control phase factor `(-1)^(i₁ i₂ f_m) (-1)^(j₁ j₂ f_m)` from Eq. (15) (quantum `CCZ`). -/
public def doubleControlPhase (i1 i2 j1 j2 fm : ZMod 2) : ℂ :=
  ((-1 : ℂ) ^ (i1.val * i2.val * fm.val)) * ((-1 : ℂ) ^ (j1.val * j2.val * fm.val))

/-- Classically controlled `S` gate phase factor given the classical bit `fm` (p. 8). -/
public def classicalSPhase (ik jk fm : ZMod 2) : ℂ :=
  if fm = 0 then 1 else (Complex.I ^ ik.val) * ((-Complex.I) ^ jk.val)

/-- Classically controlled `CZ` gate phase factor given the classical bit `fm` (Eq. 17). -/
public def classicalCZPhase (i1 i2 j1 j2 fm : ZMod 2) : ℂ :=
  if fm = 0 then 1 else ((-1 : ℂ) ^ (i1.val * i2.val)) * ((-1 : ℂ) ^ (j1.val * j2.val))

/-- **Section II B (Eqs. 14–17) & Appendix B (Eqs. B2, B5)**:
1. **Single Control (Eq. 16)**: `⟨q_k| H |i_k⟩ ⟨j_k| H† |q_k⟩ = (1/2) (-1)^((i_k + j_k) q_k)`.
2. **Phase Control (Eq. 14, p. 8 & Eq. B5)**: quantum `CS` equals classically controlled `S`
   and equals the negative-signs decomposition `i^((i_k + j_k) f_m) (-1)^(j_k (i_k + j_k) f_m)`.
3. **Double Control (Eqs. 15, 17 & Eq. B2)**: quantum `CCZ` equals classically controlled `CZ`
   and equals `(-1)^((i₁ i₂ + j₁ j₂) f_m)`. -/
public theorem phase_mechanisms_quantum_classical_equivalence :
    (∀ i j q : ZMod 2,
      hadamardMat q i * star (hadamardMat q j) = (1 / 2 : ℂ) * singleControlPhase i j q ∧
      singleControlPhase i j q = signAt ((i + j) * q)) ∧
    (∀ ik jk fm : ZMod 2,
      phaseControlPhase ik jk fm = classicalSPhase ik jk fm ∧
      phaseControlPhase ik jk fm = iAt ((ik + jk) * fm) * signAt (jk * (ik + jk) * fm)) ∧
    (∀ i1 i2 j1 j2 fm : ZMod 2,
      doubleControlPhase i1 i2 j1 j2 fm = classicalCZPhase i1 i2 j1 j2 fm ∧
      doubleControlPhase i1 i2 j1 j2 fm = signAt ((i1 * i2 + j1 * j2) * fm)) := by
  have hsq : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    have hreal : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2) = 1 / 2 := by
      rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [← Complex.ofReal_mul, hreal]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · intro i j q
    have hstar : (starRingEnd ℂ) (signAt (q * j)) = signAt (q * j) := by
      rcases signAt_eq_or (q * j) with h | h <;> simp [h]
    have h1 : hadamardMat q i * star (hadamardMat q j) =
        (1 / 2 : ℂ) * (signAt (q * i) * signAt (q * j)) := by
      simp only [hadamardMat, Matrix.of_apply, Complex.star_def, map_mul, Complex.conj_ofReal, hstar]
      calc
        ((1 / Real.sqrt 2 : ℝ) : ℂ) * signAt (q * i) *
            (((1 / Real.sqrt 2 : ℝ) : ℂ) * signAt (q * j))
          = (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) *
              (signAt (q * i) * signAt (q * j)) := by ring
        _ = (1 / 2 : ℂ) * (signAt (q * i) * signAt (q * j)) := by rw [hsq]
    have h2 : singleControlPhase i j q = signAt (q * i) * signAt (q * j) := by
      rcases zmod2_cases i with rfl | rfl <;> rcases zmod2_cases j with rfl | rfl <;>
        rcases zmod2_cases q with rfl | rfl <;> simp [singleControlPhase, signAt, zmod2_val_one]
    have h3 : singleControlPhase i j q = signAt ((i + j) * q) := by
      rw [h2, ← signAt_add]; congr 1; ring
    exact ⟨by rw [h1, h2], h3⟩
  · intro ik jk fm
    rcases zmod2_cases ik with rfl | rfl <;> rcases zmod2_cases jk with rfl | rfl <;>
      rcases zmod2_cases fm with rfl | rfl <;>
      simp [phaseControlPhase, classicalSPhase, iAt, signAt, zmod2_val_one, zmod2_one_add_one]
  · intro i1 i2 j1 j2 fm
    rcases zmod2_cases i1 with rfl | rfl <;> rcases zmod2_cases i2 with rfl | rfl <;>
      rcases zmod2_cases j1 with rfl | rfl <;> rcases zmod2_cases j2 with rfl | rfl <;>
      rcases zmod2_cases fm with rfl | rfl <;>
      simp [doubleControlPhase, classicalCZPhase, signAt, zmod2_val_one, zmod2_one_add_one]

/-! ## Section 2: General `n`-Qubit Self-Retaining Cancellation Theory (Appendix B) -/

/-- Binary sign character `χ_v(x) = ∏_k (-1)^(v_k x_k) ∈ {1, -1}` on `Fin m → ZMod 2`. -/
public def signChar {m : ℕ} (v x : Fin m → ZMod 2) : ℂ :=
  ∏ k : Fin m, signAt (v k * x k)

/-- Pure imaginary character `η_u(f) = ∏_m i^(u_m f_m) ∈ {1, -1, i, -i}` on `Fin nf → ZMod 2`. -/
public def iChar {nf : ℕ} (u f : Fin nf → ZMod 2) : ℂ :=
  ∏ m : Fin nf, iAt (u m * f m)

private lemma signChar_mul {m : ℕ} (u v x : Fin m → ZMod 2) :
    signChar u x * signChar v x = signChar (u + v) x := by
  unfold signChar
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [Pi.add_apply, add_mul, signAt_add]

private lemma signChar_zero {m : ℕ} (x : Fin m → ZMod 2) : signChar 0 x = 1 := by
  simp [signChar, signAt]

private lemma signChar_sq {m : ℕ} (v x : Fin m → ZMod 2) : signChar v x ^ 2 = 1 := by
  rw [sq, signChar_mul]
  have hvv : v + v = 0 := funext fun k => zmod2_add_self (v k)
  rw [hvv, signChar_zero]

private lemma iChar_sq {nf : ℕ} (u f : Fin nf → ZMod 2) : iChar u f ^ 2 = signChar u f := by
  unfold iChar signChar
  rw [← Finset.prod_pow]
  exact Finset.prod_congr rfl fun m _ => iAt_sq (u m * f m)

private lemma iChar_mul_self {nf : ℕ} (u f : Fin nf → ZMod 2) :
    iChar u f * iChar u f = signChar u f := by
  rw [← sq, iChar_sq]

private lemma star_iChar {nf : ℕ} (u f : Fin nf → ZMod 2) :
    star (iChar u f) = signChar u f * iChar u f := by
  unfold iChar signChar
  rw [star_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun m _ => star_iAt (u m * f m)

private lemma signChar_mem_pm_one {m : ℕ} (v x : Fin m → ZMod 2) :
    signChar v x = 1 ∨ signChar v x = -1 := by
  unfold signChar
  refine Finset.induction_on Finset.univ (Or.inl rfl) ?_
  intro a s _ ih
  rw [Finset.prod_insert ‹a ∉ s›]
  rcases signAt_eq_or (v a * x a) with h | h <;> rcases ih with h' | h' <;> simp [h, h']

private lemma iChar_mem_fourth_roots {nf : ℕ} (u f : Fin nf → ZMod 2) :
    iChar u f = 1 ∨ iChar u f = -1 ∨ iChar u f = Complex.I ∨ iChar u f = -Complex.I := by
  unfold iChar
  refine Finset.induction_on Finset.univ (Or.inl rfl) ?_
  intro a s _ ih
  rw [Finset.prod_insert ‹a ∉ s›]
  have ha : iAt (u a * f a) = 1 ∨ iAt (u a * f a) = -1 ∨
      iAt (u a * f a) = Complex.I ∨ iAt (u a * f a) = -Complex.I := by
    rcases iAt_eq_or (u a * f a) with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
  exact fourth_root_mul ha ih

private lemma signChar_sum_zero {m : ℕ} {v : Fin m → ZMod 2} (hv : v ≠ 0) :
    ∑ x : Fin m → ZMod 2, signChar v x = 0 := by
  have hex : ∃ k : Fin m, v k ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  obtain ⟨k₀, hk₀⟩ := hex
  have hk₀1 : v k₀ = 1 := (zmod2_cases (v k₀)).resolve_left hk₀
  let flip : (Fin m → ZMod 2) ≃ (Fin m → ZMod 2) :=
    { toFun := fun x k => if k = k₀ then x k + 1 else x k
      invFun := fun x k => if k = k₀ then x k + 1 else x k
      left_inv := fun x => by
        funext k; by_cases hk : k = k₀
        · simp [hk, add_assoc, zmod2_add_self (1 : ZMod 2)]
        · simp [hk]
      right_inv := fun x => by
        funext k; by_cases hk : k = k₀
        · simp [hk, add_assoc, zmod2_add_self (1 : ZMod 2)]
        · simp [hk] }
  have hneg : ∀ x : Fin m → ZMod 2, signChar v (flip x) = -signChar v x := by
    intro x
    unfold signChar
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀)]
    have hrest :
        ∏ k ∈ Finset.univ.erase k₀, signAt (v k * flip x k) =
          ∏ k ∈ Finset.univ.erase k₀, signAt (v k * x k) := by
      refine Finset.prod_congr rfl fun k hk => ?_
      have hne : k ≠ k₀ := Finset.ne_of_mem_erase hk
      simp [flip, hne]
    rw [hrest]
    have hhead : signAt (v k₀ * flip x k₀) = -signAt (v k₀ * x k₀) := by
      change signAt (v k₀ * (if k₀ = k₀ then x k₀ + 1 else x k₀)) = -signAt (v k₀ * x k₀)
      rw [hk₀1, one_mul, one_mul, ite_eq_left_iff.mpr (fun hn => absurd rfl hn)]
      rcases zmod2_cases (x k₀) with hx | hx <;> rw [hx] <;> simp [signAt, zmod2_one_add_one]
    rw [hhead, neg_mul]
  have hsum : ∑ x : Fin m → ZMod 2, signChar v x =
      ∑ x : Fin m → ZMod 2, signChar v (flip x) :=
    (Equiv.sum_comp flip (fun x => signChar v x)).symm
  have hsum2 : ∑ x : Fin m → ZMod 2, signChar v (flip x) =
      -(∑ x : Fin m → ZMod 2, signChar v x) := by
    simp_rw [hneg, Finset.sum_neg_distrib]
  have h2 : (2 : ℂ) * ∑ x : Fin m → ZMod 2, signChar v x = 0 := by
    linear_combination hsum + hsum2
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- General ACQST column phase function `L(q, f) = (-1)^{⟨a, q⟩} (-1)^{⟨b, f⟩} i^{⟨u, f⟩}`
in negative-signs decomposed form (Eqs. B1, B5, Sec. B 5). -/
public def phaseEval {n nf : ℕ}
    (a : Fin n → ZMod 2) (b u : Fin nf → ZMod 2)
    (q : Fin n → ZMod 2) (f : Fin nf → ZMod 2) : ℂ :=
  signChar a q * signChar b f * iChar u f

private lemma phaseEval_mem_fourth_roots {n nf : ℕ}
    (a : Fin n → ZMod 2) (b u : Fin nf → ZMod 2)
    (q : Fin n → ZMod 2) (f : Fin nf → ZMod 2) :
    phaseEval a b u q f = 1 ∨ phaseEval a b u q f = -1 ∨
      phaseEval a b u q f = Complex.I ∨ phaseEval a b u q f = -Complex.I := by
  have h1 : signChar a q = 1 ∨ signChar a q = -1 ∨
      signChar a q = Complex.I ∨ signChar a q = -Complex.I := by
    rcases signChar_mem_pm_one a q with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  have h2 : signChar b f = 1 ∨ signChar b f = -1 ∨
      signChar b f = Complex.I ∨ signChar b f = -Complex.I := by
    rcases signChar_mem_pm_one b f with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  exact fourth_root_mul (fourth_root_mul h1 h2) (iChar_mem_fourth_roots u f)

private lemma phaseEval_sq {n nf : ℕ}
    (a : Fin n → ZMod 2) (b u : Fin nf → ZMod 2)
    (q : Fin n → ZMod 2) (f : Fin nf → ZMod 2) :
    phaseEval a b u q f ^ 2 = signChar u f := by
  unfold phaseEval
  rw [mul_pow, mul_pow, signChar_sq, signChar_sq, one_mul, one_mul, iChar_sq]

private lemma phaseEval_cube {n nf : ℕ}
    (a : Fin n → ZMod 2) (b u : Fin nf → ZMod 2)
    (q : Fin n → ZMod 2) (f : Fin nf → ZMod 2) :
    phaseEval a b u q f ^ 3 = phaseEval a (b + u) u q f := by
  calc
    phaseEval a b u q f ^ 3 = phaseEval a b u q f ^ 2 * phaseEval a b u q f := by ring
    _ = signChar u f * (signChar a q * signChar b f * iChar u f) := by rw [phaseEval_sq]; rfl
    _ = signChar a q * (signChar b f * signChar u f) * iChar u f := by ring
    _ = phaseEval a (b + u) u q f := by rw [signChar_mul]; rfl

private lemma fourth_root_indicator (w v : ℂ)
    (hw : w = 1 ∨ w = -1 ∨ w = Complex.I ∨ w = -Complex.I)
    (hv : v = 1 ∨ v = -1 ∨ v = Complex.I ∨ v = -Complex.I) :
    (if w = v then (4 : ℂ) else 0) =
      1 + star v * w + (star v) ^ 2 * w ^ 2 + (star v) ^ 3 * w ^ 3 := by
  have h1m1 : (1 : ℂ) ≠ -1 := by norm_num
  have hI1 : Complex.I ≠ 1 := fun h => by have := congrArg Complex.im h; simp at this
  have hIm1 : Complex.I ≠ -1 := fun h => by have := congrArg Complex.im h; simp at this
  have hImI : Complex.I ≠ -Complex.I := fun h => by
    have := congrArg Complex.im h; simp at this; linarith
  have hmI1 : (-Complex.I : ℂ) ≠ 1 := fun h => by have := congrArg Complex.im h; simp at this
  have hmIm1 : (-Complex.I : ℂ) ≠ -1 := fun h => by have := congrArg Complex.im h; simp at this
  rcases hw with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
    simp [h1m1, h1m1.symm, hI1, hI1.symm, hIm1, hIm1.symm, hImI, hImI.symm,
      hmI1, hmI1.symm, hmIm1, hmIm1.symm, pow_succ] <;> ring

private lemma sum_phaseEval_zero {n nf : ℕ}
    {a : Fin n → ZMod 2} (ha : a ≠ 0) (b u : Fin nf → ZMod 2) :
    ∑ q : Fin n → ZMod 2, ∑ f : Fin nf → ZMod 2, phaseEval a b u q f = 0 := by
  unfold phaseEval
  have hpull : ∀ q : Fin n → ZMod 2,
      ∑ f : Fin nf → ZMod 2, signChar a q * signChar b f * iChar u f =
      signChar a q * ∑ f : Fin nf → ZMod 2, signChar b f * iChar u f := by
    intro q
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun f _ => mul_assoc _ _ _
  simp_rw [hpull, ← Finset.sum_mul, signChar_sum_zero ha, zero_mul]

/-- **Appendix B Condition I (Eqs. B6–B8, pp. 29–30)**:
if `a ≠ 0` (Single Control active) and `u ≠ 0` (Phase Control active), then `L(q, f)` takes each
of the four values `1, -1, i, -i` on **exact** equal counts `2^(n + n_f - 2)` (`4 · n_v = 2^(n + n_f)`). -/
public theorem condition_I_balanced_counts {n nf : ℕ}
    {a : Fin n → ZMod 2} {b u : Fin nf → ZMod 2}
    (ha : a ≠ 0) (hu : u ≠ 0)
    (v : ℂ) (hv : v = 1 ∨ v = -1 ∨ v = Complex.I ∨ v = -Complex.I) :
    4 * (Finset.univ.filter fun p : (Fin n → ZMod 2) × (Fin nf → ZMod 2) =>
        phaseEval a b u p.1 p.2 = v).card = 2 ^ (n + nf) := by
  have hcomplex :
      ((4 * (Finset.univ.filter fun p : (Fin n → ZMod 2) × (Fin nf → ZMod 2) =>
          phaseEval a b u p.1 p.2 = v).card : ℕ) : ℂ) = ((2 ^ (n + nf) : ℕ) : ℂ) := by
    push_cast
    have hcard :
        (4 : ℂ) * ((Finset.univ.filter fun p : (Fin n → ZMod 2) × (Fin nf → ZMod 2) =>
            phaseEval a b u p.1 p.2 = v).card : ℂ) =
        ∑ p : (Fin n → ZMod 2) × (Fin nf → ZMod 2),
          if phaseEval a b u p.1 p.2 = v then (4 : ℂ) else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hcard]
    have hind : ∀ p : (Fin n → ZMod 2) × (Fin nf → ZMod 2),
        (if phaseEval a b u p.1 p.2 = v then (4 : ℂ) else 0) =
          1 + star v * phaseEval a b u p.1 p.2 +
            (star v) ^ 2 * phaseEval a b u p.1 p.2 ^ 2 +
            (star v) ^ 3 * phaseEval a b u p.1 p.2 ^ 3 :=
      fun p => fourth_root_indicator _ v (phaseEval_mem_fourth_roots a b u p.1 p.2) hv
    simp_rw [hind, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h0 : ∑ _p : (Fin n → ZMod 2) × (Fin nf → ZMod 2), (1 : ℂ) = (2 : ℂ) ^ (n + nf) := by
      simp [Fintype.card_prod, Fintype.card_pi, ZMod.card, pow_add]
    have h1 : ∑ p : (Fin n → ZMod 2) × (Fin nf → ZMod 2), phaseEval a b u p.1 p.2 = 0 := by
      rw [Fintype.sum_prod_type]
      exact sum_phaseEval_zero ha b u
    have h2 : ∑ p : (Fin n → ZMod 2) × (Fin nf → ZMod 2), phaseEval a b u p.1 p.2 ^ 2 = 0 := by
      rw [Fintype.sum_prod_type]
      simp_rw [phaseEval_sq]
      simp [signChar_sum_zero hu]
    have h3 : ∑ p : (Fin n → ZMod 2) × (Fin nf → ZMod 2), phaseEval a b u p.1 p.2 ^ 3 = 0 := by
      rw [Fintype.sum_prod_type]
      simp_rw [phaseEval_cube]
      exact sum_phaseEval_zero ha (b + u) u
    rw [h0, h1, h2, h3]
    ring
  exact Nat.cast_injective hcomplex

private lemma phaseEval_partition {n nf : ℕ} {M : Type*} [AddCommMonoid M]
    (a : Fin n → ZMod 2) (b u : Fin nf → ZMod 2)
    (f : ((Fin n → ZMod 2) × (Fin nf → ZMod 2)) → M) :
    ∑ p : (Fin n → ZMod 2) × (Fin nf → ZMod 2), f p =
      (∑ p ∈ Finset.univ.filter (fun p : (Fin n → ZMod 2) × (Fin nf → ZMod 2) =>
          phaseEval a b u p.1 p.2 = 1), f p) +
      (∑ p ∈ Finset.univ.filter (fun p : (Fin n → ZMod 2) × (Fin nf → ZMod 2) =>
          phaseEval a b u p.1 p.2 = -1), f p) +
      (∑ p ∈ Finset.univ.filter (fun p : (Fin n → ZMod 2) × (Fin nf → ZMod 2) =>
          phaseEval a b u p.1 p.2 = Complex.I), f p) +
      (∑ p ∈ Finset.univ.filter (fun p : (Fin n → ZMod 2) × (Fin nf → ZMod 2) =>
          phaseEval a b u p.1 p.2 = -Complex.I), f p) := by
  let S : ℂ → Finset ((Fin n → ZMod 2) × (Fin nf → ZMod 2)) :=
    fun v => Finset.univ.filter fun p => phaseEval a b u p.1 p.2 = v
  change ∑ p, f p = (∑ p ∈ S 1, f p) + (∑ p ∈ S (-1), f p) +
    (∑ p ∈ S Complex.I, f p) + (∑ p ∈ S (-Complex.I), f p)
  have hdisj1 : Disjoint (S 1) (S (-1)) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [S, Finset.mem_filter] at h1 h2; rw [h1.2] at h2; norm_num at h2
  have hdisj2 : Disjoint (S 1 ∪ S (-1)) (S Complex.I) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [S, Finset.mem_union, Finset.mem_filter] at h1 h2
    rcases h1 with h1 | h1 <;> (rw [h1.2] at h2; have := congrArg Complex.im h2.2; simp at this)
  have hdisj3 : Disjoint ((S 1 ∪ S (-1)) ∪ S Complex.I) (S (-Complex.I)) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [S, Finset.mem_union, Finset.mem_filter] at h1 h2
    rcases h1 with (h1 | h1) | h1
    · rw [h1.2] at h2; have := congrArg Complex.im h2.2; simp at this
    · rw [h1.2] at h2; have := congrArg Complex.im h2.2; simp at this
    · rw [h1.2] at h2; have := congrArg Complex.im h2.2; simp at this; linarith
  have hunion : ((S 1 ∪ S (-1)) ∪ S Complex.I) ∪ S (-Complex.I) = Finset.univ := by
    ext p; simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases phaseEval_mem_fourth_roots a b u p.1 p.2 with h | h | h | h
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  rw [← hunion, Finset.sum_union hdisj3, Finset.sum_union hdisj2, Finset.sum_union hdisj1]

/-- **Appendix B Conditions II & III / Negative Judgment Condition (Eqs. B9–B10, pp. 30–33)**:
for any two columns `L₁ = phaseEval a₁ b₁ u₁` and `L₂ = phaseEval a₂ b₂ u₂` with `a₁, a₂ ≠ 0`,
if either `a₁ ≠ a₂` (Condition II), or `a₁ = a₂ ∧ u₁ = u₂ ∧ b₁ ≠ b₂ ∧ b₁ + b₂ ≠ u₁` (Condition III
/ Negative Judgment Condition), then:
1. Selective summation over ANY fourth-root level set `{L₁ = v}` cancels `L₂` to exact `0`;
2. The real parts `Re((α₁ + iβ₁) L₁)` and `Re((α₂ + iβ₂) L₂)` are strictly orthogonal. -/
public theorem conditions_II_III_self_retaining_cancellation {n nf : ℕ}
    {a₁ a₂ : Fin n → ZMod 2} {b₁ b₂ u₁ u₂ : Fin nf → ZMod 2}
    (_ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0)
    (hcond : a₁ ≠ a₂ ∨ (a₁ = a₂ ∧ u₁ = u₂ ∧ b₁ ≠ b₂ ∧ b₁ + b₂ ≠ u₁)) :
    (∀ v : ℂ, (v = 1 ∨ v = -1 ∨ v = Complex.I ∨ v = -Complex.I) →
      ∑ p ∈ Finset.univ.filter (fun p : (Fin n → ZMod 2) × (Fin nf → ZMod 2) =>
          phaseEval a₁ b₁ u₁ p.1 p.2 = v),
        phaseEval a₂ b₂ u₂ p.1 p.2 = 0) ∧
    (∀ α₁ β₁ α₂ β₂ : ℝ,
      ∑ p : (Fin n → ZMod 2) × (Fin nf → ZMod 2),
        ((↑α₁ + ↑β₁ * Complex.I) * phaseEval a₁ b₁ u₁ p.1 p.2).re *
        ((↑α₂ + ↑β₂ * Complex.I) * phaseEval a₂ b₂ u₂ p.1 p.2).re = 0) := by
  have hsum0 : ∑ p : (Fin n → ZMod 2) × (Fin nf → ZMod 2), phaseEval a₂ b₂ u₂ p.1 p.2 = 0 := by
    rw [Fintype.sum_prod_type]; exact sum_phaseEval_zero ha₂ b₂ u₂
  have hsum2 : ∑ p : (Fin n → ZMod 2) × (Fin nf → ZMod 2),
      phaseEval a₁ b₁ u₁ p.1 p.2 ^ 2 * phaseEval a₂ b₂ u₂ p.1 p.2 = 0 := by
    rw [Fintype.sum_prod_type]
    have hre : ∀ q f, phaseEval a₁ b₁ u₁ q f ^ 2 * phaseEval a₂ b₂ u₂ q f =
        phaseEval a₂ (u₁ + b₂) u₂ q f := by
      intro q f
      rw [phaseEval_sq]
      unfold phaseEval
      calc
        signChar u₁ f * (signChar a₂ q * signChar b₂ f * iChar u₂ f)
          = signChar a₂ q * (signChar u₁ f * signChar b₂ f) * iChar u₂ f := by ring
        _ = signChar a₂ q * signChar (u₁ + b₂) f * iChar u₂ f := by rw [signChar_mul]
    simp_rw [hre]
    exact sum_phaseEval_zero ha₂ (u₁ + b₂) u₂
  have hmul_sum_zero : ∀ b₁' : Fin nf → ZMod 2,
      (a₁ ≠ a₂ ∨ (a₁ = a₂ ∧ u₁ = u₂ ∧ b₁' + b₂ + u₁ ≠ 0)) →
      ∑ p : (Fin n → ZMod 2) × (Fin nf → ZMod 2),
        phaseEval a₁ b₁' u₁ p.1 p.2 * phaseEval a₂ b₂ u₂ p.1 p.2 = 0 := by
    intro b₁' hc
    rw [Fintype.sum_prod_type]
    rcases hc with hne | ⟨rfl, rfl, hbu0⟩
    · have ha12 : a₁ + a₂ ≠ 0 := fun h => hne (funext fun k => zmod2_eq_of_add_eq_zero (congrFun h k))
      have hfactor : ∀ q : Fin n → ZMod 2,
          ∑ f : Fin nf → ZMod 2, phaseEval a₁ b₁' u₁ q f * phaseEval a₂ b₂ u₂ q f =
          signChar (a₁ + a₂) q *
            ∑ f : Fin nf → ZMod 2, signChar (b₁' + b₂) f * iChar u₁ f * iChar u₂ f := by
        intro q
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun f _ => ?_
        unfold phaseEval
        rw [← signChar_mul a₁ a₂ q, ← signChar_mul b₁' b₂ f]
        ring
      simp_rw [hfactor, ← Finset.sum_mul, signChar_sum_zero ha12, zero_mul]
    · have hprod : ∀ q f, phaseEval a₁ b₁' u₁ q f * phaseEval a₁ b₂ u₁ q f =
          signChar (b₁' + b₂ + u₁) f := by
        intro q f
        unfold phaseEval
        have ha : signChar a₁ q * signChar a₁ q = 1 := by rw [← sq, signChar_sq]
        calc
          signChar a₁ q * signChar b₁' f * iChar u₁ f *
              (signChar a₁ q * signChar b₂ f * iChar u₁ f)
            = (signChar a₁ q * signChar a₁ q) * (signChar b₁' f * signChar b₂ f) *
                (iChar u₁ f * iChar u₁ f) := by ring
          _ = 1 * signChar (b₁' + b₂) f * signChar u₁ f := by
                rw [ha, signChar_mul, iChar_mul_self]
          _ = signChar (b₁' + b₂ + u₁) f := by rw [one_mul, signChar_mul]
      simp_rw [hprod]
      simp [signChar_sum_zero hbu0]
  have hsum1 : ∑ p : (Fin n → ZMod 2) × (Fin nf → ZMod 2),
      phaseEval a₁ b₁ u₁ p.1 p.2 * phaseEval a₂ b₂ u₂ p.1 p.2 = 0 := by
    apply hmul_sum_zero b₁
    rcases hcond with hne | ⟨rfl, rfl, _, hbu⟩
    · exact Or.inl hne
    · exact Or.inr ⟨rfl, rfl, fun h => hbu (funext fun m =>
        zmod2_eq_of_add_eq_zero (by simpa [Pi.add_apply] using congrFun h m))⟩
  have hsum3 : ∑ p : (Fin n → ZMod 2) × (Fin nf → ZMod 2),
      phaseEval a₁ b₁ u₁ p.1 p.2 ^ 3 * phaseEval a₂ b₂ u₂ p.1 p.2 = 0 := by
    simp_rw [phaseEval_cube]
    apply hmul_sum_zero (b₁ + u₁)
    rcases hcond with hne | ⟨rfl, rfl, hbne, _⟩
    · exact Or.inl hne
    · refine Or.inr ⟨rfl, rfl, fun h => hbne (funext fun m => zmod2_eq_of_add_eq_zero ?_)⟩
      have hm := congrFun h m
      simp only [Pi.add_apply, Pi.zero_apply] at hm
      have hsimp : b₁ m + u₁ m + b₂ m + u₁ m = b₁ m + b₂ m := by
        calc
          b₁ m + u₁ m + b₂ m + u₁ m = b₁ m + b₂ m + (u₁ m + u₁ m) := by ring
          _ = b₁ m + b₂ m := by rw [zmod2_add_self, add_zero]
      rw [hsimp] at hm
      exact hm
  have hsel : ∀ v : ℂ, (v = 1 ∨ v = -1 ∨ v = Complex.I ∨ v = -Complex.I) →
      ∑ p ∈ Finset.univ.filter (fun p : (Fin n → ZMod 2) × (Fin nf → ZMod 2) =>
          phaseEval a₁ b₁ u₁ p.1 p.2 = v),
        phaseEval a₂ b₂ u₂ p.1 p.2 = 0 := by
    intro v hv
    have h4 : (4 : ℂ) * ∑ p ∈ Finset.univ.filter (fun p : (Fin n → ZMod 2) × (Fin nf → ZMod 2) =>
        phaseEval a₁ b₁ u₁ p.1 p.2 = v), phaseEval a₂ b₂ u₂ p.1 p.2 = 0 := by
      rw [Finset.mul_sum, Finset.sum_filter]
      have hterm : ∀ p : (Fin n → ZMod 2) × (Fin nf → ZMod 2),
          (if phaseEval a₁ b₁ u₁ p.1 p.2 = v then (4 : ℂ) * phaseEval a₂ b₂ u₂ p.1 p.2 else 0) =
          (if phaseEval a₁ b₁ u₁ p.1 p.2 = v then (4 : ℂ) else 0) * phaseEval a₂ b₂ u₂ p.1 p.2 := by
        intro p; split_ifs <;> simp
      simp_rw [hterm]
      have hind : ∀ p : (Fin n → ZMod 2) × (Fin nf → ZMod 2),
          (if phaseEval a₁ b₁ u₁ p.1 p.2 = v then (4 : ℂ) else 0) * phaseEval a₂ b₂ u₂ p.1 p.2 =
          phaseEval a₂ b₂ u₂ p.1 p.2 +
          star v * (phaseEval a₁ b₁ u₁ p.1 p.2 * phaseEval a₂ b₂ u₂ p.1 p.2) +
          (star v) ^ 2 * (phaseEval a₁ b₁ u₁ p.1 p.2 ^ 2 * phaseEval a₂ b₂ u₂ p.1 p.2) +
          (star v) ^ 3 * (phaseEval a₁ b₁ u₁ p.1 p.2 ^ 3 * phaseEval a₂ b₂ u₂ p.1 p.2) := by
        intro p
        rw [fourth_root_indicator _ v (phaseEval_mem_fourth_roots a₁ b₁ u₁ p.1 p.2) hv]
        ring
      simp_rw [hind, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hsum0, hsum1, hsum2, hsum3]
      ring
    exact (mul_eq_zero.mp h4).resolve_left (by norm_num)
  refine ⟨hsel, ?_⟩
  intro α₁ β₁ α₂ β₂
  rw [phaseEval_partition a₁ b₁ u₁]
  have hzero_on : ∀ v : ℂ, (v = 1 ∨ v = -1 ∨ v = Complex.I ∨ v = -Complex.I) →
      ∑ p ∈ Finset.univ.filter (fun p : (Fin n → ZMod 2) × (Fin nf → ZMod 2) =>
          phaseEval a₁ b₁ u₁ p.1 p.2 = v),
        ((↑α₁ + ↑β₁ * Complex.I) * phaseEval a₁ b₁ u₁ p.1 p.2).re *
        ((↑α₂ + ↑β₂ * Complex.I) * phaseEval a₂ b₂ u₂ p.1 p.2).re = 0 := by
    intro v hv
    have hconst : ∀ p ∈ Finset.univ.filter (fun p : (Fin n → ZMod 2) × (Fin nf → ZMod 2) =>
        phaseEval a₁ b₁ u₁ p.1 p.2 = v),
        ((↑α₁ + ↑β₁ * Complex.I) * phaseEval a₁ b₁ u₁ p.1 p.2).re =
        ((↑α₁ + ↑β₁ * Complex.I) * v).re := by
      intro p hp
      simp only [Finset.mem_filter] at hp
      rw [hp.2]
    calc
      ∑ p ∈ Finset.univ.filter (fun p : (Fin n → ZMod 2) × (Fin nf → ZMod 2) =>
            phaseEval a₁ b₁ u₁ p.1 p.2 = v),
          ((↑α₁ + ↑β₁ * Complex.I) * phaseEval a₁ b₁ u₁ p.1 p.2).re *
          ((↑α₂ + ↑β₂ * Complex.I) * phaseEval a₂ b₂ u₂ p.1 p.2).re
        = ∑ p ∈ Finset.univ.filter (fun p : (Fin n → ZMod 2) × (Fin nf → ZMod 2) =>
            phaseEval a₁ b₁ u₁ p.1 p.2 = v),
            ((↑α₁ + ↑β₁ * Complex.I) * v).re *
            ((↑α₂ + ↑β₂ * Complex.I) * phaseEval a₂ b₂ u₂ p.1 p.2).re :=
          Finset.sum_congr rfl fun p hp => by rw [hconst p hp]
      _ = ((↑α₁ + ↑β₁ * Complex.I) * v).re *
            ∑ p ∈ Finset.univ.filter (fun p : (Fin n → ZMod 2) × (Fin nf → ZMod 2) =>
              phaseEval a₁ b₁ u₁ p.1 p.2 = v),
              ((↑α₂ + ↑β₂ * Complex.I) * phaseEval a₂ b₂ u₂ p.1 p.2).re := by
          rw [← Finset.mul_sum]
      _ = ((↑α₁ + ↑β₁ * Complex.I) * v).re *
            (((↑α₂ + ↑β₂ * Complex.I) * ∑ p ∈ Finset.univ.filter (fun p : (Fin n → ZMod 2) ×
              (Fin nf → ZMod 2) => phaseEval a₁ b₁ u₁ p.1 p.2 = v),
                phaseEval a₂ b₂ u₂ p.1 p.2)).re := by
          rw [← Complex.re_sum, ← Finset.mul_sum]
      _ = 0 := by rw [hsel v hv, mul_zero, Complex.zero_re, mul_zero]
  rw [hzero_on 1 (Or.inl rfl), hzero_on (-1) (Or.inr (Or.inl rfl)),
      hzero_on Complex.I (Or.inr (Or.inr (Or.inl rfl))),
      hzero_on (-Complex.I) (Or.inr (Or.inr (Or.inr rfl)))]
  ring

/-- A symmetric `n × n` binary Gate Matrix `G` with `n_f`-bit entries (`Fin nf → ZMod 2`) is
**linearly independent** (Sec. II B & Appendix B.8, Eqs. B16–B17) if for every nonempty subset
of rows `R ⊆ Fin n`, the `n` column-XOR vectors `c ↦ ∑ r ∈ R, G r c` are linearly independent
over `ZMod 2`. -/
public def IsLinearlyIndependentGateMatrix {n nf : ℕ}
    (G : Fin n → Fin n → (Fin nf → ZMod 2)) : Prop :=
  (∀ r c, G r c = G c r) ∧
  (∀ R : Finset (Fin n), R.Nonempty →
    ∀ lam : Fin n → ZMod 2,
      (∑ c : Fin n, lam c • (∑ r ∈ R, G r c)) = 0 → lam = 0)

/-- Pure-`i` mask `u(i, j) = ∑_k (i_k + j_k) • G(k, k)` from Phase Control (Eq. B14). -/
public def gatePhaseMask {n nf : ℕ} (G : Fin n → Fin n → (Fin nf → ZMod 2))
    (i j : Fin n → ZMod 2) : Fin nf → ZMod 2 :=
  ∑ k : Fin n, (i k + j k) • G k k

/-- Algorithm 1 `F₁` mask (Sec. III A, Fig. 5a, Alg. 1 line 9). -/
public def alg1MaskF1 {n nf : ℕ} (G : Fin n → Fin n → (Fin nf → ZMod 2))
    (i j : Fin n → ZMod 2) : Fin nf → ZMod 2 :=
  ∑ r : Fin n, ∑ c : Fin n, ((i r + j r) * j c) • G r c

/-- Algorithm 1 `F₂` mask (Sec. III A, Fig. 5b, Alg. 1 line 10). -/
public def alg1MaskF2 {n nf : ℕ} (G : Fin n → Fin n → (Fin nf → ZMod 2))
    (i j : Fin n → ZMod 2) : Fin nf → ZMod 2 :=
  ∑ r : Fin n, ∑ c : Fin n, if r < c then ((i r + j r) * (i c + j c)) • G r c else 0

/-- Physical pure-negative auxiliary mask produced directly by Phase Control negative activations
(`i_k = 0, j_k = 1`) and Double Control activations (`i_{k1} i_{k2} ≠ j_{k1} j_{k2}`). -/
public def physicalNegMask {n nf : ℕ} (G : Fin n → Fin n → (Fin nf → ZMod 2))
    (i j : Fin n → ZMod 2) : Fin nf → ZMod 2 :=
  (∑ k : Fin n, (j k * (i k + j k)) • G k k) +
  (∑ r : Fin n, ∑ c : Fin n, if r < c then (i r * i c + j r * j c) • G r c else 0)

/-- **Algorithm 1 Equivalence & Eq. (B15) Symmetry Identity (Sec. III A Eqs. 19–21 & App. B.8–9)**:
for any symmetric binary Gate Matrix `G`:
1. `physicalNegMask G i j = alg1MaskF1 G i j + alg1MaskF2 G i j` bit-for-bit;
2. Eq. (B15): `∑ c ∈ R, ∑ r ∈ R, G r c = ∑ r ∈ R, G r r` for every row subset `R`. -/
public theorem alg1_mask_eq_physical_and_eqB15 {n nf : ℕ}
    (G : Fin n → Fin n → (Fin nf → ZMod 2)) (hsym : ∀ r c, G r c = G c r) :
    (∀ i j : Fin n → ZMod 2,
      physicalNegMask G i j = alg1MaskF1 G i j + alg1MaskF2 G i j) ∧
    (∀ R : Finset (Fin n),
      ∑ c ∈ R, (∑ r ∈ R, G r c) = ∑ r ∈ R, G r r) := by
  constructor
  · intro i j
    funext m
    unfold physicalNegMask alg1MaskF1 alg1MaskF2
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hsplit :
        (∑ r : Fin n, ∑ c : Fin n, (i r + j r) * j c * G r c m) =
        (∑ k : Fin n, (i k + j k) * j k * G k k m) +
        (∑ r : Fin n, ∑ c : Fin n, if r < c then
          ((i r + j r) * j c + (i c + j c) * j r) * G r c m else 0) := by
      have htri : ∀ r : Fin n,
          (∑ c : Fin n, (i r + j r) * j c * G r c m) =
          (i r + j r) * j r * G r r m +
          (∑ c : Fin n, if r < c then (i r + j r) * j c * G r c m else 0) +
          (∑ c : Fin n, if c < r then (i r + j r) * j c * G r c m else 0) := by
        intro r
        have hdiag : (i r + j r) * j r * G r r m =
            ∑ c : Fin n, if c = r then (i r + j r) * j c * G r c m else 0 := by simp
        rw [hdiag, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c _ => ?_
        rcases lt_trichotomy c r with hlt | rfl | hgt
        · simp [hlt, ne_of_lt hlt, not_lt.mpr (le_of_lt hlt)]
        · simp
        · simp [hgt, ne_of_gt hgt, not_lt.mpr (le_of_lt hgt)]
      simp_rw [htri, Finset.sum_add_distrib]
      have hswap :
          (∑ r : Fin n, ∑ c : Fin n, if c < r then (i r + j r) * j c * G r c m else 0) =
          (∑ r : Fin n, ∑ c : Fin n, if r < c then (i c + j c) * j r * G r c m else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
        by_cases h : r < c
        · simp [h, hsym c r]
        · simp [h]
      rw [hswap, add_assoc]
      congr 1
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases h : r < c
      · simp [h]; ring
      · simp [h]
    rw [hsplit, add_assoc]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => by ring
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases h : r < c
      · simp only [h, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
        have hcoef : ∀ a b c' d : ZMod 2,
            a * b + c' * d = ((a + c') * d + (b + d) * c') + (a + c') * (b + d) := by
          intro a b c' d
          rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
            rcases zmod2_cases c' with rfl | rfl <;> rcases zmod2_cases d with rfl | rfl <;> decide
        rw [hcoef (i r) (i c) (j r) (j c)]
        ring
      · simp [h]
  · intro R
    funext m
    simp only [Finset.sum_apply]
    have hsplit : ∀ c ∈ R,
        ∑ r ∈ R, G r c m = G c c m + ∑ r ∈ R.erase c, G r c m :=
      fun c hc => (Finset.add_sum_erase R (fun r => G r c m) hc).symm
    calc
      ∑ c ∈ R, ∑ r ∈ R, G r c m
        = ∑ c ∈ R, (G c c m + ∑ r ∈ R.erase c, G r c m) :=
            Finset.sum_congr rfl hsplit
      _ = (∑ c ∈ R, G c c m) + ∑ c ∈ R, ∑ r ∈ R.erase c, G r c m :=
            Finset.sum_add_distrib
      _ = ∑ r ∈ R, G r r m := by
          have hoff : ∑ c ∈ R, ∑ r ∈ R.erase c, G r c m = 0 := by
            have hlt_gt :
                ∑ c ∈ R, ∑ r ∈ R.erase c, G r c m =
                (∑ c ∈ R, ∑ r ∈ R, if r < c then G r c m else 0) +
                (∑ c ∈ R, ∑ r ∈ R, if c < r then G r c m else 0) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun c _ => ?_
              rw [← Finset.sum_add_distrib, Finset.sum_erase_eq_sub (h := ‹c ∈ R›)]
              have hsub :
                  (∑ r ∈ R, G r c m) - G c c m =
                    ∑ r ∈ R, if r ≠ c then G r c m else 0 := by
                rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_ne',
                  Finset.sum_erase_eq_sub ‹c ∈ R›]
              rw [hsub]
              refine Finset.sum_congr rfl fun r _ => ?_
              rcases lt_trichotomy r c with h1 | rfl | h2
              · simp [h1, ne_of_lt h1, not_lt.mpr (le_of_lt h1)]
              · simp
              · simp [h2, ne_of_gt h2, not_lt.mpr (le_of_lt h2)]
            rw [hlt_gt]
            have hswap :
                (∑ c ∈ R, ∑ r ∈ R, if c < r then G r c m else 0) =
                (∑ c ∈ R, ∑ r ∈ R, if r < c then G r c m else 0) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun r _ => ?_
              by_cases h : r < c <;> simp [h, hsym c r]
            rw [hswap]
            exact zmod2_add_self _
          rw [hoff, add_zero]

/-- Binary integer encoding of an `n`-bit string `Fin n → ZMod 2`. -/
public def bitsToNat {n : ℕ} (x : Fin n → ZMod 2) : ℕ :=
  ∑ k : Fin n, (x k).val * 2 ^ k.val

/-- Full `n`-qubit / `n_f`-ancilla ACQST probability distribution Eq. (4) / Eq. (B1). -/
public noncomputable def acqstProb {n nf : ℕ}
    (G : Fin n → Fin n → (Fin nf → ZMod 2))
    (α β : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ℝ)
    (q : Fin n → ZMod 2) (f : Fin nf → ZMod 2) : ℝ :=
  (1 / (2 : ℝ) ^ (n + nf)) +
    (2 / (2 : ℝ) ^ (n + nf)) *
      ∑ p ∈ Finset.univ.filter (fun p : (Fin n → ZMod 2) × (Fin n → ZMod 2) =>
          bitsToNat p.2 < bitsToNat p.1),
        ((↑(α p.1 p.2) + ↑(β p.1 p.2) * Complex.I) *
          phaseEval (p.1 + p.2) (physicalNegMask G p.1 p.2) (gatePhaseMask G p.1 p.2) q f).re

/-- **Main Global Self-Retaining Cancellation Theorem (Appendix B, Eqs. 4–5, 23, B1–B17)**:
for ANY symmetric linearly independent binary Gate Matrix `G` (`IsLinearlyIndependentGateMatrix G`),
and ANY off-diagonal parameters `(α, β)`:
1. **Normalization**: `∑_{q,f} P(q, f) = 1`;
2. **Global Self-Retaining Cancellation (Eq. 5)**: for every pair `(i, j)` with `i > j`, the four
   selective sums over `L_{i,j}(q,f) ∈ {1, -1, -i, i}` equal **exact**
   `1/4 + α_{ij}/2`, `1/4 - α_{ij}/2`, `1/4 + β_{ij}/2`, `1/4 - β_{ij}/2`;
3. **Purity Sum-of-Squares Identity (Eq. 23)**:
   `2^(n + n_f) ∑_{q,f} P(q, f)² - 1 = 2 ∑_{i > j} (α_{ij}² + β_{ij}²)`. -/
public theorem global_self_retaining_cancellation_and_purity_eq23 {n nf : ℕ}
    (G : Fin n → Fin n → (Fin nf → ZMod 2))
    (hG : IsLinearlyIndependentGateMatrix G)
    (α β : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ℝ) :
    let pairs := Finset.univ.filter (fun p : (Fin n → ZMod 2) × (Fin n → ZMod 2) =>
      bitsToNat p.2 < bitsToNat p.1)
    (∑ p : (Fin n → ZMod 2) × (Fin nf → ZMod 2), acqstProb G α β p.1 p.2 = 1) ∧
    (∀ ij ∈ pairs,
      let L := fun q f => phaseEval (ij.1 + ij.2) (physicalNegMask G ij.1 ij.2)
        (gatePhaseMask G ij.1 ij.2) q f
      (∑ p ∈ Finset.univ.filter (fun p : (Fin n → ZMod 2) × (Fin nf → ZMod 2) => L p.1 p.2 = 1),
          acqstProb G α β p.1 p.2 = 1 / 4 + α ij.1 ij.2 / 2) ∧
      (∑ p ∈ Finset.univ.filter (fun p : (Fin n → ZMod 2) × (Fin nf → ZMod 2) => L p.1 p.2 = -1),
          acqstProb G α β p.1 p.2 = 1 / 4 - α ij.1 ij.2 / 2) ∧
      (∑ p ∈ Finset.univ.filter (fun p : (Fin n → ZMod 2) × (Fin nf → ZMod 2) => L p.1 p.2 = -Complex.I),
          acqstProb G α β p.1 p.2 = 1 / 4 + β ij.1 ij.2 / 2) ∧
      (∑ p ∈ Finset.univ.filter (fun p : (Fin n → ZMod 2) × (Fin nf → ZMod 2) => L p.1 p.2 = Complex.I),
          acqstProb G α β p.1 p.2 = 1 / 4 - β ij.1 ij.2 / 2)) ∧
    ((2 : ℝ) ^ (n + nf) *
        (∑ p : (Fin n → ZMod 2) × (Fin nf → ZMod 2), acqstProb G α β p.1 p.2 ^ 2) - 1 =
      2 * ∑ ij ∈ pairs, (α ij.1 ij.2 ^ 2 + β ij.1 ij.2 ^ 2)) := by
  intro pairs
  obtain ⟨hsym, hlin⟩ := hG
  have ⟨hmask, hB15⟩ := alg1_mask_eq_physical_and_eqB15 G hsym
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (n + nf) := by positivity
  have h2ne : (2 : ℝ) ^ (n + nf) ≠ 0 := ne_of_gt h2pos
  have hcard_univ : (Fintype.card ((Fin n → ZMod 2) × (Fin nf → ZMod 2)) : ℝ) = (2 : ℝ) ^ (n + nf) := by
    simp [Fintype.card_prod, Fintype.card_pi, ZMod.card, pow_add]
  -- Helper: hetero-bit set R(ij) is nonempty, a ≠ 0, u ≠ 0
  have ha_ne : ∀ ij ∈ pairs, ij.1 + ij.2 ≠ 0 := by
    intro ij hij h0
    simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hij
    have heq : ij.1 = ij.2 := funext fun k => zmod2_eq_of_add_eq_zero (congrFun h0 k)
    rw [heq] at hij
    exact lt_irrefl _ hij
  have hu_eq_B15 : ∀ ij : (Fin n → ZMod 2) × (Fin n → ZMod 2),
      let R := Finset.univ.filter fun k : Fin n => ij.1 k + ij.2 k ≠ 0
      gatePhaseMask G ij.1 ij.2 = ∑ c : Fin n, (ij.1 c + ij.2 c) • (∑ r ∈ R, G r c) := by
    intro ij R
    have hu1 : gatePhaseMask G ij.1 ij.2 = ∑ r ∈ R, G r r := by
      unfold gatePhaseMask
      rw [← Finset.sum_subset (Finset.subset_univ R)]
      · refine Finset.sum_congr rfl fun k hk => ?_
        simp only [R, Finset.mem_filter] at hk
        have h1 : ij.1 k + ij.2 k = 1 := (zmod2_cases _).resolve_left hk.2
        rw [h1, one_smul]
      · intro k _ hk
        simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hk
        rw [hk, zero_smul]
    rw [hu1, ← hB15 R]
    rw [← Finset.sum_subset (Finset.subset_univ R)]
    · refine Finset.sum_congr rfl fun c hc => ?_
      simp only [R, Finset.mem_filter] at hc
      have h1 : ij.1 c + ij.2 c = 1 := (zmod2_cases _).resolve_left hc.2
      rw [h1, one_smul]
    · intro c _ hc
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hc
      rw [hc, zero_smul]
  have hu_ne : ∀ ij ∈ pairs, gatePhaseMask G ij.1 ij.2 ≠ 0 := by
    intro ij hij h0
    let R := Finset.univ.filter fun k : Fin n => ij.1 k + ij.2 k ≠ 0
    have hR : R.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      apply ha_ne ij hij
      funext k
      by_contra hk
      have : k ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
      rw [h] at this
      exact Finset.notMem_empty k this
    have hlam := hlin R hR (ij.1 + ij.2) (by simpa [R, Pi.add_apply] using (hu_eq_B15 ij).symm.trans h0)
    exact ha_ne ij hij hlam
  -- Pairwise cancellation condition for any two distinct pairs in `pairs`
  have hpair_cond : ∀ ij₁ ∈ pairs, ∀ ij₂ ∈ pairs, ij₁ ≠ ij₂ →
      (ij₁.1 + ij₁.2 ≠ ij₂.1 + ij₂.2) ∨
      (ij₁.1 + ij₁.2 = ij₂.1 + ij₂.2 ∧
       gatePhaseMask G ij₁.1 ij₁.2 = gatePhaseMask G ij₂.1 ij₂.2 ∧
       physicalNegMask G ij₁.1 ij₁.2 ≠ physicalNegMask G ij₂.1 ij₂.2 ∧
       physicalNegMask G ij₁.1 ij₁.2 + physicalNegMask G ij₂.1 ij₂.2 ≠
         gatePhaseMask G ij₁.1 ij₁.2) := by
    intro ij₁ h1 ij₂ h2 hne
    by_cases ha : ij₁.1 + ij₁.2 = ij₂.1 + ij₂.2
    · right
      have hu_eq : gatePhaseMask G ij₁.1 ij₁.2 = gatePhaseMask G ij₂.1 ij₂.2 := by
        unfold gatePhaseMask
        refine Finset.sum_congr rfl fun k _ => by rw [show ij₁.1 k + ij₁.2 k = ij₂.1 k + ij₂.2 k from congrFun ha k]
      have hF2_eq : alg1MaskF2 G ij₁.1 ij₁.2 = alg1MaskF2 G ij₂.1 ij₂.2 := by
        unfold alg1MaskF2
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
        have hr : ij₁.1 r + ij₁.2 r = ij₂.1 r + ij₂.2 r := congrFun ha r
        have hc : ij₁.1 c + ij₁.2 c = ij₂.1 c + ij₂.2 c := congrFun ha c
        rw [hr, hc]
      let R := Finset.univ.filter fun k : Fin n => ij₁.1 k + ij₁.2 k ≠ 0
      have hR : R.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        apply ha_ne ij₁ h1
        funext k
        by_contra hk
        have : k ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
        rw [h] at this; exact Finset.notMem_empty k this
      have hF1_eq : ∀ (x y : Fin n → ZMod 2), x + y = ij₁.1 + ij₁.2 →
          alg1MaskF1 G x y = ∑ c : Fin n, y c • (∑ r ∈ R, G r c) := by
        intro x y hxy
        unfold alg1MaskF1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.smul_sum, ← Finset.sum_subset (Finset.subset_univ R)]
        · refine Finset.sum_congr rfl fun r hr => ?_
          simp only [R, Finset.mem_filter] at hr
          have h1r : x r + y r = 1 := by
            rw [show x r + y r = ij₁.1 r + ij₁.2 r from congrFun hxy r]
            exact (zmod2_cases _).resolve_left hr.2
          rw [h1r, one_mul]
        · intro r _ hr
          simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hr
          have h0r : x r + y r = 0 := by
            rw [show x r + y r = ij₁.1 r + ij₁.2 r from congrFun hxy r]; exact hr
          rw [h0r, zero_mul, zero_smul]
      have hdiff : physicalNegMask G ij₁.1 ij₁.2 + physicalNegMask G ij₂.1 ij₂.2 =
          ∑ c : Fin n, (ij₁.2 c + ij₂.2 c) • (∑ r ∈ R, G r c) := by
        rw [hmask, hmask, hF2_eq, hF1_eq ij₁.1 ij₁.2 rfl, hF1_eq ij₂.1 ij₂.2 ha.symm]
        have hF2_cancel : ∀ X Y Z : Fin nf → ZMod 2, (X + Z) + (Y + Z) = X + Y := by
          intro X Y Z; funext m
          calc
            X m + Z m + (Y m + Z m) = X m + Y m + (Z m + Z m) := by ring
            _ = X m + Y m := by rw [zmod2_add_self, add_zero]
        rw [hF2_cancel, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c _ => (add_smul _ _ _).symm
      refine ⟨ha, hu_eq, ?_, ?_⟩
      · intro hbeq
        have hsum0 : ∑ c : Fin n, (ij₁.2 c + ij₂.2 c) • (∑ r ∈ R, G r c) = 0 := by
          rw [← hdiff, hbeq]; funext m; exact zmod2_add_self _
        have hlam0 := hlin R hR (ij₁.2 + ij₂.2) hsum0
        have hj_eq : ij₁.2 = ij₂.2 := funext fun k => zmod2_eq_of_add_eq_zero (congrFun hlam0 k)
        have hi_eq : ij₁.1 = ij₂.1 := by
          funext k
          have hk := congrFun ha k
          simp only [Pi.add_apply, hj_eq] at hk
          exact zmod2_cancel_right hk
        exact hne (Prod.ext hi_eq hj_eq)
      · intro hbu
        have hsum0 : ∑ c : Fin n, (ij₁.2 c + ij₂.2 c + (ij₁.1 c + ij₁.2 c)) • (∑ r ∈ R, G r c) = 0 := by
          have hadd :
              (∑ c : Fin n, (ij₁.2 c + ij₂.2 c + (ij₁.1 c + ij₁.2 c)) • (∑ r ∈ R, G r c)) =
              (∑ c : Fin n, (ij₁.2 c + ij₂.2 c) • (∑ r ∈ R, G r c)) +
              (∑ c : Fin n, (ij₁.1 c + ij₁.2 c) • (∑ r ∈ R, G r c)) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun c _ => add_smul _ _ _
          rw [hadd, ← hdiff, ← hu_eq_B15 ij₁, hbu]
          funext m; exact zmod2_add_self _
        have hlam0 := hlin R hR (fun c => ij₁.2 c + ij₂.2 c + (ij₁.1 c + ij₁.2 c)) hsum0
        have hcross : ij₁.1 = ij₂.2 := funext fun k => zmod2_eq_of_triple (congrFun hlam0 k)
        have hcross2 : ij₂.1 = ij₁.2 := by
          funext k
          have hk := congrFun ha k
          simp only [Pi.add_apply, hcross] at hk
          rw [add_comm (ij₂.2 k) (ij₁.2 k)] at hk
          exact (zmod2_cancel_right hk).symm
        simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        rw [hcross] at h1
        rw [hcross2] at h2
        exact lt_asymm h1 h2
    · exact Or.inl ha
  -- Helper: column sum of Re((α + iβ) L) over all outcomes is 0
  have hcol_sum_zero : ∀ ij ∈ pairs,
      ∑ p : (Fin n → ZMod 2) × (Fin nf → ZMod 2),
        ((↑(α ij.1 ij.2) + ↑(β ij.1 ij.2) * Complex.I) *
          phaseEval (ij.1 + ij.2) (physicalNegMask G ij.1 ij.2)
            (gatePhaseMask G ij.1 ij.2) p.1 p.2).re = 0 := by
    intro ij hij
    rw [← Complex.re_sum, ← Finset.mul_sum, Fintype.sum_prod_type,
        sum_phaseEval_zero (ha_ne ij hij), mul_zero, Complex.zero_re]
  -- 1. Normalization
  have hnorm : ∑ p : (Fin n → ZMod 2) × (Fin nf → ZMod 2), acqstProb G α β p.1 p.2 = 1 := by
    unfold acqstProb
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_univ]
    rw [Finset.sum_comm]
    have hzero : ∑ ij ∈ pairs,
        ∑ p : (Fin n → ZMod 2) × (Fin nf → ZMod 2),
          ((↑(α ij.1 ij.2) + ↑(β ij.1 ij.2) * Complex.I) *
            phaseEval (ij.1 + ij.2) (physicalNegMask G ij.1 ij.2)
              (gatePhaseMask G ij.1 ij.2) p.1 p.2).re = 0 :=
      Finset.sum_eq_zero hcol_sum_zero
    rw [hzero, mul_zero, add_zero]
    field_simp [h2ne]
  -- 2. Global Self-Retaining Cancellation (Eq. 5)
  have hsel_all : ∀ ij ∈ pairs,
      let L := fun q f => phaseEval (ij.1 + ij.2) (physicalNegMask G ij.1 ij.2)
        (gatePhaseMask G ij.1 ij.2) q f
      (∑ p ∈ Finset.univ.filter (fun p : (Fin n → ZMod 2) × (Fin nf → ZMod 2) => L p.1 p.2 = 1),
          acqstProb G α β p.1 p.2 = 1 / 4 + α ij.1 ij.2 / 2) ∧
      (∑ p ∈ Finset.univ.filter (fun p : (Fin n → ZMod 2) × (Fin nf → ZMod 2) => L p.1 p.2 = -1),
          acqstProb G α β p.1 p.2 = 1 / 4 - α ij.1 ij.2 / 2) ∧
      (∑ p ∈ Finset.univ.filter (fun p : (Fin n → ZMod 2) × (Fin nf → ZMod 2) => L p.1 p.2 = -Complex.I),
          acqstProb G α β p.1 p.2 = 1 / 4 + β ij.1 ij.2 / 2) ∧
      (∑ p ∈ Finset.univ.filter (fun p : (Fin n → ZMod 2) × (Fin nf → ZMod 2) => L p.1 p.2 = Complex.I),
          acqstProb G α β p.1 p.2 = 1 / 4 - β ij.1 ij.2 / 2) := by
    intro ij hij L
    have hlevel : ∀ (v : ℂ) (hv : v = 1 ∨ v = -1 ∨ v = Complex.I ∨ v = -Complex.I),
        ∑ p ∈ Finset.univ.filter (fun p : (Fin n → ZMod 2) × (Fin nf → ZMod 2) => L p.1 p.2 = v),
          acqstProb G α β p.1 p.2 =
        1 / 4 + (((↑(α ij.1 ij.2) + ↑(β ij.1 ij.2) * Complex.I) * v).re) / 2 := by
      intro v hv
      let Sv := Finset.univ.filter (fun p : (Fin n → ZMod 2) × (Fin nf → ZMod 2) => L p.1 p.2 = v)
      have hcard_Sv : (Sv.card : ℝ) = (2 : ℝ) ^ (n + nf) / 4 := by
        have hc := condition_I_balanced_counts (b := physicalNegMask G ij.1 ij.2)
          (ha_ne ij hij) (hu_ne ij hij) v hv
        have hcR : (4 : ℝ) * (Sv.card : ℝ) = (2 : ℝ) ^ (n + nf) := by exact_mod_cast hc
        linarith
      unfold acqstProb
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [Finset.sum_const, nsmul_eq_mul, hcard_Sv, Finset.sum_comm]
      have hinner : ∀ ij' ∈ pairs,
          ∑ p ∈ Sv,
            ((↑(α ij'.1 ij'.2) + ↑(β ij'.1 ij'.2) * Complex.I) *
              phaseEval (ij'.1 + ij'.2) (physicalNegMask G ij'.1 ij'.2)
                (gatePhaseMask G ij'.1 ij'.2) p.1 p.2).re =
          if ij' = ij then
            ((2 : ℝ) ^ (n + nf) / 4) * ((↑(α ij.1 ij.2) + ↑(β ij.1 ij.2) * Complex.I) * v).re
          else 0 := by
        intro ij' hij'
        by_cases heq : ij' = ij
        · subst heq
          simp only [↓reduceIte]
          have hconst : ∀ p ∈ Sv,
              ((↑(α ij'.1 ij'.2) + ↑(β ij'.1 ij'.2) * Complex.I) * L p.1 p.2).re =
              ((↑(α ij'.1 ij'.2) + ↑(β ij'.1 ij'.2) * Complex.I) * v).re := by
            intro p hp; simp only [Sv, Finset.mem_filter] at hp; rw [hp.2]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hcard_Sv]
        · simp only [heq, ↓reduceIte]
          have hcancel := (conditions_II_III_self_retaining_cancellation
            (ha_ne ij hij) (ha_ne ij' hij') (hpair_cond ij hij ij' hij' (Ne.symm heq))).1 v hv
          rw [← Complex.re_sum, ← Finset.mul_sum, hcancel, mul_zero, Complex.zero_re]
      rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' pairs ij]
      simp only [hij, ↓reduceIte]
      field_simp [h2ne]
      ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hlevel 1 (Or.inl rfl)]; simp
    · rw [hlevel (-1) (Or.inr (Or.inl rfl))]; simp; ring
    · rw [hlevel (-Complex.I) (Or.inr (Or.inr (Or.inr rfl)))]; simp
    · rw [hlevel Complex.I (Or.inr (Or.inr (Or.inl rfl)))]; simp; ring
  -- 3. Purity Sum-of-Squares Identity (Eq. 23)
  have hpurity :
      (2 : ℝ) ^ (n + nf) *
          (∑ p : (Fin n → ZMod 2) × (Fin nf → ZMod 2), acqstProb G α β p.1 p.2 ^ 2) - 1 =
        2 * ∑ ij ∈ pairs, (α ij.1 ij.2 ^ 2 + β ij.1 ij.2 ^ 2) := by
    let term : ((Fin n → ZMod 2) × (Fin n → ZMod 2)) →
        ((Fin n → ZMod 2) × (Fin nf → ZMod 2)) → ℝ :=
      fun ij p => ((↑(α ij.1 ij.2) + ↑(β ij.1 ij.2) * Complex.I) *
        phaseEval (ij.1 + ij.2) (physicalNegMask G ij.1 ij.2)
          (gatePhaseMask G ij.1 ij.2) p.1 p.2).re
    -- Expand ∑_p (1/N + (2/N) S_p)² = 1/N + (4/N²) ∑_p S_p² since ∑_p S_p = 0
    have hS_sum : ∑ p : (Fin n → ZMod 2) × (Fin nf → ZMod 2), ∑ ij ∈ pairs, term ij p = 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero hcol_sum_zero
    have hdiag_sq : ∀ ij ∈ pairs,
        ∑ p : (Fin n → ZMod 2) × (Fin nf → ZMod 2), term ij p ^ 2 =
          ((2 : ℝ) ^ (n + nf) / 2) * (α ij.1 ij.2 ^ 2 + β ij.1 ij.2 ^ 2) := by
      intro ij hij
      rw [phaseEval_partition (ij.1 + ij.2) (physicalNegMask G ij.1 ij.2)
        (gatePhaseMask G ij.1 ij.2)]
      have hlv : ∀ (v : ℂ) (hv : v = 1 ∨ v = -1 ∨ v = Complex.I ∨ v = -Complex.I),
          ∑ p ∈ Finset.univ.filter (fun p : (Fin n → ZMod 2) × (Fin nf → ZMod 2) =>
              phaseEval (ij.1 + ij.2) (physicalNegMask G ij.1 ij.2)
                (gatePhaseMask G ij.1 ij.2) p.1 p.2 = v), term ij p ^ 2 =
          ((2 : ℝ) ^ (n + nf) / 4) * (((↑(α ij.1 ij.2) + ↑(β ij.1 ij.2) * Complex.I) * v).re) ^ 2 := by
        intro v hv
        have hc := condition_I_balanced_counts (b := physicalNegMask G ij.1 ij.2)
          (ha_ne ij hij) (hu_ne ij hij) v hv
        have hcR : (4 : ℝ) * ((Finset.univ.filter (fun p : (Fin n → ZMod 2) × (Fin nf → ZMod 2) =>
            phaseEval (ij.1 + ij.2) (physicalNegMask G ij.1 ij.2)
              (gatePhaseMask G ij.1 ij.2) p.1 p.2 = v)).card : ℝ) = (2 : ℝ) ^ (n + nf) := by
          exact_mod_cast hc
        have hconst : ∀ p ∈ Finset.univ.filter (fun p : (Fin n → ZMod 2) × (Fin nf → ZMod 2) =>
            phaseEval (ij.1 + ij.2) (physicalNegMask G ij.1 ij.2)
              (gatePhaseMask G ij.1 ij.2) p.1 p.2 = v),
            term ij p ^ 2 = (((↑(α ij.1 ij.2) + ↑(β ij.1 ij.2) * Complex.I) * v).re) ^ 2 := by
          intro p hp; simp only [Finset.mem_filter] at hp; simp only [term, hp.2]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
        have hdiv : ((Finset.univ.filter (fun p : (Fin n → ZMod 2) × (Fin nf → ZMod 2) =>
            phaseEval (ij.1 + ij.2) (physicalNegMask G ij.1 ij.2)
              (gatePhaseMask G ij.1 ij.2) p.1 p.2 = v)).card : ℝ) = (2 : ℝ) ^ (n + nf) / 4 := by
          linarith
        rw [hdiv]
      rw [hlv 1 (Or.inl rfl), hlv (-1) (Or.inr (Or.inl rfl)),
          hlv Complex.I (Or.inr (Or.inr (Or.inl rfl))),
          hlv (-Complex.I) (Or.inr (Or.inr (Or.inr rfl)))]
      simp only [mul_one, mul_neg, Complex.neg_re, Complex.add_re, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero,
        add_zero, Complex.add_im, Complex.mul_im, mul_one, zero_add]
      ring
    have hS_sq : ∑ p : (Fin n → ZMod 2) × (Fin nf → ZMod 2), (∑ ij ∈ pairs, term ij p) ^ 2 =
        ((2 : ℝ) ^ (n + nf) / 2) * ∑ ij ∈ pairs, (α ij.1 ij.2 ^ 2 + β ij.1 ij.2 ^ 2) := by
      simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hinner : ∀ ij₁ ∈ pairs,
          ∑ p : (Fin n → ZMod 2) × (Fin nf → ZMod 2), ∑ ij₂ ∈ pairs, term ij₁ p * term ij₂ p =
          ((2 : ℝ) ^ (n + nf) / 2) * (α ij₁.1 ij₁.2 ^ 2 + β ij₁.1 ij₁.2 ^ 2) := by
        intro ij₁ h1
        rw [Finset.sum_comm]
        have hstep : ∀ ij₂ ∈ pairs,
            ∑ p : (Fin n → ZMod 2) × (Fin nf → ZMod 2), term ij₁ p * term ij₂ p =
            if ij₂ = ij₁ then
              ((2 : ℝ) ^ (n + nf) / 2) * (α ij₁.1 ij₁.2 ^ 2 + β ij₁.1 ij₁.2 ^ 2)
            else 0 := by
          intro ij₂ h2
          by_cases heq : ij₂ = ij₁
          · subst heq
            simp only [↓reduceIte]
            simpa [sq] using hdiag_sq ij₂ h2
          · simp only [heq, ↓reduceIte]
            exact (conditions_II_III_self_retaining_cancellation
              (ha_ne ij₁ h1) (ha_ne ij₂ h2) (hpair_cond ij₁ h1 ij₂ h2 (Ne.symm heq))).2
              (α ij₁.1 ij₁.2) (β ij₁.1 ij₁.2) (α ij₂.1 ij₂.2) (β ij₂.1 ij₂.2)
        rw [Finset.sum_congr rfl hstep, Finset.sum_ite_eq' pairs ij₁]
        simp only [h1, ↓reduceIte]
      rw [Finset.sum_congr rfl hinner]
      refine Finset.sum_congr rfl fun ij _ => by ring
    have hprob_sq :
        ∑ p : (Fin n → ZMod 2) × (Fin nf → ZMod 2), acqstProb G α β p.1 p.2 ^ 2 =
        (1 / (2 : ℝ) ^ (n + nf)) +
          (4 / ((2 : ℝ) ^ (n + nf)) ^ 2) *
            ∑ p : (Fin n → ZMod 2) × (Fin nf → ZMod 2), (∑ ij ∈ pairs, term ij p) ^ 2 := by
      have hexp : ∀ p : (Fin n → ZMod 2) × (Fin nf → ZMod 2),
          acqstProb G α β p.1 p.2 ^ 2 =
          (1 / ((2 : ℝ) ^ (n + nf)) ^ 2) +
          (4 / ((2 : ℝ) ^ (n + nf)) ^ 2) * (∑ ij ∈ pairs, term ij p) +
          (4 / ((2 : ℝ) ^ (n + nf)) ^ 2) * (∑ ij ∈ pairs, term ij p) ^ 2 := by
        intro p
        change (1 / (2 : ℝ) ^ (n + nf) + (2 / (2 : ℝ) ^ (n + nf)) * ∑ ij ∈ pairs, term ij p) ^ 2 = _
        ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_univ, hS_sum, mul_zero, add_zero]
      congr 1
      field_simp [h2ne]
    rw [hprob_sq, hS_sq]
    field_simp [h2ne]
    ring
  exact ⟨hnorm, hsel_all, hpurity⟩

/-! ## Section 3: Gate Matrix Constructions — Hankel `n_f = 2n - 1` (App. C),
`n_f = n` Impossibility (Sec. II B), & 2-Qubit Verification (Eqs. 2–3) -/

/-- One-hot basis vector `e_idx ∈ (Fin m → ZMod 2)` (a single-gate entry connecting one
auxiliary bit `idx`). -/
public def singleBitVec {m : ℕ} (idx : Fin m) : Fin m → ZMod 2 :=
  fun k => if k = idx then 1 else 0

/-- **Appendix C (Eq. C1, p. 38) — `n_f = 2n - 1` Hankel Single-Gate Matrix**:
for `n ≥ 1`, entry `(r, c)` connects the single auxiliary bit `r + c ∈ {0, ..., 2n - 2}`. -/
public def hankelGateMatrix (n : ℕ) (r c : Fin n) : Fin (2 * n - 1) → ZMod 2 :=
  singleBitVec ⟨r.val + c.val, by omega⟩

/-- **Appendix C Theorem (Eqs. C1–C2, p. 38)**:
for every `n ≥ 1`, the `n_f = 2n - 1` Hankel single-gate matrix is symmetric and linearly
independent over `ZMod 2` under every nonempty row combination. Consequently, it induces a valid
`n`-qubit ACQST protocol satisfying Global Self-Retaining Cancellation and Eq. (23). -/
public theorem hankel_gate_matrix_linearly_independent (n : ℕ) :
    IsLinearlyIndependentGateMatrix (hankelGateMatrix n) := by
  constructor
  · intro r c
    unfold hankelGateMatrix singleBitVec
    funext k
    simp [Nat.add_comm]
  · intro R hR lam hsum
    by_contra hlam
    -- Let c₀ be the least column with lam c₀ ≠ 0, and r₀ be the least row in R
    let C := Finset.univ.filter fun c : Fin n => lam c ≠ 0
    have hC : C.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      apply hlam
      funext c
      by_contra hc
      have : c ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩
      rw [h] at this; exact Finset.notMem_empty c this
    let c₀ : Fin n := C.min' hC
    let r₀ : Fin n := R.min' hR
    have hc₀_mem : c₀ ∈ C := Finset.min'_mem C hC
    have hr₀_mem : r₀ ∈ R := Finset.min'_mem R hR
    have hlam_c₀ : lam c₀ = 1 :=
      (zmod2_cases (lam c₀)).resolve_left (Finset.mem_filter.mp hc₀_mem).2
    -- Evaluate the column-XOR combination at bit position m₀ = r₀ + c₀
    let m₀ : Fin (2 * n - 1) := ⟨r₀.val + c₀.val, by omega⟩
    have hm₀_zero := congrFun hsum m₀
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hm₀_zero
    -- Only the single term (c = c₀, r = r₀) contributes 1 at bit m₀!
    have hterm : ∀ c : Fin n,
        lam c * (∑ r ∈ R, hankelGateMatrix n r c m₀) = if c = c₀ then 1 else 0 := by
      intro c
      by_cases hc : c = c₀
      · subst hc
        simp only [↓reduceIte, hlam_c₀, one_mul]
        have hinner : ∀ r ∈ R, hankelGateMatrix n r c₀ m₀ = if r = r₀ then 1 else 0 := by
          intro r _
          unfold hankelGateMatrix singleBitVec
          by_cases hr : r = r₀
          · subst hr; simp [m₀]
          · have hne : m₀ ≠ ⟨r.val + c₀.val, by omega⟩ := by
              intro h; apply hr; apply Fin.ext
              have hv := congrArg Fin.val h; simp [m₀] at hv; omega
            simp [hr, hne]
        rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' R r₀]
        simp only [hr₀_mem, ↓reduceIte]
      · simp only [hc, ↓reduceIte]
        by_cases hlc : lam c = 0
        · rw [hlc, zero_mul]
        · have hc_mem : c ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hlc⟩
          have hc_gt : c₀.val < c.val :=
            lt_of_le_of_ne (Finset.min'_le C c hc_mem) (fun h => hc (Fin.ext h).symm)
          have hinner : ∀ r ∈ R, hankelGateMatrix n r c m₀ = 0 := by
            intro r hr
            have hr_ge : r₀.val ≤ r.val := Finset.min'_le R r hr
            unfold hankelGateMatrix singleBitVec
            have hne : m₀ ≠ ⟨r.val + c.val, by omega⟩ := by
              intro h
              have hv := congrArg Fin.val h; simp [m₀] at hv; omega
            simp [hne]
          rw [Finset.sum_eq_zero hinner, mul_zero]
    rw [Finset.sum_congr rfl (fun c _ => hterm c), Finset.sum_ite_eq' Finset.univ c₀] at hm₀_zero
    simp only [Finset.mem_univ, ↓reduceIte] at hm₀_zero
    exact one_ne_zero hm₀_zero

/-- **Section II B Impossibility Theorem (p. 10)**:
for every `n ≥ 2`, NO single-gate matrix (`G r c = singleBitVec (M r c)`) with minimal auxiliary
bits `n_f = n` can be linearly independent! Proof: single-row linear independence forces each row
to be a permutation of `Fin n`, and pairwise row linear independence forces distinct entries in
every column (a Latin square); hence combining all `n` rows gives the all-ones vector `(1,…,1)` in
every column, so column 0 and column 1 sum to zero. -/
public theorem minimal_ancilla_single_gate_impossibility {n : ℕ} (hn : 2 ≤ n)
    (M : Fin n → Fin n → Fin n) :
    ¬ IsLinearlyIndependentGateMatrix (fun r c => singleBitVec (M r c)) := by
  intro ⟨_, hlin⟩
  -- Step 1: Every column c has distinct entries across all rows r (else {r₁, r₂} gives zero col c)
  have hcol_inj : ∀ c : Fin n, Function.Injective (fun r : Fin n => M r c) := by
    intro c r₁ r₂ heq
    by_contra hne
    let R : Finset (Fin n) := {r₁, r₂}
    have hR : R.Nonempty := ⟨r₁, Finset.mem_insert_self r₁ _⟩
    let lam : Fin n → ZMod 2 := fun j => if j = c then 1 else 0
    have hsum0 : ∑ j : Fin n, lam j • (∑ r ∈ R, singleBitVec (M r j)) = 0 := by
      have hsingle : ∀ j : Fin n, lam j • (∑ r ∈ R, singleBitVec (M r j)) =
          if j = c then ∑ r ∈ R, singleBitVec (M r c) else 0 := by
        intro j; by_cases hj : j = c <;> simp [lam, hj]
      rw [Finset.sum_congr rfl (fun j _ => hsingle j), Finset.sum_ite_eq' Finset.univ c]
      simp only [Finset.mem_univ, ↓reduceIte]
      dsimp only at heq
      rw [Finset.sum_pair hne, heq]
      funext k; exact zmod2_add_self _
    have hlam0 := hlin R hR lam hsum0
    have hc0 := congrFun hlam0 c
    simp [lam] at hc0
  -- Step 2: Since Fin n is finite, every column r ↦ M r c is surjective (bijective),
  -- so ∑_{r : Fin n} singleBitVec (M r c) is the all-ones vector for every column c!
  have hall_ones : ∀ c : Fin n, ∑ r : Fin n, singleBitVec (M r c) = fun _ => (1 : ZMod 2) := by
    intro c
    have hbij : Function.Bijective (fun r : Fin n => M r c) :=
      Finite.injective_iff_bijective.mp (hcol_inj c)
    funext k
    obtain ⟨r₀, hr₀⟩ := hbij.2 k
    simp only [Finset.sum_apply]
    have hterm : ∀ r : Fin n, singleBitVec (M r c) k = if r = r₀ then 1 else 0 := by
      intro r
      unfold singleBitVec
      by_cases hr : r = r₀
      · subst hr; simp [hr₀]
      · have hne : k ≠ M r c := fun h => hr (hcol_inj c (hr₀.trans h).symm)
        simp [hr, hne]
    rw [Finset.sum_congr rfl (fun r _ => hterm r), Finset.sum_ite_eq' Finset.univ r₀]
    simp only [Finset.mem_univ, ↓reduceIte]
  -- Step 3: For R = Finset.univ and lam = e_0 + e_1 (using n ≥ 2), the column sum is 0!
  let c0 : Fin n := ⟨0, by omega⟩
  let c1 : Fin n := ⟨1, by omega⟩
  have hc01 : c0 ≠ c1 := by intro h; have := congrArg Fin.val h; simp [c0, c1] at this
  have hU : (Finset.univ : Finset (Fin n)).Nonempty := ⟨c0, Finset.mem_univ c0⟩
  let lam : Fin n → ZMod 2 := fun c => if c = c0 ∨ c = c1 then 1 else 0
  have hsum0 : ∑ c : Fin n, lam c • (∑ r ∈ (Finset.univ : Finset (Fin n)), singleBitVec (M r c)) = 0 := by
    simp_rw [hall_ones]
    have hterm : ∀ c : Fin n,
        lam c • (fun _ : Fin n => (1 : ZMod 2)) =
          (if c = c0 then (fun _ : Fin n => (1 : ZMod 2)) else 0) +
          (if c = c1 then (fun _ : Fin n => (1 : ZMod 2)) else 0) := by
      intro c
      by_cases h0 : c = c0
      · subst h0; simp [lam, hc01]
      · by_cases h1 : c = c1
        · subst h1; simp [lam, h0]
        · simp [lam, h0, h1]
    rw [Finset.sum_congr rfl (fun c _ => hterm c), Finset.sum_add_distrib,
        Finset.sum_ite_eq' Finset.univ c0, Finset.sum_ite_eq' Finset.univ c1]
    simp only [Finset.mem_univ, ↓reduceIte]
    funext k; exact zmod2_add_self 1
  have hlam0 := hlin Finset.univ hU lam hsum0
  have h0 := congrFun hlam0 c0
  simp [lam] at h0

/-- **Eq. (2) (p. 4) — Explicit 2-Qubit ACQST Probability System**:
the exact 16-equation system for 2 target qubits `(q1, q2)` and 2 auxiliary (qu)bits `(f1, f2)`,
indexed by `Fin 2` readout bits. -/
public noncomputable def twoQubitEq2Prob
    (α10 β10 α20 β20 α21 β21 α30 β30 α31 β31 α32 β32 : ℝ)
    (q1 q2 f1 f2 : Fin 2) : ℝ :=
  match q1, q2, f1, f2 with
  | 0, 0, 0, 0 => 1/16 + (1/8) * ( α10 + α20 + α21 + α30 + α31 + α32)
  | 0, 0, 0, 1 => 1/16 + (1/8) * (-β10 + α20 + β21 + β30 - α31 + β32)
  | 0, 0, 1, 0 => 1/16 + (1/8) * ( α10 - β20 - β21 + β30 + β31 - α32)
  | 0, 0, 1, 1 => 1/16 + (1/8) * (-β10 - β20 + α21 - α30 - β31 - β32)
  | 0, 1, 0, 0 => 1/16 + (1/8) * (-α10 + α20 - α21 - α30 + α31 - α32)
  | 0, 1, 0, 1 => 1/16 + (1/8) * ( β10 + α20 - β21 - β30 - α31 - β32)
  | 0, 1, 1, 0 => 1/16 + (1/8) * (-α10 - β20 + β21 - β30 + β31 + α32)
  | 0, 1, 1, 1 => 1/16 + (1/8) * ( β10 - β20 - α21 + α30 - β31 + β32)
  | 1, 0, 0, 0 => 1/16 + (1/8) * ( α10 - α20 - α21 - α30 - α31 + α32)
  | 1, 0, 0, 1 => 1/16 + (1/8) * (-β10 - α20 - β21 - β30 + α31 + β32)
  | 1, 0, 1, 0 => 1/16 + (1/8) * ( α10 + β20 + β21 - β30 - β31 - α32)
  | 1, 0, 1, 1 => 1/16 + (1/8) * (-β10 + β20 - α21 + α30 + β31 - β32)
  | 1, 1, 0, 0 => 1/16 + (1/8) * (-α10 - α20 + α21 + α30 - α31 - α32)
  | 1, 1, 0, 1 => 1/16 + (1/8) * ( β10 - α20 + β21 + β30 + α31 - β32)
  | 1, 1, 1, 0 => 1/16 + (1/8) * (-α10 + β20 - β21 + β30 - β31 + α32)
  | 1, 1, 1, 1 => 1/16 + (1/8) * ( β10 + β20 + α21 - α30 + β31 + β32)

/-- **Eqs. (2)–(3) & Eq. (23) Two-Qubit Exact Verification (pp. 4–5, 12)**:
for arbitrary 12 off-diagonal parameters `(α_{ij}, β_{ij})`, the 16 printed equations of Eq. (2)
satisfy exact normalization `∑ P = 1`, exact Eq. (3) selective summations
`P{+α₁₀} = 1/4 + α₁₀/2`, `P{-α₁₀} = 1/4 - α₁₀/2`, `P{+β₁₀} = 1/4 + β₁₀/2`, `P{-β₁₀} = 1/4 - β₁₀/2`,
and exact Eq. (23) `16 ∑ P² - 1 = 2 (α₁₀² + β₁₀² + α₂₀² + β₂₀² + α₂₁² + β₂₁² + α₃₀² + β₃₀² + α₃₁² + β₃₁² + α₃₂² + β₃₂²)`. -/
public theorem two_qubit_eq2_eq3_eq23_exact
    (α10 β10 α20 β20 α21 β21 α30 β30 α31 β31 α32 β32 : ℝ) :
    let P := twoQubitEq2Prob α10 β10 α20 β20 α21 β21 α30 β30 α31 β31 α32 β32
    (∑ q1 : Fin 2, ∑ q2 : Fin 2, ∑ f1 : Fin 2, ∑ f2 : Fin 2, P q1 q2 f1 f2 = 1) ∧
    (P 0 0 0 0 + P 0 0 1 0 + P 1 0 0 0 + P 1 0 1 0 = 1 / 4 + α10 / 2) ∧
    (P 0 1 0 0 + P 0 1 1 0 + P 1 1 0 0 + P 1 1 1 0 = 1 / 4 - α10 / 2) ∧
    (P 0 1 0 1 + P 0 1 1 1 + P 1 1 0 1 + P 1 1 1 1 = 1 / 4 + β10 / 2) ∧
    (P 0 0 0 1 + P 0 0 1 1 + P 1 0 0 1 + P 1 0 1 1 = 1 / 4 - β10 / 2) ∧
    (16 * (∑ q1 : Fin 2, ∑ q2 : Fin 2, ∑ f1 : Fin 2, ∑ f2 : Fin 2, P q1 q2 f1 f2 ^ 2) - 1 =
      2 * (α10 ^ 2 + β10 ^ 2 + α20 ^ 2 + β20 ^ 2 + α21 ^ 2 + β21 ^ 2 +
           α30 ^ 2 + β30 ^ 2 + α31 ^ 2 + β31 ^ 2 + α32 ^ 2 + β32 ^ 2)) := by
  intro P
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Fin.sum_univ_two, P, twoQubitEq2Prob]; ring
  · simp only [P, twoQubitEq2Prob]; ring
  · simp only [P, twoQubitEq2Prob]; ring
  · simp only [P, twoQubitEq2Prob]; ring
  · simp only [P, twoQubitEq2Prob]; ring
  · simp only [Fin.sum_univ_two, P, twoQubitEq2Prob]; ring

/-! ## Section 4: Estimators, Bias/Variance & Optimal Allocations (Eqs. 5–12 & App. A) -/

/-- Exact binomial probability `P(X = k) = C(N, k) p^k (1 - p)^(N - k)` on `k ∈ {0, ..., N}`. -/
public noncomputable def binomPMF (N : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  (Nat.choose N k : ℝ) * p ^ k * (1 - p) ^ (N - k)

private lemma choose_absorption (n k : ℕ) :
    (k + 1) * Nat.choose (n + 1) (k + 1) = (n + 1) * Nat.choose n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k' => simp [Nat.choose]
  | succ m ih =>
    cases k with
    | zero => simp
    | succ k' =>
      rw [Nat.choose_succ_succ (m + 1) (k' + 1)]
      have h1 := ih (k' + 1)
      have h2 := ih k'
      have h3 : (k' + 1 + 1) * (Nat.choose (m + 1) (k' + 1) + Nat.choose (m + 1) (k' + 1 + 1)) =
          (m + 1 + 1) * (Nat.choose m k' + Nat.choose m (k' + 1)) := by
        -- (k'+2) C(m+1,k'+1) + (k'+2) C(m+1,k'+2) = (k'+1) C(m+1,k'+1) + C(m+1,k'+1) + (m+1) C(m,k'+1)
        -- = (m+1) C(m,k') + C(m+1,k'+1) + (m+1) C(m,k'+1) = (m+1)(C(m,k')+C(m,k'+1)) + (C(m,k')+C(m,k'+1))
        have hp : Nat.choose (m + 1) (k' + 1) = Nat.choose m k' + Nat.choose m (k' + 1) :=
          Nat.choose_succ_succ m k'
        linarith
      rw [Nat.choose_succ_succ m k']
      exact h3

private lemma binomPMF_sum_one (N : ℕ) (p : ℝ) :
    ∑ k ∈ Finset.range (N + 1), binomPMF N p k = 1 := by
  have h := add_pow p (1 - p) N
  rw [add_sub_cancel, one_pow] at h
  rw [h]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold binomPMF; ring

private lemma binomPMF_mean (N : ℕ) (p : ℝ) :
    ∑ k ∈ Finset.range (N + 1), (k : ℝ) * binomPMF N p k = N * p := by
  cases N with
  | zero => simp [binomPMF]
  | succ n =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    have hterm : ∀ k ∈ Finset.range (n + 1),
        ((k + 1 : ℕ) : ℝ) * binomPMF (n + 1) p (k + 1) =
          ((n + 1 : ℕ) : ℝ) * p * binomPMF n p k := by
      intro k _
      unfold binomPMF
      have hchR : ((k + 1 : ℕ) : ℝ) * (Nat.choose (n + 1) (k + 1) : ℝ) =
          ((n + 1 : ℕ) : ℝ) * (Nat.choose n k : ℝ) := by
        exact_mod_cast choose_absorption n k
      rw [Nat.succ_sub_succ_eq_sub, pow_succ]
      calc
        ((k + 1 : ℕ) : ℝ) * ((Nat.choose (n + 1) (k + 1) : ℝ) * (p ^ k * p) * (1 - p) ^ (n - k))
          = (((k + 1 : ℕ) : ℝ) * (Nat.choose (n + 1) (k + 1) : ℝ)) * p ^ k * p * (1 - p) ^ (n - k) := by ring
        _ = ((n + 1 : ℕ) : ℝ) * (Nat.choose n k : ℝ) * p ^ k * p * (1 - p) ^ (n - k) := by rw [hchR]
        _ = ((n + 1 : ℕ) : ℝ) * p * ((Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k)) := by ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, binomPMF_sum_one, mul_one]

private lemma binomPMF_second_factorial (N : ℕ) (p : ℝ) :
    ∑ k ∈ Finset.range (N + 1), (k : ℝ) * ((k : ℝ) - 1) * binomPMF N p k =
      (N : ℝ) * ((N : ℝ) - 1) * p ^ 2 := by
  cases N with
  | zero => simp [binomPMF]
  | succ m =>
    cases m with
    | zero =>
      simp [Finset.sum_range_succ, binomPMF]
    | succ n =>
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      have hterm : ∀ k ∈ Finset.range (n + 1),
          ((k + 1 + 1 : ℕ) : ℝ) * (((k + 1 + 1 : ℕ) : ℝ) - 1) * binomPMF (n + 2) p (k + 1 + 1) =
            ((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1) * p ^ 2 * binomPMF n p k := by
        intro k _
        unfold binomPMF
        have h1 := choose_absorption (n + 1) (k + 1)
        have h2 := choose_absorption n k
        have hch : (k + 2) * (k + 1) * Nat.choose (n + 2) (k + 2) =
            (n + 2) * (n + 1) * Nat.choose n k := by
          calc
            (k + 2) * (k + 1) * Nat.choose (n + 2) (k + 2)
              = (k + 1) * ((k + 2) * Nat.choose (n + 2) (k + 2)) := by ring
            _ = (k + 1) * ((n + 2) * Nat.choose (n + 1) (k + 1)) := by rw [h1]
            _ = (n + 2) * ((k + 1) * Nat.choose (n + 1) (k + 1)) := by ring
            _ = (n + 2) * ((n + 1) * Nat.choose n k) := by rw [h2]
            _ = (n + 2) * (n + 1) * Nat.choose n k := by ring
        have hchR : ((k + 1 + 1 : ℕ) : ℝ) * (((k + 1 + 1 : ℕ) : ℝ) - 1) *
            (Nat.choose (n + 2) (k + 1 + 1) : ℝ) =
            ((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1) * (Nat.choose n k : ℝ) := by
          have hk : (((k + 1 + 1 : ℕ) : ℝ) - 1) = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
          have hn : (((n + 2 : ℕ) : ℝ) - 1) = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
          rw [hk, hn]
          exact_mod_cast hch
        have hsub : n + 2 - (k + 1 + 1) = n - k := by omega
        rw [hsub, show k + 1 + 1 = k + 2 from rfl, pow_add]
        calc
          ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) *
              ((Nat.choose (n + 2) (k + 2) : ℝ) * (p ^ k * p ^ 2) * (1 - p) ^ (n - k))
            = (((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) * (Nat.choose (n + 2) (k + 2) : ℝ)) *
                p ^ k * p ^ 2 * (1 - p) ^ (n - k) := by ring
          _ = (((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1) * (Nat.choose n k : ℝ)) *
                p ^ k * p ^ 2 * (1 - p) ^ (n - k) := by rw [hchR]
          _ = ((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1) * p ^ 2 *
                ((Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k)) := by ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, binomPMF_sum_one, mul_one]
      push_cast
      ring

/-- **Appendix A (Eqs. A1–A11) & Eq. (6) — Conditional vs Direct Frequency Estimator**:
for `P₁ = 1/4 + α/2`, `P₂ = 1/4 - α/2` (`P₁ + P₂ = 1/2`), conditional probability `P₁' = 1/2 + α`,
and `N ≥ 1` shots (`N_α ∼ Bin(N, 1/2)` and `N₁ | N_α ∼ Bin(N_α, P₁')`):
1. **Exact conditional expectation (Eq. A7)**: for `N_α ≥ 1`, `E[N₁/N_α - 1/2 | N_α] = α`;
2. **Exact marginal expectation (Eq. A8)**: setting `α̂ = 0` when `N_α = 0` yields exact bias
   `E[α̂] = (1 - (1/2)^N) α`;
3. **Exact conditional variance (Eq. A9)**: for `N_α ≥ 1`,
   `Var(N₁/N_α - 1/2 | N_α) = (1/4 - α²) / N_α`;
4. **Variance dominance (Eq. 6 vs Eq. A3)**: for `|α| ≤ 1/2` and `N > 0`,
   `(1 - 4α²) / (2N) ≤ (1 - 2α²) / (2N) ≤ 1 / (2N)`, with strict inequality whenever `α ≠ 0`. -/
public theorem appendix_A_conditional_estimator_bias_and_variance
    (N : ℕ) (α : ℝ) :
    (∀ nα : ℕ, 0 < nα →
      ∑ k ∈ Finset.range (nα + 1), ((k : ℝ) / (nα : ℝ) - 1 / 2) * binomPMF nα (1 / 2 + α) k = α) ∧
    (∑ nα ∈ Finset.range (N + 1),
      (if nα = 0 then (0 : ℝ) else α) * binomPMF N (1 / 2) nα = (1 - (1 / 2 : ℝ) ^ N) * α) ∧
    (∀ nα : ℕ, 0 < nα →
      ∑ k ∈ Finset.range (nα + 1),
        (((k : ℝ) / (nα : ℝ) - 1 / 2) - α) ^ 2 * binomPMF nα (1 / 2 + α) k =
        (1 / 4 - α ^ 2) / (nα : ℝ)) ∧
    (∀ M : ℝ, 0 < M →
      (1 - 4 * α ^ 2) / (2 * M) ≤ (1 - 2 * α ^ 2) / (2 * M) ∧
      (1 - 2 * α ^ 2) / (2 * M) ≤ 1 / (2 * M)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro nα hnα
    have hne : (nα : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hnα)
    have hsplit : ∀ k ∈ Finset.range (nα + 1),
        ((k : ℝ) / (nα : ℝ) - 1 / 2) * binomPMF nα (1 / 2 + α) k =
          (1 / (nα : ℝ)) * ((k : ℝ) * binomPMF nα (1 / 2 + α) k) -
          (1 / 2) * binomPMF nα (1 / 2 + α) k := fun k _ => by ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        binomPMF_mean, binomPMF_sum_one]
    field_simp [hne]
    ring
  · rw [Finset.sum_range_succ']
    simp only [↓reduceIte, zero_mul, add_zero]
    have hterm : ∀ k ∈ Finset.range N,
        (if k + 1 = 0 then (0 : ℝ) else α) * binomPMF N (1 / 2) (k + 1) =
          α * binomPMF N (1 / 2) (k + 1) := by
      intro k _; simp
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hsum1 := binomPMF_sum_one N (1 / 2)
    rw [Finset.sum_range_succ'] at hsum1
    have h0 : binomPMF N (1 / 2) 0 = (1 / 2 : ℝ) ^ N := by
      unfold binomPMF; norm_num
    have hrest : ∑ k ∈ Finset.range N, binomPMF N (1 / 2) (k + 1) = 1 - (1 / 2 : ℝ) ^ N := by
      linarith
    rw [hrest]; ring
  · intro nα hnα
    have hne : (nα : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hnα)
    let p : ℝ := 1 / 2 + α
    have hexp : ∀ k ∈ Finset.range (nα + 1),
        (((k : ℝ) / (nα : ℝ) - 1 / 2) - α) ^ 2 * binomPMF nα p k =
        (1 / (nα : ℝ) ^ 2) * ((k : ℝ) * ((k : ℝ) - 1) * binomPMF nα p k) +
        ((1 - 2 * (nα : ℝ) * p) / (nα : ℝ) ^ 2) * ((k : ℝ) * binomPMF nα p k) +
        p ^ 2 * binomPMF nα p k := by
      intro k _; dsimp only [p]; field_simp [hne]; ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
        binomPMF_second_factorial, binomPMF_mean, binomPMF_sum_one]
    dsimp only [p]
    field_simp [hne]
    ring
  · intro M hM
    have h2M : 0 < 2 * M := by positivity
    constructor <;> apply div_le_div_of_nonneg_right _ (le_of_lt h2M) <;> nlinarith [sq_nonneg α]

/-- **Eqs. (7)–(12) (p. 6) — Optimal Diagonal/Off-Diagonal Sample Allocations & Trace-Distance Rate**:
for Hilbert-space dimension `d ≥ 1` and total shots `N = N_diag + N_off` (`N_diag, N_off > 0`):
1. **Uniform per-element variance bound (Eq. 7)**: `1 / (4 N_diag) = 1 / N_off ↔ N_off = 4 N_diag`;
2. **Frobenius-optimal allocation (Eqs. 8–9)**:
   `(1 - 1/d) / N_diag + (d² - d) / N_off ≥ (d² + d - 1 - 1/d) / N`, with exact equality at the
   ratio `N_diag : N_off = 1 : d` (`N_diag = N / (d + 1)`, `N_off = d N / (d + 1)`);
3. **Trace-distance sample complexity (Eqs. 10–12)**: if `E[T(ρ̂, ρ)] ≤ (1/2) √(d · E[‖ρ̂ - ρ‖_F²])`
   and `E[‖ρ̂ - ρ‖_F²] ≤ (d² + d - 1 - 1/d) / N`, then
   `E[T(ρ̂, ρ)] ≤ (1/2) √((d³ + d² - d - 1) / N)`, which is `≤ ε` whenever
   `N ≥ (d³ + d² - d - 1) / (4 ε²)` (`O(d³ / ε²)`). -/
public theorem optimal_allocation_and_trace_distance_eq7_eq12
    {d N_diag N_off : ℝ} (hd : 1 ≤ d) (hNd : 0 < N_diag) (hNo : 0 < N_off) :
    (1 / (4 * N_diag) = 1 / N_off ↔ N_off = 4 * N_diag) ∧
    ((d ^ 2 + d - 1 - 1 / d) / (N_diag + N_off) ≤
      (1 - 1 / d) / N_diag + (d ^ 2 - d) / N_off) ∧
    (let N := N_diag + N_off
     (1 - 1 / d) / (N / (d + 1)) + (d ^ 2 - d) / (d * N / (d + 1)) =
       (d ^ 2 + d - 1 - 1 / d) / N) ∧
    (∀ (ET EF2 ε : ℝ), 0 < ε → 0 ≤ EF2 →
      ET ≤ (1 / 2) * Real.sqrt (d * EF2) →
      EF2 ≤ (d ^ 2 + d - 1 - 1 / d) / (N_diag + N_off) →
      ET ≤ (1 / 2) * Real.sqrt ((d ^ 3 + d ^ 2 - d - 1) / (N_diag + N_off)) ∧
      ((d ^ 3 + d ^ 2 - d - 1) / (4 * ε ^ 2) ≤ N_diag + N_off → ET ≤ ε)) := by
  have hd_pos : 0 < d := by linarith
  have hd_ne : d ≠ 0 := ne_of_gt hd_pos
  have hd1_pos : 0 < d + 1 := by linarith
  have hN_pos : 0 < N_diag + N_off := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · intro h
      have h4 : 4 * N_diag ≠ 0 := by positivity
      have ho : N_off ≠ 0 := ne_of_gt hNo
      field_simp [h4, ho] at h
      linarith
    · intro h; rw [h]
  · -- Exact Cauchy-Schwarz / sum-of-squares gap:
    -- ((1 - 1/d)/Nd + (d² - d)/No) - (d² + d - 1 - 1/d)/(Nd + No)
    -- = (d - 1) * (d * Nd - No)² / (d * Nd * No * (Nd + No)) ≥ 0!
    have hgap :
        ((1 - 1 / d) / N_diag + (d ^ 2 - d) / N_off) -
          (d ^ 2 + d - 1 - 1 / d) / (N_diag + N_off) =
        (d - 1) * (d * N_diag - N_off) ^ 2 / (d * N_diag * N_off * (N_diag + N_off)) := by
      field_simp [hd_ne, ne_of_gt hNd, ne_of_gt hNo, ne_of_gt hN_pos]
      ring
    have hnn : 0 ≤ (d - 1) * (d * N_diag - N_off) ^ 2 /
        (d * N_diag * N_off * (N_diag + N_off)) := by
      apply div_nonneg
      · exact mul_nonneg (by linarith) (sq_nonneg _)
      · positivity
    linarith
  · dsimp only
    field_simp [hd_ne, ne_of_gt hd1_pos, ne_of_gt hN_pos]
    ring
  · intro ET EF2 ε hε hEF2 hT hF
    have hmul : d * EF2 ≤ (d ^ 3 + d ^ 2 - d - 1) / (N_diag + N_off) := by
      have h1 := mul_le_mul_of_nonneg_left hF (le_of_lt hd_pos)
      have hEq : d * ((d ^ 2 + d - 1 - 1 / d) / (N_diag + N_off)) =
          (d ^ 3 + d ^ 2 - d - 1) / (N_diag + N_off) := by
        field_simp [hd_ne, ne_of_gt hN_pos]
      linarith
    have hT_bound : ET ≤ (1 / 2) * Real.sqrt ((d ^ 3 + d ^ 2 - d - 1) / (N_diag + N_off)) :=
      le_trans hT (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hmul) (by norm_num))
    refine ⟨hT_bound, ?_⟩
    intro hN_ge
    have hdiv : (d ^ 3 + d ^ 2 - d - 1) / (N_diag + N_off) ≤ (2 * ε) ^ 2 := by
      rw [div_le_iff₀ hN_pos]
      have h4ε : 0 < 4 * ε ^ 2 := by positivity
      have h1 := (div_le_iff₀ h4ε).mp hN_ge
      nlinarith
    have hsq : Real.sqrt ((d ^ 3 + d ^ 2 - d - 1) / (N_diag + N_off)) ≤ 2 * ε := by
      calc
        Real.sqrt ((d ^ 3 + d ^ 2 - d - 1) / (N_diag + N_off))
          ≤ Real.sqrt ((2 * ε) ^ 2) := Real.sqrt_le_sqrt hdiv
        _ = 2 * ε := Real.sqrt_sq (by linarith)
    linarith

/-! ## Section 5: Direct Purity Estimation Methods 1 & 2 & Confirmed Erratum `e001` (Eqs. 22–37) -/

/-- **Eq. (22) (p. 12) — Purity Decomposition**:
for any Hermitian matrix `ρ ∈ ℂ^{d × d}` (`ρᴴ = ρ`) with real diagonal `P_i = (ρ i i).re`,
off-diagonal real parts `α_{ij} = (ρ i j).re`, and imaginary parts `β_{ij} = (ρ i j).im`,
`Tr(ρ²) = ∑_i P_i² + ∑_{i ≠ j} (α_{ij}² + β_{ij}²)`. -/
public theorem purity_decomposition_eq22 {d : Type*} [Fintype d] [DecidableEq d]
    (ρ : Matrix d d ℂ) (hH : ρ.conjTranspose = ρ) :
    (Matrix.trace (ρ * ρ)).re =
      (∑ i : d, (ρ i i).re ^ 2) +
      ∑ i : d, ∑ j ∈ Finset.univ.erase i, ((ρ i j).re ^ 2 + (ρ i j).im ^ 2) := by
  have hji : ∀ i j : d, ρ j i = star (ρ i j) := fun i j => by
    have := congrFun (congrFun hH j) i
    simpa [Matrix.conjTranspose_apply] using this.symm
  have hdiag_im : ∀ i : d, (ρ i i).im = 0 := fun i => by
    have h := hji i i
    have him := congrArg Complex.im h
    simp at him
    linarith
  have hmul : ∀ i j : d, (ρ i j * ρ j i).re = (ρ i j).re ^ 2 + (ρ i j).im ^ 2 := by
    intro i j
    rw [hji i j]
    simp [Complex.mul_re]
    ring
  rw [Matrix.trace, Complex.re_sum]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  simp_rw [hmul]
  have hsplit : ∀ i : d,
      (∑ j : d, ((ρ i j).re ^ 2 + (ρ i j).im ^ 2)) =
        (ρ i i).re ^ 2 + ∑ j ∈ Finset.univ.erase i, ((ρ i j).re ^ 2 + (ρ i j).im ^ 2) := by
    intro i
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hdiag_im i]
    ring
  simp_rw [hsplit, Finset.sum_add_distrib]

/-- Empirical count `N_k(ω) = #{t : ω t = k}` for `N` i.i.d. samples `ω : Fin N → Fin K`. -/
public def sampleCount {N K : ℕ} (ω : Fin N → Fin K) (k : Fin K) : ℕ :=
  (Finset.univ.filter fun t : Fin N => ω t = k).card

/-- Product probability weight `∏_t p(ω t)` of a sample trajectory `ω : Fin N → Fin K`. -/
public noncomputable def trajProb {N K : ℕ} (p : Fin K → ℝ) (ω : Fin N → Fin K) : ℝ :=
  ∏ t : Fin N, p (ω t)

private lemma trajProb_sum_one {N K : ℕ} (p : Fin K → ℝ) (hp : ∑ k : Fin K, p k = 1) :
    ∑ ω : Fin N → Fin K, trajProb p ω = 1 := by
  unfold trajProb
  rw [← Fintype.prod_sum]
  simp [hp]

/-- Helper: expectation of `∏_{s ∈ S} 1_{ω s = g s}` over all `N`-shot trajectories equals
`∏_{s ∈ S} p (g s)` (independence of distinct shots). -/
private lemma expected_prod_indicators {N K : ℕ} (p : Fin K → ℝ) (hp : ∑ k : Fin K, p k = 1)
    (S : Finset (Fin N)) (g : Fin N → Fin K) :
    ∑ ω : Fin N → Fin K,
      (if ∀ s ∈ S, ω s = g s then (1 : ℝ) else 0) * trajProb p ω =
    ∏ s ∈ S, p (g s) := by
  let f : Fin N → Fin K → ℝ := fun t x => if t ∈ S then (if x = g t then p x else 0) else p x
  have hterm : ∀ ω : Fin N → Fin K,
      (if ∀ s ∈ S, ω s = g s then (1 : ℝ) else 0) * trajProb p ω = ∏ t : Fin N, f t (ω t) := by
    intro ω
    by_cases h : ∀ s ∈ S, ω s = g s
    · rw [ite_eq_left_iff.mpr (fun hn => absurd h hn), one_mul]
      unfold trajProb
      refine Finset.prod_congr rfl fun t _ => ?_
      by_cases ht : t ∈ S
      · simp [f, ht, h t ht]
      · simp [f, ht]
    · rw [ite_eq_right_iff.mpr (fun hy => absurd hy h), zero_mul]
      push Not at h
      obtain ⟨s₀, hs₀, hne⟩ := h
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ s₀) (by simp [f, hs₀, hne])
  simp_rw [hterm, ← Fintype.prod_sum]
  have hfac : ∀ t : Fin N, ∑ x : Fin K, f t x = if t ∈ S then p (g t) else 1 := by
    intro t
    by_cases ht : t ∈ S
    · simp [f, ht]
    · simp [f, ht, hp]
  simp_rw [hfac]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
  refine Finset.prod_congr ?_ (fun _ _ => rfl)
  ext t; simp

/-- **Eqs. (24), (26), (30) & (28) (pp. 12–13) — Multinomial Squared-Count U-Statistic, Exact
Variance Formula & Method 1 Upper Bound**:
for `N ≥ 2` i.i.d. draws from ANY discrete distribution `p : Fin K → ℝ` (`∑_k p_k = 1`):
1. **Unbiasedness (Eq. 24)**: `E[(∑_k N_k² - N) / (N (N - 1))] = ∑_k p_k²` (and exact `E[∑_k N_k²] = N + N(N-1) ∑ p_k²`);
2. **Exact Variance Formula (Eq. 26 & Eq. 30)**:
   `Var(∑_k N_k²) = 2 N (N - 1) ∑ p_k² - 2 N (N - 1)(2N - 3) (∑ p_k²)² + 4 N (N - 1)(N - 2) ∑ p_k³`;
3. **Method 1 Purity Variance Upper Bound (Eq. 28)**: if `∑ P_{qf}² = (1 + γ) / 2^(n + n_f)` and
   `∑ P_{qf}³ ≤ (∑ P_{qf}²) / 2^(n_f)` (from `P_{qf} ≤ 2^(-n_f)`), then the scaled estimator
   `γ̂ = 2^(n + n_f) (∑ N_{qf}² - N) / (N (N - 1)) - 1` has variance at most
   `2 · 2^(n + n_f) / (N (N - 1)) · (1 + γ) - (4N - 6) / (N (N - 1)) · (1 + γ)² + 2^n · 4(N - 2) / (N (N - 1)) · (1 + γ)`. -/
public theorem multinomial_squared_count_unbiased_and_variance_eq24_eq28
    {N K : ℕ} (hN : 2 ≤ N) (p : Fin K → ℝ) (hp : ∑ k : Fin K, p k = 1) :
    let S2 : (Fin N → Fin K) → ℝ := fun ω => ∑ k : Fin K, (sampleCount ω k : ℝ) ^ 2
    let p2 : ℝ := ∑ k : Fin K, p k ^ 2
    let p3 : ℝ := ∑ k : Fin K, p k ^ 3
    (∑ ω : Fin N → Fin K, S2 ω * trajProb p ω = (N : ℝ) + (N : ℝ) * ((N : ℝ) - 1) * p2) ∧
    (∑ ω : Fin N → Fin K, ((S2 ω - (N : ℝ)) / ((N : ℝ) * ((N : ℝ) - 1))) * trajProb p ω = p2) ∧
    (∑ ω : Fin N → Fin K, (S2 ω - ((N : ℝ) + (N : ℝ) * ((N : ℝ) - 1) * p2)) ^ 2 * trajProb p ω =
      2 * (N : ℝ) * ((N : ℝ) - 1) * p2 -
      2 * (N : ℝ) * ((N : ℝ) - 1) * (2 * (N : ℝ) - 3) * p2 ^ 2 +
      4 * (N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * p3) ∧
    (∀ (n nf : ℕ) (γ : ℝ),
      p2 = (1 + γ) / (2 : ℝ) ^ (n + nf) →
      p3 ≤ p2 / (2 : ℝ) ^ nf →
      let scale : ℝ := (2 : ℝ) ^ (n + nf) / ((N : ℝ) * ((N : ℝ) - 1))
      scale ^ 2 *
        (2 * (N : ℝ) * ((N : ℝ) - 1) * p2 -
         2 * (N : ℝ) * ((N : ℝ) - 1) * (2 * (N : ℝ) - 3) * p2 ^ 2 +
         4 * (N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * p3) ≤
      2 * (2 : ℝ) ^ (n + nf) / ((N : ℝ) * ((N : ℝ) - 1)) * (1 + γ) -
      (4 * (N : ℝ) - 6) / ((N : ℝ) * ((N : ℝ) - 1)) * (1 + γ) ^ 2 +
      (2 : ℝ) ^ n * (4 * ((N : ℝ) - 2) / ((N : ℝ) * ((N : ℝ) - 1))) * (1 + γ)) := by
  intro S2 p2 p3
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hNm2_nn : (0 : ℝ) ≤ (N : ℝ) - 2 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hNN1_ne : (N : ℝ) * ((N : ℝ) - 1) ≠ 0 := by positivity
  -- Rewrite S2 ω = N + ∑_{t₁ ≠ t₂} 1_{ω t₁ = ω t₂}!
  -- Using collisions C(ω) = ∑_{t₁, t₂ : Fin N} (if t₁ ≠ t₂ ∧ ω t₁ = ω t₂ then 1 else 0),
  -- S2 ω = N + C(ω) where C(ω) = ∑_{t₁ ≠ t₂} 1_{ω t₁ = ω t₂}.
  let eqInd : (Fin N → Fin K) → Fin N → Fin N → ℝ :=
    fun ω s t => if ω s = ω t then 1 else 0
  have hS2_eq : ∀ ω : Fin N → Fin K, S2 ω = ∑ s : Fin N, ∑ t : Fin N, eqInd ω s t := by
    intro ω
    have hcnt : ∀ k : Fin K, (sampleCount ω k : ℝ) = ∑ s : Fin N, if ω s = k then (1 : ℝ) else 0 := by
      intro k; unfold sampleCount; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsq : ∀ k : Fin K, (sampleCount ω k : ℝ) ^ 2 =
        ∑ s : Fin N, ∑ t : Fin N, if ω s = k ∧ ω t = k then (1 : ℝ) else 0 := by
      intro k
      rw [sq, hcnt k, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases hs : ω s = k <;> by_cases ht : ω t = k <;> simp [hs, ht]
    dsimp only [S2]
    simp_rw [hsq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases hst : ω s = ω t
    · simp only [eqInd, hst, ↓reduceIte]
      have hterm : ∀ k : Fin K, (if ω t = k ∧ ω t = k then (1 : ℝ) else 0) =
          if k = ω t then 1 else 0 := fun k => by
        by_cases hk : k = ω t <;> simp [hk, eq_comm]
      rw [Finset.sum_congr rfl (fun k _ => hterm k), Finset.sum_ite_eq' Finset.univ (ω t)]
      simp only [Finset.mem_univ, ↓reduceIte]
    · simp only [eqInd, hst, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hnot : ¬ (ω s = k ∧ ω t = k) := fun ⟨h1, h2⟩ => hst (h1.trans h2.symm)
      simp [hnot]
  -- Pair expectation: E[1_{ω s = ω t}] = 1 if s = t else p2
  have hE_pair : ∀ s t : Fin N,
      ∑ ω : Fin N → Fin K, eqInd ω s t * trajProb p ω = if s = t then 1 else p2 := by
    intro s t
    by_cases hst : s = t
    · subst hst; simp [eqInd, trajProb_sum_one p hp]
    · simp only [hst, ↓reduceIte]
      have hdecomp : ∀ ω : Fin N → Fin K,
          eqInd ω s t * trajProb p ω =
          ∑ k : Fin K, (if ∀ r ∈ ({s, t} : Finset (Fin N)), ω r = k then (1 : ℝ) else 0) * trajProb p ω := by
        intro ω
        rw [← Finset.sum_mul]
        congr 1
        by_cases h : ω s = ω t
        · simp only [eqInd, h, ↓reduceIte]
          have h1 : ∀ k : Fin K,
              (if ∀ r ∈ ({s, t} : Finset (Fin N)), ω r = k then (1 : ℝ) else 0) =
              if k = ω t then 1 else 0 := fun k => by
            by_cases hk : k = ω t
            · subst hk; simp [h]
            · have hnot : ¬ ∀ r ∈ ({s, t} : Finset (Fin N)), ω r = k := fun hall =>
                hk (hall t (by simp)).symm
              rw [ite_eq_right_iff.mpr (fun hy => absurd hy hnot),
                  ite_eq_right_iff.mpr (fun hy => absurd hy hk)]
          rw [Finset.sum_congr rfl (fun k _ => h1 k), Finset.sum_ite_eq' Finset.univ (ω t)]
          simp only [Finset.mem_univ, ↓reduceIte]
        · simp only [eqInd, h, ↓reduceIte]
          symm
          refine Finset.sum_eq_zero fun k _ => ?_
          have hnot : ¬ ∀ r ∈ ({s, t} : Finset (Fin N)), ω r = k := fun hall =>
            h ((hall s (Finset.mem_insert_self s _)).trans (hall t (by simp)).symm)
          exact ite_eq_right_iff.mpr (fun hy => absurd hy hnot)
      simp_rw [hdecomp]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [expected_prod_indicators p hp {s, t} (fun _ => k), Finset.prod_pair hst, sq]
  -- 1. First moment E[S2] = N + N(N-1) p2
  have hE1 : ∑ ω : Fin N → Fin K, S2 ω * trajProb p ω =
      (N : ℝ) + (N : ℝ) * ((N : ℝ) - 1) * p2 := by
    simp_rw [hS2_eq, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ s : Fin N,
        ∑ ω : Fin N → Fin K, ∑ t : Fin N, eqInd ω s t * trajProb p ω =
        1 + ((N : ℝ) - 1) * p2 := by
      intro s
      rw [Finset.sum_comm]
      simp_rw [hE_pair]
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one]
      have hc1 : (Finset.univ.filter fun t : Fin N => s = t).card = 1 := by
        have : (Finset.univ.filter fun t : Fin N => s = t) = {s} := by
          ext t; simp [eq_comm]
        rw [this, Finset.card_singleton]
      have hc2 : (Finset.univ.filter fun t : Fin N => ¬ s = t).card = N - 1 := by
        have : (Finset.univ.filter fun t : Fin N => ¬ s = t) = Finset.univ.erase s := by
          ext t; simp [eq_comm]
        rw [this, Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ, Fintype.card_fin]
      rw [hc1, hc2, Nat.cast_one, Nat.cast_sub (show 1 ≤ N by omega), Nat.cast_one]
    rw [Finset.sum_congr rfl (fun s _ => hinner s), Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    ring
  -- 2. Unbiased U-statistic
  have hunb : ∑ ω : Fin N → Fin K,
      ((S2 ω - (N : ℝ)) / ((N : ℝ) * ((N : ℝ) - 1))) * trajProb p ω = p2 := by
    have hrew : ∀ ω : Fin N → Fin K,
        ((S2 ω - (N : ℝ)) / ((N : ℝ) * ((N : ℝ) - 1))) * trajProb p ω =
        (1 / ((N : ℝ) * ((N : ℝ) - 1))) * (S2 ω * trajProb p ω - (N : ℝ) * trajProb p ω) := by
      intro ω; ring
    simp_rw [hrew, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hE1, trajProb_sum_one p hp]
    field_simp [hNN1_ne]
    ring
  -- 3. Second moment of C(ω) = S2(ω) - N = ∑_{s ≠ t} 1_{ω s = ω t}:
  --    For pairs (s, t) with s ≠ t and (u, v) with u ≠ v, E[1_{ω s = ω t} 1_{ω u = ω v}] equals:
  --    * p2  if {s, t} = {u, v} (2 choices of (u, v) per (s, t): total 2 N (N - 1) terms);
  --    * p3  if |{s, t} ∩ {u, v}| = 1 (4 (N - 2) choices per (s, t): total 4 N (N - 1) (N - 2) terms);
  --    * p2² if {s, t} ∩ {u, v} = ∅ ((N - 2)(N - 3) choices per (s, t): total N(N-1)(N-2)(N-3) terms).
  let offPairs : Finset (Fin N × Fin N) := Finset.univ.filter fun q => q.1 ≠ q.2
  have hC_eq : ∀ ω : Fin N → Fin K,
      S2 ω - (N : ℝ) = ∑ q ∈ offPairs, eqInd ω q.1 q.2 := by
    intro ω
    rw [hS2_eq ω]
    have hsplit : ∑ s : Fin N, ∑ t : Fin N, eqInd ω s t =
        (∑ q ∈ Finset.univ.filter (fun q : Fin N × Fin N => q.1 = q.2), eqInd ω q.1 q.2) +
        (∑ q ∈ offPairs, eqInd ω q.1 q.2) := by
      have hprod : ∑ s : Fin N, ∑ t : Fin N, eqInd ω s t =
          ∑ q : Fin N × Fin N, eqInd ω q.1 q.2 :=
        (Fintype.sum_prod_type (fun q : Fin N × Fin N => eqInd ω q.1 q.2)).symm
      rw [hprod]
      simpa [offPairs] using (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun q : Fin N × Fin N => q.1 = q.2) (fun q => eqInd ω q.1 q.2)).symm
    have hdiag : ∑ q ∈ Finset.univ.filter (fun q : Fin N × Fin N => q.1 = q.2), eqInd ω q.1 q.2 =
        (N : ℝ) := by
      have h1 : ∀ q ∈ Finset.univ.filter (fun q : Fin N × Fin N => q.1 = q.2), eqInd ω q.1 q.2 = 1 := by
        intro q hq; simp only [Finset.mem_filter] at hq; simp [eqInd, hq.2]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard : (Finset.univ.filter (fun q : Fin N × Fin N => q.1 = q.2)).card = N := by
        have hbij : Finset.univ.filter (fun q : Fin N × Fin N => q.1 = q.2) =
            Finset.univ.image (fun s : Fin N => (s, s)) := by
          ext ⟨s, t⟩; simp [eq_comm]
        rw [hbij, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1),
            Finset.card_univ, Fintype.card_fin]
      exact_mod_cast hcard
    linarith
  -- Expectation of product of two off-diagonal collision indicators
  have hE_quad : ∀ q₁ ∈ offPairs, ∀ q₂ ∈ offPairs,
      ∑ ω : Fin N → Fin K, eqInd ω q₁.1 q₁.2 * eqInd ω q₂.1 q₂.2 * trajProb p ω =
      if ({q₁.1, q₁.2} : Finset (Fin N)) = {q₂.1, q₂.2} then p2
      else if Disjoint ({q₁.1, q₁.2} : Finset (Fin N)) {q₂.1, q₂.2} then p2 ^ 2
      else p3 := by
    intro ⟨s, t⟩ h1 ⟨u, v⟩ h2
    simp only [offPairs, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    by_cases heq : ({s, t} : Finset (Fin N)) = {u, v}
    · simp only [heq, ↓reduceIte]
      have hsame : ∀ ω : Fin N → Fin K, eqInd ω s t * eqInd ω u v = eqInd ω s t := by
        intro ω
        have hmem_u : u ∈ ({s, t} : Finset (Fin N)) := by rw [heq]; simp
        have hmem_v : v ∈ ({s, t} : Finset (Fin N)) := by rw [heq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem_u hmem_v
        rcases hmem_u with rfl | rfl <;> rcases hmem_v with rfl | rfl
        · exact absurd rfl h2
        · by_cases h : ω u = ω v <;> simp [eqInd, h]
        · by_cases h : ω v = ω u <;> simp [eqInd, h]
        · exact absurd rfl h2
      simp_rw [hsame, hE_pair s t]
      exact ite_eq_right_iff.mpr (fun hy => absurd hy h1)
    · simp only [heq, ↓reduceIte]
      by_cases hdisj : Disjoint ({s, t} : Finset (Fin N)) {u, v}
      · simp only [hdisj, ↓reduceIte]
        have hsu : s ≠ u := fun h => Finset.disjoint_left.mp hdisj (Finset.mem_insert_self s _)
          (by rw [h]; exact Finset.mem_insert_self u _)
        have hsv : s ≠ v := fun h => Finset.disjoint_left.mp hdisj (Finset.mem_insert_self s _)
          (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
        have htu : t ≠ u := fun h => Finset.disjoint_left.mp hdisj
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self t))
          (by rw [h]; exact Finset.mem_insert_self u _)
        have htv : t ≠ v := fun h => Finset.disjoint_left.mp hdisj
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self t))
          (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
        have hdecomp : ∀ ω : Fin N → Fin K,
            eqInd ω s t * eqInd ω u v * trajProb p ω =
            ∑ k₁ : Fin K, ∑ k₂ : Fin K,
              (if ∀ r ∈ ({s, t, u, v} : Finset (Fin N)),
                ω r = (if r = s ∨ r = t then k₁ else k₂) then (1 : ℝ) else 0) * trajProb p ω := by
          intro ω
          have hsum_ind :
              ∑ k₁ : Fin K, ∑ k₂ : Fin K,
                (if ∀ r ∈ ({s, t, u, v} : Finset (Fin N)),
                  ω r = (if r = s ∨ r = t then k₁ else k₂) then (1 : ℝ) else 0) =
              eqInd ω s t * eqInd ω u v := by
            have hcond : ∀ k₁ k₂ : Fin K,
                (∀ r ∈ ({s, t, u, v} : Finset (Fin N)),
                  ω r = (if r = s ∨ r = t then k₁ else k₂)) ↔
                (ω s = k₁ ∧ ω t = k₁ ∧ ω u = k₂ ∧ ω v = k₂) := by
              intro k₁ k₂
              simp [hsu.symm, hsv.symm, htu.symm, htv.symm]
            simp_rw [hcond]
            by_cases hst : ω s = ω t <;> by_cases huv : ω u = ω v
            · simp only [eqInd, hst, huv, ↓reduceIte, mul_one]
              rw [Finset.sum_eq_single (ω t)]
              · rw [Finset.sum_eq_single (ω v)]
                · simp
                · intro k₂ _ hk2; exact ite_eq_right_iff.mpr (fun h => absurd h.2.2.2.symm hk2)
                · intro h; exact absurd (Finset.mem_univ _) h
              · intro k₁ _ hk1
                refine Finset.sum_eq_zero fun k₂ _ =>
                  ite_eq_right_iff.mpr (fun h => absurd h.2.1.symm hk1)
              · intro h; exact absurd (Finset.mem_univ _) h
            · simp only [eqInd, hst, huv, ↓reduceIte, mul_zero]
              refine Finset.sum_eq_zero fun k₁ _ => Finset.sum_eq_zero fun k₂ _ =>
                ite_eq_right_iff.mpr (fun h => (huv (h.2.2.1.trans h.2.2.2.symm)).elim)
            · simp only [eqInd, hst, huv, ↓reduceIte, zero_mul]
              refine Finset.sum_eq_zero fun k₁ _ => Finset.sum_eq_zero fun k₂ _ =>
                ite_eq_right_iff.mpr (fun h => (hst (h.1.trans h.2.1.symm)).elim)
            · simp only [eqInd, hst, huv, ↓reduceIte, zero_mul]
              refine Finset.sum_eq_zero fun k₁ _ => Finset.sum_eq_zero fun k₂ _ =>
                ite_eq_right_iff.mpr (fun h => (hst (h.1.trans h.2.1.symm)).elim)
          rw [← hsum_ind, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k₁ _ => by rw [Finset.sum_mul]
        simp_rw [hdecomp]
        rw [Finset.sum_comm]
        have hstep1 : ∀ k₁ : Fin K,
            ∑ ω : Fin N → Fin K, ∑ k₂ : Fin K,
              (if ∀ r ∈ ({s, t, u, v} : Finset (Fin N)),
                ω r = (if r = s ∨ r = t then k₁ else k₂) then (1 : ℝ) else 0) * trajProb p ω =
            p k₁ ^ 2 * p2 := by
          intro k₁
          rw [Finset.sum_comm]
          have hstep2 : ∀ k₂ : Fin K,
              ∑ ω : Fin N → Fin K,
                (if ∀ r ∈ ({s, t, u, v} : Finset (Fin N)),
                  ω r = (if r = s ∨ r = t then k₁ else k₂) then (1 : ℝ) else 0) * trajProb p ω =
              p k₁ ^ 2 * p k₂ ^ 2 := by
            intro k₂
            rw [expected_prod_indicators p hp {s, t, u, v} (fun r => if r = s ∨ r = t then k₁ else k₂)]
            rw [Finset.prod_insert (by simp [h1, hsu, hsv]),
                Finset.prod_insert (by simp [htu, htv]),
                Finset.prod_pair h2]
            simp [hsu.symm, hsv.symm, htu.symm, htv.symm]
            ring
          rw [Finset.sum_congr rfl (fun k₂ _ => hstep2 k₂), ← Finset.mul_sum]
        rw [Finset.sum_congr rfl (fun k₁ _ => hstep1 k₁), ← Finset.sum_mul, sq]
      · -- Overlap of size 1: {s, t} ∪ {u, v} has size 3 and ω is constant on all 3 indices!
        simp only [hdisj, ↓reduceIte]
        let U : Finset (Fin N) := {s, t} ∪ {u, v}
        have hcardU : U.card = 3 := by
          have hinter_ne : ({s, t} ∩ {u, v} : Finset (Fin N)).Nonempty :=
            Finset.not_disjoint_iff_nonempty_inter.mp hdisj
          have hlt2 : ({s, t} ∩ {u, v} : Finset (Fin N)).card < 2 := by
            by_contra hge
            have hle : ({s, t} ∩ {u, v} : Finset (Fin N)).card ≤ ({s, t} : Finset (Fin N)).card :=
              Finset.card_le_card Finset.inter_subset_left
            have hcs : ({s, t} : Finset (Fin N)).card = 2 := Finset.card_pair h1
            have hcu : ({u, v} : Finset (Fin N)).card = 2 := Finset.card_pair h2
            have heq1 : ({s, t} ∩ {u, v} : Finset (Fin N)) = {s, t} :=
              Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
            have heq2 : ({s, t} ∩ {u, v} : Finset (Fin N)) = {u, v} :=
              Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
            exact heq (heq1.symm.trans heq2)
          have hge1 : 1 ≤ ({s, t} ∩ {u, v} : Finset (Fin N)).card := Finset.card_pos.mpr hinter_ne
          have hcu := Finset.card_union_add_card_inter ({s, t} : Finset (Fin N)) {u, v}
          rw [Finset.card_pair h1, Finset.card_pair h2] at hcu
          dsimp only [U]; omega
        have hdecomp : ∀ ω : Fin N → Fin K,
            eqInd ω s t * eqInd ω u v * trajProb p ω =
            ∑ k : Fin K, (if ∀ r ∈ U, ω r = k then (1 : ℝ) else 0) * trajProb p ω := by
          intro ω
          rw [← Finset.sum_mul]
          congr 1
          obtain ⟨w, hw⟩ := Finset.not_disjoint_iff.mp hdisj
          obtain ⟨hw1, hw2⟩ := hw
          have hall_iff : ∀ k : Fin K, (∀ r ∈ U, ω r = k) ↔ (ω s = k ∧ ω t = k ∧ ω u = k ∧ ω v = k) := by
            intro k; simp only [U, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · intro h
              exact ⟨h s (Or.inl (Or.inl rfl)), h t (Or.inl (Or.inr rfl)),
                h u (Or.inr (Or.inl rfl)), h v (Or.inr (Or.inr rfl))⟩
            · rintro ⟨hs, ht, hu, hv⟩ r ((rfl | rfl) | (rfl | rfl)) <;> assumption
          have hstuv : (ω s = ω t ∧ ω u = ω v) ↔ (ω s = ω t ∧ ω t = ω u ∧ ω u = ω v) := by
            constructor
            · rintro ⟨hst, huv⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw1 hw2
              rcases hw1 with rfl | rfl <;> rcases hw2 with rfl | rfl <;> simp_all
            · rintro ⟨h1', h2', h3'⟩; exact ⟨h1', h3'⟩
          by_cases hboth : ω s = ω t ∧ ω u = ω v
          · simp only [eqInd, hboth.1, hboth.2, ↓reduceIte, mul_one]
            have h3 := hstuv.mp hboth
            have h1' : ∀ k : Fin K, (if ∀ r ∈ U, ω r = k then (1 : ℝ) else 0) =
                if k = ω s then 1 else 0 := fun k => by
              by_cases hk : k = ω s
              · subst hk
                have hy : ∀ r ∈ U, ω r = ω s :=
                  (hall_iff (ω s)).mpr ⟨rfl, h3.1.symm, (h3.1.trans h3.2.1).symm,
                    (h3.1.trans (h3.2.1.trans h3.2.2)).symm⟩
                rw [ite_eq_left_iff.mpr (fun hn => absurd hy hn), ite_eq_left_iff.mpr (fun hn => absurd rfl hn)]
              · have hn : ¬ ∀ r ∈ U, ω r = k := fun hall =>
                  hk ((hall_iff k).mp hall).1.symm
                rw [ite_eq_right_iff.mpr (fun hy => absurd hy hn),
                    ite_eq_right_iff.mpr (fun hy => absurd hy hk)]
            simp [h1']
          · have hzero : eqInd ω s t * eqInd ω u v = 0 := by
              by_cases hst : ω s = ω t
              · have huv : ω u ≠ ω v := fun h => hboth ⟨hst, h⟩
                simp [eqInd, hst, huv]
              · simp [eqInd, hst]
            rw [hzero]
            symm
            refine Finset.sum_eq_zero fun k _ => ?_
            have hnot : ¬ ∀ r ∈ U, ω r = k := by
              rw [hall_iff]; rintro ⟨hs, ht, hu, hv⟩
              exact hboth ⟨hs.trans ht.symm, hu.trans hv.symm⟩
            simp [hnot]
        simp_rw [hdecomp]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [expected_prod_indicators p hp U (fun _ => k), Finset.prod_const, hcardU]
  -- Count the three strata of q₂ ∈ offPairs for any fixed q₁ ∈ offPairs!
  have hvar :
      ∑ ω : Fin N → Fin K, (S2 ω - ((N : ℝ) + (N : ℝ) * ((N : ℝ) - 1) * p2)) ^ 2 * trajProb p ω =
        2 * (N : ℝ) * ((N : ℝ) - 1) * p2 -
        2 * (N : ℝ) * ((N : ℝ) - 1) * (2 * (N : ℝ) - 3) * p2 ^ 2 +
        4 * (N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * p3 := by
    let μC : ℝ := (N : ℝ) * ((N : ℝ) - 1) * p2
    have hEC : ∑ ω : Fin N → Fin K, (S2 ω - (N : ℝ)) * trajProb p ω = μC := by
      have hsub : ∀ ω : Fin N → Fin K,
          (S2 ω - (N : ℝ)) * trajProb p ω = S2 ω * trajProb p ω - (N : ℝ) * trajProb p ω :=
        fun ω => by ring
      simp_rw [hsub, Finset.sum_sub_distrib, ← Finset.mul_sum, hE1, trajProb_sum_one p hp]
      dsimp only [μC]; ring
    have hEC2 : ∑ ω : Fin N → Fin K, (S2 ω - (N : ℝ)) ^ 2 * trajProb p ω =
        2 * (N : ℝ) * ((N : ℝ) - 1) * p2 +
        4 * (N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * p3 +
        (N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * ((N : ℝ) - 3) * p2 ^ 2 := by
      simp_rw [hC_eq, sq, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hinner : ∀ q₁ ∈ offPairs,
          ∑ ω : Fin N → Fin K, ∑ q₂ ∈ offPairs,
            eqInd ω q₁.1 q₁.2 * eqInd ω q₂.1 q₂.2 * trajProb p ω =
          2 * p2 + 4 * ((N : ℝ) - 2) * p3 + ((N : ℝ) - 2) * ((N : ℝ) - 3) * p2 ^ 2 := by
        intro ⟨s, t⟩ h1
        rw [Finset.sum_comm]
        rw [Finset.sum_congr rfl fun q₂ h2 => hE_quad (s, t) h1 q₂ h2]
        have hst : s ≠ t := (Finset.mem_filter.mp h1).2
        let A := offPairs.filter fun q₂ => ({s, t} : Finset (Fin N)) = {q₂.1, q₂.2}
        let B := (offPairs.filter fun q₂ => ¬ ({s, t} : Finset (Fin N)) = {q₂.1, q₂.2}).filter
            fun q₂ => Disjoint ({s, t} : Finset (Fin N)) {q₂.1, q₂.2}
        let C := (offPairs.filter fun q₂ => ¬ ({s, t} : Finset (Fin N)) = {q₂.1, q₂.2}).filter
            fun q₂ => ¬ Disjoint ({s, t} : Finset (Fin N)) {q₂.1, q₂.2}
        rw [Finset.sum_ite, Finset.sum_ite]
        simp only [Finset.sum_const, nsmul_eq_mul]
        -- Cardinality of A = 2: {(s, t), (t, s)}
        have hA : A = {(s, t), (t, s)} := by
          ext ⟨u, v⟩
          simp only [A, offPairs, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
          constructor
          · rintro ⟨huv, heq⟩
            have hu : u ∈ ({s, t} : Finset (Fin N)) := by rw [heq]; simp
            have hv : v ∈ ({s, t} : Finset (Fin N)) := by rw [heq]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
            rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
            · exact absurd rfl huv
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr ⟨rfl, rfl⟩
            · exact absurd rfl huv
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨hst, rfl⟩
            · exact ⟨hst.symm, Finset.pair_comm _ _⟩
        have hcardA : A.card = 2 := by
          rw [hA, Finset.card_pair (fun h => hst (Prod.mk.inj h).1)]
        -- Cardinality of B = (N - 2) * (N - 3): ordered distinct pairs from univ \ {s, t}
        let R := (Finset.univ : Finset (Fin N)) \ {s, t}
        have hcardR : R.card = N - 2 := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
              Finset.card_pair hst]
        have hB : B = (R ×ˢ R).filter fun q => q.1 ≠ q.2 := by
          ext ⟨u, v⟩
          simp only [B, R, offPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff,
            Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, not_or]
          constructor
          · rintro ⟨⟨huv, _⟩, hdisj⟩
            have hus : u ≠ s := fun h => Finset.disjoint_left.mp hdisj (Finset.mem_insert_self s _)
              (by rw [← h]; exact Finset.mem_insert_self u _)
            have hut : u ≠ t := fun h => Finset.disjoint_left.mp hdisj
              (Finset.mem_insert_of_mem (Finset.mem_singleton_self t))
              (by rw [← h]; exact Finset.mem_insert_self u _)
            have hvs : v ≠ s := fun h => Finset.disjoint_left.mp hdisj (Finset.mem_insert_self s _)
              (by rw [← h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
            have hvt : v ≠ t := fun h => Finset.disjoint_left.mp hdisj
              (Finset.mem_insert_of_mem (Finset.mem_singleton_self t))
              (by rw [← h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
            exact ⟨⟨⟨hus, hut⟩, ⟨hvs, hvt⟩⟩, huv⟩
          · rintro ⟨⟨⟨hus, hut⟩, ⟨hvs, hvt⟩⟩, huv⟩
            have hdisj : Disjoint ({s, t} : Finset (Fin N)) {u, v} := by
              rw [Finset.disjoint_left]; intro x hx1 hx2
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
              rcases hx1 with rfl | rfl <;> rcases hx2 with rfl | rfl <;>
                first | exact hus rfl | exact hut rfl | exact hvs rfl | exact hvt rfl
            have hne : ({s, t} : Finset (Fin N)) ≠ {u, v} := fun h =>
              Finset.disjoint_left.mp hdisj (Finset.mem_insert_self s _)
                (by rw [← h]; exact Finset.mem_insert_self s _)
            exact ⟨⟨huv, hne⟩, hdisj⟩
        have hcardB : B.card = (N - 2) * (N - 3) := by
          rw [hB]
          have hpart := Finset.card_filter_add_card_filter_not (s := R ×ˢ R) (fun q : Fin N × Fin N => q.1 = q.2)
          have hdiagR : ((R ×ˢ R).filter fun q : Fin N × Fin N => q.1 = q.2).card = R.card := by
            have : (R ×ˢ R).filter (fun q : Fin N × Fin N => q.1 = q.2) =
                R.image (fun x => (x, x)) := by
              ext ⟨x, y⟩
              simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
              constructor
              · rintro ⟨⟨hx, _⟩, rfl⟩; exact ⟨x, hx, rfl, rfl⟩
              · rintro ⟨z, hz, rfl, rfl⟩; exact ⟨⟨hz, hz⟩, rfl⟩
            rw [this, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1)]
          rw [Finset.card_product, hdiagR, hcardR] at hpart
          have hmul : (N - 2) * (N - 3) + (N - 2) = (N - 2) * (N - 2) := by
            cases hN2 : N - 2 with
            | zero => simp
            | succ k =>
              have : N - 3 = k := by omega
              rw [this]; ring
          have hne_eq : ((R ×ˢ R).filter fun q : Fin N × Fin N => q.1 ≠ q.2).card =
              ((R ×ˢ R).filter fun q : Fin N × Fin N => ¬ q.1 = q.2).card := rfl
          omega
        -- Cardinality of offPairs = N * (N - 1), so C.card = N*(N-1) - 2 - (N-2)*(N-3) = 4*(N-2)!
        have hcard_off : offPairs.card = N * (N - 1) := by
          have hpart := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin N × Fin N))) (fun q : Fin N × Fin N => q.1 = q.2)
          have hdiag : (Finset.univ.filter fun q : Fin N × Fin N => q.1 = q.2).card = N := by
            have : Finset.univ.filter (fun q : Fin N × Fin N => q.1 = q.2) =
                Finset.univ.image (fun x : Fin N => (x, x)) := by
              ext ⟨x, y⟩; simp [eq_comm]
            rw [this, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1),
                Finset.card_univ, Fintype.card_fin]
          simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hpart
          have hmul : N * (N - 1) + N = N * N := by
            cases N with
            | zero => simp
            | succ k => simp; ring
          have hoff_eq : offPairs.card = (Finset.univ.filter fun q : Fin N × Fin N => ¬ q.1 = q.2).card := rfl
          omega
        have hcard_ABC : A.card + B.card + C.card = offPairs.card := by
          have h1' := Finset.card_filter_add_card_filter_not (s := offPairs)
            (fun q₂ => ({s, t} : Finset (Fin N)) = {q₂.1, q₂.2})
          have h2' := Finset.card_filter_add_card_filter_not
            (s := offPairs.filter fun q₂ => ¬ ({s, t} : Finset (Fin N)) = {q₂.1, q₂.2})
            (fun q₂ => Disjoint ({s, t} : Finset (Fin N)) {q₂.1, q₂.2})
          dsimp only [A, B, C]; omega
        have hcardC : C.card = 4 * (N - 2) := by
          have hident : 2 + (N - 2) * (N - 3) + 4 * (N - 2) = N * (N - 1) := by
            cases hN2 : N - 2 with
            | zero =>
              have : N = 2 := by omega
              subst this; norm_num
            | succ k =>
              have hN3 : N - 3 = k := by omega
              have hN1 : N - 1 = k + 2 := by omega
              have hNeq : N = k + 3 := by omega
              rw [hN3, hN1, hNeq]; ring
          omega
        have hA_cast : (A.card : ℝ) = 2 := by exact_mod_cast hcardA
        have hC_cast : (C.card : ℝ) = 4 * ((N : ℝ) - 2) := by
          rw [hcardC, Nat.cast_mul, Nat.cast_sub hN]; norm_num
        have hB_cast : (B.card : ℝ) = ((N : ℝ) - 2) * ((N : ℝ) - 3) := by
          rw [hcardB]
          by_cases h3 : 3 ≤ N
          · rw [Nat.cast_mul, Nat.cast_sub hN, Nat.cast_sub h3]; norm_num
          · have h2 : N = 2 := by omega
            subst h2; norm_num
        change (A.card : ℝ) * p2 + ((B.card : ℝ) * p2 ^ 2 + (C.card : ℝ) * p3) = _
        rw [hA_cast, hB_cast, hC_cast]
        ring
      have hcard_off : (offPairs.card : ℝ) = (N : ℝ) * ((N : ℝ) - 1) := by
        have hpart := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin N × Fin N))) (fun q : Fin N × Fin N => q.1 = q.2)
        have hdiag : (Finset.univ.filter fun q : Fin N × Fin N => q.1 = q.2).card = N := by
          have : Finset.univ.filter (fun q : Fin N × Fin N => q.1 = q.2) =
              Finset.univ.image (fun x : Fin N => (x, x)) := by
            ext ⟨x, y⟩; simp [eq_comm]
          rw [this, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1),
              Finset.card_univ, Fintype.card_fin]
        simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hpart
        have hmul : N * (N - 1) + N = N * N := by
          cases N with
          | zero => simp
          | succ k => simp; ring
        have hc : offPairs.card = N * (N - 1) := by
          have hoff_eq : offPairs.card = (Finset.univ.filter fun q : Fin N × Fin N => ¬ q.1 = q.2).card := rfl
          omega
        rw [hc, Nat.cast_mul, Nat.cast_sub (show 1 ≤ N by omega), Nat.cast_one]
      have hpush : ∀ q₁ ∈ offPairs,
          ∑ ω : Fin N → Fin K, (∑ q₂ ∈ offPairs, eqInd ω q₁.1 q₁.2 * eqInd ω q₂.1 q₂.2) * trajProb p ω =
          ∑ ω : Fin N → Fin K, ∑ q₂ ∈ offPairs, eqInd ω q₁.1 q₁.2 * eqInd ω q₂.1 q₂.2 * trajProb p ω := by
        intro q₁ _; refine Finset.sum_congr rfl fun ω _ => Finset.sum_mul _ _ _
      rw [Finset.sum_congr rfl (fun q₁ h1 => (hpush q₁ h1).trans (hinner q₁ h1)),
          Finset.sum_const, nsmul_eq_mul, hcard_off]
      ring
    -- Finally Var(S2) = E[(C - μC)²] = E[C²] - μC²!
    have hexp : ∀ ω : Fin N → Fin K,
        (S2 ω - ((N : ℝ) + μC)) ^ 2 * trajProb p ω =
        (S2 ω - (N : ℝ)) ^ 2 * trajProb p ω - 2 * μC * ((S2 ω - (N : ℝ)) * trajProb p ω) +
          μC ^ 2 * trajProb p ω := fun ω => by ring
    rw [Finset.sum_congr rfl (fun ω _ => hexp ω), Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, hEC2, hEC, trajProb_sum_one p hp]
    dsimp only [μC]
    ring
  refine ⟨hE1, hunb, hvar, ?_⟩
  -- 4. Method 1 Upper Bound (Eq. 28)
  intro n nf γ hp2 hp3 scale
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (n + nf) := by positivity
  have hnf_pos : (0 : ℝ) < (2 : ℝ) ^ nf := by positivity
  have hscale_sq_nn : 0 ≤ scale ^ 2 := sq_nonneg _
  have hp3_term :
      4 * (N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * p3 ≤
      4 * (N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * (p2 / (2 : ℝ) ^ nf) := by
    apply mul_le_mul_of_nonneg_left hp3
    positivity
  have hstep1 :
      scale ^ 2 *
        (2 * (N : ℝ) * ((N : ℝ) - 1) * p2 -
         2 * (N : ℝ) * ((N : ℝ) - 1) * (2 * (N : ℝ) - 3) * p2 ^ 2 +
         4 * (N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * p3) ≤
      scale ^ 2 *
        (2 * (N : ℝ) * ((N : ℝ) - 1) * p2 -
         2 * (N : ℝ) * ((N : ℝ) - 1) * (2 * (N : ℝ) - 3) * p2 ^ 2 +
         4 * (N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * (p2 / (2 : ℝ) ^ nf)) := by
    apply mul_le_mul_of_nonneg_left _ hscale_sq_nn
    linarith
  have hEq :
      scale ^ 2 *
        (2 * (N : ℝ) * ((N : ℝ) - 1) * p2 -
         2 * (N : ℝ) * ((N : ℝ) - 1) * (2 * (N : ℝ) - 3) * p2 ^ 2 +
         4 * (N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * (p2 / (2 : ℝ) ^ nf)) =
      2 * (2 : ℝ) ^ (n + nf) / ((N : ℝ) * ((N : ℝ) - 1)) * (1 + γ) -
      (4 * (N : ℝ) - 6) / ((N : ℝ) * ((N : ℝ) - 1)) * (1 + γ) ^ 2 +
      (2 : ℝ) ^ n * (4 * ((N : ℝ) - 2) / ((N : ℝ) * ((N : ℝ) - 1))) * (1 + γ) := by
    dsimp only [scale]
    rw [hp2, pow_add]
    have h2n_ne : (2 : ℝ) ^ n ≠ 0 := by positivity
    have h2nf_ne : (2 : ℝ) ^ nf ≠ 0 := by positivity
    field_simp [hNN1_ne, h2n_ne, h2nf_ne]
    ring
  linarith

/-- **Section III B Method 2 (Eqs. 31–37, p. 14) & Confirmed Erratum `e001` (Eq. 32)**:
for `P₁' = 1/2 + α`, `P₂' = 1/2 - α`, `N_α ≥ 2`, and `N₁ ∼ Bin(N_α, P₁')`, `N₂ = N_α - N₁`:
1. **Corrected Eq. (32) & Confirmed Erratum `e001`**: the true identity is `2 α² = 1/2 - 2 P₁' P₂'`,
   whereas Eq. (32) prints `1/2 - P₁' P₂'` (missing factor `2`, which at `α = 0` gives `1/4 ≠ 0`!);
2. **Eq. (33) Unbiasedness**: `E[2 N₁ N₂] / (N_α (N_α - 1)) = 2 P₁' P₂' = 1/2 - 2 α²`;
3. **Eq. (34) Exact Variance of `2 N₁ N₂`**:
   `Var(2 N₁ N₂) = (1/2) N_α (N_α - 1) + 2 N_α (N_α - 1)(N_α - 2) · (2 α²) - 2 N_α (N_α - 1)(2 N_α - 3) · (4 α⁴)`;
4. **Eq. (37) Heisenberg-Limit Variance Bound**: for `n ≥ 1`, `N > 0`, and `0 ≤ γ < 1`,
   `2 (4^n - 2^n) / N² + 4 γ / N < 2 · 4^n / N² + 4 / N`. -/
public theorem purity_method2_eq31_eq37_and_erratum_e001
    {Nα : ℕ} (hNα : 2 ≤ Nα) (α : ℝ) :
    let P1' : ℝ := 1 / 2 + α
    let P2' : ℝ := 1 / 2 - α
    -- 1. Corrected Eq. (32) + Erratum e001 witness at α = 0
    (2 * α ^ 2 = 1 / 2 - 2 * P1' * P2' ∧ (1 / 2 - (1 / 2 : ℝ) * (1 / 2) = 1 / 4 ∧ (1 / 4 : ℝ) ≠ 0)) ∧
    -- 2. Eq. (33) Exact Unbiasedness (derived via 2-cell multinomial identity 2 N₁ N₂ = Nα² - (N₁² + N₂²))
    (let p : Fin 2 → ℝ := ![P1', P2']
     (∑ ω : Fin Nα → Fin 2,
        (2 * (sampleCount ω 0 : ℝ) * (sampleCount ω 1 : ℝ)) * trajProb p ω =
        (Nα : ℝ) * ((Nα : ℝ) - 1) * (2 * P1' * P2')) ∧
     (∑ ω : Fin Nα → Fin 2,
        (2 * (sampleCount ω 0 : ℝ) * (sampleCount ω 1 : ℝ) -
          (Nα : ℝ) * ((Nα : ℝ) - 1) * (2 * P1' * P2')) ^ 2 * trajProb p ω =
        (1 / 2) * (Nα : ℝ) * ((Nα : ℝ) - 1) +
        2 * (Nα : ℝ) * ((Nα : ℝ) - 1) * ((Nα : ℝ) - 2) * (2 * α ^ 2) -
        2 * (Nα : ℝ) * ((Nα : ℝ) - 1) * (2 * (Nα : ℝ) - 3) * (4 * α ^ 4))) ∧
    -- 3. Eq. (37) Heisenberg-limit variance bound
    (∀ (n : ℕ) (M γ : ℝ), 0 < M → 0 ≤ γ → γ < 1 →
      2 * ((4 : ℝ) ^ n - (2 : ℝ) ^ n) / M ^ 2 + (4 / M) * γ <
        2 * (4 : ℝ) ^ n / M ^ 2 + 4 / M) := by
  intro P1' P2'
  refine ⟨⟨by dsimp only [P1', P2']; ring, by norm_num⟩, ?_, ?_⟩
  · -- Observe that for K = 2, N₁ + N₂ = Nα, so 2 N₁ N₂ = Nα² - (N₁² + N₂²)!
    -- Therefore E[2 N₁ N₂] = Nα² - E[S2] and Var(2 N₁ N₂) = Var(S2) EXACTLY!!
    intro p
    have hp : ∑ k : Fin 2, p k = 1 := by
      simp [p, Fin.sum_univ_two, P1', P2']; ring
    have hmult := multinomial_squared_count_unbiased_and_variance_eq24_eq28 hNα p hp
    have hp2 : ∑ k : Fin 2, p k ^ 2 = 1 / 2 + 2 * α ^ 2 := by
      simp [p, Fin.sum_univ_two, P1', P2']; ring
    have hp3 : ∑ k : Fin 2, p k ^ 3 = 1 / 4 + 3 * α ^ 2 := by
      simp [p, Fin.sum_univ_two, P1', P2']; ring
    have hN12 : ∀ ω : Fin Nα → Fin 2,
        (sampleCount ω 0 : ℝ) + (sampleCount ω 1 : ℝ) = (Nα : ℝ) := by
      intro ω
      have hcard : sampleCount ω 0 + sampleCount ω 1 = Nα := by
        unfold sampleCount
        have hdisj : Disjoint (Finset.univ.filter fun t : Fin Nα => ω t = 0)
            (Finset.univ.filter fun t : Fin Nα => ω t = 1) := by
          rw [Finset.disjoint_left]; intro t h0 h1
          simp only [Finset.mem_filter] at h0 h1; rw [h0.2] at h1; exact absurd h1.2 (by decide)
        have hunion : (Finset.univ.filter fun t : Fin Nα => ω t = 0) ∪
            (Finset.univ.filter fun t : Fin Nα => ω t = 1) = Finset.univ := by
          ext t; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          match ω t with
          | ⟨0, _⟩ => exact Or.inl rfl
          | ⟨1, _⟩ => exact Or.inr rfl
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
      exact_mod_cast hcard
    have h2N1N2 : ∀ ω : Fin Nα → Fin 2,
        2 * (sampleCount ω 0 : ℝ) * (sampleCount ω 1 : ℝ) =
        (Nα : ℝ) ^ 2 - ∑ k : Fin 2, (sampleCount ω k : ℝ) ^ 2 := by
      intro ω
      rw [Fin.sum_univ_two]
      have hsum := hN12 ω
      nlinarith
    constructor
    · simp_rw [h2N1N2, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
          trajProb_sum_one p hp, hmult.1, hp2]
      dsimp only [P1', P2']
      ring
    · have hcenter : ∀ ω : Fin Nα → Fin 2,
          2 * (sampleCount ω 0 : ℝ) * (sampleCount ω 1 : ℝ) -
            (Nα : ℝ) * ((Nα : ℝ) - 1) * (2 * P1' * P2') =
          -((∑ k : Fin 2, (sampleCount ω k : ℝ) ^ 2) -
            ((Nα : ℝ) + (Nα : ℝ) * ((Nα : ℝ) - 1) * (∑ k : Fin 2, p k ^ 2))) := by
        intro ω
        rw [h2N1N2 ω, hp2]
        dsimp only [P1', P2']
        ring
      simp_rw [hcenter, neg_sq]
      rw [hmult.2.2.1, hp2, hp3]
      ring
  · intro n M γ hM hγ0 hγ1
    have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hM2 : (0 : ℝ) < M ^ 2 := by positivity
    have h1 : 2 * ((4 : ℝ) ^ n - (2 : ℝ) ^ n) / M ^ 2 < 2 * (4 : ℝ) ^ n / M ^ 2 := by
      apply div_lt_div_of_pos_right _ hM2
      linarith
    have h2 : (4 / M) * γ < 4 / M := by
      have h4M : 0 < 4 / M := by positivity
      nlinarith
    linarith

end QatlibQuantumMeasurement.Papers.AuxSystem25
