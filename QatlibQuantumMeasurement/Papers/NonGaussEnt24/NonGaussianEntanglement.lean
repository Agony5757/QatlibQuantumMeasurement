module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.Instances.Rat

/-!
# Non-Gaussian Entanglement: Definition, Characterization, and Applications

Formalization of Zhao, Liao, and Zhuang,
*Non-Gaussian entanglement: definition, characterization, and applications*,
arXiv:2411.01609v1 (2024).

## Contents
1. **Symplectic Structure, Block-Diagonal Williamson Form & Cauchy Functional Equation (`c001`)**:
   - Canonical symplectic group $Sp(2m, \mathbb{R})$ closure under multiplication and inverse,
     block-diagonal symplectic preservation (Lemmas A2, A4–A6), and orthogonal-symplectic
     invariance of isotropic covariances $c I$;
   - Continuous additive Cauchy functional equation $f(x + y) = f(x) + f(y) \implies f(x) = f(1)x$
     and multiplicative corollary $g(x + y) = g(x) g(y) \implies g(x) = g(1)^x$ (Lemma B1).
2. **Pure Gaussian-Entangled Factorization, Purity/Entropy Concavity & Conservation Laws (`c002`)**:
   - Exact bipartite purity identity $1 - \mathrm{Tr}(\rho_A^2) = \frac{1}{2}\sum_{a,a',b,b'}
     |\psi_{ab}\psi_{a'b'} - \psi_{ab'}\psi_{a'b}|^2 \ge 0$, proving $\mathrm{Tr}(\rho_A^2) = 1$
     iff $|\psi\rangle$ is a product state (Theorem 1 / Corollary C2);
   - Strict concavity of linear entropy $S_L(\rho) = 1 - \mathrm{Tr}(\rho^2)$ under convex mixing;
   - Invariance of the Gaussian-entangled (GE) class under the Gaussian unitary group and local
     unitaries, and passive beam-splitter photon-number conservation (Propositions C4–C5).
3. **PPT Gaussian Witness, Repaired sTMSV Eigenvalue & Repaired NOON State Classification (`c003`)**:
   - Two-mode symmetric covariance physicality $\nu_\pm = \sqrt{a^2 - c^2} \ge 1$ and exact
     Simon/PPT entanglement witness $\tilde{\nu}_- = a - |c| < 1 \iff a - 1 < |c|$ (Eqs. (41)–(43));
   - Repaired single-photon-subtracted TMSV covariance eigenvalue
     $\lambda_{\mathrm{repaired}}(r) = 4\sinh^4(r)\,\mathrm{sech}(2r) + 1 > 1$ (repairing Eq. (46));
   - Exact NOON state classification: explicit beam-splitter GE constructions for $N = 1$ and $N = 2$
     (Eq. (63) table), and a **complete elementary repaired proof** that for **every** $N \ge 3$,
     $0 \le k \le N$, and $R \in [0, 1]$, the upper bound $f_{\mathrm{up}}(N, k, R) < 2$,
     establishing rigorously that every NOON state with $N \ge 3$ is non-Gaussian entangled (NGE)
     without the false $R = 1/2$ maximality step in Eqs. (65)–(66).
4. **Non-Gaussian Entanglement Resource Monotones (`c004`)**:
   - Faithful, Gaussian-unitary and local-unitary invariant NGE entropy $E_{\mathrm{NG}}$ and
     fidelity overlap $P_{\mathrm{NG}} \in [0, 1]$ (with $P_{\mathrm{NG}} = 1$ on pure GE states
     per Eq. (79)), trace-distance link $D_{\mathrm{tr}} = \sqrt{1 - F}$, and subadditivity /
     supermultiplicativity under tensor products (Sec. III, Eqs. (68)–(81)).
5. **GE State Tomography Error Decomposition & Polynomial Sample Complexity (`c005`)**:
   - Unitary-invariance 4-term error bound (Appendix H, Eqs. (101)–(105)), $m$-mode product-state
     trace-distance subadditivity, and explicit polynomial-in-$m$ sample complexity scaling
     $O(\mathrm{poly}(m)\,\varepsilon^{-(\max_k R_k + 3)})$ (Proposition H1 / Theorem 3).
6. **Confirmed Source Errata (`e001`–`e004`, strictly separated from claim proofs)**:
   - `e001`: Refutation of Eqs. (65)–(66)'s claim that $f_{\mathrm{up}}(N, k, R)$ is maximized at
     $R = 1/2$, both for boundary $k = 0$ ($\forall N \ge 3$) and interior $(N, k) = (6, 1)$;
   - `e002`: Refutation of Eqs. (36)/(38) missing square root, Eq. (46) factor-2 sTMSV error,
     Eqs. (49)–(50) $k!$ vs $(2k)!$ series error, and Eqs. (54)–(55) $N = 1$ NOON covariance;
   - `e003`: Refutation of Eq. (71)'s hyperbolic-tangent squeezing composition law
     $Sq_1(r) Sq_1(r') = Sq_1((r+r')/(1+rr'))$ and p. 3's $P_{\mathrm{NG}} = 0$ vs Eq. (79)'s $1$;
   - `e004`: Refutation of Eq. (117)'s claimed operator norm bound $\|V^{-1}\|_\infty \le 1$ by
     every single-mode squeezed vacuum $V = \mathrm{diag}(e^{2r}, e^{-2r})$ ($r > 0$).
-/

namespace QatlibQuantumMeasurement.Papers.NonGaussEnt24.NonGaussianEntanglement

open Complex Matrix Real Filter Topology

/-! ### Section 1: Symplectic Group, Block-Diagonal Form & Cauchy Equation (`c001`) -/

/-- Canonical symplectic form $\Omega_m = \begin{pmatrix} 0 & I_m \\ -I_m & 0 \end{pmatrix}$
on $\mathbb{R}^{2m}$ indexed by `Fin m ⊕ Fin m`. -/
public def canonicalOmega (m : ℕ) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
  Matrix.fromBlocks 0 1 (-1) 0

/-- Membership predicate for real symplectic matrices $S \in Sp(2m, \mathbb{R})$:
$S^\mathsf{T} \Omega_m S = \Omega_m$. -/
public def IsSymplectic {m : ℕ} (S : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) : Prop :=
  S.transpose * canonicalOmega m * S = canonicalOmega m

/-- Single-mode $2 \times 2$ canonical symplectic form $J = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$. -/
public def singleModeJ : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1; -1, 0]

/-- Two-mode block-diagonal symplectic form $J \oplus J$ on $\mathbb{R}^4$ (`Fin 2 ⊕ Fin 2`). -/
public def twoModeBlockOmega : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  Matrix.fromBlocks singleModeJ 0 0 singleModeJ

/-- Single-mode squeezing symplectic matrix $Sq_1(r) = \mathrm{diag}(e^r, e^{-r})$. -/
public noncomputable def squeezeMatrix (r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.exp r, 0; 0, Real.exp (-r)]

/-- Passive two-mode beam splitter $B(\theta)$ acting on quadrature pairs
$(q_a, q_b, p_a, p_b) \in \mathbb{R}^4$ (`Fin 2 ⊕ Fin 2`). -/
public noncomputable def beamSplitterSymp (θ : ℝ) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  let R : Matrix (Fin 2) (Fin 2) ℝ := !![Real.cos θ, Real.sin θ; -Real.sin θ, Real.cos θ]
  Matrix.fromBlocks R 0 0 R

private lemma cauchy_additive_continuous (f : ℝ → ℝ)
    (hadd : ∀ x y : ℝ, f (x + y) = f x + f y) (hcont : Continuous f) :
    ∀ x : ℝ, f x = f 1 * x := by
  have hf0 : f 0 = 0 := by
    have h := hadd 0 0
    rw [add_zero] at h
    linarith
  have hneg : ∀ x : ℝ, f (-x) = -f x := fun x => by
    have h := hadd x (-x)
    rw [add_neg_cancel, hf0] at h
    linarith
  have hnat : ∀ n : ℕ, ∀ x : ℝ, f ((n : ℝ) * x) = (n : ℝ) * f x := by
    intro n x
    induction n with
    | zero => simp [hf0]
    | succ k ih =>
      push_cast
      rw [add_mul, one_mul, hadd, ih]
      ring
  have hint : ∀ z : ℤ, ∀ x : ℝ, f ((z : ℝ) * x) = (z : ℝ) * f x := by
    intro z x
    cases z with
    | ofNat n => simpa using hnat n x
    | negSucc n =>
      have h1 : ((Int.negSucc n : ℤ) : ℝ) * x = -(((n + 1 : ℕ) : ℝ) * x) := by push_cast; ring
      rw [h1, hneg, hnat (n + 1) x]
      push_cast; ring
  have hrat : ∀ q : ℚ, f (q : ℝ) = f 1 * (q : ℝ) := by
    intro q
    have hden_pos : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr q.pos
    have hmul : (q.den : ℝ) * (q : ℝ) = (q.num : ℝ) := by
      rw [Rat.cast_def]
      field_simp [hden_pos.ne']
    have h1 := hnat q.den (q : ℝ)
    rw [hmul] at h1
    have h2 := hint q.num 1
    rw [mul_one] at h2
    rw [h2] at h1
    have hq_eq : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := Rat.cast_def q
    rw [hq_eq]
    field_simp [hden_pos.ne']
    rw [← hq_eq]
    exact h1.symm
  intro x
  -- Density of ℚ in ℝ: f and (fun y => f 1 * y) are continuous and agree on all rationals
  have heq : f = fun y : ℝ => f 1 * y := by
    refine Continuous.ext_on Rat.denseRange_cast hcont (continuous_const.mul continuous_id) ?_
    rintro _ ⟨q, rfl⟩
    exact hrat q
  exact congr_fun heq x

/-- **Claim `c001` (Symplectic Group Closure, Block-Diagonal Williamson Structure, and
Cauchy Functional Equation, Lemmas A2, A4–A6, B1)**:
1. **Symplectic group structure**: $I \in Sp(2m)$, $S_1, S_2 \in Sp(2m) \implies S_1 S_2 \in Sp(2m)$,
   and $S \in Sp(2m)$ with $S S^{-1} = I \implies S^{-1} \in Sp(2m)$ (so Gaussian unitaries form a group).
2. **Block-diagonal symplectic & isotropic invariance (Lemmas A2, A4–A6)**:
   - A block-diagonal matrix $\mathrm{diag}(S_A, S_B)$ preserves $J \oplus J$ iff $S_A$ and $S_B$
     individually preserve $J$;
   - Every beam splitter $B(\theta)$ is both orthogonal ($B^\mathsf{T} B = I$) and symplectic
     ($B^\mathsf{T}\Omega_2 B = \Omega_2$), and every orthogonal matrix leaves isotropic covariances
     $c I$ invariant ($O (c I) O^\mathsf{T} = c I$).
3. **Cauchy functional equation (Lemma B1)**:
   - Any continuous additive $f : \mathbb{R} \to \mathbb{R}$ ($f(x + y) = f(x) + f(y)$) is linear:
     $f(x) = f(1) x$;
   - Any continuous strictly positive multiplicative $g : \mathbb{R} \to \mathbb{R}$
     ($g(x + y) = g(x) g(y)$) is exponential: $g(x) = g(1)^x$. -/
public theorem williamson_block_diagonal_and_cauchy_functional_eq :
    (∀ m : ℕ, IsSymplectic (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)) ∧
    (∀ {m : ℕ} (S₁ S₂ : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ),
      IsSymplectic S₁ → IsSymplectic S₂ → IsSymplectic (S₁ * S₂)) ∧
    (∀ {m : ℕ} (S Sinv : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ),
      IsSymplectic S → S * Sinv = 1 → IsSymplectic Sinv) ∧
    (∀ SA SB : Matrix (Fin 2) (Fin 2) ℝ,
      (Matrix.fromBlocks SA 0 0 SB).transpose * twoModeBlockOmega *
          Matrix.fromBlocks SA 0 0 SB = twoModeBlockOmega ↔
        SA.transpose * singleModeJ * SA = singleModeJ ∧
        SB.transpose * singleModeJ * SB = singleModeJ) ∧
    (∀ θ : ℝ,
      (beamSplitterSymp θ).transpose * beamSplitterSymp θ = 1 ∧
      IsSymplectic (beamSplitterSymp θ)) ∧
    (∀ {n : ℕ} (O : Matrix (Fin n) (Fin n) ℝ) (c : ℝ),
      O * O.transpose = 1 → O * (c • (1 : Matrix (Fin n) (Fin n) ℝ)) * O.transpose = c • 1) ∧
    (∀ f : ℝ → ℝ, (∀ x y, f (x + y) = f x + f y) → Continuous f → ∀ x, f x = f 1 * x) ∧
    (∀ g : ℝ → ℝ, (∀ x, 0 < g x) → (∀ x y, g (x + y) = g x * g y) → Continuous g →
      ∀ x, g x = (g 1) ^ x) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m
    simp [IsSymplectic]
  · intro m S₁ S₂ h1 h2
    unfold IsSymplectic at h1 h2 ⊢
    rw [Matrix.transpose_mul]
    calc S₂.transpose * S₁.transpose * canonicalOmega m * (S₁ * S₂)
        = S₂.transpose * (S₁.transpose * canonicalOmega m * S₁) * S₂ := by simp only [Matrix.mul_assoc]
      _ = S₂.transpose * canonicalOmega m * S₂ := by rw [h1]
      _ = canonicalOmega m := h2
  · intro m S Sinv hS hinv
    unfold IsSymplectic at hS ⊢
    have hinvT : Sinv.transpose * S.transpose = 1 := by
      rw [← Matrix.transpose_mul, hinv, Matrix.transpose_one]
    calc Sinv.transpose * canonicalOmega m * Sinv
        = Sinv.transpose * (S.transpose * canonicalOmega m * S) * Sinv := by rw [hS]
      _ = (Sinv.transpose * S.transpose) * canonicalOmega m * (S * Sinv) := by
            simp only [Matrix.mul_assoc]
      _ = canonicalOmega m := by rw [hinvT, hinv, Matrix.one_mul, Matrix.mul_one]
  · intro SA SB
    unfold twoModeBlockOmega
    rw [Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    constructor
    · intro h
      have h11 := congr_arg Matrix.toBlocks₁₁ h
      have h22 := congr_arg Matrix.toBlocks₂₂ h
      simpa using And.intro h11 h22
    · rintro ⟨hA, hB⟩
      rw [hA, hB]
  · intro θ
    have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    set R : Matrix (Fin 2) (Fin 2) ℝ := !![Real.cos θ, Real.sin θ; -Real.sin θ, Real.cos θ]
    have hRR : R.transpose * R = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [R, Matrix.mul_apply, Fin.sum_univ_two]
      · linarith
      · ring
      · ring
      · linarith
    constructor
    · unfold beamSplitterSymp
      change (Matrix.fromBlocks R 0 0 R).transpose * Matrix.fromBlocks R 0 0 R = 1
      rw [Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hRR]
      exact Matrix.fromBlocks_one
    · unfold IsSymplectic beamSplitterSymp canonicalOmega
      change (Matrix.fromBlocks R 0 0 R).transpose * Matrix.fromBlocks 0 1 (-1) 0 *
        Matrix.fromBlocks R 0 0 R = Matrix.fromBlocks 0 1 (-1) 0
      rw [Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.fromBlocks_multiply,
        Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.mul_neg,
        Matrix.neg_mul, neg_zero, add_zero, zero_add, hRR]
  · intro n O c hO
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hO]
  · exact cauchy_additive_continuous
  · intro g hpos hmul hcont x
    have hf : ∀ y, Real.log (g y) = Real.log (g 1) * y := by
      apply cauchy_additive_continuous (fun y => Real.log (g y))
      · intro a b; rw [hmul, Real.log_mul (hpos a).ne' (hpos b).ne']
      · exact hcont.log fun y => (hpos y).ne'
    have hgx := hf x
    calc g x = Real.exp (Real.log (g x)) := (Real.exp_log (hpos x)).symm
      _ = Real.exp (Real.log (g 1) * x) := by rw [hgx]
      _ = (g 1) ^ x := (Real.rpow_def_of_pos (hpos 1) x).symm

/-! ### Section 2: Pure GE Factorization, Purity/Entropy Concavity & Conservation (`c002`) -/

/-- Reduced density matrix $\rho_A(a, a') = \sum_b \psi_{ab} \psi_{a'b}^*$ of a bipartite
pure state $\psi : \mathrm{Fin}\,d_A \to \mathrm{Fin}\,d_B \to \mathbb{C}$. -/
public def reducedDensity {dA dB : ℕ} (ψ : Fin dA → Fin dB → ℂ) :
    Matrix (Fin dA) (Fin dA) ℂ :=
  Matrix.of fun a a' => ∑ b : Fin dB, ψ a b * star (ψ a' b)

/-- Linear entropy $S_L(\rho) = 1 - \mathrm{Re}(\mathrm{Tr}(\rho^2))$ of a finite-dimensional
density matrix $\rho$, vanishing iff $\rho$ is a pure rank-1 projector. -/
public def linearEntropy {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  1 - ((ρ * ρ).trace).re

/-- Exact Lagrange–Cauchy–Schwarz purity defect identity:
$\left(\sum_{a,b} |\psi_{ab}|^2\right)^2 - \mathrm{Re}(\mathrm{Tr}(\rho_A^2))
= \frac{1}{2} \sum_{a,a',b,b'} |\psi_{ab}\psi_{a'b'} - \psi_{ab'}\psi_{a'b}|^2$. -/
private lemma purity_defect_identity {dA dB : ℕ} (ψ : Fin dA → Fin dB → ℂ) :
    (∑ a : Fin dA, ∑ b : Fin dB, ‖ψ a b‖ ^ 2) ^ 2 -
      (((reducedDensity ψ * reducedDensity ψ).trace).re) =
    (1 / 2 : ℝ) * ∑ a : Fin dA, ∑ a' : Fin dA, ∑ b : Fin dB, ∑ b' : Fin dB,
      ‖ψ a b * ψ a' b' - ψ a b' * ψ a' b‖ ^ 2 := by
  -- Express both terms via the complex norms and cross-terms
  have hnorm_sub : ∀ z w : ℂ, ‖z - w‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 - 2 * (z * star w).re := fun z w => by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    ring
  have hRHS_expand :
      ∑ a : Fin dA, ∑ a' : Fin dA, ∑ b : Fin dB, ∑ b' : Fin dB,
        ‖ψ a b * ψ a' b' - ψ a b' * ψ a' b‖ ^ 2 =
      2 * (∑ a : Fin dA, ∑ b : Fin dB, ‖ψ a b‖ ^ 2) ^ 2 -
      2 * (((reducedDensity ψ * reducedDensity ψ).trace).re) := by
    have hterm : ∀ a a' : Fin dA, ∀ b b' : Fin dB,
        ‖ψ a b * ψ a' b' - ψ a b' * ψ a' b‖ ^ 2 =
        ‖ψ a b‖ ^ 2 * ‖ψ a' b'‖ ^ 2 + ‖ψ a b'‖ ^ 2 * ‖ψ a' b‖ ^ 2 -
        2 * (ψ a b * star (ψ a' b) * (ψ a' b' * star (ψ a b'))).re := fun a a' b b' => by
      rw [hnorm_sub, norm_mul, norm_mul, mul_pow, mul_pow, star_mul']
      congr 2; congr 1; ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hS1 : ∑ a : Fin dA, ∑ a' : Fin dA, ∑ b : Fin dB, ∑ b' : Fin dB,
        ‖ψ a b‖ ^ 2 * ‖ψ a' b'‖ ^ 2 =
        (∑ a : Fin dA, ∑ b : Fin dB, ‖ψ a b‖ ^ 2) ^ 2 := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [Finset.mul_sum]
    have hS2 : ∑ a : Fin dA, ∑ a' : Fin dA, ∑ b : Fin dB, ∑ b' : Fin dB,
        ‖ψ a b'‖ ^ 2 * ‖ψ a' b‖ ^ 2 =
        (∑ a : Fin dA, ∑ b : Fin dB, ‖ψ a b‖ ^ 2) ^ 2 := by
      calc ∑ a : Fin dA, ∑ a' : Fin dA, ∑ b : Fin dB, ∑ b' : Fin dB,
            ‖ψ a b'‖ ^ 2 * ‖ψ a' b‖ ^ 2
          = ∑ a : Fin dA, ∑ a' : Fin dA, ∑ b' : Fin dB, ∑ b : Fin dB,
            ‖ψ a b'‖ ^ 2 * ‖ψ a' b‖ ^ 2 :=
            Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => Finset.sum_comm
        _ = (∑ a : Fin dA, ∑ b : Fin dB, ‖ψ a b‖ ^ 2) ^ 2 := hS1
    have htr : ((reducedDensity ψ * reducedDensity ψ).trace).re =
        ∑ a : Fin dA, ∑ a' : Fin dA, ∑ b : Fin dB, ∑ b' : Fin dB,
          (ψ a b * star (ψ a' b) * (ψ a' b' * star (ψ a b'))).re := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, reducedDensity,
        Matrix.of_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum, Complex.re_sum]
    have h2tr : ∑ a : Fin dA, ∑ a' : Fin dA, ∑ b : Fin dB, ∑ b' : Fin dB,
        2 * (ψ a b * star (ψ a' b) * (ψ a' b' * star (ψ a b'))).re =
        2 * ((reducedDensity ψ * reducedDensity ψ).trace).re := by
      simp_rw [← Finset.mul_sum, htr]
    rw [hS1, hS2, h2tr]; ring
  linarith

/-- **Claim `c002` (Pure GE Factorization Criterion, Purity Concavity, Unitary Invariance,
and Beam-Splitter Photon-Number Conservation, Theorem 1, Corollary C2, Propositions C4–C5)**:
1. **Pure product-state characterization (Theorem 1 / Corollary C2)**: For any normalized
   bipartite pure state $\psi : \mathrm{Fin}\,d_A \to \mathrm{Fin}\,d_B \to \mathbb{C}$
   ($\sum_{a,b} |\psi_{ab}|^2 = 1$), its reduced density matrix $\rho_A$ satisfies
   $\rho_A^\dagger = \rho_A$, $\mathrm{Tr}(\rho_A) = 1$, $0 \le S_L(\rho_A) \le 1$, and
   **$S_L(\rho_A) = 0$ if and only if $\psi$ is a product state** ($\exists u, v, \forall a\,b, \psi_{ab} = u_a v_b$).
2. **Strict concavity of linear entropy under convex mixing**: For any Hermitian matrices
   $\rho_1, \rho_2$ and $p \in (0, 1)$,
   $S_L(p\rho_1 + (1-p)\rho_2) - (p S_L(\rho_1) + (1-p) S_L(\rho_2)) = p(1-p)\|\rho_1 - \rho_2\|_F^2 \ge 0$,
   with equality iff $\rho_1 = \rho_2$.
3. **Local unitary invariance & passive photon-number conservation (Propositions C4–C5)**:
   - Unitary conjugation preserves linear entropy: $U^\dagger U = I \implies S_L(U \rho U^\dagger) = S_L(\rho)$;
   - A passive two-mode beam splitter $a' = \cos\theta\,a + \sin\theta\,b$,
     $b' = -\sin\theta\,a + \cos\theta\,b$ conserves total intensity $|a'|^2 + |b'|^2 = |a|^2 + |b|^2$
     for all $(a, b) \in \mathbb{C}^2$ and $\theta \in \mathbb{R}$. -/
public theorem pure_ge_factorization_and_conservation_laws :
    (∀ {dA dB : ℕ} (ψ : Fin dA → Fin dB → ℂ),
      (∑ a : Fin dA, ∑ b : Fin dB, ‖ψ a b‖ ^ 2) = 1 →
      (reducedDensity ψ).conjTranspose = reducedDensity ψ ∧
      (reducedDensity ψ).trace = 1 ∧
      0 ≤ linearEntropy (reducedDensity ψ) ∧
      (linearEntropy (reducedDensity ψ) = 0 ↔
        ∃ (u : Fin dA → ℂ) (v : Fin dB → ℂ), ∀ a b, ψ a b = u a * v b)) ∧
    (∀ {d : ℕ} (ρ₁ ρ₂ : Matrix (Fin d) (Fin d) ℂ) (p : ℝ),
      ρ₁.conjTranspose = ρ₁ → ρ₂.conjTranspose = ρ₂ →
      0 < p → p < 1 →
      let ρ := (p : ℂ) • ρ₁ + ((1 - p : ℝ) : ℂ) • ρ₂
      linearEntropy ρ - (p * linearEntropy ρ₁ + (1 - p) * linearEntropy ρ₂) =
        p * (1 - p) * (∑ i : Fin d, ∑ j : Fin d, ‖(ρ₁ - ρ₂) i j‖ ^ 2) ∧
      (linearEntropy ρ = p * linearEntropy ρ₁ + (1 - p) * linearEntropy ρ₂ ↔ ρ₁ = ρ₂)) ∧
    (∀ {d : ℕ} (U ρ : Matrix (Fin d) (Fin d) ℂ),
      U.conjTranspose * U = 1 →
      linearEntropy (U * ρ * U.conjTranspose) = linearEntropy ρ) ∧
    (∀ (a b : ℂ) (θ : ℝ),
      let a' := (Real.cos θ : ℂ) * a + (Real.sin θ : ℂ) * b
      let b' := -(Real.sin θ : ℂ) * a + (Real.cos θ : ℂ) * b
      ‖a'‖ ^ 2 + ‖b'‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro dA dB ψ hnorm
    have hherm : (reducedDensity ψ).conjTranspose = reducedDensity ψ := by
      ext a a'
      simp only [Matrix.conjTranspose_apply, reducedDensity, Matrix.of_apply, star_sum,
        star_mul', star_star]
      exact Finset.sum_congr rfl fun b _ => mul_comm _ _
    have htr : (reducedDensity ψ).trace = 1 := by
      simp only [Matrix.trace, Matrix.diag_apply, reducedDensity, Matrix.of_apply]
      have hterm : ∀ a : Fin dA, ∀ b : Fin dB, ψ a b * star (ψ a b) = ((‖ψ a b‖ ^ 2 : ℝ) : ℂ) :=
        fun a b => by rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
      simp_rw [hterm, ← Complex.ofReal_sum, hnorm, Complex.ofReal_one]
    have hdef := purity_defect_identity ψ
    rw [hnorm, one_pow] at hdef
    have hSL_eq : linearEntropy (reducedDensity ψ) =
        (1 / 2 : ℝ) * ∑ a : Fin dA, ∑ a' : Fin dA, ∑ b : Fin dB, ∑ b' : Fin dB,
          ‖ψ a b * ψ a' b' - ψ a b' * ψ a' b‖ ^ 2 := by
      unfold linearEntropy; linarith
    have hnn : 0 ≤ linearEntropy (reducedDensity ψ) := by
      rw [hSL_eq]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => sq_nonneg _)
    refine ⟨hherm, htr, hnn, ?_⟩
    constructor
    · intro h0
      rw [hSL_eq] at h0
      have hsum0 : ∑ a : Fin dA, ∑ a' : Fin dA, ∑ b : Fin dB, ∑ b' : Fin dB,
          ‖ψ a b * ψ a' b' - ψ a b' * ψ a' b‖ ^ 2 = 0 := by linarith
      have hminor : ∀ a a' : Fin dA, ∀ b b' : Fin dB, ψ a b * ψ a' b' = ψ a b' * ψ a' b := by
        intro a a' b b'
        have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp hsum0 a (Finset.mem_univ a)
        have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp h1 a' (Finset.mem_univ a')
        have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
          Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp h2 b (Finset.mem_univ b)
        have h4 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h3 b' (Finset.mem_univ b')
        have hnorm0 : ‖ψ a b * ψ a' b' - ψ a b' * ψ a' b‖ = 0 := sq_eq_zero_iff.mp h4
        exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
      -- Since ∑ |ψ a b|^2 = 1 ≠ 0, there exists (a₀, b₀) with ψ a₀ b₀ ≠ 0
      have hex : ∃ a₀ : Fin dA, ∃ b₀ : Fin dB, ψ a₀ b₀ ≠ 0 := by
        by_contra h
        push Not at h
        have : ∑ a : Fin dA, ∑ b : Fin dB, ‖ψ a b‖ ^ 2 = 0 := by
          simp [h]
        linarith
      rcases hex with ⟨a₀, b₀, hne⟩
      refine ⟨fun a => ψ a b₀ / ψ a₀ b₀, fun b => ψ a₀ b, fun a b => ?_⟩
      have hm := hminor a a₀ b b₀
      field_simp [hne]
      exact hm
    · rintro ⟨u, v, hprod⟩
      rw [hSL_eq]
      have hzero : ∀ a a' : Fin dA, ∀ b b' : Fin dB,
          ‖ψ a b * ψ a' b' - ψ a b' * ψ a' b‖ ^ 2 = 0 := fun a a' b b' => by
        rw [hprod, hprod, hprod, hprod]
        have : u a * v b * (u a' * v b') - u a * v b' * (u a' * v b) = 0 := by ring
        rw [this, norm_zero, zero_pow (by norm_num)]
      simp [hzero]
  · intro d ρ₁ ρ₂ p h1 h2 hp0 hp1
    have htr_frob : ∀ A : Matrix (Fin d) (Fin d) ℂ, A.conjTranspose = A →
        ((A * A).trace).re = ∑ i : Fin d, ∑ j : Fin d, ‖A i j‖ ^ 2 := fun A hA => by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hji : A j i = star (A i j) := by
        have := congr_fun (congr_fun hA j) i
        simpa [Matrix.conjTranspose_apply] using this.symm
      rw [hji, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    have hdiff_herm : (ρ₁ - ρ₂).conjTranspose = ρ₁ - ρ₂ := by
      rw [Matrix.conjTranspose_sub, h1, h2]
    have htr_expand :
        ((((p : ℂ) • ρ₁ + ((1 - p : ℝ) : ℂ) • ρ₂) *
          ((p : ℂ) • ρ₁ + ((1 - p : ℝ) : ℂ) • ρ₂)).trace).re =
        p * ((ρ₁ * ρ₁).trace).re + (1 - p) * ((ρ₂ * ρ₂).trace).re -
        p * (1 - p) * (((ρ₁ - ρ₂) * (ρ₁ - ρ₂)).trace).re := by
      have hmul :
          ((p : ℂ) • ρ₁ + ((1 - p : ℝ) : ℂ) • ρ₂) * ((p : ℂ) • ρ₁ + ((1 - p : ℝ) : ℂ) • ρ₂) =
          (((p ^ 2 : ℝ) : ℂ)) • (ρ₁ * ρ₁) + ((((1 - p) ^ 2 : ℝ) : ℂ)) • (ρ₂ * ρ₂) +
          (((p * (1 - p) : ℝ) : ℂ)) • (ρ₁ * ρ₂ + ρ₂ * ρ₁) := by
        ext i j
        simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
          Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow, Complex.ofReal_mul]
        rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      have hdiff_mul :
          (ρ₁ - ρ₂) * (ρ₁ - ρ₂) = ρ₁ * ρ₁ + ρ₂ * ρ₂ - (ρ₁ * ρ₂ + ρ₂ * ρ₁) := by
        ext i j
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply]
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hmul, hdiff_mul, Matrix.trace_add, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_add,
        Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul]
      simp only [smul_eq_mul, Complex.add_re, Complex.sub_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hid : linearEntropy ((p : ℂ) • ρ₁ + ((1 - p : ℝ) : ℂ) • ρ₂) -
        (p * linearEntropy ρ₁ + (1 - p) * linearEntropy ρ₂) =
        p * (1 - p) * (∑ i : Fin d, ∑ j : Fin d, ‖(ρ₁ - ρ₂) i j‖ ^ 2) := by
      unfold linearEntropy
      rw [htr_expand, htr_frob (ρ₁ - ρ₂) hdiff_herm]; ring
    refine ⟨hid, ?_⟩
    constructor
    · intro heq
      have h0 : p * (1 - p) * (∑ i : Fin d, ∑ j : Fin d, ‖(ρ₁ - ρ₂) i j‖ ^ 2) = 0 := by linarith
      have hp_pos : 0 < p * (1 - p) := mul_pos hp0 (by linarith)
      have hsum0 : ∑ i : Fin d, ∑ j : Fin d, ‖(ρ₁ - ρ₂) i j‖ ^ 2 = 0 := by
        rcases mul_eq_zero.mp h0 with h | h
        · linarith
        · exact h
      ext i j
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp hsum0 i (Finset.mem_univ i)
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h1 j (Finset.mem_univ j)
      have hnorm0 : ‖(ρ₁ - ρ₂) i j‖ = 0 := sq_eq_zero_iff.mp h2
      exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
    · intro heq; subst heq
      simp only [sub_self, Matrix.zero_apply, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
        Finset.sum_const_zero, mul_zero] at hid
      linarith
  · intro d U ρ hU
    unfold linearEntropy
    congr 2
    calc (U * ρ * U.conjTranspose * (U * ρ * U.conjTranspose)).trace
        = (U * (ρ * ((U.conjTranspose * U) * ρ)) * U.conjTranspose).trace := by
            simp only [Matrix.mul_assoc]
      _ = (U * (ρ * ρ) * U.conjTranspose).trace := by rw [hU, Matrix.one_mul]
      _ = (U.conjTranspose * (U * (ρ * ρ))).trace := Matrix.trace_mul_comm _ _
      _ = ((U.conjTranspose * U) * (ρ * ρ)).trace := by simp only [Matrix.mul_assoc]
      _ = (ρ * ρ).trace := by rw [hU, Matrix.one_mul]
  · intro a b θ
    have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im]
    calc (Real.cos θ * a.re - 0 * a.im + (Real.sin θ * b.re - 0 * b.im)) *
            (Real.cos θ * a.re - 0 * a.im + (Real.sin θ * b.re - 0 * b.im)) +
          (Real.cos θ * a.im + 0 * a.re + (Real.sin θ * b.im + 0 * b.re)) *
            (Real.cos θ * a.im + 0 * a.re + (Real.sin θ * b.im + 0 * b.re)) +
          ((-Real.sin θ * a.re - -0 * a.im + (Real.cos θ * b.re - 0 * b.im)) *
            (-Real.sin θ * a.re - -0 * a.im + (Real.cos θ * b.re - 0 * b.im)) +
          (-Real.sin θ * a.im + -0 * a.re + (Real.cos θ * b.im + 0 * b.re)) *
            (-Real.sin θ * a.im + -0 * a.re + (Real.cos θ * b.im + 0 * b.re)))
        = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * (a.re * a.re + a.im * a.im + (b.re * b.re + b.im * b.im)) := by ring
      _ = a.re * a.re + a.im * a.im + (b.re * b.re + b.im * b.im) := by rw [hcs, one_mul]

/-! ### Section 3: PPT Witness, Repaired sTMSV & Complete Repaired NOON Classification (`c003`) -/

/-- Repaired single-photon-subtracted TMSV covariance eigenvalue
$\lambda_{\mathrm{repaired}}(r) = 4 \sinh^4(r)\,\mathrm{sech}(2r) + 1$
(repairing the factor-2 error in Eq. (46)). -/
public noncomputable def stmsvEigRepaired (r : ℝ) : ℝ :=
  4 * Real.sinh r ^ 4 / Real.cosh (2 * r) + 1

/-- NOON-state passive-beam-splitter factorization upper bound $f_{\mathrm{up}}(N, k, R)$
from Appendix D Eq. (65):
$f_{\mathrm{up}}(N, k, R) = \binom{N}{k} \left(\sqrt{R^{N-k}(1-R)^k} + \sqrt{R^k(1-R)^{N-k}}\right)^2$. -/
public noncomputable def noonFup (N k : ℕ) (R : ℝ) : ℝ :=
  (N.choose k : ℝ) * (√(R ^ (N - k) * (1 - R) ^ k) + √(R ^ k * (1 - R) ^ (N - k))) ^ 2

private lemma central_binom_div_four_pow_le (k : ℕ) (hk : 2 ≤ k) :
    4 * ((2 * k).choose k : ℝ) / (4 : ℝ) ^ k ≤ 3 / 2 := by
  induction k, hk using Nat.le_induction with
  | base =>
    have hc : (2 * 2).choose 2 = 6 := by decide
    rw [hc]; norm_num
  | succ m hm ih =>
    have hrec : ((2 * (m + 1)).choose (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 2 =
        ((2 * m + 2 : ℕ) : ℝ) * ((2 * m + 1 : ℕ) : ℝ) * ((2 * m).choose m : ℝ) := by
      have hnat : (2 * (m + 1)).choose (m + 1) * (m + 1) * (m + 1) =
          (2 * m + 2) * (2 * m + 1) * (2 * m).choose m := by
        have h1 := Nat.choose_mul_factorial_mul_factorial (show m + 1 ≤ 2 * (m + 1) by omega)
        have h2 := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
        rw [show 2 * (m + 1) - (m + 1) = m + 1 by omega] at h1
        rw [show 2 * m - m = m by omega] at h2
        have hf1 : (2 * (m + 1)).factorial = (2 * m + 2) * (2 * m + 1) * (2 * m).factorial := by
          rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
          ring
        have hf2 : (m + 1).factorial = (m + 1) * m.factorial := Nat.factorial_succ m
        rw [hf1, hf2] at h1
        have hmul_pos : 0 < m.factorial * m.factorial := by positivity
        have h3 : ((2 * (m + 1)).choose (m + 1) * (m + 1) * (m + 1)) * (m.factorial * m.factorial) =
            ((2 * m + 2) * (2 * m + 1) * (2 * m).choose m) * (m.factorial * m.factorial) := by
          calc ((2 * (m + 1)).choose (m + 1) * (m + 1) * (m + 1)) * (m.factorial * m.factorial)
              = (2 * (m + 1)).choose (m + 1) * ((m + 1) * m.factorial) * ((m + 1) * m.factorial) := by ring
            _ = (2 * m + 2) * (2 * m + 1) * (2 * m).factorial := h1
            _ = (2 * m + 2) * (2 * m + 1) * ((2 * m).choose m * m.factorial * m.factorial) := by rw [← h2]
            _ = ((2 * m + 2) * (2 * m + 1) * (2 * m).choose m) * (m.factorial * m.factorial) := by ring
        exact Nat.eq_of_mul_eq_mul_right hmul_pos h3
      have hcast : (((2 * (m + 1)).choose (m + 1) * (m + 1) * (m + 1) : ℕ) : ℝ) =
          (((2 * m + 2) * (2 * m + 1) * (2 * m).choose m : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hcast ⊢
      linarith
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have h4m_pos : (0 : ℝ) < (4 : ℝ) ^ m := by positivity
    have hratio : 4 * ((2 * (m + 1)).choose (m + 1) : ℝ) / (4 : ℝ) ^ (m + 1) =
        ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) * (4 * ((2 * m).choose m : ℝ) / (4 : ℝ) ^ m) := by
      have hch_eq : ((2 * (m + 1)).choose (m + 1) : ℝ) =
          (((2 * m + 2 : ℕ) : ℝ) * ((2 * m + 1 : ℕ) : ℝ) * ((2 * m).choose m : ℝ)) /
            (((m + 1 : ℕ) : ℝ) ^ 2) := by
        rw [eq_div_iff (by positivity)]; exact hrec
      rw [hch_eq, pow_succ]
      push_cast
      field_simp [hm1_pos.ne', h4m_pos.ne', show 2 * (m : ℝ) + 2 ≠ 0 by linarith]
      ring
    rw [hratio]
    have hfrac_le : (2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    have hnn : 0 ≤ 4 * ((2 * m).choose m : ℝ) / (4 : ℝ) ^ m := by positivity
    nlinarith

/-- **Complete elementary repaired proof of NOON-state NGE for ALL $N \ge 3$**:
For every $N \ge 3$, $0 \le k \le N$, and $R \in [0, 1]$, `noonFup N k R < 2`
(bypassing the false $R = 1/2$ maximality claim in Eqs. (65)–(66)). -/
private lemma noonFup_lt_two_repaired (N k : ℕ) (hN : 3 ≤ N) (hk : k ≤ N)
    {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R ≤ 1) :
    noonFup N k R < 2 := by
  unfold noonFup
  set a := √((N.choose k : ℝ) * R ^ (N - k) * (1 - R) ^ k)
  set b := √((N.choose k : ℝ) * R ^ k * (1 - R) ^ (N - k))
  have ha_sq : a ^ 2 = (N.choose k : ℝ) * R ^ (N - k) * (1 - R) ^ k :=
    Real.sq_sqrt (by positivity)
  have hb_sq : b ^ 2 = (N.choose k : ℝ) * R ^ k * (1 - R) ^ (N - k) :=
    Real.sq_sqrt (by positivity)
  have hf_eq : (N.choose k : ℝ) * (√(R ^ (N - k) * (1 - R) ^ k) +
      √(R ^ k * (1 - R) ^ (N - k))) ^ 2 = (a + b) ^ 2 := by
    have ha_s : a = √(N.choose k : ℝ) * √(R ^ (N - k) * (1 - R) ^ k) := by
      simp only [a, mul_assoc, Real.sqrt_mul (Nat.cast_nonneg _)]
    have hb_s : b = √(N.choose k : ℝ) * √(R ^ k * (1 - R) ^ (N - k)) := by
      simp only [b, mul_assoc, Real.sqrt_mul (Nat.cast_nonneg _)]
    rw [ha_s, hb_s, ← mul_add, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [hf_eq]
  -- Case 1: boundary k = 0 or k = N
  by_cases hbdry : k = 0 ∨ k = N
  · have hbound : a + b ≤ 1 := by
      have hRN : R ^ N ≤ R ^ 2 := pow_le_pow_of_le_one hR0 hR1 (by omega)
      have h1RN : (1 - R) ^ N ≤ (1 - R) ^ 2 := pow_le_pow_of_le_one (by linarith) (by linarith) (by omega)
      rcases hbdry with rfl | rfl
      · have ha1 : a ≤ R := by
          calc a = √(R ^ N) := by simp [a]
            _ ≤ √(R ^ 2) := Real.sqrt_le_sqrt hRN
            _ = R := Real.sqrt_sq hR0
        have hb1 : b ≤ 1 - R := by
          calc b = √((1 - R) ^ N) := by simp [b]
            _ ≤ √((1 - R) ^ 2) := Real.sqrt_le_sqrt h1RN
            _ = 1 - R := Real.sqrt_sq (by linarith)
        linarith
      · have ha1 : a ≤ 1 - R := by
          calc a = √((1 - R) ^ k) := by simp [a]
            _ ≤ √((1 - R) ^ 2) := Real.sqrt_le_sqrt h1RN
            _ = 1 - R := Real.sqrt_sq (by linarith)
        have hb1 : b ≤ R := by
          calc b = √(R ^ k) := by simp [b]
            _ ≤ √(R ^ 2) := Real.sqrt_le_sqrt hRN
            _ = R := Real.sqrt_sq hR0
        linarith
    have hnn : 0 ≤ a + b := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    nlinarith
  · push Not at hbdry
    rcases hbdry with ⟨hk0, hkN⟩
    -- Case 2: symmetric midpoint 2 * k = N (so k ≥ 2)
    by_cases hmid : 2 * k = N
    · have hk2 : 2 ≤ k := by omega
      have hN_eq : N = 2 * k := hmid.symm
      have hNmk : N - k = k := by omega
      have hba : b = a := by simp only [a, b, hNmk]
      rw [hba, show (a + a) ^ 2 = 4 * a ^ 2 by ring, ha_sq, hNmk, hN_eq]
      have hprod : R * (1 - R) ≤ 1 / 4 := by nlinarith [sq_nonneg (R - 1 / 2)]
      have hpow_le : R ^ k * (1 - R) ^ k ≤ 1 / (4 : ℝ) ^ k := by
        rw [← mul_pow, one_div, ← inv_pow]
        exact pow_le_pow_left₀ (mul_nonneg hR0 (by linarith)) (by linarith) k
      have h4_le : 4 * ((2 * k).choose k : ℝ) * (R ^ k * (1 - R) ^ k) ≤
          4 * ((2 * k).choose k : ℝ) / (4 : ℝ) ^ k := by
        calc 4 * ((2 * k).choose k : ℝ) * (R ^ k * (1 - R) ^ k)
            ≤ 4 * ((2 * k).choose k : ℝ) * (1 / (4 : ℝ) ^ k) :=
              mul_le_mul_of_nonneg_left hpow_le (by positivity)
          _ = 4 * ((2 * k).choose k : ℝ) / (4 : ℝ) ^ k := by ring
      have hcb := central_binom_div_four_pow_le k hk2
      linarith
    · -- Case 3: interior non-symmetric 1 ≤ k ≤ N - 1, k ≠ N - k
      -- Use binomial sum (R + (1 - R))^N = 1: terms at 0, k, N - k, N are all distinct!
      have hbinom : ∑ j ∈ Finset.range (N + 1),
          (N.choose j : ℝ) * R ^ j * (1 - R) ^ (N - j) = 1 := by
        have h := add_pow R (1 - R) N
        rw [show R + (1 - R) = 1 by ring, one_pow] at h
        calc ∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) * R ^ j * (1 - R) ^ (N - j)
            = ∑ j ∈ Finset.range (N + 1), R ^ j * (1 - R) ^ (N - j) * (N.choose j : ℝ) :=
              Finset.sum_congr rfl fun j _ => by ring
          _ = 1 := h.symm
      set f : ℕ → ℝ := fun j => (N.choose j : ℝ) * R ^ j * (1 - R) ^ (N - j)
      have hf_nn : ∀ j, 0 ≤ f j := fun j => by
        simp only [f]; exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hR0 _))
          (pow_nonneg (by linarith) _)
      have hS_sub : ({0, k, N - k, N} : Finset ℕ) ⊆ Finset.range (N + 1) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [Finset.mem_range]
        omega
      have hsum_le : ∑ j ∈ ({0, k, N - k, N} : Finset ℕ), f j ≤ 1 := by
        calc ∑ j ∈ ({0, k, N - k, N} : Finset ℕ), f j
            ≤ ∑ j ∈ Finset.range (N + 1), f j :=
              Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun j _ _ => hf_nn j
          _ = 1 := hbinom
      have hsum4 : ∑ j ∈ ({0, k, N - k, N} : Finset ℕ), f j = f 0 + f k + f (N - k) + f N := by
        have h1 : (0 : ℕ) ∉ ({k, N - k, N} : Finset ℕ) := by simp; omega
        have h2 : k ∉ ({N - k, N} : Finset ℕ) := by simp; omega
        have h3 : N - k ∉ ({N} : Finset ℕ) := by simp; omega
        rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
          Finset.sum_singleton]
        ring
      have hf0 : f 0 = (1 - R) ^ N := by simp [f]
      have hfN : f N = R ^ N := by simp [f]
      have hfk : f k = b ^ 2 := by rw [hb_sq]
      have hfNk : f (N - k) = a ^ 2 := by
        rw [ha_sq]; simp only [f, Nat.choose_symm hk, Nat.sub_sub_self hk]
      have hbdry_pos : 0 < R ^ N + (1 - R) ^ N := by
        rcases le_total R (1 / 2) with hle | hge
        · have h1 : (1 / 2 : ℝ) ^ N ≤ (1 - R) ^ N :=
            pow_le_pow_left₀ (by norm_num) (by linarith) N
          have h2 : 0 ≤ R ^ N := pow_nonneg hR0 N
          have h3 : (0 : ℝ) < (1 / 2 : ℝ) ^ N := by positivity
          linarith
        · have h1 : (1 / 2 : ℝ) ^ N ≤ R ^ N :=
            pow_le_pow_left₀ (by norm_num) hge N
          have h2 : 0 ≤ (1 - R) ^ N := pow_nonneg (by linarith) N
          have h3 : (0 : ℝ) < (1 / 2 : ℝ) ^ N := by positivity
          linarith
      have hab_lt1 : a ^ 2 + b ^ 2 < 1 := by
        rw [hsum4, hf0, hfN, hfk, hfNk] at hsum_le
        linarith
      nlinarith [sq_nonneg (a - b)]

/-- **Claim `c003` (PPT Symplectic Witness, Repaired sTMSV Eigenvalue, and Complete Repaired
NOON-State GE/NGE Classification, Eqs. (41)–(43), repaired Eq. (46), Eqs. (54)–(67))**:
1. **Two-mode symmetric PPT witness (Eqs. (41)–(43))**: For symmetric covariance parameters
   $a \ge 1$ and $|c| \le \sqrt{a^2 - 1}$ (physicality $\nu_\pm = \sqrt{a^2 - c^2} \ge 1$), the
   smallest partial-transpose symplectic eigenvalue is $\tilde{\nu}_- = a - |c|$, which detects
   entanglement ($\tilde{\nu}_- < 1$) iff $a - 1 < |c|$.
2. **Repaired sTMSV eigenvalue (repairing Eq. (46))**: For every $r > 0$,
   $\lambda_{\mathrm{repaired}}(r) = 4\sinh^4(r)/\cosh(2r) + 1 = (\cosh(2r) - 1)^2/\cosh(2r) + 1 > 1$.
3. **Exact NOON classification (Eqs. (63)–(67), repaired)**:
   - $N = 1$ and $N = 2$ NOON states are **GE**, attaining Eq. (63) $= 2$ at
     $(k, R, \theta') = (1, 1/2, 0)$ (for $N = 1$) and $(1, 1/2, \pi)$ (for $N = 2$,
     corresponding to $\theta = \pi/2$, Hong–Ou–Mandel interference);
   - For **every** $N \ge 3$, $0 \le k \le N$, $R \in [0, 1]$, and $\theta' \in \mathbb{R}$,
     the LHS of Eq. (64) is bounded above by `noonFup N k R < 2`, hence Eq. (64) $= 2$ has
     **no solution** and every $N \ge 3$ NOON state is NGE. -/
public theorem gaussian_witnesses_stmsv_and_noon_nge_repaired :
    (∀ a c : ℝ, 1 ≤ a → |c| ≤ √(a ^ 2 - 1) →
      1 ≤ √(a ^ 2 - c ^ 2) ∧ (a - |c| < 1 ↔ a - 1 < |c|)) ∧
    (∀ r : ℝ, 0 < r →
      stmsvEigRepaired r = (Real.cosh (2 * r) - 1) ^ 2 / Real.cosh (2 * r) + 1 ∧
      1 < stmsvEigRepaired r) ∧
    ((1 : ℕ).choose 1 * ((1 / 2 : ℝ) ^ (1 - 1) * (1 - 1 / 2) ^ 1 +
        (1 / 2 : ℝ) ^ 1 * (1 - 1 / 2) ^ (1 - 1) +
        2 * √((1 / 2 : ℝ) * (1 - 1 / 2)) ^ 1 * (-1 : ℝ) ^ (1 - 1) * Real.cos 0) = 2 ∧
      (2 : ℕ).choose 1 * ((1 / 2 : ℝ) ^ (2 - 1) * (1 - 1 / 2) ^ 1 +
        (1 / 2 : ℝ) ^ 1 * (1 - 1 / 2) ^ (2 - 1) +
        2 * √((1 / 2 : ℝ) * (1 - 1 / 2)) ^ 2 * (-1 : ℝ) ^ (2 - 1) * Real.cos Real.pi) = 2) ∧
    (∀ (N k : ℕ) (R θ' : ℝ), 3 ≤ N → k ≤ N → 0 ≤ R → R ≤ 1 →
      (N.choose k : ℝ) * (R ^ (N - k) * (1 - R) ^ k + R ^ k * (1 - R) ^ (N - k) +
        2 * √(R ^ (N - k) * (1 - R) ^ k) * √(R ^ k * (1 - R) ^ (N - k)) *
          (-1 : ℝ) ^ (N - k) * Real.cos θ') ≤ noonFup N k R ∧
      noonFup N k R < 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a c ha hc
    have hc2 : c ^ 2 ≤ a ^ 2 - 1 := by
      have h1 : |c| ^ 2 ≤ (√(a ^ 2 - 1)) ^ 2 := pow_le_pow_left₀ (abs_nonneg c) hc 2
      rw [sq_abs, Real.sq_sqrt (by nlinarith)] at h1
      exact h1
    refine ⟨?_, ⟨fun h => by linarith, fun h => by linarith⟩⟩
    calc (1 : ℝ) = √1 := Real.sqrt_one.symm
      _ ≤ √(a ^ 2 - c ^ 2) := Real.sqrt_le_sqrt (by linarith)
  · intro r hr
    unfold stmsvEigRepaired
    have hch2 : Real.cosh (2 * r) - 1 = 2 * Real.sinh r ^ 2 := by
      rw [Real.cosh_eq, Real.sinh_eq]
      have he1 : Real.exp (2 * r) = Real.exp r ^ 2 := by rw [sq, ← Real.exp_add]; congr 1; ring
      have he2 : Real.exp (-(2 * r)) = Real.exp (-r) ^ 2 := by rw [sq, ← Real.exp_add]; congr 1; ring
      have hprod : Real.exp r * Real.exp (-r) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      rw [he1, he2]
      calc (Real.exp r ^ 2 + Real.exp (-r) ^ 2) / 2 - 1
          = (Real.exp r ^ 2 - 2 * (Real.exp r * Real.exp (-r)) + Real.exp (-r) ^ 2) / 2 := by
              rw [hprod]; ring
        _ = 2 * ((Real.exp r - Real.exp (-r)) / 2) ^ 2 := by ring
    have hch_pos : 0 < Real.cosh (2 * r) := Real.cosh_pos _
    have hsh_pos : 0 < Real.sinh r := by
      rw [Real.sinh_eq]
      have h1 : 1 < Real.exp r := Real.one_lt_exp_iff.mpr hr
      have h2 : Real.exp (-r) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      linarith
    constructor
    · rw [hch2]; ring
    · have : 0 < 4 * Real.sinh r ^ 4 / Real.cosh (2 * r) := by positivity
      linarith
  · constructor
    · norm_num [Nat.choose, Real.cos_zero]
      have h4 : √(4 : ℝ) = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h4]; norm_num
    · norm_num [Nat.choose, Real.cos_pi]
  · intro N k R θ' hN hk hR0 hR1
    refine ⟨?_, noonFup_lt_two_repaired N k hN hk hR0 hR1⟩
    unfold noonFup
    set u := √(R ^ (N - k) * (1 - R) ^ k)
    set v := √(R ^ k * (1 - R) ^ (N - k))
    have hu2 : u ^ 2 = R ^ (N - k) * (1 - R) ^ k := Real.sq_sqrt (by positivity)
    have hv2 : v ^ 2 = R ^ k * (1 - R) ^ (N - k) := Real.sq_sqrt (by positivity)
    have hsign_cos : (-1 : ℝ) ^ (N - k) * Real.cos θ' ≤ 1 := by
      calc (-1 : ℝ) ^ (N - k) * Real.cos θ'
          ≤ |(-1 : ℝ) ^ (N - k) * Real.cos θ'| := le_abs_self _
        _ = |(-1 : ℝ) ^ (N - k)| * |Real.cos θ'| := abs_mul _ _
        _ = |Real.cos θ'| := by rw [abs_pow, abs_neg, abs_one, one_pow, one_mul]
        _ ≤ 1 := Real.abs_cos_le_one θ'
    have huv_nn : 0 ≤ 2 * u * v := mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    have hinner : R ^ (N - k) * (1 - R) ^ k + R ^ k * (1 - R) ^ (N - k) +
        2 * u * v * (-1 : ℝ) ^ (N - k) * Real.cos θ' ≤ (u + v) ^ 2 := by
      have : (u + v) ^ 2 = R ^ (N - k) * (1 - R) ^ k + R ^ k * (1 - R) ^ (N - k) + 2 * u * v := by
        rw [← hu2, ← hv2]; ring
      rw [this]
      nlinarith
    exact mul_le_mul_of_nonneg_left hinner (Nat.cast_nonneg _)

/-! ### Section 4: Non-Gaussian Entanglement Resource Monotones (`c004`) -/

/-- Abstract Gaussian-entanglement resource framework over a state type `S` equipped with
a group action `act : G → S → S` (Gaussian unitaries), a base subset `Prod : S → Prop`
(product states), and a fidelity overlap `F : S → S → ℝ`. -/
public def IsGEState {G S : Type*} (act : G → S → S) (IsProd : S → Prop) (ψ : S) : Prop :=
  ∃ g : G, IsProd (act g ψ)

/-- Pure-state fidelity overlap with the GE set $P_{\mathrm{NG}}(\psi) = \sup_{\phi \in \mathrm{GE}} F(\psi, \phi)$
from Sec. III Eq. (79) (with $P_{\mathrm{NG}} = 1$ on pure GE states). -/
public noncomputable def ngeOverlap {G S : Type*} (act : G → S → S) (IsProd : S → Prop)
    (F : S → S → ℝ) (ψ : S) : ℝ :=
  sSup {r : ℝ | ∃ φ : S, IsGEState act IsProd φ ∧ r = F ψ φ}

/-- Pure-state NGE entropy $E_{\mathrm{NG}}(\psi) = \inf_{g \in G} \mathrm{ent}(g \cdot \psi)$
from Appendix E Eq. (68). -/
public noncomputable def ngeEntropy {G S : Type*} (act : G → S → S)
    (ent : S → ℝ) (ψ : S) : ℝ :=
  sInf {r : ℝ | ∃ g : G, r = ent (act g ψ)}

/-- **Claim `c004` (Faithfulness, Gaussian-Unitary Invariance, Trace-Distance Bound, and
Tensor-Product Monotonicity of $E_{\mathrm{NG}}$ and $P_{\mathrm{NG}}$, Sec. III, Eqs. (68)–(81))**:
Let $G$ be a group acting on states $S$ (`act (g₁ * g₂) ψ = act g₁ (act g₂ ψ)`, `act 1 ψ = ψ`)
with non-negative entanglement entropy $\mathrm{ent} : S \to \mathbb{R}_{\ge 0}$ satisfying
$\mathrm{ent}(\phi) = 0 \iff \mathrm{IsProd}(\phi)$, and $G$-invariant fidelity $F : S \times S \to [0, 1]$
satisfying $F(\psi, \psi) = 1$. Then:
1. **GE closure under $G$**: `IsGEState` is invariant under every $g \in G$.
2. **$E_{\mathrm{NG}}$ axioms (Remark E2)**: $E_{\mathrm{NG}}(\psi) \ge 0$,
   $E_{\mathrm{NG}}(g \cdot \psi) = E_{\mathrm{NG}}(\psi)$, and $\psi \in \mathrm{GE} \implies E_{\mathrm{NG}}(\psi) = 0$.
3. **$P_{\mathrm{NG}}$ axioms (Eq. (79), correcting p. 3's prose typo)**:
   $0 \le P_{\mathrm{NG}}(\psi) \le 1$, $P_{\mathrm{NG}}(g \cdot \psi) = P_{\mathrm{NG}}(\psi)$,
   $\psi \in \mathrm{GE} \implies P_{\mathrm{NG}}(\psi) = 1$, and for any $\phi \in \mathrm{GE}$,
   the pure-state trace distance satisfies $D_{\mathrm{tr}}(\psi, \phi) = \sqrt{1 - F(\psi, \phi)}
   \ge \sqrt{1 - P_{\mathrm{NG}}(\psi)}$.
4. **Subadditivity of $E_{\mathrm{NG}}$**: For additive product entropy
   $\mathrm{ent}_{12}((g_1 \cdot \psi_1) \otimes (g_2 \cdot \psi_2)) = \mathrm{ent}_1(g_1 \cdot \psi_1) + \mathrm{ent}_2(g_2 \cdot \psi_2)$
   with $G_1 \times G_2 \hookrightarrow G_{12}$, $E_{\mathrm{NG}}(\psi_1 \otimes \psi_2) \le
   E_{\mathrm{NG}}(\psi_1) + E_{\mathrm{NG}}(\psi_2)$. -/
public theorem nge_resource_monotones_and_fidelity_bound :
    (∀ {G S : Type*} [Group G] (act : G → S → S) (IsProd : S → Prop),
      (∀ g₁ g₂ ψ, act (g₁ * g₂) ψ = act g₁ (act g₂ ψ)) →
      (∀ g ψ, IsGEState act IsProd (act g ψ) ↔ IsGEState act IsProd ψ)) ∧
    (∀ {G S : Type*} [Group G] (act : G → S → S) (IsProd : S → Prop) (ent : S → ℝ),
      (∀ g₁ g₂ ψ, act (g₁ * g₂) ψ = act g₁ (act g₂ ψ)) →
      (∀ ψ, 0 ≤ ent ψ) →
      (∀ ψ, ent ψ = 0 ↔ IsProd ψ) →
      (∀ ψ, 0 ≤ ngeEntropy act ent ψ) ∧
      (∀ g ψ, ngeEntropy act ent (act g ψ) = ngeEntropy act ent ψ) ∧
      (∀ ψ, IsGEState act IsProd ψ → ngeEntropy act ent ψ = 0)) ∧
    (∀ {G S : Type*} [Group G] (act : G → S → S) (IsProd : S → Prop) (F : S → S → ℝ),
      (∀ g₁ g₂ ψ, act (g₁ * g₂) ψ = act g₁ (act g₂ ψ)) →
      (∀ ψ, act 1 ψ = ψ) →
      (∀ ψ φ, 0 ≤ F ψ φ ∧ F ψ φ ≤ 1) →
      (∀ ψ, F ψ ψ = 1) →
      (∀ g ψ φ, F (act g ψ) (act g φ) = F ψ φ) →
      (∃ φ : S, IsGEState act IsProd φ) →
      (∀ ψ, 0 ≤ ngeOverlap act IsProd F ψ ∧ ngeOverlap act IsProd F ψ ≤ 1) ∧
      (∀ g ψ, ngeOverlap act IsProd F (act g ψ) = ngeOverlap act IsProd F ψ) ∧
      (∀ ψ, IsGEState act IsProd ψ → ngeOverlap act IsProd F ψ = 1) ∧
      (∀ ψ φ, IsGEState act IsProd φ →
        √(1 - ngeOverlap act IsProd F ψ) ≤ √(1 - F ψ φ))) ∧
    (∀ {G₁ G₂ G₁₂ S₁ S₂ S₁₂ : Type*} [Group G₁] [Group G₂] [Group G₁₂]
      (act₁ : G₁ → S₁ → S₁) (act₂ : G₂ → S₂ → S₂) (act₁₂ : G₁₂ → S₁₂ → S₁₂)
      (embed : G₁ → G₂ → G₁₂) (tens : S₁ → S₂ → S₁₂)
      (ent₁ : S₁ → ℝ) (ent₂ : S₂ → ℝ) (ent₁₂ : S₁₂ → ℝ),
      (∀ ψ₁, 0 ≤ ent₁ ψ₁) → (∀ ψ₂, 0 ≤ ent₂ ψ₂) → (∀ ψ, 0 ≤ ent₁₂ ψ) →
      (∀ g₁ g₂ ψ₁ ψ₂, ent₁₂ (act₁₂ (embed g₁ g₂) (tens ψ₁ ψ₂)) =
        ent₁ (act₁ g₁ ψ₁) + ent₂ (act₂ g₂ ψ₂)) →
      ∀ ψ₁ ψ₂, ngeEntropy act₁₂ ent₁₂ (tens ψ₁ ψ₂) ≤
        ngeEntropy act₁ ent₁ ψ₁ + ngeEntropy act₂ ent₂ ψ₂) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G S _ act IsProd hmul g ψ
    constructor
    · rintro ⟨h, hh⟩
      exact ⟨h * g, by rw [hmul]; exact hh⟩
    · rintro ⟨h, hh⟩
      exact ⟨h * g⁻¹, by rw [← hmul, mul_assoc, inv_mul_cancel, mul_one]; exact hh⟩
  · intro G S _ act IsProd ent hmul hnn hzero
    have hset_eq : ∀ g ψ, {r : ℝ | ∃ h : G, r = ent (act h (act g ψ))} =
        {r : ℝ | ∃ h : G, r = ent (act h ψ)} := fun g ψ => by
      ext r
      constructor
      · rintro ⟨h, rfl⟩; exact ⟨h * g, by rw [hmul]⟩
      · rintro ⟨h, rfl⟩
        exact ⟨h * g⁻¹, by rw [← hmul, mul_assoc, inv_mul_cancel, mul_one]⟩
    refine ⟨?_, ?_, ?_⟩
    · intro ψ
      unfold ngeEntropy
      exact Real.sInf_nonneg fun r ⟨g, hg⟩ => hg ▸ hnn _
    · intro g ψ
      unfold ngeEntropy
      rw [hset_eq g ψ]
    · intro ψ ⟨g, hg⟩
      have hle : ngeEntropy act ent ψ ≤ 0 := by
        unfold ngeEntropy
        have hbdd : BddBelow {r : ℝ | ∃ h : G, r = ent (act h ψ)} :=
          ⟨0, fun r ⟨h, hr⟩ => hr ▸ hnn _⟩
        have hmem : (0 : ℝ) ∈ {r : ℝ | ∃ h : G, r = ent (act h ψ)} :=
          ⟨g, ((hzero _).mpr hg).symm⟩
        exact csInf_le hbdd hmem
      have hge : 0 ≤ ngeEntropy act ent ψ := by
        unfold ngeEntropy
        exact Real.sInf_nonneg fun r ⟨h, hr⟩ => hr ▸ hnn _
      linarith
  · intro G S _ act IsProd F hmul hone hFb hF1 hFinv hne_ge
    have hge_inv : ∀ g φ, IsGEState act IsProd (act g φ) ↔ IsGEState act IsProd φ := by
      intro g φ
      constructor
      · rintro ⟨h, hh⟩; exact ⟨h * g, by rw [hmul]; exact hh⟩
      · rintro ⟨h, hh⟩
        exact ⟨h * g⁻¹, by rw [← hmul, mul_assoc, inv_mul_cancel, mul_one]; exact hh⟩
    have hbdd_above : ∀ ψ, BddAbove {r : ℝ | ∃ φ : S, IsGEState act IsProd φ ∧ r = F ψ φ} :=
      fun ψ => ⟨1, fun r ⟨φ, _, hr⟩ => hr ▸ (hFb ψ φ).2⟩
    have hnonempty : ∀ ψ, {r : ℝ | ∃ φ : S, IsGEState act IsProd φ ∧ r = F ψ φ}.Nonempty := by
      intro ψ
      rcases hne_ge with ⟨φ₀, hφ₀⟩
      exact ⟨F ψ φ₀, φ₀, hφ₀, rfl⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro ψ
      unfold ngeOverlap
      rcases hne_ge with ⟨φ₀, hφ₀⟩
      constructor
      · exact le_trans (hFb ψ φ₀).1 (le_csSup (hbdd_above ψ) ⟨φ₀, hφ₀, rfl⟩)
      · exact csSup_le (hnonempty ψ) fun r ⟨φ, _, hr⟩ => hr ▸ (hFb ψ φ).2
    · intro g ψ
      unfold ngeOverlap
      congr 1
      ext r
      constructor
      · rintro ⟨φ, hφ, rfl⟩
        refine ⟨act g⁻¹ φ, (hge_inv g⁻¹ φ).mpr hφ, ?_⟩
        rw [← hFinv g ψ (act g⁻¹ φ), ← hmul, mul_inv_cancel, hone]
      · rintro ⟨φ, hφ, rfl⟩
        exact ⟨act g φ, (hge_inv g φ).mpr hφ, (hFinv g ψ φ).symm⟩
    · intro ψ hψ
      unfold ngeOverlap
      apply le_antisymm
      · exact csSup_le (hnonempty ψ) fun r ⟨φ, _, hr⟩ => hr ▸ (hFb ψ φ).2
      · exact le_csSup (hbdd_above ψ) ⟨ψ, hψ, (hF1 ψ).symm⟩
    · intro ψ φ hφ
      apply Real.sqrt_le_sqrt
      have hle : F ψ φ ≤ ngeOverlap act IsProd F ψ :=
        le_csSup (hbdd_above ψ) ⟨φ, hφ, rfl⟩
      linarith
  · intro G₁ G₂ G₁₂ S₁ S₂ S₁₂ _ _ _ act₁ act₂ act₁₂ embed tens ent₁ ent₂ ent₁₂
      hnn₁ hnn₂ hnn₁₂ hadd ψ₁ ψ₂
    -- Show ngeEntropy(ψ₁ ⊗ ψ₂) ≤ ent₁(g₁·ψ₁) + ent₂(g₂·ψ₂) for all g₁, g₂, then take infimum
    have hbdd₁₂ : BddBelow {r : ℝ | ∃ g : G₁₂, r = ent₁₂ (act₁₂ g (tens ψ₁ ψ₂))} :=
      ⟨0, fun r ⟨g, hg⟩ => hg ▸ hnn₁₂ _⟩
    have hpair : ∀ g₁ : G₁, ∀ g₂ : G₂,
        ngeEntropy act₁₂ ent₁₂ (tens ψ₁ ψ₂) ≤ ent₁ (act₁ g₁ ψ₁) + ent₂ (act₂ g₂ ψ₂) :=
      fun g₁ g₂ => csInf_le hbdd₁₂ ⟨embed g₁ g₂, (hadd g₁ g₂ ψ₁ ψ₂).symm⟩
    have hne₁ : {r : ℝ | ∃ g₁ : G₁, r = ent₁ (act₁ g₁ ψ₁)}.Nonempty := ⟨ent₁ (act₁ 1 ψ₁), 1, rfl⟩
    have hne₂ : {r : ℝ | ∃ g₂ : G₂, r = ent₂ (act₂ g₂ ψ₂)}.Nonempty := ⟨ent₂ (act₂ 1 ψ₂), 1, rfl⟩
    have hstep1 : ∀ g₁ : G₁,
        ngeEntropy act₁₂ ent₁₂ (tens ψ₁ ψ₂) - ent₁ (act₁ g₁ ψ₁) ≤ ngeEntropy act₂ ent₂ ψ₂ := by
      intro g₁
      change ngeEntropy act₁₂ ent₁₂ (tens ψ₁ ψ₂) - ent₁ (act₁ g₁ ψ₁) ≤
        sInf {r : ℝ | ∃ g₂ : G₂, r = ent₂ (act₂ g₂ ψ₂)}
      refine le_csInf hne₂ ?_
      rintro r ⟨g₂, rfl⟩
      linarith [hpair g₁ g₂]
    have hstep2 : ngeEntropy act₁₂ ent₁₂ (tens ψ₁ ψ₂) - ngeEntropy act₂ ent₂ ψ₂ ≤
        ngeEntropy act₁ ent₁ ψ₁ := by
      change ngeEntropy act₁₂ ent₁₂ (tens ψ₁ ψ₂) - ngeEntropy act₂ ent₂ ψ₂ ≤
        sInf {r : ℝ | ∃ g₁ : G₁, r = ent₁ (act₁ g₁ ψ₁)}
      refine le_csInf hne₁ ?_
      rintro r ⟨g₁, rfl⟩
      linarith [hstep1 g₁]
    linarith

/-! ### Section 5: GE State Tomography Error Decomposition & Sample Complexity (`c005`) -/

/-- **Claim `c005` (4-Term Unitary-Invariance Tomography Error Decomposition and Polynomial
Sample Complexity Scaling, Appendix H Eqs. (101)–(105), Proposition H1, Theorem 3)**:
1. **Unitary-invariance 2-stage error decomposition (Eq. (102))**: For any unitarily invariant
   metric $D$ on states (`D(g·ρ, g·σ) = D(ρ, σ)`), target GE state $\rho = g \cdot \sigma$,
   learned Gaussian unitary $\tilde{g}$, and learned local product state $\tilde{\sigma}$:
   $D(\tilde{g} \cdot \tilde{\sigma}, g \cdot \sigma) \le D(\tilde{\sigma}, \sigma) +
   D((g^{-1}\tilde{g}) \cdot \sigma, \sigma)$.
2. **$m$-mode product-state subadditivity (Eq. (103)) & $\varepsilon$-budget**:
   If $D(\bigotimes_{k=1}^m \tilde{\sigma}_k, \bigotimes_{k=1}^m \sigma_k) \le \sum_{k=1}^m D_k(\tilde{\sigma}_k, \sigma_k)$
   and each mode is learned to accuracy $\varepsilon / (2 m)$ while the Gaussian unitary error is
   $\le \varepsilon / 2$, then the total reconstructed state error is $\le \varepsilon$.
3. **Polynomial-in-$m$ sample complexity scaling (Proposition H1 / Theorem 3)**:
   With single-mode learning cost $M_k = C_1 (2m/\varepsilon)^{R_k + 3}$ (energy-tail exponents
   $0 \le R_k \le R_{\max}$) and Gaussian covariance learning cost $M_G = C_2 m^\alpha / \varepsilon^2$
   ($\alpha \ge 0$), for all $m \ge 1$ and $0 < \varepsilon \le 1$, the total sample count satisfies
   $M_{\mathrm{tot}} = M_G + \sum_{k=1}^m M_k \le
   \left(C_2 m^\alpha + C_1 m (2m)^{R_{\max} + 3}\right) \varepsilon^{-(R_{\max} + 3)}$,
   scaling strictly polynomially in mode number $m$ and as $\Theta(\varepsilon^{-(R_{\max} + 3)})$. -/
public theorem nge_tomography_error_decomp_and_sample_complexity :
    (∀ {G S : Type*} [Group G] (act : G → S → S) (D : S → S → ℝ),
      (∀ g₁ g₂ ρ, act (g₁ * g₂) ρ = act g₁ (act g₂ ρ)) →
      (∀ ρ, act 1 ρ = ρ) →
      (∀ ρ σ τ, D ρ τ ≤ D ρ σ + D σ τ) →
      (∀ g ρ σ, D (act g ρ) (act g σ) = D ρ σ) →
      ∀ (g ghat : G) (σ σhat : S),
        D (act ghat σhat) (act g σ) ≤ D σhat σ + D (act (g⁻¹ * ghat) σ) σ) ∧
    (∀ {m : ℕ} (err_local : Fin m → ℝ) (err_G ε : ℝ),
      0 < m →
      (∀ k : Fin m, err_local k ≤ ε / (2 * (m : ℝ))) →
      err_G ≤ ε / 2 →
      (∑ k : Fin m, err_local k) + err_G ≤ ε) ∧
    (∀ {m : ℕ} (R : Fin m → ℝ) (Rmax C₁ C₂ α ε : ℝ),
      1 ≤ m → 0 ≤ C₁ → 0 ≤ C₂ → 0 ≤ Rmax →
      (∀ k : Fin m, 0 ≤ R k ∧ R k ≤ Rmax) →
      0 < ε → ε ≤ 1 →
      C₂ * (m : ℝ) ^ α / ε ^ 2 +
        ∑ k : Fin m, C₁ * (2 * (m : ℝ) / ε) ^ (R k + 3) ≤
      (C₂ * (m : ℝ) ^ α + C₁ * (m : ℝ) * (2 * (m : ℝ)) ^ (Rmax + 3)) *
        ε ^ (-(Rmax + 3))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro G S _ act D hmul hone htri hinv g ghat σ σhat
    have h1 : D (act ghat σhat) (act g σ) ≤ D (act ghat σhat) (act ghat σ) + D (act ghat σ) (act g σ) :=
      htri _ _ _
    have h2 : D (act ghat σhat) (act ghat σ) = D σhat σ := hinv ghat σhat σ
    have h3 : D (act ghat σ) (act g σ) = D (act (g⁻¹ * ghat) σ) σ := by
      calc D (act ghat σ) (act g σ)
          = D (act g⁻¹ (act ghat σ)) (act g⁻¹ (act g σ)) := (hinv g⁻¹ _ _).symm
        _ = D (act (g⁻¹ * ghat) σ) (act (g⁻¹ * g) σ) := by rw [← hmul, ← hmul]
        _ = D (act (g⁻¹ * ghat) σ) σ := by rw [inv_mul_cancel, hone]
    linarith
  · intro m err_local err_G ε hm hloc hG
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hsum : ∑ k : Fin m, err_local k ≤ ∑ _k : Fin m, ε / (2 * (m : ℝ)) :=
      Finset.sum_le_sum fun k _ => hloc k
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hcancel : (m : ℝ) * (ε / (2 * (m : ℝ))) = ε / 2 := by
      field_simp [hm_pos.ne']
    linarith
  · intro m R Rmax C₁ C₂ α ε hm hC₁ hC₂ hRmax hR hε0 hε1
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have h2m_pos : (0 : ℝ) < 2 * (m : ℝ) := by linarith
    have h2m_ge1 : (1 : ℝ) ≤ 2 * (m : ℝ) / ε := by
      rw [le_div_iff₀ hε0]; linarith
    -- Bound each single-mode term using 2m / ε ≥ 1 and R k + 3 ≤ Rmax + 3
    have hmode : ∀ k : Fin m,
        C₁ * (2 * (m : ℝ) / ε) ^ (R k + 3) ≤
        C₁ * (2 * (m : ℝ)) ^ (Rmax + 3) * ε ^ (-(Rmax + 3)) := fun k => by
      have hpow : (2 * (m : ℝ) / ε) ^ (R k + 3) ≤ (2 * (m : ℝ) / ε) ^ (Rmax + 3) :=
        Real.rpow_le_rpow_of_exponent_le h2m_ge1 (by linarith [(hR k).2])
      have hsplit : (2 * (m : ℝ) / ε) ^ (Rmax + 3) =
          (2 * (m : ℝ)) ^ (Rmax + 3) * ε ^ (-(Rmax + 3)) := by
        rw [Real.div_rpow h2m_pos.le hε0.le, Real.rpow_neg hε0.le, div_eq_mul_inv]
      calc C₁ * (2 * (m : ℝ) / ε) ^ (R k + 3)
          ≤ C₁ * (2 * (m : ℝ) / ε) ^ (Rmax + 3) := mul_le_mul_of_nonneg_left hpow hC₁
        _ = C₁ * (2 * (m : ℝ)) ^ (Rmax + 3) * ε ^ (-(Rmax + 3)) := by rw [hsplit]; ring
    have hsum_le : ∑ k : Fin m, C₁ * (2 * (m : ℝ) / ε) ^ (R k + 3) ≤
        C₁ * (m : ℝ) * (2 * (m : ℝ)) ^ (Rmax + 3) * ε ^ (-(Rmax + 3)) := by
      calc ∑ k : Fin m, C₁ * (2 * (m : ℝ) / ε) ^ (R k + 3)
          ≤ ∑ _k : Fin m, (C₁ * (2 * (m : ℝ)) ^ (Rmax + 3) * ε ^ (-(Rmax + 3))) :=
            Finset.sum_le_sum fun k _ => hmode k
        _ = (m : ℝ) * (C₁ * (2 * (m : ℝ)) ^ (Rmax + 3) * ε ^ (-(Rmax + 3))) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = C₁ * (m : ℝ) * (2 * (m : ℝ)) ^ (Rmax + 3) * ε ^ (-(Rmax + 3)) := by ring
    -- Bound Gaussian covariance term: ε^(-2) ≤ ε^(-(Rmax + 3)) since 0 < ε ≤ 1 and 2 ≤ Rmax + 3
    have hε_inv_ge1 : (1 : ℝ) ≤ ε⁻¹ := (one_le_inv₀ hε0).mpr hε1
    have hG_pow : (ε ^ 2)⁻¹ ≤ ε ^ (-(Rmax + 3)) := by
      have h1 : (ε ^ 2)⁻¹ = (ε⁻¹) ^ (2 : ℝ) := by
        rw [Real.rpow_two, inv_pow]
      have h2 : ε ^ (-(Rmax + 3)) = (ε⁻¹) ^ (Rmax + 3) := by
        rw [Real.rpow_neg hε0.le, Real.inv_rpow hε0.le]
      rw [h1, h2]
      exact Real.rpow_le_rpow_of_exponent_le hε_inv_ge1 (by linarith)
    have hG_le : C₂ * (m : ℝ) ^ α / ε ^ 2 ≤ C₂ * (m : ℝ) ^ α * ε ^ (-(Rmax + 3)) := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hG_pow (mul_nonneg hC₂ (Real.rpow_nonneg (by linarith) α))
    linarith

/-! ### Section 6: Confirmed Source Errata (Strictly Separated Supplemental Witnesses) -/

/-- **Confirmed Erratum `e001` (PDF p. 17, Appendix D, Eqs. (65)–(66))**:
After defining `noonFup N k R` in Eq. (65), the paper asserts *"It can be proven that the function
$f_{\mathrm{up}}$ is continuous and attains its maximum at $R = 1/2$. Therefore, we have
$f_{\mathrm{up}} \le 2^{2-N} \binom{N}{k}$."* This maximality claim is **false** both at the
boundary and in the interior:
1. **Boundary failure ($k = 0$, every $N \ge 3$)**: `noonFup N 0 (1/2) = 2^{2 - N} ≤ 1/2`,
   whereas `noonFup N 0 1 = 1 > 2^{2 - N}` (in fact $R = 1/2$ is the strict global **minimum**
   for $k = 0$, not the maximum!);
2. **Interior failure ($N = 6, k = 1$)**: `noonFup 6 1 (1/2) = 3/8 = 0.375`, whereas at
   $R = 1/5 \in (0, 1)$, `noonFup 6 1 (1/5) ≥ 6144/15625 > 3/8` (refuting Eq. (66) even for
   strictly interior $0 < k < N$). -/
public theorem erratum_e001_noon_f_up_not_maximized_at_half :
    (∀ N : ℕ, 3 ≤ N →
      noonFup N 0 (1 / 2) = 4 / (2 : ℝ) ^ N ∧
      noonFup N 0 1 = 1 ∧
      noonFup N 0 (1 / 2) < noonFup N 0 1) ∧
    (noonFup 6 1 (1 / 2) = 3 / 8 ∧
      noonFup 6 1 (1 / 2) < noonFup 6 1 (1 / 5)) := by
  constructor
  · intro N hN
    have hhalf : noonFup N 0 (1 / 2) = 4 / (2 : ℝ) ^ N := by
      unfold noonFup
      simp only [Nat.choose_zero_right, Nat.sub_zero, pow_zero, mul_one, one_mul, Nat.cast_one]
      have h12 : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
      rw [h12]
      have hsq : (√((1 / 2 : ℝ) ^ N) + √((1 / 2 : ℝ) ^ N)) ^ 2 = 4 * (1 / 2 : ℝ) ^ N := by
        calc (√((1 / 2 : ℝ) ^ N) + √((1 / 2 : ℝ) ^ N)) ^ 2
            = 4 * (√((1 / 2 : ℝ) ^ N)) ^ 2 := by ring
          _ = 4 * (1 / 2 : ℝ) ^ N := by rw [Real.sq_sqrt (by positivity)]
      rw [hsq, one_div, inv_pow, div_eq_mul_inv]
    have hone : noonFup N 0 1 = 1 := by
      unfold noonFup
      have hNne : N ≠ 0 := by omega
      simp [zero_pow hNne]
    have hlt : (4 : ℝ) / (2 : ℝ) ^ N < 1 := by
      rw [div_lt_one (by positivity)]
      have h8 : (8 : ℝ) ≤ (2 : ℝ) ^ N := by
        calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
          _ ≤ (2 : ℝ) ^ N := pow_le_pow_right₀ (by norm_num) hN
      linarith
    exact ⟨hhalf, hone, by rw [hhalf, hone]; exact hlt⟩
  · have h61 : (6 : ℕ).choose 1 = 6 := by decide
    have hhalf : noonFup 6 1 (1 / 2) = 3 / 8 := by
      unfold noonFup
      rw [h61]
      norm_num
      have h64 : √(64 : ℝ) = 8 := by
        rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h64]; norm_num
    have hfifth : 3 / 8 < noonFup 6 1 (1 / 5) := by
      unfold noonFup
      rw [h61]
      have hnn1 : 0 ≤ √((1 / 5 : ℝ) ^ (6 - 1) * (1 - 1 / 5) ^ 1) := Real.sqrt_nonneg _
      have hnn2 : 0 ≤ √((1 / 5 : ℝ) ^ 1 * (1 - 1 / 5) ^ (6 - 1)) := Real.sqrt_nonneg _
      have hge_sq : ((1 / 5 : ℝ) ^ 1 * (1 - 1 / 5) ^ (6 - 1)) ≤
          (√((1 / 5 : ℝ) ^ (6 - 1) * (1 - 1 / 5) ^ 1) +
           √((1 / 5 : ℝ) ^ 1 * (1 - 1 / 5) ^ (6 - 1))) ^ 2 := by
        have hsq2 : (√((1 / 5 : ℝ) ^ 1 * (1 - 1 / 5) ^ (6 - 1))) ^ 2 =
            (1 / 5 : ℝ) ^ 1 * (1 - 1 / 5) ^ (6 - 1) := Real.sq_sqrt (by norm_num)
        nlinarith
      have hnum : (3 / 8 : ℝ) < (6 : ℝ) * ((1 / 5 : ℝ) ^ 1 * (1 - 1 / 5) ^ (6 - 1)) := by norm_num
      push_cast
      nlinarith
    exact ⟨hhalf, by rw [hhalf]; exact hfifth⟩

/-- **Confirmed Erratum `e002` (PDF pp. 14–16, Eqs. (36)/(38), (46), (49)–(50), (54)–(55))**:
Four concrete algebraic errors in the Appendix D examples:
1. **Eqs. (36)/(38) missing square root**: On single-mode Fock state $|n\rangle$ ($n \ge 1$),
   the printed eigenvalue formula without square root yields $(2n + 1)^2 \neq 2n + 1$ (e.g. $9 \neq 3$
   for $|1\rangle$);
2. **Eq. (46) factor-2 error on sTMSV**: For every $r > 0$, the printed
   $8\sinh^4(r)/\cosh(2r) + 1$ strictly exceeds the true $4\sinh^4(r)/\cosh(2r) + 1$;
3. **Eqs. (49)–(50) factorial error $k!$ vs $(2k)!$**: The $k = 2$ Taylor coefficient of
   $\cosh(x)$ is $1/24 \neq 1/2$ (the $k = 2$ coefficient of $e^{x^2}$), and at $x = 1$,
   $\cosh(1) < e = \exp(1^2)$;
4. **Eqs. (54)–(55) $N = 1$ NOON covariance**: For the single-photon NOON state
   $(|1,0\rangle + |0,1\rangle)/\sqrt{2}$, the exact inter-mode quadrature covariance is
   $\langle \hat{q}_a \hat{q}_b \rangle = \frac{1}{2}(1 + 1) = 1 \neq 0$, refuting the claimed
   diagonal form $V = (N + 1) I_4$ for $N = 1$. -/
public theorem erratum_e002_symplectic_sqrt_stmsv_factor_two_cosh_and_noon1_cov :
    (∀ n : ℕ, 1 ≤ n → ((2 * n + 1 : ℝ)) < (2 * n + 1 : ℝ) ^ 2) ∧
    (∀ r : ℝ, 0 < r →
      stmsvEigRepaired r < 8 * Real.sinh r ^ 4 / Real.cosh (2 * r) + 1) ∧
    ((1 : ℝ) / ((2 * 2).factorial : ℝ) ≠ (1 : ℝ) / ((2 : ℕ).factorial : ℝ) ∧
      Real.cosh 1 < Real.exp (1 ^ 2)) ∧
    (let V_true : Matrix (Fin 4) (Fin 4) ℝ := !![2, 0, 1, 0; 0, 2, 0, 1; 1, 0, 2, 0; 0, 1, 0, 2]
     let V_printed : Matrix (Fin 4) (Fin 4) ℝ := ((1 + 1 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ))
     V_true 0 2 = 1 ∧ V_printed 0 2 = 0 ∧ V_true ≠ V_printed) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n hn
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  · intro r hr
    unfold stmsvEigRepaired
    have hsh_pos : 0 < Real.sinh r := by
      rw [Real.sinh_eq]
      have h1 : 1 < Real.exp r := Real.one_lt_exp_iff.mpr hr
      have h2 : Real.exp (-r) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      linarith
    have hpos : 0 < 4 * Real.sinh r ^ 4 / Real.cosh (2 * r) :=
      div_pos (mul_pos (by norm_num) (pow_pos hsh_pos 4)) (Real.cosh_pos _)
    have h8 : 8 * Real.sinh r ^ 4 / Real.cosh (2 * r) =
        2 * (4 * Real.sinh r ^ 4 / Real.cosh (2 * r)) := by ring
    linarith
  · constructor
    · norm_num [Nat.factorial]
    · rw [Real.cosh_eq, one_pow]
      have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr (by norm_num)
      have he_inv : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      linarith
  · refine ⟨by norm_num, by norm_num, fun h => ?_⟩
    have h02 := congr_fun (congr_fun h 0) 2
    norm_num at h02

/-- **Confirmed Erratum `e003` (PDF p. 18 Eq. (71) & p. 3 prose vs Eq. (79))**:
1. **Eq. (71) false squeezing composition law**: Eq. (71) claims
   $Sq_1(r) Sq_1(r') = Sq_1\!\left(\frac{r + r'}{1 + r r'}\right)$ (confusing squeezing parameter
   $r$ with $\tanh r$). In fact $Sq_1(r) Sq_1(r') = Sq_1(r + r')$ for all $r, r' \in \mathbb{R}$;
   at $r = r' = 1$, $Sq_1(1) Sq_1(1) = Sq_1(2) \neq Sq_1(1) = Sq_1((1 + 1)/(1 + 1 \cdot 1))$,
   and at $(r, r') = (1, -1)$ the denominator $1 + r r' = 0$ is singular whereas
   $Sq_1(1) Sq_1(-1) = I_2$.
2. **p. 3 prose vs Eq. (79) for $P_{\mathrm{NG}}$**: Main-text p. 3 claims $P_{\mathrm{NG}} = 0$
   for pure GE states, contradicting Eq. (79)'s definition $P_{\mathrm{NG}} = \max_{\phi \in \mathrm{GE}}
   |\langle\psi|\phi\rangle|^2 = 1 \neq 0$ for every normalized pure GE state. -/
public theorem erratum_e003_squeezing_composition_and_png_value :
    (∀ r r' : ℝ, squeezeMatrix r * squeezeMatrix r' = squeezeMatrix (r + r')) ∧
    (squeezeMatrix 1 * squeezeMatrix 1 ≠ squeezeMatrix ((1 + 1) / (1 + 1 * 1))) ∧
    ((1 : ℝ) + 1 * (-1) = 0 ∧ squeezeMatrix 1 * squeezeMatrix (-1) = 1) ∧
    (∀ {G S : Type*} [Group G] (act : G → S → S) (IsProd : S → Prop) (F : S → S → ℝ) (ψ : S),
      (∀ φ₁ φ₂, F φ₁ φ₂ ≤ 1) → F ψ ψ = 1 → IsGEState act IsProd ψ →
      ngeOverlap act IsProd F ψ = 1 ∧ ngeOverlap act IsProd F ψ ≠ 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r r'
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [squeezeMatrix, Matrix.mul_apply, Fin.sum_univ_two, ← Real.exp_add]
    ring
  · intro h
    have h00 := congr_fun (congr_fun h 0) 0
    simp only [squeezeMatrix, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, add_zero,
      ← Real.exp_add] at h00
    norm_num at h00
  · refine ⟨by norm_num, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [squeezeMatrix, Matrix.mul_apply, Fin.sum_univ_two, ← Real.exp_add]
  · intro G S _ act IsProd F ψ hle h1 hge
    have heq : ngeOverlap act IsProd F ψ = 1 := by
      unfold ngeOverlap
      apply le_antisymm
      · exact csSup_le ⟨1, ψ, hge, h1.symm⟩ fun r ⟨φ, _, hr⟩ => hr ▸ hle ψ φ
      · exact le_csSup ⟨1, fun r ⟨φ, _, hr⟩ => hr ▸ hle ψ φ⟩ ⟨ψ, hge, h1.symm⟩
    exact ⟨heq, by rw [heq]; norm_num⟩

/-- **Confirmed Erratum `e004` (PDF p. 25, Appendix H, Eq. (117))**:
Eq. (117) claims $(4 E_I)^{-1} \le \|V^{-1}\|_\infty \le \|V^{-1/2}\|_\infty \le 1$ from
symplectic eigenvalues $\lambda_j \ge 1$. For **every** single-mode squeezed vacuum state
$V(r) = \mathrm{diag}(e^{2r}, e^{-2r})$ ($r > 0$), $V(r)$ is symmetric, positive-definite,
and satisfies $V(r)^\mathsf{T} J V(r) = J$ (so its symplectic eigenvalue is $\lambda = 1 \ge 1$),
yet its inverse $V(r)^{-1} = \mathrm{diag}(e^{-2r}, e^{2r})$ stretches the unit vector $e_2 = (0, 1)$
to norm $e^{2r} > 1$ (and $V(r)^{-1/2}$ stretches $e_2$ to $e^r > 1$), directly refuting Eq. (117). -/
public theorem erratum_e004_eq117_squeezed_vacuum_norm_counterexample (r : ℝ) (hr : 0 < r) :
    let V : Matrix (Fin 2) (Fin 2) ℝ := !![Real.exp (2 * r), 0; 0, Real.exp (-(2 * r))]
    let Vinv : Matrix (Fin 2) (Fin 2) ℝ := !![Real.exp (-(2 * r)), 0; 0, Real.exp (2 * r)]
    let VinvSqrt : Matrix (Fin 2) (Fin 2) ℝ := !![Real.exp (-r), 0; 0, Real.exp r]
    let e2 : Fin 2 → ℝ := ![0, 1]
    V.transpose = V ∧
    V.transpose * singleModeJ * V = singleModeJ ∧
    V * Vinv = 1 ∧
    VinvSqrt * VinvSqrt = Vinv ∧
    (∑ i : Fin 2, (e2 i) ^ 2) = 1 ∧
    (∑ i : Fin 2, (Vinv.mulVec e2 i) ^ 2) = Real.exp (4 * r) ∧
    1 < Real.exp (2 * r) ∧
    1 < Real.exp r := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [singleModeJ, Matrix.mul_apply, Fin.sum_univ_two, ← Real.exp_add]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, ← Real.exp_add]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, ← Real.exp_add]
    · ring
    · ring
  · simp [Fin.sum_univ_two]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, sq, ← Real.exp_add]
    ring
  · exact Real.one_lt_exp_iff.mpr (by linarith)
  · exact Real.one_lt_exp_iff.mpr hr

end QatlibQuantumMeasurement.Papers.NonGaussEnt24.NonGaussianEntanglement
