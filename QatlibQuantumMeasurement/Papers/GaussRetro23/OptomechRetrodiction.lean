/-
Copyright (c) 2026 Qatlib. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Instances.Complex

/-!
# Quantum Retrodiction in Gaussian Systems and Applications in Optomechanics

Formalization of Jonas Lammers and Klemens Hammerer,
*Quantum retrodiction in Gaussian systems and applications in optomechanics*,
`arXiv:2309.03507v1` (2023).

## Contents

1. **General continuous-time Gaussian filtering & retrodiction** (Secs. II–III, App. A & C):
   Hilbert–Schmidt adjoint Lindblad/Hamiltonian/measurement superoperator identities (Eqs. (32)–(40),
   (A17)–(A24)), canonical symplectic form & Gaussian purity/Heisenberg bound (Eqs. (8), (25)),
   forward and repaired backward algebraic Riccati equations (Eqs. (19)–(22), (42)–(43), (C76)),
   and the arbitrary-dimension no-observation Lyapunov obstruction (Eqs. (44)–(45)).
2. **Decaying cavity BS/TMS duality & resonant optomechanics** (Sec. IV & Sec. V.D, Eqs. (48)–(94)):
   exact BS and TMS forward/backward Riccati equations, BS↔TMS duality (Table I),
   exact cavity retrodictive squeezing `V^E_{xx} = (1 - η)/η` and `V^E_{pp}` divergence (Eq. (56)),
   exact repaired backward ODE integral solution (Eq. (58) / repaired Eq. (59)),
   exact resonant optomechanical filtered & retrodicted variances `V^ρ_∞`, `V^E_∞` (Eqs. (85), (92)),
   exact excess `V^E_∞ - V^ρ_∞ = 1 / (2 η C)`, negative stability eigenvalue `λ_ρ = λ_E` (Eq. (86)),
   and exact `C, n̄ → ∞` (fixed `C_q`) and `η → 0⁺` asymptotic limits (Eqs. (90)–(93)).
3. **Resonant drive with red/blue sideband detection** (Sec. V.E, Eqs. (95)–(121), Table II):
   exact Lindblad quadrature identity `D[a] + D[a†] = D[x] + D[p]`, repaired `1/√2`-normalized
   sideband measurement channels restoring `∑ C_k† C_k ≤ ∑ L_j† L_j`, exact Riccati derivations of
   all 8 variances (Eqs. (99)–(100), (103)–(104), (111)–(112), (116)–(117)), exact sub-shot-noise
   thresholds (Eqs. (109), (121)), and exact large-`C` and ideal (`η = 1, C_q → ∞`) limits.
4. **Off-resonant (red-detuned) drive & ideal quadrature measurement** (Sec. V.F, Eqs. (122)–(130)):
   exact Stokes/anti-Stokes rates `Γ_± = Γ f_±`, general off-resonant Riccati variances `V^ρ_{xx}`
   (Eq. (126)) and `V^E_{xx}` (Eq. (127)), universal `C_+`-independent sub-shot-noise threshold
   `V^E_{xx} < 1 ↔ η > (1/2)(1 + 1/C_q^-)` (Eq. (128)), sideband-resolution resource threshold
   `(Ω_m/κ)² > (1 - C_q)/(4 C_q)` (Eq. (129)), and exact resolved-sideband limits
   `V^E_{xx} → (1 - η)/η` (Eq. (130)) and `V^ρ_{xx} → 1`.
5. **Confirmed source errata witnesses (`e001`–`e004`)**:
   - `e001`: Eq. (43) wrong sign `- 2 V_E Aᵀ A V_E` (vs `+ 2 V_E Aᵀ A V_E` in Eq. (C76)) and
     Eq. (41) spurious factor `2` in `2 V_E Aᵀ`;
   - `e002`: Eq. (59) wrong integral kernel `exp(-Γ(t_1 - τ)/2)` (vs `exp(-Γ(τ - t)/2)`) and
     Eqs. (88), (94) wrong sign `exp(-λ_ρ t) → +∞` with `λ_ρ < 0`;
   - `e003`: Eqs. (98) & (110) missing `1/√2` factor on `dW_{c,2}, dW_{s,2}` violating both
     `∑ L_j† L_j ≥ ∑ C_k† C_k` (for `η > 1/2`) and all printed sideband variance formulas;
   - `e004`: Eqs. (113)–(114) off by an exact factor `1/2`, converging to `(1/2, 1/2)` at
     `η = 1, C_q → ∞` and violating both Eq. (115) and Heisenberg uncertainty `V_{xx} V_{pp} ≥ 1`.
-/

@[expose] public section

noncomputable section

namespace QatlibQuantumMeasurement.Papers.GaussRetro23

open Filter Topology
open scoped Matrix

/-! ### Section 1: General Continuous-Time Gaussian Filtering & Retrodiction (`c001`) -/

/-- Lindblad dissipator superoperator `D[L] ρ = L ρ L† - (1/2)(L† L ρ + ρ L† L)` (Eq. (1), p. 2). -/
public def lindbladD {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  L * ρ * Lᴴ - ((1 / 2 : ℂ) • (Lᴴ * L * ρ + ρ * Lᴴ * L))

/-- Hilbert–Schmidt adjoint Lindblad superoperator `D†[L] E = L† E L - (1/2)(L† L E + E L† L)`
(Eq. (36), p. 6; Eq. (A22), p. 20). -/
public def lindbladDAdj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L E : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Lᴴ * E * L - ((1 / 2 : ℂ) • (Lᴴ * L * E + E * Lᴴ * L))

/-- Canonical `2M × 2M` symplectic form `σ = [[0, I_M], [-I_M, 0]]` (Eq. (8), p. 3). -/
public def sympForm (M : ℕ) : Matrix (Fin M ⊕ Fin M) (Fin M ⊕ Fin M) ℝ :=
  Matrix.fromBlocks 0 1 (-1) 0

/-- Single-mode (`2 × 2`) canonical symplectic matrix `σ = !![0, 1; -1, 0]` (Eq. (8), `M = 1`). -/
public def symp2 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1; -1, 0]

/-- Gaussian state / effect purity `P(V) = 1 / √(det V)` (Eq. (25), p. 5; Sec. III.D, p. 8). -/
public def gaussianPurity (V : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  1 / Real.sqrt V.det

/-- Forward conditional drift matrix `M_ρ = Q + 2 σ Bᵀ A - 2 V Aᵀ A` (Eq. (19), p. 4). -/
public def forwardDrift {n m : Type*} [Fintype n] [Fintype m]
    (Q σ : Matrix n n ℝ) (A B : Matrix m n ℝ) (V : Matrix n n ℝ) : Matrix n n ℝ :=
  Q + (2 : ℝ) • (σ * Bᵀ * A) - (2 : ℝ) • (V * Aᵀ * A)

/-- Backward conditional drift matrix `M_E = -Q - 2 σ Bᵀ A - 2 V Aᵀ A` (Eq. (42), p. 7). -/
public def backwardDrift {n m : Type*} [Fintype n] [Fintype m]
    (Q σ : Matrix n n ℝ) (A B : Matrix m n ℝ) (V : Matrix n n ℝ) : Matrix n n ℝ :=
  -Q - (2 : ℝ) • (σ * Bᵀ * A) - (2 : ℝ) • (V * Aᵀ * A)

/-- Gaussian diffusion matrix `D = 2 σ (Δ - Bᵀ B) σᵀ` (Eq. (21), p. 4). -/
public def diffusionMat {n m : Type*} [Fintype n] [Fintype m]
    (σ Δ : Matrix n n ℝ) (B : Matrix m n ℝ) : Matrix n n ℝ :=
  (2 : ℝ) • (σ * (Δ - Bᵀ * B) * σᵀ)

/-- Forward Riccati right-hand side `M_ρ V + V M_ρᵀ + D + 2 V Aᵀ A V` (Eq. (20), p. 4). -/
public def forwardRiccatiRHS {n m : Type*} [Fintype n] [Fintype m]
    (Q σ Δ : Matrix n n ℝ) (A B : Matrix m n ℝ) (V : Matrix n n ℝ) : Matrix n n ℝ :=
  let M := forwardDrift Q σ A B V
  M * V + V * Mᵀ + diffusionMat σ Δ B + (2 : ℝ) • (V * Aᵀ * A * V)

/-- Repaired backward Riccati right-hand side `M_E V + V M_Eᵀ + D + 2 V Aᵀ A V`
(App. C.7 Eq. (C76) scaled by `V_E = 2 κ_E^{(2)}`; repairing the minus sign in printed Eq. (43)). -/
public def backwardRiccatiRHS {n m : Type*} [Fintype n] [Fintype m]
    (Q σ Δ : Matrix n n ℝ) (A B : Matrix m n ℝ) (V : Matrix n n ℝ) : Matrix n n ℝ :=
  let M := backwardDrift Q σ A B V
  M * V + V * Mᵀ + diffusionMat σ Δ B + (2 : ℝ) • (V * Aᵀ * A * V)

/-- Printed Eq. (43) backward Riccati right-hand side with the erroneous minus sign
`M_E V + V M_Eᵀ + D - 2 V Aᵀ A V` (used only to witness confirmed erratum `e001`). -/
public def backwardRiccatiRHSPrintedEq43 {n m : Type*} [Fintype n] [Fintype m]
    (Q σ Δ : Matrix n n ℝ) (A B : Matrix m n ℝ) (V : Matrix n n ℝ) : Matrix n n ℝ :=
  let M := backwardDrift Q σ A B V
  M * V + V * Mᵀ + diffusionMat σ Δ B - (2 : ℝ) • (V * Aᵀ * A * V)

/-- Sec. III.A–B & App. A (Eqs. (32)–(40), (A17)–(A24), (C69)):
Exact Hilbert–Schmidt adjoint identities between the forward linear conditional master equation
and the backward effect equation:
1. Hamiltonian term: `Tr(E (-i [H, ρ])) = Tr((i [H, E]) ρ)` (Eq. (A20));
2. Lindblad dissipator: `Tr(E D[L]ρ) = Tr((D†[L]E) ρ)` (Eq. (A22));
3. Unitality of `D†`: `D†[L] 1 = 0` (p. 6);
4. Measurement superoperator: `Tr(E (C ρ + ρ C†)) = Tr((C† E + E C) ρ)` (Eq. (A24));
5. Forward-plus-sandwich decomposition: `D†[L] E = D[L] E + (L† E L - L E L†)` (Eq. (40)/(C69)). -/
public theorem hilbertSchmidt_adjoint_master_identities {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E ρ H L C : Matrix ι ι ℂ) :
    (E * ((-Complex.I) • (H * ρ - ρ * H))).trace = ((Complex.I • (H * E - E * H)) * ρ).trace ∧
    (E * lindbladD L ρ).trace = (lindbladDAdj L E * ρ).trace ∧
    lindbladDAdj L 1 = 0 ∧
    (E * (C * ρ + ρ * Cᴴ)).trace = ((Cᴴ * E + E * C) * ρ).trace ∧
    lindbladDAdj L E = lindbladD L E + (Lᴴ * E * L - L * E * Lᴴ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.trace_smul, Matrix.trace_sub, smul_eq_mul]
    have h1 : (E * (H * ρ)).trace = (E * H * ρ).trace := by rw [Matrix.mul_assoc]
    have h2 : (E * (ρ * H)).trace = (H * E * ρ).trace := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (E * ρ) H, Matrix.mul_assoc]
    rw [h1, h2]
    ring
  · unfold lindbladD lindbladDAdj
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_add, Matrix.add_mul, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add,
      smul_eq_mul]
    have h1 : (E * (L * ρ * Lᴴ)).trace = (Lᴴ * E * L * ρ).trace := by
      rw [Matrix.trace_mul_comm E (L * ρ * Lᴴ), Matrix.mul_assoc (L * ρ) Lᴴ E,
        Matrix.trace_mul_comm (L * ρ) (Lᴴ * E)]
      simp only [Matrix.mul_assoc]
    have h2 : (E * (Lᴴ * L * ρ)).trace = (E * Lᴴ * L * ρ).trace := by
      simp only [Matrix.mul_assoc]
    have h3 : (E * (ρ * Lᴴ * L)).trace = (Lᴴ * L * E * ρ).trace := by
      have ha : E * (ρ * Lᴴ * L) = (E * ρ) * (Lᴴ * L) := by simp only [Matrix.mul_assoc]
      rw [ha, Matrix.trace_mul_comm (E * ρ) (Lᴴ * L)]
      simp only [Matrix.mul_assoc]
    rw [h1, h2, h3]
    ring
  · unfold lindbladDAdj
    simp only [Matrix.mul_one, Matrix.one_mul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply, smul_eq_mul]
    ring
  · simp only [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]
    have h1 : (E * (C * ρ)).trace = (E * C * ρ).trace := by rw [Matrix.mul_assoc]
    have h2 : (E * (ρ * Cᴴ)).trace = (Cᴴ * E * ρ).trace := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (E * ρ) Cᴴ, Matrix.mul_assoc]
    rw [h1, h2, add_comm]
  · unfold lindbladD lindbladDAdj
    abel

/-- Canonical symplectic identities (Eq. (8)) and Gaussian purity bounds (Eq. (25), p. 5):
1. `sympForm M` is skew-symmetric and orthogonal (`σᵀ = -σ`, `σ² = -I`, `σ σᵀ = I`);
2. For any `2 × 2` covariance matrix satisfying Heisenberg's bound `det V ≥ 1`,
   `0 < P(V) ≤ 1`, with `P(V) = 1` iff `det V = 1`;
3. For a thermal state `V = (2 n̄ + 1) I_2` (`n̄ ≥ 0`), `P(V) = 1 / (2 n̄ + 1)`. -/
public theorem gaussian_purity_and_symplectic_form (M : ℕ) :
    ((sympForm M)ᵀ = -(sympForm M) ∧
     sympForm M * sympForm M = -1 ∧
     sympForm M * (sympForm M)ᵀ = 1) ∧
    (∀ V : Matrix (Fin 2) (Fin 2) ℝ, 1 ≤ V.det →
      0 < gaussianPurity V ∧ gaussianPurity V ≤ 1 ∧ (gaussianPurity V = 1 ↔ V.det = 1)) ∧
    (∀ nbar : ℝ, 0 ≤ nbar →
      gaussianPurity ((2 * nbar + 1) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 1 / (2 * nbar + 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · simp [sympForm, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg]
    · simp only [sympForm, Matrix.fromBlocks_multiply, Matrix.mul_zero,
        Matrix.mul_neg, Matrix.mul_one, add_zero, zero_add]
      ext i j; cases i <;> cases j <;> simp [Matrix.one_apply]
    · simp [sympForm, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
  · intro V hdet
    have hpos : 0 < V.det := lt_of_lt_of_le zero_lt_one hdet
    have hsq_pos : 0 < Real.sqrt V.det := Real.sqrt_pos.mpr hpos
    have hsq_ge : 1 ≤ Real.sqrt V.det := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hdet
    refine ⟨div_pos zero_lt_one hsq_pos, (div_le_one hsq_pos).mpr hsq_ge, ?_⟩
    unfold gaussianPurity
    rw [div_eq_one_iff_eq (ne_of_gt hsq_pos)]
    constructor
    · intro h
      have hsq := congrArg (· ^ 2) h
      simpa [Real.sq_sqrt (le_of_lt hpos)] using hsq.symm
    · intro h; rw [h, Real.sqrt_one]
  · intro nbar hnbar
    unfold gaussianPurity
    have hdet : ((2 * nbar + 1) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = (2 * nbar + 1) ^ 2 := by
      simp
    rw [hdet, Real.sqrt_sq (by linarith)]

/-- Forward/backward Riccati algebraic identities (Eqs. (19)–(22), repaired Eq. (43), App. C.7 Eq. (C76))
and the arbitrary-dimension no-observation Lyapunov obstruction (Eqs. (44)–(45), p. 7):
1. For any symmetric `V = Vᵀ`, the forward and repaired backward Riccati equations expand to
   `±((Q + 2 σ Bᵀ A) V + V (Q + 2 σ Bᵀ A)ᵀ) + D - 2 V Aᵀ A V` (both having `-2 V Aᵀ A V`);
2. **No-observation obstruction (Eqs. (44)–(45))**: in any positive dimension `n ≥ 1`, if
   `Q V_ρ + V_ρ Qᵀ = -D` for symmetric positive-definite `V_ρ, D`, then there does NOT exist a
   symmetric positive-definite `V_E` satisfying `-Q V_E - V_E Qᵀ = -D`. -/
public theorem forward_backward_riccati_and_lyapunov_obstruction :
    (∀ {n m : Type*} [Fintype n] [Fintype m]
      (Q σ Δ : Matrix n n ℝ) (A B : Matrix m n ℝ) (V : Matrix n n ℝ),
      Vᵀ = V →
      let K := Q + (2 : ℝ) • (σ * Bᵀ * A)
      forwardRiccatiRHS Q σ Δ A B V = K * V + V * Kᵀ + diffusionMat σ Δ B - (2 : ℝ) • (V * Aᵀ * A * V) ∧
      backwardRiccatiRHS Q σ Δ A B V = -K * V - V * Kᵀ + diffusionMat σ Δ B - (2 : ℝ) • (V * Aᵀ * A * V)) ∧
    (∀ {n : ℕ} (_ : 0 < n) (Q Vρ VE D : Matrix (Fin n) (Fin n) ℝ),
      Vρ.PosDef → VE.PosDef → D.PosDef →
      Q * Vρ + Vρ * Qᵀ = -D →
      -Q * VE - VE * Qᵀ ≠ -D) := by
  constructor
  · intro n m _ _ Q σ Δ A B V hVT K
    have hVAA_T : (V * Aᵀ * A)ᵀ = Aᵀ * A * V := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hVT, Matrix.mul_assoc]
    have h1 : forwardRiccatiRHS Q σ Δ A B V =
        K * V + V * Kᵀ + diffusionMat σ Δ B - (2 : ℝ) • (V * Aᵀ * A * V) := by
      unfold forwardRiccatiRHS forwardDrift
      change (K - (2 : ℝ) • (V * Aᵀ * A)) * V + V * (K - (2 : ℝ) • (V * Aᵀ * A))ᵀ +
          diffusionMat σ Δ B + (2 : ℝ) • (V * Aᵀ * A * V) = _
      rw [Matrix.transpose_sub, Matrix.transpose_smul, hVAA_T,
        Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul]
      have hassoc : V * (Aᵀ * A * V) = V * Aᵀ * A * V := by simp only [Matrix.mul_assoc]
      rw [hassoc]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have h2 : backwardRiccatiRHS Q σ Δ A B V =
        -K * V - V * Kᵀ + diffusionMat σ Δ B - (2 : ℝ) • (V * Aᵀ * A * V) := by
      unfold backwardRiccatiRHS backwardDrift
      dsimp only
      have hME : -Q - (2 : ℝ) • (σ * Bᵀ * A) - (2 : ℝ) • (V * Aᵀ * A) =
          -K - (2 : ℝ) • (V * Aᵀ * A) := by
        dsimp only [K]; abel
      rw [hME, Matrix.transpose_sub, Matrix.transpose_neg, Matrix.transpose_smul, hVAA_T,
        Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul]
      have hassoc : V * (Aᵀ * A * V) = V * Aᵀ * A * V := by simp only [Matrix.mul_assoc]
      rw [hassoc]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    exact ⟨h1, h2⟩
  · intro n hn Q Vρ VE D hVρ hVE hD hlyapρ hlyapE
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have : Nontrivial (Fin n → ℂ) := Function.nontrivial
    -- Lift real matrices to ℂ and pick an eigenvalue λ of Qᵀ on ℂ^n
    let QT_C : Matrix (Fin n) (Fin n) ℂ := Qᵀ.map Complex.ofReal
    let f : Module.End ℂ (Fin n → ℂ) := Matrix.toLin' QT_C
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue f
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    have hv_ne : v ≠ 0 := hv.2
    have hQv : QT_C *ᵥ v = μ • v := by
      simpa [f, Matrix.toLin'_apply] using hv.apply_eq_smul
    -- Helper: real PosDef matrix lifted to ℂ has strictly positive Hermitian form on v ≠ 0
    have hpos_lift : ∀ (M : Matrix (Fin n) (Fin n) ℝ), M.PosDef →
        0 < (star v ⬝ᵥ (M.map Complex.ofReal *ᵥ v)).re := by
      intro M hM
      let vr : Fin n → ℝ := fun i => (v i).re
      let vi : Fin n → ℝ := fun i => (v i).im
      have hne_pair : vr ≠ 0 ∨ vi ≠ 0 := by
        by_contra hboth
        push Not at hboth
        apply hv_ne
        funext i
        exact Complex.ext (congrFun hboth.1 i) (congrFun hboth.2 i)
      have hre_eq : (star v ⬝ᵥ (M.map Complex.ofReal *ᵥ v)).re =
          vr ⬝ᵥ (M *ᵥ vr) + vi ⬝ᵥ (M *ᵥ vi) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Complex.star_def, Matrix.map_apply,
          Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im, Complex.conj_re,
          Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero,
          neg_mul, sub_neg_eq_add, vr, vi]
        rw [Finset.sum_add_distrib]
      rw [hre_eq]
      have hr_nn : 0 ≤ vr ⬝ᵥ (M *ᵥ vr) := by
        by_cases h : vr = 0
        · simp [h]
        · exact le_of_lt (hM.dotProduct_mulVec_pos h)
      have hi_nn : 0 ≤ vi ⬝ᵥ (M *ᵥ vi) := by
        by_cases h : vi = 0
        · simp [h]
        · exact le_of_lt (hM.dotProduct_mulVec_pos h)
      rcases hne_pair with hr | hi
      · exact add_pos_of_pos_of_nonneg (hM.dotProduct_mulVec_pos hr) hi_nn
      · exact add_pos_of_nonneg_of_pos hr_nn (hM.dotProduct_mulVec_pos hi)
    -- Helper: star v ⬝ᵥ ((Q M + M Qᵀ) *ᵥ v) = (2 * μ.re) * (star v ⬝ᵥ (M *ᵥ v))
    have hlyap_form : ∀ (M : Matrix (Fin n) (Fin n) ℝ),
        (star v ⬝ᵥ ((Q * M + M * Qᵀ).map Complex.ofReal *ᵥ v)).re =
        (2 * μ.re) * (star v ⬝ᵥ (M.map Complex.ofReal *ᵥ v)).re := by
      intro M
      have hmap : (Q * M + M * Qᵀ).map Complex.ofReal =
          Q.map Complex.ofReal * M.map Complex.ofReal + M.map Complex.ofReal * QT_C := by
        ext i j
        simp [Matrix.mul_apply, QT_C]
      rw [hmap, Matrix.add_mulVec, dotProduct_add]
      have h1 : star v ⬝ᵥ ((Q.map Complex.ofReal * M.map Complex.ofReal) *ᵥ v) =
          star (QT_C *ᵥ v) ⬝ᵥ (M.map Complex.ofReal *ᵥ v) := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
        congr 1
        ext j
        simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.star_apply, QT_C,
          Matrix.map_apply, Matrix.transpose_apply, star_sum, star_mul',
          Complex.star_def, Complex.conj_ofReal]
        refine Finset.sum_congr rfl fun i _ => by ring
      have h2 : star v ⬝ᵥ ((M.map Complex.ofReal * QT_C) *ᵥ v) =
          μ * (star v ⬝ᵥ (M.map Complex.ofReal *ᵥ v)) := by
        rw [← Matrix.mulVec_mulVec, hQv, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
      rw [h1, h2, hQv, star_smul, smul_dotProduct, smul_eq_mul]
      set z : ℂ := star v ⬝ᵥ (M.map Complex.ofReal *ᵥ v)
      have hsum : star μ + μ = ((2 * μ.re : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [two_mul]
      have hcomb : star μ * z + μ * z = ((2 * μ.re : ℝ) : ℂ) * z := by
        rw [← add_mul, hsum]
      rw [hcomb, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hDpos : 0 < (star v ⬝ᵥ (D.map Complex.ofReal *ᵥ v)).re := hpos_lift D hD
    have hVρpos : 0 < (star v ⬝ᵥ (Vρ.map Complex.ofReal *ᵥ v)).re := hpos_lift Vρ hVρ
    have hVEpos : 0 < (star v ⬝ᵥ (VE.map Complex.ofReal *ᵥ v)).re := hpos_lift VE hVE
    have h1 := hlyap_form Vρ
    rw [hlyapρ] at h1
    have hnegD : (star v ⬝ᵥ ((-D).map Complex.ofReal *ᵥ v)).re =
        -(star v ⬝ᵥ (D.map Complex.ofReal *ᵥ v)).re := by
      have : (-D).map Complex.ofReal = -(D.map Complex.ofReal) := by ext i j; simp
      rw [this, Matrix.neg_mulVec, dotProduct_neg, Complex.neg_re]
    rw [hnegD] at h1
    have h2 := hlyap_form VE
    have hlyapE' : Q * VE + VE * Qᵀ = D := by
      have := congrArg Neg.neg hlyapE
      simpa [neg_add_rev, neg_sub, sub_eq_add_neg, add_comm] using this
    rw [hlyapE'] at h2
    have hμ_neg : μ.re < 0 := by nlinarith
    have hμ_pos : 0 < μ.re := by nlinarith
    linarith

/-! ### Section 2: Decaying Cavity BS/TMS Duality & Resonant Optomechanics (`c002`) -/

/-- Exact resonant optomechanical filtered steady-state variance `V^ρ_∞` (Eq. (85), p. 14). -/
public def resonantFilteredVar (η C nbar : ℝ) : ℝ :=
  (Real.sqrt (1 + 8 * η * C * (2 * C + 2 * nbar + 1)) - 1) / (4 * η * C)

/-- Exact resonant optomechanical retrodicted steady-state variance `V^E_∞` (Eq. (92), p. 15). -/
public def resonantRetrodictedVar (η C nbar : ℝ) : ℝ :=
  (Real.sqrt (1 + 8 * η * C * (2 * C + 2 * nbar + 1)) + 1) / (4 * η * C)

/-- Exact resonant optomechanical stability eigenvalue `λ_ρ = λ_E` (Eq. (86), p. 14). -/
public def resonantDriftEigenvalue (γ η C nbar : ℝ) : ℝ :=
  -(γ / 2) * Real.sqrt (1 + 8 * η * C * (2 * C + 2 * nbar + 1))

/-- Sec. IV.A–B (Eqs. (48)–(67), Table I):
Exact decaying-cavity beam-splitter (BS) and two-mode squeezing (TMS) Gaussian dynamics:
1. Forward BS Riccati equations match Eqs. (51a)–(51c) identically and have exact pure steady state
   `V^ρ = I_2` (`V^ρ_{xx} = V^ρ_{pp} = 1, V^ρ_{xp} = 0`, purity `1`, Eq. (52));
2. Backward BS Riccati equations match Eqs. (55a)–(55c) identically, with steady state
   `V^E_{xx} = (1 - η)/η` (Eq. (56)), squeezing `V^E_{xx} < 1 ↔ 1/2 < η`, limits `→ 0` (`η → 1`)
   and `→ +∞` (`η → 0⁺`), and NO finite `V^E_{pp} ≥ 0` with `det V_E ≥ 0` solving `V̇^E_{pp} = 0`;
3. **BS ↔ TMS duality (Table I, Eqs. (65)–(67))**: forward TMS Riccati RHS equals backward BS
   Riccati RHS identically, and backward TMS Riccati RHS equals forward BS Riccati RHS identically;
4. **Repaired backward ODE solution (Eq. (58) / repaired Eq. (59))**: for any continuous current
   `y : ℝ → ℝ`, `xE(t) = e^{-Γ(t_1-t)/2} x_1 + √(Γ/(2η)) ∫_t^{t_1} e^{-Γ(τ-t)/2} y(τ) dτ` satisfies
   `-dxE/dt = -(Γ/2) xE + √(Γ/(2η)) y(t)` and `xE(t_1) = x_1`. -/
public theorem decayingCavity_BS_and_TMS_duality (Γ η : ℝ) (hΓ : 0 < Γ) (hη0 : 0 < η) (_hη1 : η ≤ 1) :
    let Q_BS : Matrix (Fin 2) (Fin 2) ℝ := (-(Γ / 2)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let Q_TMS : Matrix (Fin 2) (Fin 2) ℝ := (Γ / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let Δ : Matrix (Fin 2) (Fin 2) ℝ := (Γ / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let A : Matrix (Fin 1) (Fin 2) ℝ := !![Real.sqrt (η * Γ / 2), 0]
    let B_BS : Matrix (Fin 1) (Fin 2) ℝ := !![0, Real.sqrt (η * Γ / 2)]
    let B_TMS : Matrix (Fin 1) (Fin 2) ℝ := !![0, -Real.sqrt (η * Γ / 2)]
    -- 1. Forward BS Eqs. (51a)–(51c) and pure steady state Eq. (52)
    (∀ Vxx Vxp Vpp : ℝ,
      let V : Matrix (Fin 2) (Fin 2) ℝ := !![Vxx, Vxp; Vxp, Vpp]
      let R := forwardRiccatiRHS Q_BS symp2 Δ A B_BS V
      R 0 0 = -(1 - 2 * η) * Γ * Vxx + (1 - η) * Γ - η * Γ * Vxx ^ 2 ∧
      R 0 1 = -(1 - η) * Γ * Vxp - η * Γ * Vxx * Vxp ∧
      R 1 1 = -Γ * Vpp + Γ - η * Γ * Vxp ^ 2) ∧
    (forwardRiccatiRHS Q_BS symp2 Δ A B_BS 1 = 0 ∧ gaussianPurity 1 = 1) ∧
    -- 2. Backward BS Eqs. (55a)–(55c), V^E_{xx} = (1-η)/η (Eq. (56)), squeezing iff η > 1/2, V^E_{pp} impossible
    (∀ Vxx Vxp Vpp : ℝ,
      let V : Matrix (Fin 2) (Fin 2) ℝ := !![Vxx, Vxp; Vxp, Vpp]
      let R := backwardRiccatiRHS Q_BS symp2 Δ A B_BS V
      R 0 0 = (1 - 2 * η) * Γ * Vxx + (1 - η) * Γ - η * Γ * Vxx ^ 2 ∧
      R 0 1 = (1 - η) * Γ * Vxp - η * Γ * Vxx * Vxp ∧
      R 1 1 = Γ * Vpp + Γ - η * Γ * Vxp ^ 2) ∧
    ((1 - 2 * η) * Γ * ((1 - η) / η) + (1 - η) * Γ - η * Γ * ((1 - η) / η) ^ 2 = 0 ∧
     ((1 - η) / η < 1 ↔ (1 / 2 : ℝ) < η) ∧
     (∀ Vxp Vpp : ℝ, 0 ≤ Vpp → 0 ≤ ((1 - η) / η) * Vpp - Vxp ^ 2 →
       0 < Γ * Vpp + Γ - η * Γ * Vxp ^ 2)) ∧
    -- 3. Exact BS ↔ TMS duality (Eqs. (65)–(67) & Table I)
    (∀ Vxx Vxp Vpp : ℝ,
      let V : Matrix (Fin 2) (Fin 2) ℝ := !![Vxx, Vxp; Vxp, Vpp]
      forwardRiccatiRHS Q_TMS symp2 Δ A B_TMS V = backwardRiccatiRHS Q_BS symp2 Δ A B_BS V ∧
      backwardRiccatiRHS Q_TMS symp2 Δ A B_TMS V = forwardRiccatiRHS Q_BS symp2 Δ A B_BS V) ∧
    -- 4. Repaired backward ODE solution (Eq. (58) / repaired Eq. (59))
    (∀ (y : ℝ → ℝ), Continuous y → ∀ (t1 x1 : ℝ),
      let xE : ℝ → ℝ := fun t =>
        Real.exp (-Γ * (t1 - t) / 2) * x1 +
        Real.sqrt (Γ / (2 * η)) * ∫ τ in t..t1, Real.exp (-Γ * (τ - t) / 2) * y τ
      xE t1 = x1 ∧
      ∀ t : ℝ, HasDerivAt xE ((Γ / 2) * xE t - Real.sqrt (Γ / (2 * η)) * y t) t) := by
  intro Q_BS Q_TMS Δ A B_BS B_TMS
  have hsq : Real.sqrt (η * Γ / 2) ^ 2 = η * Γ / 2 := Real.sq_sqrt (by positivity)
  have hsq2 : Real.sqrt (η * Γ / 2) * Real.sqrt (η * Γ / 2) = η * Γ / 2 := by
    rw [← sq]; exact hsq
  have hfwd : ∀ Vxx Vxp Vpp : ℝ,
      let V : Matrix (Fin 2) (Fin 2) ℝ := !![Vxx, Vxp; Vxp, Vpp]
      let R := forwardRiccatiRHS Q_BS symp2 Δ A B_BS V
      R 0 0 = -(1 - 2 * η) * Γ * Vxx + (1 - η) * Γ - η * Γ * Vxx ^ 2 ∧
      R 0 1 = -(1 - η) * Γ * Vxp - η * Γ * Vxx * Vxp ∧
      R 1 1 = -Γ * Vpp + Γ - η * Γ * Vxp ^ 2 := by
    intro Vxx Vxp Vpp V R
    refine ⟨?_, ?_, ?_⟩ <;>
      · simp only [R, forwardRiccatiRHS, forwardDrift, diffusionMat, Q_BS, symp2, Δ, A, B_BS, V,
          Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
          Matrix.transpose_apply, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.sum_univ_two, Fin.sum_univ_one,
          smul_eq_mul, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
        try linear_combination (4 * Vxx - 2 - 2 * Vxx ^ 2) * hsq2
        try linear_combination (2 * Vxp - 2 * Vxx * Vxp) * hsq2
        try linear_combination (-2 * Vxp ^ 2) * hsq2
  have hbwd : ∀ Vxx Vxp Vpp : ℝ,
      let V : Matrix (Fin 2) (Fin 2) ℝ := !![Vxx, Vxp; Vxp, Vpp]
      let R := backwardRiccatiRHS Q_BS symp2 Δ A B_BS V
      R 0 0 = (1 - 2 * η) * Γ * Vxx + (1 - η) * Γ - η * Γ * Vxx ^ 2 ∧
      R 0 1 = (1 - η) * Γ * Vxp - η * Γ * Vxx * Vxp ∧
      R 1 1 = Γ * Vpp + Γ - η * Γ * Vxp ^ 2 := by
    intro Vxx Vxp Vpp V R
    refine ⟨?_, ?_, ?_⟩ <;>
      · simp only [R, backwardRiccatiRHS, backwardDrift, diffusionMat, Q_BS, symp2, Δ, A, B_BS, V,
          Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.mul_apply,
          Matrix.transpose_apply, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.sum_univ_two, Fin.sum_univ_one,
          smul_eq_mul, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
        try linear_combination (-4 * Vxx - 2 - 2 * Vxx ^ 2) * hsq2
        try linear_combination (-2 * Vxp - 2 * Vxx * Vxp) * hsq2
        try linear_combination (-2 * Vxp ^ 2) * hsq2
  refine ⟨hfwd, ?_, hbwd, ?_, ?_, ?_⟩
  · constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        · simp only [Fin.zero_eta, Fin.mk_one, forwardRiccatiRHS, forwardDrift, diffusionMat,
            Q_BS, symp2, Δ, A, B_BS, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
            Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Matrix.zero_apply,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
            Fin.sum_univ_two, Fin.sum_univ_one, smul_eq_mul, Fin.isValue, ↓reduceIte,
            zero_ne_one, one_ne_zero]
          ring
    · simp [gaussianPurity]
  · have hηne : η ≠ 0 := ne_of_gt hη0
    refine ⟨by field_simp [hηne]; ring, ?_, ?_⟩
    · rw [div_lt_one hη0]; constructor <;> intro h <;> linarith
    · intro Vxp Vpp hVpp hdet
      have h1 : η * Vxp ^ 2 ≤ (1 - η) * Vpp := by
        have hmul : η * (((1 - η) / η) * Vpp - Vxp ^ 2) ≥ 0 := mul_nonneg (le_of_lt hη0) hdet
        have hsimpl : η * ((1 - η) / η) = 1 - η := mul_div_cancel₀ _ hηne
        nlinarith
      have h2 : η * Vxp ^ 2 ≤ Vpp := by nlinarith
      nlinarith
  · intro Vxx Vxp Vpp V
    constructor <;>
      · ext i j
        fin_cases i <;> fin_cases j <;>
          · simp only [forwardRiccatiRHS, backwardRiccatiRHS, forwardDrift, backwardDrift,
              diffusionMat, Q_BS, Q_TMS, symp2, Δ, A, B_BS, B_TMS, V,
              Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
              Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Matrix.of_apply,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
              Fin.sum_univ_two, Fin.sum_univ_one, smul_eq_mul, Fin.isValue, ↓reduceIte,
              zero_ne_one, one_ne_zero]
            ring
  · intro y hy t1 x1 xE
    constructor
    · simp [xE]
    · intro t
      set c := Real.sqrt (Γ / (2 * η))
      set g : ℝ → ℝ := fun τ => Real.exp (-Γ * τ / 2) * y τ
      have hg_cont : Continuous g :=
        (Real.continuous_exp.comp ((continuous_const.mul continuous_id).div_const 2)).mul hy
      have hxE_eq : ∀ u : ℝ,
          xE u = Real.exp (-Γ * (t1 - u) / 2) * x1 +
            c * (Real.exp (Γ * u / 2) * ∫ τ in u..t1, g τ) := by
        intro u
        dsimp only [xE, c, g]
        congr 2
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun τ _ => ?_
        rw [← mul_assoc, ← Real.exp_add]
        congr 2; ring
      have hd1 : HasDerivAt (fun u => Real.exp (-Γ * (t1 - u) / 2) * x1)
          ((Γ / 2) * (Real.exp (-Γ * (t1 - t) / 2) * x1)) t := by
        have hlin : HasDerivAt (fun u => -Γ * (t1 - u) / 2) (Γ / 2) t := by
          have := ((hasDerivAt_const t t1).sub (hasDerivAt_id t)).const_mul (-Γ) |>.div_const 2
          exact this.congr_deriv (by ring)
        exact (hlin.exp.mul_const x1).congr_deriv (by ring)
      have hd_exp : HasDerivAt (fun u => Real.exp (Γ * u / 2))
          ((Γ / 2) * Real.exp (Γ * t / 2)) t := by
        have hlin : HasDerivAt (fun u => Γ * u / 2) (Γ / 2) t := by
          exact (((hasDerivAt_id t).const_mul Γ).div_const 2).congr_deriv (by ring)
        exact hlin.exp.congr_deriv (by ring)
      have hd_int : HasDerivAt (fun u => ∫ τ in u..t1, g τ) (-g t) t :=
        intervalIntegral.integral_hasDerivAt_left
          (hg_cont.intervalIntegrable t t1)
          (hg_cont.stronglyMeasurableAtFilter _ _)
          hg_cont.continuousAt
      have hd2 : HasDerivAt (fun u => c * (Real.exp (Γ * u / 2) * ∫ τ in u..t1, g τ))
          ((Γ / 2) * (c * (Real.exp (Γ * t / 2) * ∫ τ in t..t1, g τ)) - c * y t) t := by
        refine ((hd_exp.mul hd_int).const_mul c).congr_deriv ?_
        dsimp only [g]
        have hexp_mul : Real.exp (Γ * t / 2) * Real.exp (-Γ * t / 2) = 1 := by
          rw [← Real.exp_add, show Γ * t / 2 + -Γ * t / 2 = 0 by ring, Real.exp_zero]
        calc c * ((Γ / 2) * Real.exp (Γ * t / 2) * (∫ τ in t..t1, Real.exp (-Γ * τ / 2) * y τ) +
              Real.exp (Γ * t / 2) * -(Real.exp (-Γ * t / 2) * y t))
            = (Γ / 2) * (c * (Real.exp (Γ * t / 2) * ∫ τ in t..t1, Real.exp (-Γ * τ / 2) * y τ)) -
              c * ((Real.exp (Γ * t / 2) * Real.exp (-Γ * t / 2)) * y t) := by ring
          _ = _ := by rw [hexp_mul, one_mul]
      have htot := hd1.add hd2
      have hfun_eq : xE = fun u => Real.exp (-Γ * (t1 - u) / 2) * x1 +
          c * (Real.exp (Γ * u / 2) * ∫ τ in u..t1, g τ) := funext hxE_eq
      rw [hfun_eq]
      refine htot.congr_deriv ?_
      dsimp only
      ring

/-- Helper algebraic limit: for `a > 0, b ≥ 0, c > 0`,
`((√(1 + c * t * (a * t + b)) ± 1) / (2 * c * t)) → √(a / (4 * c))` as `t → +∞`! -/
private theorem tendsto_sqrt_quad_ratio (a b c sgn : ℝ) (ha : 0 < a) (hc : 0 < c) :
    Tendsto (fun t : ℝ => (Real.sqrt (1 + c * t * (a * t + b)) + sgn) / (2 * c * t))
      atTop (𝓝 (Real.sqrt (a / (4 * c)))) := by
  have hcore : Tendsto (fun t : ℝ =>
      Real.sqrt (1 / (4 * c ^ 2 * t ^ 2) + a / (4 * c) + b / (4 * c * t)) + sgn / (2 * c * t))
      atTop (𝓝 (Real.sqrt (0 + a / (4 * c) + 0) + 0)) := by
    refine (Real.continuous_sqrt.continuousAt.tendsto.comp ?_).add ?_
    · refine ((tendsto_const_nhds.div_atTop ?_).add tendsto_const_nhds).add
        (tendsto_const_nhds.div_atTop ?_)
      · exact ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop (by positivity))
      · exact (tendsto_id.const_mul_atTop (by positivity))
    · exact tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by positivity))
  have hlim : Real.sqrt (0 + a / (4 * c) + 0) + 0 = Real.sqrt (a / (4 * c)) := by simp
  rw [hlim] at hcore
  refine hcore.congr' ?_
  filter_upwards [eventually_gt_atTop (max (0 : ℝ) (-b / a))] with t ht
  have ht0 : 0 < t := lt_of_le_of_lt (le_max_left _ _) ht
  have htab : 0 < a * t + b := by
    have h1 : -b / a < t := lt_of_le_of_lt (le_max_right _ _) ht
    have h2 : -b < a * t := by rwa [div_lt_iff₀ ha, mul_comm] at h1
    linarith
  have htne : t ≠ 0 := ne_of_gt ht0
  have hcne : c ≠ 0 := ne_of_gt hc
  have h2ct_pos : 0 < 2 * c * t := by positivity
  rw [add_div, ← Real.sqrt_sq (le_of_lt h2ct_pos), ← Real.sqrt_div (by positivity)]
  congr 2
  field_simp [htne, hcne]
  ring

/-- Sec. V.D (Eqs. (79)–(94)): Exact resonant optomechanical filtering & retrodiction theorem:
1. `V^ρ_∞ • 1` (Eq. (85)) and `V^E_∞ • 1` (Eq. (92)) solve the exact forward and backward
   algebraic Riccati equations, with `1 ≤ V^ρ_∞ < V^E_∞` (no sub-shot-noise resolution on resonance);
2. **Core target (`C01-2309.03507`, Eqs. (92)–(93))**: exact retrodiction excess
   `V^E_∞ - V^ρ_∞ = 1 / (2 η C) > 0`;
3. Exact degenerate conditional drift `M^∞_ρ = M^∞_E = λ_ρ • 1` with `λ_ρ < 0` (Eq. (86)), so
   repaired mode functions `f_ρ(t) = √(η Γ) V^ρ_∞ e^{λ_ρ t}` and `f_E(t) = √(η Γ) V^E_∞ e^{λ_ρ t}`
   decay exponentially to `0` as `t → +∞` (Eq. (87));
4. Exact asymptotic scaling limits (`Filter.Tendsto`):
   - At fixed `η > 0, C_q > 0` with `n̄(C) = C / C_q - 1` as `C → +∞`:
     `V^ρ_∞(C) → √((C_q + 1)/(η C_q))` (Eq. (90)),
     `V^E_∞(C) → √((C_q + 1)/(η C_q))` (Eq. (93)),
     and `λ_ρ(C) / (2 η C γ) → -√((C_q + 1)/(η C_q))` (Eq. (91));
   - As `η → 0⁺`: `V^ρ_∞(η) → 2 n̄ + 1 + 2 C` (p. 14) and `2 η C · V^E_∞(η) → 1` (p. 15). -/
public theorem resonant_optomech_exact_variances_and_excess_eq85_eq93
    (γ η C nbar : ℝ) (hγ : 0 < γ) (hη0 : 0 < η) (hη1 : η ≤ 1) (hC : 0 < C) (hn : 0 ≤ nbar) :
    let Γ := C * γ
    let Q : Matrix (Fin 2) (Fin 2) ℝ := (-(γ / 2)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let Δ : Matrix (Fin 2) (Fin 2) ℝ := (Γ + γ * (2 * nbar + 1) / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let A : Matrix (Fin 2) (Fin 2) ℝ := Real.sqrt (η * Γ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let B : Matrix (Fin 2) (Fin 2) ℝ := 0
    let Vρ := resonantFilteredVar η C nbar
    let VE := resonantRetrodictedVar η C nbar
    let lam := resonantDriftEigenvalue γ η C nbar
    -- 1. Exact Riccati solutions & Heisenberg/no-squeezing bounds
    (forwardRiccatiRHS Q symp2 Δ A B (Vρ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 0 ∧
     backwardRiccatiRHS Q symp2 Δ A B (VE • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 0 ∧
     1 ≤ Vρ ∧ Vρ < VE) ∧
    -- 2. Exact retrodiction excess 1 / (2 η C) (Eqs. (85), (92))
    (VE - Vρ = 1 / (2 * η * C) ∧ 0 < 1 / (2 * η * C)) ∧
    -- 3. Exact drift eigenvalues Eq. (86) & decaying mode functions Eq. (87)
    (forwardDrift Q symp2 A B (Vρ • 1) = lam • 1 ∧
     backwardDrift Q symp2 A B (VE • 1) = lam • 1 ∧
     lam < 0 ∧
     Tendsto (fun t => Real.sqrt (η * Γ) * Vρ * Real.exp (lam * t)) atTop (𝓝 0) ∧
     Tendsto (fun t => Real.sqrt (η * Γ) * VE * Real.exp (lam * t)) atTop (𝓝 0)) ∧
    -- 4. Asymptotic limits Eqs. (90)–(93) and η → 0⁺
    ((∀ Cq : ℝ, 0 < Cq →
      Tendsto (fun c => resonantFilteredVar η c (c / Cq - 1)) atTop (𝓝 (Real.sqrt ((Cq + 1) / (η * Cq)))) ∧
      Tendsto (fun c => resonantRetrodictedVar η c (c / Cq - 1)) atTop (𝓝 (Real.sqrt ((Cq + 1) / (η * Cq)))) ∧
      Tendsto (fun c => resonantDriftEigenvalue γ η c (c / Cq - 1) / (2 * η * c * γ)) atTop
        (𝓝 (-Real.sqrt ((Cq + 1) / (η * Cq))))) ∧
     Tendsto (fun e => resonantFilteredVar e C nbar) (𝓝[>] 0) (𝓝 (2 * nbar + 1 + 2 * C)) ∧
     Tendsto (fun e => 2 * e * C * resonantRetrodictedVar e C nbar) (𝓝[>] 0) (𝓝 1)) := by
  intro Γ Q Δ A B Vρ VE lam
  have hηne : η ≠ 0 := ne_of_gt hη0
  have hCne : C ≠ 0 := ne_of_gt hC
  have hγne : γ ≠ 0 := ne_of_gt hγ
  have hrad_pos : 0 < 1 + 8 * η * C * (2 * C + 2 * nbar + 1) := by positivity
  have hsq_rad : Real.sqrt (1 + 8 * η * C * (2 * C + 2 * nbar + 1)) ^ 2 =
      1 + 8 * η * C * (2 * C + 2 * nbar + 1) := Real.sq_sqrt (le_of_lt hrad_pos)
  have hsq_ηΓ : Real.sqrt (η * Γ) * Real.sqrt (η * Γ) = η * Γ := by
    rw [← sq]; exact Real.sq_sqrt (by positivity)
  have hexcess : VE - Vρ = 1 / (2 * η * C) := by
    dsimp only [VE, Vρ, resonantRetrodictedVar, resonantFilteredVar]
    field_simp [hηne, hCne]; ring
  have hVρ_ge1 : 1 ≤ Vρ := by
    dsimp only [Vρ, resonantFilteredVar]
    rw [le_div_iff₀ (by positivity : 0 < 4 * η * C)]
    have h1 : (1 + 4 * η * C) ^ 2 ≤ 1 + 8 * η * C * (2 * C + 2 * nbar + 1) := by
      have hnonneg : 0 ≤ 16 * η * C ^ 2 * (1 - η) + 16 * η * C * nbar := by
        have : 0 ≤ 1 - η := by linarith
        positivity
      linarith
    have h2 : 1 + 4 * η * C ≤ Real.sqrt (1 + 8 * η * C * (2 * C + 2 * nbar + 1)) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 + 4 * η * C)]
      exact Real.sqrt_le_sqrt h1
    linarith
  have hlam_neg : lam < 0 := by
    dsimp only [lam, resonantDriftEigenvalue]
    have hsq_pos : 0 < Real.sqrt (1 + 8 * η * C * (2 * C + 2 * nbar + 1)) := Real.sqrt_pos.mpr hrad_pos
    nlinarith
  have hscalar_fwd : -γ * Vρ + (2 * Γ + γ * (2 * nbar + 1)) - 2 * η * Γ * Vρ ^ 2 = 0 := by
    set R := Real.sqrt (1 + 8 * η * C * (2 * C + 2 * nbar + 1))
    change -γ * ((R - 1) / (4 * η * C)) + (2 * (C * γ) + γ * (2 * nbar + 1)) -
        2 * η * (C * γ) * ((R - 1) / (4 * η * C)) ^ 2 = 0
    field_simp [hηne, hCne]
    linear_combination (-2 * γ) * hsq_rad
  have hscalar_bwd : γ * VE + (2 * Γ + γ * (2 * nbar + 1)) - 2 * η * Γ * VE ^ 2 = 0 := by
    set R := Real.sqrt (1 + 8 * η * C * (2 * C + 2 * nbar + 1))
    change γ * ((R + 1) / (4 * η * C)) + (2 * (C * γ) + γ * (2 * nbar + 1)) -
        2 * η * (C * γ) * ((R + 1) / (4 * η * C)) ^ 2 = 0
    field_simp [hηne, hCne]
    linear_combination (-2 * γ) * hsq_rad
  refine ⟨⟨?_, ?_, hVρ_ge1, by linarith [show 0 < 1 / (2 * η * C) by positivity]⟩,
    ⟨hexcess, by positivity⟩, ⟨?_, ?_, hlam_neg, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      · simp only [Fin.zero_eta, Fin.mk_one, forwardRiccatiRHS, forwardDrift, diffusionMat,
          Q, symp2, Δ, A, B, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
          Matrix.transpose_apply, Matrix.one_apply, Matrix.zero_apply, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Fin.sum_univ_two, smul_eq_mul, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
        try ring
        try linear_combination (-2 * Vρ ^ 2) * hsq_ηΓ + hscalar_fwd
  · ext i j
    fin_cases i <;> fin_cases j <;>
      · simp only [Fin.zero_eta, Fin.mk_one, backwardRiccatiRHS, backwardDrift, diffusionMat,
          Q, symp2, Δ, A, B, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
          Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Matrix.zero_apply,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Fin.sum_univ_two, smul_eq_mul, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
        try ring
        try linear_combination (-2 * VE ^ 2) * hsq_ηΓ + hscalar_bwd
  · ext i j
    fin_cases i <;> fin_cases j
    · simp only [Fin.zero_eta, forwardDrift, Q, symp2, A, B, Matrix.add_apply, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
        Matrix.zero_apply, Fin.sum_univ_two, smul_eq_mul, Fin.isValue, ↓reduceIte, zero_ne_one,
        one_ne_zero]
      have hsq' : Real.sqrt (η * Γ) ^ 2 = η * (C * γ) := by rw [sq]; exact hsq_ηΓ
      have hmid : -(γ / 2) - 2 * Vρ * (η * (C * γ)) = lam := by
        dsimp only [Vρ, resonantFilteredVar, lam, resonantDriftEigenvalue]
        set R := Real.sqrt (1 + 8 * η * C * (2 * C + 2 * nbar + 1))
        field_simp [hηne, hCne]; ring
      linear_combination (-2 * Vρ) * hsq' + hmid
    · simp [forwardDrift, Q, symp2, A, B]
    · simp [forwardDrift, Q, symp2, A, B]
    · simp only [Fin.mk_one, forwardDrift, Q, symp2, A, B, Matrix.add_apply, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
        Matrix.zero_apply, Fin.sum_univ_two, smul_eq_mul, Fin.isValue, ↓reduceIte, zero_ne_one,
        one_ne_zero]
      have hsq' : Real.sqrt (η * Γ) ^ 2 = η * (C * γ) := by rw [sq]; exact hsq_ηΓ
      have hmid : -(γ / 2) - 2 * Vρ * (η * (C * γ)) = lam := by
        dsimp only [Vρ, resonantFilteredVar, lam, resonantDriftEigenvalue]
        set R := Real.sqrt (1 + 8 * η * C * (2 * C + 2 * nbar + 1))
        field_simp [hηne, hCne]; ring
      linear_combination (-2 * Vρ) * hsq' + hmid
  · ext i j
    fin_cases i <;> fin_cases j <;>
      · simp only [Fin.zero_eta, Fin.mk_one, backwardDrift, Q, symp2, A, B,
          Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.mul_apply,
          Matrix.transpose_apply, Matrix.one_apply, Matrix.zero_apply, Fin.sum_univ_two,
          smul_eq_mul, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
        try ring
        try
          ring_nf
          rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ η * (C * γ))]
          dsimp only [VE, resonantRetrodictedVar, lam, resonantDriftEigenvalue]
          set R := Real.sqrt (1 + 8 * η * C * (2 * C + 2 * nbar + 1))
          field_simp [hηne, hCne]; ring
  · have hexp : Tendsto (fun t => Real.exp (lam * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hlam_neg)
    simpa using hexp.const_mul (Real.sqrt (η * Γ) * Vρ)
  · have hexp : Tendsto (fun t => Real.exp (lam * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hlam_neg)
    simpa using hexp.const_mul (Real.sqrt (η * Γ) * VE)
  · intro Cq hCq
    have ha : 0 < 8 * (1 + 1 / Cq) := by positivity
    have hlim_eq : Real.sqrt (8 * (1 + 1 / Cq) / (4 * (2 * η))) = Real.sqrt ((Cq + 1) / (η * Cq)) := by
      congr 1; field_simp [ne_of_gt hCq, hηne]; ring
    have hVρ_lim : Tendsto (fun c => resonantFilteredVar η c (c / Cq - 1)) atTop
        (𝓝 (Real.sqrt ((Cq + 1) / (η * Cq)))) := by
      have h := tendsto_sqrt_quad_ratio (8 * (1 + 1 / Cq)) (-4) (2 * η) (-1) ha (by positivity)
      rw [hlim_eq] at h
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with c _
      unfold resonantFilteredVar
      have harg : 1 + 2 * η * c * (8 * (1 + 1 / Cq) * c + -4) =
          1 + 8 * η * c * (2 * c + 2 * (c / Cq - 1) + 1) := by field_simp [ne_of_gt hCq]; ring
      rw [harg]; ring
    have hVE_lim : Tendsto (fun c => resonantRetrodictedVar η c (c / Cq - 1)) atTop
        (𝓝 (Real.sqrt ((Cq + 1) / (η * Cq)))) := by
      have h := tendsto_sqrt_quad_ratio (8 * (1 + 1 / Cq)) (-4) (2 * η) 1 ha (by positivity)
      rw [hlim_eq] at h
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with c _
      unfold resonantRetrodictedVar
      have harg : 1 + 2 * η * c * (8 * (1 + 1 / Cq) * c + -4) =
          1 + 8 * η * c * (2 * c + 2 * (c / Cq - 1) + 1) := by field_simp [ne_of_gt hCq]; ring
      rw [harg]; ring
    have hlam_lim : Tendsto (fun c => resonantDriftEigenvalue γ η c (c / Cq - 1) / (2 * η * c * γ))
        atTop (𝓝 (-Real.sqrt ((Cq + 1) / (η * Cq)))) := by
      have h := (tendsto_sqrt_quad_ratio (8 * (1 + 1 / Cq)) (-4) (2 * η) 0 ha (by positivity)).neg
      rw [hlim_eq] at h
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
      unfold resonantDriftEigenvalue
      have harg : 1 + 2 * η * c * (8 * (1 + 1 / Cq) * c + -4) =
          1 + 8 * η * c * (2 * c + 2 * (c / Cq - 1) + 1) := by field_simp [ne_of_gt hCq]; ring
      rw [harg]; field_simp [hγne, hηne, ne_of_gt hc]; ring
    exact ⟨hVρ_lim, hVE_lim, hlam_lim⟩
  · -- η → 0⁺: rationalize (√(1 + 8ηC(2C+2n+1)) - 1)/(4ηC) = 2(2C+2n+1)/(√(1+...) + 1) → 2n+1+2C
    have hcont : ContinuousAt (fun e : ℝ =>
        2 * (2 * C + 2 * nbar + 1) / (Real.sqrt (1 + 8 * e * C * (2 * C + 2 * nbar + 1)) + 1)) 0 := by
      refine ContinuousAt.div continuousAt_const ?_ (by norm_num)
      refine (Real.continuous_sqrt.continuousAt.comp ?_).add continuousAt_const
      exact continuousAt_const.add (((continuousAt_const.mul continuousAt_id).mul continuousAt_const).mul continuousAt_const)
    have hval : 2 * (2 * C + 2 * nbar + 1) / (Real.sqrt (1 + 8 * 0 * C * (2 * C + 2 * nbar + 1)) + 1) =
        2 * nbar + 1 + 2 * C := by norm_num; ring
    have ht := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rw [hval] at ht
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with e he
    have he0 : 0 < e := he
    have hrad0 : 0 ≤ 1 + 8 * e * C * (2 * C + 2 * nbar + 1) := by positivity
    have hden_ne : Real.sqrt (1 + 8 * e * C * (2 * C + 2 * nbar + 1)) + 1 ≠ 0 := by positivity
    unfold resonantFilteredVar
    rw [div_eq_div_iff hden_ne (by positivity : 4 * e * C ≠ 0)]
    have hsq := Real.sq_sqrt hrad0
    linear_combination (-1) * hsq
  · -- η → 0⁺: 2 η C * V^E_∞ = (√(1 + 8ηC(2C+2n+1)) + 1) / 2 → 1
    have hcont : ContinuousAt (fun e : ℝ =>
        (Real.sqrt (1 + 8 * e * C * (2 * C + 2 * nbar + 1)) + 1) / 2) 0 := by
      refine ContinuousAt.div ?_ continuousAt_const (by norm_num)
      refine (Real.continuous_sqrt.continuousAt.comp ?_).add continuousAt_const
      exact continuousAt_const.add (((continuousAt_const.mul continuousAt_id).mul continuousAt_const).mul continuousAt_const)
    have hval : (Real.sqrt (1 + 8 * 0 * C * (2 * C + 2 * nbar + 1)) + 1) / 2 = 1 := by norm_num
    have ht := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rw [hval] at ht
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with e he
    have hene : e ≠ 0 := ne_of_gt he
    unfold resonantRetrodictedVar
    field_simp [hene, hCne]; ring

/-! ### Section 3: Resonant Drive with Red & Blue Sideband Detection (`c003`) -/

/-- Exact Lindblad quadrature identity `D[a] ρ + D[a†] ρ = D[x] ρ + D[p] ρ` for
`x = (a + a†)/√2`, `p = -i (a - a†)/√2` (used in Eqs. (84), (98), (110)) and completely-positive
information bound `∑ C_k† C_k ≤ ∑ L_j† L_j` for the repaired `1/√2`-normalized sideband channels. -/
public theorem sideband_lindblad_identity_and_cp_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a ρ : Matrix ι ι ℂ) (Γ η : ℝ) (hΓ : 0 ≤ Γ) (hη1 : η ≤ 1) :
    let invSq2 : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
    let x := invSq2 • (a + aᴴ)
    let p := (-Complex.I * invSq2) • (a - aᴴ)
    -- 1. Exact Lindblad identity D[a] + D[a†] = D[x] + D[p]
    lindbladD a ρ + lindbladD aᴴ ρ = lindbladD x ρ + lindbladD p ρ ∧
    -- 2. Repaired 1/√2-normalized red-sideband measurement channels obey ∑ C_k† C_k = (η Γ)(a† a + a a†)
    (let c1 : ℂ := ((Real.sqrt (η * Γ / 2) : ℝ) : ℂ)
     let c2 : ℂ := ((Real.sqrt (η * Γ) : ℝ) : ℂ)
     let C1 := c1 • a
     let C2 := (-Complex.I * c1) • a
     let C3 := c2 • aᴴ
     0 ≤ η →
     C1ᴴ * C1 + C2ᴴ * C2 + C3ᴴ * C3 = ((η * Γ : ℝ) : ℂ) • (aᴴ * a + a * aᴴ) ∧
     ((Γ : ℂ) • (aᴴ * a + a * aᴴ)) - (C1ᴴ * C1 + C2ᴴ * C2 + C3ᴴ * C3) =
       (((1 - η) * Γ : ℝ) : ℂ) • (aᴴ * a + a * aᴴ) ∧
     0 ≤ (1 - η) * Γ) := by
  intro invSq2 x p
  have hsq2 : (invSq2 : ℂ) * invSq2 = (1 / 2 : ℂ) := by
    dsimp only [invSq2]
    rw [← Complex.ofReal_mul]
    have hR : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (1 / 2 : ℝ) := by
      rw [← sq, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hR]; push_cast; rfl
  have hxH : xᴴ = x := by
    dsimp only [x, invSq2]
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose,
      Complex.star_def, Complex.conj_ofReal, add_comm]
  have hpH : pᴴ = p := by
    dsimp only [p, invSq2]
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose]
    have hstar : star (-Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ)) =
        Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
      rw [star_mul', Complex.star_def, Complex.conj_ofReal, map_neg, Complex.conj_I]; ring
    rw [hstar]
    ext i j; simp [Matrix.smul_apply, Matrix.sub_apply]; ring
  constructor
  · unfold lindbladD
    rw [hxH, hpH, Matrix.conjTranspose_conjTranspose]
    have hmid : x * ρ * x + p * ρ * p = a * ρ * aᴴ + aᴴ * ρ * a := by
      dsimp only [x, p]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_sub, smul_smul,
        Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub]
      have hIp : (-Complex.I * invSq2) * (-Complex.I * invSq2) = -(1 / 2 : ℂ) := by
        calc (-Complex.I * invSq2) * (-Complex.I * invSq2)
            = (Complex.I * Complex.I) * (invSq2 * invSq2) := by ring
          _ = -(1 / 2 : ℂ) := by rw [Complex.I_mul_I, hsq2]; ring
      rw [hsq2, hIp]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have hsq : x * x + p * p = aᴴ * a + a * aᴴ := by
      dsimp only [x, p]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_sub, smul_smul,
        Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub]
      have hIp : (-Complex.I * invSq2) * (-Complex.I * invSq2) = -(1 / 2 : ℂ) := by
        calc (-Complex.I * invSq2) * (-Complex.I * invSq2)
            = (Complex.I * Complex.I) * (invSq2 * invSq2) := by ring
          _ = -(1 / 2 : ℂ) := by rw [Complex.I_mul_I, hsq2]; ring
      rw [hsq2, hIp]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have hL : (x * x * ρ + ρ * (x * x)) + (p * p * ρ + ρ * (p * p)) =
        (aᴴ * a * ρ + ρ * (aᴴ * a)) + (a * aᴴ * ρ + ρ * (a * aᴴ)) := by
      calc (x * x * ρ + ρ * (x * x)) + (p * p * ρ + ρ * (p * p))
          = (x * x + p * p) * ρ + ρ * (x * x + p * p) := by
              rw [Matrix.add_mul, Matrix.mul_add]; abel
        _ = (aᴴ * a + a * aᴴ) * ρ + ρ * (aᴴ * a + a * aᴴ) := by rw [hsq]
        _ = _ := by rw [Matrix.add_mul, Matrix.mul_add]; abel
    have hassoc : ∀ A B C : Matrix ι ι ℂ, A * B * C = (A * B) * C := fun _ _ _ => rfl
    calc a * ρ * aᴴ - (1 / 2 : ℂ) • (aᴴ * a * ρ + ρ * aᴴ * a) +
          (aᴴ * ρ * a - (1 / 2 : ℂ) • (a * aᴴ * ρ + ρ * a * aᴴ))
        = (a * ρ * aᴴ + aᴴ * ρ * a) -
            (1 / 2 : ℂ) • ((aᴴ * a * ρ + ρ * (aᴴ * a)) + (a * aᴴ * ρ + ρ * (a * aᴴ))) := by
              simp only [Matrix.mul_assoc, smul_add]; abel
      _ = (x * ρ * x + p * ρ * p) -
            (1 / 2 : ℂ) • ((x * x * ρ + ρ * (x * x)) + (p * p * ρ + ρ * (p * p))) := by
              rw [hmid, hL]
      _ = _ := by simp only [Matrix.mul_assoc, smul_add]; abel
  · intro c1 c2 C1 C2 C3 hη0
    have hc1 : c1 * c1 = ((η * Γ / 2 : ℝ) : ℂ) := by
      dsimp only [c1]; exact_mod_cast (by rw [← sq]; exact Real.sq_sqrt (by positivity))
    have hc2 : c2 * c2 = ((η * Γ : ℝ) : ℂ) := by
      dsimp only [c2]; exact_mod_cast (by rw [← sq]; exact Real.sq_sqrt (by positivity))
    have hsum : C1ᴴ * C1 + C2ᴴ * C2 + C3ᴴ * C3 = ((η * Γ : ℝ) : ℂ) • (aᴴ * a + a * aᴴ) := by
      dsimp only [C1, C2, C3]
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_conjTranspose]
      have hs1 : star c1 = c1 := by dsimp only [c1]; rw [Complex.star_def, Complex.conj_ofReal]
      have hs2 : star (-Complex.I * c1) = Complex.I * c1 := by
        dsimp only [c1]; rw [star_mul', Complex.star_def, Complex.conj_ofReal, map_neg, Complex.conj_I]; ring
      have hs3 : star c2 = c2 := by dsimp only [c2]; rw [Complex.star_def, Complex.conj_ofReal]
      rw [hs1, hs2, hs3]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have hI1 : -Complex.I * c1 * (Complex.I * c1) = c1 * c1 := by
        calc -Complex.I * c1 * (Complex.I * c1) = -(Complex.I * Complex.I) * (c1 * c1) := by ring
          _ = c1 * c1 := by rw [Complex.I_mul_I]; ring
      rw [hI1, hc1, hc2]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast; ring
    refine ⟨hsum, ?_, mul_nonneg (sub_nonneg.mpr hη1) hΓ⟩
    rw [hsum]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast; ring

/-- General off-resonant (red/blue sideband) `Q, Δ, A, B` matrices with repaired `1/√2` factor
on the two oscillating homodyne channels (Secs. V.E–V.F). -/
public def sidebandQ (γ Cm Cp : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (-((Cm - Cp + 1) * γ / 2)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)

/-- General off-resonant unconditional diffusion input `Δ` (Secs. V.E–V.F). -/
public def sidebandDelta (γ Cm Cp nbar : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ((Cm + Cp + 2 * nbar + 1) * γ / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)

/-- Repaired red-sideband (`Δ_lo = -Ω_eff`) homodyne measurement matrix `A` (repaired Eq. (98)). -/
public def redSidebandA (γ η Cm Cp : ℝ) : Matrix (Fin 3) (Fin 2) ℝ :=
  !![Real.sqrt (η * Cm * γ / 4), 0;
     0, Real.sqrt (η * Cm * γ / 4);
     Real.sqrt (η * Cp * γ / 2), 0]

/-- Repaired red-sideband (`Δ_lo = -Ω_eff`) homodyne measurement matrix `B` (repaired Eq. (98)). -/
public def redSidebandB (γ η Cm Cp : ℝ) : Matrix (Fin 3) (Fin 2) ℝ :=
  !![0, Real.sqrt (η * Cm * γ / 4);
     -Real.sqrt (η * Cm * γ / 4), 0;
     0, -Real.sqrt (η * Cp * γ / 2)]

/-- Repaired blue-sideband (`Δ_lo = +Ω_eff`) homodyne measurement matrix `A` (repaired Eq. (110)). -/
public def blueSidebandA (γ η Cm Cp : ℝ) : Matrix (Fin 3) (Fin 2) ℝ :=
  !![Real.sqrt (η * Cp * γ / 4), 0;
     0, Real.sqrt (η * Cp * γ / 4);
     Real.sqrt (η * Cm * γ / 2), 0]

/-- Repaired blue-sideband (`Δ_lo = +Ω_eff`) homodyne measurement matrix `B` (repaired Eq. (110)). -/
public def blueSidebandB (γ η Cm Cp : ℝ) : Matrix (Fin 3) (Fin 2) ℝ :=
  !![0, -Real.sqrt (η * Cp * γ / 4);
     Real.sqrt (η * Cp * γ / 4), 0;
     0, Real.sqrt (η * Cm * γ / 2)]

/-- Red-sideband filtered `x`-variance `V^ρ_{xx}` (Eq. (99), p. 15). -/
public def redFilteredVxx (η C nbar : ℝ) : ℝ :=
  (Real.sqrt (1 + 4 * η * C * ((3 - 2 * η) * C + 3 * nbar + 2)) - 1) / (3 * η * C) - 1 / 3

/-- Red-sideband filtered `p`-variance `V^ρ_{pp}` (Eq. (100), p. 15). -/
public def redFilteredVpp (η C nbar : ℝ) : ℝ :=
  (Real.sqrt (1 + 4 * η * C * (C + nbar)) - 1) / (η * C) + 1

/-- Red-sideband retrodicted `x`-variance `V^E_{xx}` (Eq. (103), p. 16). -/
public def redRetroVxx (η C nbar : ℝ) : ℝ :=
  (Real.sqrt (1 + 4 * η * C * ((3 - 2 * η) * C + 3 * nbar + 2)) + 1) / (3 * η * C) + 1 / 3

/-- Red-sideband retrodicted `p`-variance `V^E_{pp}` (Eq. (104), p. 16). -/
public def redRetroVpp (η C nbar : ℝ) : ℝ :=
  (Real.sqrt (1 + 4 * η * C * (C + nbar)) + 1) / (η * C) - 1

/-- Blue-sideband filtered `x`-variance `V^ρ_{xx}` (Eq. (111), p. 16). -/
public def blueFilteredVxx (η C nbar : ℝ) : ℝ :=
  (Real.sqrt (1 + 4 * η * C * ((3 - 2 * η) * C + 3 * nbar + 1)) - 1) / (3 * η * C) + 1 / 3

/-- Blue-sideband filtered `p`-variance `V^ρ_{pp}` (Eq. (112), p. 16). -/
public def blueFilteredVpp (η C nbar : ℝ) : ℝ :=
  (Real.sqrt (1 + 4 * η * C * (C + nbar + 1)) - 1) / (η * C) - 1

/-- Blue-sideband retrodicted `x`-variance `V^E_{xx}` (Eq. (116), p. 17). -/
public def blueRetroVxx (η C nbar : ℝ) : ℝ :=
  (Real.sqrt (1 + 4 * η * C * ((3 - 2 * η) * C + 3 * nbar + 1)) + 1) / (3 * η * C) - 1 / 3

/-- Blue-sideband retrodicted `p`-variance `V^E_{pp}` (Eq. (117), p. 17). -/
public def blueRetroVpp (η C nbar : ℝ) : ℝ :=
  (Real.sqrt (1 + 4 * η * C * (C + nbar + 1)) + 1) / (η * C) + 1

/-- Exact matrix Riccati polynomials for diagonal `V = diag(Vxx, Vpp)` on the red sideband
(for arbitrary `C_-, C_+`, unifying Sec. V.E.1 and Sec. V.F). -/
private theorem redSideband_riccati_diag (γ η Cm Cp nbar Vxx Vpp : ℝ)
    (hγ : 0 ≤ γ) (hη : 0 ≤ η) (hCm : 0 ≤ Cm) (hCp : 0 ≤ Cp) :
    let Q := sidebandQ γ Cm Cp
    let Δ := sidebandDelta γ Cm Cp nbar
    let A := redSidebandA γ η Cm Cp
    let B := redSidebandB γ η Cm Cp
    let V : Matrix (Fin 2) (Fin 2) ℝ := !![Vxx, 0; 0, Vpp]
    let RF := forwardRiccatiRHS Q symp2 Δ A B V
    let RB := backwardRiccatiRHS Q symp2 Δ A B V
    (RF 0 1 = 0 ∧ RF 1 0 = 0 ∧ RB 0 1 = 0 ∧ RB 1 0 = 0) ∧
    RF 0 0 = γ * ((-1 - (1 - η) * Cm + (1 - 2 * η) * Cp) * Vxx +
      (Cm + Cp + 2 * nbar + 1 - η * Cm / 2 - η * Cp) - η * (Cm + 2 * Cp) / 2 * Vxx ^ 2) ∧
    RF 1 1 = γ * ((-1 - (1 - η) * Cm + Cp) * Vpp +
      (Cm + Cp + 2 * nbar + 1 - η * Cm / 2) - η * Cm / 2 * Vpp ^ 2) ∧
    RB 0 0 = γ * ((1 + (1 - η) * Cm - (1 - 2 * η) * Cp) * Vxx +
      (Cm + Cp + 2 * nbar + 1 - η * Cm / 2 - η * Cp) - η * (Cm + 2 * Cp) / 2 * Vxx ^ 2) ∧
    RB 1 1 = γ * ((1 + (1 - η) * Cm - Cp) * Vpp +
      (Cm + Cp + 2 * nbar + 1 - η * Cm / 2) - η * Cm / 2 * Vpp ^ 2) := by
  intro Q Δ A B V RF RB
  have hsm : Real.sqrt (η * Cm * γ / 4) * Real.sqrt (η * Cm * γ / 4) = η * Cm * γ / 4 := by
    rw [← sq]; exact Real.sq_sqrt (by positivity)
  have hsp : Real.sqrt (η * Cp * γ / 2) * Real.sqrt (η * Cp * γ / 2) = η * Cp * γ / 2 := by
    rw [← sq]; exact Real.sq_sqrt (by positivity)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · simp only [RF, forwardRiccatiRHS, forwardDrift, diffusionMat, Q, symp2, Δ, A, B, V,
      sidebandQ, sidebandDelta, redSidebandA, redSidebandB, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_fin_one, Fin.sum_univ_two,
      Fin.sum_univ_three, smul_eq_mul, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
    ring
  · simp only [RF, forwardRiccatiRHS, forwardDrift, diffusionMat, Q, symp2, Δ, A, B, V,
      sidebandQ, sidebandDelta, redSidebandA, redSidebandB, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_fin_one, Fin.sum_univ_two,
      Fin.sum_univ_three, smul_eq_mul, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
    ring
  · simp only [RB, backwardRiccatiRHS, backwardDrift, diffusionMat, Q, symp2, Δ, A, B, V,
      sidebandQ, sidebandDelta, redSidebandA, redSidebandB, Matrix.add_apply, Matrix.sub_apply,
      Matrix.neg_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_fin_one,
      Fin.sum_univ_two, Fin.sum_univ_three, smul_eq_mul, Fin.isValue, ↓reduceIte, zero_ne_one,
      one_ne_zero]
    ring
  · simp only [RB, backwardRiccatiRHS, backwardDrift, diffusionMat, Q, symp2, Δ, A, B, V,
      sidebandQ, sidebandDelta, redSidebandA, redSidebandB, Matrix.add_apply, Matrix.sub_apply,
      Matrix.neg_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_fin_one,
      Fin.sum_univ_two, Fin.sum_univ_three, smul_eq_mul, Fin.isValue, ↓reduceIte, zero_ne_one,
      one_ne_zero]
    ring
  · simp only [RF, forwardRiccatiRHS, forwardDrift, diffusionMat, Q, symp2, Δ, A, B, V,
      sidebandQ, sidebandDelta, redSidebandA, redSidebandB, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_fin_one, Fin.sum_univ_two,
      Fin.sum_univ_three, smul_eq_mul, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
    linear_combination (4 * Vxx - 2 - 2 * Vxx ^ 2) * hsm + (-4 * Vxx - 2 - 2 * Vxx ^ 2) * hsp
  · simp only [RF, forwardRiccatiRHS, forwardDrift, diffusionMat, Q, symp2, Δ, A, B, V,
      sidebandQ, sidebandDelta, redSidebandA, redSidebandB, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_fin_one, Fin.sum_univ_two,
      Fin.sum_univ_three, smul_eq_mul, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
    linear_combination (4 * Vpp - 2 - 2 * Vpp ^ 2) * hsm
  · simp only [RB, backwardRiccatiRHS, backwardDrift, diffusionMat, Q, symp2, Δ, A, B, V,
      sidebandQ, sidebandDelta, redSidebandA, redSidebandB, Matrix.add_apply, Matrix.sub_apply,
      Matrix.neg_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_fin_one,
      Fin.sum_univ_two, Fin.sum_univ_three, smul_eq_mul, Fin.isValue, ↓reduceIte, zero_ne_one,
      one_ne_zero]
    linear_combination (-4 * Vxx - 2 - 2 * Vxx ^ 2) * hsm + (4 * Vxx - 2 - 2 * Vxx ^ 2) * hsp
  · simp only [RB, backwardRiccatiRHS, backwardDrift, diffusionMat, Q, symp2, Δ, A, B, V,
      sidebandQ, sidebandDelta, redSidebandA, redSidebandB, Matrix.add_apply, Matrix.sub_apply,
      Matrix.neg_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_fin_one,
      Fin.sum_univ_two, Fin.sum_univ_three, smul_eq_mul, Fin.isValue, ↓reduceIte, zero_ne_one,
      one_ne_zero]
    linear_combination (-4 * Vpp - 2 - 2 * Vpp ^ 2) * hsm

/-- Exact matrix Riccati polynomials for diagonal `V = diag(Vxx, Vpp)` on the blue sideband
(for arbitrary `C_-, C_+`, unifying Sec. V.E.2 and Sec. V.F). -/
private theorem blueSideband_riccati_diag (γ η Cm Cp nbar Vxx Vpp : ℝ)
    (hγ : 0 ≤ γ) (hη : 0 ≤ η) (hCm : 0 ≤ Cm) (hCp : 0 ≤ Cp) :
    let Q := sidebandQ γ Cm Cp
    let Δ := sidebandDelta γ Cm Cp nbar
    let A := blueSidebandA γ η Cm Cp
    let B := blueSidebandB γ η Cm Cp
    let V : Matrix (Fin 2) (Fin 2) ℝ := !![Vxx, 0; 0, Vpp]
    let RF := forwardRiccatiRHS Q symp2 Δ A B V
    let RB := backwardRiccatiRHS Q symp2 Δ A B V
    (RF 0 1 = 0 ∧ RF 1 0 = 0 ∧ RB 0 1 = 0 ∧ RB 1 0 = 0) ∧
    RF 0 0 = γ * ((-1 - (1 - 2 * η) * Cm + (1 - η) * Cp) * Vxx +
      (Cm + Cp + 2 * nbar + 1 - η * Cm - η * Cp / 2) - η * (2 * Cm + Cp) / 2 * Vxx ^ 2) ∧
    RF 1 1 = γ * ((-1 - Cm + (1 - η) * Cp) * Vpp +
      (Cm + Cp + 2 * nbar + 1 - η * Cp / 2) - η * Cp / 2 * Vpp ^ 2) ∧
    RB 0 0 = γ * ((1 + (1 - 2 * η) * Cm - (1 - η) * Cp) * Vxx +
      (Cm + Cp + 2 * nbar + 1 - η * Cm - η * Cp / 2) - η * (2 * Cm + Cp) / 2 * Vxx ^ 2) ∧
    RB 1 1 = γ * ((1 + Cm - (1 - η) * Cp) * Vpp +
      (Cm + Cp + 2 * nbar + 1 - η * Cp / 2) - η * Cp / 2 * Vpp ^ 2) := by
  intro Q Δ A B V RF RB
  have hsp : Real.sqrt (η * Cp * γ / 4) * Real.sqrt (η * Cp * γ / 4) = η * Cp * γ / 4 := by
    rw [← sq]; exact Real.sq_sqrt (by positivity)
  have hsm : Real.sqrt (η * Cm * γ / 2) * Real.sqrt (η * Cm * γ / 2) = η * Cm * γ / 2 := by
    rw [← sq]; exact Real.sq_sqrt (by positivity)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · simp only [RF, forwardRiccatiRHS, forwardDrift, diffusionMat, Q, symp2, Δ, A, B, V,
      sidebandQ, sidebandDelta, blueSidebandA, blueSidebandB, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_fin_one, Fin.sum_univ_two,
      Fin.sum_univ_three, smul_eq_mul, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
    ring
  · simp only [RF, forwardRiccatiRHS, forwardDrift, diffusionMat, Q, symp2, Δ, A, B, V,
      sidebandQ, sidebandDelta, blueSidebandA, blueSidebandB, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_fin_one, Fin.sum_univ_two,
      Fin.sum_univ_three, smul_eq_mul, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
    ring
  · simp only [RB, backwardRiccatiRHS, backwardDrift, diffusionMat, Q, symp2, Δ, A, B, V,
      sidebandQ, sidebandDelta, blueSidebandA, blueSidebandB, Matrix.add_apply, Matrix.sub_apply,
      Matrix.neg_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_fin_one,
      Fin.sum_univ_two, Fin.sum_univ_three, smul_eq_mul, Fin.isValue, ↓reduceIte, zero_ne_one,
      one_ne_zero]
    ring
  · simp only [RB, backwardRiccatiRHS, backwardDrift, diffusionMat, Q, symp2, Δ, A, B, V,
      sidebandQ, sidebandDelta, blueSidebandA, blueSidebandB, Matrix.add_apply, Matrix.sub_apply,
      Matrix.neg_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_fin_one,
      Fin.sum_univ_two, Fin.sum_univ_three, smul_eq_mul, Fin.isValue, ↓reduceIte, zero_ne_one,
      one_ne_zero]
    ring
  · simp only [RF, forwardRiccatiRHS, forwardDrift, diffusionMat, Q, symp2, Δ, A, B, V,
      sidebandQ, sidebandDelta, blueSidebandA, blueSidebandB, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_fin_one, Fin.sum_univ_two,
      Fin.sum_univ_three, smul_eq_mul, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
    linear_combination (-4 * Vxx - 2 - 2 * Vxx ^ 2) * hsp + (4 * Vxx - 2 - 2 * Vxx ^ 2) * hsm
  · simp only [RF, forwardRiccatiRHS, forwardDrift, diffusionMat, Q, symp2, Δ, A, B, V,
      sidebandQ, sidebandDelta, blueSidebandA, blueSidebandB, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_fin_one, Fin.sum_univ_two,
      Fin.sum_univ_three, smul_eq_mul, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
    linear_combination (-4 * Vpp - 2 - 2 * Vpp ^ 2) * hsp
  · simp only [RB, backwardRiccatiRHS, backwardDrift, diffusionMat, Q, symp2, Δ, A, B, V,
      sidebandQ, sidebandDelta, blueSidebandA, blueSidebandB, Matrix.add_apply, Matrix.sub_apply,
      Matrix.neg_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_fin_one,
      Fin.sum_univ_two, Fin.sum_univ_three, smul_eq_mul, Fin.isValue, ↓reduceIte, zero_ne_one,
      one_ne_zero]
    linear_combination (4 * Vxx - 2 - 2 * Vxx ^ 2) * hsp + (-4 * Vxx - 2 - 2 * Vxx ^ 2) * hsm
  · simp only [RB, backwardRiccatiRHS, backwardDrift, diffusionMat, Q, symp2, Δ, A, B, V,
      sidebandQ, sidebandDelta, blueSidebandA, blueSidebandB, Matrix.add_apply, Matrix.sub_apply,
      Matrix.neg_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_fin_one,
      Fin.sum_univ_two, Fin.sum_univ_three, smul_eq_mul, Fin.isValue, ↓reduceIte, zero_ne_one,
      one_ne_zero]
    linear_combination (4 * Vpp - 2 - 2 * Vpp ^ 2) * hsp

/-- Sec. V.E.1 (Eqs. (99)–(109)): Exact resonant-drive red-sideband filtering & retrodiction:
1. `diag(V^ρ_{xx}, V^ρ_{pp})` (Eqs. (99)–(100)) and `diag(V^E_{xx}, V^E_{pp})` (Eqs. (103)–(104))
   solve the exact forward and backward Riccati equations;
2. Exact sub-shot-noise threshold `V^ρ_{xx} < 1 ↔ η > (C + n̄) / (2 C)` (Eq. (109));
3. Exact large-`C` (`C_q` fixed) asymptotic limits Eqs. (101)–(102), (105)–(106), and ideal
   `η = 1, C_q → ∞` limits `(V^ρ_{xx}, V^ρ_{pp}) → (1/3, 3)` (Eq. (108)) and
   `(V^E_{xx}, V^E_{pp}) → (1, 1)` (Eq. (107)). -/
public theorem red_sideband_exact_variances_and_limits_eq99_eq109
    (γ η C nbar : ℝ) (hγ : 0 < γ) (hη0 : 0 < η) (hη1 : η ≤ 1) (hC : 0 < C) (hn : 0 ≤ nbar) :
    let Q := sidebandQ γ C C
    let Δ := sidebandDelta γ C C nbar
    let A := redSidebandA γ η C C
    let B := redSidebandB γ η C C
    -- 1. Exact Riccati solutions Eqs. (99)–(100), (103)–(104)
    (forwardRiccatiRHS Q symp2 Δ A B !![redFilteredVxx η C nbar, 0; 0, redFilteredVpp η C nbar] = 0 ∧
     backwardRiccatiRHS Q symp2 Δ A B !![redRetroVxx η C nbar, 0; 0, redRetroVpp η C nbar] = 0) ∧
    -- 2. Exact sub-shot-noise iff threshold Eq. (109)
    (redFilteredVxx η C nbar < 1 ↔ (C + nbar) / (2 * C) < η) ∧
    -- 3. Large-C (fixed C_q) limits Eqs. (101)–(102), (105)–(106) and ideal η=1, C_q→∞ limits Eqs. (107)–(108)
    (∀ Cq : ℝ, 0 < Cq →
      Tendsto (fun c => redFilteredVxx η c (c / Cq - 1)) atTop
        (𝓝 ((2 / 3) * Real.sqrt (((3 - 2 * η) * Cq + 3) / (η * Cq)) - 1 / 3)) ∧
      Tendsto (fun c => redFilteredVpp η c (c / Cq - 1)) atTop
        (𝓝 (2 * Real.sqrt ((Cq + 1) / (η * Cq)) + 1)) ∧
      Tendsto (fun c => redRetroVxx η c (c / Cq - 1)) atTop
        (𝓝 ((2 / 3) * Real.sqrt (((3 - 2 * η) * Cq + 3) / (η * Cq)) + 1 / 3)) ∧
      Tendsto (fun c => redRetroVpp η c (c / Cq - 1)) atTop
        (𝓝 (2 * Real.sqrt ((Cq + 1) / (η * Cq)) - 1))) ∧
    (Tendsto (fun Cq : ℝ => (2 / 3) * Real.sqrt (((3 - 2 * 1) * Cq + 3) / (1 * Cq)) - 1 / 3) atTop (𝓝 (1 / 3)) ∧
     Tendsto (fun Cq : ℝ => 2 * Real.sqrt ((Cq + 1) / (1 * Cq)) + 1) atTop (𝓝 3) ∧
     Tendsto (fun Cq : ℝ => (2 / 3) * Real.sqrt (((3 - 2 * 1) * Cq + 3) / (1 * Cq)) + 1 / 3) atTop (𝓝 1) ∧
     Tendsto (fun Cq : ℝ => 2 * Real.sqrt ((Cq + 1) / (1 * Cq)) - 1) atTop (𝓝 1)) := by
  intro Q Δ A B
  have hηne : η ≠ 0 := ne_of_gt hη0
  have hCne : C ≠ 0 := ne_of_gt hC
  have h3_2η : 0 < 3 - 2 * η := by linarith
  have hrad_x : 0 ≤ 1 + 4 * η * C * ((3 - 2 * η) * C + 3 * nbar + 2) := by positivity
  have hrad_p : 0 ≤ 1 + 4 * η * C * (C + nbar) := by positivity
  have hsq_x := Real.sq_sqrt hrad_x
  have hsq_p := Real.sq_sqrt hrad_p
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · have hd := redSideband_riccati_diag γ η C C nbar
      (redFilteredVxx η C nbar) (redFilteredVpp η C nbar) (le_of_lt hγ) (le_of_lt hη0) (le_of_lt hC) (le_of_lt hC)
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
    · rw [hd.2.1]; dsimp only [redFilteredVxx]
      set R := Real.sqrt (1 + 4 * η * C * ((3 - 2 * η) * C + 3 * nbar + 2))
      have : (-1 - (1 - η) * C + (1 - 2 * η) * C) * ((R - 1) / (3 * η * C) - 1 / 3) +
            (C + C + 2 * nbar + 1 - η * C / 2 - η * C) -
            η * (C + 2 * C) / 2 * ((R - 1) / (3 * η * C) - 1 / 3) ^ 2 = 0 := by
        field_simp [hηne, hCne]; linear_combination (-3) * hsq_x
      rw [this, mul_zero]; rfl
    · exact hd.1.1
    · exact hd.1.2.1
    · rw [hd.2.2.1]; dsimp only [redFilteredVpp]
      set R := Real.sqrt (1 + 4 * η * C * (C + nbar))
      have : (-1 - (1 - η) * C + C) * ((R - 1) / (η * C) + 1) +
            (C + C + 2 * nbar + 1 - η * C / 2) -
            η * C / 2 * ((R - 1) / (η * C) + 1) ^ 2 = 0 := by
        field_simp [hηne, hCne]; linear_combination (-1) * hsq_p
      rw [this, mul_zero]; rfl
  · have hd := redSideband_riccati_diag γ η C C nbar
      (redRetroVxx η C nbar) (redRetroVpp η C nbar) (le_of_lt hγ) (le_of_lt hη0) (le_of_lt hC) (le_of_lt hC)
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
    · rw [hd.2.2.2.1]; dsimp only [redRetroVxx]
      set R := Real.sqrt (1 + 4 * η * C * ((3 - 2 * η) * C + 3 * nbar + 2))
      have : (1 + (1 - η) * C - (1 - 2 * η) * C) * ((R + 1) / (3 * η * C) + 1 / 3) +
            (C + C + 2 * nbar + 1 - η * C / 2 - η * C) -
            η * (C + 2 * C) / 2 * ((R + 1) / (3 * η * C) + 1 / 3) ^ 2 = 0 := by
        field_simp [hηne, hCne]; linear_combination (-3) * hsq_x
      rw [this, mul_zero]; rfl
    · exact hd.1.2.2.1
    · exact hd.1.2.2.2
    · rw [hd.2.2.2.2]; dsimp only [redRetroVpp]
      set R := Real.sqrt (1 + 4 * η * C * (C + nbar))
      have : (1 + (1 - η) * C - C) * ((R + 1) / (η * C) - 1) +
            (C + C + 2 * nbar + 1 - η * C / 2) -
            η * C / 2 * ((R + 1) / (η * C) - 1) ^ 2 = 0 := by
        field_simp [hηne, hCne]; linear_combination (-1) * hsq_p
      rw [this, mul_zero]; rfl
  · -- Eq. (109): redFilteredVxx < 1 ↔ (C + nbar) / (2 * C) < η
    unfold redFilteredVxx
    have h3ηC : 0 < 3 * η * C := by positivity
    rw [sub_lt_iff_lt_add, show (1 : ℝ) + 1 / 3 = 4 / 3 by norm_num, div_lt_iff₀ h3ηC]
    have hstep : Real.sqrt (1 + 4 * η * C * ((3 - 2 * η) * C + 3 * nbar + 2)) < 4 * η * C + 1 ↔
        1 + 4 * η * C * ((3 - 2 * η) * C + 3 * nbar + 2) < (4 * η * C + 1) ^ 2 := by
      rw [Real.sqrt_lt' (by positivity)]
    have hstep' : Real.sqrt (1 + 4 * η * C * ((3 - 2 * η) * C + 3 * nbar + 2)) - 1 < 4 / 3 * (3 * η * C) ↔
        Real.sqrt (1 + 4 * η * C * ((3 - 2 * η) * C + 3 * nbar + 2)) < 4 * η * C + 1 := by
      constructor <;> intro h <;> linarith
    rw [hstep', hstep, div_lt_iff₀ (by positivity : 0 < 2 * C)]
    have hdiff : (4 * η * C + 1) ^ 2 - (1 + 4 * η * C * ((3 - 2 * η) * C + 3 * nbar + 2)) =
        12 * η * C * (2 * η * C - (C + nbar)) := by ring
    constructor
    · intro h; nlinarith
    · intro h; nlinarith
  · intro Cq hCq
    have hCq_ne : Cq ≠ 0 := ne_of_gt hCq
    have ha_x : 0 < 3 - 2 * η + 3 / Cq := by positivity
    have ha_p : 0 < 1 + 1 / Cq := by positivity
    have hsq16 : Real.sqrt 16 = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hx_sub := ((tendsto_sqrt_quad_ratio (3 - 2 * η + 3 / Cq) (-1) (4 * η) (-1) ha_x (by positivity)).const_mul (8 / 3)).sub_const (1 / 3)
    have hx_add := ((tendsto_sqrt_quad_ratio (3 - 2 * η + 3 / Cq) (-1) (4 * η) 1 ha_x (by positivity)).const_mul (8 / 3)).add_const (1 / 3)
    have hp_add := ((tendsto_sqrt_quad_ratio (1 + 1 / Cq) (-1) (4 * η) (-1) ha_p (by positivity)).const_mul 8).add_const 1
    have hp_sub := ((tendsto_sqrt_quad_ratio (1 + 1 / Cq) (-1) (4 * η) 1 ha_p (by positivity)).const_mul 8).sub_const 1
    have hlimx : (8 / 3 : ℝ) * Real.sqrt ((3 - 2 * η + 3 / Cq) / (4 * (4 * η))) =
        (2 / 3) * Real.sqrt (((3 - 2 * η) * Cq + 3) / (η * Cq)) := by
      have h4 : (4 : ℝ) * Real.sqrt ((3 - 2 * η + 3 / Cq) / (4 * (4 * η))) =
          Real.sqrt (((3 - 2 * η) * Cq + 3) / (η * Cq)) := by
        calc (4 : ℝ) * Real.sqrt ((3 - 2 * η + 3 / Cq) / (4 * (4 * η)))
            = Real.sqrt 16 * Real.sqrt ((3 - 2 * η + 3 / Cq) / (4 * (4 * η))) := by rw [hsq16]
          _ = Real.sqrt (16 * ((3 - 2 * η + 3 / Cq) / (4 * (4 * η)))) := by
                rw [← Real.sqrt_mul (by norm_num)]
          _ = Real.sqrt (((3 - 2 * η) * Cq + 3) / (η * Cq)) := by
                congr 1; field_simp [hCq_ne, hηne]; ring
      linarith
    have hlimp : (8 : ℝ) * Real.sqrt ((1 + 1 / Cq) / (4 * (4 * η))) =
        2 * Real.sqrt ((Cq + 1) / (η * Cq)) := by
      have h4 : (4 : ℝ) * Real.sqrt ((1 + 1 / Cq) / (4 * (4 * η))) =
          Real.sqrt ((Cq + 1) / (η * Cq)) := by
        calc (4 : ℝ) * Real.sqrt ((1 + 1 / Cq) / (4 * (4 * η)))
            = Real.sqrt 16 * Real.sqrt ((1 + 1 / Cq) / (4 * (4 * η))) := by rw [hsq16]
          _ = Real.sqrt (16 * ((1 + 1 / Cq) / (4 * (4 * η)))) := by
                rw [← Real.sqrt_mul (by norm_num)]
          _ = Real.sqrt ((Cq + 1) / (η * Cq)) := by
                congr 1; field_simp [hCq_ne, hηne]; ring
      linarith
    rw [hlimx] at hx_sub hx_add
    rw [hlimp] at hp_add hp_sub
    refine ⟨hx_sub.congr' ?_, hp_add.congr' ?_, hx_add.congr' ?_, hp_sub.congr' ?_⟩
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
      unfold redFilteredVxx
      have harg : 1 + 4 * η * c * ((3 - 2 * η + 3 / Cq) * c + -1) =
          1 + 4 * η * c * ((3 - 2 * η) * c + 3 * (c / Cq - 1) + 2) := by field_simp [hCq_ne]; ring
      rw [harg]; field_simp [hηne, ne_of_gt hc]; ring
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
      unfold redFilteredVpp
      have harg : 1 + 4 * η * c * ((1 + 1 / Cq) * c + -1) =
          1 + 4 * η * c * (c + (c / Cq - 1)) := by field_simp [hCq_ne]; ring
      rw [harg]; field_simp [hηne, ne_of_gt hc]; ring
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
      unfold redRetroVxx
      have harg : 1 + 4 * η * c * ((3 - 2 * η + 3 / Cq) * c + -1) =
          1 + 4 * η * c * ((3 - 2 * η) * c + 3 * (c / Cq - 1) + 2) := by field_simp [hCq_ne]; ring
      rw [harg]; field_simp [hηne, ne_of_gt hc]; ring
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
      unfold redRetroVpp
      have harg : 1 + 4 * η * c * ((1 + 1 / Cq) * c + -1) =
          1 + 4 * η * c * (c + (c / Cq - 1)) := by field_simp [hCq_ne]; ring
      rw [harg]; field_simp [hηne, ne_of_gt hc]; ring
  · -- Ideal η = 1, C_q → ∞ limits Eqs. (107)–(108)
    have h1 : Tendsto (fun Cq : ℝ => Real.sqrt (((3 - 2 * 1) * Cq + 3) / (1 * Cq))) atTop (𝓝 1) := by
      have h := Real.continuous_sqrt.continuousAt.tendsto.comp
        (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id) :
          Tendsto (fun Cq : ℝ => (1 : ℝ) + 3 / Cq) atTop (𝓝 (1 + 0)))
      rw [add_zero, Real.sqrt_one] at h
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with Cq hCq
      dsimp only [Function.comp]
      congr 1; field_simp [ne_of_gt hCq]; ring
    have h2 : Tendsto (fun Cq : ℝ => Real.sqrt ((Cq + 1) / (1 * Cq))) atTop (𝓝 1) := by
      have h := Real.continuous_sqrt.continuousAt.tendsto.comp
        (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id) :
          Tendsto (fun Cq : ℝ => (1 : ℝ) + 1 / Cq) atTop (𝓝 (1 + 0)))
      rw [add_zero, Real.sqrt_one] at h
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with Cq hCq
      dsimp only [Function.comp]
      congr 1; field_simp [ne_of_gt hCq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · convert (h1.const_mul (2 / 3)).sub_const (1 / 3) using 2; norm_num
    · convert (h2.const_mul 2).add_const 1 using 2; norm_num
    · convert (h1.const_mul (2 / 3)).add_const (1 / 3) using 2; norm_num
    · convert (h2.const_mul 2).sub_const 1 using 2; norm_num

/-- Sec. V.E.2 (Eqs. (111)–(121)): Exact resonant-drive blue-sideband filtering & retrodiction:
1. `diag(V^ρ_{xx}, V^ρ_{pp})` (Eqs. (111)–(112)) and `diag(V^E_{xx}, V^E_{pp})` (Eqs. (116)–(117))
   solve the exact forward and backward Riccati equations;
2. Exact sub-shot-noise threshold `V^E_{xx} < 1 ↔ η > (C + n̄ + 1) / (2 C) = (1/2)(1 + 1/C_q)` (Eq. (121));
3. Exact large-`C` (`C_q` fixed) limits — repaired Eqs. (113)–(114) (fixing the missing factor of 2!)
   and Eqs. (118)–(119) — and ideal `η = 1, C_q → ∞` limits `(V^ρ_{xx}, V^ρ_{pp}) → (1, 1)` (Eq. (115))
   and `(V^E_{xx}, V^E_{pp}) → (1/3, 3)` (Eq. (120)). -/
public theorem blue_sideband_exact_variances_and_limits_eq111_eq121
    (γ η C nbar : ℝ) (hγ : 0 < γ) (hη0 : 0 < η) (hη1 : η ≤ 1) (hC : 0 < C) (hn : 0 ≤ nbar) :
    let Q := sidebandQ γ C C
    let Δ := sidebandDelta γ C C nbar
    let A := blueSidebandA γ η C C
    let B := blueSidebandB γ η C C
    -- 1. Exact Riccati solutions Eqs. (111)–(112), (116)–(117)
    (forwardRiccatiRHS Q symp2 Δ A B !![blueFilteredVxx η C nbar, 0; 0, blueFilteredVpp η C nbar] = 0 ∧
     backwardRiccatiRHS Q symp2 Δ A B !![blueRetroVxx η C nbar, 0; 0, blueRetroVpp η C nbar] = 0) ∧
    -- 2. Exact sub-shot-noise iff threshold Eq. (121)
    (blueRetroVxx η C nbar < 1 ↔ (C + nbar + 1) / (2 * C) < η) ∧
    -- 3. Large-C (fixed C_q) limits (repaired Eqs. (113)–(114) and Eqs. (118)–(119))
    (∀ Cq : ℝ, 0 < Cq →
      Tendsto (fun c => blueFilteredVxx η c (c / Cq - 1)) atTop
        (𝓝 ((2 / 3) * Real.sqrt (((3 - 2 * η) * Cq + 3) / (η * Cq)) + 1 / 3)) ∧
      Tendsto (fun c => blueFilteredVpp η c (c / Cq - 1)) atTop
        (𝓝 (2 * Real.sqrt ((Cq + 1) / (η * Cq)) - 1)) ∧
      Tendsto (fun c => blueRetroVxx η c (c / Cq - 1)) atTop
        (𝓝 ((2 / 3) * Real.sqrt (((3 - 2 * η) * Cq + 3) / (η * Cq)) - 1 / 3)) ∧
      Tendsto (fun c => blueRetroVpp η c (c / Cq - 1)) atTop
        (𝓝 (2 * Real.sqrt ((Cq + 1) / (η * Cq)) + 1))) ∧
    -- 4. Ideal η = 1, C_q → ∞ limits Eqs. (115), (120)
    (Tendsto (fun Cq : ℝ => (2 / 3) * Real.sqrt (((3 - 2 * 1) * Cq + 3) / (1 * Cq)) + 1 / 3) atTop (𝓝 1) ∧
     Tendsto (fun Cq : ℝ => 2 * Real.sqrt ((Cq + 1) / (1 * Cq)) - 1) atTop (𝓝 1) ∧
     Tendsto (fun Cq : ℝ => (2 / 3) * Real.sqrt (((3 - 2 * 1) * Cq + 3) / (1 * Cq)) - 1 / 3) atTop (𝓝 (1 / 3)) ∧
     Tendsto (fun Cq : ℝ => 2 * Real.sqrt ((Cq + 1) / (1 * Cq)) + 1) atTop (𝓝 3)) := by
  intro Q Δ A B
  have hηne : η ≠ 0 := ne_of_gt hη0
  have hCne : C ≠ 0 := ne_of_gt hC
  have h3_2η : 0 < 3 - 2 * η := by linarith
  have hrad_x : 0 ≤ 1 + 4 * η * C * ((3 - 2 * η) * C + 3 * nbar + 1) := by positivity
  have hrad_p : 0 ≤ 1 + 4 * η * C * (C + nbar + 1) := by positivity
  have hsq_x := Real.sq_sqrt hrad_x
  have hsq_p := Real.sq_sqrt hrad_p
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · have hd := blueSideband_riccati_diag γ η C C nbar
      (blueFilteredVxx η C nbar) (blueFilteredVpp η C nbar) (le_of_lt hγ) (le_of_lt hη0) (le_of_lt hC) (le_of_lt hC)
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
    · rw [hd.2.1]; dsimp only [blueFilteredVxx]
      set R := Real.sqrt (1 + 4 * η * C * ((3 - 2 * η) * C + 3 * nbar + 1))
      have : (-1 - (1 - 2 * η) * C + (1 - η) * C) * ((R - 1) / (3 * η * C) + 1 / 3) +
            (C + C + 2 * nbar + 1 - η * C - η * C / 2) -
            η * (2 * C + C) / 2 * ((R - 1) / (3 * η * C) + 1 / 3) ^ 2 = 0 := by
        field_simp [hηne, hCne]; linear_combination (-3) * hsq_x
      rw [this, mul_zero]; rfl
    · exact hd.1.1
    · exact hd.1.2.1
    · rw [hd.2.2.1]; dsimp only [blueFilteredVpp]
      set R := Real.sqrt (1 + 4 * η * C * (C + nbar + 1))
      have : (-1 - C + (1 - η) * C) * ((R - 1) / (η * C) - 1) +
            (C + C + 2 * nbar + 1 - η * C / 2) -
            η * C / 2 * ((R - 1) / (η * C) - 1) ^ 2 = 0 := by
        field_simp [hηne, hCne]; linear_combination (-1) * hsq_p
      rw [this, mul_zero]; rfl
  · have hd := blueSideband_riccati_diag γ η C C nbar
      (blueRetroVxx η C nbar) (blueRetroVpp η C nbar) (le_of_lt hγ) (le_of_lt hη0) (le_of_lt hC) (le_of_lt hC)
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
    · rw [hd.2.2.2.1]; dsimp only [blueRetroVxx]
      set R := Real.sqrt (1 + 4 * η * C * ((3 - 2 * η) * C + 3 * nbar + 1))
      have : (1 + (1 - 2 * η) * C - (1 - η) * C) * ((R + 1) / (3 * η * C) - 1 / 3) +
            (C + C + 2 * nbar + 1 - η * C - η * C / 2) -
            η * (2 * C + C) / 2 * ((R + 1) / (3 * η * C) - 1 / 3) ^ 2 = 0 := by
        field_simp [hηne, hCne]; linear_combination (-3) * hsq_x
      rw [this, mul_zero]; rfl
    · exact hd.1.2.2.1
    · exact hd.1.2.2.2
    · rw [hd.2.2.2.2]; dsimp only [blueRetroVpp]
      set R := Real.sqrt (1 + 4 * η * C * (C + nbar + 1))
      have : (1 + C - (1 - η) * C) * ((R + 1) / (η * C) + 1) +
            (C + C + 2 * nbar + 1 - η * C / 2) -
            η * C / 2 * ((R + 1) / (η * C) + 1) ^ 2 = 0 := by
        field_simp [hηne, hCne]; linear_combination (-1) * hsq_p
      rw [this, mul_zero]; rfl
  · -- Eq. (121): blueRetroVxx < 1 ↔ (C + nbar + 1) / (2 * C) < η
    unfold blueRetroVxx
    have h3ηC : 0 < 3 * η * C := by positivity
    rw [sub_lt_iff_lt_add, show (1 : ℝ) + 1 / 3 = 4 / 3 by norm_num, div_lt_iff₀ h3ηC]
    have hrad_ge1 : 1 ≤ Real.sqrt (1 + 4 * η * C * ((3 - 2 * η) * C + 3 * nbar + 1)) := by
      have hnn : 0 ≤ 4 * η * C * ((3 - 2 * η) * C + 3 * nbar + 1) := by positivity
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (1 + 4 * η * C * ((3 - 2 * η) * C + 3 * nbar + 1)) :=
            Real.sqrt_le_sqrt (by linarith)
    rw [div_lt_iff₀ (by positivity : 0 < 2 * C)]
    constructor
    · intro h
      have hlt : Real.sqrt (1 + 4 * η * C * ((3 - 2 * η) * C + 3 * nbar + 1)) < 4 * η * C - 1 := by linarith
      have hpos_rhs : 0 < 4 * η * C - 1 := by linarith
      have hsq_lt : 1 + 4 * η * C * ((3 - 2 * η) * C + 3 * nbar + 1) < (4 * η * C - 1) ^ 2 :=
        (Real.sqrt_lt' hpos_rhs).mp hlt
      have hdiff : (4 * η * C - 1) ^ 2 - (1 + 4 * η * C * ((3 - 2 * η) * C + 3 * nbar + 1)) =
          12 * η * C * (2 * η * C - (C + nbar + 1)) := by ring
      nlinarith
    · intro h
      have hpos_rhs : 0 < 4 * η * C - 1 := by nlinarith
      have hdiff : (4 * η * C - 1) ^ 2 - (1 + 4 * η * C * ((3 - 2 * η) * C + 3 * nbar + 1)) =
          12 * η * C * (2 * η * C - (C + nbar + 1)) := by ring
      have hsq_lt : 1 + 4 * η * C * ((3 - 2 * η) * C + 3 * nbar + 1) < (4 * η * C - 1) ^ 2 := by nlinarith
      have hlt := (Real.sqrt_lt' hpos_rhs).mpr hsq_lt
      linarith
  · intro Cq hCq
    have hCq_ne : Cq ≠ 0 := ne_of_gt hCq
    have ha_x : 0 < 3 - 2 * η + 3 / Cq := by positivity
    have ha_p : 0 < 1 + 1 / Cq := by positivity
    have hsq16 : Real.sqrt 16 = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hlimx : (8 / 3 : ℝ) * Real.sqrt ((3 - 2 * η + 3 / Cq) / (4 * (4 * η))) =
        (2 / 3) * Real.sqrt (((3 - 2 * η) * Cq + 3) / (η * Cq)) := by
      have h4 : (4 : ℝ) * Real.sqrt ((3 - 2 * η + 3 / Cq) / (4 * (4 * η))) =
          Real.sqrt (((3 - 2 * η) * Cq + 3) / (η * Cq)) := by
        calc (4 : ℝ) * Real.sqrt ((3 - 2 * η + 3 / Cq) / (4 * (4 * η)))
            = Real.sqrt 16 * Real.sqrt ((3 - 2 * η + 3 / Cq) / (4 * (4 * η))) := by rw [hsq16]
          _ = Real.sqrt (16 * ((3 - 2 * η + 3 / Cq) / (4 * (4 * η)))) := by
                rw [← Real.sqrt_mul (by norm_num)]
          _ = Real.sqrt (((3 - 2 * η) * Cq + 3) / (η * Cq)) := by
                congr 1; field_simp [hCq_ne, hηne]; ring
      linarith
    have hlimp : (8 : ℝ) * Real.sqrt ((1 + 1 / Cq) / (4 * (4 * η))) =
        2 * Real.sqrt ((Cq + 1) / (η * Cq)) := by
      have h4 : (4 : ℝ) * Real.sqrt ((1 + 1 / Cq) / (4 * (4 * η))) =
          Real.sqrt ((Cq + 1) / (η * Cq)) := by
        calc (4 : ℝ) * Real.sqrt ((1 + 1 / Cq) / (4 * (4 * η)))
            = Real.sqrt 16 * Real.sqrt ((1 + 1 / Cq) / (4 * (4 * η))) := by rw [hsq16]
          _ = Real.sqrt (16 * ((1 + 1 / Cq) / (4 * (4 * η)))) := by
                rw [← Real.sqrt_mul (by norm_num)]
          _ = Real.sqrt ((Cq + 1) / (η * Cq)) := by
                congr 1; field_simp [hCq_ne, hηne]; ring
      linarith
    have hx_f := ((tendsto_sqrt_quad_ratio (3 - 2 * η + 3 / Cq) (-2) (4 * η) (-1) ha_x (by positivity)).const_mul (8 / 3)).add_const (1 / 3)
    have hp_f := ((tendsto_sqrt_quad_ratio (1 + 1 / Cq) 0 (4 * η) (-1) ha_p (by positivity)).const_mul 8).sub_const 1
    have hx_e := ((tendsto_sqrt_quad_ratio (3 - 2 * η + 3 / Cq) (-2) (4 * η) 1 ha_x (by positivity)).const_mul (8 / 3)).sub_const (1 / 3)
    have hp_e := ((tendsto_sqrt_quad_ratio (1 + 1 / Cq) 0 (4 * η) 1 ha_p (by positivity)).const_mul 8).add_const 1
    rw [hlimx] at hx_f hx_e
    rw [hlimp] at hp_f hp_e
    refine ⟨hx_f.congr' ?_, hp_f.congr' ?_, hx_e.congr' ?_, hp_e.congr' ?_⟩
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
      unfold blueFilteredVxx
      have harg : 1 + 4 * η * c * ((3 - 2 * η + 3 / Cq) * c + -2) =
          1 + 4 * η * c * ((3 - 2 * η) * c + 3 * (c / Cq - 1) + 1) := by field_simp [hCq_ne]; ring
      rw [harg]; field_simp [hηne, ne_of_gt hc]; ring
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
      unfold blueFilteredVpp
      have harg : 1 + 4 * η * c * ((1 + 1 / Cq) * c + 0) =
          1 + 4 * η * c * (c + (c / Cq - 1) + 1) := by field_simp [hCq_ne]; ring
      rw [harg]; field_simp [hηne, ne_of_gt hc]; ring
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
      unfold blueRetroVxx
      have harg : 1 + 4 * η * c * ((3 - 2 * η + 3 / Cq) * c + -2) =
          1 + 4 * η * c * ((3 - 2 * η) * c + 3 * (c / Cq - 1) + 1) := by field_simp [hCq_ne]; ring
      rw [harg]; field_simp [hηne, ne_of_gt hc]; ring
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
      unfold blueRetroVpp
      have harg : 1 + 4 * η * c * ((1 + 1 / Cq) * c + 0) =
          1 + 4 * η * c * (c + (c / Cq - 1) + 1) := by field_simp [hCq_ne]; ring
      rw [harg]; field_simp [hηne, ne_of_gt hc]; ring
  · have hred := (red_sideband_exact_variances_and_limits_eq99_eq109 γ η C nbar hγ hη0 hη1 hC hn).2.2.2
    exact ⟨hred.2.2.1, hred.2.2.2, hred.1, hred.2.1⟩

/-! ### Section 4: Off-Resonant (Red-Detuned) Drive & Ideal Quadrature Retrodiction (`c004`) -/

/-- Sideband rate enhancement/suppression factor `f_±` (Eq. (123b), p. 17). -/
public def sidebandFactor (Om κ Dc sgn : ℝ) : ℝ :=
  (1 + 4 * (Om / κ) ^ 2) / (1 + 4 * (-Dc + sgn * Om) ^ 2 / κ ^ 2)

/-- Discriminant `r` for off-resonant red-sideband filtering `V^ρ_{xx}` (Eq. (126b), p. 18). -/
public def offResRedDisc (η Cm Cp nbar : ℝ) : ℝ :=
  (Cm - Cp + 1) ^ 2 + 4 * η * (3 - 2 * η) * Cm * Cp + 8 * η * Cp * (nbar + 1) + 4 * nbar * η * Cm

/-- Exact off-resonant red-sideband filtered variance `V^ρ_{xx}` (Eq. (126a), p. 18). -/
public def offResRedFilteredVxx (η Cm Cp nbar : ℝ) : ℝ :=
  (-1 - (1 - η) * Cm + (1 - 2 * η) * Cp + Real.sqrt (offResRedDisc η Cm Cp nbar)) /
    (η * (Cm + 2 * Cp))

/-- Discriminant `s` for off-resonant blue-sideband retrodiction `V^E_{xx}` (Eq. (127b), p. 18). -/
public def offResBlueDisc (η Cm Cp nbar : ℝ) : ℝ :=
  (Cm - Cp + 1) ^ 2 + 4 * η * (3 - 2 * η) * Cm * Cp + 4 * η * Cp * (nbar + 1) + 8 * nbar * η * Cm

/-- Exact off-resonant blue-sideband retrodicted variance `V^E_{xx}` (Eq. (127a), p. 18). -/
public def offResBlueRetroVxx (η Cm Cp nbar : ℝ) : ℝ :=
  (1 - (1 - η) * Cp + (1 - 2 * η) * Cm + Real.sqrt (offResBlueDisc η Cm Cp nbar)) /
    (η * (2 * Cm + Cp))

/-- Sec. V.F (Eqs. (122)–(127)): Exact Stokes/anti-Stokes rates and general off-resonant Riccati
variances `V^ρ_{xx}` (Eq. (126)) and `V^E_{xx}` (Eq. (127)):
1. `Γ_± = Γ f_±` identically (Eq. (123a)–(123b)); at red detuning `Δ_c = -Ω_m`,
   `f_- = 1 + 4 (Ω_m/κ)² > 1` and `f_+ = (1 + 4 (Ω_m/κ)²)/(1 + 16 (Ω_m/κ)²) < 1`;
2. `offResRedFilteredVxx` solves the `(0, 0)` forward red-sideband Riccati equation for all
   `C_-, C_+ > 0`, specializing to Eq. (99) when `C_- = C_+ = C`;
3. `offResBlueRetroVxx` solves the `(0, 0)` backward blue-sideband Riccati equation for all
   `C_-, C_+ > 0`, specializing to Eq. (116) when `C_- = C_+ = C`. -/
public theorem off_resonant_stokes_rates_and_variances_eq122_eq127
    (g Om κ γ η Cm Cp nbar : ℝ)
    (hOm : 0 < Om) (hκ : 0 < κ) (hγ : 0 < γ) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hCm : 0 < Cm) (hCp : 0 < Cp) (hn : 0 ≤ nbar) :
    -- 1. Exact Stokes/anti-Stokes rate ratios Eqs. (122)–(123) and red-detuned Δ_c = -Ω_m enhancement
    (∀ Dc sgn : ℝ,
      g ^ 2 * κ / ((κ / 2) ^ 2 + (-Dc + sgn * Om) ^ 2) =
        (g ^ 2 * κ / ((κ / 2) ^ 2 + Om ^ 2)) * sidebandFactor Om κ Dc sgn) ∧
    (sidebandFactor Om κ (-Om) (-1) = 1 + 4 * (Om / κ) ^ 2 ∧
     1 < sidebandFactor Om κ (-Om) (-1) ∧
     sidebandFactor Om κ (-Om) 1 = (1 + 4 * (Om / κ) ^ 2) / (1 + 16 * (Om / κ) ^ 2) ∧
     sidebandFactor Om κ (-Om) 1 < 1) ∧
    -- 2. General off-resonant forward red-sideband Eq. (126) & resonant specialization Eq. (99)
    ((forwardRiccatiRHS (sidebandQ γ Cm Cp) symp2 (sidebandDelta γ Cm Cp nbar)
        (redSidebandA γ η Cm Cp) (redSidebandB γ η Cm Cp)
        !![offResRedFilteredVxx η Cm Cp nbar, 0; 0, 1]) 0 0 = 0 ∧
     offResRedFilteredVxx η Cm Cm nbar = redFilteredVxx η Cm nbar) ∧
    -- 3. General off-resonant backward blue-sideband Eq. (127) & resonant specialization Eq. (116)
    ((backwardRiccatiRHS (sidebandQ γ Cm Cp) symp2 (sidebandDelta γ Cm Cp nbar)
        (blueSidebandA γ η Cm Cp) (blueSidebandB γ η Cm Cp)
        !![offResBlueRetroVxx η Cm Cp nbar, 0; 0, 1]) 0 0 = 0 ∧
     offResBlueRetroVxx η Cm Cm nbar = blueRetroVxx η Cm nbar) := by
  have hκne : κ ≠ 0 := ne_of_gt hκ
  have hηne : η ≠ 0 := ne_of_gt hη0
  have h3_2η : 0 < 3 - 2 * η := by linarith
  have hr_nn : 0 ≤ offResRedDisc η Cm Cp nbar := by unfold offResRedDisc; positivity
  have hs_nn : 0 ≤ offResBlueDisc η Cm Cp nbar := by unfold offResBlueDisc; positivity
  have hsqr := Real.sq_sqrt hr_nn
  have hsqs := Real.sq_sqrt hs_nn
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro Dc sgn
    unfold sidebandFactor
    have hd1 : (κ / 2) ^ 2 + (-Dc + sgn * Om) ^ 2 ≠ 0 := by positivity
    have hd2 : (κ / 2) ^ 2 + Om ^ 2 ≠ 0 := by positivity
    have hd3 : 1 + 4 * (-Dc + sgn * Om) ^ 2 / κ ^ 2 ≠ 0 := by positivity
    field_simp [hκne, hd1, hd2, hd3]
    ring
  · have hfm : sidebandFactor Om κ (-Om) (-1) = 1 + 4 * (Om / κ) ^ 2 := by
      unfold sidebandFactor
      have : - -Om + -1 * Om = 0 := by ring
      rw [this]; norm_num
    have hfp : sidebandFactor Om κ (-Om) 1 = (1 + 4 * (Om / κ) ^ 2) / (1 + 16 * (Om / κ) ^ 2) := by
      unfold sidebandFactor
      congr 1; field_simp [hκne]; ring
    have hrat_pos : 0 < (Om / κ) ^ 2 := by positivity
    refine ⟨hfm, by linarith, hfp, ?_⟩
    rw [hfp, div_lt_one (by positivity)]
    linarith
  · have hd := (redSideband_riccati_diag γ η Cm Cp nbar (offResRedFilteredVxx η Cm Cp nbar) 1
      (le_of_lt hγ) (le_of_lt hη0) (le_of_lt hCm) (le_of_lt hCp)).2.1
    rw [hd]
    unfold offResRedFilteredVxx
    have hden : η * (Cm + 2 * Cp) ≠ 0 := by positivity
    have h0 : (-1 - (1 - η) * Cm + (1 - 2 * η) * Cp) *
          ((-1 - (1 - η) * Cm + (1 - 2 * η) * Cp + Real.sqrt (offResRedDisc η Cm Cp nbar)) /
            (η * (Cm + 2 * Cp))) +
          (Cm + Cp + 2 * nbar + 1 - η * Cm / 2 - η * Cp) -
          η * (Cm + 2 * Cp) / 2 *
          ((-1 - (1 - η) * Cm + (1 - 2 * η) * Cp + Real.sqrt (offResRedDisc η Cm Cp nbar)) /
            (η * (Cm + 2 * Cp))) ^ 2 = 0 := by
      set R := Real.sqrt (offResRedDisc η Cm Cp nbar)
      have hsqR : R ^ 2 = offResRedDisc η Cm Cp nbar := hsqr
      field_simp [hden]
      unfold offResRedDisc at hsqR
      linear_combination (-1) * hsqR
    rw [h0, mul_zero]
  · unfold offResRedFilteredVxx redFilteredVxx offResRedDisc
    have harg : (Cm - Cm + 1) ^ 2 + 4 * η * (3 - 2 * η) * Cm * Cm +
        8 * η * Cm * (nbar + 1) + 4 * nbar * η * Cm =
        1 + 4 * η * Cm * ((3 - 2 * η) * Cm + 3 * nbar + 2) := by ring
    rw [harg]
    field_simp [hηne, ne_of_gt hCm]; ring
  · have hd := (blueSideband_riccati_diag γ η Cm Cp nbar (offResBlueRetroVxx η Cm Cp nbar) 1
      (le_of_lt hγ) (le_of_lt hη0) (le_of_lt hCm) (le_of_lt hCp)).2.2.2.1
    rw [hd]
    unfold offResBlueRetroVxx
    have hden : η * (2 * Cm + Cp) ≠ 0 := by positivity
    have h0 : (1 + (1 - 2 * η) * Cm - (1 - η) * Cp) *
          ((1 - (1 - η) * Cp + (1 - 2 * η) * Cm + Real.sqrt (offResBlueDisc η Cm Cp nbar)) /
            (η * (2 * Cm + Cp))) +
          (Cm + Cp + 2 * nbar + 1 - η * Cm - η * Cp / 2) -
          η * (2 * Cm + Cp) / 2 *
          ((1 - (1 - η) * Cp + (1 - 2 * η) * Cm + Real.sqrt (offResBlueDisc η Cm Cp nbar)) /
            (η * (2 * Cm + Cp))) ^ 2 = 0 := by
      set R := Real.sqrt (offResBlueDisc η Cm Cp nbar)
      have hsqR : R ^ 2 = offResBlueDisc η Cm Cp nbar := hsqs
      field_simp [hden]
      unfold offResBlueDisc at hsqR
      linear_combination (-1) * hsqR
    rw [h0, mul_zero]
  · unfold offResBlueRetroVxx blueRetroVxx offResBlueDisc
    have harg : (Cm - Cm + 1) ^ 2 + 4 * η * (3 - 2 * η) * Cm * Cm +
        4 * η * Cm * (nbar + 1) + 8 * nbar * η * Cm =
        1 + 4 * η * Cm * ((3 - 2 * η) * Cm + 3 * nbar + 1) := by ring
    rw [harg]
    field_simp [hηne, ne_of_gt hCm]; ring

/-- Sec. V.F (Eqs. (128)–(130)): Universal sub-shot-noise retrodiction threshold,
sideband-resolution resource threshold, and exact resolved-sideband ideal quadrature limits:
1. **Universal `C_+`-independent threshold (Eq. (128))**: for ALL `C_-, C_+ > 0, n̄ ≥ 0, η ∈ (0, 1]`,
   `offResBlueRetroVxx η C_- C_+ n̄ < 1 ↔ (1/2) * (1 + (n̄ + 1) / C_-) < η`
   (i.e. `η > (1/2)(1 + 1 / C_q^-)`), forcing necessarily `1/2 < η` and `1 < C_q^-`;
2. **Sideband-resolution resource threshold (Eq. (129))**: at red detuning `Δ_c = -Ω_m`,
   `1 < C_q (1 + 4 (Ω_m/κ)²) ↔ (1 - C_q) / (4 C_q) < (Ω_m/κ)²`
   (allowing sub-shot-noise quadrature retrodiction even for sub-unit bare cooperativity `C_q < 1`!);
3. **Resolved-sideband asymptotic limits (Eq. (130) & p. 18)**: fixing `C > 0, n̄ ≥ 0, η ∈ (0, 1]`
   with red detuning `Δ_c = -Ω_m` (`C_- = C (1 + 4 r²)`, `C_+ = C (1 + 4 r²)/(1 + 16 r²)`),
   as sideband resolution `r = Ω_m / κ → +∞`:
   - `V^E_{xx}(r) → (1 - η) / η` (Eq. (130), recovering ideal quadrature projection `→ 0` as `η → 1`!),
   - `V^ρ_{xx}(r) → 1` (red-detuned filtering at best approaches a coherent state). -/
public theorem off_resonant_sub_shot_noise_and_resolved_sideband_limit_eq128_eq130
    (η C nbar : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1) (hC : 0 < C) (hn : 0 ≤ nbar) :
    -- 1. Universal C_+-independent threshold Eq. (128)
    (∀ Cm Cp : ℝ, 0 < Cm → 0 < Cp →
      let Cqm := Cm / (nbar + 1)
      (offResBlueRetroVxx η Cm Cp nbar < 1 ↔ (1 / 2) * (1 + 1 / Cqm) < η) ∧
      (offResBlueRetroVxx η Cm Cp nbar < 1 → (1 / 2 : ℝ) < η ∧ 1 < Cqm)) ∧
    -- 2. Sideband-resolution resource threshold Eq. (129)
    (∀ Cq r : ℝ, 0 < Cq →
      (1 < Cq * (1 + 4 * r ^ 2) ↔ (1 - Cq) / (4 * Cq) < r ^ 2)) ∧
    -- 3. Resolved-sideband limits r = Ω_m / κ → +∞ (Eq. (130) & p. 18)
    (let Cm_of : ℝ → ℝ := fun r => C * (1 + 4 * r ^ 2)
     let Cp_of : ℝ → ℝ := fun r => C * ((1 + 4 * r ^ 2) / (1 + 16 * r ^ 2))
     Tendsto (fun r => offResBlueRetroVxx η (Cm_of r) (Cp_of r) nbar) atTop (𝓝 ((1 - η) / η)) ∧
     Tendsto (fun r => offResRedFilteredVxx η (Cm_of r) (Cp_of r) nbar) atTop (𝓝 1)) := by
  have hηne : η ≠ 0 := ne_of_gt hη0
  have hCne : C ≠ 0 := ne_of_gt hC
  have h3_2η : 0 < 3 - 2 * η := by linarith
  refine ⟨?_, ?_, ?_⟩
  · intro Cm Cp hCm hCp Cqm
    have hCm_ne : Cm ≠ 0 := ne_of_gt hCm
    have hCqm_pos : 0 < Cqm := by dsimp only [Cqm]; positivity
    have hiff : offResBlueRetroVxx η Cm Cp nbar < 1 ↔ (1 / 2) * (1 + 1 / Cqm) < η := by
      unfold offResBlueRetroVxx
      have hden : 0 < η * (2 * Cm + Cp) := by positivity
      rw [div_lt_one hden]
      have hs_nn : 0 ≤ offResBlueDisc η Cm Cp nbar := by unfold offResBlueDisc; positivity
      have hrhs_eq : η * (2 * Cm + Cp) - (1 - (1 - η) * Cp + (1 - 2 * η) * Cm) =
          (4 * η - 1) * Cm + Cp - 1 := by ring
      have hdiff : ((4 * η - 1) * Cm + Cp - 1) ^ 2 - offResBlueDisc η Cm Cp nbar =
          4 * η * (2 * Cm + Cp) * (2 * η * Cm - (Cm + nbar + 1)) := by
        unfold offResBlueDisc; ring
      have hthr : (1 / 2) * (1 + 1 / Cqm) < η ↔ 0 < 2 * η * Cm - (Cm + nbar + 1) := by
        dsimp only [Cqm]
        have : (1 / 2 : ℝ) * (1 + 1 / (Cm / (nbar + 1))) = (Cm + nbar + 1) / (2 * Cm) := by
          field_simp [hCm_ne, show nbar + 1 ≠ 0 by linarith]; ring
        rw [this, div_lt_iff₀ (by positivity : 0 < 2 * Cm)]
        constructor <;> intro h <;> linarith
      rw [hthr]
      constructor
      · intro hlt
        have hlt' : Real.sqrt (offResBlueDisc η Cm Cp nbar) < (4 * η - 1) * Cm + Cp - 1 := by linarith
        have hpos_rhs : 0 < (4 * η - 1) * Cm + Cp - 1 :=
          lt_of_le_of_lt (Real.sqrt_nonneg _) hlt'
        have hsq := (Real.sqrt_lt' hpos_rhs).mp hlt'
        nlinarith
      · intro hpos
        have hη_gt_half : (1 / 2 : ℝ) < η := by nlinarith
        have hpos_rhs : 0 < (4 * η - 1) * Cm + Cp - 1 := by nlinarith
        have hsq : offResBlueDisc η Cm Cp nbar < ((4 * η - 1) * Cm + Cp - 1) ^ 2 := by nlinarith
        have hlt' := (Real.sqrt_lt' hpos_rhs).mpr hsq
        linarith
    refine ⟨hiff, fun hlt => ?_⟩
    have h2 := hiff.mp hlt
    have hinv_pos : 0 < 1 / Cqm := one_div_pos.mpr hCqm_pos
    have hηhalf : (1 / 2 : ℝ) < η := by linarith
    have h1lt : 1 < Cqm := by
      have : 1 / Cqm < 1 := by linarith
      rwa [div_lt_one hCqm_pos] at this
    exact ⟨hηhalf, h1lt⟩
  · intro Cq r hCq
    rw [div_lt_iff₀ (by positivity : 0 < 4 * Cq)]
    constructor <;> intro h <;> nlinarith
  · intro Cm_of Cp_of
    -- First show Cp_of r → C / 4 and Cm_of r → +∞ as r → +∞
    have hCm_top : Tendsto Cm_of atTop atTop := by
      dsimp only [Cm_of]
      have hr2 : Tendsto (fun r : ℝ => 1 + 4 * r ^ 2) atTop atTop :=
        tendsto_atTop_add_const_left atTop 1 ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop (by norm_num))
      exact hr2.const_mul_atTop hC
    have hCp_lim : Tendsto Cp_of atTop (𝓝 (C / 4)) := by
      have hdiv : Tendsto (fun r : ℝ => C * ((1 / r ^ 2 + 4) / (1 / r ^ 2 + 16))) atTop
          (𝓝 (C * ((0 + 4) / (0 + 16)))) := by
        have hz : Tendsto (fun r : ℝ => (1 : ℝ) / r ^ 2) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
        exact (((hz.add_const 4).div (hz.add_const 16) (by norm_num)).const_mul C)
      have hval : C * ((0 + 4) / (0 + 16)) = C / 4 := by ring
      rw [hval] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      dsimp only [Cp_of]
      have hrne : r ≠ 0 := ne_of_gt hr
      have hd1 : 1 + 16 * r ^ 2 ≠ 0 := by positivity
      have hd2 : 1 / r ^ 2 + 16 ≠ 0 := by positivity
      congr 1; field_simp [hrne, hd1, hd2]
    have hinv_Cm : Tendsto (fun r => 1 / Cm_of r) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hCm_top
    have hCp_over_Cm : Tendsto (fun r => Cp_of r / Cm_of r) atTop (𝓝 0) := by
      simpa using hCp_lim.div_atTop hCm_top
    -- Helper: both √(s(r)) / Cm(r) → 1 and √(r_disc(r)) / Cm(r) → 1 as r → +∞!
    have hsq_s : Tendsto (fun r => Real.sqrt (offResBlueDisc η (Cm_of r) (Cp_of r) nbar) / Cm_of r)
        atTop (𝓝 1) := by
      have hinside : Tendsto (fun r =>
          (1 - Cp_of r / Cm_of r + 1 / Cm_of r) ^ 2 +
          4 * η * (3 - 2 * η) * (Cp_of r / Cm_of r) +
          4 * η * (nbar + 1) * (Cp_of r / Cm_of r) * (1 / Cm_of r) +
          8 * nbar * η * (1 / Cm_of r)) atTop (𝓝 1) := by
        have h1 : Tendsto (fun r => (1 - Cp_of r / Cm_of r + 1 / Cm_of r) ^ 2) atTop (𝓝 ((1 - 0 + 0) ^ 2)) :=
          ((tendsto_const_nhds.sub hCp_over_Cm).add hinv_Cm).pow 2
        have h2 : Tendsto (fun r => 4 * η * (3 - 2 * η) * (Cp_of r / Cm_of r)) atTop (𝓝 (4 * η * (3 - 2 * η) * 0)) :=
          hCp_over_Cm.const_mul _
        have h3 : Tendsto (fun r => 4 * η * (nbar + 1) * (Cp_of r / Cm_of r) * (1 / Cm_of r)) atTop
            (𝓝 (4 * η * (nbar + 1) * 0 * 0)) :=
          (hCp_over_Cm.const_mul _).mul hinv_Cm
        have h4 : Tendsto (fun r => 8 * nbar * η * (1 / Cm_of r)) atTop (𝓝 (8 * nbar * η * 0)) :=
          hinv_Cm.const_mul _
        simpa using ((h1.add h2).add h3).add h4
      have h := Real.continuous_sqrt.continuousAt.tendsto.comp hinside
      rw [Real.sqrt_one] at h
      refine h.congr' ?_
      filter_upwards [hCm_top.eventually (eventually_gt_atTop (0 : ℝ))] with r hcm
      dsimp only [Function.comp_apply]
      have hcm_ne : Cm_of r ≠ 0 := ne_of_gt hcm
      have hdiv_eq : (1 - Cp_of r / Cm_of r + 1 / Cm_of r) ^ 2 +
          4 * η * (3 - 2 * η) * (Cp_of r / Cm_of r) +
          4 * η * (nbar + 1) * (Cp_of r / Cm_of r) * (1 / Cm_of r) +
          8 * nbar * η * (1 / Cm_of r) =
          offResBlueDisc η (Cm_of r) (Cp_of r) nbar / Cm_of r ^ 2 := by
        unfold offResBlueDisc; field_simp [hcm_ne]
      rw [hdiv_eq, Real.sqrt_div (by unfold offResBlueDisc; positivity), Real.sqrt_sq (le_of_lt hcm)]
    have hsq_r : Tendsto (fun r => Real.sqrt (offResRedDisc η (Cm_of r) (Cp_of r) nbar) / Cm_of r)
        atTop (𝓝 1) := by
      have hinside : Tendsto (fun r =>
          (1 - Cp_of r / Cm_of r + 1 / Cm_of r) ^ 2 +
          4 * η * (3 - 2 * η) * (Cp_of r / Cm_of r) +
          8 * η * (nbar + 1) * (Cp_of r / Cm_of r) * (1 / Cm_of r) +
          4 * nbar * η * (1 / Cm_of r)) atTop (𝓝 1) := by
        have h1 : Tendsto (fun r => (1 - Cp_of r / Cm_of r + 1 / Cm_of r) ^ 2) atTop (𝓝 ((1 - 0 + 0) ^ 2)) :=
          ((tendsto_const_nhds.sub hCp_over_Cm).add hinv_Cm).pow 2
        have h2 : Tendsto (fun r => 4 * η * (3 - 2 * η) * (Cp_of r / Cm_of r)) atTop (𝓝 (4 * η * (3 - 2 * η) * 0)) :=
          hCp_over_Cm.const_mul _
        have h3 : Tendsto (fun r => 8 * η * (nbar + 1) * (Cp_of r / Cm_of r) * (1 / Cm_of r)) atTop
            (𝓝 (8 * η * (nbar + 1) * 0 * 0)) :=
          (hCp_over_Cm.const_mul _).mul hinv_Cm
        have h4 : Tendsto (fun r => 4 * nbar * η * (1 / Cm_of r)) atTop (𝓝 (4 * nbar * η * 0)) :=
          hinv_Cm.const_mul _
        simpa using ((h1.add h2).add h3).add h4
      have h := Real.continuous_sqrt.continuousAt.tendsto.comp hinside
      rw [Real.sqrt_one] at h
      refine h.congr' ?_
      filter_upwards [hCm_top.eventually (eventually_gt_atTop (0 : ℝ))] with r hcm
      dsimp only [Function.comp_apply]
      have hcm_ne : Cm_of r ≠ 0 := ne_of_gt hcm
      have hdiv_eq : (1 - Cp_of r / Cm_of r + 1 / Cm_of r) ^ 2 +
          4 * η * (3 - 2 * η) * (Cp_of r / Cm_of r) +
          8 * η * (nbar + 1) * (Cp_of r / Cm_of r) * (1 / Cm_of r) +
          4 * nbar * η * (1 / Cm_of r) =
          offResRedDisc η (Cm_of r) (Cp_of r) nbar / Cm_of r ^ 2 := by
        unfold offResRedDisc; field_simp [hcm_ne]
      rw [hdiv_eq, Real.sqrt_div (by unfold offResRedDisc; positivity), Real.sqrt_sq (le_of_lt hcm)]
    constructor
    · -- V^E_{xx}(r) → (1 - η) / η (Eq. (130))
      have hnum : Tendsto (fun r =>
          1 / Cm_of r - (1 - η) * (Cp_of r / Cm_of r) + (1 - 2 * η) +
          Real.sqrt (offResBlueDisc η (Cm_of r) (Cp_of r) nbar) / Cm_of r) atTop
          (𝓝 (0 - (1 - η) * 0 + (1 - 2 * η) + 1)) :=
        ((hinv_Cm.sub (hCp_over_Cm.const_mul (1 - η))).add tendsto_const_nhds).add hsq_s
      have hden : Tendsto (fun r => η * (2 + Cp_of r / Cm_of r)) atTop (𝓝 (η * (2 + 0))) :=
        (tendsto_const_nhds.add hCp_over_Cm).const_mul η
      have hquot := hnum.div hden (by positivity)
      have hval : (0 - (1 - η) * 0 + (1 - 2 * η) + 1) / (η * (2 + 0)) = (1 - η) / η := by
        field_simp [hηne]; ring
      rw [hval] at hquot
      refine hquot.congr' ?_
      filter_upwards [hCm_top.eventually (eventually_gt_atTop (0 : ℝ))] with r hcm
      simp only [Pi.div_apply]
      have hcm_ne : Cm_of r ≠ 0 := ne_of_gt hcm
      have hcp_nn : 0 ≤ Cp_of r := by dsimp only [Cp_of]; positivity
      have hd1 : η * (2 + Cp_of r / Cm_of r) ≠ 0 := by positivity
      have hd2 : η * (2 * Cm_of r + Cp_of r) ≠ 0 := by positivity
      unfold offResBlueRetroVxx
      set R := Real.sqrt (offResBlueDisc η (Cm_of r) (Cp_of r) nbar)
      field_simp [hcm_ne, hd1, hd2]
    · -- V^ρ_{xx}(r) → 1 (p. 18)
      have hnum : Tendsto (fun r =>
          -(1 / Cm_of r) - (1 - η) + (1 - 2 * η) * (Cp_of r / Cm_of r) +
          Real.sqrt (offResRedDisc η (Cm_of r) (Cp_of r) nbar) / Cm_of r) atTop
          (𝓝 (-0 - (1 - η) + (1 - 2 * η) * 0 + 1)) :=
        ((hinv_Cm.neg.sub tendsto_const_nhds).add (hCp_over_Cm.const_mul (1 - 2 * η))).add hsq_r
      have hden : Tendsto (fun r => η * (1 + 2 * (Cp_of r / Cm_of r))) atTop (𝓝 (η * (1 + 2 * 0))) :=
        (tendsto_const_nhds.add (hCp_over_Cm.const_mul 2)).const_mul η
      have hquot := hnum.div hden (by positivity)
      have hval : (-0 - (1 - η) + (1 - 2 * η) * 0 + 1) / (η * (1 + 2 * 0)) = 1 := by
        field_simp [hηne]; ring
      rw [hval] at hquot
      refine hquot.congr' ?_
      filter_upwards [hCm_top.eventually (eventually_gt_atTop (0 : ℝ))] with r hcm
      simp only [Pi.div_apply]
      have hcm_ne : Cm_of r ≠ 0 := ne_of_gt hcm
      have hcp_nn : 0 ≤ Cp_of r := by dsimp only [Cp_of]; positivity
      have hd1 : η * (1 + 2 * (Cp_of r / Cm_of r)) ≠ 0 := by positivity
      have hd2 : η * (Cm_of r + 2 * Cp_of r) ≠ 0 := by positivity
      unfold offResRedFilteredVxx
      set R := Real.sqrt (offResRedDisc η (Cm_of r) (Cp_of r) nbar)
      field_simp [hcm_ne, hd1, hd2]

/-! ### Section 5: Confirmed Source Errata Witnesses (`e001`–`e004`) -/

/-- Confirmed counterexample `e001` (Sec. III.C, PDF p. 7, Eqs. (41) & (43)):
1. Printed Eq. (43) writes `M_E V_E + V_E M_Eᵀ + D - 2 V_E Aᵀ A V_E` with a minus sign instead
   of `+ 2 V_E Aᵀ A V_E` (compare Eq. (20) & App. C.7 Eq. (C76)), producing `-6 V_E Aᵀ A V_E`
   instead of `-2 V_E Aᵀ A V_E`. On the decaying cavity (`Γ = 1, η = 1/2, V^E_{xx} = 1`), repaired
   Eq. (43) gives residual `0` while printed Eq. (43) gives `-1 ≠ 0`; on resonant optomechanics
   (`γ = 1, C = 1, η = 1, n̄ = 0`), repaired Eq. (43) gives `0` while printed Eq. (43) is strictly `< 0`;
2. Printed Eq. (41) prints a spurious factor `2` in `(2 V_E Aᵀ + σ Bᵀ) dY` vs `(V_E Aᵀ + σ Bᵀ) dY`
   in Eq. (46) and Eq. (C75) (`V_E = 2 κ_E^{(2)}`), differing whenever `V_E Aᵀ ≠ 0`. -/
public theorem erratum_e001_eq43_riccati_sign_and_eq41_factor :
    -- 1. Decaying cavity Γ=1, η=1/2, V^E = diag(1, 2): repaired = 0, printed Eq. (43) = -1 ≠ 0
    (let Q : Matrix (Fin 2) (Fin 2) ℝ := (-(1 / 2 : ℝ)) • 1
     let Δ : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
     let A : Matrix (Fin 1) (Fin 2) ℝ := !![1 / 2, 0]
     let B : Matrix (Fin 1) (Fin 2) ℝ := !![0, 1 / 2]
     let V : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 2]
     (backwardRiccatiRHS Q symp2 Δ A B V) 0 0 = 0 ∧
     (backwardRiccatiRHSPrintedEq43 Q symp2 Δ A B V) 0 0 = -1) ∧
    -- 2. Resonant optomechanics γ=1, C=1, η=1, n̄=0: repaired = 0, printed Eq. (43) < 0
    (let Q : Matrix (Fin 2) (Fin 2) ℝ := (-(1 / 2 : ℝ)) • 1
     let Δ : Matrix (Fin 2) (Fin 2) ℝ := (3 / 2 : ℝ) • 1
     let A : Matrix (Fin 2) (Fin 2) ℝ := 1
     let B : Matrix (Fin 2) (Fin 2) ℝ := 0
     let VE := resonantRetrodictedVar 1 1 0
     (backwardRiccatiRHS Q symp2 Δ A B (VE • 1)) 0 0 = 0 ∧
     (backwardRiccatiRHSPrintedEq43 Q symp2 Δ A B (VE • 1)) 0 0 < 0) ∧
    -- 3. Printed Eq. (41) factor 2 differs from Eq. (46)/(C75) on V_E = I_2, A = I_2, B = 0
    (((2 : ℝ) • ((1 : Matrix (Fin 2) (Fin 2) ℝ) * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ)) ≠
      (1 : Matrix (Fin 2) (Fin 2) ℝ) * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro Q Δ A B V
    constructor <;>
      · simp only [backwardRiccatiRHS, backwardRiccatiRHSPrintedEq43, backwardDrift, diffusionMat,
          Q, symp2, Δ, A, B, V, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
          Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Fin.sum_univ_two, Fin.sum_univ_one, smul_eq_mul, Fin.isValue, ↓reduceIte, zero_ne_one,
          one_ne_zero]
        norm_num
  · intro Q Δ A B VE
    have hres := (resonant_optomech_exact_variances_and_excess_eq85_eq93 1 1 1 0
      zero_lt_one zero_lt_one le_rfl zero_lt_one le_rfl).1
    have hVE_pos : 0 < VE := lt_of_lt_of_le zero_lt_one (le_of_lt (lt_of_le_of_lt hres.2.2.1 hres.2.2.2))
    have h0 : (backwardRiccatiRHS Q symp2 Δ A B (VE • 1)) 0 0 = 0 := by
      have hmat := hres.2.1
      have hQ : (-(1 / 2 : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = (-(1 / 2 : ℝ)) • 1 := rfl
      have hΔ : (1 * 1 + 1 * (2 * 0 + 1) / 2 : ℝ) = 3 / 2 := by norm_num
      have hA : Real.sqrt (1 * (1 * 1)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by simp
      dsimp only [Q, Δ, A, B, VE]
      rw [← hΔ] at *
      have hEntry := congrFun (congrFun hmat 0) 0
      simpa [hΔ, hA] using hEntry
    refine ⟨h0, ?_⟩
    have hdiff : (backwardRiccatiRHSPrintedEq43 Q symp2 Δ A B (VE • 1)) 0 0 =
        (backwardRiccatiRHS Q symp2 Δ A B (VE • 1)) 0 0 - 4 * VE ^ 2 := by
      simp only [backwardRiccatiRHSPrintedEq43, backwardRiccatiRHS, backwardDrift, diffusionMat,
        Q, symp2, Δ, A, B, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
        Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Matrix.zero_apply,
        Fin.sum_univ_two, smul_eq_mul, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
      ring
    rw [hdiff, h0]; nlinarith
  · intro h
    have := congrFun (congrFun h 0) 0
    norm_num at this

/-- Confirmed counterexample `e002` (Sec. IV.A.2 Eq. (59) & Sec. V.D Eqs. (88), (94)):
1. Printed Eq. (59) integrates the measurement current with kernel `exp(-Γ(t_1 - τ)/2)` instead
   of the true backward Green's function `exp(-Γ(τ - t)/2)` of Eq. (58). On the non-constant
   linear signal `y(τ) = τ` with `Γ = 2, t_1 = 1, x_1 = 0`, the printed expression
   `xPr(t) = ∫_t^1 exp(-(1 - τ)) τ dτ` has `-dxPr/dt (0) = 0`, whereas Eq. (58) requires
   `-xPr(0) + y(0) = -xPr(0) < 0`;
2. In Eqs. (88) and (94), `λ_ρ = λ_E < 0` (Eq. (86)), so the printed filter functions
   `f_ρ(t) = √(η Γ) V^ρ_∞ exp(-λ_ρ t)` and `f_E(t) = √(η Γ) V^E_∞ exp(-λ_E t)` diverge to `+∞`
   as `t → +∞` instead of decaying to `0` as `exp(λ_ρ t)` (Eq. (87)). -/
public theorem erratum_e002_eq59_kernel_and_eq88_eq94_exponent :
    -- 1. Printed Eq. (59) kernel exp(-(t_1 - τ)) fails Eq. (58) on linear signal y(τ) = τ at t = 0, t_1 = 1
    (let xPr : ℝ → ℝ := fun t => ∫ τ in t..(1 : ℝ), Real.exp (-(1 - τ)) * τ
     HasDerivAt xPr 0 0 ∧ -xPr 0 + (0 : ℝ) < 0) ∧
    -- 2. Printed Eqs. (88), (94) with exp(-λ t) diverge to +∞ because λ < 0 (Eq. (86))
    (∀ γ η C nbar : ℝ, 0 < γ → 0 < η → η ≤ 1 → 0 < C → 0 ≤ nbar →
      let lam := resonantDriftEigenvalue γ η C nbar
      Tendsto (fun t => Real.sqrt (η * (C * γ)) * resonantFilteredVar η C nbar * Real.exp (-lam * t))
        atTop atTop ∧
      Tendsto (fun t => Real.sqrt (η * (C * γ)) * resonantRetrodictedVar η C nbar * Real.exp (-lam * t))
        atTop atTop) := by
  constructor
  · intro xPr
    have hg : Continuous (fun τ : ℝ => Real.exp (-(1 - τ)) * τ) :=
      (Real.continuous_exp.comp (continuous_const.sub continuous_id).neg).mul continuous_id
    have hd : HasDerivAt xPr (-(Real.exp (-(1 - 0)) * 0)) 0 :=
      intervalIntegral.integral_hasDerivAt_left (hg.intervalIntegrable 0 1)
        (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
    simp only [mul_zero, neg_zero] at hd
    have hpos : 0 < xPr 0 := by
      dsimp only [xPr]
      refine intervalIntegral.integral_pos (by norm_num : (0 : ℝ) < 1) hg.continuousOn
        (fun τ hτ => mul_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt hτ.1))
        ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by positivity⟩
    exact ⟨hd, by linarith⟩
  · intro γ η C nbar hγ hη0 hη1 hC hn lam
    have hres := resonant_optomech_exact_variances_and_excess_eq85_eq93 γ η C nbar hγ hη0 hη1 hC hn
    have hVρ_pos : 0 < resonantFilteredVar η C nbar := lt_of_lt_of_le zero_lt_one hres.1.2.2.1
    have hVE_pos : 0 < resonantRetrodictedVar η C nbar := lt_trans hVρ_pos hres.1.2.2.2
    have hneg_lam : 0 < -lam := neg_pos.mpr hres.2.2.1.2.2.1
    have hexp_top : Tendsto (fun t => Real.exp (-lam * t)) atTop atTop :=
      Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hneg_lam)
    exact ⟨hexp_top.const_mul_atTop (by positivity), hexp_top.const_mul_atTop (by positivity)⟩

/-- Confirmed counterexample `e003` (Sec. V.E.1–V.E.2, PDF pp. 15–16, Eqs. (98) & (110)):
Both printed coarse-grained sideband master equations omit `1/√2` on the two oscillating Wiener
increments `dW_{c,2}, dW_{s,2}`:
1. Literally as printed (`C_1 = √(ηΓ) a, C_2 = -i√(ηΓ) a, C_3 = √(ηΓ) a†`),
   `C_1† C_1 + C_2† C_2 + C_3† C_3 = (2 η Γ) a† a + (η Γ) a a†`, violating the completely-positive
   information bound `∑ L_j† L_j - ∑ C_k† C_k ≥ 0` (p. 3) on `a† a` for every `η > 1/2` (`(1 - 2η) Γ < 0`);
2. The literal printed matrices `A_lit, B_lit` without `1/√2` fail to annihilate the paper's own
   steady-state variances Eqs. (99)–(100) and Eqs. (116)–(117) (strictly nonzero residuals at
   `γ = 1, C = 1, η = 1, n̄ = 0`). -/
public theorem erratum_e003_eq98_eq110_missing_sqrt2_factor :
    -- 1. CP bound violation on a† a for every η > 1/2, Γ > 0
    (∀ Γ η : ℝ, 0 < Γ → (1 / 2 : ℝ) < η →
      let a : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
      let c : ℂ := ((Real.sqrt (η * Γ) : ℝ) : ℂ)
      let C1 := c • a
      let C2 := (-Complex.I * c) • a
      let C3 := c • aᴴ
      (((Γ : ℂ) • (aᴴ * a + a * aᴴ)) - (C1ᴴ * C1 + C2ᴴ * C2 + C3ᴴ * C3)) 1 1 =
        (((1 - 2 * η) * Γ : ℝ) : ℂ) ∧
      (1 - 2 * η) * Γ < 0) ∧
    -- 2. Literal printed Eq. (98) fails Eq. (99)/(100) at γ=1, C=1, η=1, n̄=0
    (let Q := sidebandQ 1 1 1
     let Δ := sidebandDelta 1 1 1 0
     let A_lit : Matrix (Fin 3) (Fin 2) ℝ :=
       !![Real.sqrt (1 / 2), 0; 0, Real.sqrt (1 / 2); Real.sqrt (1 / 2), 0]
     let B_lit : Matrix (Fin 3) (Fin 2) ℝ :=
       !![0, Real.sqrt (1 / 2); -Real.sqrt (1 / 2), 0; 0, -Real.sqrt (1 / 2)]
     (forwardRiccatiRHS Q symp2 Δ A_lit B_lit
       !![redFilteredVxx 1 1 0, 0; 0, redFilteredVpp 1 1 0]) 1 1 ≠ 0) := by
  constructor
  · intro Γ η hΓ hη a c C1 C2 C3
    have hc : c * c = ((η * Γ : ℝ) : ℂ) := by
      dsimp only [c]; exact_mod_cast (by rw [← sq]; exact Real.sq_sqrt (by positivity))
    have hs1 : star c = c := by dsimp only [c]; rw [Complex.star_def, Complex.conj_ofReal]
    have hs2 : star (-Complex.I * c) = Complex.I * c := by
      dsimp only [c]; rw [star_mul', Complex.star_def, Complex.conj_ofReal, map_neg, Complex.conj_I]; ring
    have hI : Complex.I * c * (-Complex.I * c) = ((η * Γ : ℝ) : ℂ) := by
      calc Complex.I * c * (-Complex.I * c) = -(Complex.I * Complex.I) * (c * c) := by ring
        _ = ((η * Γ : ℝ) : ℂ) := by rw [Complex.I_mul_I, hc]; ring
    refine ⟨?_, by nlinarith⟩
    dsimp only [C1, C2, C3]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_apply,
      hs1, hs2, Fin.sum_univ_two, a, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, smul_eq_mul, Fin.isValue, star_zero, star_one, mul_zero,
      mul_one, add_zero]
    have hterm : c * c + Complex.I * c * (-Complex.I * c) = ((2 * η * Γ : ℝ) : ℂ) := by
      rw [hc, hI]; push_cast; ring
    calc (Γ : ℂ) - (c * c + Complex.I * c * (-Complex.I * c))
        = (Γ : ℂ) - ((2 * η * Γ : ℝ) : ℂ) := by rw [hterm]
      _ = (((1 - 2 * η) * Γ : ℝ) : ℂ) := by push_cast; ring
  · intro Q Δ A_lit B_lit
    have hsq : Real.sqrt (1 / 2) * Real.sqrt (1 / 2) = 1 / 2 := by
      rw [← sq]; exact Real.sq_sqrt (by norm_num)
    have hVpp : redFilteredVpp 1 1 0 = Real.sqrt 5 := by
      unfold redFilteredVpp; norm_num
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hval : (forwardRiccatiRHS Q symp2 Δ A_lit B_lit
        !![redFilteredVxx 1 1 0, 0; 0, redFilteredVpp 1 1 0]) 1 1 =
        Real.sqrt 5 - 3 := by
      rw [hVpp]
      simp only [forwardRiccatiRHS, forwardDrift, diffusionMat, Q, symp2, Δ, A_lit, B_lit,
        sidebandQ, sidebandDelta, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, Matrix.cons_val_fin_one, Fin.sum_univ_two, Fin.sum_univ_three,
        smul_eq_mul, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
      linear_combination (4 * Real.sqrt 5 - 2 - 2 * Real.sqrt 5 ^ 2) * hsq - h5
    rw [hval]
    have h5lt : Real.sqrt 5 < 3 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith

/-- Confirmed counterexample `e004` (Sec. V.E.2, PDF pp. 16–17, Eqs. (113)–(114)):
Both printed large-`C, n̄ ≫ 1` approximations for the blue-sideband filtered state,
- printed Eq. (113): `V^ρ_{xx, printed} = (1/3) √(((3 - 2η) C_q + 3)/(η C_q)) + 1/6`,
- printed Eq. (114): `V^ρ_{pp, printed} = √((C_q + 1)/(η C_q)) - 1/2`,
equal EXACTLY `1/2` of the true limits of Eqs. (111)–(112). As `η = 1, C_q → ∞`, they converge to
`(1/2, 1/2)` instead of `(1, 1)` (contradicting Eq. (115)) and violate the Heisenberg uncertainty
relation `V_{xx} V_{pp} ≥ 1` (`(1/2) · (1/2) = 1/4 < 1`, and already at `η = 1, C_q = 10`!). -/
public theorem erratum_e004_eq113_eq114_half_factor_heisenberg :
    let Vxx_pr : ℝ → ℝ → ℝ := fun η Cq => (1 / 3) * Real.sqrt (((3 - 2 * η) * Cq + 3) / (η * Cq)) + 1 / 6
    let Vpp_pr : ℝ → ℝ → ℝ := fun η Cq => Real.sqrt ((Cq + 1) / (η * Cq)) - 1 / 2
    let Vxx_true : ℝ → ℝ → ℝ := fun η Cq => (2 / 3) * Real.sqrt (((3 - 2 * η) * Cq + 3) / (η * Cq)) + 1 / 3
    let Vpp_true : ℝ → ℝ → ℝ := fun η Cq => 2 * Real.sqrt ((Cq + 1) / (η * Cq)) - 1
    -- 1. Exact factor-of-1/2 error everywhere
    (∀ η Cq : ℝ, Vxx_pr η Cq = (1 / 2) * Vxx_true η Cq ∧ Vpp_pr η Cq = (1 / 2) * Vpp_true η Cq) ∧
    -- 2. Ideal limit η = 1, C_q → ∞ converges to (1/2, 1/2) ≠ (1, 1) with product 1/4 < 1
    (Tendsto (fun Cq => Vxx_pr 1 Cq) atTop (𝓝 (1 / 2)) ∧
     Tendsto (fun Cq => Vpp_pr 1 Cq) atTop (𝓝 (1 / 2)) ∧
     Tendsto (fun Cq => Vxx_pr 1 Cq * Vpp_pr 1 Cq) atTop (𝓝 (1 / 4))) ∧
    -- 3. Concrete Heisenberg violation at η = 1, C_q = 10: Vxx_pr * Vpp_pr < 1
    (Vxx_pr 1 10 * Vpp_pr 1 10 < 1) := by
  intro Vxx_pr Vpp_pr Vxx_true Vpp_true
  have hhalf : ∀ η Cq : ℝ, Vxx_pr η Cq = (1 / 2) * Vxx_true η Cq ∧ Vpp_pr η Cq = (1 / 2) * Vpp_true η Cq :=
    fun η Cq => ⟨by dsimp only [Vxx_pr, Vxx_true]; ring, by dsimp only [Vpp_pr, Vpp_true]; ring⟩
  have hid := (blue_sideband_exact_variances_and_limits_eq111_eq121 1 1 1 0
    zero_lt_one zero_lt_one le_rfl zero_lt_one le_rfl).2.2.2
  have hx_lim : Tendsto (fun Cq => Vxx_pr 1 Cq) atTop (𝓝 (1 / 2)) := by
    have h := hid.1.const_mul (1 / 2)
    rw [show (1 / 2 : ℝ) * 1 = 1 / 2 by norm_num] at h
    exact h.congr fun Cq => (hhalf 1 Cq).1.symm
  have hp_lim : Tendsto (fun Cq => Vpp_pr 1 Cq) atTop (𝓝 (1 / 2)) := by
    have h := hid.2.1.const_mul (1 / 2)
    rw [show (1 / 2 : ℝ) * 1 = 1 / 2 by norm_num] at h
    exact h.congr fun Cq => (hhalf 1 Cq).2.symm
  have hprod : Tendsto (fun Cq => Vxx_pr 1 Cq * Vpp_pr 1 Cq) atTop (𝓝 (1 / 4)) := by
    convert hx_lim.mul hp_lim using 2; norm_num
  refine ⟨hhalf, ⟨hx_lim, hp_lim, hprod⟩, ?_⟩
  dsimp only [Vxx_pr, Vpp_pr]
  have h1 : Real.sqrt (((3 - 2 * 1) * 10 + 3) / (1 * 10)) < 6 / 5 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h2 : Real.sqrt ((10 + 1) / (1 * 10)) < 11 / 10 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h1_nn : 0 ≤ Real.sqrt (((3 - 2 * 1) * 10 + 3) / (1 * 10)) := Real.sqrt_nonneg _
  have h2_nn : 0 ≤ Real.sqrt ((10 + 1) / (1 * 10)) := Real.sqrt_nonneg _
  nlinarith

end QatlibQuantumMeasurement.Papers.GaussRetro23

end
