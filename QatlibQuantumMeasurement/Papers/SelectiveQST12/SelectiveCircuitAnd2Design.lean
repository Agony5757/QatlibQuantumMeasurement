module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import QatlibQuantumMeasurement.Papers.SelectiveQST12.SelectiveTomography

/-!
# Selective and Efficient Quantum State & Process Tomography: Exact Circuits, Hoeffding Concentration, Choi–Jamiolkowski Isomorphism, and Complex 2-Design Averages

Completes the formalization of Ariel Bendersky and Juan Pablo Paz,
*Selective and Efficient Quantum State Tomography and its Application to Quantum Process Tomography*
(arXiv:1211.2983v1):

* **Section 1**: Exact unitary simulation of the Fig. 2 SEQST quantum circuit (`H_anc` followed by
  filled-control `V_a†` and open-control `V_b†`), deriving repaired Eqs. (11)–(12) with standard
  Pauli matrices `σ_x, σ_y` and the exact 3-outcome (`+1, -1, 0`) Born measurement probabilities.
* **Section 2**: Full proof of Hoeffding's Lemma on `[-1, 1]` and genuine finite-sample i.i.d.
  two-sided Hoeffding concentration over `M` experimental runs, establishing the repaired
  dimension-free sample complexity `M ≥ 2 ln(2 / (1 - p)) / ε²` (repaired Eq. (13)).
* **Section 3**: Concrete Choi–Jamiolkowski isomorphism `ρ_ℰ = (ℰ ⊗ I)(|I⟩⟨I|)` (Eqs. (3)–(8),
  (14)), `χ`-matrix Hermiticity/trace-preservation/complete-positivity correspondences, Bell-basis
  orthonormality, exact Fig. 3 SEQST+AAPT QPT circuit simulation, and explicit `O(f(n))` and
  `O(n)` elementary gate and ancilla-qubit counts.
* **Section 4**: Exact simulation of the Fig. 4 SEQPT circuit, complex projective 2-design
  second-moment identity `𝔼[|ψ⟩⟨ψ| ⊗ |ψ⟩⟨ψ|] = (I + S) / (D(D + 1))`, exact derivation of
  Eqs. (15)–(16), and explicit verification that the 6 qubit Pauli eigenstates form a 2-design.
* **Section 5**: Formal witnesses for confirmed source errata `e001` (Eqs. (11)–(12) misprinting
  `χ_{ab}` for `α_{ab}`) and `e002` (Eq. (13) printing `2 ln(2 / p) / ε²` while calling `p` the
  probability of success instead of failure probability `1 - p`).
-/

open scoped Matrix ComplexOrder

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.SelectiveQST12

/-! ### Section 1: Exact Unitary Simulation of the Fig. 2 SEQST Circuit (Repaired Eqs. (11)–(12)) -/

/-- Standard Pauli `σ_x = !![0, 1; 1, 0]`. -/
public def stdSigmaX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- Standard Pauli `σ_y = !![0, -i; i, 0]` (yielding `+Im α_{ab}` directly in Fig. 2). -/
public def stdSigmaY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]

/-- Standard Pauli `σ_z = !![1, 0; 0, -1]`. -/
public def stdSigmaZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- Single-qubit Hadamard gate `H = (1/√2) !![1, 1; 1, -1]`. -/
public noncomputable def hadamardMat : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • !![1, 1; 1, -1]

/-- Helper identity `(1/√2)² = 1/2` in `ℂ`. -/
private theorem inv_sqrt_two_mul_self :
    (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (1 / 2 : ℂ) := by
  have hR : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hC : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
    exact_mod_cast hR
  simpa [Complex.ofReal_inv] using hC

/-- The Hadamard gate is Hermitian and unitary (`Hᴴ = H`, `H * Hᴴ = 1`, `Hᴴ * H = 1`). -/
public theorem hadamardMat_unitary :
    hadamardMatᴴ = hadamardMat ∧
    hadamardMat * hadamardMatᴴ = 1 ∧
    hadamardMatᴴ * hadamardMat = 1 := by
  have hH : hadamardMatᴴ = hadamardMat := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hadamardMat]
  have hmul : hadamardMat * hadamardMat = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hadamardMat, Matrix.mul_apply, Fin.sum_univ_two, inv_sqrt_two_mul_self] <;>
      ring
  exact ⟨hH, by rw [hH, hmul], by rw [hH, hmul]⟩

/-- Ancilla `|0⟩⟨0|` initial state projector. -/
public def ket0Ancilla : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]

/-- Pure-state rank-1 projector `|ψ⟩⟨ψ|` for any vector `ψ : ι → ℂ`. -/
public def projState {ι : Type*} (ψ : ι → ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => ψ i * star (ψ j)

/-- Filled-control gate `|0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ U` on `ℂ²_anc ⊗ ℂ^D_sys`. -/
public def ctrl1Op {ι : Type*} [DecidableEq ι] (U : Matrix ι ι ℂ) :
    Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ :=
  Matrix.of fun p q =>
    if p.1 = q.1 then
      if p.1 = 0 then (if p.2 = q.2 then 1 else 0) else U p.2 q.2
    else 0

/-- Open-control gate `|0⟩⟨0| ⊗ U + |1⟩⟨1| ⊗ I` on `ℂ²_anc ⊗ ℂ^D_sys`. -/
public def ctrl0Op {ι : Type*} [DecidableEq ι] (U : Matrix ι ι ℂ) :
    Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ :=
  Matrix.of fun p q =>
    if p.1 = q.1 then
      if p.1 = 0 then U p.2 q.2 else (if p.2 = q.2 then 1 else 0)
    else 0

/-- Hadamard gate on the ancilla tensored with identity on the system: `H ⊗ I`. -/
public noncomputable def ancHadamard {ι : Type*} [DecidableEq ι] :
    Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ :=
  Matrix.kroneckerMap (· * ·) hadamardMat (1 : Matrix ι ι ℂ)

/-- Full unitary operator of the Fig. 2 SEQST circuit:
`U_SEQST(V_a, V_b) = (open-ctrl V_b†) · (filled-ctrl V_a†) · (H ⊗ I)`. -/
public noncomputable def seqstCircuitUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Va Vb : Matrix ι ι ℂ) : Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ :=
  ctrl0Op Vbᴴ * ctrl1Op Vaᴴ * ancHadamard

/-- Block-matrix evaluation of `seqstCircuitUnitary Va Vb`: row `0` applies `(1/√2) V_b†` to both
ancilla inputs, and row `1` applies `(1/√2) V_a†` to `|0⟩` and `-(1/√2) V_a†` to `|1⟩`. -/
private theorem seqstCircuitUnitary_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Va Vb : Matrix ι ι ℂ) (p q : Fin 2 × ι) :
    seqstCircuitUnitary Va Vb p q =
      hadamardMat p.1 q.1 * (if p.1 = 0 then Vbᴴ p.2 q.2 else Vaᴴ p.2 q.2) := by
  unfold seqstCircuitUnitary ctrl0Op ctrl1Op ancHadamard
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [Fintype.sum_prod_type]
  have h1 : ∀ a : Fin 2, ∀ b : ι,
      (∑ x : Fin 2 × ι,
        (if p.1 = x.1 then if p.1 = 0 then Vbᴴ p.2 x.2 else if p.2 = x.2 then 1 else 0 else 0) *
        (if x.1 = a then if x.1 = 0 then if x.2 = b then 1 else 0 else Vaᴴ x.2 b else 0)) =
      if p.1 = a then (if p.1 = 0 then Vbᴴ p.2 b else Vaᴴ p.2 b) else 0 := by
    intro a b
    rw [Fintype.sum_prod_type]
    by_cases hpa : p.1 = a
    · subst hpa
      have hsum : ∀ x1 : Fin 2,
          (∑ x2 : ι,
            (if p.1 = x1 then if p.1 = 0 then Vbᴴ p.2 x2 else if p.2 = x2 then 1 else 0 else 0) *
            (if x1 = p.1 then if x1 = 0 then if x2 = b then 1 else 0 else Vaᴴ x2 b else 0)) =
          if x1 = p.1 then (if p.1 = 0 then Vbᴴ p.2 b else Vaᴴ p.2 b) else 0 := by
        intro x1
        by_cases hx : x1 = p.1
        · subst hx
          by_cases h0 : p.1 = 0
          · simp [h0]
          · simp [h0]
        · have hx' : p.1 ≠ x1 := Ne.symm hx
          simp [hx, hx']
      simp_rw [hsum]
      simp
    · simp only [hpa, ↓reduceIte]
      refine Finset.sum_eq_zero fun x1 _ => Finset.sum_eq_zero fun x2 _ => ?_
      by_cases h1' : p.1 = x1
      · have h2' : x1 ≠ a := h1' ▸ hpa
        simp [h1', h2']
      · simp [h1']
  simp_rw [h1]
  have h2 : ∀ a : Fin 2,
      (∑ b : ι, (if p.1 = a then if p.1 = 0 then Vbᴴ p.2 b else Vaᴴ p.2 b else 0) *
        (hadamardMat a q.1 * if b = q.2 then 1 else 0)) =
      if p.1 = a then hadamardMat p.1 q.1 * (if p.1 = 0 then Vbᴴ p.2 q.2 else Vaᴴ p.2 q.2) else 0 := by
    intro a
    by_cases hpa : p.1 = a
    · subst hpa
      simp only [↓reduceIte]
      have hterm : ∀ b : ι,
          (if p.1 = 0 then Vbᴴ p.2 b else Vaᴴ p.2 b) * (hadamardMat p.1 q.1 * if b = q.2 then 1 else 0) =
          if b = q.2 then hadamardMat p.1 q.1 * (if p.1 = 0 then Vbᴴ p.2 q.2 else Vaᴴ p.2 q.2) else 0 := by
        intro b
        by_cases hbq : b = q.2
        · subst hbq; simp [mul_comm]
        · simp [hbq]
      simp_rw [hterm]; simp
    · simp [hpa]
  simp_rw [h2]; simp

/-- Unitarity of the Fig. 2 SEQST circuit whenever `V_a` and `V_b` are unitary. -/
public theorem seqstCircuitUnitary_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Va Vb : Matrix ι ι ℂ}
    (hVaL : Vaᴴ * Va = 1) (hVaR : Va * Vaᴴ = 1)
    (hVbL : Vbᴴ * Vb = 1) (hVbR : Vb * Vbᴴ = 1) :
    seqstCircuitUnitary Va Vb * (seqstCircuitUnitary Va Vb)ᴴ = 1 ∧
    (seqstCircuitUnitary Va Vb)ᴴ * seqstCircuitUnitary Va Vb = 1 := by
  have hHU := hadamardMat_unitary
  constructor
  · ext p q
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp_rw [Matrix.conjTranspose_apply]
    simp only [seqstCircuitUnitary_apply]
    rw [Fintype.sum_prod_type]
    dsimp only
    have hsum1 : ∀ x1 : Fin 2,
        (∑ x2 : ι,
          hadamardMat p.1 x1 * (if p.1 = 0 then Vbᴴ p.2 x2 else Vaᴴ p.2 x2) *
          star (hadamardMat q.1 x1 * (if q.1 = 0 then Vbᴴ q.2 x2 else Vaᴴ q.2 x2))) =
        (hadamardMat p.1 x1 * star (hadamardMat q.1 x1)) *
          ∑ x2 : ι, (if p.1 = 0 then Vbᴴ p.2 x2 else Vaᴴ p.2 x2) *
            star (if q.1 = 0 then Vbᴴ q.2 x2 else Vaᴴ q.2 x2) := fun x1 => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x2 _ => by simp only [star_mul']; ring
    rw [Finset.sum_congr rfl fun x1 _ => hsum1 x1]
    rw [← Finset.sum_mul]
    have hH : ∑ x1 : Fin 2, hadamardMat p.1 x1 * star (hadamardMat q.1 x1) =
        if p.1 = q.1 then 1 else 0 := by
      have hij := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M p.1 q.1) hHU.2.1
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hij
    rw [hH]
    by_cases hpq1 : p.1 = q.1
    · simp only [hpq1, ↓reduceIte, one_mul]
      have hite : (if p = q then (1 : ℂ) else 0) = if p.2 = q.2 then 1 else 0 := by
        by_cases hpq2 : p.2 = q.2
        · have hpq : p = q := Prod.ext hpq1 hpq2; simp [hpq]
        · have hpq : p ≠ q := fun h => hpq2 (congrArg Prod.snd h); simp [hpq, hpq2]
      rw [hite]
      by_cases h0 : p.1 = 0
      · have hq0 : q.1 = 0 := hpq1 ▸ h0
        simp only [hq0, ↓reduceIte]
        have hij := congrArg (fun M : Matrix ι ι ℂ => M p.2 q.2) hVbL
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hij
      · have hq0 : q.1 ≠ 0 := hpq1 ▸ h0
        simp only [hq0, ↓reduceIte]
        have hij := congrArg (fun M : Matrix ι ι ℂ => M p.2 q.2) hVaL
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hij
    · have hpq : p ≠ q := fun h => hpq1 (congrArg Prod.fst h)
      simp [hpq1, hpq]
  · ext p q
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp_rw [Matrix.conjTranspose_apply]
    simp only [seqstCircuitUnitary_apply]
    rw [Fintype.sum_prod_type]
    dsimp only
    have hsum1 : ∀ x1 : Fin 2,
        (∑ x2 : ι,
          star (hadamardMat x1 p.1 * (if x1 = 0 then Vbᴴ x2 p.2 else Vaᴴ x2 p.2)) *
          (hadamardMat x1 q.1 * (if x1 = 0 then Vbᴴ x2 q.2 else Vaᴴ x2 q.2))) =
        (star (hadamardMat x1 p.1) * hadamardMat x1 q.1) *
          if p.2 = q.2 then 1 else 0 := by
      intro x1
      have hfac : (∑ x2 : ι,
          star (hadamardMat x1 p.1 * (if x1 = 0 then Vbᴴ x2 p.2 else Vaᴴ x2 p.2)) *
          (hadamardMat x1 q.1 * (if x1 = 0 then Vbᴴ x2 q.2 else Vaᴴ x2 q.2))) =
          (star (hadamardMat x1 p.1) * hadamardMat x1 q.1) *
            ∑ x2 : ι, star (if x1 = 0 then Vbᴴ x2 p.2 else Vaᴴ x2 p.2) *
              (if x1 = 0 then Vbᴴ x2 q.2 else Vaᴴ x2 q.2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x2 _ => by simp only [star_mul']; ring
      rw [hfac]
      congr 1
      by_cases h0 : x1 = 0
      · simp only [h0, ↓reduceIte]
        have hij := congrArg (fun M : Matrix ι ι ℂ => M p.2 q.2) hVbR
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hij
      · simp only [h0, ↓reduceIte]
        have hij := congrArg (fun M : Matrix ι ι ℂ => M p.2 q.2) hVaR
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hij
    rw [Finset.sum_congr rfl fun x1 _ => hsum1 x1]
    rw [← Finset.sum_mul]
    have hH : ∑ x1 : Fin 2, star (hadamardMat x1 p.1) * hadamardMat x1 q.1 =
        if p.1 = q.1 then 1 else 0 := by
      have hij := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M p.1 q.1) hHU.2.2
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hij
    rw [hH]
    by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2
    · have hpq : p = q := Prod.ext h1 h2
      simp [hpq]
    · have hpq : p ≠ q := fun h => h2 (congrArg Prod.snd h)
      simp [h1, h2, hpq]
    · have hpq : p ≠ q := fun h => h1 (congrArg Prod.fst h)
      simp [h1, h2, hpq]
    · have hpq : p ≠ q := fun h => h1 (congrArg Prod.fst h)
      simp [h1, h2, hpq]

/-- Final ancilla-system density matrix `ρ_F` immediately prior to measurement in Fig. 2. -/
public noncomputable def seqstFinalState {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ Va Vb : Matrix ι ι ℂ) : Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ :=
  seqstCircuitUnitary Va Vb * Matrix.kroneckerMap (· * ·) ket0Ancilla ρ * (seqstCircuitUnitary Va Vb)ᴴ

/-- Exact block structure of `ρ_F` from Fig. 2:
`(ρ_F)_{(a, i), (b, j)} = (1/2) (W_a ρ W_b†)_{i, j}` where `W_0 = V_b†` and `W_1 = V_a†`. -/
private theorem seqstFinalState_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ Va Vb : Matrix ι ι ℂ) (p q : Fin 2 × ι) :
    seqstFinalState ρ Va Vb p q =
      (1 / 2 : ℂ) * ((if p.1 = 0 then Vbᴴ else Vaᴴ) * ρ * (if q.1 = 0 then Vb else Va)) p.2 q.2 := by
  unfold seqstFinalState
  conv_lhs => simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
  simp only [seqstCircuitUnitary_apply]
  have hket0 : ∀ a b : Fin 2, ket0Ancilla a b = if a = 0 ∧ b = 0 then 1 else 0 := by
    intro a b; fin_cases a <;> fin_cases b <;> simp [ket0Ancilla]
  simp_rw [hket0]
  have hinner : ∀ x : Fin 2 × ι,
      (∑ y : Fin 2 × ι,
        hadamardMat p.1 y.1 * (if p.1 = 0 then Vbᴴ p.2 y.2 else Vaᴴ p.2 y.2) *
        ((if y.1 = 0 ∧ x.1 = 0 then 1 else 0) * ρ y.2 x.2)) =
      if x.1 = 0 then
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((if p.1 = 0 then Vbᴴ else Vaᴴ) * ρ) p.2 x.2
      else 0 := by
    intro x
    rw [Fintype.sum_prod_type]
    by_cases hx0 : x.1 = 0
    · simp only [hx0, and_true, ↓reduceIte]
      have hsum0 : ∀ a : Fin 2,
          (∑ b : ι,
            hadamardMat p.1 a * (if p.1 = 0 then Vbᴴ p.2 b else Vaᴴ p.2 b) *
            ((if a = 0 then 1 else 0) * ρ b x.2)) =
          if a = 0 then
            hadamardMat p.1 0 * ∑ b : ι, (if p.1 = 0 then Vbᴴ p.2 b else Vaᴴ p.2 b) * ρ b x.2
          else 0 := by
        intro a
        by_cases ha : a = 0
        · subst ha; simp only [↓reduceIte, one_mul]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => by ring
        · simp [ha]
      simp_rw [hsum0]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hH0 : hadamardMat p.1 0 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
        rcases p with ⟨p1, p2⟩; fin_cases p1 <;> simp [hadamardMat]
      rw [hH0]
      congr 1
      by_cases hp0 : p.1 = 0 <;> simp [hp0, Matrix.mul_apply]
    · simp [hx0]
  have hstep_inner :
      (∑ x : Fin 2 × ι,
        (∑ y : Fin 2 × ι,
          hadamardMat p.1 y.1 * (if p.1 = 0 then Vbᴴ p.2 y.2 else Vaᴴ p.2 y.2) *
          ((if y.1 = 0 ∧ x.1 = 0 then 1 else 0) * ρ y.2 x.2)) *
        star (hadamardMat q.1 x.1 * (if q.1 = 0 then Vbᴴ q.2 x.2 else Vaᴴ q.2 x.2))) =
      ∑ x : Fin 2 × ι,
        (if x.1 = 0 then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((if p.1 = 0 then Vbᴴ else Vaᴴ) * ρ) p.2 x.2 else 0) *
        star (hadamardMat q.1 x.1 * (if q.1 = 0 then Vbᴴ q.2 x.2 else Vaᴴ q.2 x.2)) :=
    Finset.sum_congr rfl fun x _ => by rw [hinner x]
  rw [hstep_inner]
  rw [Fintype.sum_prod_type]
  have houter : ∀ a : Fin 2,
      (∑ b : ι,
        (if a = 0 then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((if p.1 = 0 then Vbᴴ else Vaᴴ) * ρ) p.2 b else 0) *
        star (hadamardMat q.1 a * (if q.1 = 0 then Vbᴴ q.2 b else Vaᴴ q.2 b))) =
      if a = 0 then
        (1 / 2 : ℂ) * ((if p.1 = 0 then Vbᴴ else Vaᴴ) * ρ * (if q.1 = 0 then Vb else Va)) p.2 q.2
      else 0 := by
    intro a
    by_cases ha : a = 0
    · subst ha
      simp only [↓reduceIte]
      have hH0 : star (hadamardMat q.1 0) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
        rcases q with ⟨q1, q2⟩; fin_cases q1 <;> simp [hadamardMat]
      have hterm : ∀ b : ι,
          ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((if p.1 = 0 then Vbᴴ else Vaᴴ) * ρ) p.2 b *
            star (hadamardMat q.1 0 * (if q.1 = 0 then Vbᴴ q.2 b else Vaᴴ q.2 b)) =
          (1 / 2 : ℂ) * (((if p.1 = 0 then Vbᴴ else Vaᴴ) * ρ) p.2 b *
            (if q.1 = 0 then Vb else Va) b q.2) := by
        intro b
        rw [star_mul', hH0]
        have hst : star (if q.1 = 0 then Vbᴴ q.2 b else Vaᴴ q.2 b) =
            (if q.1 = 0 then Vb else Va) b q.2 := by
          by_cases hq0 : q.1 = 0 <;> simp [hq0, Matrix.conjTranspose_apply]
        rw [hst]
        calc ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((if p.1 = 0 then Vbᴴ else Vaᴴ) * ρ) p.2 b *
              (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (if q.1 = 0 then Vb else Va) b q.2)
            = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
              (((if p.1 = 0 then Vbᴴ else Vaᴴ) * ρ) p.2 b * (if q.1 = 0 then Vb else Va) b q.2) := by ring
          _ = _ := by rw [inv_sqrt_two_mul_self]
      simp_rw [hterm, ← Finset.mul_sum]
      by_cases hp0 : p.1 = 0 <;> simp [hp0, Matrix.mul_apply]
    · simp [ha]
  simp_rw [houter]; simp

/-- Exact readout of the Fig. 2 SEQST circuit (repaired Eqs. (11)–(12)):
given ANY Hermitian state `ρ`, preparation operators `V_a, V_b` mapping reference state `ψ₀` to
`ψ_a = V_a *ᵥ ψ₀` and `ψ_b = V_b *ᵥ ψ₀`, let `α_{ab} = ⟨ψ_a|ρ|ψ_b⟩`. Then measuring
`σ_x ⊗ |ψ₀⟩⟨ψ₀|` and standard `σ_y ⊗ |ψ₀⟩⟨ψ₀|` on the Fig. 2 output state `ρ_F` yields
**exact** expectations `Re(α_{ab})` and `Im(α_{ab})`! -/
public theorem seqst_circuit_expectation_exact {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ Va Vb : Matrix ι ι ℂ) (hρ : ρ.IsHermitian) (ψ₀ : ι → ℂ) :
    let ψa := Va *ᵥ ψ₀
    let ψb := Vb *ᵥ ψ₀
    let αab : ℂ := star ψa ⬝ᵥ (ρ *ᵥ ψb)
    (seqstFinalState ρ Va Vb * Matrix.kroneckerMap (· * ·) stdSigmaX (projState ψ₀)).trace =
      ((αab.re : ℝ) : ℂ) ∧
    (seqstFinalState ρ Va Vb * Matrix.kroneckerMap (· * ·) stdSigmaY (projState ψ₀)).trace =
      ((αab.im : ℝ) : ℂ) := by
  intro ψa ψb αab
  have hblock : ∀ (U W : Matrix ι ι ℂ),
      (∑ i : ι, ∑ j : ι, (Uᴴ * ρ * W) i j * (ψ₀ j * star (ψ₀ i))) =
      star (U *ᵥ ψ₀) ⬝ᵥ (ρ *ᵥ (W *ᵥ ψ₀)) := by
    intro U W
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply]
    calc ∑ i : ι, ∑ j : ι,
            (∑ k : ι, (∑ l : ι, star (U l i) * ρ l k) * W k j) * (ψ₀ j * star (ψ₀ i))
        = ∑ l : ι, ∑ k : ι, (∑ i : ι, star (U l i) * star (ψ₀ i)) *
            (ρ l k * ∑ j : ι, W k j * ψ₀ j) := by
          have h1 : ∀ i j : ι,
              (∑ k : ι, (∑ l : ι, star (U l i) * ρ l k) * W k j) * (ψ₀ j * star (ψ₀ i)) =
              ∑ l : ι, ∑ k : ι, (star (U l i) * star (ψ₀ i)) * (ρ l k * (W k j * ψ₀ j)) := fun i j => by
            rw [Finset.sum_mul]
            have : ∀ k : ι,
                ((∑ l : ι, star (U l i) * ρ l k) * W k j) * (ψ₀ j * star (ψ₀ i)) =
                ∑ l : ι, (star (U l i) * star (ψ₀ i)) * (ρ l k * (W k j * ψ₀ j)) := fun k => by
              rw [Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun l _ => by ring
            simp_rw [this]
            rw [Finset.sum_comm]
          simp_rw [h1]
          calc ∑ i : ι, ∑ j : ι, ∑ l : ι, ∑ k : ι,
                  (star (U l i) * star (ψ₀ i)) * (ρ l k * (W k j * ψ₀ j))
              = ∑ i : ι, ∑ l : ι, ∑ j : ι, ∑ k : ι,
                  (star (U l i) * star (ψ₀ i)) * (ρ l k * (W k j * ψ₀ j)) :=
                Finset.sum_congr rfl fun i _ => Finset.sum_comm
            _ = ∑ l : ι, ∑ i : ι, ∑ j : ι, ∑ k : ι,
                  (star (U l i) * star (ψ₀ i)) * (ρ l k * (W k j * ψ₀ j)) :=
                Finset.sum_comm
            _ = ∑ l : ι, ∑ k : ι, ∑ i : ι, ∑ j : ι,
                  (star (U l i) * star (ψ₀ i)) * (ρ l k * (W k j * ψ₀ j)) := by
                refine Finset.sum_congr rfl fun l _ => ?_
                have step1 : ∑ i : ι, ∑ j : ι, ∑ k : ι,
                    (star (U l i) * star (ψ₀ i)) * (ρ l k * (W k j * ψ₀ j)) =
                    ∑ i : ι, ∑ k : ι, ∑ j : ι,
                    (star (U l i) * star (ψ₀ i)) * (ρ l k * (W k j * ψ₀ j)) :=
                  Finset.sum_congr rfl fun i _ => Finset.sum_comm
                rw [step1, Finset.sum_comm]
            _ = _ := by
                refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.mul_sum, Finset.mul_sum]
      _ = ∑ l : ι, star (∑ i : ι, U l i * ψ₀ i) * ∑ k : ι, ρ l k * ∑ j : ι, W k j * ψ₀ j := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [← Finset.mul_sum, star_sum]
          congr 1
          refine Finset.sum_congr rfl fun i _ => by simp [star_mul', mul_comm]
  have hconj : star ψb ⬝ᵥ (ρ *ᵥ ψa) = star αab := by
    dsimp only [αab]
    have h1 : star (star ψa ⬝ᵥ (ρ *ᵥ ψb)) = star ψb ⬝ᵥ (ρᴴ *ᵥ ψa) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.conjTranspose_apply, star_sum]
      calc ∑ i : ι, star (star (ψa i) * ∑ j : ι, ρ i j * ψb j)
          = ∑ i : ι, ∑ j : ι, star (ψb j) * (star (ρ i j) * ψa i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [star_mul', star_star, star_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by simp only [star_mul']; ring
        _ = ∑ j : ι, star (ψb j) * ∑ i : ι, star (ρ i j) * ψa i := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
    rw [h1, hρ]
  have htr : ∀ A : Matrix (Fin 2) (Fin 2) ℂ,
      (seqstFinalState ρ Va Vb * Matrix.kroneckerMap (· * ·) A (projState ψ₀)).trace =
      (1 / 2 : ℂ) * (A 0 0 * (star ψb ⬝ᵥ (ρ *ᵥ ψb)) + A 1 0 * (star ψb ⬝ᵥ (ρ *ᵥ ψa)) +
        A 0 1 * (star ψa ⬝ᵥ (ρ *ᵥ ψb)) + A 1 1 * (star ψa ⬝ᵥ (ρ *ᵥ ψa))) := by
    intro A
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
      projState, Matrix.of_apply]
    simp only [seqstFinalState_apply]
    rw [Fintype.sum_prod_type]
    dsimp only
    have hstep : ∀ a1 : Fin 2,
        (∑ a2 : ι, ∑ x : Fin 2 × ι,
          (1 / 2 : ℂ) * ((if a1 = 0 then Vbᴴ else Vaᴴ) * ρ * (if x.1 = 0 then Vb else Va)) a2 x.2 *
          (A x.1 a1 * (ψ₀ x.2 * star (ψ₀ a2)))) =
        (1 / 2 : ℂ) * ∑ b1 : Fin 2, A b1 a1 *
          (star ((if a1 = 0 then Vb else Va) *ᵥ ψ₀) ⬝ᵥ
            (ρ *ᵥ ((if b1 = 0 then Vb else Va) *ᵥ ψ₀))) := by
      intro a1
      have hsplit : ∀ a2 : ι,
          (∑ x : Fin 2 × ι,
            (1 / 2 : ℂ) * ((if a1 = 0 then Vbᴴ else Vaᴴ) * ρ * (if x.1 = 0 then Vb else Va)) a2 x.2 *
            (A x.1 a1 * (ψ₀ x.2 * star (ψ₀ a2)))) =
          ∑ b1 : Fin 2, ∑ b2 : ι,
            (1 / 2 : ℂ) * A b1 a1 *
            (((if a1 = 0 then Vbᴴ else Vaᴴ) * ρ * (if b1 = 0 then Vb else Va)) a2 b2 *
              (ψ₀ b2 * star (ψ₀ a2))) := fun a2 => by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun b2 _ => by ring
      simp_rw [hsplit]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b1 _ => ?_
      have hfac : (∑ a2 : ι, ∑ b2 : ι,
          (1 / 2 : ℂ) * A b1 a1 *
          (((if a1 = 0 then Vbᴴ else Vaᴴ) * ρ * (if b1 = 0 then Vb else Va)) a2 b2 *
            (ψ₀ b2 * star (ψ₀ a2)))) =
          (1 / 2 : ℂ) * A b1 a1 *
            ∑ a2 : ι, ∑ b2 : ι,
              ((if a1 = 0 then Vbᴴ else Vaᴴ) * ρ * (if b1 = 0 then Vb else Va)) a2 b2 *
                (ψ₀ b2 * star (ψ₀ a2)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a2 _ => by rw [Finset.mul_sum]
      rw [hfac, mul_assoc]
      congr 2
      by_cases ha : a1 = 0 <;> by_cases hb : b1 = 0 <;>
        simp only [ha, hb, ↓reduceIte] <;> exact hblock _ _
    rw [Finset.sum_congr rfl fun a1 _ => hstep a1, Fin.sum_univ_two]
    dsimp only [ψa, ψb]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte, h10]
    ring
  constructor
  · rw [htr stdSigmaX]
    simp only [stdSigmaX, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, one_mul, zero_add, add_zero]
    rw [hconj]
    have hre : star αab + αab = 2 * ((αab.re : ℝ) : ℂ) := by
      apply Complex.ext
      · simp; ring
      · simp
    rw [hre]; ring
  · rw [htr stdSigmaY]
    simp only [stdSigmaY, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, zero_add, add_zero]
    rw [hconj]
    have him : Complex.I * star αab + -Complex.I * αab = 2 * ((αab.im : ℝ) : ℂ) := by
      apply Complex.ext
      · simp; ring
      · simp
    rw [him]; ring

/-- Three-outcome SEQST measurement distribution (`+1`, `-1`, `0`) for `σ_x` (and `σ_y`),
proving exact unbiasedness `p_+ - p_- = Re(α_{ab})` (and `Im(α_{ab})`), nonnegativity,
and normalization `p_+ + p_- + p_0 = 1` (PDF p. 3, above Eq. (13)). -/
public theorem seqst_three_outcome_probabilities {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ Va Vb : Matrix ι ι ℂ) (hρH : ρ.IsHermitian) (hρpsd : ρ.PosSemidef) (hρtr : ρ.trace = 1)
    (hVaL : Vaᴴ * Va = 1) (hVaR : Va * Vaᴴ = 1)
    (hVbL : Vbᴴ * Vb = 1) (hVbR : Vb * Vbᴴ = 1)
    (ψ₀ : ι → ℂ) (hψ₀ : ∑ i : ι, Complex.normSq (ψ₀ i) = 1) :
    let ρF := seqstFinalState ρ Va Vb
    let ketP : Fin 2 → ℂ := ![((Real.sqrt 2 : ℝ) : ℂ)⁻¹, ((Real.sqrt 2 : ℝ) : ℂ)⁻¹]
    let ketM : Fin 2 → ℂ := ![((Real.sqrt 2 : ℝ) : ℂ)⁻¹, -((Real.sqrt 2 : ℝ) : ℂ)⁻¹]
    let Pp := Matrix.kroneckerMap (· * ·) (projState ketP) (projState ψ₀)
    let Pm := Matrix.kroneckerMap (· * ·) (projState ketM) (projState ψ₀)
    let pp : ℝ := (ρF * Pp).trace.re
    let pm : ℝ := (ρF * Pm).trace.re
    let p0 : ℝ := 1 - pp - pm
    0 ≤ pp ∧ 0 ≤ pm ∧ 0 ≤ p0 ∧ pp + pm + p0 = 1 ∧
    pp - pm = (star (Va *ᵥ ψ₀) ⬝ᵥ (ρ *ᵥ (Vb *ᵥ ψ₀))).re := by
  intro ρF ketP ketM Pp Pm pp pm p0
  have hPdiff : projState ketP - projState ketM = stdSigmaX := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [projState, ketP, ketM, stdSigmaX, inv_sqrt_two_mul_self] <;> ring
  have hPsum : projState ketP + projState ketM = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [projState, ketP, ketM, inv_sqrt_two_mul_self] <;> ring
  have hdiff_mat : Pp - Pm = Matrix.kroneckerMap (· * ·) stdSigmaX (projState ψ₀) := by
    ext ⟨a1, a2⟩ ⟨b1, b2⟩
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M a1 b1) hPdiff
    simp only [Pp, Pm, Matrix.sub_apply, Matrix.kroneckerMap_apply] at h ⊢
    rw [← h]; ring
  have hsum_mat : Pp + Pm = Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ) (projState ψ₀) := by
    ext ⟨a1, a2⟩ ⟨b1, b2⟩
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M a1 b1) hPsum
    simp only [Pp, Pm, Matrix.add_apply, Matrix.kroneckerMap_apply] at h ⊢
    rw [← h]; ring
  have hU := seqstCircuitUnitary_unitary hVaL hVaR hVbL hVbR
  have htr_F : ρF.trace = 1 := by
    dsimp only [ρF, seqstFinalState]
    rw [Matrix.trace_mul_cycle, hU.2, Matrix.one_mul, Matrix.trace_kronecker, hρtr, mul_one]
    simp [ket0Ancilla, Matrix.trace, Fin.sum_univ_two]
  have hquad_nonneg : ∀ (u : Fin 2 → ℂ),
      0 ≤ (ρF * Matrix.kroneckerMap (· * ·) (projState u) (projState ψ₀)).trace.re := by
    intro u
    let w : Fin 2 × ι → ℂ := fun p => u p.1 * ψ₀ p.2
    have hproj : Matrix.kroneckerMap (· * ·) (projState u) (projState ψ₀) = projState w := by
      ext ⟨a1, a2⟩ ⟨b1, b2⟩
      simp [projState, w, star_mul']; ring
    rw [hproj]
    have htr_w : (ρF * projState w).trace = star w ⬝ᵥ (ρF *ᵥ w) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, projState, Matrix.of_apply,
        dotProduct, Matrix.mulVec, Pi.star_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [htr_w]
    -- Show ρF is PSD: ρF = U * (|0><0| ⊗ ρ) * Uᴴ
    have hρF_psd : ρF.PosSemidef := by
      dsimp only [ρF, seqstFinalState]
      have h0ρ_psd : (Matrix.kroneckerMap (· * ·) ket0Ancilla ρ).PosSemidef := by
        rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        constructor
        · ext ⟨a1, a2⟩ ⟨b1, b2⟩
          simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
          have h0H : star (ket0Ancilla b1 a1) = ket0Ancilla a1 b1 := by
            fin_cases a1 <;> fin_cases b1 <;> simp [ket0Ancilla]
          have hρab : star (ρ b2 a2) = ρ a2 b2 := by
            simpa [Matrix.conjTranspose_apply] using congrArg (fun M : Matrix ι ι ℂ => M a2 b2) hρH
          rw [star_mul', h0H, hρab]
        · intro x
          let x0 : ι → ℂ := fun i => x (0, i)
          have hq : star x ⬝ᵥ (Matrix.kroneckerMap (· * ·) ket0Ancilla ρ) *ᵥ x =
              star x0 ⬝ᵥ (ρ *ᵥ x0) := by
            simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.kroneckerMap_apply]
            rw [Fintype.sum_prod_type]
            have hinner : ∀ a : Fin 2,
                (∑ i : ι, star (x (a, i)) * ∑ y : Fin 2 × ι, ket0Ancilla a y.1 * ρ i y.2 * x y) =
                if a = 0 then ∑ i : ι, star (x0 i) * ∑ j : ι, ρ i j * x0 j else 0 := by
              intro a
              fin_cases a
              · simp only [Fin.zero_eta, ↓reduceIte]
                refine Finset.sum_congr rfl fun i _ => ?_
                congr 1
                rw [Fintype.sum_prod_type, Fin.sum_univ_two]
                simp [ket0Ancilla, x0]
              · simp only [Fin.mk_one, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
                refine Finset.sum_eq_zero fun i _ => ?_
                have hzero : (∑ y : Fin 2 × ι, ket0Ancilla 1 y.1 * ρ i y.2 * x y) = 0 :=
                  Finset.sum_eq_zero fun y _ => by
                    rcases y with ⟨y1, y2⟩; fin_cases y1 <;> simp [ket0Ancilla]
                rw [hzero, mul_zero]
            simp_rw [hinner]; simp
          rw [hq]
          exact hρpsd.dotProduct_mulVec_nonneg x0
      simpa only [Matrix.mul_assoc] using h0ρ_psd.mul_mul_conjTranspose_same (seqstCircuitUnitary Va Vb)
    exact (Complex.nonneg_iff.mp (hρF_psd.dotProduct_mulVec_nonneg w)).1
  have hpp : 0 ≤ pp := hquad_nonneg ketP
  have hpm : 0 ≤ pm := hquad_nonneg ketM
  have hp0 : 0 ≤ p0 := by
    have hle1 : pp + pm ≤ 1 := by
      have htr_sum : (ρF * (Pp + Pm)).trace.re = pp + pm := by
        dsimp only [pp, pm]
        rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]
      rw [← htr_sum, hsum_mat]
      -- (1 - |ψ₀⟩⟨ψ₀|) is PSD since ‖ψ₀‖² = 1!
      have hcompl_psd : (1 - projState ψ₀).PosSemidef := by
        rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        constructor
        · ext i j
          simp only [Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.one_apply, projState,
            Matrix.of_apply]
          by_cases hij : i = j
          · subst hij; simp [mul_comm]
          · have hji : j ≠ i := Ne.symm hij
            simp [hij, hji, mul_comm]
        · intro v
          have hval : star v ⬝ᵥ (1 - projState ψ₀) *ᵥ v =
              ((∑ i : ι, Complex.normSq (v i) - Complex.normSq (star ψ₀ ⬝ᵥ v) : ℝ) : ℂ) := by
            have h1 : star v ⬝ᵥ (1 : Matrix ι ι ℂ) *ᵥ v = ((∑ i : ι, Complex.normSq (v i) : ℝ) : ℂ) := by
              rw [Matrix.one_mulVec]
              simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
              refine Finset.sum_congr rfl fun i _ => by rw [mul_comm, Complex.star_def, Complex.mul_conj]
            have h2 : star v ⬝ᵥ (projState ψ₀) *ᵥ v = ((Complex.normSq (star ψ₀ ⬝ᵥ v) : ℝ) : ℂ) := by
              simp only [dotProduct, Matrix.mulVec, Pi.star_apply, projState, Matrix.of_apply]
              have hexp : (∑ i : ι, star (v i) * ∑ j : ι, ψ₀ i * star (ψ₀ j) * v j) =
                  (∑ j : ι, star (ψ₀ j) * v j) * star (∑ i : ι, star (ψ₀ i) * v i) := by
                rw [star_sum, Finset.mul_sum]
                have : ∀ i : ι, star (v i) * ∑ j : ι, ψ₀ i * star (ψ₀ j) * v j =
                    (∑ j : ι, star (ψ₀ j) * v j) * star (star (ψ₀ i) * v i) := fun i => by
                  rw [star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun j _ => by ring
                exact Finset.sum_congr rfl fun i _ => this i
              rw [hexp, Complex.star_def, Complex.mul_conj]
            rw [Matrix.sub_mulVec, dotProduct_sub, h1, h2, Complex.ofReal_sub]
          rw [hval]
          refine Complex.nonneg_iff.mpr ⟨?_, rfl⟩
          -- Cauchy-Schwarz: |⟨ψ₀, v⟩|² ≤ ‖ψ₀‖² ‖v‖² = ‖v‖²!
          have hcs : Complex.normSq (star ψ₀ ⬝ᵥ v) ≤
              (∑ i : ι, Complex.normSq (ψ₀ i)) * (∑ i : ι, Complex.normSq (v i)) := by
            have hsq : 0 ≤ ∑ i : ι, ∑ j : ι,
                Complex.normSq (ψ₀ i * v j - ψ₀ j * v i) :=
              Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
            have hlag : ∑ i : ι, ∑ j : ι, Complex.normSq (ψ₀ i * v j - ψ₀ j * v i) =
                2 * ((∑ i : ι, Complex.normSq (ψ₀ i)) * (∑ i : ι, Complex.normSq (v i)) -
                  Complex.normSq (star ψ₀ ⬝ᵥ v)) := by
              have hterm : ∀ i j : ι,
                  Complex.normSq (ψ₀ i * v j - ψ₀ j * v i) =
                  Complex.normSq (ψ₀ i) * Complex.normSq (v j) +
                  Complex.normSq (ψ₀ j) * Complex.normSq (v i) -
                  2 * (star (ψ₀ i) * v i * star (star (ψ₀ j) * v j)).re := fun i j => by
                have hC : ((Complex.normSq (ψ₀ i * v j - ψ₀ j * v i) : ℝ) : ℂ) =
                    (ψ₀ i * v j - ψ₀ j * v i) * star (ψ₀ i * v j - ψ₀ j * v i) := by
                  rw [Complex.star_def, Complex.mul_conj]
                have hR := congrArg Complex.re hC
                simp only [Complex.ofReal_re] at hR
                rw [hR]
                have hA : (ψ₀ i * v j - ψ₀ j * v i) * star (ψ₀ i * v j - ψ₀ j * v i) =
                    ((Complex.normSq (ψ₀ i) * Complex.normSq (v j) +
                      Complex.normSq (ψ₀ j) * Complex.normSq (v i) : ℝ) : ℂ) -
                    (star (ψ₀ i) * v i * star (star (ψ₀ j) * v j) +
                      star (star (ψ₀ i) * v i * star (star (ψ₀ j) * v j))) := by
                  have h1 : ψ₀ i * star (ψ₀ i) = (Complex.normSq (ψ₀ i) : ℂ) := by
                    rw [Complex.star_def, Complex.mul_conj]
                  have h2 : ψ₀ j * star (ψ₀ j) = (Complex.normSq (ψ₀ j) : ℂ) := by
                    rw [Complex.star_def, Complex.mul_conj]
                  have h3 : v i * star (v i) = (Complex.normSq (v i) : ℂ) := by
                    rw [Complex.star_def, Complex.mul_conj]
                  have h4 : v j * star (v j) = (Complex.normSq (v j) : ℂ) := by
                    rw [Complex.star_def, Complex.mul_conj]
                  simp only [star_sub, star_mul', star_star, Complex.ofReal_add, Complex.ofReal_mul]
                  rw [← h1, ← h2, ← h3, ← h4]
                  ring
                rw [hA, Complex.sub_re, Complex.ofReal_re, Complex.add_re]
                simp; ring
              simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
              have hS1 : ∑ i : ι, ∑ j : ι, Complex.normSq (ψ₀ i) * Complex.normSq (v j) =
                  (∑ i : ι, Complex.normSq (ψ₀ i)) * (∑ j : ι, Complex.normSq (v j)) := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
              have hS2 : ∑ i : ι, ∑ j : ι, Complex.normSq (ψ₀ j) * Complex.normSq (v i) =
                  (∑ i : ι, Complex.normSq (ψ₀ i)) * (∑ j : ι, Complex.normSq (v j)) := by
                rw [Finset.sum_comm]; exact hS1
              have hS3 : ∑ i : ι, ∑ j : ι, (star (ψ₀ i) * v i * star (star (ψ₀ j) * v j)).re =
                  Complex.normSq (star ψ₀ ⬝ᵥ v) := by
                have hC : ((Complex.normSq (star ψ₀ ⬝ᵥ v) : ℝ) : ℂ) =
                    (∑ i : ι, star (ψ₀ i) * v i) * star (∑ j : ι, star (ψ₀ j) * v j) := by
                  rw [Complex.star_def, Complex.mul_conj]; rfl
                have hR := congrArg Complex.re hC
                simp only [Complex.ofReal_re] at hR
                rw [hR, star_sum, Finset.sum_mul, Complex.re_sum]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.mul_sum, Complex.re_sum]
              rw [hS1, hS2]
              have hS3' : ∑ i : ι, ∑ j : ι, 2 * (star (ψ₀ i) * v i * star (star (ψ₀ j) * v j)).re =
                  2 * Complex.normSq (star ψ₀ ⬝ᵥ v) := by
                rw [← hS3, Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
              rw [hS3']; ring
            linarith
          rw [hψ₀, one_mul] at hcs
          simp only [Complex.ofReal_re]
          linarith
      -- Now 1 - (I ⊗ |ψ₀⟩⟨ψ₀|) = I ⊗ (1 - |ψ₀⟩⟨ψ₀|) is PSD, so Tr(ρF (I ⊗ |ψ₀⟩⟨ψ₀|)) ≤ Tr(ρF) = 1!
      have hdiff_nonneg : 0 ≤ (ρF * Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ) (1 - projState ψ₀)).trace.re := by
        -- Compute explicitly using ρF = (1/2) block form: Tr(ρF (I ⊗ Q)) = (1/2)(Tr(ρ V_b Q V_b†) + Tr(ρ V_a Q V_a†)) ≥ 0!
        have htr_id : ∀ Q : Matrix ι ι ℂ,
            (ρF * Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ) Q).trace =
            (1 / 2 : ℂ) * ((Vbᴴ * ρ * Vb * Q).trace + (Vaᴴ * ρ * Va * Q).trace) := by
          intro Q
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
            Matrix.one_apply]
          simp only [ρF, seqstFinalState_apply]
          rw [Fintype.sum_prod_type]
          dsimp only
          have h1 : ∀ a1 : Fin 2,
              (∑ a2 : ι, ∑ x : Fin 2 × ι,
                (1 / 2 : ℂ) * ((if a1 = 0 then Vbᴴ else Vaᴴ) * ρ * (if x.1 = 0 then Vb else Va)) a2 x.2 *
                ((if x.1 = a1 then 1 else 0) * Q x.2 a2)) =
              (1 / 2 : ℂ) * ∑ a2 : ι, ∑ b2 : ι,
                ((if a1 = 0 then Vbᴴ else Vaᴴ) * ρ * (if a1 = 0 then Vb else Va)) a2 b2 * Q b2 a2 := by
            intro a1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a2 _ => ?_
            rw [Fintype.sum_prod_type, Finset.mul_sum]
            have : ∀ b1 : Fin 2,
                (∑ b2 : ι, (1 / 2 : ℂ) * ((if a1 = 0 then Vbᴴ else Vaᴴ) * ρ * (if b1 = 0 then Vb else Va)) a2 b2 *
                  ((if b1 = a1 then 1 else 0) * Q b2 a2)) =
                if b1 = a1 then ∑ b2 : ι, (1 / 2 : ℂ) * (((if a1 = 0 then Vbᴴ else Vaᴴ) * ρ * (if a1 = 0 then Vb else Va)) a2 b2 * Q b2 a2)
                else 0 := by
              intro b1
              by_cases hb : b1 = a1
              · subst hb; simp only [↓reduceIte, one_mul]
                refine Finset.sum_congr rfl fun b2 _ => by ring
              · simp [hb]
            simp_rw [this]; simp
          rw [Finset.sum_congr rfl fun a1 _ => h1 a1, Fin.sum_univ_two]
          have h10 : (1 : Fin 2) ≠ 0 := by decide
          simp only [Fin.isValue, ↓reduceIte, h10, Matrix.mul_apply]
          ring
        rw [htr_id (1 - projState ψ₀)]
        have hpsd_tr : ∀ A B : Matrix ι ι ℂ, A.PosSemidef → B.PosSemidef → 0 ≤ (A * B).trace.re := by
          intro A B hA hB
          have hHA := hA.isHermitian
          set U : Matrix ι ι ℂ := (hHA.eigenvectorUnitary : Matrix ι ι ℂ)
          set μ : ι → ℝ := hHA.eigenvalues
          have hspec : A = U * Matrix.diagonal (fun i => (μ i : ℂ)) * Uᴴ := by
            have hs := hHA.spectral_theorem
            simpa [U, μ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
              RCLike.ofReal_eq_complex_ofReal] using hs
          have htrA : (A * B).trace = ∑ i : ι, (μ i : ℂ) * (Uᴴ * B * U) i i := by
            calc (A * B).trace
                = (U * (Matrix.diagonal (fun i => (μ i : ℂ)) * (Uᴴ * B))).trace := by
                  rw [hspec, Matrix.mul_assoc, Matrix.mul_assoc]
              _ = (Matrix.diagonal (fun i => (μ i : ℂ)) * (Uᴴ * B) * U).trace := Matrix.trace_mul_comm _ _
              _ = (Matrix.diagonal (fun i => (μ i : ℂ)) * (Uᴴ * B * U)).trace := by rw [Matrix.mul_assoc]
              _ = ∑ i : ι, (μ i : ℂ) * (Uᴴ * B * U) i i := by
                  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
                    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          rw [htrA, Complex.re_sum]
          refine Finset.sum_nonneg fun i _ => ?_
          have hM := hB.conjTranspose_mul_mul_same U
          have hd : 0 ≤ ((Uᴴ * B * U) i i).re := by
            have hq := hM.dotProduct_mulVec_nonneg (Pi.single (M := fun _ => ℂ) i (1 : ℂ))
            have heq : star (Pi.single (M := fun _ => ℂ) i (1 : ℂ)) ⬝ᵥ
                (Uᴴ * B * U) *ᵥ (Pi.single (M := fun _ => ℂ) i (1 : ℂ)) = (Uᴴ * B * U) i i := by
              have hmv : (Uᴴ * B * U) *ᵥ (Pi.single (M := fun _ => ℂ) i (1 : ℂ)) = fun a => (Uᴴ * B * U) a i := by
                funext a; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
              rw [hmv]; simp [dotProduct, Pi.single_apply]
            rw [heq] at hq
            exact (Complex.nonneg_iff.mp hq).1
          have hre : ((μ i : ℂ) * (Uᴴ * B * U) i i).re = μ i * ((Uᴴ * B * U) i i).re := by
            simp [Complex.mul_re]
          rw [hre]
          exact mul_nonneg (hA.eigenvalues_nonneg i) hd
        have h1 := hpsd_tr (Vbᴴ * ρ * Vb) (1 - projState ψ₀) (hρpsd.conjTranspose_mul_mul_same Vb) hcompl_psd
        have h2 := hpsd_tr (Vaᴴ * ρ * Va) (1 - projState ψ₀) (hρpsd.conjTranspose_mul_mul_same Va) hcompl_psd
        have hre : ((1 / 2 : ℂ) * ((Vbᴴ * ρ * Vb * (1 - projState ψ₀)).trace +
            (Vaᴴ * ρ * Va * (1 - projState ψ₀)).trace)).re =
            (1 / 2 : ℝ) * ((Vbᴴ * ρ * Vb * (1 - projState ψ₀)).trace.re +
              (Vaᴴ * ρ * Va * (1 - projState ψ₀)).trace.re) := by
          simp [Complex.mul_re]
        rw [hre]; linarith
      have hsub : Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ) (1 - projState ψ₀) =
          1 - Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ) (projState ψ₀) := by
        ext ⟨a1, a2⟩ ⟨b1, b2⟩
        simp only [Matrix.kroneckerMap_apply, Matrix.sub_apply, Matrix.one_apply]
        by_cases h1 : a1 = b1 <;> by_cases h2 : a2 = b2
        · simp [h1, h2]
        · simp [h1, h2]
        · simp [h1, h2]
        · simp [h1, h2]
      rw [hsub, Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, htr_F, Complex.sub_re,
        Complex.one_re] at hdiff_nonneg
      linarith
    dsimp only [p0]; linarith
  refine ⟨hpp, hpm, hp0, by dsimp only [p0]; ring, ?_⟩
  have htr_diff : pp - pm = (ρF * (Pp - Pm)).trace.re := by
    dsimp only [pp, pm]
    rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
  rw [htr_diff, hdiff_mat]
  have hex := (seqst_circuit_expectation_exact ρ Va Vb hρH ψ₀).1
  rw [hex]; simp

/-! ### Section 2: Hoeffding's Lemma and Finite-Sample Concentration (Repaired Eq. (13)) -/

/-- Exact Hoeffding's Lemma on `[-1, 1]`: for any finite probability distribution `p` on outcomes
`val i ∈ [-1, 1]` with mean `μ = ∑_i p_i val_i`, the centered moment-generating function satisfies
`𝔼[exp(t (X - μ))] ≤ exp(t² / 2)` for ALL `t : ℝ`. -/
public theorem hoeffding_mgf_bound {κ : Type*} [Fintype κ]
    {p val : κ → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hval : ∀ i, -1 ≤ val i ∧ val i ≤ 1) (t : ℝ) :
    let μ : ℝ := ∑ i, p i * val i
    ∑ i, p i * Real.exp (t * (val i - μ)) ≤ Real.exp (t ^ 2 / 2) := by
  intro μ
  -- Step 1: Convexity of exp on [-1, 1] gives e^{t x} ≤ ((1+x)/2) e^t + ((1-x)/2) e^{-t}
  have hconv : ∀ x : ℝ, -1 ≤ x → x ≤ 1 →
      Real.exp (t * x) ≤ ((1 + x) / 2) * Real.exp t + ((1 - x) / 2) * Real.exp (-t) := by
    intro x hx1 hx2
    have h1 : 0 ≤ (1 + x) / 2 := by linarith
    have h2 : 0 ≤ (1 - x) / 2 := by linarith
    have hsum : (1 + x) / 2 + (1 - x) / 2 = 1 := by ring
    have hc := convexOn_exp.2 (Set.mem_univ t) (Set.mem_univ (-t)) h1 h2 hsum
    simp only [smul_eq_mul] at hc
    have heq : (1 + x) / 2 * t + (1 - x) / 2 * -t = t * x := by ring
    rwa [heq] at hc
  have hstep1 : ∑ i, p i * Real.exp (t * val i) ≤
      ((1 + μ) / 2) * Real.exp t + ((1 - μ) / 2) * Real.exp (-t) := by
    calc ∑ i, p i * Real.exp (t * val i)
        ≤ ∑ i, p i * (((1 + val i) / 2) * Real.exp t + ((1 - val i) / 2) * Real.exp (-t)) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hconv (val i) (hval i).1 (hval i).2) (hp0 i)
      _ = ((1 + μ) / 2) * Real.exp t + ((1 - μ) / 2) * Real.exp (-t) := by
          have hrew : ∀ i, p i * (((1 + val i) / 2) * Real.exp t + ((1 - val i) / 2) * Real.exp (-t)) =
              (p i * ((Real.exp t + Real.exp (-t)) / 2)) +
              ((p i * val i) * ((Real.exp t - Real.exp (-t)) / 2)) := fun i => by ring
          simp_rw [hrew]
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hp1]
          dsimp only [μ]; ring
  have hμ_ge : -1 ≤ μ := by
    have : ∑ i, p i * (-1) ≤ ∑ i, p i * val i :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hval i).1 (hp0 i)
    simp only [← Finset.sum_mul, hp1, one_mul] at this; exact this
  have hμ_le : μ ≤ 1 := by
    have : ∑ i, p i * val i ≤ ∑ i, p i * 1 :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hval i).2 (hp0 i)
    simp only [← Finset.sum_mul, hp1, one_mul] at this; exact this
  -- Multiply by exp(-t μ)
  have hshifted : ∑ i, p i * Real.exp (t * (val i - μ)) ≤
      Real.exp (-t * μ) * (((1 + μ) / 2) * Real.exp t + ((1 - μ) / 2) * Real.exp (-t)) := by
    have hmul := mul_le_mul_of_nonneg_left hstep1 (le_of_lt (Real.exp_pos (-t * μ)))
    refine le_trans ?_ hmul
    rw [Finset.mul_sum]
    refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_)
    rw [show t * (val i - μ) = -t * μ + t * val i by ring, Real.exp_add]; ring
  refine le_trans hshifted ?_
  -- Step 2: Show q e^t + (1-q) e^{-t} ≤ e^{(2q-1) t + t^2 / 2} for q = (1+μ)/2 ∈ [0, 1]!
  set q : ℝ := (1 + μ) / 2
  have hq0 : 0 ≤ q := by dsimp only [q]; linarith
  have hq1 : q ≤ 1 := by dsimp only [q]; linarith
  have h1q : (1 - μ) / 2 = 1 - q := by dsimp only [q]; ring
  have hμq : μ = 2 * q - 1 := by dsimp only [q]; ring
  rw [h1q, hμq]
  rcases eq_or_lt_of_le hq0 with hq0eq | hq0pos
  · rw [← hq0eq]; simp only [zero_mul, sub_zero, one_mul, zero_add]
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)
  rcases eq_or_lt_of_le hq1 with hq1eq | hq1lt
  · rw [hq1eq]; simp only [one_mul, sub_self, zero_mul, add_zero]
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)
  -- Strictly interior q ∈ (0, 1): prove g(s) = log(q e^s + (1-q) e^{-s}) - (2q-1) s - s^2/2 ≤ 0
  have hden_pos : ∀ s : ℝ, 0 < q * Real.exp s + (1 - q) * Real.exp (-s) := fun s =>
    add_pos (mul_pos hq0pos (Real.exp_pos s)) (mul_pos (by linarith) (Real.exp_pos (-s)))
  let g : ℝ → ℝ := fun s =>
    Real.log (q * Real.exp s + (1 - q) * Real.exp (-s)) - (2 * q - 1) * s - s ^ 2 / 2
  let dg : ℝ → ℝ := fun s =>
    (q * Real.exp s - (1 - q) * Real.exp (-s)) / (q * Real.exp s + (1 - q) * Real.exp (-s)) -
      (2 * q - 1) - s
  have hdg : ∀ s : ℝ, HasDerivAt g (dg s) s := fun s => by
    have h1 : HasDerivAt (fun x => q * Real.exp x) (q * Real.exp s) s :=
      (Real.hasDerivAt_exp s).const_mul q
    have h2 : HasDerivAt (fun x => (1 - q) * Real.exp (-x)) (-(1 - q) * Real.exp (-s)) s := by
      have hn : HasDerivAt (fun x => -x) (-1) s := (hasDerivAt_id' s).neg
      have he : HasDerivAt (fun x => Real.exp (-x)) (Real.exp (-s) * (-1)) s :=
        (Real.hasDerivAt_exp (-s)).comp s hn
      convert he.const_mul (1 - q) using 1; ring
    have hadd : HasDerivAt (fun x => q * Real.exp x + (1 - q) * Real.exp (-x))
        (q * Real.exp s - (1 - q) * Real.exp (-s)) s := by
      convert h1.add h2 using 1; ring
    have hsum := hadd.log (ne_of_gt (hden_pos s))
    have hlin : HasDerivAt (fun x => (2 * q - 1) * x) (2 * q - 1) s := by
      simpa using (hasDerivAt_id' s).const_mul (2 * q - 1)
    have hsq : HasDerivAt (fun x => x ^ 2 / 2) s s := by
      have := ((hasDerivAt_pow 2 s).div_const 2)
      simpa using this
    dsimp only [g, dg]
    convert (hsum.sub hlin).sub hsq using 1
  have hddg : ∀ s : ℝ, HasDerivAt dg
      (4 * q * (1 - q) / (q * Real.exp s + (1 - q) * Real.exp (-s)) ^ 2 - 1) s := fun s => by
    have hu : HasDerivAt (fun x => q * Real.exp x - (1 - q) * Real.exp (-x))
        (q * Real.exp s + (1 - q) * Real.exp (-s)) s := by
      have h1 := (Real.hasDerivAt_exp s).const_mul q
      have h2 : HasDerivAt (fun x => (1 - q) * Real.exp (-x)) (-(1 - q) * Real.exp (-s)) s := by
        have hn : HasDerivAt (fun x => -x) (-1) s := (hasDerivAt_id' s).neg
        have he : HasDerivAt (fun x => Real.exp (-x)) (Real.exp (-s) * (-1)) s :=
          (Real.hasDerivAt_exp (-s)).comp s hn
        convert he.const_mul (1 - q) using 1; ring
      convert h1.sub h2 using 1; ring
    have hv : HasDerivAt (fun x => q * Real.exp x + (1 - q) * Real.exp (-x))
        (q * Real.exp s - (1 - q) * Real.exp (-s)) s := by
      have h1 := (Real.hasDerivAt_exp s).const_mul q
      have h2 : HasDerivAt (fun x => (1 - q) * Real.exp (-x)) (-(1 - q) * Real.exp (-s)) s := by
        have hn : HasDerivAt (fun x => -x) (-1) s := (hasDerivAt_id' s).neg
        have he : HasDerivAt (fun x => Real.exp (-x)) (Real.exp (-s) * (-1)) s :=
          (Real.hasDerivAt_exp (-s)).comp s hn
        convert he.const_mul (1 - q) using 1; ring
      convert h1.add h2 using 1; ring
    have hdiv := hu.div hv (ne_of_gt (hden_pos s))
    have hsub := (hdiv.sub (hasDerivAt_const s (2 * q - 1))).sub (hasDerivAt_id' s)
    convert hsub using 1
    have hexp1 : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hnum : (q * Real.exp s + (1 - q) * Real.exp (-s)) * (q * Real.exp s + (1 - q) * Real.exp (-s)) -
        (q * Real.exp s - (1 - q) * Real.exp (-s)) * (q * Real.exp s - (1 - q) * Real.exp (-s)) =
        4 * q * (1 - q) := by
      calc _ = 4 * q * (1 - q) * (Real.exp s * Real.exp (-s)) := by ring
        _ = 4 * q * (1 - q) := by rw [hexp1, mul_one]
    have hdn : (q * Real.exp s + (1 - q) * Real.exp (-s)) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (ne_of_gt (hden_pos s))
    field_simp [hdn]
    linarith [hnum]
  have hddg_nonpos : ∀ s : ℝ, deriv dg s ≤ 0 := fun s => by
    rw [(hddg s).deriv]
    have hexp1 : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hsq_ge : 4 * q * (1 - q) ≤ (q * Real.exp s + (1 - q) * Real.exp (-s)) ^ 2 := by
      have : (q * Real.exp s + (1 - q) * Real.exp (-s)) ^ 2 - 4 * q * (1 - q) =
          (q * Real.exp s - (1 - q) * Real.exp (-s)) ^ 2 := by
        calc _ = (q * Real.exp s - (1 - q) * Real.exp (-s)) ^ 2 +
            4 * q * (1 - q) * (Real.exp s * Real.exp (-s) - 1) := by ring
          _ = _ := by rw [hexp1]; ring
      nlinarith [sq_nonneg (q * Real.exp s - (1 - q) * Real.exp (-s))]
    have hle1 : 4 * q * (1 - q) / (q * Real.exp s + (1 - q) * Real.exp (-s)) ^ 2 ≤ 1 :=
      (div_le_one (sq_pos_of_pos (hden_pos s))).mpr hsq_ge
    linarith
  have hdg_anti : Antitone dg :=
    antitone_of_deriv_nonpos (fun s => (hddg s).differentiableAt) hddg_nonpos
  have hdg0 : dg 0 = 0 := by dsimp only [dg]; simp; ring
  have hg0 : g 0 = 0 := by dsimp only [g]; simp
  have hgt_nonpos : g t ≤ 0 := by
    rcases le_total 0 t with ht0 | ht0
    · have hanti : AntitoneOn g (Set.Ici 0) :=
        antitoneOn_of_deriv_nonpos (convex_Ici 0)
          (fun s _ => (hdg s).continuousAt.continuousWithinAt)
          (fun s _ => (hdg s).differentiableAt.differentiableWithinAt)
          (fun s hs => by
            rw [(hdg s).deriv]
            have h0le : (0 : ℝ) ≤ s := by simpa using le_of_lt (by simpa [interior_Ici] using hs)
            simpa [hdg0] using hdg_anti h0le)
      simpa [hg0] using hanti (by simp : (0 : ℝ) ∈ Set.Ici 0) ht0 ht0
    · have hmono : MonotoneOn g (Set.Iic 0) :=
        monotoneOn_of_deriv_nonneg (convex_Iic 0)
          (fun s _ => (hdg s).continuousAt.continuousWithinAt)
          (fun s _ => (hdg s).differentiableAt.differentiableWithinAt)
          (fun s hs => by
            rw [(hdg s).deriv]
            have hsle : s ≤ (0 : ℝ) := by simpa using le_of_lt (by simpa [interior_Iic] using hs)
            simpa [hdg0] using hdg_anti hsle)
      simpa [hg0] using hmono ht0 (by simp : (0 : ℝ) ∈ Set.Iic 0) ht0
  have hexp_le : Real.exp (g t) ≤ 1 := by
    simpa [Real.exp_zero] using Real.exp_le_exp.mpr hgt_nonpos
  have hgt_exp : Real.exp (g t) =
      (q * Real.exp t + (1 - q) * Real.exp (-t)) *
        Real.exp (-((2 * q - 1) * t) - t ^ 2 / 2) := by
    dsimp only [g]
    rw [sub_eq_add_neg, sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_log (hden_pos t),
      mul_assoc, ← Real.exp_add]
    ring_nf
  rw [hgt_exp] at hexp_le
  have hmul := mul_le_mul_of_nonneg_right hexp_le (le_of_lt (Real.exp_pos (t ^ 2 / 2)))
  have hcancel : (q * Real.exp t + (1 - q) * Real.exp (-t)) *
      Real.exp (-((2 * q - 1) * t) - t ^ 2 / 2) * Real.exp (t ^ 2 / 2) =
      Real.exp (-t * (2 * q - 1)) * (q * Real.exp t + (1 - q) * Real.exp (-t)) := by
    rw [mul_assoc, ← Real.exp_add]
    have : -((2 * q - 1) * t) - t ^ 2 / 2 + t ^ 2 / 2 = -t * (2 * q - 1) := by ring
    rw [this]; ring
  linarith

/-- Product probability weight `∏_{k=1}^M p(ω_k)` of `M` i.i.d. draws from a finite distribution. -/
public def iidProdProb {κ : Type*} (M : ℕ) (p : κ → ℝ) (ω : Fin M → κ) : ℝ :=
  ∏ k : Fin M, p (ω k)

/-- Empirical mean `(1/M) ∑_{k=1}^M val(ω_k)` over `M` i.i.d. draws. -/
public noncomputable def iidEmpMean {κ : Type*} (M : ℕ) (val : κ → ℝ) (ω : Fin M → κ) : ℝ :=
  (∑ k : Fin M, val (ω k)) / (M : ℝ)

/-- Product-sum factorization `∑_{ω : Fin M → κ} ∏_k f(ω k) = (∑_i f i)^M`. -/
private theorem sum_pi_prod_eq_pow {κ : Type*} [Fintype κ] (M : ℕ) (f : κ → ℝ) :
    ∑ ω : Fin M → κ, ∏ k : Fin M, f (ω k) = (∑ i : κ, f i) ^ M := by
  have h := (Fintype.prod_sum (fun (_ : Fin M) (i : κ) => f i)).symm
  simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h

/-- Genuine finite-sample two-sided Hoeffding concentration inequality for `M` i.i.d. runs of any
`[-1, 1]`-valued estimator (in particular the 3-outcome `{+1, -1, 0}` SEQST estimator):
`ℙ(|X̄_M - μ| ≥ ε) ≤ 2 exp(-M ε² / 2)`! -/
public theorem seqst_hoeffding_concentration {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : ℕ) (hM : 0 < M) {p val : κ → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hval : ∀ i, -1 ≤ val i ∧ val i ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    let μ : ℝ := ∑ i, p i * val i
    (∑ ω : Fin M → κ, iidProdProb M p ω = 1) ∧
    (∑ ω ∈ Finset.univ.filter (fun ω : Fin M → κ => ε ≤ iidEmpMean M val ω - μ),
        iidProdProb M p ω ≤ Real.exp (-(M : ℝ) * ε ^ 2 / 2)) ∧
    (∑ ω ∈ Finset.univ.filter (fun ω : Fin M → κ => ε ≤ μ - iidEmpMean M val ω),
        iidProdProb M p ω ≤ Real.exp (-(M : ℝ) * ε ^ 2 / 2)) ∧
    (∑ ω ∈ Finset.univ.filter (fun ω : Fin M → κ => ε ≤ |iidEmpMean M val ω - μ|),
        iidProdProb M p ω ≤ 2 * Real.exp (-(M : ℝ) * ε ^ 2 / 2)) := by
  intro μ
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hprob_nn : ∀ ω : Fin M → κ, 0 ≤ iidProdProb M p ω := fun ω =>
    Finset.prod_nonneg fun k _ => hp0 (ω k)
  have hnorm : ∑ ω : Fin M → κ, iidProdProb M p ω = 1 := by
    unfold iidProdProb; rw [sum_pi_prod_eq_pow, hp1, one_pow]
  -- One-sided Chernoff/Hoeffding bound for arbitrary sign s ∈ {+1, -1}
  have hone_side : ∀ (val' : κ → ℝ), (∀ i, -1 ≤ val' i ∧ val' i ≤ 1) →
      let μ' := ∑ i, p i * val' i
      ∑ ω ∈ Finset.univ.filter (fun ω : Fin M → κ => ε ≤ iidEmpMean M val' ω - μ'),
        iidProdProb M p ω ≤ Real.exp (-(M : ℝ) * ε ^ 2 / 2) := by
    intro val' hval' μ'
    -- Take Chernoff parameter t = ε > 0: on the tail event, M ε ≤ ∑_k (val'(ω_k) - μ'), so
    -- exp(M ε²) ≤ exp(ε ∑_k (val'(ω_k) - μ')) = ∏_k exp(ε (val'(ω_k) - μ'))!
    have hmarkov : Real.exp ((M : ℝ) * ε ^ 2) *
        (∑ ω ∈ Finset.univ.filter (fun ω : Fin M → κ => ε ≤ iidEmpMean M val' ω - μ'),
          iidProdProb M p ω) ≤
        ∑ ω : Fin M → κ, iidProdProb M p ω * ∏ k : Fin M, Real.exp (ε * (val' (ω k) - μ')) := by
      rw [Finset.mul_sum]
      calc ∑ ω ∈ Finset.univ.filter (fun ω : Fin M → κ => ε ≤ iidEmpMean M val' ω - μ'),
              Real.exp ((M : ℝ) * ε ^ 2) * iidProdProb M p ω
          ≤ ∑ ω ∈ Finset.univ.filter (fun ω : Fin M → κ => ε ≤ iidEmpMean M val' ω - μ'),
              iidProdProb M p ω * ∏ k : Fin M, Real.exp (ε * (val' (ω k) - μ')) := by
            refine Finset.sum_le_sum fun ω hω => ?_
            have hge : ε ≤ iidEmpMean M val' ω - μ' := (Finset.mem_filter.mp hω).2
            have hsum_ge : (M : ℝ) * ε ≤ ∑ k : Fin M, (val' (ω k) - μ') := by
              unfold iidEmpMean at hge
              have h1 : (M : ℝ) * ε ≤ (M : ℝ) * ((∑ k : Fin M, val' (ω k)) / (M : ℝ) - μ') :=
                mul_le_mul_of_nonneg_left hge (le_of_lt hMpos)
              have h2 : (M : ℝ) * ((∑ k : Fin M, val' (ω k)) / (M : ℝ) - μ') =
                  ∑ k : Fin M, (val' (ω k) - μ') := by
                rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                  nsmul_eq_mul]
                field_simp [ne_of_gt hMpos]
              linarith
            have hexp_ge : Real.exp ((M : ℝ) * ε ^ 2) ≤
                ∏ k : Fin M, Real.exp (ε * (val' (ω k) - μ')) := by
              rw [← Real.exp_sum]
              refine Real.exp_le_exp.mpr ?_
              rw [← Finset.mul_sum]
              nlinarith
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_left hexp_ge (hprob_nn ω)
        _ ≤ ∑ ω : Fin M → κ, iidProdProb M p ω * ∏ k : Fin M, Real.exp (ε * (val' (ω k) - μ')) :=
            Finset.sum_le_univ_sum_of_nonneg fun ω =>
              mul_nonneg (hprob_nn ω) (Finset.prod_nonneg fun k _ => le_of_lt (Real.exp_pos _))
    have hmgf : ∑ ω : Fin M → κ, iidProdProb M p ω * ∏ k : Fin M, Real.exp (ε * (val' (ω k) - μ')) ≤
        Real.exp ((M : ℝ) * ε ^ 2 / 2) := by
      have hfac : ∑ ω : Fin M → κ, iidProdProb M p ω * ∏ k : Fin M, Real.exp (ε * (val' (ω k) - μ')) =
          (∑ i : κ, p i * Real.exp (ε * (val' i - μ'))) ^ M := by
        have h1 : ∀ ω : Fin M → κ,
            iidProdProb M p ω * ∏ k : Fin M, Real.exp (ε * (val' (ω k) - μ')) =
            ∏ k : Fin M, (p (ω k) * Real.exp (ε * (val' (ω k) - μ'))) := fun ω => by
          unfold iidProdProb; rw [← Finset.prod_mul_distrib]
        simp_rw [h1]
        exact sum_pi_prod_eq_pow M (fun i : κ => p i * Real.exp (ε * (val' i - μ')))
      rw [hfac]
      have hsingle := hoeffding_mgf_bound hp0 hp1 hval' ε
      have hpow := pow_le_pow_left₀
        (Finset.sum_nonneg fun i _ => mul_nonneg (hp0 i) (le_of_lt (Real.exp_pos _)))
        hsingle M
      refine le_trans hpow (le_of_eq ?_)
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hcomb := le_trans hmarkov hmgf
    have hmul := mul_le_mul_of_nonneg_left hcomb (le_of_lt (Real.exp_pos (-((M : ℝ) * ε ^ 2))))
    have hL : Real.exp (-((M : ℝ) * ε ^ 2)) * (Real.exp ((M : ℝ) * ε ^ 2) *
        ∑ ω ∈ Finset.univ.filter (fun ω : Fin M → κ => ε ≤ iidEmpMean M val' ω - μ'), iidProdProb M p ω) =
        ∑ ω ∈ Finset.univ.filter (fun ω : Fin M → κ => ε ≤ iidEmpMean M val' ω - μ'), iidProdProb M p ω := by
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    have hR : Real.exp (-((M : ℝ) * ε ^ 2)) * Real.exp ((M : ℝ) * ε ^ 2 / 2) =
        Real.exp (-(M : ℝ) * ε ^ 2 / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith
  have hup := hone_side val hval
  have hlo : ∑ ω ∈ Finset.univ.filter (fun ω : Fin M → κ => ε ≤ μ - iidEmpMean M val ω),
      iidProdProb M p ω ≤ Real.exp (-(M : ℝ) * ε ^ 2 / 2) := by
    have hneg_val : ∀ i, -1 ≤ -val i ∧ -val i ≤ 1 := fun i => ⟨by linarith [(hval i).2], by linarith [(hval i).1]⟩
    have hlo' := hone_side (fun i => -val i) hneg_val
    have hμ_neg : ∑ i, p i * (-val i) = -μ := by
      dsimp only [μ]; simp_rw [mul_neg, Finset.sum_neg_distrib]
    have hfilt : Finset.univ.filter (fun ω : Fin M → κ => ε ≤ μ - iidEmpMean M val ω) =
        Finset.univ.filter (fun ω : Fin M → κ => ε ≤ iidEmpMean M (fun i => -val i) ω - ∑ i, p i * (-val i)) := by
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hμ_neg]
      have hneg_mean : iidEmpMean M (fun i => -val i) ω = -iidEmpMean M val ω := by
        unfold iidEmpMean; simp [Finset.sum_neg_distrib, neg_div]
      rw [hneg_mean]
      constructor <;> intro h <;> linarith
    rw [hfilt]; exact hlo'
  refine ⟨hnorm, hup, hlo, ?_⟩
  have hsub : Finset.univ.filter (fun ω : Fin M → κ => ε ≤ |iidEmpMean M val ω - μ|) ⊆
      Finset.univ.filter (fun ω : Fin M → κ => ε ≤ iidEmpMean M val ω - μ) ∪
      Finset.univ.filter (fun ω : Fin M → κ => ε ≤ μ - iidEmpMean M val ω) := by
    intro ω hω
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    rcases le_total 0 (iidEmpMean M val ω - μ) with h | h
    · left; rwa [abs_of_nonneg h] at hω
    · right; rw [abs_of_nonpos h] at hω; linarith
  have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ω _ _ => hprob_nn ω)
  have h2 : ∑ ω ∈ Finset.univ.filter (fun ω : Fin M → κ => ε ≤ iidEmpMean M val ω - μ) ∪
        Finset.univ.filter (fun ω : Fin M → κ => ε ≤ μ - iidEmpMean M val ω), iidProdProb M p ω ≤
      (∑ ω ∈ Finset.univ.filter (fun ω : Fin M → κ => ε ≤ iidEmpMean M val ω - μ), iidProdProb M p ω) +
      (∑ ω ∈ Finset.univ.filter (fun ω : Fin M → κ => ε ≤ μ - iidEmpMean M val ω), iidProdProb M p ω) := by
    have hui := Finset.sum_union_inter
      (s₁ := Finset.univ.filter (fun ω : Fin M → κ => ε ≤ iidEmpMean M val ω - μ))
      (s₂ := Finset.univ.filter (fun ω : Fin M → κ => ε ≤ μ - iidEmpMean M val ω))
      (f := iidProdProb M p)
    have hinter : 0 ≤ ∑ ω ∈ Finset.univ.filter (fun ω : Fin M → κ => ε ≤ iidEmpMean M val ω - μ) ∩
        Finset.univ.filter (fun ω : Fin M → κ => ε ≤ μ - iidEmpMean M val ω), iidProdProb M p ω :=
      Finset.sum_nonneg fun ω _ => hprob_nn ω
    linarith
  linarith

/-- Repaired Eq. (13) — Dimension-Free Finite-Sample Complexity of SEQST:
for ANY Hilbert space dimension `D`, precision `ε > 0`, and desired success probability
`p_succ ∈ (0, 1)` (failure probability `δ = 1 - p_succ ∈ (0, 1)`), running
`M ≥ 2 ln(2 / (1 - p_succ)) / ε²` independent copies of the SEQST circuit guarantees
`ℙ(|X̄_M - μ| < ε) ≥ p_succ` independently of `D` and `n`! -/
public theorem seqst_repaired_eq13_sample_complexity {κ : Type*} [Fintype κ] [DecidableEq κ]
    (D M : ℕ) (_hD : 0 < D) (hM : 0 < M)
    {p val : κ → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hval : ∀ i, -1 ≤ val i ∧ val i ≤ 1)
    {ε p_succ : ℝ} (hε : 0 < ε) (hp_lt : p_succ < 1)
    (hM_req : 2 * Real.log (2 / (1 - p_succ)) / ε ^ 2 ≤ (M : ℝ)) :
    let μ : ℝ := ∑ i, p i * val i
    p_succ ≤ ∑ ω ∈ Finset.univ.filter (fun ω : Fin M → κ => |iidEmpMean M val ω - μ| < ε),
      iidProdProb M p ω := by
  intro μ
  have hδ : 0 < 1 - p_succ := by linarith
  have htail := (seqst_hoeffding_concentration M hM hp0 hp1 hval hε).2.2.2
  have hnorm := (seqst_hoeffding_concentration M hM hp0 hp1 hval hε).1
  have hbound : 2 * Real.exp (-(M : ℝ) * ε ^ 2 / 2) ≤ 1 - p_succ := by
    have h := requiredRuns_suffices M ε (1 - p_succ) hε hδ hM_req
    have heq : -((M : ℝ) * ε ^ 2) / 2 = -(M : ℝ) * ε ^ 2 / 2 := by ring
    rwa [heq] at h
  have hcompl : (∑ ω ∈ Finset.univ.filter (fun ω : Fin M → κ => |iidEmpMean M val ω - μ| < ε),
      iidProdProb M p ω) +
      (∑ ω ∈ Finset.univ.filter (fun ω : Fin M → κ => ε ≤ |iidEmpMean M val ω - μ|),
      iidProdProb M p ω) = 1 := by
    have hdisj : Disjoint
        (Finset.univ.filter (fun ω : Fin M → κ => |iidEmpMean M val ω - μ| < ε))
        (Finset.univ.filter (fun ω : Fin M → κ => ε ≤ |iidEmpMean M val ω - μ|)) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => not_lt.mpr h2 h1
    have hunion : Finset.univ.filter (fun ω : Fin M → κ => |iidEmpMean M val ω - μ| < ε) ∪
        Finset.univ.filter (fun ω : Fin M → κ => ε ≤ |iidEmpMean M val ω - μ|) = Finset.univ := by
      ext ω; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact lt_or_ge _ _
    rw [← Finset.sum_union hdisj, hunion, hnorm]
  linarith

/-! ### Section 3: Choi–Jamiolkowski Isomorphism, `χ`-Matrix Characterization, and Fig. 3 QPT Circuit (Eqs. (2)–(8), (14)) -/

/-- Maximally entangled state `|I⟩ = (1/√D) ∑_{i=0}^{D-1} |ii⟩` on `ℂ^D ⊗ ℂ^D` (Eq. (4)). -/
public noncomputable def maxEntKet (D : ℕ) : Fin D × Fin D → ℂ :=
  fun p => if p.1 = p.2 then ((Real.sqrt (D : ℝ) : ℝ) : ℂ)⁻¹ else 0

/-- Linear quantum superoperator `ℰ(ρ) = ∑_{m,n} χ_{mn} E_m ρ E_n†` in the `χ`-matrix
representation of Eqs. (3) and (5). -/
public def chiChannel {D : ℕ} {κ : Type*} [Fintype κ]
    (E : κ → Matrix (Fin D) (Fin D) ℂ) (χ : Matrix κ κ ℂ)
    (ρ : Matrix (Fin D) (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ :=
  ∑ m : κ, ∑ n : κ, χ m n • (E m * ρ * (E n)ᴴ)

/-- Choi–Jamiolkowski state `ρ_ℰ = (ℰ ⊗ I)(|I⟩⟨I|) = (1/D) ∑_{i,j,m,n} χ_{mn} (E_m |i⟩⟨j| E_n†) ⊗ |i⟩⟨j|`
of Eqs. (4) and (6). -/
public noncomputable def choiState {D : ℕ} {κ : Type*} [Fintype κ]
    (E : κ → Matrix (Fin D) (Fin D) ℂ) (χ : Matrix κ κ ℂ) :
    Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ :=
  Matrix.of fun a b =>
    ((D : ℝ) : ℂ)⁻¹ * ∑ m : κ, ∑ n : κ, χ m n * (E m a.1 a.2) * star (E n b.1 b.2)

/-- Bell-shifted basis ket `|R_k⟩ = (E_k ⊗ I) |I⟩` of Eq. (8). -/
public noncomputable def bellBasisKet {D : ℕ} (Ek : Matrix (Fin D) (Fin D) ℂ) :
    Fin D × Fin D → ℂ :=
  fun p => ((Real.sqrt (D : ℝ) : ℝ) : ℂ)⁻¹ * Ek p.1 p.2

/-- Exact Choi–Jamiolkowski isomorphism, Eq. (8) Bell-basis orthonormality, Eq. (14) `χ`-matrix
representation of `ρ_ℰ`, and channel Hermiticity / trace-preservation / complete-positivity
correspondences (Sec. II, Eqs. (3)–(8), (14)). -/
public theorem choiState_eq_eq14_and_chi_correspondence {D : ℕ} (hD : 0 < D)
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (E : κ → Matrix (Fin D) (Fin D) ℂ)
    (hE_orth : ∀ m n : κ, ((E m)ᴴ * E n).trace = if m = n then (D : ℂ) else 0)
    (χ : Matrix κ κ ℂ) :
    -- 1. Eq. (8): R = {(E_k ⊗ I)|I⟩} is orthonormal
    (∀ a b : κ, star (bellBasisKet (E a)) ⬝ᵥ bellBasisKet (E b) = if a = b then 1 else 0) ∧
    -- 2. Exact bilinear Eq. (14): ρ_ℰ = ∑_{m,n} χ_{mn} |R_m⟩⟨R_n| and ⟨R_a | ρ_ℰ | R_b⟩ = χ_{ab}
    (choiState E χ = Matrix.of fun p q =>
      ∑ m : κ, ∑ n : κ, χ m n * bellBasisKet (E m) p * star (bellBasisKet (E n) q)) ∧
    (∀ a b : κ, star (bellBasisKet (E a)) ⬝ᵥ (choiState E χ *ᵥ bellBasisKet (E b)) = χ a b) ∧
    -- 3. Channel properties from χ (Sec. II, p. 2)
    (χ.IsHermitian → ∀ ρ, ρ.IsHermitian → (chiChannel E χ ρ).IsHermitian) ∧
    ((∑ m : κ, ∑ n : κ, χ m n • ((E n)ᴴ * E m)) = 1 → ∀ ρ, (chiChannel E χ ρ).trace = ρ.trace) ∧
    (χ.PosSemidef → (choiState E χ).PosSemidef) := by
  have hDposR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hDne : ((D : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hDposR)
  have hinv_sq : (((Real.sqrt (D : ℝ) : ℝ) : ℂ)⁻¹) * (((Real.sqrt (D : ℝ) : ℝ) : ℂ)⁻¹) =
      ((D : ℝ) : ℂ)⁻¹ := by
    have hR : (Real.sqrt (D : ℝ))⁻¹ * (Real.sqrt (D : ℝ))⁻¹ = (D : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (le_of_lt hDposR)]
    have hC : (((Real.sqrt (D : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (D : ℝ))⁻¹ : ℝ) : ℂ) =
        (((D : ℝ)⁻¹ : ℝ) : ℂ) := by exact_mod_cast hR
    simpa [Complex.ofReal_inv] using hC
  have horth : ∀ a b : κ, star (bellBasisKet (E a)) ⬝ᵥ bellBasisKet (E b) =
      if a = b then 1 else 0 := by
    intro a b
    simp only [dotProduct, Pi.star_apply, bellBasisKet]
    have hrew : ∀ p : Fin D × Fin D,
        star (((Real.sqrt (D : ℝ) : ℝ) : ℂ)⁻¹ * E a p.1 p.2) *
          (((Real.sqrt (D : ℝ) : ℝ) : ℂ)⁻¹ * E b p.1 p.2) =
        ((D : ℝ) : ℂ)⁻¹ * (star (E a p.1 p.2) * E b p.1 p.2) := fun p => by
      simp only [star_mul', Complex.star_def, map_inv₀, Complex.conj_ofReal]
      calc (((Real.sqrt (D : ℝ) : ℝ) : ℂ)⁻¹ * (starRingEnd ℂ) (E a p.1 p.2)) *
            (((Real.sqrt (D : ℝ) : ℝ) : ℂ)⁻¹ * E b p.1 p.2)
          = ((((Real.sqrt (D : ℝ) : ℝ) : ℂ)⁻¹) * (((Real.sqrt (D : ℝ) : ℝ) : ℂ)⁻¹)) *
            ((starRingEnd ℂ) (E a p.1 p.2) * E b p.1 p.2) := by ring
        _ = _ := by rw [hinv_sq]
    simp_rw [hrew, ← Finset.mul_sum]
    have htr : ∑ p : Fin D × Fin D, star (E a p.1 p.2) * E b p.1 p.2 = ((E a)ᴴ * E b).trace := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp [Matrix.trace, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [htr, hE_orth a b]
    by_cases hab : a = b
    · simp only [hab, ↓reduceIte, Complex.ofReal_natCast]
      exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (ne_of_gt hD))
    · simp [hab]
  have heq14 : choiState E χ = Matrix.of fun p q =>
      ∑ m : κ, ∑ n : κ, χ m n * bellBasisKet (E m) p * star (bellBasisKet (E n) q) := by
    ext p q
    simp only [choiState, Matrix.of_apply, bellBasisKet, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    simp only [star_mul', Complex.star_def, map_inv₀, Complex.conj_ofReal]
    calc ((D : ℝ) : ℂ)⁻¹ * (χ m n * E m p.1 p.2 * (starRingEnd ℂ) (E n q.1 q.2))
        = ((((Real.sqrt (D : ℝ) : ℝ) : ℂ)⁻¹) * (((Real.sqrt (D : ℝ) : ℝ) : ℂ)⁻¹)) *
          (χ m n * E m p.1 p.2 * (starRingEnd ℂ) (E n q.1 q.2)) := by rw [hinv_sq]
      _ = _ := by ring
  have hchi_extract : ∀ a b : κ,
      star (bellBasisKet (E a)) ⬝ᵥ (choiState E χ *ᵥ bellBasisKet (E b)) = χ a b := by
    intro a b
    rw [heq14]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.of_apply]
    have hstep : ∀ p : Fin D × Fin D,
        star (bellBasisKet (E a) p) *
          ∑ q : Fin D × Fin D,
            (∑ m : κ, ∑ n : κ, χ m n * bellBasisKet (E m) p * star (bellBasisKet (E n) q)) *
              bellBasisKet (E b) q =
        ∑ m : κ, ∑ n : κ, χ m n *
          (star (bellBasisKet (E a) p) * bellBasisKet (E m) p) *
          (∑ q : Fin D × Fin D, star (bellBasisKet (E n) q) * bellBasisKet (E b) q) := fun p => by
      have h1 : (∑ q : Fin D × Fin D,
          (∑ m : κ, ∑ n : κ, χ m n * bellBasisKet (E m) p * star (bellBasisKet (E n) q)) *
            bellBasisKet (E b) q) =
          ∑ m : κ, ∑ n : κ, χ m n * bellBasisKet (E m) p *
            ∑ q : Fin D × Fin D, star (bellBasisKet (E n) q) * bellBasisKet (E b) q := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => by ring
      rw [h1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => by ring
    simp_rw [hstep]
    have hq_orth : ∀ n : κ,
        ∑ q : Fin D × Fin D, star (bellBasisKet (E n) q) * bellBasisKet (E b) q =
        if n = b then 1 else 0 := fun n => horth n b
    simp only [hq_orth, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_comm]
    have hm_orth : ∀ m : κ,
        ∑ p : Fin D × Fin D, χ m b * (star (bellBasisKet (E a) p) * bellBasisKet (E m) p) =
        χ m b * (if a = m then 1 else 0) := fun m => by
      rw [← Finset.mul_sum]; congr 1; exact horth a m
    simp_rw [hm_orth]
    simp
  refine ⟨horth, heq14, hchi_extract, ?_, ?_, ?_⟩
  · -- Hermiticity preservation
    intro hχH ρ hρH
    unfold chiChannel
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hρH, Matrix.mul_assoc]
    have hχnm : star (χ n m) = χ m n := by
      simpa [Matrix.conjTranspose_apply] using congrArg (fun M : Matrix κ κ ℂ => M m n) hχH
    rw [hχnm]
  · -- Trace preservation
    intro hTP ρ
    unfold chiChannel
    rw [Matrix.trace_sum]
    simp_rw [Matrix.trace_sum, Matrix.trace_smul]
    have hcyc : ∀ m n : κ, (E m * ρ * (E n)ᴴ).trace = ((E n)ᴴ * E m * ρ).trace := fun m n => by
      rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
    have hstep : (∑ m : κ, ∑ n : κ, χ m n • (E m * ρ * (E n)ᴴ).trace) =
        (∑ m : κ, ∑ n : κ, χ m n • ((E n)ᴴ * E m * ρ)).trace := by
      rw [Matrix.trace_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Matrix.trace_sum]
      refine Finset.sum_congr rfl fun n _ => by rw [Matrix.trace_smul, hcyc]
    rw [hstep]
    have hrew : (∑ m : κ, ∑ n : κ, χ m n • ((E n)ᴴ * E m * ρ)) =
        (∑ m : κ, ∑ n : κ, χ m n • ((E n)ᴴ * E m)) * ρ := by
      rw [Matrix.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Matrix.sum_mul]
      refine Finset.sum_congr rfl fun n _ => by rw [Matrix.smul_mul]
    rw [hrew, hTP, Matrix.one_mul]
  · -- Complete positivity: χ ≥ 0 ⇒ choiState E χ ≥ 0
    intro hχpsd
    let B : Matrix (Fin D × Fin D) κ ℂ := Matrix.of fun p m => bellBasisKet (E m) p
    have hfact : choiState E χ = B * χ * Bᴴ := by
      rw [heq14]
      ext p q
      simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, B, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => by ring
    rw [hfact]
    simpa only [Matrix.mul_assoc] using hχpsd.mul_mul_conjTranspose_same B

/-- Exact simulation of the Fig. 3 SEQST+AAPT circuit for selective quantum process tomography:
applying the Fig. 2 SEQST circuit to `ρ_ℰ = choiState E χ` with `V_a = E_a ⊗ I`, `V_b = E_b ⊗ I`,
and reference state `|ψ₀⟩ = |I⟩` yields exact readout `Re(χ_{ab})` (for `σ_x`) and `Im(χ_{ab})`
(for standard `σ_y`)! -/
public theorem fig3_seqst_aapt_circuit_exact {D : ℕ} (hD : 0 < D)
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (E : κ → Matrix (Fin D) (Fin D) ℂ)
    (hE_orth : ∀ m n : κ, ((E m)ᴴ * E n).trace = if m = n then (D : ℂ) else 0)
    (χ : Matrix κ κ ℂ) (hχH : χ.IsHermitian) (a b : κ) :
    let Va : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ :=
      Matrix.kroneckerMap (· * ·) (E a) (1 : Matrix (Fin D) (Fin D) ℂ)
    let Vb : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ :=
      Matrix.kroneckerMap (· * ·) (E b) (1 : Matrix (Fin D) (Fin D) ℂ)
    let ρF := seqstFinalState (choiState E χ) Va Vb
    (ρF * Matrix.kroneckerMap (· * ·) stdSigmaX (projState (maxEntKet D))).trace =
      (((χ a b).re : ℝ) : ℂ) ∧
    (ρF * Matrix.kroneckerMap (· * ·) stdSigmaY (projState (maxEntKet D))).trace =
      (((χ a b).im : ℝ) : ℂ) := by
  intro Va Vb ρF
  have hchoiH : (choiState E χ).IsHermitian := by
    ext p q
    simp only [Matrix.conjTranspose_apply, choiState, Matrix.of_apply, Complex.star_def,
      map_mul, map_inv₀, Complex.conj_ofReal, map_sum, Complex.conj_conj]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
    have hχnm : (starRingEnd ℂ) (χ m n) = χ n m := by
      simpa [Matrix.conjTranspose_apply, Complex.star_def] using
        congrArg (fun M : Matrix κ κ ℂ => M n m) hχH
    rw [hχnm]; ring
  have hV_act : ∀ k : κ,
      Matrix.kroneckerMap (· * ·) (E k) (1 : Matrix (Fin D) (Fin D) ℂ) *ᵥ maxEntKet D =
      bellBasisKet (E k) := by
    intro k
    funext ⟨i, j⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply,
      maxEntKet, bellBasisKet]
    rw [Fintype.sum_prod_type]
    have h1 : ∀ a1 : Fin D,
        (∑ a2 : Fin D, E k i a1 * (if j = a2 then 1 else 0) *
          (if a1 = a2 then ((Real.sqrt (D : ℝ) : ℝ) : ℂ)⁻¹ else 0)) =
        if a1 = j then ((Real.sqrt (D : ℝ) : ℝ) : ℂ)⁻¹ * E k i j else 0 := by
      intro a1
      have h2 : ∀ a2 : Fin D,
          E k i a1 * (if j = a2 then 1 else 0) *
            (if a1 = a2 then ((Real.sqrt (D : ℝ) : ℝ) : ℂ)⁻¹ else 0) =
          if a2 = j then (if a1 = j then ((Real.sqrt (D : ℝ) : ℝ) : ℂ)⁻¹ * E k i j else 0) else 0 := by
        intro a2
        by_cases hj : a2 = j
        · subst hj
          by_cases ha : a1 = a2
          · subst ha; simp [mul_comm]
          · simp [ha]
        · have hj' : j ≠ a2 := Ne.symm hj
          simp [hj, hj']
      simp_rw [h2]; simp
    simp_rw [h1]; simp
  have hEX := seqst_circuit_expectation_exact (choiState E χ) Va Vb hchoiH (maxEntKet D)
  have hVa_eq : Va *ᵥ maxEntKet D = bellBasisKet (E a) := hV_act a
  have hVb_eq : Vb *ᵥ maxEntKet D = bellBasisKet (E b) := hV_act b
  have hchi := (choiState_eq_eq14_and_chi_correspondence hD E hE_orth χ).2.2.1 a b
  simpa only [hVa_eq, hVb_eq, hchi] using hEX

/-- Circuit gate-count and ancilla-qubit resource accounting for Fig. 2 (SEQST) and Fig. 3
(SEQST+AAPT) (PDF pp. 3–4):
1. If controlled-`V_a†` and controlled-`V_b†` each take at most `f(n)` gates, Fig. 2 uses `1`
   ancilla qubit and `2 f(n) + 1` elementary gates;
2. Fig. 3 adds `n` ancilla qubits for `|I⟩` (total `n + 1` ancillas) and `2n` elementary single-
   and two-qubit gates (`n` Hadamards + `n` CNOTs) to prepare `|I⟩` plus `2n` gates to measure in
   the `|I⟩` basis (`4n = O(n)` extra gates, total `2 f(n) + 4n + 1`). -/
public theorem seqst_and_aapt_circuit_resources (n f_n : ℕ) :
    let seqstAncillas := 1
    let seqstGates := 1 + f_n + f_n
    let bellPrepGates := n + n
    let aaptAncillas := n + seqstAncillas
    let aaptExtraGates := bellPrepGates + bellPrepGates
    let aaptTotalGates := seqstGates + aaptExtraGates
    seqstAncillas = 1 ∧ seqstGates = 2 * f_n + 1 ∧
    aaptAncillas = n + 1 ∧ aaptExtraGates = 4 * n ∧
    aaptTotalGates = 2 * f_n + 4 * n + 1 := by
  omega

/-! ### Section 4: Exact Fig. 4 SEQPT Circuit & Complex Projective 2-Design Averages (Eqs. (15)–(16)) -/

/-- Final ancilla-system state `ρ_F(ψ)` of the Fig. 4 SEQPT circuit on input `|0⟩⟨0| ⊗ |ψ⟩⟨ψ|`:
apply `H_anc`, filled-control `E_a†`, open-control `E_b†`, and then channel `I_anc ⊗ ℰ`. -/
public noncomputable def seqptFinalState {D : ℕ} {κ : Type*} [Fintype κ] [DecidableEq (Fin D)]
    (E : κ → Matrix (Fin D) (Fin D) ℂ) (χ : Matrix κ κ ℂ)
    (Ea Eb : Matrix (Fin D) (Fin D) ℂ) (ψ : Fin D → ℂ) :
    Matrix (Fin 2 × Fin D) (Fin 2 × Fin D) ℂ :=
  let ρpre := seqstFinalState (projState ψ) Ea Eb
  Matrix.of fun p q =>
    (chiChannel E χ (Matrix.of fun i j => ρpre (p.1, i) (q.1, j))) p.2 q.2

/-- Exact single-state readout of the Fig. 4 SEQPT circuit:
for any pure input state `|ψ⟩` and any Hermitian `χ`-matrix, measuring `σ_x ⊗ |ψ⟩⟨ψ|` and standard
`σ_y ⊗ |ψ⟩⟨ψ|` produces the real and imaginary parts of
`∑_{m,n} χ_{mn} ⟨ψ| E_m E_a† |ψ⟩ ⟨ψ| E_b E_n† |ψ⟩`. -/
public theorem fig4_seqpt_circuit_exact {D : ℕ} {κ : Type*} [Fintype κ]
    (E : κ → Matrix (Fin D) (Fin D) ℂ) (χ : Matrix κ κ ℂ) (hχH : χ.IsHermitian)
    (Ea Eb : Matrix (Fin D) (Fin D) ℂ) (ψ : Fin D → ℂ) :
    let z : ℂ := ∑ m : κ, ∑ n : κ, χ m n *
      (star ψ ⬝ᵥ ((E m * Eaᴴ) *ᵥ ψ)) * (star ψ ⬝ᵥ ((Eb * (E n)ᴴ) *ᵥ ψ))
    (seqptFinalState E χ Ea Eb ψ * Matrix.kroneckerMap (· * ·) stdSigmaX (projState ψ)).trace =
      ((z.re : ℝ) : ℂ) ∧
    (seqptFinalState E χ Ea Eb ψ * Matrix.kroneckerMap (· * ·) stdSigmaY (projState ψ)).trace =
      ((z.im : ℝ) : ℂ) := by
  intro z
  have hpre_block : ∀ (a b : Fin 2),
      (Matrix.of fun i j => seqstFinalState (projState ψ) Ea Eb (a, i) (b, j)) =
      (1 / 2 : ℂ) • ((if a = 0 then Ebᴴ else Eaᴴ) * projState ψ * (if b = 0 then Eb else Ea)) := by
    intro a b; ext i j
    simp [seqstFinalState_apply]
  have hquad_mat : ∀ (U W : Matrix (Fin D) (Fin D) ℂ),
      (chiChannel E χ (Uᴴ * projState ψ * W) * projState ψ).trace =
      ∑ m : κ, ∑ n : κ, χ m n *
        (star ψ ⬝ᵥ ((E m * Uᴴ) *ᵥ ψ)) * (star ψ ⬝ᵥ ((W * (E n)ᴴ) *ᵥ ψ)) := by
    intro U W
    unfold chiChannel
    rw [Matrix.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Matrix.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, mul_assoc (χ m n)]
    congr 1
    -- Compute Tr(E_m Uᴴ |ψ⟩⟨ψ| W E_nᴴ |ψ⟩⟨ψ|) = ⟨ψ| E_m Uᴴ |ψ⟩ ⟨ψ| W E_nᴴ |ψ⟩
    have htr_rank1 : ∀ (A B : Matrix (Fin D) (Fin D) ℂ),
        (A * projState ψ * B * projState ψ).trace =
        (star ψ ⬝ᵥ (A *ᵥ ψ)) * (star ψ ⬝ᵥ (B *ᵥ ψ)) := by
      intro A B
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, projState, Matrix.of_apply,
        dotProduct, Matrix.mulVec, Pi.star_apply]
      have h1 : ∀ i j : Fin D,
          (A * Matrix.of fun a b => ψ a * star (ψ b)) i j =
          (∑ k : Fin D, A i k * ψ k) * star (ψ j) := fun i j => by
        simp only [Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
      have h2 : ∀ i : Fin D,
          ∑ j : Fin D,
            (∑ k : Fin D, (∑ l : Fin D, A i l * (ψ l * star (ψ k))) * B k j) * (ψ j * star (ψ i)) =
          (star (ψ i) * ∑ l : Fin D, A i l * ψ l) *
            (∑ k : Fin D, star (ψ k) * ∑ j : Fin D, B k j * ψ j) := fun i => by
        have hstep : ∀ k : Fin D,
            (∑ l : Fin D, A i l * (ψ l * star (ψ k))) =
            (∑ l : Fin D, A i l * ψ l) * star (ψ k) := fun k => by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun l _ => by ring
        simp_rw [hstep]
        calc ∑ j : Fin D, (∑ k : Fin D, (∑ l : Fin D, A i l * ψ l) * star (ψ k) * B k j) *
                (ψ j * star (ψ i))
            = ∑ j : Fin D, ∑ k : Fin D,
                (star (ψ i) * ∑ l : Fin D, A i l * ψ l) * (star (ψ k) * (B k j * ψ j)) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
          _ = ∑ k : Fin D, ∑ j : Fin D,
                (star (ψ i) * ∑ l : Fin D, A i l * ψ l) * (star (ψ k) * (B k j * ψ j)) :=
              Finset.sum_comm
          _ = _ := by
              conv_rhs => rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [← Finset.mul_sum, ← Finset.mul_sum]
      rw [Finset.sum_congr rfl fun i _ => h2 i, ← Finset.sum_mul]
    have hassoc : E m * (Uᴴ * projState ψ * W) * (E n)ᴴ * projState ψ =
        (E m * Uᴴ) * projState ψ * (W * (E n)ᴴ) * projState ψ := by
      simp only [Matrix.mul_assoc]
    rw [hassoc]
    exact htr_rank1 (E m * Uᴴ) (W * (E n)ᴴ)
  have htr_A : ∀ A : Matrix (Fin 2) (Fin 2) ℂ,
      (seqptFinalState E χ Ea Eb ψ * Matrix.kroneckerMap (· * ·) A (projState ψ)).trace =
      (1 / 2 : ℂ) * ∑ a : Fin 2, ∑ b : Fin 2, A b a *
        (chiChannel E χ ((if a = 0 then Ebᴴ else Eaᴴ) * projState ψ * (if b = 0 then Eb else Ea)) *
          projState ψ).trace := by
    intro A
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, seqptFinalState,
      Matrix.kroneckerMap_apply, Matrix.of_apply]
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hsplit : ∀ i : Fin D,
        (∑ x : Fin 2 × Fin D,
          chiChannel E χ (Matrix.of fun r s => seqstFinalState (projState ψ) Ea Eb (a, r) (x.1, s)) i x.2 *
          (A x.1 a * projState ψ x.2 i)) =
        ∑ b : Fin 2, (1 / 2 : ℂ) * A b a *
          ∑ j : Fin D,
            chiChannel E χ ((if a = 0 then Ebᴴ else Eaᴴ) * projState ψ * (if b = 0 then Eb else Ea)) i j *
            projState ψ j i := fun i => by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ => ?_
      dsimp only
      rw [hpre_block a b]
      have hlin : chiChannel E χ ((1 / 2 : ℂ) • ((if a = 0 then Ebᴴ else Eaᴴ) * projState ψ * (if b = 0 then Eb else Ea))) =
          (1 / 2 : ℂ) • chiChannel E χ ((if a = 0 then Ebᴴ else Eaᴴ) * projState ψ * (if b = 0 then Eb else Ea)) := by
        unfold chiChannel
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Matrix.mul_smul, Matrix.smul_mul, smul_comm]
      rw [hlin, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by simp only [Matrix.smul_apply, smul_eq_mul]; ring
    simp_rw [hsplit]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.mul_sum, mul_assoc]
  have hconj_z : (∑ m : κ, ∑ n : κ, χ m n *
      (star ψ ⬝ᵥ ((E m * Ebᴴ) *ᵥ ψ)) * (star ψ ⬝ᵥ ((Ea * (E n)ᴴ) *ᵥ ψ))) = star z := by
    dsimp only [z]
    simp_rw [star_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    have hχmn : star (χ n m) = χ m n := by
      simpa [Matrix.conjTranspose_apply] using congrArg (fun M : Matrix κ κ ℂ => M m n) hχH
    have hst : ∀ (M : Matrix (Fin D) (Fin D) ℂ),
        star (star ψ ⬝ᵥ (M *ᵥ ψ)) = star ψ ⬝ᵥ (Mᴴ *ᵥ ψ) := fun M => by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.conjTranspose_apply, star_sum]
      calc ∑ i : Fin D, star (star (ψ i) * ∑ j : Fin D, M i j * ψ j)
          = ∑ i : Fin D, ∑ j : Fin D, star (ψ j) * (star (M i j) * ψ i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [star_mul', star_star, star_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by simp only [star_mul']; ring
        _ = ∑ j : Fin D, star (ψ j) * ∑ i : Fin D, star (M i j) * ψ i := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
    simp only [star_mul', hχmn, hst, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    ring
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  constructor
  · rw [htr_A stdSigmaX]
    simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte, h10,
      stdSigmaX, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, zero_mul, one_mul, zero_add, add_zero]
    rw [hquad_mat Eb Ea, hquad_mat Ea Eb, hconj_z]
    have hre : star z + z = 2 * ((z.re : ℝ) : ℂ) := by
      apply Complex.ext
      · simp; ring
      · simp
    rw [hre]; ring
  · rw [htr_A stdSigmaY]
    simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte, h10,
      stdSigmaY, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, zero_mul, zero_add, add_zero]
    rw [hquad_mat Eb Ea, hquad_mat Ea Eb, hconj_z]
    have him : Complex.I * star z + -Complex.I * z = 2 * ((z.im : ℝ) : ℂ) := by
      apply Complex.ext
      · simp; ring
      · simp
    rw [him]; ring

/-- Exact complex projective 2-design property on `ℂ^D` (Sec. IV, p. 4):
`∑_k w_k (|ψ_k⟩⟨ψ_k| ⊗ |ψ_k⟩⟨ψ_k|) = (I + S) / (D (D + 1))`. -/
public def IsComplex2Design {D N : ℕ} (w : Fin N → ℝ) (ψ : Fin N → Fin D → ℂ) : Prop :=
  ∀ a b c d : Fin D,
    ∑ k : Fin N, (w k : ℂ) * (ψ k a * star (ψ k b)) * (ψ k c * star (ψ k d)) =
      ((if a = b ∧ c = d then (1 : ℂ) else 0) + (if a = d ∧ c = b then 1 else 0)) /
        (((D : ℂ)) * ((D : ℂ) + 1))

/-- Complex 2-design quadratic expectation identity: for ANY two `D × D` matrices `A, B`,
`𝔼_{2-design}[⟨ψ|A|ψ⟩ ⟨ψ|B|ψ⟩] = (Tr(A) Tr(B) + Tr(A B)) / (D (D + 1))`. -/
public theorem twoDesign_quadratic_average {D N : ℕ}
    {w : Fin N → ℝ} {ψ : Fin N → Fin D → ℂ} (h2d : IsComplex2Design w ψ)
    (A B : Matrix (Fin D) (Fin D) ℂ) :
    ∑ k : Fin N, (w k : ℂ) * (star (ψ k) ⬝ᵥ (A *ᵥ ψ k)) * (star (ψ k) ⬝ᵥ (B *ᵥ ψ k)) =
      (A.trace * B.trace + (A * B).trace) / ((D : ℂ) * ((D : ℂ) + 1)) := by
  have hexp : ∑ k : Fin N, (w k : ℂ) * (star (ψ k) ⬝ᵥ (A *ᵥ ψ k)) * (star (ψ k) ⬝ᵥ (B *ᵥ ψ k)) =
      ∑ b : Fin D, ∑ a : Fin D, ∑ d : Fin D, ∑ c : Fin D,
        (A b a * B d c) *
          (∑ k : Fin N, (w k : ℂ) * (ψ k a * star (ψ k b)) * (ψ k c * star (ψ k d))) := by
    have hk : ∀ k : Fin N,
        (w k : ℂ) * (star (ψ k) ⬝ᵥ (A *ᵥ ψ k)) * (star (ψ k) ⬝ᵥ (B *ᵥ ψ k)) =
        ∑ b : Fin D, ∑ a : Fin D, ∑ d : Fin D, ∑ c : Fin D,
          (A b a * B d c) * ((w k : ℂ) * (ψ k a * star (ψ k b)) * (ψ k c * star (ψ k d))) := fun k => by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
      have hA : (w k : ℂ) * (∑ b : Fin D, star (ψ k b) * ∑ a : Fin D, A b a * ψ k a) =
          ∑ b : Fin D, ∑ a : Fin D, (w k : ℂ) * (star (ψ k b) * (A b a * ψ k a)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
      rw [hA, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => by ring
    simp_rw [hk]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => by rw [← Finset.mul_sum]
  rw [hexp]
  have hsub2d : (∑ b : Fin D, ∑ a : Fin D, ∑ d : Fin D, ∑ c : Fin D,
      A b a * B d c * ∑ k : Fin N, (w k : ℂ) * (ψ k a * star (ψ k b)) * (ψ k c * star (ψ k d))) =
      ∑ b : Fin D, ∑ a : Fin D, ∑ d : Fin D, ∑ c : Fin D,
        A b a * B d c * (((if a = b ∧ c = d then (1 : ℂ) else 0) +
          (if a = d ∧ c = b then 1 else 0)) / ((D : ℂ) * ((D : ℂ) + 1))) :=
    Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => by rw [h2d a b c d]
  rw [hsub2d]
  have hpull : (∑ b : Fin D, ∑ a : Fin D, ∑ d : Fin D, ∑ c : Fin D,
      A b a * B d c * (((if a = b ∧ c = d then (1 : ℂ) else 0) +
        (if a = d ∧ c = b then 1 else 0)) / ((D : ℂ) * ((D : ℂ) + 1)))) =
      (∑ b : Fin D, ∑ a : Fin D, ∑ d : Fin D, ∑ c : Fin D,
        (A b a * B d c * (if a = b ∧ c = d then 1 else 0) +
         A b a * B d c * (if a = d ∧ c = b then 1 else 0))) / ((D : ℂ) * ((D : ℂ) + 1)) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun c _ => by ring
  rw [hpull]
  congr 1
  simp_rw [Finset.sum_add_distrib]
  congr 1
  · -- Term 1: ∑_{b,a,d,c} A_{ba} B_{dc} δ_{ab} δ_{cd} = Tr(A) Tr(B)
    have h1 : ∀ b a d : Fin D,
        (∑ c : Fin D, A b a * B d c * if a = b ∧ c = d then 1 else 0) =
        if a = b then A b b * B d d else 0 := fun b a d => by
      by_cases hab : a = b
      · subst hab; simp
      · simp [hab]
    simp_rw [h1]
    have h2 : ∀ b a : Fin D,
        (∑ d : Fin D, if a = b then A b b * B d d else 0) =
        if a = b then A b b * B.trace else 0 := fun b a => by
      by_cases hab : a = b
      · subst hab; simp [Matrix.trace, Finset.mul_sum]
      · simp [hab]
    simp_rw [h2]
    simp [Matrix.trace, Finset.sum_mul]
  · -- Term 2: ∑_{b,a,d,c} A_{ba} B_{dc} δ_{ad} δ_{cb} = Tr(A B)
    have h1 : ∀ b a d : Fin D,
        (∑ c : Fin D, A b a * B d c * if a = d ∧ c = b then 1 else 0) =
        if a = d then A b d * B d b else 0 := fun b a d => by
      by_cases had : a = d
      · subst had; simp
      · simp [had]
    simp_rw [h1]
    have h2 : ∀ b a : Fin D,
        (∑ d : Fin D, if a = d then A b d * B d b else 0) = A b a * B a b := fun b a => by
      simp
    simp_rw [h2]
    simp [Matrix.trace, Matrix.mul_apply]

/-- Exact derivation of Eqs. (15) and (16) (PDF p. 4):
averaging the Fig. 4 SEQPT circuit output over ANY complex projective 2-design `(w, ψ)` for any
trace-preserving Hermitian channel `ℰ` in an orthogonal operator basis `{E_m}` yields
* **Eq. (15)**: `∑_k w_k ⟨σ_x ⊗ |ψ_k⟩⟨ψ_k|⟩ = (D Re(χ_{ab}) + δ_{ab}) / (D + 1)`,
* **Eq. (16)**: `∑_k w_k ⟨σ_y ⊗ |ψ_k⟩⟨ψ_k|⟩ = D Im(χ_{ab}) / (D + 1)`! -/
public theorem seqpt_twoDesign_eq15_eq16 {D N : ℕ} (hD : 0 < D)
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (E : κ → Matrix (Fin D) (Fin D) ℂ)
    (hE_orthL : ∀ m n : κ, ((E m)ᴴ * E n).trace = if m = n then (D : ℂ) else 0)
    (hE_orthR : ∀ m n : κ, (E m * (E n)ᴴ).trace = if m = n then (D : ℂ) else 0)
    (χ : Matrix κ κ ℂ) (hχH : χ.IsHermitian)
    (hTP : (∑ m : κ, ∑ n : κ, χ m n • ((E n)ᴴ * E m)) = 1)
    {w : Fin N → ℝ} {ψ : Fin N → Fin D → ℂ} (h2d : IsComplex2Design w ψ) (a b : κ) :
    (∑ k : Fin N, w k *
      (seqptFinalState E χ (E a) (E b) (ψ k) *
        Matrix.kroneckerMap (· * ·) stdSigmaX (projState (ψ k))).trace.re) =
      ((D : ℝ) * (χ a b).re + (if a = b then 1 else 0)) / ((D : ℝ) + 1) ∧
    (∑ k : Fin N, w k *
      (seqptFinalState E χ (E a) (E b) (ψ k) *
        Matrix.kroneckerMap (· * ·) stdSigmaY (projState (ψ k))).trace.re) =
      (D : ℝ) * (χ a b).im / ((D : ℝ) + 1) := by
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hDne : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hD)
  have hD1ne : ((D : ℂ) + 1) ≠ 0 := by
    have : (0 : ℝ) < (D : ℝ) + 1 := by linarith
    exact_mod_cast (ne_of_gt this)
  -- Compute exact complex average ∑_k w_k z(ψ_k) = (D χ_{ab} + δ_{ab}) / (D + 1)
  have havgC : (∑ k : Fin N, (w k : ℂ) *
      (∑ m : κ, ∑ n : κ, χ m n *
        (star (ψ k) ⬝ᵥ ((E m * (E a)ᴴ) *ᵥ ψ k)) *
        (star (ψ k) ⬝ᵥ ((E b * (E n)ᴴ) *ᵥ ψ k)))) =
      ((D : ℂ) * χ a b + (if a = b then 1 else 0)) / ((D : ℂ) + 1) := by
    have hswap : (∑ k : Fin N, (w k : ℂ) *
        (∑ m : κ, ∑ n : κ, χ m n *
          (star (ψ k) ⬝ᵥ ((E m * (E a)ᴴ) *ᵥ ψ k)) *
          (star (ψ k) ⬝ᵥ ((E b * (E n)ᴴ) *ᵥ ψ k)))) =
        ∑ m : κ, ∑ n : κ, χ m n *
          (∑ k : Fin N, (w k : ℂ) *
            (star (ψ k) ⬝ᵥ ((E m * (E a)ᴴ) *ᵥ ψ k)) *
            (star (ψ k) ⬝ᵥ ((E b * (E n)ᴴ) *ᵥ ψ k))) := by
      have hk : ∀ k : Fin N,
          (w k : ℂ) * (∑ m : κ, ∑ n : κ, χ m n *
            (star (ψ k) ⬝ᵥ ((E m * (E a)ᴴ) *ᵥ ψ k)) *
            (star (ψ k) ⬝ᵥ ((E b * (E n)ᴴ) *ᵥ ψ k))) =
          ∑ m : κ, ∑ n : κ, χ m n * ((w k : ℂ) *
            (star (ψ k) ⬝ᵥ ((E m * (E a)ᴴ) *ᵥ ψ k)) *
            (star (ψ k) ⬝ᵥ ((E b * (E n)ᴴ) *ᵥ ψ k))) := fun k => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by ring
      simp_rw [hk]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => by rw [← Finset.mul_sum]
    rw [hswap]
    simp_rw [twoDesign_quadratic_average h2d]
    have hpull : (∑ m : κ, ∑ n : κ, χ m n *
        (((E m * (E a)ᴴ).trace * (E b * (E n)ᴴ).trace +
          (E m * (E a)ᴴ * (E b * (E n)ᴴ)).trace) / ((D : ℂ) * ((D : ℂ) + 1)))) =
        ((∑ m : κ, ∑ n : κ, χ m n * ((E m * (E a)ᴴ).trace * (E b * (E n)ᴴ).trace)) +
         (∑ m : κ, ∑ n : κ, χ m n * (E m * (E a)ᴴ * (E b * (E n)ᴴ)).trace)) /
          ((D : ℂ) * ((D : ℂ) + 1)) := by
      rw [← Finset.sum_add_distrib]
      have h1 : ∀ m : κ,
          (∑ n : κ, χ m n * ((E m * (E a)ᴴ).trace * (E b * (E n)ᴴ).trace)) +
          (∑ n : κ, χ m n * (E m * (E a)ᴴ * (E b * (E n)ᴴ)).trace) =
          ∑ n : κ, (χ m n * ((E m * (E a)ᴴ).trace * (E b * (E n)ᴴ).trace) +
            χ m n * (E m * (E a)ᴴ * (E b * (E n)ᴴ)).trace) := fun m => (Finset.sum_add_distrib).symm
      rw [Finset.sum_congr rfl fun m _ => h1 m, Finset.sum_div]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun n _ => by ring
    rw [hpull]
    have hterm1 : ∑ m : κ, ∑ n : κ, χ m n * ((E m * (E a)ᴴ).trace * (E b * (E n)ᴴ).trace) =
        (D : ℂ) * (D : ℂ) * χ a b := by
      simp_rw [hE_orthR]
      have h1 : ∀ m : κ,
          (∑ n : κ, χ m n * ((if m = a then (D : ℂ) else 0) * (if b = n then (D : ℂ) else 0))) =
          if m = a then (D : ℂ) * (D : ℂ) * χ a b else 0 := fun m => by
        by_cases hma : m = a
        · subst hma
          have : ∀ n : κ, χ m n * ((D : ℂ) * if b = n then (D : ℂ) else 0) =
              if b = n then (D : ℂ) * (D : ℂ) * χ m b else 0 := fun n => by
            by_cases hbn : b = n
            · subst hbn; simp; ring
            · simp [hbn]
          simp only [↓reduceIte]
          simp_rw [this]; simp
        · simp [hma]
      simp_rw [h1]; simp
    have hterm2 : ∑ m : κ, ∑ n : κ, χ m n * (E m * (E a)ᴴ * (E b * (E n)ᴴ)).trace =
        if a = b then (D : ℂ) else 0 := by
      have hcyc : ∀ m n : κ,
          (E m * (E a)ᴴ * (E b * (E n)ᴴ)).trace = ((E a)ᴴ * E b * ((E n)ᴴ * E m)).trace := fun m n => by
        calc (E m * (E a)ᴴ * (E b * (E n)ᴴ)).trace
            = (E m * ((E a)ᴴ * E b * (E n)ᴴ)).trace := by simp only [Matrix.mul_assoc]
          _ = (((E a)ᴴ * E b * (E n)ᴴ) * E m).trace := Matrix.trace_mul_comm _ _
          _ = ((E a)ᴴ * E b * ((E n)ᴴ * E m)).trace := by simp only [Matrix.mul_assoc]
      simp_rw [hcyc]
      have hsm : ∀ m n : κ,
          χ m n * ((E a)ᴴ * E b * ((E n)ᴴ * E m)).trace =
          ((E a)ᴴ * E b * (χ m n • ((E n)ᴴ * E m))).trace := fun m n => by
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      simp_rw [hsm, ← Matrix.trace_sum, ← Matrix.mul_sum]
      rw [hTP, Matrix.mul_one, hE_orthL a b]
    rw [hterm1, hterm2]
    field_simp [hDne, hD1ne]
    by_cases hab : a = b <;> simp [hab] <;> ring
  have hEqF := fun k => fig4_seqpt_circuit_exact E χ hχH (E a) (E b) (ψ k)
  constructor
  · have hre := congrArg Complex.re havgC
    have hLHS : (∑ k : Fin N, (w k : ℂ) *
        (∑ m : κ, ∑ n : κ, χ m n *
          (star (ψ k) ⬝ᵥ ((E m * (E a)ᴴ) *ᵥ ψ k)) *
          (star (ψ k) ⬝ᵥ ((E b * (E n)ᴴ) *ᵥ ψ k)))).re =
        ∑ k : Fin N, w k *
          (seqptFinalState E χ (E a) (E b) (ψ k) *
            Matrix.kroneckerMap (· * ·) stdSigmaX (projState (ψ k))).trace.re := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hkX := (hEqF k).1
      rw [hkX]; simp [Complex.mul_re]
    rw [hLHS] at hre
    rw [hre]
    have hRHS : (((D : ℂ) * χ a b + (if a = b then 1 else 0)) / ((D : ℂ) + 1)).re =
        ((D : ℝ) * (χ a b).re + (if a = b then 1 else 0)) / ((D : ℝ) + 1) := by
      have hcast : ((D : ℂ) + 1) = (((D : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.div_ofReal_re]
      by_cases hab : a = b <;> simp [hab, Complex.mul_re]
    exact hRHS
  · have him := congrArg Complex.im havgC
    have hLHS : (∑ k : Fin N, (w k : ℂ) *
        (∑ m : κ, ∑ n : κ, χ m n *
          (star (ψ k) ⬝ᵥ ((E m * (E a)ᴴ) *ᵥ ψ k)) *
          (star (ψ k) ⬝ᵥ ((E b * (E n)ᴴ) *ᵥ ψ k)))).im =
        ∑ k : Fin N, w k *
          (seqptFinalState E χ (E a) (E b) (ψ k) *
            Matrix.kroneckerMap (· * ·) stdSigmaY (projState (ψ k))).trace.re := by
      rw [Complex.im_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hkY := (hEqF k).2
      rw [hkY]; simp [Complex.mul_im]
    rw [hLHS] at him
    rw [him]
    have hRHS : (((D : ℂ) * χ a b + (if a = b then 1 else 0)) / ((D : ℂ) + 1)).im =
        (D : ℝ) * (χ a b).im / ((D : ℝ) + 1) := by
      have hcast : ((D : ℂ) + 1) = (((D : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.div_ofReal_im]
      by_cases hab : a = b <;> simp [hab, Complex.mul_im]
    exact hRHS

/-- Explicit complex projective 2-design on `ℂ²`: the 6 Pauli eigenstates
`{|0⟩, |1⟩, |+⟩, |-⟩, |+i⟩, |-i⟩}` with uniform weights `1/6` satisfy `IsComplex2Design`
(proving non-vacuity of the 2-design framework of Sec. IV). -/
public theorem qubit_sixState_isComplex2Design :
    let s : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
    let states : Fin 6 → Fin 2 → ℂ :=
      ![![1, 0], ![0, 1], ![s, s], ![s, -s], ![s, Complex.I * s], ![s, -Complex.I * s]]
    IsComplex2Design (fun _ : Fin 6 => (1 / 6 : ℝ)) states := by
  intro s states a b c d
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 2 = (1 / 2 : ℂ) := by
    rw [sq]; exact inv_sqrt_two_mul_self
  have hs4 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 4 = (1 / 4 : ℂ) := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hs2]; norm_num
  have hI4 : Complex.I ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Complex.I_sq]; norm_num
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    (simp [Fin.sum_univ_six, states, s];
     try (ring_nf; simp [hs4, Complex.I_sq, hI4]; try ring))

/-! ### Section 5: Confirmed Source Errata Witnesses (`e001`, `e002`) -/

/-- Confirmed erratum `e001` (Sec. SEQST, PDF p. 3, Eqs. (11)–(12)):
in the state-tomography section (prior to QPT), Eqs. (11)–(12) misprint the targeted matrix
element as `Re χ_{ab}` and `Im χ_{ab}` instead of `Re α_{ab}` and `Im α_{ab}` from Eq. (10).
We verify explicitly on a qubit state `ρ` with `α_{01} = 1/4 + (1/3) i` that the Fig. 2 SEQST
circuit with `V_0 = I`, `V_1 = σ_x` extracts `Re(α_{01}) = 1/4` and `Im(α_{01}) = 1/3` (using
standard `σ_y = !![0, -i; i, 0]`). -/
public theorem erratum_e001_eq11_eq12_chi_typo :
    let α01 : ℂ := (1 / 4 : ℂ) + (1 / 3 : ℂ) * Complex.I
    let ρ : Matrix (Fin 2) (Fin 2) ℂ := !![(1 / 2 : ℂ), α01; star α01, (1 / 2 : ℂ)]
    let ψ₀ : Fin 2 → ℂ := ![1, 0]
    (seqstFinalState ρ (1 : Matrix (Fin 2) (Fin 2) ℂ) stdSigmaX *
      Matrix.kroneckerMap (· * ·) stdSigmaX (projState ψ₀)).trace.re = (1 / 4 : ℝ) ∧
    (seqstFinalState ρ (1 : Matrix (Fin 2) (Fin 2) ℂ) stdSigmaX *
      Matrix.kroneckerMap (· * ·) stdSigmaY (projState ψ₀)).trace.re = (1 / 3 : ℝ) := by
  intro α01 ρ ψ₀
  have hρH : ρ.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ρ]
  have h := seqst_circuit_expectation_exact ρ 1 stdSigmaX hρH ψ₀
  dsimp only at h
  have hα : star ((1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ψ₀) ⬝ᵥ (ρ *ᵥ (stdSigmaX *ᵥ ψ₀)) = α01 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, stdSigmaX, ρ, ψ₀]
  rw [hα] at h
  have hre : α01.re = 1 / 4 := by simp [α01]
  have him : α01.im = 1 / 3 := by simp [α01]
  exact ⟨by rw [h.1, hre]; simp, by rw [h.2, him]; simp⟩

/-- Confirmed erratum `e002` (Sec. SEQST, PDF p. 3, Eq. (13)):
the paper prints `M ≥ 2 ln(2 / p) / ε²` while explicitly calling `p` the *"probability of success"*
(twice on p. 3) rather than the failure probability `δ = 1 - p`:
1. At success probability `p = 1`, the printed formula yields a FINITE run count
   `2 ln(2) / ε² < ∞`, yet for a fair `{+1, -1}` coin (`μ = 0`) and `ε = 1/2`, EVERY finite `M ≥ 1`
   has strictly positive failure probability `ℙ(|X̄_M - 0| ≥ 1/2) ≥ 2^{-M} > 0` (so success
   probability `1` is mathematically impossible for any finite `M`!);
2. At `p = 99/100` (99% success probability), the printed formula `2 ln(2 / (99/100)) / ε²` is
   strictly smaller (by more than a factor of 7) than the repaired bound `2 ln(2 / (1/100)) / ε²`. -/
public theorem erratum_e002_eq13_success_prob_confusion :
    -- 1. Printed Eq. (13) gives finite M = 2 ln 2 / ε² at p = 1, but for fair ±1 coin EVERY M ≥ 1
    --    has strictly positive failure probability ≥ (1/2)^M > 0 (success probability < 1):
    (∀ (M : ℕ), 0 < M →
      let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
      let val : Fin 2 → ℝ := ![1, -1]
      (1 / 2 : ℝ) ^ M ≤
        ∑ ω ∈ Finset.univ.filter (fun ω : Fin M → Fin 2 => (1 / 2 : ℝ) ≤ |iidEmpMean M val ω - 0|),
          iidProdProb M p ω ∧
      0 < (1 / 2 : ℝ) ^ M) ∧
    -- 2. At p = 99/100, printed requiredRuns ε (99/100) < requiredRuns ε (1 - 99/100) by > 7×:
    (∀ {ε : ℝ}, 0 < ε →
      7 * requiredRuns ε (99 / 100) < requiredRuns ε (1 - 99 / 100)) := by
  constructor
  · intro M hM p val
    let ω0 : Fin M → Fin 2 := fun _ => 0
    have hmem : ω0 ∈ Finset.univ.filter (fun ω : Fin M → Fin 2 => (1 / 2 : ℝ) ≤ |iidEmpMean M val ω - 0|) := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hmean : iidEmpMean M val ω0 = 1 := by
        unfold iidEmpMean
        have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hM)
        simp [ω0, val, hMne]
      rw [hmean]; norm_num
    have hprob0 : iidProdProb M p ω0 = (1 / 2 : ℝ) ^ M := by
      unfold iidProdProb; simp [ω0, p]
    have hle := Finset.single_le_sum
      (f := iidProdProb M p)
      (fun ω _ => Finset.prod_nonneg fun k _ => by
        have hk : ω k = 0 ∨ ω k = 1 := by omega
        rcases hk with hk | hk <;> simp [hk, p])
      hmem
    rw [hprob0] at hle
    exact ⟨hle, by positivity⟩
  · intro ε hε
    unfold requiredRuns
    have hε2 : (0 : ℝ) < ε ^ 2 := sq_pos_of_pos hε
    rw [mul_div_assoc', div_lt_div_iff_of_pos_right hε2]
    -- Need 7 * (2 * log (200 / 99)) < 2 * log 200, i.e., (200 / 99)^7 < 200
    -- Note 200 / 99 < 2.021, 2.021^7 < 138 < 200!
    have hlog_lt : 7 * Real.log (2 / (99 / 100 : ℝ)) < Real.log (2 / (1 - 99 / 100 : ℝ)) := by
      rw [← Real.log_rpow (by norm_num : (0 : ℝ) < 2 / (99 / 100))]
      refine Real.log_lt_log (by positivity) ?_
      rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    linarith

end QatlibQuantumMeasurement.Papers.SelectiveQST12
