module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import QatlibQuantumMeasurement.Concepts.DualFrameTomography

namespace QatlibQuantumMeasurement.Papers.GenModelQST18

@[expose] public section

variable {d m : ℕ}

/-- Data of an `m`-outcome POVM on a `d`-dimensional Hilbert space.  Only the
measurement operators are stored; positivity and normalization are hypotheses of the
theorems that use them, so the structure itself contains data only. -/
public structure POVMData (d m : ℕ) where
  M : Fin m → Matrix (Fin d) (Fin d) ℂ

/-- The overlap matrix `T a a' = Tr(M a * M a')` of Fig. 1(c) and Eq. (1). -/
public def overlapMatrix (P : POVMData d m) : Matrix (Fin m) (Fin m) ℂ :=
  fun a a' => (P.M a * P.M a').trace

/-- A two-sided matrix inverse. -/
public def IsMatrixInverse {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) : Prop :=
  A * B = 1 ∧ B * A = 1

/-- `Tinv` is a two-sided inverse of the overlap matrix of `P`. -/
public def IsOverlapInverse (P : POVMData d m)
    (Tinv : Matrix (Fin m) (Fin m) ℂ) : Prop :=
  IsMatrixInverse (overlapMatrix P) Tinv

/-- The dual frame `N a = ∑ a', (T⁻¹) a a' • M a'` of the Methods below Eq. (1). -/
public noncomputable def dualFrame (P : POVMData d m) :
    Fin m → Matrix (Fin d) (Fin d) ℂ :=
  fun a => ∑ a', (overlapMatrix P)⁻¹ a a' • P.M a'

/-- Born probabilities `P(a) = Tr(M a * ρ)` (Eq. (1)). -/
public def bornProb (P : POVMData d m) (ρ : Matrix (Fin d) (Fin d) ℂ) :
    Fin m → ℂ :=
  fun a => (P.M a * ρ).trace

private lemma mul_sum_mat {ι : Type*} [Fintype ι]
    (A : Matrix (Fin d) (Fin d) ℂ) (B : ι → Matrix (Fin d) (Fin d) ℂ) :
    A * (∑ i, B i) = ∑ i, A * B i := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.sum_apply]
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

private lemma smul_sum_mat {ι : Type*} [Fintype ι]
    (r : ℂ) (A : ι → Matrix (Fin d) (Fin d) ℂ) :
    r • (∑ i, A i) = ∑ i, r • A i := by
  ext x y
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]

private lemma sum_smul_mat {ι : Type*} [Fintype ι]
    (c : ι → ℂ) (A : Matrix (Fin d) (Fin d) ℂ) :
    (∑ i, c i) • A = ∑ i, c i • A := by
  ext x y
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]

private lemma smul_smul_mat (r s : ℂ) (A : Matrix (Fin d) (Fin d) ℂ) :
    r • (s • A) = (r * s) • A := by
  ext x y
  simp only [Matrix.smul_apply, smul_eq_mul]
  ring

private lemma trace_sum_mat {ι : Type*} [Fintype ι]
    (A : ι → Matrix (Fin d) (Fin d) ℂ) :
    (∑ i, A i).trace = ∑ i, (A i).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.sum_apply]
  exact Finset.sum_comm

private lemma trace_smul_mat (r : ℂ) (A : Matrix (Fin d) (Fin d) ℂ) :
    (r • A).trace = r * A.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]

private lemma trace_mul_smul_sum {ι : Type*} [Fintype ι]
    (A : Matrix (Fin d) (Fin d) ℂ) (y : ι → ℂ)
    (B : ι → Matrix (Fin d) (Fin d) ℂ) :
    (A * ∑ i, y i • B i).trace = ∑ i, y i * (A * B i).trace := by
  rw [mul_sum_mat]
  rw [trace_sum_mat]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Matrix.mul_smul, trace_smul_mat]

private lemma overlapMatrix_comm (P : POVMData d m) (a b : Fin m) :
    overlapMatrix P a b = overlapMatrix P b a := by
  simp only [overlapMatrix]
  exact Matrix.trace_mul_comm (P.M a) (P.M b)

private lemma matrix_mul_apply_ite {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ)
    (h : A * B = 1) (i j : Fin n) :
    (A * B) i j = if i = j then 1 else 0 := by
  have h' : (A * B) i j = (1 : Matrix (Fin n) (Fin n) ℂ) i j :=
    congrArg (fun M => M i j) h
  simpa [Matrix.one_apply] using h'

private lemma bornProb_expand (P : POVMData d m) (x : Fin m → ℂ) (a : Fin m) :
    bornProb P (∑ b, x b • P.M b) a = ∑ b, x b * overlapMatrix P a b := by
  simp only [bornProb, trace_mul_smul_sum, overlapMatrix]

private lemma dual_trace_expand (P : POVMData d m) (a b : Fin m) :
    (P.M a * dualFrame P b).trace
      = ∑ c : Fin m, (overlapMatrix P)⁻¹ b c * overlapMatrix P a c := by
  simp only [dualFrame, trace_mul_smul_sum, overlapMatrix]

private lemma sum_smul_dualFrame (P : POVMData d m) (y : Fin m → ℂ) :
    (∑ a, y a • dualFrame P a)
      = ∑ c, (∑ a, y a * (overlapMatrix P)⁻¹ a c) • P.M c := by
  have h1 : (∑ a, y a • dualFrame P a)
      = ∑ a, ∑ c, (y a * (overlapMatrix P)⁻¹ a c) • P.M c := by
    refine Finset.sum_congr rfl ?_
    intro a _
    simp only [dualFrame, smul_sum_mat, smul_smul_mat]
  rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro c _
  exact (sum_smul_mat (fun a => y a * (overlapMatrix P)⁻¹ a c) (P.M c)).symm

private lemma coeff_eq_of_mul_inv (P : POVMData d m) (x : Fin m → ℂ)
    (hInv : overlapMatrix P * (overlapMatrix P)⁻¹ = 1) (d : Fin m) :
    (∑ a, (∑ b, x b * overlapMatrix P a b) * (overlapMatrix P)⁻¹ a d) = x d := by
  have h1 : (∑ a, (∑ b, x b * overlapMatrix P a b) * (overlapMatrix P)⁻¹ a d)
      = ∑ a, ∑ b, (x b * overlapMatrix P a b) * (overlapMatrix P)⁻¹ a d := by
    simp only [Finset.sum_mul]
  rw [h1]
  have h2 : (∑ a, ∑ b, (x b * overlapMatrix P a b) * (overlapMatrix P)⁻¹ a d)
      = ∑ b, ∑ a, (x b * overlapMatrix P a b) * (overlapMatrix P)⁻¹ a d :=
    Finset.sum_comm
  rw [h2]
  have h3 : (∑ b, ∑ a, (x b * overlapMatrix P a b) * (overlapMatrix P)⁻¹ a d)
      = ∑ b, x b * ∑ a, overlapMatrix P b a * (overlapMatrix P)⁻¹ a d := by
    refine Finset.sum_congr rfl ?_
    intro b _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro a _
    rw [overlapMatrix_comm]
    ring
  rw [h3]
  have h4 : (∑ b, x b * ∑ a, overlapMatrix P b a * (overlapMatrix P)⁻¹ a d)
      = ∑ b, x b * (overlapMatrix P * (overlapMatrix P)⁻¹) b d := by
    refine Finset.sum_congr rfl ?_
    intro b _
    rw [Matrix.mul_apply]
  rw [h4]
  have h5 : (∑ b, x b * (overlapMatrix P * (overlapMatrix P)⁻¹) b d)
      = ∑ b, x b * (if b = d then 1 else 0) := by
    refine Finset.sum_congr rfl ?_
    intro b _
    rw [matrix_mul_apply_ite (overlapMatrix P) (overlapMatrix P)⁻¹ hInv b d]
  rw [h5]
  have h6 : (∑ b, x b * (if b = d then 1 else 0)) = x d := by
    simp only [mul_ite, mul_one, mul_zero]
    simp
  exact h6

/-- Fig. 1(c): the overlap matrix is symmetric, `T a a' = T a' a`, by cyclicity of the
matrix trace. -/
public theorem overlapMatrix_symm (P : POVMData d m) (a a' : Fin m) :
    overlapMatrix P a a' = overlapMatrix P a' a :=
  overlapMatrix_comm P a a'

/-- Methods, duality and completeness of the dual frame (Eq. (1) and Fig. 1(c,d)):
when the overlap matrix is invertible, `Tr(M a * N a') = δ_{a,a'}`. -/
public theorem trace_mul_dualFrame (P : POVMData d m)
    (hInv : IsOverlapInverse P (overlapMatrix P)⁻¹) (a b : Fin m) :
    (P.M a * dualFrame P b).trace = if a = b then 1 else 0 := by
  rw [dual_trace_expand]
  have hsymm : (∑ c : Fin m, (overlapMatrix P)⁻¹ b c * overlapMatrix P a c)
      = ∑ c : Fin m, (overlapMatrix P)⁻¹ b c * overlapMatrix P c a := by
    refine Finset.sum_congr rfl ?_
    intro c _
    rw [overlapMatrix_comm]
  rw [hsymm]
  have hleft : (∑ c : Fin m, (overlapMatrix P)⁻¹ b c * overlapMatrix P c a)
      = if b = a then 1 else 0 := by
    rw [← Matrix.mul_apply]
    exact matrix_mul_apply_ite _ _ hInv.2 b a
  rw [hleft]
  by_cases h : a = b
  · subst h
    simp
  · have h' : b ≠ a := fun hb => h hb.symm
    simp [h, h']

/-- Born's rule (Eq. (1)): for a state expanded in the POVM frame,
`P(a) = Tr(M a * ρ) = ∑ a', T a a' c a'`. -/
public theorem bornProb_eq_overlap_mulVec (P : POVMData d m)
    (x : Fin m → ℂ) (a : Fin m) :
    bornProb P (∑ b, x b • P.M b) a = ∑ b, x b * overlapMatrix P a b :=
  bornProb_expand P x a

/-- Eq. (2): exact linear state reconstruction.  If `ρ = ∑ a, c a • M a` lies in the
span of the POVM elements and `T` is invertible, then `ρ = ∑ a, P(a) N a`. -/
public theorem reconstruction (P : POVMData d m) (ρ : Matrix (Fin d) (Fin d) ℂ)
    (hspan : ∃ x : Fin m → ℂ, ρ = ∑ a, x a • P.M a)
    (hInv : IsOverlapInverse P (overlapMatrix P)⁻¹) :
    ρ = ∑ a, bornProb P ρ a • dualFrame P a := by
  obtain ⟨x, hx⟩ := hspan
  rw [hx]
  simp only [bornProb_expand P x]
  rw [sum_smul_dualFrame]
  refine Finset.sum_congr rfl ?_
  intro d _
  rw [coeff_eq_of_mul_inv P x hInv.1 d]

/-- Eq. (2), explicit double-sum form:
`ρ = ∑ a ∑ a', P(a) (T⁻¹) a a' • M a'`. -/
public theorem reconstruction_eq_sum (P : POVMData d m)
    (ρ : Matrix (Fin d) (Fin d) ℂ)
    (hspan : ∃ x : Fin m → ℂ, ρ = ∑ a, x a • P.M a)
    (hInv : IsOverlapInverse P (overlapMatrix P)⁻¹) :
    ρ = ∑ a, ∑ a', (bornProb P ρ a * (overlapMatrix P)⁻¹ a a') • P.M a' := by
  conv_lhs => rw [reconstruction P ρ hspan hInv]
  simp only [dualFrame, smul_sum_mat, smul_smul_mat]

/-- Eq. (3): the expectation-value estimator
`Tr(O ρ) = ∑ a, P(a) Tr(O N a)`. -/
public theorem expectation_estimator (P : POVMData d m)
    (ρ O : Matrix (Fin d) (Fin d) ℂ)
    (hspan : ∃ x : Fin m → ℂ, ρ = ∑ a, x a • P.M a)
    (hInv : IsOverlapInverse P (overlapMatrix P)⁻¹) :
    (O * ρ).trace = ∑ a, bornProb P ρ a * (O * dualFrame P a).trace := by
  conv_lhs => rw [reconstruction P ρ hspan hInv]
  exact trace_mul_smul_sum O (bornProb P ρ) (dualFrame P)

/-- The index set of an `N`-site system, obtained by iterating the binary product with
the single-site outcome set `Fin m`. -/
public def TensorIndex (m : ℕ) : ℕ → Type
  | 0 => PUnit
  | n + 1 => TensorIndex m n × Fin m

public instance tensorIndexFintype (m : ℕ) : (N : ℕ) → Fintype (TensorIndex m N)
  | 0 => inferInstanceAs (Fintype PUnit)
  | n + 1 =>
    letI : Fintype (TensorIndex m n) := tensorIndexFintype m n
    inferInstanceAs (Fintype (TensorIndex m n × Fin m))

public instance tensorIndexDecidableEq (m : ℕ) : (N : ℕ) → DecidableEq (TensorIndex m N)
  | 0 => inferInstanceAs (DecidableEq PUnit)
  | n + 1 =>
    letI : DecidableEq (TensorIndex m n) := tensorIndexDecidableEq m n
    inferInstanceAs (DecidableEq (TensorIndex m n × Fin m))

/-- The Kronecker product of two square matrices, indexed by the product type. -/
public def kron {α β : Type*} (A : Matrix α α ℂ) (B : Matrix β β ℂ) :
    Matrix (α × β) (α × β) ℂ :=
  fun i j => A i.1 j.1 * B i.2 j.2

/-- The `N`-fold Kronecker power of the single-site overlap matrix, i.e. `T^(N)`. -/
public def kronPower (A : Matrix (Fin m) (Fin m) ℂ) :
    (N : ℕ) → Matrix (TensorIndex m N) (TensorIndex m N) ℂ
  | 0 => 1
  | n + 1 => kron (kronPower A n) A

private lemma kron_mul {α β : Type*} [Fintype α] [Fintype β]
    (A A' : Matrix α α ℂ) (B B' : Matrix β β ℂ) :
    kron A B * kron A' B' = kron (A * A') (B * B') := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [kron, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => by ring

private lemma kron_one {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] :
    kron (1 : Matrix α α ℂ) (1 : Matrix β β ℂ) = 1 := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [kron, Matrix.one_apply]
  by_cases h : i = j <;> by_cases h' : k = l <;> simp [h, h', Prod.ext_iff]

private lemma trace_kron {α β : Type*} [Fintype α] [Fintype β]
    (A C : Matrix α α ℂ) (B D : Matrix β β ℂ) :
    (kron A B * kron C D).trace = (A * C).trace * (B * D).trace := by
  rw [kron_mul]
  simp only [Matrix.trace, Matrix.diag, kron, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]

private lemma kron_inverse {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    {A Ainv : Matrix α α ℂ} {B Binv : Matrix β β ℂ}
    (hA : A * Ainv = 1) (hA' : Ainv * A = 1)
    (hB : B * Binv = 1) (hB' : Binv * B = 1) :
    IsMatrixInverse (kron A B) (kron Ainv Binv) := by
  constructor
  · rw [kron_mul, hA, hB, kron_one]
  · rw [kron_mul, hA', hB', kron_one]

/-- Fig. 1(d): the `N`-site overlap matrix `T^(N) = T^{⊗ N}` has inverse
`(T^(N))⁻¹ = (T⁻¹)^{⊗ N}`. -/
public theorem kronPower_inverse (A Ainv : Matrix (Fin m) (Fin m) ℂ)
    (h : IsMatrixInverse A Ainv) (N : ℕ) :
    IsMatrixInverse (kronPower A N) (kronPower Ainv N) := by
  induction N with
  | zero => exact ⟨by simp [kronPower], by simp [kronPower]⟩
  | succ n ih => exact kron_inverse ih.1 ih.2 h.1 h.2

/-- Fig. 1(d) for the POVM overlap matrix: if `T` is invertible, then the `N`-site
overlap `T^(N) = T^{⊗ N}` is invertible with inverse `(T⁻¹)^{⊗ N}`. -/
public theorem tensorOverlap_inverse (P : POVMData d m)
    (hInv : IsOverlapInverse P (overlapMatrix P)⁻¹) (N : ℕ) :
    IsMatrixInverse (kronPower (overlapMatrix P) N)
      (kronPower (overlapMatrix P)⁻¹ N) :=
  kronPower_inverse _ _ hInv N

/-- The two-site overlap matrix `T^(2) = T ⊗ T`. -/
public def twoSiteOverlap (P : POVMData d m) :
    Matrix (Fin m × Fin m) (Fin m × Fin m) ℂ :=
  kron (overlapMatrix P) (overlapMatrix P)

/-- Fig. 1(b,c) for two sites: the overlap of the tensor-product measurement elements
`M a ⊗ M b` and `M c ⊗ M d` factorizes as `T a c * T b d`. -/
public theorem twoSiteOverlap_apply (P : POVMData d m) (a b c d : Fin m) :
    twoSiteOverlap P (a, b) (c, d)
      = ((kron (P.M a) (P.M b)) * (kron (P.M c) (P.M d))).trace := by
  simp only [twoSiteOverlap, kron, overlapMatrix]
  rw [trace_kron]

/-- Fig. 1(d) for two sites: `(T ⊗ T)⁻¹ = T⁻¹ ⊗ T⁻¹`. -/
public theorem twoSiteOverlap_inverse (P : POVMData d m)
    (hInv : IsOverlapInverse P (overlapMatrix P)⁻¹) :
    IsMatrixInverse (twoSiteOverlap P)
      (kron (overlapMatrix P)⁻¹ (overlapMatrix P)⁻¹) :=
  kron_inverse hInv.1 hInv.2 hInv.1 hInv.2

/-- The Pauli `X` matrix. -/
public def sigmaX : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![0, 1], ![1, 0]]

/-- The Pauli `Y` matrix. -/
public def sigmaY : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![0, -Complex.I], ![Complex.I, 0]]

/-- The Pauli `Z` matrix. -/
public def sigmaZ : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![1, 0], ![0, -1]]

/-- The four vertex vectors `(1,1,1)`, `(1,-1,-1)`, `(-1,1,-1)`, `(-1,-1,1)` of a
regular tetrahedron.  They sum to zero and have pairwise inner product `-1`. -/
public def tetraVec : Fin 4 → ℝ × ℝ × ℝ :=
  ![ (1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1) ]

/-- The tetrahedral (Pauli-4-type) measurement operators
`M a = 1/4 • 1 + 1/8 • (v a · σ)`, with `v a` the tetrahedron vertices.  These are
positive and sum to the identity, giving an informationally complete four-outcome POVM
on a qubit. -/
public noncomputable def tetraM (a : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
    (1 / 8 : ℂ) •
      (((tetraVec a).1 : ℂ) • sigmaX +
        ((tetraVec a).2.1 : ℂ) • sigmaY +
        ((tetraVec a).2.2 : ℂ) • sigmaZ)

/-- The four-outcome tetrahedral POVM on a single qubit. -/
public noncomputable def tetraPOVM : POVMData 2 4 :=
  ⟨tetraM⟩

/-- The all-ones matrix. -/
public def allOnesMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  fun _ _ => 1

/-- Methods, tetrahedral POVM: the four measurement operators sum to the identity. -/
public theorem tetraPOVM_sum : (∑ a, tetraM a) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tetraM, tetraVec, sigmaX, sigmaY, sigmaZ, Fin.sum_univ_four] <;>
    ring

/-- Methods, tetrahedral POVM: the overlap matrix is
`T = (1/32) • (4 • 1 + 3 • J)`, with `J` the all-ones matrix. -/
public theorem tetraPOVM_overlap :
    overlapMatrix tetraPOVM
      = (1 / 32 : ℂ) • ((4 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)
          + (3 : ℂ) • allOnesMatrix 4) := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [overlapMatrix, tetraPOVM, tetraM, tetraVec, sigmaX, sigmaY, sigmaZ,
      Matrix.mul_apply, Matrix.trace, Fin.sum_univ_two,
      allOnesMatrix, Matrix.one_apply] <;>
    (apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]; norm_num)

/-- Methods, tetrahedral POVM: the overlap matrix is invertible with
`T⁻¹ = 8 • 1 - (3/2) • J`, so the tetrahedral POVM is informationally complete. -/
public theorem tetraPOVM_inverse :
    IsMatrixInverse (overlapMatrix tetraPOVM)
      ((8 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)
        - (3 / 2 : ℂ) • allOnesMatrix 4) := by
  unfold IsMatrixInverse
  rw [tetraPOVM_overlap]
  constructor <;>
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [allOnesMatrix, Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply,
          Matrix.smul_apply, Matrix.one_apply, Fin.sum_univ_four] <;>
        (apply Complex.ext <;> simp; norm_num)

/-- Bridge to `Concepts.DualFrameTomography`: when a POVM `P` spans `Matrix (Fin d) (Fin d) ℂ`
and its overlap matrix has right inverse `Tinv`, `(P.M, dualFromInverse Tinv P.M)` is a dual
tomographic frame in the shared sense of `Concepts.DualFrameTomography` (Eqs. (1)–(3) of
1810.10584v1). -/
public theorem isDualFrame_of_span_and_inverse (P : POVMData d m)
    (Tinv : Matrix (Fin m) (Fin m) ℂ)
    (hInv : IsOverlapInverse P Tinv)
    (hspan : ∀ ρ : Matrix (Fin d) (Fin d) ℂ, ∃ x : Fin m → ℂ, ρ = ∑ a, x a • P.M a) :
    QatlibQuantumMeasurement.Concepts.DualFrameTomography.IsDualFrame P.M
      (QatlibQuantumMeasurement.Concepts.DualFrameTomography.dualFromInverse Tinv P.M) :=
  QatlibQuantumMeasurement.Concepts.DualFrameTomography.gram_dual_isDualFrame_of_span
    hInv.1 hspan

end

end QatlibQuantumMeasurement.Papers.GenModelQST18
