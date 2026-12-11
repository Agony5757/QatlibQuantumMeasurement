module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Ring

open scoped Matrix ComplexOrder

namespace QatlibQuantumMeasurement.Papers.GenTomoMap12

@[expose] public section

/-! ## Tomographic symbols, quantizers, and dequantizers -/

/-- Eq. (32): the tomographic symbol `f_A(x) = Tr(A U(x))`. -/
public def tomoSymbol {Op M : Type*} [Ring Op] [Algebra ℂ Op]
    (tr : Op →ₗ[ℂ] ℂ) (U : M → Op) (A : Op) : M → ℂ :=
  fun x => tr (A * U x)

/-- Eq. (33): the quantizer reconstruction map, written as a finite sum over
the tomographic parameters. -/
public def tomoReconstruct {Op M : Type*} [Ring Op] [Algebra ℂ Op] [Fintype M]
    (D : M → Op) (f : M → ℂ) : Op :=
  ∑ x, f x • D x

/-- Eq. (31), discrete form: `Tr(D(x) U(y)) = δ_{xy}`. -/
public def Biorthogonal {Op M : Type*} [Ring Op] [Algebra ℂ Op] [DecidableEq M]
    (tr : Op →ₗ[ℂ] ℂ) (D U : M → Op) : Prop :=
  ∀ x y : M, tr (D x * U y) = if x = y then (1 : ℂ) else 0

/-- Informational completeness: the symbol map `A ↦ (Tr(A U(x)))_x` is injective. -/
public def InformationalComplete {Op M : Type*} [Ring Op] [Algebra ℂ Op]
    (tr : Op →ₗ[ℂ] ℂ) (U : M → Op) : Prop :=
  ∀ A : Op, (∀ x : M, tr (A * U x) = 0) → A = 0

/-- The reconstruction identity of Eq. (33) for every operator. -/
public def IsDualPair {Op M : Type*} [Ring Op] [Algebra ℂ Op] [Fintype M]
    (tr : Op →ₗ[ℂ] ℂ) (D U : M → Op) : Prop :=
  ∀ A : Op, tomoReconstruct D (tomoSymbol tr U A) = A

/-- Eq. (35): the kernel of the star product. -/
public def starKernel {Op M : Type*} [Ring Op] [Algebra ℂ Op]
    (tr : Op →ₗ[ℂ] ℂ) (D U : M → Op) (x1 x2 x3 : M) : ℂ :=
  tr (D x1 * D x2 * U x3)

/-- Eq. (36): the star product of two tomographic symbols. -/
public def starProduct {Op M : Type*} [Ring Op] [Algebra ℂ Op] [Fintype M]
    (tr : Op →ₗ[ℂ] ℂ) (D U : M → Op) (f g : M → ℂ) : M → ℂ :=
  fun x => ∑ x1, ∑ x2, f x1 * g x2 * starKernel tr D U x1 x2 x

/-- The matrix trace as a `ℂ`-linear functional; this is the trace `Tr` of
Eqs. (1)–(8). -/
public noncomputable def matrixTrace (n : Type*) [Fintype n] : Matrix n n ℂ →ₗ[ℂ] ℂ where
  toFun := fun A => Matrix.trace A
  map_add' := fun A B => by simp
  map_smul' := fun c A => by simp

/-- A density matrix (quantum state): Hermitian, positive semidefinite, unit trace. -/
public def IsDensityMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (rho : Matrix n n ℂ) : Prop :=
  rhoᴴ = rho ∧ Matrix.PosSemidef rho ∧ Matrix.trace rho = 1

/-! ## Quadratic tomograms -/

/-- Eq. (20): the quadratic form `(x - alpha) · B (x - alpha)`. -/
public noncomputable def quadraticForm {N : Type*} [Fintype N]
    (B : Matrix N N ℝ) (alpha x : N → ℝ) : ℝ :=
  ∑ i, ∑ j, (x i - alpha i) * B i j * (x j - alpha j)

/-- Eq. (20): the quadric (ellipsoid, hyperboloid, sphere, ...) supporting the
delta distribution of the generalized tomogram. -/
public noncomputable def quadric {N : Type*} [Fintype N]
    (B : Matrix N N ℝ) (alpha : N → ℝ) (X : ℝ) : Set (N → ℝ) :=
  {x | X = quadraticForm B alpha x}

/-- Eq. (26) at the level of symbols: the quadratic Hamiltonian
`H_{mu nu}(Q) = (1/2) (Q - r)·B(Q - r) + C·(Q - r)`. -/
public noncomputable def quadraticHamiltonian {N : Type*} [Fintype N]
    (B : Matrix N N ℝ) (C r Q : N → ℝ) : ℝ :=
  (1 / 2) * (∑ i, ∑ j, (Q i - r i) * B i j * (Q j - r j))
    + ∑ i, C i * (Q i - r i)

/-- Eq. (26) at the operator level: the quadratic Hamiltonian operator obtained
by replacing the phase-space coordinates by operators `Qop`. -/
public noncomputable def quadraticHamiltonianOp
    {N m : Type*} [Fintype N] [Fintype m] [DecidableEq m]
    (B : Matrix N N ℂ) (C r : N → ℂ) (Qop : N → Matrix m m ℂ) : Matrix m m ℂ :=
  (1 / 2 : ℂ) •
      (∑ i, ∑ j, B i j • ((Qop i - r i • (1 : Matrix m m ℂ)) *
        (Qop j - r j • (1 : Matrix m m ℂ))))
    + ∑ i, C i • (Qop i - r i • (1 : Matrix m m ℂ))

/-! ## Exact reconstruction and informational completeness -/

/-- Eq. (31): summation against the Kronecker delta picks out the matching index. -/
public theorem sum_mul_single {M : Type*} [Fintype M] [DecidableEq M]
    (f : M → ℂ) (y : M) :
    ∑ x, f x * (if x = y then (1 : ℂ) else 0) = f y := by
  simp

/-- Eq. (33): the trace pairing is linear in a reconstructed quantizer sum. -/
public theorem trace_reconstruct_mul
    {Op M : Type*} [Ring Op] [Algebra ℂ Op] [Fintype M]
    (tr : Op →ₗ[ℂ] ℂ) (D : M → Op) (f : M → ℂ) (B : Op) :
    tr (tomoReconstruct D f * B) = ∑ x, f x * tr (D x * B) := by
  simp [tomoReconstruct, Finset.sum_mul]

/-- Eqs. (31)–(33): biorthogonality makes the symbol map a left inverse of the
quantizer reconstruction map. -/
public theorem symbol_reconstruct_of_biorthogonal
    {Op M : Type*} [Ring Op] [Algebra ℂ Op] [Fintype M] [DecidableEq M]
    (tr : Op →ₗ[ℂ] ℂ) (D U : M → Op)
    (hb : Biorthogonal tr D U) (f : M → ℂ) :
    tomoSymbol tr U (tomoReconstruct D f) = f := by
  funext x
  show tr (tomoReconstruct D f * U x) = f x
  rw [trace_reconstruct_mul tr D f (U x)]
  have hterm : (∑ y, f y * tr (D y * U x)) = ∑ y, f y * (if y = x then (1 : ℂ) else 0) :=
    Finset.sum_congr rfl fun y _ => by rw [hb y x]
  rw [hterm]
  exact sum_mul_single f x

/-- Eqs. (31)–(33): biorthogonality plus informational completeness gives exact
reconstruction of every operator from its tomographic symbol. -/
public theorem reconstruction_of_biorthogonal
    {Op M : Type*} [Ring Op] [Algebra ℂ Op] [Fintype M] [DecidableEq M]
    (tr : Op →ₗ[ℂ] ℂ) (D U : M → Op)
    (hb : Biorthogonal tr D U) (hc : InformationalComplete tr U) :
    IsDualPair tr D U := by
  intro A
  have hzero : ∀ y : M, tr ((A - tomoReconstruct D (tomoSymbol tr U A)) * U y) = 0 := by
    intro y
    have hR : tr (tomoReconstruct D (tomoSymbol tr U A) * U y)
        = ∑ x, tomoSymbol tr U A x * (if x = y then (1 : ℂ) else 0) := by
      rw [trace_reconstruct_mul tr D (tomoSymbol tr U A) (U y)]
      exact Finset.sum_congr rfl fun x _ => by rw [hb x y]
    have hAy : tr (A * U y) = tomoSymbol tr U A y := rfl
    rw [sub_mul, LinearMap.map_sub, hR, hAy, sum_mul_single (tomoSymbol tr U A) y]
    simp
  have hsub : A - tomoReconstruct D (tomoSymbol tr U A) = 0 := hc _ hzero
  exact (sub_eq_zero.mp hsub).symm

/-- Eqs. (32)–(33): exact reconstruction implies informational completeness of
the dequantizer family. -/
public theorem informationalComplete_of_isDualPair
    {Op M : Type*} [Ring Op] [Algebra ℂ Op] [Fintype M]
    (tr : Op →ₗ[ℂ] ℂ) (D U : M → Op) (hdual : IsDualPair tr D U) :
    InformationalComplete tr U := by
  intro A hA
  have h : tomoReconstruct D (tomoSymbol tr U A) = A := hdual A
  have h0 : tomoReconstruct D (tomoSymbol tr U A) = 0 := by
    simp [tomoReconstruct, tomoSymbol, hA]
  rw [h0] at h
  exact h.symm

/-- Eq. (32): informational completeness is injectivity of the tomographic
symbol map. -/
public theorem informationalComplete_iff_injective
    {Op M : Type*} [Ring Op] [Algebra ℂ Op]
    (tr : Op →ₗ[ℂ] ℂ) (U : M → Op) :
    InformationalComplete tr U ↔ Function.Injective (tomoSymbol tr U) := by
  constructor
  · intro hc A B hAB
    have hzero : ∀ x : M, tr ((A - B) * U x) = 0 := by
      intro x
      have hx : tr (A * U x) = tr (B * U x) := by
        simpa [tomoSymbol] using congrFun hAB x
      rw [sub_mul, LinearMap.map_sub, hx, sub_self]
    have hsub : A - B = 0 := hc _ hzero
    exact sub_eq_zero.mp hsub
  · intro hinj A hA
    have h0 : tomoSymbol tr U A = tomoSymbol tr U 0 := by
      funext x
      simp [tomoSymbol, hA x]
    exact hinj h0

/-- Eqs. (31)–(33): trace duality, `Tr(A) = sum_x f_A(x) Tr(D(x))`. -/
public theorem trace_duality
    {Op M : Type*} [Ring Op] [Algebra ℂ Op] [Fintype M]
    (tr : Op →ₗ[ℂ] ℂ) (D U : M → Op) (hdual : IsDualPair tr D U) (A : Op) :
    tr A = ∑ x, tomoSymbol tr U A x * tr (D x) := by
  calc
    tr A = tr (tomoReconstruct D (tomoSymbol tr U A)) := by rw [hdual A]
    _ = ∑ x, tomoSymbol tr U A x * tr (D x) := by
      simp [tomoReconstruct]

/-- Eq. (33) for unit-trace operators: trace duality gives
`sum_x f_rho(x) Tr(D(x)) = 1`. -/
public theorem trace_duality_state
    {Op M : Type*} [Ring Op] [Algebra ℂ Op] [Fintype M]
    (tr : Op →ₗ[ℂ] ℂ) (D U : M → Op) (hdual : IsDualPair tr D U)
    {rho : Op} (hrho : tr rho = 1) :
    ∑ x, tomoSymbol tr U rho x * tr (D x) = 1 := by
  rw [← trace_duality tr D U hdual rho, hrho]

/-- Sec. II and Eq. (33): two density matrices with the same tomogram coincide. -/
public theorem densityMatrix_tomogram_determined
    {n : Type*} [Fintype n] [DecidableEq n]
    {M : Type*} [Fintype M] [DecidableEq M]
    (D U : M → Matrix n n ℂ)
    (hdual : IsDualPair (matrixTrace n) D U)
    {rho sigma : Matrix n n ℂ}
    (_hrho : IsDensityMatrix rho) (_hsigma : IsDensityMatrix sigma)
    (h : tomoSymbol (matrixTrace n) U rho = tomoSymbol (matrixTrace n) U sigma) :
    rho = sigma := by
  have h1 : tomoReconstruct D (tomoSymbol (matrixTrace n) U rho) = rho := hdual rho
  have h2 : tomoReconstruct D (tomoSymbol (matrixTrace n) U sigma) = sigma := hdual sigma
  rw [h] at h1
  exact h1.symm.trans h2

/-- Eqs. (31)–(33) with the concrete matrix trace: biorthogonality and
informational completeness give exact matrix reconstruction. -/
public theorem matrix_reconstruction_of_biorthogonal
    {n : Type*} [Fintype n] [DecidableEq n]
    {M : Type*} [Fintype M] [DecidableEq M]
    (D U : M → Matrix n n ℂ)
    (hb : Biorthogonal (matrixTrace n) D U)
    (hc : InformationalComplete (matrixTrace n) U) :
    IsDualPair (matrixTrace n) D U :=
  reconstruction_of_biorthogonal (matrixTrace n) D U hb hc

/-! ## Quadratic tomograms: special cases -/

/-- Eq. (20): the quadratic form vanishes for `B = 0`. -/
public theorem quadraticForm_zero
    {N : Type*} [Fintype N] (alpha x : N → ℝ) :
    quadraticForm (0 : Matrix N N ℝ) alpha x = 0 := by
  simp [quadraticForm]

/-- Eq. (20): for `B = 1` the quadrics are spheres (circles) centred at `alpha`. -/
public theorem quadraticForm_one
    {N : Type*} [Fintype N] [DecidableEq N] (alpha x : N → ℝ) :
    quadraticForm (1 : Matrix N N ℝ) alpha x =
      ∑ i, (x i - alpha i) * (x i - alpha i) := by
  simp [quadraticForm, Matrix.one_apply]

/-- Eq. (20): the quadric passes through its centre `x = alpha`. -/
public theorem quadraticForm_center
    {N : Type*} [Fintype N] (B : Matrix N N ℝ) (alpha : N → ℝ) :
    quadraticForm B alpha alpha = 0 := by
  simp [quadraticForm]

/-- Eqs. (20) and (26): the quadratic Hamiltonian is one half of the quadratic
form plus the linear term `C · (Q - r)`. -/
public theorem quadraticHamiltonian_eq
    {N : Type*} [Fintype N] (B : Matrix N N ℝ) (C r Q : N → ℝ) :
    quadraticHamiltonian B C r Q =
      (1 / 2) * quadraticForm B r Q + ∑ i, C i * (Q i - r i) := by
  simp [quadraticHamiltonian, quadraticForm]

/-- Eq. (26): at the centre `Q = r` the quadratic Hamiltonian vanishes. -/
public theorem quadraticHamiltonian_centered
    {N : Type*} [Fintype N] (B : Matrix N N ℝ) (C r : N → ℝ) :
    quadraticHamiltonian B C r r = 0 := by
  simp [quadraticHamiltonian]

/-- Eq. (20): membership in the quadric is the quadratic equation itself. -/
public theorem mem_quadric_iff
    {N : Type*} [Fintype N] (B : Matrix N N ℝ) (alpha : N → ℝ)
    (X : ℝ) (x : N → ℝ) :
    x ∈ quadric B alpha X ↔ X = quadraticForm B alpha x :=
  Iff.rfl

/-- Eq. (26): the free quadratic Hamiltonian (`B = 0`, `C = 0`) is zero. -/
public theorem quadraticHamiltonianOp_zero
    {N m : Type*} [Fintype N] [Fintype m] [DecidableEq m]
    (r : N → ℂ) (Qop : N → Matrix m m ℂ) :
    quadraticHamiltonianOp (0 : Matrix N N ℂ) 0 r Qop = 0 := by
  simp [quadraticHamiltonianOp]

/-- Eq. (26): for `B = 0` the operator Hamiltonian is the linear term. -/
public theorem quadraticHamiltonianOp_linear
    {N m : Type*} [Fintype N] [Fintype m] [DecidableEq m]
    (C r : N → ℂ) (Qop : N → Matrix m m ℂ) :
    quadraticHamiltonianOp (0 : Matrix N N ℂ) C r Qop =
      ∑ i, C i • (Qop i - r i • (1 : Matrix m m ℂ)) := by
  simp [quadraticHamiltonianOp]

end

end QatlibQuantumMeasurement.Papers.GenTomoMap12
