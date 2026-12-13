module

import Mathlib.Tactic.NormNum
import QatlibQuantumMeasurement.Papers.RootInv03.RootInverseTomography

open QatlibQuantumMeasurement.Papers.RootInv03
open scoped BigOperators Matrix

/-! Ordinary consumer exercising the compiled public API of `RootInv03.RootInverseTomography`. -/

/-- Sec. 1, Eqs. (3)–(8): exact root Fisher inverse, delta-method extension & covariance spectrum. -/
example {m : ℕ} {n : ℝ} (hn : 0 < n)
    {c : Fin (m + 1) → ℝ} (hc_unit : ∑ k : Fin (m + 1), c k ^ 2 = 1) (hc0 : c 0 ≠ 0) :
    rootFisher n c * freeCov n c = 1 ∧ (fullCov n c).trace = (m : ℝ) / (4 * n) :=
  let h := rootFisher_inverse_and_fullCov_eq3_eq8 hn hc_unit hc0
  ⟨h.1, h.2.2.2.2.2.2.2.2⟩

/-- Sec. 1, Eqs. (9)–(13): confidence cone, root `χ²` identity, and `s = 2` binomial equivalence. -/
example {s : ℕ} (nv p : Fin s → ℝ)
    (hnv : ∀ i, 0 ≤ nv i) (hp : ∀ i, 0 ≤ p i) (hpos : 0 < ∑ i, nv i) (hsum : ∑ i, p i = 1) :
    0 ≤ 4 * ((∑ i, nv i) - (∑ i, Real.sqrt (nv i * p i)) ^ 2) :=
  (root_confidence_cone_and_chiSq_eq9_eq13.2.1 nv p hnv hp hpos hsum).2.1

/-- Sec. 2, Eqs. (19)–(24): mutually complementing likelihood matrix `R` and eigenvalue `λ = n + m`. -/
example {s n m : ℕ} (φ : Fin n → Fin s → ℂ) (φt : Fin m → Fin s → ℂ) (c : Fin s → ℂ)
    (hc_unit : star c ⬝ᵥ c = 1)
    (hP : ∀ k : Fin n, 0 < Complex.normSq (∑ r, c r * φ k r))
    (hPt : ∀ l : Fin m, 0 < Complex.normSq (∑ r, c r * φt l r))
    (lam : ℂ) (heig : (complementR φ φt c).mulVec c = lam • c) :
    lam = ((n + m : ℕ) : ℂ) :=
  (complementR_eigenvalue_and_register_eq19_eq24 φ φt c hc_unit hP hPt).2.2.2.1 lam heig

/-- Secs. 3–4, Eqs. (32)–(50): Poisson Fisher matrices, `2s × 2s` matrix `H`, gauge null mode & `ξᵀ H ξ = 2n`. -/
example {M s : ℕ} (X : Matrix (Fin M) (Fin s) ℂ) (t k : Fin M → ℝ) (ht : ∀ ν, 0 ≤ t ν)
    (c : Fin s → ℂ) (hM : ∀ ν : Fin M, (X.mulVec c) ν ≠ 0)
    (hstat : (poissonFisherI X t).mulVec c = (poissonEmpiricalJ X k c).mulVec c) :
    realEmbed c ⬝ᵥ (completeInfoH (poissonFisherI X t) (poissonSymK X k c)).mulVec (realEmbed c) =
      2 * ∑ ν : Fin M, k ν :=
  ((poisson_completeInfoH_eq32_eq50 X t k ht c hM).2.2.2.2.2.2.1 hstat).2

/-- Sec. 5, Eqs. (58)–(63): quantum Liouville equation & repaired double-commutator identity. -/
example {s L : ℕ} {hbar m : ℝ} (hhbar : hbar ≠ 0) (hm : m ≠ 0)
    (c0 : Fin L → Fin s → ℂ) (ω : Fin s → ℝ) (t : ℝ) (j k : Fin s) :
    let H := diagHamiltonian hbar ω
    HasDerivAt (fun τ => harmonicDensity c0 ω τ j k)
      (-(Complex.I / (hbar : ℂ)) * (H * harmonicDensity c0 ω t - harmonicDensity c0 ω t * H) j k) t :=
  (root_liouville_and_double_commutator_eq58_eq63 hhbar hm c0 ω).1 t j k

/-- Confirmed erratum `e001` (Sec. 5, Eq. 60). -/
example := erratum_e001_eq60_hbar_sq_div_m_side
