module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-!
# Bloch-sphere Wigner tomography: the algebraic core (`arXiv:1101.4131v1`)

Formalization of the algebraic skeleton of the filtered-backprojection reconstruction of the
Wigner function on the Bloch sphere (R. Schmied and P. Treutlein, *Tomographic reconstruction
of the Wigner function on the Bloch sphere*, arXiv:1101.4131v1).

The paper's chain of identities is formalized at the level at which it is purely algebraic:

* equation (1): the spherical-harmonic expansion `W(ϑ,ϕ) = Σ_{kq} ρ_{kq} Y_{kq}(ϑ,ϕ)`;
* equations (2a)/(2b): the Clebsch–Gordan transforms between the Dicke representation and the
  `(k,q)` coefficients, restricted to the `q = 0` sector;
* equation (3): the selection rule `q = m - m'`, which collapses the `q`-sum;
* equation (7): Clebsch–Gordan orthonormality, which makes the filtered backprojection exact
  in the ideal limit (`ρ^{(fbp)}_{kq} = ρ_{kq}`);
* equation (8) combined with the prefactor of (5): the `2π/(2k+1)` overlap cancels the
  `(2k+1)/(2π)` filter/hemisphere normalisation;
* equation (10): the angular power spectrum `C_k`;
* equations (11)–(12): the Gaussian damping factors `exp(-α k(k+1))` that cut the
  reconstruction off smoothly at large `k`;
* equation (13): the assembly of `W` from single Stern–Gerlach contributions `Ξ_{jm}(cos η)`;
* equation (14): the contribution `Ξ_{jm}` as a finite sum over `k ≤ 2j`.

Spherical harmonics, Wigner rotation matrices, Clebsch–Gordan coefficients and Legendre
polynomials are kept abstract: they enter only through their linearity and orthonormality
properties, which is exactly the level at which the paper's reconstruction is algebraic.
-/

namespace QatlibQuantumMeasurement.Papers.BlochWigner11

@[expose] public section

noncomputable section

/-! ## Equation (1): the spherical-harmonic expansion of the Wigner function -/

/-- The triangular index set `{(k,q) : 0 ≤ k ≤ 2j, |q| ≤ k}` of the double sum in equation (1),
realized as the subset of the full `(2j+1) × (2j+1)` grid on which `q ≤ k`. -/
public def modeFinset (j : ℕ) : Finset (Fin (2 * j + 1) × Fin (2 * j + 1)) :=
  Finset.univ.filter (fun p => p.2.val ≤ p.1.val)

/-- Equation (1): `W(ϑ,ϕ) = Σ_{k=0}^{2j} Σ_{q=-k}^{k} ρ_{kq} Y_{kq}(ϑ,ϕ)`, with the spherical
harmonics `Y` and the coefficients `ρ` kept as abstract kernels. -/
public def wignerFun {j : ℕ}
    (Y : Fin (2 * j + 1) → Fin (2 * j + 1) → ℝ → ℝ → ℝ)
    (rho : Fin (2 * j + 1) → Fin (2 * j + 1) → ℝ) (theta phi : ℝ) : ℝ :=
  ∑ p ∈ modeFinset j, rho p.1 p.2 * Y p.1 p.2 theta phi

/-- Equation (1) is additive in the coefficients `ρ_{kq}`: the Wigner function is linear in the
spherical-harmonic decomposition. -/
public theorem wignerFun_add {j : ℕ}
    (Y : Fin (2 * j + 1) → Fin (2 * j + 1) → ℝ → ℝ → ℝ)
    (rho rho' : Fin (2 * j + 1) → Fin (2 * j + 1) → ℝ) (theta phi : ℝ) :
    wignerFun Y (fun k q => rho k q + rho' k q) theta phi
      = wignerFun Y rho theta phi + wignerFun Y rho' theta phi := by
  unfold wignerFun
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  ring

/-- Equation (1) is homogeneous in the coefficients `ρ_{kq}`: rescaling the spherical-harmonic
coefficients rescales the Wigner function. -/
public theorem wignerFun_smul {j : ℕ}
    (Y : Fin (2 * j + 1) → Fin (2 * j + 1) → ℝ → ℝ → ℝ)
    (c : ℝ) (rho : Fin (2 * j + 1) → Fin (2 * j + 1) → ℝ) (theta phi : ℝ) :
    wignerFun Y (fun k q => c * rho k q) theta phi = c * wignerFun Y rho theta phi := by
  unfold wignerFun
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  ring

/-- Equation (1) with all coefficients zero gives the identically vanishing Wigner function. -/
public theorem wignerFun_zero {j : ℕ}
    (Y : Fin (2 * j + 1) → Fin (2 * j + 1) → ℝ → ℝ → ℝ) (theta phi : ℝ) :
    wignerFun Y (fun _ _ => 0) theta phi = 0 := by
  unfold wignerFun
  simp

/-! ## Equation (3): the Clebsch–Gordan selection rule -/

/-- The selection rule of equation (3): the Clebsch–Gordan coefficient `t^{jmm'}_{kq}` vanishes
unless `q = m - m'`. -/
public def SelectionRule (t : ℤ → ℤ → ℤ → ℤ → ℝ) : Prop :=
  ∀ m m' k q, q ≠ m - m' → t m m' k q = 0

/-- Equation (3): because `t^{jmm'}_{kq} = 0` for `q ≠ m - m'`, the sum over `q` in the
Clebsch–Gordan expansion collapses to the single term `q = m - m'`. -/
public theorem selection_sum (t : ℤ → ℤ → ℤ → ℤ → ℝ) (hsel : SelectionRule t)
    (s : Finset ℤ) (m m' k : ℤ) (hmem : m - m' ∈ s) (g : ℤ → ℝ) :
    ∑ q ∈ s, t m m' k q * g q = t m m' k (m - m') * g (m - m') := by
  have hzero : ∀ m m' k q, q ≠ m - m' → t m m' k q = 0 := hsel
  have h := Finset.sum_eq_single (s := s) (f := fun q => t m m' k q * g q) (m - m')
    (fun q _ hq => by simp [hzero m m' k q hq])
    (fun hnot => absurd hmem hnot)
  simpa using h

/-- Kronecker-delta collapse used by the orthonormality relations (7) and (8): a sum weighted
by `δ_{xa}` selects the term `x = a`. -/
public theorem sum_mul_ite_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (g : ι → ℝ) (a : ι) :
    (∑ x, g x * (if x = a then (1 : ℝ) else 0)) = g a := by
  simp

/-! ## Equations (2a)–(2b) and (7): the Clebsch–Gordan transform and its inverse -/

/-- Equation (2b) restricted to `q = 0`: the coefficient `ρ_{k0}` is the sum of the Dicke
diagonal `ρ_{mm}` against the Clebsch–Gordan coefficients `t^{jmm}_{k0}` (by (3) only the
diagonal `m = m'` survives). -/
public def cgcTransform {J K : ℕ} (t : Fin K → Fin J → ℝ) (rho : Fin J → ℝ) : Fin K → ℝ :=
  fun k => ∑ m, rho m * t k m

/-- Equation (2a) restricted to `q = 0`: the Dicke diagonal `ρ_{mm}` reconstructed from the
coefficients `ρ_{k0}`. -/
public def cgcBackproject {J K : ℕ} (t : Fin K → Fin J → ℝ) (c : Fin K → ℝ) : Fin J → ℝ :=
  fun m => ∑ k, c k * t k m

/-- Equation (2b) is additive in the Dicke diagonal. -/
public theorem cgcTransform_add {J K : ℕ} (t : Fin K → Fin J → ℝ) (rho rho' : Fin J → ℝ) :
    cgcTransform t (fun m => rho m + rho' m) = cgcTransform t rho + cgcTransform t rho' := by
  funext k
  dsimp only [cgcTransform, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  ring

/-- Equation (2b) is homogeneous in the Dicke diagonal. -/
public theorem cgcTransform_smul {J K : ℕ} (t : Fin K → Fin J → ℝ) (c : ℝ)
    (rho : Fin J → ℝ) :
    cgcTransform t (fun m => c * rho m) = fun k => c * cgcTransform t rho k := by
  funext k
  unfold cgcTransform
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  ring

/-- Equation (7) implies that the filtered backprojection is exact: with the Clebsch–Gordan
orthonormality `Σ_m t^{jmm}_{k0} t^{jmm}_{k'0} = δ_{kk'}`, equation (2a) followed by equation
(2b) reproduces the coefficients `ρ_{k0}` — the paper's `ρ^{(fbp)}_{kq} = ρ_{kq}` in the limit
of infinitely many homogeneously distributed measurements. -/
public theorem cgcBackproject_cgcTransform {J K : ℕ} (t : Fin K → Fin J → ℝ)
    (horth : ∀ a b : Fin K, (∑ m, t a m * t b m) = if a = b then (1 : ℝ) else 0)
    (c : Fin K → ℝ) :
    cgcTransform t (cgcBackproject t c) = c := by
  funext k
  have hkey : (∑ m, (∑ a, c a * t a m) * t k m) = ∑ a, c a * (∑ m, t a m * t k m) := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    ring
  unfold cgcTransform cgcBackproject
  rw [hkey]
  simp only [horth]
  exact sum_mul_ite_eq c k

/-- The transpose of (7): with `Σ_k t^{jma}_{k0} t^{jmb}_{k0} = δ_{ab}`, equation (2b) followed
by equation (2a) returns the original Dicke diagonal, i.e. the density matrix is recovered from
its reconstructed coefficients. -/
public theorem cgcTransform_cgcBackproject {J K : ℕ} (t : Fin K → Fin J → ℝ)
    (horth : ∀ a b : Fin J, (∑ k, t k a * t k b) = if a = b then (1 : ℝ) else 0)
    (rho : Fin J → ℝ) :
    cgcBackproject t (cgcTransform t rho) = rho := by
  funext m
  have hkey : (∑ k, (∑ j, rho j * t k j) * t k m) = ∑ j, rho j * (∑ k, t k j * t k m) := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  unfold cgcBackproject cgcTransform
  rw [hkey]
  simp only [horth]
  exact sum_mul_ite_eq rho m

/-- Equations (4) and (7): the filtered backprojection is a projector — applying the
reconstruction twice gives the same coefficients as applying it once. -/
public theorem cgc_reconstruction_idem {J K : ℕ} (t : Fin K → Fin J → ℝ)
    (horth : ∀ a b : Fin K, (∑ m, t a m * t b m) = if a = b then (1 : ℝ) else 0)
    (c : Fin K → ℝ) :
    cgcTransform t (cgcBackproject t (cgcTransform t (cgcBackproject t c)))
      = cgcTransform t (cgcBackproject t c) :=
  cgcBackproject_cgcTransform t horth (cgcTransform t (cgcBackproject t c))

/-- Equation (2a) summed over the Dicke diagonal: the trace of the density matrix equals the
`k`-space coefficients weighted by the column sums `Σ_m t^{jmm}_{k0}` of the
Clebsch–Gordan kernel. -/
public theorem cgc_trace {J K : ℕ} (t : Fin K → Fin J → ℝ) (c : Fin K → ℝ) :
    (∑ m, cgcBackproject t c m) = ∑ k, c k * (∑ m, t k m) := by
  unfold cgcBackproject
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.mul_sum]

/-! ## Stratonovich–Weyl kernel: linearity and trace-orthonormal recovery -/

/-- The Hilbert–Schmidt trace pairing `Tr(A B) = Σ_{ij} A_{ij} B_{ji}` on square arrays,
written over the flat index type `Fin N × Fin N`. -/
public def hsPair {N : ℕ} (A B : Fin N × Fin N → ℝ) : ℝ :=
  ∑ p, A p * B (p.2, p.1)

/-- Expansion of a density operator in the Stratonovich–Weyl kernel,
`ρ = Σ_{kq} ρ_{kq} w_{kq}`, the operator form of equation (2a). -/
public def swExpand {N I : ℕ} (W : Fin I → Fin N × Fin N → ℝ) (rho : Fin I → ℝ) :
    Fin N × Fin N → ℝ :=
  fun p => ∑ a, rho a * W a p

/-- The Stratonovich–Weyl expansion (2a) is additive in the coefficients. -/
public theorem swExpand_add {N I : ℕ} (W : Fin I → Fin N × Fin N → ℝ) (rho rho' : Fin I → ℝ) :
    swExpand W (fun a => rho a + rho' a) = swExpand W rho + swExpand W rho' := by
  funext p
  dsimp only [swExpand, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- Trace-orthonormality `Tr(w_a w_b) = δ_{ab}` of the Stratonovich–Weyl kernel (the covariant
normalisation underlying (2a)) gives the spin-`j` expectation recovery: for
`ρ = Σ_a ρ_a w_a` one has `Tr(ρ w_b) = ρ_b`, i.e. every coefficient of the Wigner function is
an expectation value of the kernel. -/
public theorem sw_expectation_recovery {N I : ℕ} (W : Fin I → Fin N × Fin N → ℝ)
    (horth : ∀ a b : Fin I, hsPair (W a) (W b) = if a = b then (1 : ℝ) else 0)
    (rho : Fin I → ℝ) (b : Fin I) :
    hsPair (swExpand W rho) (W b) = rho b := by
  have hkey : hsPair (swExpand W rho) (W b) = ∑ a, rho a * hsPair (W a) (W b) := by
    unfold hsPair swExpand
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [hkey]
  simp only [horth]
  exact sum_mul_ite_eq rho b

/-! ## Equations (5) and (8): spherical-harmonic orthonormality cancels the filter -/

/-- Equations (5) and (8) combined: the `(2k+1)/(2π)` prefactor of the hemisphere average in
(5) and the spherical-harmonic overlap `2π/(2k+1)` of (8) cancel exactly, leaving unit weight
for each mode `k` in the ideal limit of the reconstruction. -/
public theorem filter_cancels_overlap (k : ℕ) :
    ((2 * (k : ℝ) + 1) / (2 * Real.pi)) * (2 * Real.pi / (2 * (k : ℝ) + 1)) = 1 := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hk : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
  field_simp

/-! ## Equation (10): the angular power spectrum -/

/-- Equation (10): the angular power spectrum `C_k = (2k+1)^{-1} Σ_{q=-k}^{k} |ρ_{kq}|²` of the
`2k+1` coefficients of one partial wave, with `w` standing for the filter factor `2k+1`. -/
public def powerSpectrum {ι : Type*} [Fintype ι] (w : ℝ) (rho : ι → ℝ) : ℝ :=
  w⁻¹ * ∑ q, rho q ^ 2

/-- Equation (10): the angular power spectrum is non-negative. -/
public theorem powerSpectrum_nonneg {ι : Type*} [Fintype ι] {w : ℝ} (hw : 0 < w)
    (rho : ι → ℝ) : 0 ≤ powerSpectrum w rho := by
  unfold powerSpectrum
  have hsum : 0 ≤ ∑ q, rho q ^ 2 := Finset.sum_nonneg (fun q _ => sq_nonneg (rho q))
  have hinv : 0 ≤ w⁻¹ := le_of_lt (inv_pos.2 hw)
  exact mul_nonneg hinv hsum

/-- Equation (10): vanishing coefficients give a vanishing angular power spectrum. -/
public theorem powerSpectrum_zero {ι : Type*} [Fintype ι] (w : ℝ) :
    powerSpectrum w (fun _ : ι => (0 : ℝ)) = 0 := by
  unfold powerSpectrum
  simp

/-! ## Equations (11)–(12): Gaussian damping of the high-`k` partial waves -/

/-- The leading-order Gaussian damping factor `exp(-α k(k+1))` of equations (11) and (12). -/
public def damp (alpha : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-(alpha * ((k : ℝ) * ((k : ℝ) + 1))))

/-- Equations (11)–(12): without measurement uncertainty (`α = 0`) the damping is absent. -/
public theorem damp_zero_alpha (k : ℕ) : damp 0 k = 1 := by
  unfold damp
  simp

/-- Equations (11)–(12): the `k = 0` mode is never damped. -/
public theorem damp_zero_mode (alpha : ℝ) : damp alpha 0 = 1 := by
  unfold damp
  simp

/-- Equations (11)–(12): the damping factors form a one-parameter semigroup, so independent
uncertainty sources with exponents `α` and `β` combine additively into `α + β`. -/
public theorem damp_mul (alpha beta : ℝ) (k : ℕ) :
    damp alpha k * damp beta k = damp (alpha + beta) k := by
  unfold damp
  rw [← Real.exp_add]
  congr 1
  ring

/-- Equations (11)–(12): the damping factor is strictly positive for every `k`. -/
public theorem damp_pos (alpha : ℝ) (k : ℕ) : 0 < damp alpha k := by
  unfold damp
  exact Real.exp_pos _

/-- Equations (11)–(12): for a non-negative exponent the damping factor never exceeds one. -/
public theorem damp_le_one {alpha : ℝ} (halpha : 0 ≤ alpha) (k : ℕ) : damp alpha k ≤ 1 := by
  unfold damp
  have hw : (0 : ℝ) ≤ (k : ℝ) * ((k : ℝ) + 1) := by positivity
  have h : 0 ≤ alpha * ((k : ℝ) * ((k : ℝ) + 1)) := mul_nonneg halpha hw
  exact Real.exp_le_one_iff.mpr (by linarith)

/-- The combined damping exponent `α = σ_N²/(2j(2j−1)) + σ_Ω²/4` of section 2.2, merging the
Clebsch–Gordan damping (11) and the rotation-matrix damping (12) into one smoothing
`ρ_{kq} ↦ ρ_{kq} e^{-αk(k+1)}`. -/
public def dampingExponent (sigmaN sigmaOmega : ℝ) (j : ℕ) : ℝ :=
  sigmaN ^ 2 / (2 * (j : ℝ) * (2 * (j : ℝ) - 1)) + sigmaOmega ^ 2 / 4

/-- Equations (11) and (12): the two damping formulas combine into the single smoothing
`ρ_{kq} ↦ ρ_{kq} e^{-αk(k+1)}` with `α = σ_N²/(2j(2j−1)) + σ_Ω²/4`, as stated in section 2.2,
via the linearity of the filtered backprojection (9). -/
public theorem damp_dampingExponent (sigmaN sigmaOmega : ℝ) (j k : ℕ) :
    damp (dampingExponent sigmaN sigmaOmega j) k
      = damp (sigmaN ^ 2 / (2 * (j : ℝ) * (2 * (j : ℝ) - 1))) k
        * damp (sigmaOmega ^ 2 / 4) k := by
  unfold dampingExponent
  exact (damp_mul (sigmaN ^ 2 / (2 * (j : ℝ) * (2 * (j : ℝ) - 1)))
    (sigmaOmega ^ 2 / 4) k).symm

/-! ## Equation (13): assembly of the reconstructed Wigner function -/

/-- Equation (13): the reconstructed Wigner function `W^{(fbp)} = Σ_n c_n Ξ_{j_n m_n}(cos η_n)`
as the weighted sum of the single Stern–Gerlach contributions. -/
public def assembledWigner {M : ℕ} (c Xi : Fin M → ℝ) : ℝ :=
  ∑ n, c n * Xi n

/-- Equation (13) with the weight normalisation `Σ_n c_n = 1` of section 2: a constant unit
contribution from every measurement reproduces `W ≡ 1`. -/
public theorem assembledWigner_one {M : ℕ} (c : Fin M → ℝ) (hc : (∑ n, c n) = 1) :
    assembledWigner c (fun _ => 1) = 1 := by
  unfold assembledWigner
  simpa using hc

/-- Equation (13) is additive in the single-measurement contributions `Ξ_{j_n m_n}`. -/
public theorem assembledWigner_add {M : ℕ} (c Xi Xi' : Fin M → ℝ) :
    assembledWigner c (fun n => Xi n + Xi' n) = assembledWigner c Xi + assembledWigner c Xi' := by
  unfold assembledWigner
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  ring

/-- The relative angle of equation (13): `cos η = cos ϑ cos ϑₙ + sin ϑ sin ϑₙ cos(ϕ − ϕₙ)`
between the quantisation axis `(ϑₙ, ϕₙ)` and the point `(ϑ, ϕ)` of the Bloch sphere. -/
public def cosEta (theta phi thetan phin : ℝ) : ℝ :=
  Real.cos theta * Real.cos thetan + Real.sin theta * Real.sin thetan * Real.cos (phi - phin)

/-- Equation (13): `cos η` is symmetric in the two orientations. -/
public theorem cosEta_comm (theta phi thetan phin : ℝ) :
    cosEta theta phi thetan phin = cosEta thetan phin theta phi := by
  unfold cosEta
  have h : Real.cos (phin - phi) = Real.cos (phi - phin) := by
    rw [show phin - phi = -(phi - phin) by ring, Real.cos_neg]
  rw [h]
  ring

/-- Equation (13): the relative angle vanishes (i.e. `cos η = 1`) when the point of the Bloch
sphere coincides with the quantisation axis. -/
public theorem cosEta_self (theta phi : ℝ) : cosEta theta phi theta phi = 1 := by
  unfold cosEta
  rw [sub_self, Real.cos_zero, mul_one]
  calc Real.cos theta * Real.cos theta + Real.sin theta * Real.sin theta
      = Real.cos theta ^ 2 + Real.sin theta ^ 2 := by ring
    _ = 1 := Real.cos_sq_add_sin_sq theta

/-! ## Equation (14): the single-measurement contribution `Ξ_{jm}` -/

/-- The mode weight `(2k+1)^{3/2}` of equation (14), written as `(2k+1)·√(2k+1)`. -/
public def xiWeight (k : ℕ) : ℝ :=
  (2 * (k : ℝ) + 1) * Real.sqrt (2 * (k : ℝ) + 1)

/-- Equation (14): `Ξ_{jm}(x) = (4π)^{-1/2} Σ_{k=0}^{2j} (2k+1)^{3/2} t^{jmm}_{k0} P_k(x)`,
with the Clebsch–Gordan coefficients `t` and the Legendre polynomials `P` kept abstract. -/
public def xiContribution (j : ℕ) (t : ℕ → ℝ) (P : ℕ → ℝ → ℝ) (x : ℝ) : ℝ :=
  (Real.sqrt (4 * Real.pi))⁻¹ * ∑ k ∈ Finset.range (2 * j + 1), xiWeight k * t k * P k x

/-- Equation (14) is additive in the Clebsch–Gordan coefficients `t^{jmm}_{k0}`. -/
public theorem xiContribution_add (j : ℕ) (t t' : ℕ → ℝ) (P : ℕ → ℝ → ℝ) (x : ℝ) :
    xiContribution j (fun k => t k + t' k) P x
      = xiContribution j t P x + xiContribution j t' P x := by
  unfold xiContribution
  have hsum : (∑ k ∈ Finset.range (2 * j + 1), xiWeight k * (t k + t' k) * P k x)
      = (∑ k ∈ Finset.range (2 * j + 1), xiWeight k * t k * P k x)
        + ∑ k ∈ Finset.range (2 * j + 1), xiWeight k * t' k * P k x := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hsum, mul_add]

/-- Equation (14) with all coefficients zero gives the identically vanishing contribution. -/
public theorem xiContribution_zero (j : ℕ) (P : ℕ → ℝ → ℝ) (x : ℝ) :
    xiContribution j (fun _ => 0) P x = 0 := by
  unfold xiContribution
  simp

/-- Equation (14): the `(4π)^{-1/2}` normalisation is a genuine normalisation, i.e.
`√(4π) · (√(4π))^{-1} = 1`. -/
public theorem xiContribution_normalization :
    Real.sqrt (4 * Real.pi) * (Real.sqrt (4 * Real.pi))⁻¹ = 1 := by
  have hp : (0 : ℝ) < 4 * Real.pi := by positivity
  have h : Real.sqrt (4 * Real.pi) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hp)
  exact mul_inv_cancel₀ h

end

end

end QatlibQuantumMeasurement.Papers.BlochWigner11
