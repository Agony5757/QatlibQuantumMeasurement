module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Heralded polynomial-time quantum state tomography

Algebraic certificate identities from Flammia, Gross, Bartlett and Somma,
*Heralded Polynomial-Time Quantum State Tomography*, arXiv:1002.3839v2.

The file records the post-selection normalisation of a heralded state, the
propagation of the local trace-norm errors of Eq. (1) into the summed witness
bound defining `tau`, the derivation of the fidelity guarantee of Eq. (2), the
spectral-gap consequence of the projection estimates of Eqs. (5) and (6), the
resulting trace-distance bound, and the polynomial parameter and copy scaling
of the H-MPS algorithm.
-/

namespace QatlibQuantumMeasurement.Papers.HeraldedQST10

open scoped BigOperators

@[expose] public section

/-! ## Heralded post-selection -/

/-- Heralded probability: conditioning on success with probability `p`, a joint probability
`joint` of success and acceptance becomes `joint / p`. This is the post-selection step behind
the statement that the H-MPS procedure heralds its own success (p. 1). -/
public noncomputable def heralded_probability (p joint : ℝ) : ℝ :=
  joint / p

/-- Post-selected probabilities are non-negative (p. 1, heralded conditioning). -/
public theorem heralded_probability_nonneg {p joint : ℝ} (hp : 0 < p) (hjoint : 0 ≤ joint) :
    0 ≤ heralded_probability p joint := by
  unfold heralded_probability
  exact div_nonneg hjoint hp.le

/-- Post-selected probabilities are at most one, since conditioning on the success event
cannot increase the acceptance probability (p. 1, heralded conditioning). -/
public theorem heralded_probability_le_one {p joint : ℝ} (hp : 0 < p) (hjoint : joint ≤ p) :
    heralded_probability p joint ≤ 1 := by
  unfold heralded_probability
  rw [div_le_one hp]
  exact hjoint

/-- The heralded density matrix: conditioning the un-normalised state `rho` on success with
probability `p` rescales it by `p⁻¹` (p. 1, heralded conditioning). -/
public noncomputable def post_selected_state {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℂ) (rho : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  p⁻¹ • rho

/-- Post-selection preserves normalisation: if the un-normalised state has trace `p`, the
heralded state has unit trace (p. 1, heralded conditioning). -/
public theorem trace_post_selected_state {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℂ} {rho : Matrix ι ι ℂ} (hp : p ≠ 0) (htrace : Matrix.trace rho = p) :
    Matrix.trace (post_selected_state p rho) = 1 := by
  unfold post_selected_state
  rw [Matrix.trace_smul, htrace, smul_eq_mul, inv_mul_cancel₀ hp]

/-! ## The H-MPS error parameter -/

/-- The H-MPS error parameter of p. 3:
`tau = (1 - 2 * gamma)⁻¹ * ∑ j, (Tr[h_j σ_j] + eps_j)`. -/
public noncomputable def hmps_tau {n : ℕ} (gamma : ℝ) (witness eps : Fin n → ℝ) : ℝ :=
  (∑ j, (witness j + eps j)) / (1 - 2 * gamma)

/-- The error parameter `tau` is non-negative when `gamma < 1/2` and all local witness
expectations and trace-norm errors are non-negative (p. 3, definition of `tau`). -/
public theorem hmps_tau_nonneg {n : ℕ} {gamma : ℝ} {witness eps : Fin n → ℝ}
    (hgamma : gamma < 1 / 2) (hwitness : ∀ j, 0 ≤ witness j)
    (heps : ∀ j, 0 ≤ eps j) :
    0 ≤ hmps_tau gamma witness eps := by
  unfold hmps_tau
  have hden : 0 < 1 - 2 * gamma := by linarith
  have hnum : 0 ≤ ∑ j : Fin n, (witness j + eps j) :=
    Finset.sum_nonneg fun j _ => add_nonneg (hwitness j) (heps j)
  exact div_nonneg hnum hden.le

/-! ## Local trace-norm errors -/

/-- Equation (1): the local trace-norm error bound `‖ρ_j - σ_j‖_tr ≤ eps_j`, recorded for the
scalar expectation `Tr[h_j (ρ_j - σ_j)]` as `|rho - sigma| ≤ eps`. -/
public noncomputable def trace_norm_error_bound (rho sigma eps : ℝ) : Prop :=
  |rho - sigma| ≤ eps

/-- Equation (1) gives the one-sided estimate `rho ≤ sigma + eps` used in the witness sum. -/
public theorem le_add_of_trace_norm_error_bound {rho sigma eps : ℝ}
    (h : trace_norm_error_bound rho sigma eps) : rho ≤ sigma + eps := by
  unfold trace_norm_error_bound at h
  have h' := abs_le.mp h
  linarith [h'.1, h'.2]

/-- Summing the one-sided bounds from Eq. (1) over all blocks bounds the summed true witness
expectation by the numerator of `tau`. -/
public theorem witness_sum_le {n : ℕ} {sigma rho eps : Fin n → ℝ}
    (h : ∀ j, rho j ≤ sigma j + eps j) :
    ∑ j, rho j ≤ ∑ j, (sigma j + eps j) := by
  exact Finset.sum_le_sum fun j _ => h j

/-- Eq. (1) summed over the blocks: local trace-norm bounds imply the witness bound entering
`tau`. -/
public theorem witness_sum_le_of_trace_norm {n : ℕ} {sigma rho eps : Fin n → ℝ}
    (h : ∀ j, trace_norm_error_bound (rho j) (sigma j) (eps j)) :
    ∑ j, rho j ≤ ∑ j, (sigma j + eps j) :=
  witness_sum_le fun j => le_add_of_trace_norm_error_bound (h j)

/-! ## The fidelity certificate -/

/-- Equation (2): if the gap bound `(1 - 2 * gamma) * (1 - F) ≤ N` holds and
`tau = N / (1 - 2 * gamma)` with `gamma < 1/2`, then the fidelity `F = <Psi|rho|Psi>` satisfies
`F >= 1 - tau`. -/
public theorem fidelity_ge_one_sub_tau {gamma F N tau : ℝ}
    (hgamma : 2 * gamma < 1) (hgap : (1 - 2 * gamma) * (1 - F) ≤ N)
    (htau : tau = N / (1 - 2 * gamma)) :
    1 - tau ≤ F := by
  have hden : 0 < 1 - 2 * gamma := by linarith
  have hN : (1 - F) * (1 - 2 * gamma) ≤ N := by
    calc
      (1 - F) * (1 - 2 * gamma) = (1 - 2 * gamma) * (1 - F) := by ring
      _ ≤ N := hgap
  have hNd : 1 - F ≤ N / (1 - 2 * gamma) := by
    rw [le_div_iff₀ hden]
    exact hN
  rw [htau]
  linarith

/-- H-MPS certificate: the gap bound with the error parameter `tau` gives the fidelity
guarantee `F >= 1 - tau` of Eq. (2). -/
public theorem hmps_fidelity_certificate {n : ℕ} {gamma F : ℝ} {witness eps : Fin n → ℝ}
    (hgamma : 2 * gamma < 1)
    (hgap : (1 - 2 * gamma) * (1 - F) ≤ ∑ j, (witness j + eps j)) :
    1 - hmps_tau gamma witness eps ≤ F := by
  exact fidelity_ge_one_sub_tau (gamma := gamma) (F := F)
    (N := ∑ j, (witness j + eps j)) (tau := hmps_tau gamma witness eps)
    hgamma hgap rfl

/-- End-to-end certificate: Eq. (1), propagated through the witness sum, yields the fidelity
guarantee of Eq. (2). -/
public theorem hmps_certificate_from_local {n : ℕ} {gamma F : ℝ} {sigma rho eps : Fin n → ℝ}
    (hgamma : 2 * gamma < 1)
    (hlocal : ∀ j, trace_norm_error_bound (rho j) (sigma j) (eps j))
    (hgap : (1 - 2 * gamma) * (1 - F) ≤ ∑ j, rho j) :
    1 - hmps_tau gamma sigma eps ≤ F := by
  apply hmps_fidelity_certificate (gamma := gamma) (F := F) (witness := sigma) (eps := eps)
    hgamma
  calc
    (1 - 2 * gamma) * (1 - F) ≤ ∑ j, rho j := hgap
    _ ≤ ∑ j, (sigma j + eps j) := witness_sum_le_of_trace_norm hlocal

/-! ## The spectral gap and the eigenvalue sum -/

/-- The eigenvalue sum after Eq. (6): if `p_i = <E_i|rho|E_i>` are probabilities with
`p_0 = F`, `E_0 = 0`, and every other eigenvalue satisfies `E_i >= 1 - 2 * gamma`, then
`Tr[H rho] = ∑ i, E_i * p_i >= (1 - 2 * gamma) * (1 - F)`. -/
public theorem trace_parent_hamiltonian_ge {m : ℕ} {E p : Fin (m + 1) → ℝ} {gamma F : ℝ}
    (hE0 : E 0 = 0) (hE : ∀ i : Fin m, 1 - 2 * gamma ≤ E i.succ)
    (hp : ∀ i : Fin (m + 1), 0 ≤ p i) (hsum : ∑ i, p i = 1) (hp0 : p 0 = F) :
    (1 - 2 * gamma) * (1 - F) ≤ ∑ i, E i * p i := by
  rw [Fin.sum_univ_succ]
  have hzero : E 0 * p 0 = 0 := by rw [hE0, zero_mul]
  rw [hzero, zero_add]
  have hsum' : (∑ i : Fin m, p i.succ) = 1 - F := by
    have h := hsum
    rw [Fin.sum_univ_succ, hp0] at h
    linarith
  have hbound : ∑ i : Fin m, (1 - 2 * gamma) * p i.succ ≤
      ∑ i : Fin m, E i.succ * p i.succ :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hE i) (hp i.succ)
  have hconst : ∑ i : Fin m, (1 - 2 * gamma) * p i.succ =
      (1 - 2 * gamma) * (1 - F) := by
    rw [← Finset.mul_sum, hsum']
  linarith

/-- Equation (5): `H^2 >= H - gamma * T` together with the telescoping bound `T <= 2 * H`
for `T = ∑ j, (h_j + h_{j+1})` gives `H^2 >= (1 - 2 * gamma) * H`, the gap estimate proved
after Eq. (6). -/
public theorem gap_inequality_of_anticommutator {H T gamma : ℝ}
    (hgamma : 0 ≤ gamma) (hT : T ≤ 2 * H) (hgap : H - gamma * T ≤ H ^ 2) :
    (1 - 2 * gamma) * H ≤ H ^ 2 := by
  have h1 : gamma * T ≤ 2 * gamma * H := by
    calc
      gamma * T ≤ gamma * (2 * H) := mul_le_mul_of_nonneg_left hT hgamma
      _ = 2 * gamma * H := by ring
  have h2 : H - 2 * gamma * H ≤ H - gamma * T := by linarith
  calc
    (1 - 2 * gamma) * H = H - 2 * gamma * H := by ring
    _ ≤ H - gamma * T := h2
    _ ≤ H ^ 2 := hgap

/-- Eq. (5): if `H^2 >= (1 - 2 * gamma) * H` holds on an eigenvector with positive eigenvalue
`E`, then `E >= 1 - 2 * gamma`; this is the spectral gap bound `gap(H) >= 1 - 2 * gamma`. -/
public theorem eigenvalue_ge_one_sub_two_gamma {E gamma : ℝ} (hE : 0 < E)
    (hH : (1 - 2 * gamma) * E ≤ E ^ 2) :
    1 - 2 * gamma ≤ E := by
  by_contra hcon
  have hlt : E < 1 - 2 * gamma := not_le.mp hcon
  have hneg : E * (E - (1 - 2 * gamma)) < 0 :=
    mul_neg_of_pos_of_neg hE (by linarith)
  have hpos : 0 ≤ E * (E - (1 - 2 * gamma)) := by
    have hEq : E * (E - (1 - 2 * gamma)) = E ^ 2 - (1 - 2 * gamma) * E := by ring
    rw [hEq]
    linarith
  linarith

/-- Eqs. (5) and (6): if the block parameter satisfies `gamma_j <= gamma = max_j gamma_j`, the
eigenvalue bound `E >= 1 - 2 * gamma_j` upgrades to `E >= 1 - 2 * gamma`. -/
public theorem eigenvalue_ge_one_sub_two_gamma_of_le {E gamma gam : ℝ} (hE : 0 < E)
    (hle : gam ≤ gamma) (hblock : (1 - 2 * gam) * E ≤ E ^ 2) :
    1 - 2 * gamma ≤ E := by
  have h1 : 1 - 2 * gamma ≤ 1 - 2 * gam := by linarith
  have h2 : 1 - 2 * gam ≤ E := eigenvalue_ge_one_sub_two_gamma hE hblock
  linarith

/-- Full H-MPS certificate of Eq. (2): the spectral data of the parent Hamiltonian (zero
ground energy `E 0 = 0`, every other eigenvalue at least `1 - 2 * gamma`, probabilities
summing to one with `p 0 = F`) together with the local trace-norm bounds of Eq. (1) yield
`F >= 1 - tau`. -/
public theorem hmps_fidelity_certificate_of_spectrum {m : ℕ} {gamma F : ℝ}
    {E p sigma eps : Fin (m + 1) → ℝ}
    (hgamma : 2 * gamma < 1)
    (hE0 : E 0 = 0) (hE : ∀ i : Fin m, 1 - 2 * gamma ≤ E i.succ)
    (hp : ∀ i : Fin (m + 1), 0 ≤ p i) (hsum : ∑ i, p i = 1) (hp0 : p 0 = F)
    (hlocal : ∀ j, trace_norm_error_bound (E j * p j) (sigma j) (eps j)) :
    1 - hmps_tau gamma sigma eps ≤ F := by
  exact hmps_certificate_from_local (gamma := gamma) (F := F) (sigma := sigma) (eps := eps)
    (rho := fun j => E j * p j) hgamma hlocal
    (trace_parent_hamiltonian_ge hE0 hE hp hsum hp0)

/-! ## Trace-distance bound -/

/-- Equation (2) implies a trace-distance bound: if `0 <= F <= 1` and `F >= 1 - tau`, then
`1 - F^2 <= 2 * tau`, so a trace-distance error `sqrt (1 - F^2)` is at most
`sqrt (2 * tau)`. -/
public theorem trace_distance_le_sqrt_two_tau {F tau : ℝ} (_hF0 : 0 ≤ F) (hF1 : F ≤ 1)
    (hF : 1 - tau ≤ F) :
    Real.sqrt (1 - F ^ 2) ≤ Real.sqrt (2 * tau) := by
  have h1 : 0 ≤ 1 - F := by linarith
  have h2 : 1 + F ≤ 2 := by linarith
  have h3 : (1 - F) * (1 + F) ≤ (1 - F) * 2 :=
    mul_le_mul_of_nonneg_left h2 h1
  have h4 : (1 - F) * 2 ≤ tau * 2 := by linarith
  have hmain : 1 - F ^ 2 ≤ 2 * tau := by
    calc
      1 - F ^ 2 = (1 - F) * (1 + F) := by ring
      _ ≤ (1 - F) * 2 := h3
      _ ≤ tau * 2 := h4
      _ = 2 * tau := by ring
  exact Real.sqrt_le_sqrt hmain

/-! ## Polynomial resource scaling -/

/-- The MPS of Eq. (3) with bond dimension `D` on `n` sites is specified by `n * D^2` complex
parameters (p. 2). -/
public def mps_parameter_count (n D : ℕ) : ℕ :=
  n * D ^ 2

/-- Parameter counting for Eq. (3): if the bond dimension satisfies `D <= d^k`, the
`n * D^2` parameters are at most `n * d^(2k)`, polynomial in `n` for fixed local dimension
`d` and block length `k`. -/
public theorem mps_parameter_count_le {n D d k : ℕ} (hD : D ≤ d ^ k) :
    mps_parameter_count n D ≤ n * d ^ (2 * k) := by
  unfold mps_parameter_count
  rw [pow_two]
  have hsq : D * D ≤ d ^ k * d ^ k := Nat.mul_le_mul hD hD
  have hkk : k + k = 2 * k := by ring
  have hpow : d ^ k * d ^ k = d ^ (2 * k) := by
    rw [← pow_add, hkk]
  calc
    n * (D * D) ≤ n * (d ^ k * d ^ k) := Nat.mul_le_mul_left n hsq
    _ = n * d ^ (2 * k) := by rw [hpow]

/-- Copy scaling: a local estimate with statistical error `sqrt (C / N)` after `N` copies
satisfies `eps^2 * N = C`, so the squared error is inversely proportional to the number of
copies (p. 1, polynomial measurement resources). -/
public theorem statistical_error_sq_mul_copies {C N eps : ℝ} (hN : 0 < N) (hC : 0 ≤ C)
    (heps : eps = Real.sqrt (C / N)) :
    eps ^ 2 * N = C := by
  have hNne : N ≠ 0 := ne_of_gt hN
  rw [heps, Real.sq_sqrt (div_nonneg hC hN.le)]
  field_simp [hNne]

end

end QatlibQuantumMeasurement.Papers.HeraldedQST10
