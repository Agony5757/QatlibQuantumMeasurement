module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Mean King reconstruction from affine resolvable designs

Formalization of Theorems 9 and 10 of A. Klappenecker and M. Rötteler,
*New Tales of the Mean King* (arXiv:quant-ph/0502138v1), pp. 9–13.
-/

namespace QatlibQuantumMeasurement.Papers.MeanKing05

open scoped RealInnerProductSpace

@[expose] public section

noncomputable section

/-- Incidence and parallelism data of a `(v, b, r, k, λ)` design. -/
public structure DesignData (Point Block : Type*) where
  v : ℕ
  b : ℕ
  r : ℕ
  k : ℕ
  lam : ℕ
  mem : Point → Block → Prop
  decMem : DecidableRel mem
  par : Block → Block → Prop
  decPar : DecidableRel par

attribute [instance] DesignData.decMem DesignData.decPar

variable {Point Block : Type*} [Fintype Block]

/-- The parallel class of a block `B₀`. -/
public def DesignData.parClass (D : DesignData Point Block)
    (B₀ : Block) : Finset Block :=
  Finset.univ.filter (fun B => D.par B B₀)

/-- The set of blocks incident with a point `p`. -/
public def DesignData.blocksOf (D : DesignData Point Block)
    (p : Point) : Finset Block :=
  Finset.univ.filter (fun B => D.mem p B)

/-- Axioms of a finite affine resolvable `(v, b, r, k, λ)` design (Lemmas 6–7 of
quant-ph/0502138v1, pp. 9–10). -/
public def DesignData.IsAffineResolvable (D : DesignData Point Block) : Prop :=
  0 < D.v ∧
  0 < D.k ∧
  D.k ≤ D.v ∧
  D.lam * (D.v - D.k) = D.k * (D.k - 1) ∧
  D.k + D.lam = D.r ∧
  D.b = D.v + D.r - 1 ∧
  (∀ B, D.par B B) ∧
  (∀ {B C}, D.par B C → D.par C B) ∧
  (∀ {A B C}, D.par A B → D.par B C → D.par A C) ∧
  (∀ B₀ : Block, (D.parClass B₀).card * D.k = D.v) ∧
  (∀ (p : Point) (B₀ : Block), ∃! B : Block, D.par B B₀ ∧ D.mem p B) ∧
  (∀ p : Point, (D.blocksOf p).card = D.r) ∧
  (∀ {p q : Point}, p ≠ q →
    (Finset.univ.filter (fun B => D.mem p B ∧ D.mem q B)).card = D.lam)

/-- Non-parallel block inner product `κ = k / v` of Eq. (2). -/
public def DesignData.kappa (D : DesignData Point Block) : ℝ :=
  (D.k : ℝ) / (D.v : ℝ)

/-- Reconstruction weight `β = 1 / √k` of Eq. (4). -/
public def DesignData.beta (D : DesignData Point Block) : ℝ :=
  1 / Real.sqrt (D.k : ℝ)

/-- Reconstruction weight `α = (r - 1) √k / v = (r - 1) κ β` of Eq. (4). -/
public def DesignData.alpha (D : DesignData Point Block) : ℝ :=
  ((D.r : ℝ) - 1) * D.kappa * D.beta

/-- Eq. (2): predicate asserting that `vec : Block → H` is a vector realization
of `D` in a real inner product space `H`. -/
public def DesignData.IsRealization {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (D : DesignData Point Block) (vec : Block → H) : Prop :=
  (∀ B, ⟪vec B, vec B⟫ = 1) ∧
  (∀ {B C}, D.par B C → B ≠ C → ⟪vec B, vec C⟫ = 0) ∧
  (∀ {B C}, ¬ D.par B C → ⟪vec B, vec C⟫ = D.kappa)

/-- Lemma 6(ii) in the real form `λ = (r - 1) k / v`. -/
public theorem DesignData.lam_eq_mul_kappa (D : DesignData Point Block)
    (hD : D.IsAffineResolvable) :
    (D.lam : ℝ) = ((D.r : ℝ) - 1) * D.kappa := by
  rcases hD with ⟨hv0, hk0, hkv, hL6ii, hL6iii, _⟩
  have hv : (0 : ℝ) < (D.v : ℝ) := by exact_mod_cast hv0
  have hk1 : 1 ≤ D.k := Nat.succ_le_of_lt hk0
  have hmain : (D.lam : ℝ) * (D.v : ℝ) = (D.k : ℝ) * ((D.r : ℝ) - 1) := by
    have h' : ((D.lam * (D.v - D.k) : ℕ) : ℝ) = ((D.k * (D.k - 1) : ℕ) : ℝ) := by
      rw [hL6ii]
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hkv, Nat.cast_sub hk1, Nat.cast_one] at h'
    have hr : (D.r : ℝ) = (D.k : ℝ) + (D.lam : ℝ) := by
      rw [← hL6iii]
      push_cast
      rfl
    rw [hr]
    nlinarith [h']
  unfold DesignData.kappa
  rw [← mul_div_assoc, eq_div_iff (ne_of_gt hv)]
  nlinarith [hmain]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Parallel-class sum `S_C = ∑_{B ∈ C} |B⟩`. -/
public def classSum (D : DesignData Point Block) (vec : Block → H) (B₀ : Block) : H :=
  ∑ B ∈ D.parClass B₀, vec B

/-- Eq. (4): Mean King reconstruction state
`|ψ_p⟩ = -α ∑_{B ∈ C} |B⟩ + β ∑_{B ∋ p} |B⟩` for a parallel class `C`. -/
public def psi (D : DesignData Point Block) (vec : Block → H) (B₀ : Block) (p : Point) : H :=
  (-D.alpha) • classSum D vec B₀ + D.beta • (∑ B ∈ D.blocksOf p, vec B)

private theorem class_card_real (D : DesignData Point Block)
    (hD : D.IsAffineResolvable) (B₀ : Block) :
    ((D.parClass B₀).card : ℝ) = (D.v : ℝ) / (D.k : ℝ) := by
  have hk : (D.k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hD.2.1)
  have h : ((D.parClass B₀).card : ℝ) * (D.k : ℝ) = (D.v : ℝ) := by
    exact_mod_cast hD.2.2.2.2.2.2.2.2.2.1 B₀
  exact (eq_div_iff hk).mpr h

private theorem inner_classSum_vec [DecidableEq Block]
    (D : DesignData Point Block) (vec : Block → H)
    (hD : D.IsAffineResolvable) (hR : D.IsRealization vec) (C₀ B : Block) :
    ⟪classSum D vec C₀, vec B⟫ = 1 := by
  rcases hD with ⟨hv0, hk0, _, _, _, _, _, hsymm, htrans, hcc, _, _, _⟩
  unfold classSum
  rw [sum_inner]
  by_cases hpar : D.par B C₀
  · have hmem : B ∈ D.parClass C₀ := by
      simp [DesignData.parClass, hpar]
    rw [Finset.sum_eq_single B]
    · exact hR.1 B
    · intro A hA hne
      simp only [DesignData.parClass, Finset.mem_filter, Finset.mem_univ, true_and] at hA
      exact hR.2.1 (htrans hA (hsymm hpar)) hne
    · intro hnot
      exact absurd hmem hnot
  · have hconst : ∀ A ∈ D.parClass C₀, ⟪vec A, vec B⟫ = D.kappa := by
      intro A hA
      simp only [DesignData.parClass, Finset.mem_filter, Finset.mem_univ, true_and] at hA
      refine hR.2.2 ?_
      intro hAB
      exact hpar (htrans (hsymm hAB) hA)
    have hcard : ((D.parClass C₀).card : ℝ) = (D.v : ℝ) / (D.k : ℝ) := by
      have hk : (D.k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hk0)
      have h : ((D.parClass C₀).card : ℝ) * (D.k : ℝ) = (D.v : ℝ) := by
        exact_mod_cast hcc C₀
      exact (eq_div_iff hk).mpr h
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hcard]
    unfold DesignData.kappa
    have hk : (D.k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hk0)
    have hv : (D.v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hv0)
    field_simp [hk, hv]

private theorem inner_classSum_classSum [DecidableEq Block]
    (D : DesignData Point Block) (vec : Block → H)
    (hD : D.IsAffineResolvable) (hR : D.IsRealization vec) (C₀ C₁ : Block) :
    ⟪classSum D vec C₀, classSum D vec C₁⟫ = (D.v : ℝ) / (D.k : ℝ) := by
  have h0 : ⟪classSum D vec C₀, classSum D vec C₁⟫ =
      ∑ B ∈ D.parClass C₁, ⟪classSum D vec C₀, vec B⟫ :=
    inner_sum (D.parClass C₁) (fun B => vec B) (classSum D vec C₀)
  rw [h0]
  have h1 : ∀ B ∈ D.parClass C₁, ⟪classSum D vec C₀, vec B⟫ = 1 :=
    fun B _ => inner_classSum_vec D vec hD hR C₀ B
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one, class_card_real D hD C₁]

/-- Parallel-class invariance of the uniform class sum (quant-ph/0502138v1,
pp. 12–13): `∑_{B ∈ C₀} |B⟩ = ∑_{B ∈ C₁} |B⟩` for any two parallel classes. -/
public theorem classSum_eq [DecidableEq Block]
    (D : DesignData Point Block) (vec : Block → H)
    (hD : D.IsAffineResolvable) (hR : D.IsRealization vec) (C₀ C₁ : Block) :
    classSum D vec C₀ = classSum D vec C₁ := by
  have hsq : ⟪classSum D vec C₀ - classSum D vec C₁, classSum D vec C₀ - classSum D vec C₁⟫ = 0 := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right,
      inner_classSum_classSum D vec hD hR, inner_classSum_classSum D vec hD hR,
      inner_classSum_classSum D vec hD hR, inner_classSum_classSum D vec hD hR]
    ring
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hsq)

private theorem inner_blocksOf_vec_of_mem [DecidableEq Block]
    (D : DesignData Point Block) (vec : Block → H)
    (hD : D.IsAffineResolvable) (hR : D.IsRealization vec)
    {p : Point} {B₀ : Block} (hp : D.mem p B₀) :
    ⟪∑ B ∈ D.blocksOf p, vec B, vec B₀⟫ = 1 + ((D.r : ℝ) - 1) * D.kappa := by
  rcases hD with ⟨_, hk0, _, _, hL6iii, _, hrefl, _, _, _, huniq_cls, hcard, _⟩
  rw [sum_inner]
  have hB₀ : B₀ ∈ D.blocksOf p := by
    simp [DesignData.blocksOf, hp]
  rw [← Finset.add_sum_erase _ _ hB₀, hR.1 B₀]
  have hother : ∀ B ∈ (D.blocksOf p).erase B₀, ⟪vec B, vec B₀⟫ = D.kappa := by
    intro B hB
    rw [Finset.mem_erase] at hB
    simp only [DesignData.blocksOf, Finset.mem_filter, Finset.mem_univ, true_and] at hB
    refine hR.2.2 ?_
    intro hpar
    obtain ⟨U, _, huniq⟩ := huniq_cls p B₀
    have h1 : B = U := huniq B ⟨hpar, hB.2⟩
    have h2 : B₀ = U := huniq B₀ ⟨hrefl B₀, hp⟩
    exact hB.1 (h1.trans h2.symm)
  rw [Finset.sum_congr rfl hother, Finset.sum_const, nsmul_eq_mul,
    Finset.card_erase_of_mem hB₀, hcard p]
  have hr1 : 1 ≤ D.r := by omega
  rw [Nat.cast_sub hr1, Nat.cast_one]

private theorem inner_blocksOf_vec_of_not_mem [DecidableEq Block]
    (D : DesignData Point Block) (vec : Block → H)
    (hD : D.IsAffineResolvable) (hR : D.IsRealization vec)
    {p : Point} {B₀ : Block} (hp : ¬ D.mem p B₀) :
    ⟪∑ B ∈ D.blocksOf p, vec B, vec B₀⟫ = ((D.r : ℝ) - 1) * D.kappa := by
  rcases hD with ⟨_, hk0, _, _, hL6iii, _, _, _, _, _, huniq_cls, hcard, _⟩
  rw [sum_inner]
  obtain ⟨Bp, ⟨hBp_par, hBp_mem⟩, hBp_uniq⟩ := huniq_cls p B₀
  have hBp_in : Bp ∈ D.blocksOf p := by
    simp [DesignData.blocksOf, hBp_mem]
  have hBp_ne : Bp ≠ B₀ := fun h => hp (h ▸ hBp_mem)
  rw [← Finset.add_sum_erase _ _ hBp_in, hR.2.1 hBp_par hBp_ne, zero_add]
  have hother : ∀ B ∈ (D.blocksOf p).erase Bp, ⟪vec B, vec B₀⟫ = D.kappa := by
    intro B hB
    rw [Finset.mem_erase] at hB
    simp only [DesignData.blocksOf, Finset.mem_filter, Finset.mem_univ, true_and] at hB
    refine hR.2.2 ?_
    intro hpar
    exact hB.1 (hBp_uniq B ⟨hpar, hB.2⟩)
  rw [Finset.sum_congr rfl hother, Finset.sum_const, nsmul_eq_mul,
    Finset.card_erase_of_mem hBp_in, hcard p]
  have hr1 : 1 ≤ D.r := by omega
  rw [Nat.cast_sub hr1, Nat.cast_one]

/-- Theorem 10 (exact overlap evaluation, quant-ph/0502138v1, pp. 12–13):
`⟪ψ_p, |B₀⟩⟫ = 1 / √k` if `p ∈ B₀` and `0` if `p ∉ B₀`. -/
public theorem inner_psi_vec [DecidableEq Block]
    (D : DesignData Point Block) (vec : Block → H)
    (hD : D.IsAffineResolvable) (hR : D.IsRealization vec)
    (C₀ B₀ : Block) (p : Point) :
    ⟪psi D vec C₀ p, vec B₀⟫ = if D.mem p B₀ then D.beta else 0 := by
  unfold psi
  rw [inner_add_left, inner_smul_left, inner_smul_left]
  simp only [conj_trivial, inner_classSum_vec D vec hD hR]
  split_ifs with hp
  · rw [inner_blocksOf_vec_of_mem D vec hD hR hp]
    unfold DesignData.alpha
    ring
  · rw [inner_blocksOf_vec_of_not_mem D vec hD hR hp]
    unfold DesignData.alpha
    ring

/-- Theorem 10 of quant-ph/0502138v1 (p. 12): exact support discrimination,
`⟪ψ_p, |B₀⟩⟫ ≠ 0 ↔ p ∈ B₀`. -/
public theorem inner_psi_vec_ne_zero_iff [DecidableEq Block]
    (D : DesignData Point Block) (vec : Block → H)
    (hD : D.IsAffineResolvable) (hR : D.IsRealization vec)
    (C₀ B₀ : Block) (p : Point) :
    ⟪psi D vec C₀ p, vec B₀⟫ ≠ 0 ↔ D.mem p B₀ := by
  rw [inner_psi_vec D vec hD hR C₀ B₀ p]
  have hβ : D.beta ≠ 0 := by
    unfold DesignData.beta
    have hk : (0 : ℝ) < (D.k : ℝ) := by exact_mod_cast hD.2.1
    exact ne_of_gt (one_div_pos.mpr (Real.sqrt_pos.mpr hk))
  split_ifs with hp
  · simp [hβ, hp]
  · simp [hp]

private theorem inner_blocksOf_blocksOf_self [DecidableEq Block]
    (D : DesignData Point Block) (vec : Block → H)
    (hD : D.IsAffineResolvable) (hR : D.IsRealization vec) (p : Point) :
    ⟪∑ B ∈ D.blocksOf p, vec B, ∑ B ∈ D.blocksOf p, vec B⟫ =
      (D.r : ℝ) + (D.r : ℝ) * ((D.r : ℝ) - 1) * D.kappa := by
  have hcard := hD.2.2.2.2.2.2.2.2.2.2.2.1
  rw [inner_sum]
  have hterm : ∀ B₀ ∈ D.blocksOf p,
      ⟪∑ B ∈ D.blocksOf p, vec B, vec B₀⟫ = 1 + ((D.r : ℝ) - 1) * D.kappa := by
    intro B₀ hB₀
    simp only [DesignData.blocksOf, Finset.mem_filter, Finset.mem_univ, true_and] at hB₀
    exact inner_blocksOf_vec_of_mem D vec hD hR hB₀
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hcard p]
  ring

private theorem inner_blocksOf_blocksOf_ne [DecidableEq Block]
    (D : DesignData Point Block) (vec : Block → H)
    (hD : D.IsAffineResolvable) (hR : D.IsRealization vec)
    {p q : Point} (hpq : p ≠ q) :
    ⟪∑ B ∈ D.blocksOf p, vec B, ∑ B ∈ D.blocksOf q, vec B⟫ =
      (D.lam : ℝ) + (D.r : ℝ) * ((D.r : ℝ) - 1) * D.kappa := by
  have hD' : D.IsAffineResolvable := hD
  rcases hD with ⟨_, _, _, _, _, _, _, _, _, _, _, hcard, hcommon⟩
  rw [inner_sum]
  have hsplit : ∀ B₀ ∈ D.blocksOf q,
      ⟪∑ B ∈ D.blocksOf p, vec B, vec B₀⟫ =
        (if D.mem p B₀ then (1 : ℝ) else 0) + ((D.r : ℝ) - 1) * D.kappa := by
    intro B₀ _
    split_ifs with hp
    · exact inner_blocksOf_vec_of_mem D vec hD' hR hp
    · rw [zero_add]
      exact inner_blocksOf_vec_of_not_mem D vec hD' hR hp
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    hcard q]
  have hind : (∑ B₀ ∈ D.blocksOf q, if D.mem p B₀ then (1 : ℝ) else 0) = (D.lam : ℝ) := by
    rw [Finset.sum_boole]
    have hfilt : (D.blocksOf q).filter (fun B₀ => D.mem p B₀) =
        Finset.univ.filter (fun B₀ => D.mem p B₀ ∧ D.mem q B₀) := by
      ext B₀
      simp [DesignData.blocksOf, and_comm]
    rw [hfilt, hcommon hpq]
  rw [hind]
  ring

/-- Theorem 9 of quant-ph/0502138v1 (pp. 10–12): the reconstruction states
`{|ψ_p⟩ : p ∈ X}` of Eq. (4) form an orthonormal family, `⟪ψ_p, ψ_q⟫ = δ_{pq}`. -/
public theorem inner_psi_psi [DecidableEq Point] [DecidableEq Block]
    (D : DesignData Point Block) (vec : Block → H)
    (hD : D.IsAffineResolvable) (hR : D.IsRealization vec)
    (C₀ : Block) (p q : Point) :
    ⟪psi D vec C₀ p, psi D vec C₀ q⟫ = if p = q then 1 else 0 := by
  have hv0 := hD.1
  have hk0 := hD.2.1
  have hL6iii := hD.2.2.2.2.1
  have hcard := hD.2.2.2.2.2.2.2.2.2.2.2.1
  have hcross : ∀ x : Point, ⟪classSum D vec C₀, ∑ B ∈ D.blocksOf x, vec B⟫ = (D.r : ℝ) := by
    intro x
    rw [inner_sum]
    have h1 : ∀ B ∈ D.blocksOf x, ⟪classSum D vec C₀, vec B⟫ = 1 :=
      fun B _ => inner_classSum_vec D vec hD hR C₀ B
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one, hcard x]
  have hcross' : ∀ x : Point, ⟪∑ B ∈ D.blocksOf x, vec B, classSum D vec C₀⟫ = (D.r : ℝ) := by
    intro x
    rw [real_inner_comm]
    exact hcross x
  have hkv : D.kappa * ((D.v : ℝ) / (D.k : ℝ)) = 1 := by
    unfold DesignData.kappa
    have hk : (D.k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hk0)
    have hv : (D.v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hv0)
    field_simp [hk, hv]
  have hβ2 : D.beta ^ 2 * (D.k : ℝ) = 1 := by
    unfold DesignData.beta
    have hk : (0 : ℝ) < (D.k : ℝ) := by exact_mod_cast hk0
    rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hk), one_div, inv_mul_cancel₀ (ne_of_gt hk)]
  have hrl : (D.r : ℝ) = (D.k : ℝ) + (D.lam : ℝ) := by
    rw [← hL6iii]
    push_cast
    rfl
  have hlam := D.lam_eq_mul_kappa hD
  have hexp : ⟪psi D vec C₀ p, psi D vec C₀ q⟫ =
      D.alpha ^ 2 * ((D.v : ℝ) / (D.k : ℝ)) - 2 * D.alpha * D.beta * (D.r : ℝ) +
        D.beta ^ 2 * ⟪∑ B ∈ D.blocksOf p, vec B, ∑ B ∈ D.blocksOf q, vec B⟫ := by
    unfold psi
    rw [inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
    simp only [conj_trivial, inner_classSum_classSum D vec hD hR, hcross, hcross']
    ring
  rw [hexp]
  have hα : D.alpha = ((D.r : ℝ) - 1) * D.kappa * D.beta := rfl
  split_ifs with hpq
  · subst hpq
    rw [inner_blocksOf_blocksOf_self D vec hD hR, hα]
    have hstep : (((D.r : ℝ) - 1) * D.kappa * D.beta) ^ 2 * ((D.v : ℝ) / (D.k : ℝ)) =
        D.beta ^ 2 * ((D.r : ℝ) - 1) ^ 2 * D.kappa := by
      calc (((D.r : ℝ) - 1) * D.kappa * D.beta) ^ 2 * ((D.v : ℝ) / (D.k : ℝ))
          = D.beta ^ 2 * ((D.r : ℝ) - 1) ^ 2 * D.kappa * (D.kappa * ((D.v : ℝ) / (D.k : ℝ))) := by
              ring
        _ = D.beta ^ 2 * ((D.r : ℝ) - 1) ^ 2 * D.kappa := by rw [hkv, mul_one]
    rw [hstep]
    have hcomb :
        D.beta ^ 2 * ((D.r : ℝ) - 1) ^ 2 * D.kappa -
          2 * (((D.r : ℝ) - 1) * D.kappa * D.beta) * D.beta * (D.r : ℝ) +
          D.beta ^ 2 * ((D.r : ℝ) + (D.r : ℝ) * ((D.r : ℝ) - 1) * D.kappa) =
        D.beta ^ 2 * ((D.r : ℝ) - ((D.r : ℝ) - 1) * D.kappa) := by
      ring
    rw [hcomb, ← hlam, hrl]
    ring_nf
    linarith [hβ2]
  · rw [inner_blocksOf_blocksOf_ne D vec hD hR hpq, hα]
    have hstep : (((D.r : ℝ) - 1) * D.kappa * D.beta) ^ 2 * ((D.v : ℝ) / (D.k : ℝ)) =
        D.beta ^ 2 * ((D.r : ℝ) - 1) ^ 2 * D.kappa := by
      calc (((D.r : ℝ) - 1) * D.kappa * D.beta) ^ 2 * ((D.v : ℝ) / (D.k : ℝ))
          = D.beta ^ 2 * ((D.r : ℝ) - 1) ^ 2 * D.kappa * (D.kappa * ((D.v : ℝ) / (D.k : ℝ))) := by
              ring
        _ = D.beta ^ 2 * ((D.r : ℝ) - 1) ^ 2 * D.kappa := by rw [hkv, mul_one]
    rw [hstep, hlam]
    ring

end

end

end QatlibQuantumMeasurement.Papers.MeanKing05
