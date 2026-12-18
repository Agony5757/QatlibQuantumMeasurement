module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import QatlibQuantumMeasurement.Papers.EntSecant13.WGeneralTransport

@[expose] public section

/-!
# Bosonic W-type exceptional states (`EntSecant13`)

The Veronese cone is represented inside the ambient tensor coordinates by scalar multiples
of equal-factor powers. The bosonic W monomial is the coefficient of the first-order term in
`(e0 + ε e1)^L`. Its derivative formula gives a rank-two approximation. Evaluating the last
`k` tensor factors at `e0` projects the state to the three-qubit W vector and preserves
decomposable summands, excluding a rank-two decomposition for every `L = 3 + k` and `n ≥ 2`.
This proves the exceptional-state assertion; the cited exact symmetric rank `L` remains a
separate apolarity obligation.
-/

namespace QatlibQuantumMeasurement.Papers.EntSecant13

open scoped BigOperators Topology
open Filter

/-- Ambient tensor coordinates for a bosonic system. Secant decompositions are taken relative
to the symmetric powers below. -/
public abbrev BosonTensor (L n : ℕ) := GeneralTensor (fun _ : Fin L => n)

/-- A computational-basis vector in an arbitrary finite dimension. -/
public def basisVectorN {n : ℕ} (q : Fin n) : Fin n → ℂ :=
  fun z => if z = q then 1 else 0

/-- The equal-factor power generating the Veronese variety in ambient tensor coordinates. -/
public def bosonPower {L n : ℕ} (a : Fin n → ℂ) : BosonTensor L n :=
  fun x => ∏ i, a (x i)

/-- The affine Veronese cone, with scalar multiples displayed explicitly. -/
public def bosonCone (L n : ℕ) : Set (BosonTensor L n) :=
  {ψ | ∃ (c : ℂ) (a : Fin n → ℂ), ψ = c • bosonPower a}

/-- Invariance of an ambient tensor under simultaneous permutation of all party coordinates. -/
public def IsSymmetricTensor {L n : ℕ} (ψ : BosonTensor L n) : Prop :=
  ∀ (e : Equiv.Perm (Fin L)) (x : Fin L → Fin n), ψ (fun i => x (e i)) = ψ x

/-- Equal-factor powers are symmetric tensors. -/
public theorem bosonPower_symmetric {L n : ℕ} (a : Fin n → ℂ) :
    IsSymmetricTensor (bosonPower (L := L) a) := by
  intro e x
  simpa [bosonPower] using
    e.prod_comp Finset.univ (fun i => a (x i)) (by simp)

/-- The unnormalized bosonic W monomial, represented as the sum of all one-excitation
coordinates. -/
public def bosonW {k n : ℕ} (hn : 2 ≤ n) : BosonTensor (3 + k) n :=
  fun x => ∑ j : Fin (3 + k),
    (∏ i ∈ Finset.univ.erase j, basisVectorN (Fin.castLE hn 0) (x i)) *
      basisVectorN (Fin.castLE hn 1) (x j)

/-- Coordinate formula for the one-excitation sum as a sum of full product tensors. -/
public theorem bosonW_apply {k n : ℕ} (hn : 2 ≤ n) (x : Fin (3 + k) → Fin n) :
    bosonW hn x = ∑ j : Fin (3 + k), ∏ i : Fin (3 + k),
      if i = j then basisVectorN (Fin.castLE hn 1) (x i)
      else basisVectorN (Fin.castLE hn 0) (x i) := by
  apply Finset.sum_congr rfl
  intro j _hj
  calc
    _ = (∏ i ∈ Finset.univ.erase j,
        if i = j then basisVectorN (Fin.castLE hn 1) (x i)
        else basisVectorN (Fin.castLE hn 0) (x i)) *
        (if j = j then basisVectorN (Fin.castLE hn 1) (x j)
        else basisVectorN (Fin.castLE hn 0) (x j)) := by
      congr 1
      · apply Finset.prod_congr rfl
        intro i hi
        exact (ite_eq_right (Finset.mem_erase.mp hi).1).symm
      · simp
    _ = _ := Finset.prod_erase_mul Finset.univ (fun i : Fin (3 + k) =>
      if i = j then basisVectorN (Fin.castLE hn 1) (x i)
      else basisVectorN (Fin.castLE hn 0) (x i)) (Finset.mem_univ j)

/-- The one-excitation W sum is symmetric under every party permutation. -/
public theorem bosonW_symmetric {k n : ℕ} (hn : 2 ≤ n) :
    IsSymmetricTensor (bosonW (k := k) hn) := by
  intro e x
  simp only [bosonW_apply]
  rw [← Equiv.sum_comp e (fun j : Fin (3 + k) => ∏ i : Fin (3 + k),
    if i = j then basisVectorN (Fin.castLE hn 1) (x i)
    else basisVectorN (Fin.castLE hn 0) (x i))]
  apply Finset.sum_congr rfl
  intro j _hj
  apply Fintype.prod_equiv e
  intro i
  by_cases h : i = j
  · subst j
    simp
  · have he : e i ≠ e j := fun hij => h (e.injective hij)
    simp [h, he]

/-- Projection to three qubits by evaluating every remaining tensor factor at the ground-state
basis vector. -/
public def projectBoson {k n : ℕ} (hn : 2 ≤ n) : BosonTensor (3 + k) n →ₗ[ℂ] QubitTensor3 where
  toFun ψ i j l := ψ (Fin.append ![Fin.castLE hn i, Fin.castLE hn j, Fin.castLE hn l]
    (fun _ => Fin.castLE hn 0))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Projection of the Veronese cone into the three-qubit separable cone. -/
public theorem projectBoson_mem {k n : ℕ} (hn : 2 ≤ n)
    {ψ : BosonTensor (3 + k) n} (hψ : ψ ∈ bosonCone (3 + k) n) :
    projectBoson hn ψ ∈ separableCone := by
  rcases hψ with ⟨c, a, rfl⟩
  refine ⟨fun z => c * (∏ _r : Fin k, a (Fin.castLE hn 0)) * a (Fin.castLE hn z),
    fun z => a (Fin.castLE hn z), fun z => a (Fin.castLE hn z), ?_⟩
  funext i j l
  simp [projectBoson, bosonPower, product3, Fin.prod_univ_add, Fin.prod_univ_three]
  ring

/-- The bosonic W monomial projects exactly to the three-qubit W vector. -/
public theorem projectBoson_bosonW {k n : ℕ} (hn : 2 ≤ n) :
    projectBoson (k := k) hn (bosonW (k := k) hn) = wState := by
  have hne (x : Fin k) (j : Fin 3) : Fin.natAdd 3 x ≠ Fin.castAdd k j := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
    omega
  funext i j l
  fin_cases i <;> fin_cases j <;> fin_cases l <;>
    simp [projectBoson, bosonW_apply, basisVectorN, wState, basis3, product3, basisVector,
      Fin.sum_univ_add, Fin.sum_univ_three, Fin.prod_univ_add, Fin.prod_univ_three, hne]

/-- Every bosonic W monomial is nonzero. -/
public theorem bosonW_ne_zero {k n : ℕ} (hn : 2 ≤ n) : bosonW (k := k) hn ≠ 0 := by
  intro h
  have hp : projectBoson (k := k) hn (bosonW (k := k) hn) = 0 := by rw [h]; simp
  rw [projectBoson_bosonW] at hp
  exact wState_ne_zero hp

/-- No bosonic W monomial has a two-term Veronese decomposition. -/
public theorem bosonW_not_rankAtMost_two {k n : ℕ} (hn : 2 ≤ n) :
    ¬ RankAtMost (bosonCone (3 + k) n) 2 (bosonW hn) := by
  intro h
  have hp := rankAtMost_map (projectBoson hn) (fun _ h => projectBoson_mem hn h) h
  rw [projectBoson_bosonW] at hp
  exact wState_not_rankAtMost_two hp

/-- The Newton quotient of an equal-factor power along the W direction. -/
public noncomputable def bosonApprox {k n : ℕ} (hn : 2 ≤ n) (ε : ℂ) : BosonTensor (3 + k) n :=
  ε⁻¹ • (bosonPower (fun z => basisVectorN (Fin.castLE hn 0) z +
    ε * basisVectorN (Fin.castLE hn 1) z) - bosonPower (basisVectorN (Fin.castLE hn 0)))

/-- Every Newton quotient is a difference of two scaled Veronese generators. -/
public theorem bosonApprox_rankAtMost_two {k n : ℕ} (hn : 2 ≤ n) (ε : ℂ) :
    RankAtMost (bosonCone (3 + k) n) 2 (bosonApprox hn ε) := by
  let a : Fin n → ℂ := fun z => basisVectorN (Fin.castLE hn 0) z +
    ε * basisVectorN (Fin.castLE hn 1) z
  let b : Fin n → ℂ := basisVectorN (Fin.castLE hn 0)
  refine ⟨![ε⁻¹ • bosonPower a, -ε⁻¹ • bosonPower b], ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨ε⁻¹, a, rfl⟩
    · exact ⟨-ε⁻¹, b, rfl⟩
  · simp [bosonApprox, a, b, sub_eq_add_neg]

/-- Equal-factor powers have the bosonic W monomial as their derivative in the W direction. -/
public theorem hasDerivAt_bosonPower {k n : ℕ} (hn : 2 ≤ n) :
    HasDerivAt (fun ε : ℂ => bosonPower (L := 3 + k) (fun z =>
      basisVectorN (Fin.castLE hn 0) z + ε * basisVectorN (Fin.castLE hn 1) z))
      (bosonW hn) 0 := by
  rw [hasDerivAt_pi]
  intro x
  have h := HasDerivAt.fun_finsetProd (u := Finset.univ)
    (f := fun i ε => basisVectorN (Fin.castLE hn 0) (x i) +
      ε * basisVectorN (Fin.castLE hn 1) (x i))
    (f' := fun i => basisVectorN (Fin.castLE hn 1) (x i)) (x := 0) (by
      intro i _hi
      rw [show (fun ε : ℂ => basisVectorN (Fin.castLE hn 0) (x i) +
        ε * basisVectorN (Fin.castLE hn 1) (x i)) =
        (fun _ : ℂ => basisVectorN (Fin.castLE hn 0) (x i)) +
          (fun ε => ε * basisVectorN (Fin.castLE hn 1) (x i)) by
            funext ε
            rfl]
      simpa only [id_eq, one_mul, zero_add] using
        (hasDerivAt_const (0 : ℂ) (basisVectorN (Fin.castLE hn 0) (x i))).add
          ((hasDerivAt_id (0 : ℂ)).mul_const (basisVectorN (Fin.castLE hn 1) (x i))))
  simpa [bosonPower, bosonW] using h

/-- The Newton quotients converge to the bosonic W monomial punctured at zero. -/
public theorem tendsto_bosonApprox {k n : ℕ} (hn : 2 ≤ n) :
    Tendsto (bosonApprox (k := k) hn) (𝓝[≠] 0) (𝓝 (bosonW hn)) := by
  unfold bosonApprox
  simpa only [zero_mul, add_zero, zero_add] using
    (hasDerivAt_bosonPower (k := k) hn).tendsto_slope_zero

/-- Every bosonic W monomial has topological border rank at most two. -/
public theorem bosonW_borderRankAtMost_two {k n : ℕ} (hn : 2 ≤ n) :
    BorderRankAtMost (bosonCone (3 + k) n) 2 (bosonW hn) := by
  let s : ℕ → BosonTensor (3 + k) n :=
    fun m => bosonApprox hn (((m + 1 : ℕ) : ℂ)⁻¹)
  have hzero : Tendsto (fun m : ℕ => (((m + 1 : ℕ) : ℂ)⁻¹)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ)).comp (tendsto_add_atTop_nat 1)
  have hparam : Tendsto (fun m : ℕ => (((m + 1 : ℕ) : ℂ)⁻¹)) atTop (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hzero, Eventually.of_forall fun m => ?_⟩
    exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m) : ((m + 1 : ℕ) : ℂ) ≠ 0)
  apply borderRankAtMost_of_tendsto (s := s) (ψ := bosonW hn)
    (X := bosonCone (3 + k) n) (fun m => bosonApprox_rankAtMost_two hn _)
  exact (tendsto_bosonApprox hn).comp hparam

/-- Every bosonic W monomial with at least three parties and single-particle dimension at
least two is exceptional at border rank two. -/
public theorem bosonW_exceptionalAt_two {k n : ℕ} (hn : 2 ≤ n) :
    ExceptionalAt (bosonCone (3 + k) n) 2 (bosonW hn) :=
  ⟨bosonW_borderRankAtMost_two hn, bosonW_not_rankAtMost_two hn⟩

end QatlibQuantumMeasurement.Papers.EntSecant13
