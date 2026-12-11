module

import QatlibQuantumMeasurement.Papers.BrussOpt98.CloningLimit
import QatlibQuantumMeasurement.Papers.CollectQST25.Realignment
import QatlibQuantumMeasurement.Papers.MeanKing05.AffineDesign
import QatlibQuantumMeasurement.Papers.PurifyRate26.PurityDefect
import QatlibQuantumMeasurement.Papers.RehacekInv01.MUBInvariance
import QatlibQuantumMeasurement.Papers.RehacekMin04.TetrahedralPOVM
import QatlibQuantumMeasurement.Papers.SeqFourier13.DiscreteFourier
import QatlibQuantumMeasurement.Papers.TransportQST25.Inversion

/-!
# Ordinary downstream consumer for C01 Wave 1 (8 papers)

Instantiates concrete examples for each of the eight Wave 1 formalizations:
`BrussOpt98`, `CollectQST25`, `MeanKing05`, `PurifyRate26`, `RehacekInv01`,
`RehacekMin04`, `SeqFourier13`, and `TransportQST25`.
-/

open QatlibQuantumMeasurement.Papers

namespace Wave01C01Consumer

open scoped RealInnerProductSpace ComplexOrder

-- 1. BrussOpt98: concrete N = 2, M = 4, d = 3
example : BrussOpt98.cloningFidelity 2 4 3 = (4 * (2 + 1) + 2 * (3 - 1)) / (4 * (2 + 3)) :=
  BrussOpt98.cloningFidelity_eq_paper 2 4 3 (by norm_num) (by norm_num)

example : BrussOpt98.estimationFidelity 2 3 ≤ BrussOpt98.cloningFidelity 2 4 3 :=
  BrussOpt98.estimationFidelity_le_cloningFidelity 2 4 3 (by norm_num) (by norm_num) (by norm_num)

example : BrussOpt98.fidelityFromShrinking 3 (BrussOpt98.shrinkingFactor 2 3) =
    BrussOpt98.estimationFidelity 2 3 :=
  BrussOpt98.fidelityFromShrinking_shrinkingFactor 2 3 (by norm_num) (by norm_num)

example : Filter.Tendsto (fun M : ℝ => BrussOpt98.cloningFidelity 2 M 3) Filter.atTop
    (nhds (BrussOpt98.estimationFidelity 2 3)) :=
  BrussOpt98.estimationFidelity_eq_limit_cloningFidelity 2 3 (by norm_num)

-- 2. CollectQST25: concrete bipartite 2x2 matrix realignment isometry
example (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (ρ₁ ρ₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    CollectQST25.frobNorm (M - CollectQST25.kron ρ₁ ρ₂) =
      CollectQST25.frobNorm (CollectQST25.realign M -
        CollectQST25.outer (CollectQST25.vec ρ₁) (CollectQST25.vec ρ₂)) :=
  CollectQST25.frobNorm_sub_kron M ρ₁ ρ₂

example (ρ₁ ρ₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    CollectQST25.realign (CollectQST25.kron ρ₁ ρ₂) =
      CollectQST25.outer (CollectQST25.vec ρ₁) (CollectQST25.vec ρ₂) :=
  CollectQST25.realign_kron ρ₁ ρ₂

-- 3. MeanKing05: concrete AG(2, 2) affine (4, 6, 3, 2, 1) design & realization in ℝ⁴
private def ag22Mem (p : Fin 4) (b : Fin 6) : Bool :=
  match b.1 with
  | 0 => p.1 == 0 || p.1 == 1
  | 1 => p.1 == 2 || p.1 == 3
  | 2 => p.1 == 0 || p.1 == 2
  | 3 => p.1 == 1 || p.1 == 3
  | 4 => p.1 == 0 || p.1 == 3
  | _ => p.1 == 1 || p.1 == 2

private def ag22Par (b c : Fin 6) : Bool :=
  b.1 / 2 == c.1 / 2

private def ag22Design : MeanKing05.DesignData (Fin 4) (Fin 6) where
  v := 4
  b := 6
  r := 3
  k := 2
  lam := 1
  mem p b := ag22Mem p b = true
  decMem p b := inferInstanceAs (Decidable (ag22Mem p b = true))
  par b c := ag22Par b c = true
  decPar b c := inferInstanceAs (Decidable (ag22Par b c = true))

private theorem ag22Design_valid : ag22Design.IsAffineResolvable := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, ?_, by decide, by decide⟩
  intro p b₀
  fin_cases p <;> fin_cases b₀
  all_goals
    first
    | exact ⟨0, by decide, fun b h => by fin_cases b <;> simp_all [ag22Design, ag22Par, ag22Mem]⟩
    | exact ⟨1, by decide, fun b h => by fin_cases b <;> simp_all [ag22Design, ag22Par, ag22Mem]⟩
    | exact ⟨2, by decide, fun b h => by fin_cases b <;> simp_all [ag22Design, ag22Par, ag22Mem]⟩
    | exact ⟨3, by decide, fun b h => by fin_cases b <;> simp_all [ag22Design, ag22Par, ag22Mem]⟩
    | exact ⟨4, by decide, fun b h => by fin_cases b <;> simp_all [ag22Design, ag22Par, ag22Mem]⟩
    | exact ⟨5, by decide, fun b h => by fin_cases b <;> simp_all [ag22Design, ag22Par, ag22Mem]⟩

private noncomputable def ag22Vec (b : Fin 6) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 fun p : Fin 4 => if ag22Mem p b then (Real.sqrt 2)⁻¹ else 0

private def ag22OverlapCount (b c : Fin 6) : ℕ :=
  (Finset.univ.filter fun p : Fin 4 => ag22Mem p b = true ∧ ag22Mem p c = true).card

private theorem ag22_inner_eq_count (b c : Fin 6) :
    ⟪ag22Vec b, ag22Vec c⟫ = (ag22OverlapCount b c : ℝ) * (1 / 2 : ℝ) := by
  have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial, ag22Vec, WithLp.ofLp_toLp]
  have hterm : ∀ p : Fin 4,
      (if ag22Mem p c = true then (Real.sqrt 2)⁻¹ else 0) *
      (if ag22Mem p b = true then (Real.sqrt 2)⁻¹ else 0) =
      if (ag22Mem p b = true ∧ ag22Mem p c = true) then (1 / 2 : ℝ) else 0 := by
    intro p
    by_cases hb : ag22Mem p b = true <;> by_cases hc : ag22Mem p c = true <;> simp [hb, hc, h2]
  rw [Finset.sum_congr rfl (fun p _ => hterm p), Finset.sum_ite, Finset.sum_const,
    Finset.sum_const_zero, add_zero, nsmul_eq_mul]
  rfl

private theorem ag22_count_self : ∀ b : Fin 6, ag22OverlapCount b b = 2 := by decide

private theorem ag22_count_par_ne :
    ∀ b c : Fin 6, ag22Par b c = true → b ≠ c → ag22OverlapCount b c = 0 := by decide

private theorem ag22_count_not_par :
    ∀ b c : Fin 6, ¬ (ag22Par b c = true) → ag22OverlapCount b c = 1 := by decide

private theorem ag22Realization_valid : ag22Design.IsRealization ag22Vec := by
  refine ⟨?_, ?_, ?_⟩
  · intro b
    rw [ag22_inner_eq_count, ag22_count_self b]
    norm_num
  · intro b c hpar hne
    rw [ag22_inner_eq_count, ag22_count_par_ne b c hpar hne]
    norm_num
  · intro b c hnp
    rw [ag22_inner_eq_count, ag22_count_not_par b c hnp]
    unfold MeanKing05.DesignData.kappa ag22Design
    norm_num

example (p q : Fin 4) :
    ⟪MeanKing05.psi ag22Design ag22Vec 0 p, MeanKing05.psi ag22Design ag22Vec 0 q⟫ =
      if p = q then 1 else 0 :=
  MeanKing05.inner_psi_psi ag22Design ag22Vec ag22Design_valid ag22Realization_valid 0 p q

example (b : Fin 6) (p : Fin 4) :
    ⟪MeanKing05.psi ag22Design ag22Vec 0 p, ag22Vec b⟫ ≠ 0 ↔ ag22Design.mem p b :=
  MeanKing05.inner_psi_vec_ne_zero_iff ag22Design ag22Vec ag22Design_valid ag22Realization_valid 0 b p

-- 4. PurifyRate26: concrete qubit diagonal state + projective Z-basis Kraus measurement
private noncomputable def diagState : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![(3 / 4 : ℂ), (1 / 4 : ℂ)]

private noncomputable def krausZ : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ
  | ⟨0, _⟩ => Matrix.diagonal ![(1 : ℂ), 0]
  | ⟨1, _⟩ => Matrix.diagonal ![0, (1 : ℂ)]

example :
    ∑ i : Fin 2, (PurifyRate26.outcomeProb (krausZ i) diagState).re *
      PurifyRate26.purityDefect (PurifyRate26.postState (krausZ i) diagState) ≤
    PurifyRate26.purityDefect diagState := by
  refine PurifyRate26.expected_purityDefect_le krausZ diagState ?_ ?_ ?_ ?_
  · apply Matrix.PosSemidef.diagonal
    intro i
    fin_cases i <;> norm_num [Complex.le_def]
  · simp [diagState, Matrix.trace_diagonal, Fin.sum_univ_two]
    norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two, krausZ]
  · intro i
    fin_cases i <;>
      simp [krausZ, diagState, PurifyRate26.outcomeProb, Matrix.trace, Fin.sum_univ_two]

-- 5. RehacekInv01: concrete d = 2 qubit MUB quorum (X, Y, Z eigenprojectors on ℝ⁴)
private noncomputable def blochHS : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y => 2 * (x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3))
    (fun x₁ x₂ y => by simp only [Pi.add_apply]; ring)
    (fun c x y => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun x y₁ y₂ => by simp only [Pi.add_apply]; ring)
    (fun c x y => by simp only [Pi.smul_apply, smul_eq_mul]; ring)

private noncomputable def qubitMUBSign (j : Fin 2) : ℝ := if j = 0 then 1 / 2 else -(1 / 2)

private noncomputable def qubitMUBProj (a : Fin 3) (j : Fin 2) : Fin 4 → ℝ :=
  fun i =>
    if i = 0 then 1 / 2
    else if i.1 = a.1 + 1 then qubitMUBSign j
    else 0

private noncomputable def qubitMUB (rx ry rz : ℝ) : RehacekInv01.MUBData (Fin 4 → ℝ) where
  d := 2
  hs := blochHS
  one := ![1, 0, 0, 0]
  rho := ![1 / 2, rx / 2, ry / 2, rz / 2]
  proj := qubitMUBProj

private theorem qubitMUB_valid (rx ry rz : ℝ) : (qubitMUB rx ry rz).IsValid := by
  dsimp only [RehacekInv01.MUBData.IsValid, qubitMUB]
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y; simp [blochHS]; ring
  · simp [blochHS]
  · intro a j; simp [blochHS, qubitMUBProj]
  · intro a b j k
    have hsq : ∀ s : Fin 2, qubitMUBSign s * qubitMUBSign s = 1 / 4 := by
      intro s; fin_cases s <;> simp [qubitMUBSign] <;> norm_num
    have hne : ∀ s t : Fin 2, s ≠ t → qubitMUBSign s * qubitMUBSign t = -(1 / 4) := by
      intro s t hst; fin_cases s <;> fin_cases t <;> simp_all [qubitMUBSign]
    by_cases hab : a = b
    · subst hab
      by_cases hjk : j = k
      · subst hjk
        fin_cases a <;> simp [blochHS, qubitMUBProj, hsq j] <;> norm_num
      · fin_cases a <;> simp [blochHS, qubitMUBProj, hne j k hjk, hjk] <;> norm_num
    · fin_cases a <;> fin_cases b <;> simp_all [blochHS, qubitMUBProj]
  · ext i
    fin_cases i <;>
      simp [Fin.sum_univ_three, Fin.sum_univ_two, qubitMUBProj, qubitMUBSign]
    norm_num
  · ext i
    fin_cases i <;>
      simp [Fin.sum_univ_three, Fin.sum_univ_two, blochHS, qubitMUBProj, qubitMUBSign] <;>
      ring

example (rx ry rz : ℝ) :
    (∑ a, ∑ j, ((qubitMUB rx ry rz).prob a j - (2 : ℝ)⁻¹) ^ 2) =
      (qubitMUB rx ry rz).hs (qubitMUB rx ry rz).rho (qubitMUB rx ry rz).rho - (2 : ℝ)⁻¹ :=
  RehacekInv01.invariant_information (qubitMUB rx ry rz) (qubitMUB_valid rx ry rz)

-- 6. RehacekMin04: concrete tetrahedral POVM + state reconstruction for s = (1/2, 0, -1/2)
example : ∑ j : Fin 4, RehacekMin04.tetraPOVM j = 1 :=
  RehacekMin04.tetraPOVM_complete

example (j : Fin 4) : (RehacekMin04.tetraPOVM j).PosSemidef :=
  RehacekMin04.tetraPOVM_posSemidef j

example :
    ∑ j : Fin 4, (RehacekMin04.bornProb (1 / 2, 0, -(1 / 2)) j : ℂ) • RehacekMin04.dualOp j =
      RehacekMin04.rho (1 / 2, 0, -(1 / 2)) :=
  RehacekMin04.state_reconstruction (1 / 2, 0, -(1 / 2))

-- 7. SeqFourier13: concrete d = 3 DFT unitarity, Moyal inversion, alias involution, 2x2 inversion
example :
    (SeqFourier13.fourierMatrix 3).conjTranspose * SeqFourier13.fourierMatrix 3 = 1 :=
  SeqFourier13.fourierMatrix_conjTranspose_mul (by decide)

example (f : Fin 3 → ℂ) (k : Fin 3) :
    SeqFourier13.invMoyalTransform (SeqFourier13.moyalTransform f) k = f k :=
  SeqFourier13.invMoyalTransform_moyalTransform (by decide) f k

example : SeqFourier13.aliasPartner 3 (SeqFourier13.aliasPartner 3 1) = 1 :=
  SeqFourier13.aliasPartner_involutive (by norm_num) (by norm_num)

example {x y Z₁ Z₂ : ℂ}
    (h1 : Z₁ = 2 * (3 * x + 1 * y))
    (h2 : Z₂ = 5 * (1 * x + 2 * y)) :
    x = (2 * (Z₁ / 2) - 1 * (Z₂ / 5)) / (3 * 2 - 1 * 1) ∧
    y = (-1 * (Z₁ / 2) + 3 * (Z₂ / 5)) / (3 * 2 - 1 * 1) :=
  SeqFourier13.invert_characteristic_pair (by norm_num) (by norm_num) (by norm_num) h1 h2

-- 8. TransportQST25: concrete two-qubit transport rates γL+=2, γL-=1, γR+=3, γR-=1
example {r00 r01 r10 r11 IL IR S : ℝ}
    (hIL : TransportQST25.currentL 2 1 r10 r11 = IL)
    (hIR : TransportQST25.currentR 3 1 r01 r11 = IR)
    (hS : TransportQST25.crossCorr 2 1 3 1 r10 r01 r11 = S)
    (htr : r00 + r01 + r10 + r11 = 1) :
    r11 = TransportQST25.r11Rec 2 1 3 1 IL IR S ∧
    r01 = TransportQST25.r01Rec 2 1 3 1 IL IR S ∧
    r10 = TransportQST25.r10Rec 2 1 3 1 IL IR S ∧
    r00 = TransportQST25.r00Rec 2 1 3 1 IL IR S :=
  TransportQST25.populations_reconstruction (by norm_num) (by norm_num) hIL hIR hS htr

example : -4 * 3 * TransportQST25.imAlpha 3 7 = 7 :=
  TransportQST25.imAlpha_spec (by norm_num)

end Wave01C01Consumer
