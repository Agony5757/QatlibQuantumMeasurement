module

public import QatlibQuantumMeasurement.Papers.WeakMeasQST12.PureStateTable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.CavityWeak17

open QatlibQuantumMeasurement.Papers.WeakMeasQST12
open Matrix
open scoped Matrix

/-- The numerator ket of Eq. (6), in the finite Fock basis with levels
0 through n. There is no contribution from above the cutoff. -/
def postselectionKet {n : ℕ} (α β c : Fin (n + 1) → ℂ) (k : Fin (n + 1)) : ℂ :=
  α k * c k - if hk : k.val + 1 < n + 1 then
    β ⟨k.val + 1, hk⟩ * c ⟨k.val + 1, hk⟩ else 0

/-- Each retained interior coefficient gets the two amplitudes from Eq. (6),
with the minus sign for the selected ground-qubit outcome. -/
theorem postselection_interior {n : ℕ} (α β c : Fin (n + 1) → ℂ) (k : Fin n) :
    postselectionKet α β c k.castSucc = α k.castSucc * c k.castSucc - β k.succ * c k.succ := by
  simp [postselectionKet, Nat.succ_lt_succ k.isLt, Fin.succ]

/-- The top Fock coefficient has no higher input term at this cutoff. -/
theorem postselection_last {n : ℕ} (α β c : Fin (n + 1) → ℂ) :
    postselectionKet α β c (Fin.last n) = α (Fin.last n) * c (Fin.last n) := by
  simp [postselectionKet]

/-- The physical overlap in the denominator of Eq. (3) before rescaling
the postselected ket. It is common to all the photon-number projectors. -/
def cavityOverlap {n : ℕ} (α β c : Fin (n + 1) → ℂ) : ℂ :=
  star (postselectionKet α β c) ⬝ᵥ c

/-- The source weak-value row uses the actual number projectors, the ket
projectors of the identity matrix columns in the Fock basis. -/
noncomputable def cavityWeakValue {n : ℕ} (α β c : Fin (n + 1) → ℂ) (k : Fin (n + 1)) : ℂ :=
  pureWeakRow 1 c (postselectionKet α β c) k

private theorem fockRow_eval {n : ℕ} (c b : Fin (n + 1) → ℂ) (k : Fin (n + 1))
    (hOverlap : star b ⬝ᵥ c ≠ 0) :
    pureWeakRow 1 c b k = star (b k) * c k / (star b ⬝ᵥ c) := by
  rw [pureWeakRow, pure_projector_weak_value _ _ _ hOverlap]
  have hcol : (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ).col k = Pi.single k 1 := by
    funext i
    by_cases hi : i = k
    · subst i
      simp [Matrix.col_apply]
    · simp [Matrix.col_apply, hi]
  rw [hcol, dotProduct_single_one]
  have hs : star (Pi.single k 1 : Fin (n + 1) → ℂ) = Pi.single k 1 := by
    funext i
    by_cases hi : i = k <;> simp [Pi.star_apply, hi]
  rw [hs, single_one_dotProduct]
  rfl

/-- The full weak value has the source numerator and the same complex
overlap for every retained photon-number projector. -/
theorem cavityWeakValue_eval {n : ℕ} (α β c : Fin (n + 1) → ℂ) (k : Fin (n + 1))
    (hOverlap : cavityOverlap α β c ≠ 0) :
    cavityWeakValue α β c k =
      star (postselectionKet α β c k) * c k / cavityOverlap α β c := by
  exact fockRow_eval _ _ _ hOverlap

/-- Any nonzero common rescaling of the postselected ket leaves Eq. (3)
unchanged. This includes division by the normalization in Eq. (6). -/
theorem cavityWeakValue_postscale {n : ℕ} (α β c : Fin (n + 1) → ℂ) (k : Fin (n + 1))
    (s : ℂ) (hs : s ≠ 0) (hOverlap : cavityOverlap α β c ≠ 0) :
    pureWeakRow 1 c (s • postselectionKet α β c) k = cavityWeakValue α β c k := by
  have hScale : star (s • postselectionKet α β c) = star s • star (postselectionKet α β c) := by
    funext i
    simp [Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul']
  have hCommon : star (s • postselectionKet α β c) ⬝ᵥ c = star s * cavityOverlap α β c := by
    rw [hScale, smul_dotProduct, smul_eq_mul, cavityOverlap]
  have hs' : star s ≠ 0 := star_ne_zero.mpr hs
  rw [fockRow_eval _ _ _ (hCommon.trans_ne (mul_ne_zero hs' hOverlap)), cavityWeakValue_eval _ _ _ _ hOverlap,
    hCommon, Pi.smul_apply, smul_eq_mul, star_mul']
  field_simp

/-- The adjacent-coefficient expression (7), with the common normalization
made explicit. The ratio uses a nonzero current input amplitude. -/
theorem cavityWeakValue_adjacent {n : ℕ} (α β c : Fin (n + 1) → ℂ) (k : Fin n)
    (hOverlap : cavityOverlap α β c ≠ 0) (hc : c k.castSucc ≠ 0) :
    cavityWeakValue α β c k.castSucc =
      (Complex.normSq (c k.castSucc) : ℂ) *
        star (α k.castSucc - (c k.succ / c k.castSucc) * β k.succ) / cavityOverlap α β c := by
  have hFactor : postselectionKet α β c k.castSucc =
      c k.castSucc * (α k.castSucc - c k.succ / c k.castSucc * β k.succ) := by
    rw [postselection_interior]
    field_simp
  rw [cavityWeakValue_eval _ _ _ _ hOverlap, hFactor, star_mul', ← Complex.mul_conj]
  simp only [starRingEnd_apply]
  ring

end QatlibQuantumMeasurement.Papers.CavityWeak17
