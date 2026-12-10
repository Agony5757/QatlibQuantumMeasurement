module

public import QatlibQuantumMeasurement.Papers.MpoTomog24.OpenChainNorm

/-! Collapse the endpoint sums into the first and last tensors, leaving
all internal bond dimensions fixed. -/

public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.MpoTomog24

/-- Replace the left endpoint by a bond of dimension one. -/
@[expose] def leftUnitProfile {n : ℕ} (r : Fin (n+2) → ℕ) : Fin (n+2) → ℕ :=
  Fin.cons 1 (fun i => r i.succ)

private noncomputable def leftUnitFactors {n d : ℕ} {r : Fin (n+2) → ℕ}
    (T : MpoFactors (n+1) d r) : MpoFactors (n+1) d (leftUnitProfile r) :=
  Fin.cons (fun a b _ v => ∑ u : Fin (r 0), T 0 a b u v) (fun i => T i.succ)

private theorem leftUnit_open {n d : ℕ} {r : Fin (n+2) → ℕ}
    (T : MpoFactors (n+1) d r) (a : Fin (n+1) → Fin d × Fin d)
    (u : Fin 1) (v : Fin (r (Fin.last (n+1)))) :
    mpoOpenMatrix (n+1) d (leftUnitProfile r) (leftUnitFactors T) (a,u) v =
      ∑ j : Fin (r 0), mpoOpenMatrix (n+1) d r T (a,j) v := by
  let y (k : Fin (r (0 : Fin (n+1)).succ)) : ℂ :=
    mpoOpenMatrix n d (fun i => r i.succ) (fun i => T i.succ) ((fun i => a i.succ),k) v
  change (∑ k, (∑ j : Fin (r 0), T 0 (a 0).1 (a 0).2 j k) * y k) =
    ∑ j : Fin (r 0), ∑ k, T 0 (a 0).1 (a 0).2 j k * y k
  simp_rw [Finset.sum_mul]
  exact Finset.sum_comm

/-- A left boundary can be collapsed to dimension one without changing the
contracted matrix or any other bond. -/
theorem exists_mpo_left_unit {n d : ℕ} {r : Fin (n+2) → ℕ}
    (T : MpoFactors (n+1) d r) :
    ∃ S : MpoFactors (n+1) d (leftUnitProfile r), mpoMatrix S = mpoMatrix T := by
  refine ⟨leftUnitFactors T, ?_⟩
  ext a b
  rw [mpoMatrix_eq_sum_open, mpoMatrix_eq_sum_open]
  change (∑ u : Fin 1, ∑ v : Fin (r (Fin.last (n+1))),
      mpoOpenMatrix (n+1) d (leftUnitProfile r) (leftUnitFactors T) ((fun i => (a i,b i)),u) v) =
        ∑ j : Fin (r 0), ∑ v : Fin (r (Fin.last (n+1))),
          mpoOpenMatrix (n+1) d r T ((fun i => (a i,b i)),j) v
  simp_rw [leftUnit_open]
  rw [Fintype.sum_unique]
  exact Finset.sum_comm

/-- Replace the right endpoint by a bond of dimension one. -/
@[expose] def rightUnitProfile : (n : ℕ) → (Fin (n+1) → ℕ) → Fin (n+1) → ℕ
  | 0, _ => fun _ => 1
  | n+1, r => Fin.cons (r 0) (rightUnitProfile n (fun i => r i.succ))

/-- The right endpoint of the collapsed profile has dimension one. -/
theorem rightUnitProfile_last (n : ℕ) (r : Fin (n+1) → ℕ) :
    rightUnitProfile n r (Fin.last n) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change rightUnitProfile n (fun i => r i.succ) (Fin.last n) = 1
      exact ih _

/-- Right boundary collapse preserves every other bond dimension. -/
theorem rightUnitProfile_of_ne_last {n : ℕ} (r : Fin (n+1) → ℕ) (i : Fin (n+1))
    (hi : i ≠ Fin.last n) : rightUnitProfile n r i = r i := by
  induction n with
  | zero => exact (hi (Fin.ext (by omega))).elim
  | succ n ih =>
      revert hi
      refine Fin.cases ?_ (fun j => ?_) i
      · intro _
        rfl
      · intro hj
        change rightUnitProfile n (fun k => r k.succ) j = r j.succ
        apply ih
        intro h
        exact hj (congrArg Fin.succ h)

private noncomputable def rightUnitFactors : (n d : ℕ) → (r : Fin (n+1) → ℕ) →
    MpoFactors n d r → MpoFactors n d (rightUnitProfile n r)
  | 0, _, _, _ => fun i => i.elim0
  | 1, _, r, T => Fin.cons (fun a b u _ => ∑ v : Fin (r (Fin.last 1)), T 0 a b u v) (fun i => i.elim0)
  | n+2, d, r, T =>
      Fin.cons (T 0) (rightUnitFactors (n+1) d (fun i => r i.succ) (fun i => T i.succ))

set_option maxHeartbeats 800000 in
private theorem rightUnit_open {n d : ℕ} (r : Fin (n+2) → ℕ)
    (T : MpoFactors (n+1) d r) (a : Fin (n+1) → Fin d × Fin d)
    (u : Fin (r 0)) (v : Fin (rightUnitProfile (n+1) r (Fin.last (n+1)))) :
    mpoOpenMatrix (n+1) d (rightUnitProfile (n+1) r) (rightUnitFactors (n+1) d r T) (a,u) v =
      ∑ j : Fin (r (Fin.last (n+1))), mpoOpenMatrix (n+1) d r T (a,u) j := by
  induction n with
  | zero =>
      let v' : Fin 1 := v
      change (∑ k : Fin 1, (∑ j : Fin (r (Fin.last 1)), T 0 (a 0).1 (a 0).2 u j) *
        (if k = v' then (1 : ℂ) else 0)) =
          ∑ j : Fin (r (Fin.last 1)), ∑ k : Fin (r (Fin.last 1)),
            T 0 (a 0).1 (a 0).2 u k * (if k = j then (1 : ℂ) else 0)
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  | succ n ih =>
      let s : Fin (n+2) → ℕ := fun i => r i.succ
      let S : MpoFactors (n+1) d s := fun i => T i.succ
      let b (i : Fin (n+1)) := a i.succ
      let y (k : Fin (s 0)) (j : Fin (s (Fin.last (n+1)))) :=
        mpoOpenMatrix (n+1) d s S (b,k) j
      change (∑ k : Fin (s 0), T 0 (a 0).1 (a 0).2 u k *
        mpoOpenMatrix (n+1) d (rightUnitProfile (n+1) s) (rightUnitFactors (n+1) d s S)
          (b,k) v) = ∑ j : Fin (s (Fin.last (n+1))), ∑ k : Fin (s 0), T 0 (a 0).1 (a 0).2 u k * y k j
      have he (k : Fin (s 0)) :
          mpoOpenMatrix (n+1) d (rightUnitProfile (n+1) s) (rightUnitFactors (n+1) d s S) (b,k) v =
            ∑ j : Fin (s (Fin.last (n+1))), y k j := ih s S b k v
      simp_rw [he, Finset.mul_sum]
      exact Finset.sum_comm

/-- The right boundary sum can be absorbed into the last site exactly. -/
theorem exists_mpo_right_unit {n d : ℕ} {r : Fin (n+2) → ℕ}
    (T : MpoFactors (n+1) d r) :
    ∃ S : MpoFactors (n+1) d (rightUnitProfile (n+1) r), mpoMatrix S = mpoMatrix T := by
  refine ⟨rightUnitFactors (n+1) d r T, ?_⟩
  ext a b
  rw [mpoMatrix_eq_sum_open, mpoMatrix_eq_sum_open]
  change (∑ u : Fin (r 0), ∑ v : Fin (rightUnitProfile (n+1) r (Fin.last (n+1))),
      mpoOpenMatrix (n+1) d (rightUnitProfile (n+1) r) (rightUnitFactors (n+1) d r T)
        ((fun i => (a i,b i)),u) v) =
          ∑ u : Fin (r 0), ∑ v : Fin (r (Fin.last (n+1))),
            mpoOpenMatrix (n+1) d r T ((fun i => (a i,b i)),u) v
  simp_rw [rightUnit_open]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, rightUnitProfile_last, one_nsmul]

end QatlibQuantumMeasurement.Papers.MpoTomog24
