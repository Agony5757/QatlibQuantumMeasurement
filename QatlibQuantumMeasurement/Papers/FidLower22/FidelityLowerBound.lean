module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.FidLower22

/-- Infidelity `ε = 1 - F` for a squared fidelity `F`. -/
public def Infidelity (F : ℝ) : ℝ := 1 - F

/-- Copy-complexity lower bound `n ≥ c·r·d/ε`, written without division as
`c·r·d ≤ n·ε`. -/
public def CopyLowerBound (c n r d eps : ℝ) : Prop :=
  c * r * d ≤ n * eps

/-- Pure-state copy-complexity lower bound `n ≥ c·d/ε`, written without
division as `c·d ≤ n·ε`. -/
public def PureCopyLowerBound (c n d eps : ℝ) : Prop :=
  c * d ≤ n * eps

/-- Trace-distance copy-complexity lower bound `n ≥ c·r·d/δ ^ 2`, written
without division as `c·r·d ≤ n·δ ^ 2`. -/
public def TraceDistanceLowerBound (c n r d delta : ℝ) : Prop :=
  c * r * d ≤ n * delta ^ 2

/-- The `Ω(rd/ε)` sample rate of the main theorem. -/
public noncomputable def mixedRate (r d eps : ℝ) : ℝ := r * d / eps

/-- The pure-state `Ω(d/ε)` sample rate of Bruß–Macchiavello. -/
public noncomputable def pureRate (d eps : ℝ) : ℝ := d / eps

/-- The `O(r ^ 2/ε)` overhead spent in the reduction of §2. -/
public noncomputable def reductionOverhead (r eps : ℝ) : ℝ := r ^ 2 / eps

/-- The packing logarithm `D·log(1/ε)` appearing in net-cardinality bounds. -/
public noncomputable def packingLogRate (D eps : ℝ) : ℝ := D * Real.log (1 / eps)

/-- Fano's inequality arithmetic `log M - 1 ≤ n·I`. -/
public noncomputable def fanoBound (M : ℕ) (n I : ℝ) : Prop :=
  Real.log M - 1 ≤ n * I

/-- Squared Bures distance `2(1 - √F)`. -/
public noncomputable def buresDistanceSq (F : ℝ) : ℝ := 2 * (1 - Real.sqrt F)

/-- Fuchs–van de Graaff inequalities (Background, p. 1): from
`F(ρ, σ) ≥ 1 - ε` and the squared trace-distance bound `δ ^ 2 ≤ 1 - F`,
conclude `δ ^ 2 ≤ ε`. -/
public theorem fuchsVanDeGraaff_sq_le_infidelity {F delta eps : ℝ}
    (hF : 1 - eps ≤ F) (hFV : delta ^ 2 ≤ 1 - F) :
    delta ^ 2 ≤ eps := by
  linarith

/-- Substituting `δ ^ 2 ≤ ε` into the trace-distance lower bound
`n ≥ c·r·d/δ ^ 2` gives the fidelity lower bound `n ≥ c·r·d/ε`
(Background, p. 1). -/
public theorem traceDistanceLowerBound_implies_fidelityLowerBound
    {c n r d delta eps : ℝ}
    (hc : 0 ≤ c) (hr : 0 ≤ r) (hd : 0 ≤ d) (hn : 0 ≤ n)
    (hsq : delta ^ 2 ≤ eps)
    (h : TraceDistanceLowerBound c n r d delta) :
    CopyLowerBound c n r d eps := by
  change c * r * d ≤ n * eps
  have h' : c * r * d ≤ n * delta ^ 2 := h
  have hcrd : 0 ≤ c * r * d := mul_nonneg (mul_nonneg hc hr) hd
  have hstep : 0 ≤ n * (eps - delta ^ 2) :=
    mul_nonneg hn (sub_nonneg.mpr hsq)
  nlinarith

/-- Reduction arithmetic of §2 (p. 2): `n = Ω(rd/ε) - O(r ^ 2/ε) = Ω(rd/ε)`.
In scaled form, from `c·r·d ≤ n·ε + C·r ^ 2` and `2·C·r ≤ c·d` conclude
`(c/2)·r·d ≤ n·ε`. -/
public theorem reductionSampleArithmetic
    {c C n r d eps : ℝ}
    (_hc : 0 < c) (_hC : 0 ≤ C) (hr : 0 ≤ r) (_hd : 0 ≤ d)
    (hdom : 2 * C * r ≤ c * d)
    (h : c * r * d ≤ n * eps + C * r ^ 2) :
    (c / 2) * r * d ≤ n * eps := by
  have hmul : (2 * C * r) * r ≤ (c * d) * r :=
    mul_le_mul_of_nonneg_right hdom hr
  nlinarith

/-- Post-measurement overlap identity (p. 2): with `q = ⟨ψ|I ⊗ P|ψ⟩ > 0`,
normalizing the projected state gives `q ^ 2 / q = q`. -/
public theorem postMeasurementOverlap {q : ℝ} (hq : 0 < q) :
    q ^ 2 / q = q := by
  rw [sq, mul_div_assoc, div_self (ne_of_gt hq), mul_one]

/-- Cauchy–Schwarz projection step (p. 2):
`|⟨ψ|φ⟩| ^ 2 = |⟨ψ|(I ⊗ P)|φ⟩| ^ 2 ≤ ⟨ψ|I ⊗ P|ψ⟩`; a lower bound
`1 - ε` on the left side therefore passes to `q`. -/
public theorem projectionSurvival_ge_fidelity {p q eps : ℝ}
    (hp : 1 - eps ≤ p) (hpq : p ≤ q) :
    1 - eps ≤ q :=
  le_trans hp hpq

/-- Triangle step in the geometric proposition (p. 2):
`2 - 2|⟨φ|ψ⟩| ≤ 2‖ψ~ - e^{iα}ψ‖ ^ 2 + 2‖ψ~ - e^{iβ}φ‖ ^ 2 ≤ 8η`;
abstractly `z ≤ x + y` and `x ^ 2, y ^ 2 ≤ 2η` give `z ^ 2 ≤ 8η`. -/
public theorem triangleSqBound {x y z eta : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hzxy : z ≤ x + y)
    (hx2 : x ^ 2 ≤ 2 * eta) (hy2 : y ^ 2 ≤ 2 * eta) :
    z ^ 2 ≤ 8 * eta := by
  have hz2 : z ^ 2 ≤ (x + y) ^ 2 := by
    have h1 : 0 ≤ z * (x + y - z) :=
      mul_nonneg hz (sub_nonneg.mpr hzxy)
    have h2 : 0 ≤ (x + y) * (x + y - z) :=
      mul_nonneg (add_nonneg hx hy) (sub_nonneg.mpr hzxy)
    nlinarith
  have hsum : (x + y) ^ 2 ≤ 8 * eta := by
    nlinarith [sq_nonneg (x - y)]
  linarith

/-- Geometric proposition (p. 2): if `|⟨ψ~|ψ⟩| ≥ 1 - η` and
`|⟨φ|ψ~⟩| ≥ 1 - η`, the chain
`2 - 2|⟨φ|ψ⟩| ≤ 2((2 - 2|⟨ψ~|ψ⟩|) + (2 - 2|⟨φ|ψ~⟩|))` gives
`|⟨φ|ψ⟩| ≥ 1 - 4η`. -/
public theorem geometricProposition {a b c eta : ℝ}
    (ha : 1 - eta ≤ a) (hb : 1 - eta ≤ b)
    (hchain : 2 - 2 * c ≤ 2 * ((2 - 2 * a) + (2 - 2 * b))) :
    1 - 4 * eta ≤ c := by
  linarith

/-- Geometric proposition with `η = 2ε` (p. 2–3): overlaps `≥ 1 - 2ε` yield
the amplitude bound `|⟨φ|ψ⟩| ≥ 1 - 8ε`. -/
public theorem geometricProposition_infidelity {a b c eps : ℝ}
    (ha : 1 - 2 * eps ≤ a) (hb : 1 - 2 * eps ≤ b)
    (hchain : 2 - 2 * c ≤ 2 * ((2 - 2 * a) + (2 - 2 * b))) :
    1 - 8 * eps ≤ c := by
  have h := geometricProposition (eta := 2 * eps) ha hb hchain
  linarith

/-- Final fidelity amplification (p. 2–3): `|⟨φ|ψ⟩| ^ 2 ≥ (1 - 8ε) ^ 2 ≥
1 - 16ε`; abstractly, `1 - 8ε ≤ a` and `0 ≤ a` give `1 - 16ε ≤ a ^ 2`. -/
public theorem amplitudeSq_ge_one_sub_sixteen {a eps : ℝ}
    (_heps : 0 ≤ eps) (ha0 : 0 ≤ a)
    (ha : 1 - 8 * eps ≤ a) :
    1 - 16 * eps ≤ a ^ 2 := by
  by_cases h : 0 ≤ 1 - 8 * eps
  · have hprod : 0 ≤ (a - (1 - 8 * eps)) * (a + (1 - 8 * eps)) :=
      mul_nonneg (sub_nonneg.mpr ha) (by linarith)
    nlinarith [hprod, sq_nonneg eps]
  · have hneg : 1 - 8 * eps < 0 := lt_of_not_ge h
    nlinarith [sq_nonneg a]

/-- Rank-one specialization (p. 2): the mixed-state rate `Ω(rd/ε)` at
`r = 1` is the Bruß–Macchiavello pure-state rate `Ω(d/ε)`. -/
public theorem pureStateSpecialization {c n d eps : ℝ}
    (h : CopyLowerBound c n 1 d eps) :
    PureCopyLowerBound c n d eps := by
  change c * d ≤ n * eps
  have h' : c * 1 * d ≤ n * eps := h
  simpa using h'

/-- Gentle Measurement Lemma route (Conclusion, p. 3): substituting
`√δ`-closeness into the pure-state bound yields `c·r·d ≤ n·δ`, i.e. the
`Ω(rd/δ)` lower bound for trace-distance tomography. -/
public theorem gentleMeasurement_traceLowerBound {c n r d delta : ℝ}
    (hdelta : 0 ≤ delta)
    (h : c * r * d ≤ n * (Real.sqrt delta) ^ 2) :
    c * r * d ≤ n * delta := by
  simpa [Real.sq_sqrt hdelta] using h

/-- Conclusion remark (p. 3): for `0 ≤ δ ≤ 1`, `δ ≤ √δ`, so the Gentle
Measurement Lemma yields only `O(√δ)`-closeness and hence the weaker
`Ω(rd/δ)` bound rather than the conjectured `Ω(rd/δ ^ 2)` one. -/
public theorem sqrt_ge_self_of_le_one {delta : ℝ}
    (h0 : 0 ≤ delta) (h1 : delta ≤ 1) : delta ≤ Real.sqrt delta := by
  have hs : 0 ≤ Real.sqrt delta := Real.sqrt_nonneg delta
  have hsq : Real.sqrt delta ^ 2 = delta := Real.sq_sqrt h0
  have hs1 : Real.sqrt delta ≤ 1 := by
    nlinarith [sq_nonneg (Real.sqrt delta - 1)]
  have hprod : 0 ≤ Real.sqrt delta * (1 - Real.sqrt delta) :=
    mul_nonneg hs (sub_nonneg.mpr hs1)
  nlinarith

/-- Packing-net counting step behind `n = Ω(rd/ε)` (Background, p. 1): a
separated packing injects into the centres of a covering net, so its
cardinality is at most the net size. -/
public theorem packing_card_le_net_card
    {Point Index : Type*} [Fintype Point] [Fintype Index]
    (assign : Point → Index) (hinj : Function.Injective assign) :
    Fintype.card Point ≤ Fintype.card Index :=
  Fintype.card_le_of_injective assign hinj

/-- Fano/packing arithmetic behind `n = Ω(rd/ε)` (Background, p. 1):
packing gives `L ≤ log M - 1` and Fano gives `log M - 1 ≤ n·I`, hence
`L ≤ n·I`. -/
public theorem fanoPackingChain {L n I : ℝ} {M : ℕ}
    (hpack : L ≤ Real.log M - 1)
    (hfano : fanoBound M n I) :
    L ≤ n * I := by
  have hfano' : Real.log M - 1 ≤ n * I := hfano
  linarith

/-- Bures-distance comparison (Background, p. 1, Fuchs–van de Graaff form):
for `F ≥ 0` the infidelity is at most the squared Bures distance
`2(1 - √F)`. -/
public theorem infidelity_le_buresDistanceSq {F : ℝ} (h0 : 0 ≤ F) :
    1 - F ≤ buresDistanceSq F := by
  have hsq : Real.sqrt F ^ 2 = F := Real.sq_sqrt h0
  change 1 - F ≤ 2 * (1 - Real.sqrt F)
  nlinarith [sq_nonneg (1 - Real.sqrt F)]

end QatlibQuantumMeasurement.Papers.FidLower22
