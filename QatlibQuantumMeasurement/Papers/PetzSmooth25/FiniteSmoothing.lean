module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Matrix.PosDef

@[expose] public section

/-!
# Finite conditional Petz–Fuchs smoothing

ArXiv:2501.15986v1, Eqs. (6)–(7), for finite conditional Kraus maps.
-/

namespace QatlibQuantumMeasurement.Papers.PetzSmooth25

open Matrix
open scoped ComplexOrder

variable {d K : Type*} [Fintype d] [DecidableEq d] [Fintype K]

/-- A conditional Kraus forward map of one observed outcome. -/
public def forward (A : K → Matrix d d ℂ) (ρ : Matrix d d ℂ) : Matrix d d ℂ :=
  ∑ k, A k * ρ * (A k)ᴴ

/-- The Heisenberg pullback of the same conditional outcome. -/
public def pullback (A : K → Matrix d d ℂ) (E : Matrix d d ℂ) : Matrix d d ℂ :=
  ∑ k, (A k)ᴴ * E * A k

omit [DecidableEq d] in
/-- Trace duality relates a retrofiltered effect to the forward record weight. -/
public theorem forward_pullback_trace (A : K → Matrix d d ℂ) (ρ E : Matrix d d ℂ) :
    (ρ * pullback A E).trace = (forward A ρ * E).trace := by
  simp only [pullback, forward, Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro k _
  calc
    _ = (((A k)ᴴ * E * A k) * ρ).trace := Matrix.trace_mul_comm _ _
    _ = ((A k * ρ) * (A k)ᴴ * E).trace := by
      simpa only [Matrix.mul_assoc] using
        (Matrix.trace_mul_comm ((A k)ᴴ * E) (A k * ρ))

omit [DecidableEq d] in
/-- Pullback preserves positivity separately for every observed branch. -/
public theorem pullback_posSemidef (A : K → Matrix d d ℂ) {E : Matrix d d ℂ}
    (hE : E.PosSemidef) : (pullback A E).PosSemidef :=
  Matrix.posSemidef_sum Finset.univ fun k _ => hE.conjTranspose_mul_mul_same (A k)

/-- The ordinary full-support conditional Petz map, with explicitly supplied
root S of the prior and inverse root T of the following filtered state. -/
public def petz (A : K → Matrix d d ℂ) (S T ρ : Matrix d d ℂ) : Matrix d d ℂ :=
  S * pullback A (T * ρ * T) * S

/-- A single backward recursion step in Eq. (6) reproduces the next
retrofiltered effect sandwich. The supplied roots are mutual inverses. -/
public theorem petz_sandwich_step (A : K → Matrix d d ℂ) (S U T E : Matrix d d ℂ)
    (hTU : T * U = 1) (hUT : U * T = 1) :
    petz A S T (U * E * U) = S * pullback A E * S := by
  have h : T * (U * E * U) * T = E := by
    calc
      _ = (T * U) * E * (U * T) := by simp only [Matrix.mul_assoc]
      _ = E := by simp [hTU, hUT]
  rw [petz, h]

/-- The retrofiltered effect of a finite future record with terminal identity. -/
public def recordEffect (steps : List (K → Matrix d d ℂ)) : Matrix d d ℂ :=
  steps.foldr pullback 1

/-- Forward state conditioned on the same complete future record. -/
public def recordForward (steps : List (K → Matrix d d ℂ)) (ρ : Matrix d d ℂ) : Matrix d d ℂ :=
  steps.foldl (fun σ A => forward A σ) ρ

/-- The finite-record trace identity for the two recursions. -/
public theorem record_trace (steps : List (K → Matrix d d ℂ)) (ρ : Matrix d d ℂ) :
    (ρ * recordEffect steps).trace = (recordForward steps ρ).trace := by
  induction steps generalizing ρ with
  | nil => simp [recordEffect, recordForward]
  | cons A rest ih =>
    change (ρ * pullback A (recordEffect rest)).trace = (recordForward rest (forward A ρ)).trace
    rw [forward_pullback_trace]
    exact ih (forward A ρ)

/-- Eq. (7) is Hermitian positive semidefinite for a Hermitian prior root and the
terminal identity effect. -/
public theorem record_smoothing_posSemidef (steps : List (K → Matrix d d ℂ)) (S : Matrix d d ℂ)
    (hS : S.IsHermitian) :
    (S * recordEffect steps * S).PosSemidef := by
  have hs : (recordEffect steps).PosSemidef := by
    induction steps with
    | nil => exact Matrix.PosSemidef.one
    | cons A rest ih => exact pullback_posSemidef A ih
  have h := hs.mul_mul_conjTranspose_same S
  rwa [hS.eq] at h

/-- The trace of the closed form is the complete forward record weight when
S squared is the unnormalized filtered state. -/
public theorem record_smoothing_trace (steps : List (K → Matrix d d ℂ)) (S ρ : Matrix d d ℂ)
    (hS : S * S = ρ) :
    (S * recordEffect steps * S).trace = (recordForward steps ρ).trace := by
  calc
    _ = (S * (S * recordEffect steps)).trace := Matrix.trace_mul_comm (S * recordEffect steps) S
    _ = ((S * S) * recordEffect steps).trace := by rw [Matrix.mul_assoc]
    _ = _ := by rw [hS, record_trace]

/-- A finite conditional step and the analytic roots used by its Petz map. -/
public structure ConditionalStep (d K : Type*) where
  operators : K → Matrix d d ℂ
  postRoot : Matrix d d ℂ
  postInverseRoot : Matrix d d ℂ

/-- Full-support consistency: the supplied following root squares to the
next unnormalized filtered state and has the asserted two-sided inverse. -/
public def consistent (S : Matrix d d ℂ) : List (ConditionalStep d K) → Prop
  | [] => True
  | step :: rest =>
      step.postInverseRoot * step.postRoot = 1 ∧
      step.postRoot * step.postInverseRoot = 1 ∧
      step.postRoot * step.postRoot = forward step.operators (S * S) ∧
      consistent step.postRoot rest

/-- The finite Eq. (6) recursion, terminating at the final filtered state. -/
public def backwardSmooth (S : Matrix d d ℂ) : List (ConditionalStep d K) → Matrix d d ℂ
  | [] => S * S
  | step :: rest => petz step.operators S step.postInverseRoot (backwardSmooth step.postRoot rest)

/-- The terminal prior propagated by the supplied conditional record. -/
public def terminalFiltered (S : Matrix d d ℂ) : List (ConditionalStep d K) → Matrix d d ℂ
  | [] => S * S
  | step :: rest => terminalFiltered step.postRoot rest

/-- Under consistency the terminal supplied filtered state is exactly the
forward conditional action of the complete record on the starting prior. -/
public theorem terminalFiltered_eq (S : Matrix d d ℂ) (steps : List (ConditionalStep d K))
    (h : consistent S steps) :
    terminalFiltered S steps = recordForward (steps.map ConditionalStep.operators) (S * S) := by
  induction steps generalizing S with
  | nil => rfl
  | cons step rest ih =>
    rcases h with ⟨_, _, hroot, hrest⟩
    change terminalFiltered step.postRoot rest =
      recordForward (rest.map ConditionalStep.operators) (forward step.operators (S * S))
    rw [ih step.postRoot hrest, hroot]

/-- In the full-support finite case, the Eq. (6) backward recursion is
exactly the closed Eq. (7) Petz–Fuchs sandwich for the complete record. -/
public theorem backwardSmooth_eq (S : Matrix d d ℂ) (steps : List (ConditionalStep d K))
    (h : consistent S steps) :
    backwardSmooth S steps = S * recordEffect (steps.map ConditionalStep.operators) * S := by
  induction steps generalizing S with
  | nil => simp [backwardSmooth, recordEffect]
  | cons step rest ih =>
    rcases h with ⟨hleft, hright, _, hrest⟩
    change petz step.operators S step.postInverseRoot (backwardSmooth step.postRoot rest) =
      S * pullback step.operators (recordEffect (rest.map ConditionalStep.operators)) * S
    rw [ih step.postRoot hrest, petz_sandwich_step _ _ _ _ _ hleft hright]

end QatlibQuantumMeasurement.Papers.PetzSmooth25
