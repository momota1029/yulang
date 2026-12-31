import Yulang.DemandBuildForm
import Yulang.DemandInstantiate
import Yulang.DemandPeel

/-!
# A reusable supplier for the checked compiler

A monomorphic application uses one circuit with one assignment. An
independent value binding keeps the same open form and solves a fresh
circuit for each instance. Neither route carries a valuation between
instances.
-/
namespace Yulang.Demand.Interface

open RecursiveEffects SignedStructural
open Inference (Comp)

variable {d : Nat} {ι K Op : Type}
local notation "M" => model d K
local notation "V" => rowView d K
local notation "A" => RowInference.signedAlgebra d K
local notation "C" => Comp M
local notation "E" => Expr Op K (Fin d)
local notation "P" => Port ι d K
local notation "F" => Form ι d K

variable [DecidableEq K]

structure Summary (s : Op → Signature M K) (body : E) (ctx : Locals C) where
  arity : Nat
  form : Form (Fin arity) d K
  fixed : ∀ {Γ c v t}, Matches ctx Γ → peel arity c = some (v,t) →
    (form.instantiate v t = true ↔ Typing M V s Γ (.lam body) c)
  exact : ∀ {Γ uses budget q rest}, Matches ctx Γ →
    Plan.reify ctx uses budget = some (q, rest) →
    ((∃ v, (form.project q).Holds (Test.Holds v)) ↔ Shared s Γ (.lam body) uses)

def summarize (s : Op → Signature M K) (body : E) (ctx : Locals C) :
    Option (Summary s body ctx) :=
  let inner := Spine.gather 1 body
  match h : build s (Table.start inner.1 ctx) inner.2 with
  | none => none
  | some p => some {
      arity := inner.1
      form := p
      fixed := by
        intro Γ c v t known peeled
        have typed := build_exact (Table.start_agrees v known) h
        have spec := (Form.instantiate_iff typed t).trans (peel_iff peeled).symm
        dsimp only [inner] at spec
        rw [Spine.gather_eq] at spec
        exact spec
      exact := by
        intro Γ uses budget q rest known reified
        have spec := Form.project_iff known reified
          (fun v => build_exact (Table.start_agrees v known) h)
        dsimp only [inner] at spec
        rw [Spine.gather_eq] at spec
        exact spec
    }

variable {s : Op → Signature (model d K) K} {Γ : List (Binding (model d K) Op K (Fin d))}
  {body x : Expr Op K (Fin d)} {ctx : Locals (Comp (model d K))}
  {uses : Plan (Comp (model d K))} {limit : Symbolic.Limits} {b : Bool}

/-- One fully supplied arrow spine fixes all parameters. There is no
lower-bound circuit or solver call in this case, even at a zero cap. -/
def Summary.single (f : Summary s body ctx) (cap : Option Nat) (c : C) : Option Bool :=
  match peel f.arity c with
  | some (v, t) => some (f.form.instantiate v t)
  | none => f.form.answer cap (.atom c)

theorem Summary.single_iff {f : Summary s body ctx} {cap : Option Nat} {c : C}
    (known : Matches ctx Γ) (hit : f.single cap c = some b) :
    b = true ↔ Typing M V s Γ (.lam body) c := by
  unfold single at hit
  split at hit
  · rename_i _ _ peeled
    cases hit
    exact f.fixed known peeled
  · have r : Plan.reify ctx (.require 0 c) 0 = some (.atom c, 0) := rfl
    exact (Form.answer_spec hit).trans ((f.exact known r).trans Method.target)

/-- The form is captured before any instance receives its target. -/
def Summary.prepare (f : Summary s body ctx) (cap : Option Nat) :
    Prepared s (.lam body) ctx where
  answer := f.single cap
  exact := fun known hit => Summary.single_iff known hit

def Summary.check (f : Summary s body ctx) (limit : Symbolic.Limits) (uses : Plan C) :
    Option Bool := do
  let (q, _) ← Plan.reify ctx uses limit.forks
  match q with
  | .atom c => f.single limit.maxPairs c
  | _ => f.form.answer limit.maxPairs q

theorem Summary.check_exact {f : Summary s body ctx} (known : Matches ctx Γ)
    (hit : f.check limit uses = some b) : b = true ↔ Shared s Γ (.lam body) uses := by
  obtain ⟨⟨q, rest⟩, r, found⟩ := Option.bind_eq_some_iff.mp hit
  dsimp only at found
  split at found
  · rename_i c
    have atom : Plan.reify ctx (.require 0 c) 0 = some (.atom c, 0) := rfl
    exact (single_iff known found).trans
      (Method.target.symm.trans ((f.exact known atom).symm.trans (f.exact known r)))
  · exact (Form.answer_spec found).trans (f.exact known r)

def attempt (s : Op → Signature M K) (limit : Symbolic.Limits) (x : E)
    (ctx : Locals C) (uses : Plan C) : Option Bool :=
  match x with
  | .lam (.var _) => none  -- the existing one-slot check needs just one upper atom
  | .lam e => (summarize s e ctx).bind fun f => f.check limit uses
  | _ => none

theorem attempt_exact (known : Matches ctx Γ) (hit : attempt s limit x ctx uses = some b) :
    b = true ↔ Shared s Γ x uses := by
  unfold attempt at hit
  split at hit <;> try contradiction
  obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.mp hit
  exact Summary.check_exact known found

private def initial (s : Op → Signature M K) (mode : Policy) (limit : Symbolic.Limits) : Method s where
  prepare x ctx :=
    match x with
    | .lam e => (summarize s e ctx).map fun f => f.prepare limit.maxPairs
    | _ => none
  tryShared x ctx uses :=
    match attempt s limit x ctx uses with
    | some b => some b
    | none => (Spine.method s mode limit).tryShared x ctx uses
  exact := by
    intro x ctx uses b Γ known hit
    split at hit
    · rename_i _ found
      cases hit
      exact attempt_exact known found
    · exact (Spine.method s mode limit).exact known hit

def method (s : Op → Signature M K) (mode : Policy) (limit : Symbolic.Limits) : Method s :=
  let first := initial s mode limit
  {first with routes := some (first.toStrategy, (Spine.method s mode limit).toStrategy)}

end Yulang.Demand.Interface
