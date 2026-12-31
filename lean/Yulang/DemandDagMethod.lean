import Yulang.DemandDagChoose
import Yulang.DemandPeel

/-! # Separate instantiation and shared use of a graph -/
namespace Yulang.Demand.Interface.Dag

open RecursiveEffects SignedStructural
open Inference (Comp)

variable {d : Nat} {K Op : Type}
local notation "M" => model d K
local notation "V" => rowView d K
local notation "C" => Comp M
local notation "E" => Expr Op K (Fin d)

variable [DecidableEq K]
variable {s : Op → Signature (model d K) K} {Γ : List (Binding (model d K) Op K (Fin d))}
  {x : Expr Op K (Fin d)}

structure Summary (s : Op → Signature M K) (body : E) (ctx : Locals C) where
  arity : Nat
  graph : Graph arity d K
  exact : ∃ core, Spine.lams arity core = .lam body ∧ Represents s ctx core graph

def summarize (s : Op → Signature M K) (body : E) (ctx : Locals C) :
    Option (Summary s body ctx) :=
  let inner := Spine.gather 1 body
  match h : build s (start inner.1 ctx) .empty inner.2 with
  | none => none
  | some (a,p) =>
    match done : pack a p with
    | none => none
    | some g => some ⟨inner.1, g, inner.2, Spine.gather_eq 1 body, pack_exact h done⟩

variable {body : Expr Op K (Fin d)} {ctx : Locals (Comp (model d K))}
  {uses : Plan (Comp (model d K))} {limit : Symbolic.Limits} {ans : Bool} {cap : Option Nat}
  {f : Summary s body ctx} {q' : Circuit (Comp (model d K))}
  {budget rest : Nat}

def Summary.many (f : Summary s body ctx) (cap : Option Nat) (q : Circuit C) : Option Bool :=
  f.graph.choose cap (q.subst (Spine.describe f.arity (Nat.le_refl f.arity)))

theorem Summary.many_iff (known : Matches ctx Γ)
    (r : Plan.reify ctx uses budget = some (q',rest))
    (hit : f.many cap q' = some ans) : ans = true ↔ Shared s Γ (.lam body) uses := by
  obtain ⟨core, eq, spec⟩ := f.exact
  rw [← eq]
  exact (spec.choose_iff known hit).trans (feasible_iff known r)

def Summary.single (f : Summary s body ctx) (cap : Option Nat) (c : C) : Option Bool :=
  match peel f.arity c with
  | none => f.many cap (.atom c)
  | some (v,t) => f.graph.fixed v (.atom t)

theorem Summary.single_iff {c : C} (known : Matches ctx Γ)
    (hit : f.single cap c = some ans) : ans = true ↔ Typing M V s Γ (.lam body) c := by
  unfold single at hit
  split at hit
  · have r : Plan.reify ctx (.require 0 c) 0 = some (.atom c, 0) := rfl
    exact (many_iff known r hit).trans Method.target
  · rename_i v t peeled
    obtain ⟨core, eq, spec⟩ := f.exact
    rw [← eq, peel_iff peeled]
    exact spec.direct_iff known hit

def Summary.prepare (f : Summary s body ctx) (cap : Option Nat) :
    Prepared s (.lam body) ctx where
  answer := f.single cap
  exact := fun known hit => Summary.single_iff known hit

def Summary.check (f : Summary s body ctx) (limit : Symbolic.Limits) (uses : Plan C) :
    Option Bool := do
  let (q, _) ← Plan.reify ctx uses limit.forks
  match q with
  | .atom c => f.single limit.maxPairs c
  | _ => f.many limit.maxPairs q

theorem Summary.check_exact {f : Summary s body ctx} (known : Matches ctx Γ)
    (hit : f.check limit uses = some ans) : ans = true ↔ Shared s Γ (.lam body) uses := by
  obtain ⟨⟨q, rest⟩, r, found⟩ := Option.bind_eq_some_iff.mp hit
  dsimp only at found
  split at found
  · rename_i c
    have atom : Plan.reify ctx (.require 0 c) 0 = some (.atom c, 0) := rfl
    refine (single_iff known found).trans (Method.target.symm.trans ?_)
    exact exists_congr fun a => and_congr_right fun _ =>
      (Plan.reify_iff known atom a).symm.trans (Plan.reify_iff known r a)
  · exact many_iff known r found

def attempt (s : Op → Signature M K) (limit : Symbolic.Limits) (x : E)
    (ctx : Locals C) (uses : Plan C) : Option Bool :=
  match x with
  | .lam (.var _) => none  -- the existing one-slot check needs just one upper atom
  | .lam e => (summarize s e ctx).bind fun f => f.check limit uses
  | _ => none

theorem attempt_exact (known : Matches ctx Γ) (hit : attempt s limit x ctx uses = some ans) :
    ans = true ↔ Shared s Γ x uses := by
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
    | some ans => some ans
    | none => (Spine.method s mode limit).tryShared x ctx uses
  exact := by
    intro x ctx uses ans Γ known hit
    split at hit
    · rename_i _ found
      cases hit
      exact attempt_exact known found
    · exact (Spine.method s mode limit).exact known hit

def method (s : Op → Signature M K) (mode : Policy) (limit : Symbolic.Limits) : Method s :=
  let first := initial s mode limit
  {first with routes := some (first.toStrategy, (Spine.method s mode limit).toStrategy)}

end Yulang.Demand.Interface.Dag
