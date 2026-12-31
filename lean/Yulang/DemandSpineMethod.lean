import Yulang.DemandSpineProject
import Yulang.DemandComponentSolve
import Yulang.DemandFixed

/-!
# Checked component decisions at lambda and application sites

Keep the cheap one-input probe before building an index. For multiple
inputs peel the entire lambda prefix. A single arrow whose input is
already given still takes the ordinary direct route.
-/

namespace Yulang.Demand.Spine

open RecursiveEffects SignedStructural
open Inference (Comp)

variable {d n : Nat} {K Op : Type}
local notation "M" => model d K
local notation "V" => rowView d K
local notation "C" => Comp M

def gather (k : Nat) : Expr Op K (Fin d) → Nat × Expr Op K (Fin d)
  | .lam e => gather (k + 1) e
  | e => (k, e)

theorem gather_eq (k : Nat) (e : Expr Op K (Fin d)) :
    lams (gather k e).1 (gather k e).2 = lams k e := by
  have more (i : Nat) (x : Expr Op K (Fin d)) : lams (i+1) x = lams i (.lam x) := by
    induction i with
    | zero => rfl
    | succ i ih => exact congrArg Expr.lam ih
  induction e generalizing k with
  | lam e ih => exact (ih (k+1)).trans (more k e)
  | _ => rfl

private def index {α : Type} : Bound Unit α → Circuit (Bound (Fin 1) α)
  | .lo _ a => .atom (.lo 0 a)
  | .hi _ a => .atom (.hi 0 a)

private theorem indexed (p : Circuit (Bound Unit C)) :
    (p.subst index).Feasible (.isolated (Fin 1)) ↔ ∃ a, Symbolic.Accept p a := by
  have atZero (v : Fin 1 → C) :
      (p.subst index).Holds (Bound.Holds v) ↔ Symbolic.Accept p (v 0) := by
    apply Circuit.subst_iff
    intro a
    cases a <;> rfl
  constructor
  · exact fun ⟨v, _, sat⟩ => ⟨_, (atZero v).mp sat⟩
  · rintro ⟨a, sat⟩
    exact ⟨fun _ => a, fun _ _ _ => ⟨.refl _, row_refl _⟩, (atZero _).mpr sat⟩

variable [DecidableEq K]

def decide (cap : Option Nat) (p : Circuit (Bound (Fin n) C)) :=
  Components.decide Components.single_routes cap (Fixed.discharge p.trim)

theorem decide_iff {cap : Option Nat} {p : Circuit (Bound (Fin n) C)} {b : Bool}
    (hit : decide cap p = some b) :
    b = true ↔ p.Feasible (.isolated _) :=
  (Components.decide_iff Components.single_routes hit).trans
    ((Fixed.discharge_iff _).trans (Circuit.trim_iff ..))

def one (cap : Option Nat) (p : Circuit (Bound Unit C)) :=
  match Symbolic.probe p with
  | some b => some b
  | none => decide cap (p.subst index)

theorem one_iff {cap : Option Nat} {p : Circuit (Bound Unit C)} {b : Bool}
    (hit : one cap p = some b) : b = true ↔ ∃ a, Symbolic.Accept p a := by
  unfold one at hit
  split at hit
  · rename_i _ result
    cases hit
    exact Symbolic.probe_iff result
  · exact (decide_iff hit).trans (indexed p)

theorem one_unlimited (p : Circuit (Bound Unit C)) :
    one none p = some (p.solve (.isolated Unit)) := by
  cases hit : one none p with
  | none =>
    unfold one at hit
    split at hit <;> contradiction
  | some b =>
    exact congrArg some (Bool.eq_iff_iff.mpr
      ((one_iff hit).trans (Symbolic.solve_iff p).symm))

def tryBody (s : Op → Signature M K) (mode : Policy) (limit : Symbolic.Limits)
    (body : Expr Op K (Fin d)) (ctx : Locals C) (uses : Plan C) : Option Bool :=
  match body with
  | .lam e => do
    let (k, core) := gather 2 e
    let (p, _) ← constraints s mode ctx k core uses limit.forks
    decide limit.maxPairs p
  | _ => do
    let (p, _) ← Symbolic.constraints s mode ctx body uses limit.forks
    one limit.maxPairs p

theorem tryBody_iff {s : Op → Signature M K} {mode : Policy} {limit : Symbolic.Limits}
    {body : Expr Op K (Fin d)} {ctx : Locals C} {uses : Plan C} {b : Bool}
    {Γ : List (Binding M Op K (Fin d))} (h : Matches ctx Γ)
    (found : tryBody s mode limit body ctx uses = some b) :
    b = true ↔ Shared s Γ (.lam body) uses := by
  unfold tryBody at found
  split at found
  · rename_i e
    obtain ⟨⟨p, rest⟩, r, hit⟩ := Option.bind_eq_some_iff.mp found
    have result := (decide_iff hit).trans (constraints_iff h r)
    rw [gather_eq] at result
    exact result
  · obtain ⟨⟨p, rest⟩, r, hit⟩ := Option.bind_eq_some_iff.mp found
    exact (one_iff hit).trans (Symbolic.constraints_iff h r)

def method (s : Op → Signature M K) (mode : Policy) (limit : Symbolic.Limits) : Method s where
  tryShared x ctx uses :=
    match x with
    | .lam body => if Symbolic.direct uses then none else tryBody s mode limit body ctx uses
    | _ => none
  exact := by
    intro x ctx uses b Γ h found
    split at found <;> try contradiction
    split at found <;> try contradiction
    exact tryBody_iff h found

end Yulang.Demand.Spine
