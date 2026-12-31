import Yulang.DemandDagPrincipal

/-!
# Conjunctive plans before reification

Only demands on the shared local must be negative. Captures may have
arbitrary targets, since each is decided against its known computation.
A failed check becomes a negative answer, while a missing capture makes
the plan ineligible.
-/

namespace Yulang.Demand.Interface.Dag

open RecursiveEffects SignedStructural
open Inference (Comp)

variable {d : Nat} {K Op : Type}
local notation "M" => model d K
local notation "C" => Comp M

def PolarUse (ctx : Locals C) : Nat × C → Prop
  | (0, c) => Negative c
  | (i + 1, _) => ∃ a, ctx[i]? = some (some a)

def PolarUses (ctx : Locals C) : Plan C → Prop
  | .no => True
  | .done t => ∀ x ∈ t, PolarUse ctx x
  | .joint p q => PolarUses ctx p ∧ PolarUses ctx q
  | .fork _ | .need _ => False

variable {ctx : Locals (Comp (model d K))} {uses : Plan (Comp (model d K))}

theorem require_polar_iff (i : Nat) (c : C) :
    PolarUses ctx (.require i c) ↔ PolarUse ctx (i, c) := by
  simp only [Plan.require, PolarUses, List.forall_mem_singleton]

theorem every_polar_iff (f : C → Plan C) (ts : List C) :
    PolarUses ctx (.every f ts) ↔ ∀ t ∈ ts, PolarUses ctx (f t) := by
  induction ts with
  | nil => simp [Plan.every, PolarUses]
  | cons _ _ ih => rw [Plan.every, PolarUses, ih, List.forall_mem_cons]

variable [DecidableEq K]

private theorem single_use {x : Nat × C} (h : PolarUse ctx x) :
    ∃ q, AllOf Negative q ∧ ∀ budget, Plan.reify ctx (.done [x]) budget = some (q, budget) := by
  rcases x with ⟨_|i, c⟩
  · exact ⟨.atom c, h, fun _ => rfl⟩
  · obtain ⟨a, ha⟩ := h
    refine ⟨if checkComp a c then .yes else .no, by split <;> trivial, fun budget => ?_⟩
    change ((ctx[i]?.join.map fun b => if checkComp b c then Circuit.yes else .no).map
      fun q => (q, budget)) = _
    rw [ha]
    rfl

private theorem append_use {α : Type} {x y : Option (Circuit α)} {p q : Circuit α}
    {budget : Nat}
    (hx : x.map (fun r => (r, budget)) = some (p, budget))
    (hy : y.map (fun r => (r, budget)) = some (q, budget)) :
    ((x.bind fun l => y.map fun r => l.both r).map fun z => (z, budget)) =
      some (.both p q, budget) := by
  obtain ⟨_, left, eq⟩ := Option.map_eq_some_iff.mp hx
  obtain ⟨_, right, eq'⟩ := Option.map_eq_some_iff.mp hy
  cases eq
  cases eq'
  rw [left, right]
  rfl

private theorem trace_uses {t : Trace C} (h : ∀ x ∈ t, PolarUse ctx x) :
    ∃ q, AllOf Negative q ∧ ∀ budget, Plan.reify ctx (.done t) budget = some (q, budget) := by
  induction t with
  | nil => exact ⟨.yes, trivial, fun _ => rfl⟩
  | cons x xs ih =>
    have ⟨hx, tail⟩ := List.forall_mem_cons.mp h
    cases xs with
    | nil => exact single_use hx
    | cons y ys =>
      obtain ⟨p, hp, left⟩ := single_use hx
      obtain ⟨q, hq, right⟩ := ih tail
      refine ⟨.both p q, ⟨hp, hq⟩, fun budget => ?_⟩
      exact append_use (left budget) (right budget)

private theorem joint_use (ctx : Locals C) (p q : Plan C) (budget : Nat) :
    Plan.reify ctx (.joint p q) budget =
      (Plan.reify ctx p budget).bind fun l =>
        (Plan.reify ctx q l.2).map fun r => (.both l.1 r.1, r.2) := rfl

theorem PolarUses.reify (h : PolarUses ctx uses) :
    ∃ q, AllOf Negative q ∧ ∀ budget, Plan.reify ctx uses budget = some (q, budget) := by
  induction uses with
  | no => exact ⟨.no, trivial, fun _ => rfl⟩
  | done => exact trace_uses h
  | need | fork => exact False.elim h
  | joint p q ip iq =>
    obtain ⟨l, hl, left⟩ := ip h.1
    obtain ⟨r, hr, right⟩ := iq h.2
    refine ⟨.both l r, ⟨hl, hr⟩, fun budget => ?_⟩
    simp only [joint_use, left, Option.bind_some, right, Option.map_some]

variable {s : Op → Signature (model d K) K} {Γ : List (Binding (model d K) Op K (Fin d))}
  {x : Expr Op K (Fin d)}

/-- Even at zero fork budget and zero pair cap, the dispatcher returns
the same answer as for any other limits. -/
theorem Summary.check_total_uses (f : Summary s x ctx) (known : Matches ctx Γ)
    (h : PolarUses ctx uses) :
    ∃ ans, (∀ limit, f.check limit uses = some ans) ∧
      (ans = true ↔ Shared s Γ (.lam x) uses) := by
  obtain ⟨q, neg, reified⟩ := h.reify
  obtain ⟨ans, all, exactness⟩ := f.check_total_polar known (reified 0) neg
  refine ⟨ans, fun limit => ?_, exactness⟩
  simpa only [check, reified, Option.bind_eq_bind, Option.bind_some] using all limit.maxPairs

end Yulang.Demand.Interface.Dag
