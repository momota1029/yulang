import Yulang.DemandDagFragment
import Yulang.DemandDagUses
import Yulang.DemandDagScan

/-!
# From syntax to a single fixed check

The hypotheses describe the resolved expression, its environment and
the uses of the binder. There is no premise that any stage of the
algorithm succeeded. All limits produce the same answer.
-/

namespace Yulang.Demand.Interface.Dag

open RecursiveEffects SignedStructural
open Inference (Comp)

variable {d : Nat} {K Op : Type} [DecidableEq K]
local notation "M" => model d K
local notation "C" => Comp M
variable {s : Op → Signature (model d K) K} {ctx : Locals (Comp (model d K))}
  {x : Expr Op K (Fin d)} {Γ : List (Binding (model d K) Op K (Fin d))}
  {uses : Plan (Comp (model d K))}

/-- The direct path extracts the same directions as arrow decomposition,
including at zero remaining arguments. -/
theorem Summary.single_fixed (f : Summary s x ctx) {c : C} (h : Negative c) :
    ∃ w q, (∀ i, Positive (w i)) ∧ AllOf Negative q ∧
      ∀ cap, f.single cap c = f.graph.fixed w q := by
  unfold single
  cases hit : peel f.arity c with
  | none => exact f.many_polar (p := .atom c) h
  | some pair =>
    obtain ⟨pos, neg⟩ := peel_all (P := Positive) (Q := Negative)
      (fun _ _ _ _ _ a => ⟨a.1, a.2⟩) h hit
    exact ⟨pair.1, .atom pair.2, pos, neg, fun _ => rfl⟩

theorem Summary.fixed_uses (f : Summary s x ctx) (h : PolarUses ctx uses) :
    ∃ w q, (∀ i, Positive (w i)) ∧ AllOf Negative q ∧
      ∀ limit, f.check limit uses = f.graph.fixed w q := by
  obtain ⟨p, neg, reified⟩ := h.reify
  simp only [check, reified, Option.bind_eq_bind, Option.bind_some]
  have many := f.many_polar neg
  cases p with
  | atom c =>
    obtain ⟨w, q, pos, goals, route⟩ := f.single_fixed (c := c) neg
    exact ⟨w, q, pos, goals, fun l => route l.maxPairs⟩
  | _ =>
    obtain ⟨w, q, pos, goals, route⟩ := many
    exact ⟨w, q, pos, goals, fun l => route l.maxPairs⟩

def Supported (ctx : Locals C) (x : Expr Op K (Fin d)) : Prop :=
  let inner := Spine.gather 1 x
  Fragment.Scoped (Fragment.captures inner.1 ctx) inner.2

theorem Supported.summary (body : Supported ctx x) (s : Op → Signature M K) :
    ∃ f, summarize s x ctx = some f ∧
      (PositiveContext ctx → Signatures s (Spine.gather 1 x).2 → DirectedGraph f.graph) := by
  unfold summarize
  dsimp only
  split
  · rename_i miss
    obtain ⟨a, p, hit⟩ := Fragment.build_with_captures body s
    rw [hit] at miss
    contradiction
  · rename_i a p hit
    split
    · rename_i miss
      obtain ⟨g, done, _⟩ := build_pack hit
      rw [done] at miss
      contradiction
    · rename_i g done
      exact ⟨_, rfl, fun hc sig => pack_direction hc sig hit done⟩

theorem fragment_fixed (body : Supported ctx x) (sig : Signatures s (Spine.gather 1 x).2)
    (hc : PositiveContext ctx) (known : Matches ctx Γ) (h : PolarUses ctx uses) :
    ∃ f : Summary s x ctx, ∃ w q ans,
      summarize s x ctx = some f ∧ DirectedGraph f.graph ∧
      (∀ i, Positive (w i)) ∧ AllOf Negative q ∧
      (∀ limit, f.check limit uses = f.graph.fixed w q) ∧
      f.graph.fixed w q = some ans ∧ (ans = true ↔ Shared s Γ (.lam x) uses) := by
  obtain ⟨f, hit, dir⟩ := body.summary s
  obtain ⟨w, q, pos, goals, route⟩ := f.fixed_uses h
  obtain ⟨ans, answer, exactness⟩ := f.check_total_uses known h
  exact ⟨f, w, q, ans, hit, dir hc sig, pos, goals, route,
    (route ⟨0, some 0⟩).symm.trans (answer _), exactness⟩

/-- The dispatcher reserves a bare variable for a separate one-slot
method. Every other supported body reaches the graph method. -/
theorem fragment_attempt (body : Supported ctx x) (useGraph : ∀ i, x ≠ .var i)
    (s : Op → Signature M K) (known : Matches ctx Γ) (h : PolarUses ctx uses) :
    ∃ ans, (∀ limit, attempt s limit (.lam x) ctx uses = some ans) ∧
      (ans = true ↔ Shared s Γ (.lam x) uses) := by
  obtain ⟨f, summary, _⟩ := body.summary s
  obtain ⟨ans, answer, spec⟩ := f.check_total_uses known h
  refine ⟨ans, fun limit => ?_, spec⟩
  unfold attempt
  split
  · rename_i eq
    cases eq
    exact False.elim (useGraph _ rfl)
  · rename_i eq
    cases eq
    rw [summary, Option.bind_some, answer]
  · rename_i impossible
    exact (impossible _ rfl).elim

end Yulang.Demand.Interface.Dag
