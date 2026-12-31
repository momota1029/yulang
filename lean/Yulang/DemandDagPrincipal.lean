import Yulang.DemandDagInstantiation
import Yulang.DemandDagTotal

/-!
# A total answer for a shared conjunction of negative demands

Once the body builds, its own arena size suffices to discharge the
guard. Once the uses reify to a negative conjunction, a single vector
of positive inputs suffices for every goal. The answer is independent
of the pair limit and is equivalent to shared typing.
-/

namespace Yulang.Demand.Interface.Dag

open RecursiveEffects SignedStructural
open Inference (Comp)

variable {d k : Nat} {K Op : Type} [DecidableEq K]
  {s : Op → Signature (model d K) K} {ctx : Locals (Comp (model d K))}
  {x : Expr Op K (Fin d)} {a : Arena k d K} {p : Form (Fin k ⊕ Nat) d K}
  {g : Graph k d K} {Γ : List (Binding (model d K) Op K (Fin d))}
  {uses : Plan (Comp (model d K))} {q : Circuit (Comp (model d K))}
  {budget rest : Nat}

theorem build_pack (hit : build s (start k ctx) .empty x = some (a, p)) :
    ∃ g, pack a p = some g ∧ Represents s ctx x g := by
  have built := build_exact Arena.valid_empty (start_safe k ctx) hit
  obtain ⟨g, done⟩ := pack_total built.valid (build_earlier hit).2 (build_ready hit)
  exact ⟨g, done, pack_exact hit done⟩

theorem Represents.choose_total_polar (ok : Represents s ctx x g) (h : AllOf Negative q) :
    ∃ w goals ans, (∀ i, Positive (w i)) ∧ AllOf Negative goals ∧
      collect (q.subst (Spine.describe k (Nat.le_refl k))) = some (w, goals) ∧
      g.fixed w goals = some ans ∧
      ∀ cap, g.choose cap (q.subst (Spine.describe k (Nat.le_refl k))) = some ans := by
  obtain ⟨w, goals, pos, neg, collected, route⟩ := g.choose_polar
    (h.subst (polar_describe k (Nat.le_refl k)))
  obtain ⟨ans, fixed⟩ := ok.fixed_total w goals
  exact ⟨w, goals, ans, pos, neg, collected, fixed, fun cap => (route cap).trans fixed⟩

theorem principal (hit : build s (start k ctx) .empty x = some (a, p))
    (hs : Signatures s x) (hc : PositiveContext ctx) (known : Matches ctx Γ)
    (r : Plan.reify ctx uses budget = some (q, rest)) (h : AllOf Negative q) :
    ∃ g w goals ans, pack a p = some g ∧ DirectedGraph g ∧
      (∀ i, Positive (w i)) ∧ AllOf Negative goals ∧ g.fixed w goals = some ans ∧
      (∀ cap, g.choose cap (q.subst (Spine.describe k (Nat.le_refl k))) = some ans) ∧
      (ans = true ↔ Shared s Γ (Spine.lams k x) uses) := by
  obtain ⟨g, done, ok⟩ := build_pack hit
  obtain ⟨w, goals, ans, pos, neg, _, fixed, choose⟩ := ok.choose_total_polar h
  exact ⟨g, w, goals, ans, done, pack_direction hc hs hit done, pos, neg, fixed, choose,
    (ok.choose_iff known (choose none)).trans (feasible_iff known r)⟩

theorem Summary.many_total_polar (f : Summary s x ctx) (h : AllOf Negative q) :
    ∃ ans, ∀ cap, f.many cap q = some ans := by
  obtain ⟨_, _, ok⟩ := f.exact
  obtain ⟨_, _, ans, _, _, _, _, answer⟩ := ok.choose_total_polar h
  exact ⟨ans, answer⟩

theorem Summary.single_total_polar (f : Summary s x ctx) {c : Comp (model d K)}
    (h : Negative c) : ∃ ans, ∀ cap, f.single cap c = some ans := by
  cases found : peel f.arity c with
  | none =>
    obtain ⟨ans, answer⟩ := f.many_total_polar (q := .atom c) h
    exact ⟨ans, fun cap => by simpa only [single, found] using answer cap⟩
  | some pair =>
    obtain ⟨_, _, ok⟩ := f.exact
    obtain ⟨ans, fixed⟩ := ok.fixed_total pair.1 (.atom pair.2)
    exact ⟨ans, fun _ => by simpa only [single, found] using fixed⟩

/-- The public dispatcher also takes a direct path for single targets.
Both routes give the same answer for every pair limit. -/
theorem Summary.check_total_polar (f : Summary s x ctx) (known : Matches ctx Γ)
    (r : Plan.reify ctx uses budget = some (q, rest)) (h : AllOf Negative q) :
    ∃ ans, (∀ cap, f.check ⟨budget, cap⟩ uses = some ans) ∧
      (ans = true ↔ Shared s Γ (.lam x) uses) := by
  suffices ∃ ans, ∀ cap, f.check ⟨budget, cap⟩ uses = some ans by
    obtain ⟨ans, all⟩ := this
    exact ⟨ans, all, check_exact known (all none)⟩
  obtain ⟨ans, many⟩ := f.many_total_polar h
  simp only [check, r, Option.bind_eq_bind, Option.bind_some]
  cases q with
  | atom c => exact f.single_total_polar h
  | _ => exact ⟨ans, many⟩

end Yulang.Demand.Interface.Dag
