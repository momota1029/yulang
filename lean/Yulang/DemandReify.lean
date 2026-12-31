import Yulang.DemandCircuit

/-!
# A bounded translation of plans to constraints on one local

Only the innermost monomorphic computation is left symbolic. Every use
of an outer binding requires a known monomorphic entry. Failure to reify
leaves the plan undecided. The budget is shared by all branches, including
the two children of a conjunction.
-/

namespace Yulang.Demand.Plan

open RecursiveEffects SignedStructural
open Inference (Comp)

variable {d : Nat} {K : Type} [DecidableEq K]
local notation "M" => model d K
local notation "V" => rowView d K
local notation "C" => Comp M

def eitherCount {α : Type} : Circuit α → Nat
  | .yes | .no | .atom _ => 0
  | .both p q => eitherCount p + eitherCount q
  | .either p q => 1 + eitherCount p + eitherCount q

private def reifyUse (ctx : Locals C) : Nat × C → Option (Circuit C)
  | (0, c) => some (.atom c)
  | (n + 1, c) =>
    ctx[n]?.join.map fun x => if checkComp x c then .yes else .no

private def reifyTrace (ctx : Locals C) : Trace C → Option (Circuit C)
  | [] => some .yes
  | [x] => reifyUse ctx x
  | x :: y :: xs => (reifyUse ctx x).bind fun p =>
      (reifyTrace ctx (y :: xs)).map fun q => .both p q

/-- Consume a unit immediately before opening a fork. The second child
receives only what the first child has left. -/
def reify (ctx : Locals C) : Plan C → Nat → Option (Circuit C × Nat)
  | .no, b => some (.no, b)
  | .done t, b => (reifyTrace ctx t).map fun q => (q, b)
  | .need _, _ => none
  | .joint p q, b =>
    (reify ctx p b).bind fun l =>
      (reify ctx q l.2).map fun r => (.both l.1 r.1, r.2)
  | .fork _, 0 => none
  | .fork f, b + 1 =>
    (reify ctx (f true) b).bind fun l =>
      (reify ctx (f false) l.2).map fun r => (.either l.1 r.1, r.2)

private theorem use_spec {ctx : Locals C} {u : Nat × C} {q : Circuit C}
    (r : reifyUse ctx u = some q) :
    eitherCount q = 0 ∧ ∀ {Op : Type} (s : Op → Signature M K)
      (Γ : List (Binding M Op K (Fin d))), Matches ctx Γ → ∀ a : C,
        q.Holds (Comp.le M a) ↔ BindingLookup M V s (.mono a :: Γ) u.1 u.2 := by
  obtain ⟨i, c⟩ := u
  cases i with
  | zero =>
    cases r
    refine ⟨rfl, ?_⟩
    intro Op s Γ _ a
    simp [Circuit.Holds, BindingLookup]
  | succ n =>
    rw [reifyUse] at r
    obtain ⟨x, get, rfl⟩ := Option.map_eq_some_iff.mp r
    have known : ctx[n]? = some (some x) := by
      cases hi : ctx[n]? <;> simp [hi] at get ⊢
      exact get
    constructor
    · split <;> rfl
    · intro Op s Γ h a
      have found := h n x known
      simp only [BindingLookup, List.getElem?_cons_succ, found, Option.some.injEq]
      split <;> rename_i ok <;> simp [Circuit.Holds, ← checkComp_iff, ok]

private theorem trace_spec {ctx : Locals C} {t : Trace C} {q : Circuit C}
    (r : reifyTrace ctx t = some q) :
    eitherCount q = 0 ∧ ∀ {Op : Type} (s : Op → Signature M K)
      (Γ : List (Binding M Op K (Fin d))), Matches ctx Γ → ∀ a : C,
        q.Holds (Comp.le M a) ↔ Covers (BindingLookup M V s (.mono a :: Γ)) t := by
  induction t generalizing q with
  | nil =>
    cases r
    exact ⟨rfl, by simp [Covers, Circuit.Holds]⟩
  | cons x xs ih =>
    cases xs with
    | nil =>
      obtain ⟨size, ok⟩ := use_spec (u := x) r
      refine ⟨size, ?_⟩
      intro Op s Γ h a
      rw [Covers, List.forall_mem_singleton]
      exact ok s Γ h a
    | cons y ys =>
      rw [reifyTrace] at r
      obtain ⟨p, hp, rest⟩ := Option.bind_eq_some_iff.mp r
      obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp rest
      obtain ⟨np, left⟩ := use_spec hp
      obtain ⟨nq, right⟩ := ih hq
      refine ⟨by simp [eitherCount, np, nq], ?_⟩
      intro Op s Γ h a
      rw [Circuit.Holds, Covers, List.forall_mem_cons]
      exact and_congr (left s Γ h a) (right s Γ h a)

private theorem reify_spec {ctx : Locals C} {p : Plan C} {budget : Nat}
    {q : Circuit C} {rest : Nat} (r : reify ctx p budget = some (q, rest)) :
    eitherCount q + rest = budget ∧ ∀ {Op : Type} (s : Op → Signature M K)
      (Γ : List (Binding M Op K (Fin d))), Matches ctx Γ → ∀ a : C,
        q.Holds (Comp.le M a) ↔ Holds (BindingLookup M V s (.mono a :: Γ)) p := by
  induction p generalizing budget q rest with
  | no =>
    cases r
    exact ⟨Nat.zero_add _, fun _ _ _ _ => Iff.rfl⟩
  | need => cases r
  | done t =>
    rw [reify] at r
    obtain ⟨u, hu, eq⟩ := Option.map_eq_some_iff.mp r
    cases eq
    obtain ⟨count, ok⟩ := trace_spec hu
    exact ⟨by simp [count], ok⟩
  | joint p₁ p₂ ih₁ ih₂ =>
    rw [reify] at r
    obtain ⟨⟨l, mid⟩, hl, tail⟩ := Option.bind_eq_some_iff.mp r
    obtain ⟨⟨u, last⟩, hu, eq⟩ := Option.map_eq_some_iff.mp tail
    cases eq
    obtain ⟨nl, left⟩ := ih₁ hl
    obtain ⟨nu, right⟩ := ih₂ hu
    refine ⟨by simp only [eitherCount]; omega, ?_⟩
    intro Op s Γ h a
    rw [Circuit.Holds, joint_iff]
    exact and_congr (left s Γ h a) (right s Γ h a)
  | fork f ih =>
    cases budget with
    | zero => cases r
    | succ b =>
      rw [reify] at r
      obtain ⟨⟨l, mid⟩, hl, tail⟩ := Option.bind_eq_some_iff.mp r
      obtain ⟨⟨u, last⟩, hu, eq⟩ := Option.map_eq_some_iff.mp tail
      cases eq
      obtain ⟨nl, left⟩ := ih true hl
      obtain ⟨nu, right⟩ := ih false hu
      refine ⟨by simp only [eitherCount]; omega, ?_⟩
      intro Op s Γ h a
      rw [Circuit.Holds, fork_iff]
      exact or_congr (left s Γ h a) (right s Γ h a)

theorem reify_budget {ctx : Locals C} {p : Plan C} {budget : Nat}
    {q : Circuit C} {rest : Nat} (r : reify ctx p budget = some (q, rest)) :
    eitherCount q + rest = budget :=
  (reify_spec r).1

theorem reify_iff {Op : Type} {s : Op → Signature M K}
    {Γ : List (Binding M Op K (Fin d))} {ctx : Locals C} {p : Plan C}
    {budget : Nat} {q : Circuit C} {rest : Nat} (h : Matches ctx Γ)
    (r : reify ctx p budget = some (q, rest)) (a : C) :
    q.Holds (Comp.le M a) ↔ Holds (BindingLookup M V s (.mono a :: Γ)) p :=
  (reify_spec r).2 s Γ h a

end Yulang.Demand.Plan
