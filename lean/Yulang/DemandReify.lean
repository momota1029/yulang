import Yulang.DemandCircuit
import Yulang.DemandInterval

/-!
# A bounded translation of plans to constraints on monomorphic locals

The first n de Bruijn indices remain symbolic. Every outer use requires
a known monomorphic entry. Failure to reify leaves the plan undecided.
The budget is shared by all branches, including the children of a joint
plan. The single-local and indexed interfaces share the same traversal.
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

section Translation

variable {n : Nat} {α : Type} (slot : Fin n → Comp (model d K) → α)

private def reifyUse (ctx : Locals C) (u : Nat × C) : Option (Circuit α) :=
  if hi : u.1 < n then some (.atom (slot ⟨u.1, hi⟩ u.2))
  else ctx[u.1 - n]?.join.map fun x => if checkComp x u.2 then .yes else .no

private def reifyTrace (ctx : Locals C) : Trace C → Option (Circuit α)
  | [] => some .yes
  | [x] => reifyUse slot ctx x
  | x :: y :: xs => (reifyUse slot ctx x).bind fun p =>
      (reifyTrace ctx (y :: xs)).map fun q => .both p q

/-- Consume a unit immediately before opening a fork. The second child
receives only what the first child has left. -/
private def reifyWith (ctx : Locals C) : Plan C → Nat → Option (Circuit α × Nat)
  | .no, b => some (.no, b)
  | .done t, b => (reifyTrace slot ctx t).map fun q => (q, b)
  | .need _, _ => none
  | .joint p q, b =>
    (reifyWith ctx p b).bind fun l =>
      (reifyWith ctx q l.2).map fun r => (.both l.1 r.1, r.2)
  | .fork _, 0 => none
  | .fork f, b + 1 =>
    (reifyWith ctx (f true) b).bind fun l =>
      (reifyWith ctx (f false) l.2).map fun r => (.either l.1 r.1, r.2)

private def Correct (ctx : Locals C) (q : Circuit α) (goal : Env C → Prop) : Prop :=
  ∀ {Op : Type} (s : Op → Signature M K) (Γ : List (Binding M Op K (Fin d))),
    Matches ctx Γ → ∀ (v : Fin n → C) (R : α → Prop),
    (∀ i c, R (slot i c) ↔ Comp.le M (v i) c) →
    (q.Holds R ↔ goal (BindingLookup M V s (((List.ofFn v).map Binding.mono) ++ Γ)))

variable {slot}

private theorem use_spec {ctx : Locals C} {u : Nat × C} {q : Circuit α}
    (r : reifyUse slot ctx u = some q) :
    eitherCount q = 0 ∧ Correct slot ctx q (fun E => E u.1 u.2) := by
  obtain ⟨i, c⟩ := u
  simp only [reifyUse] at r
  split at r
  · rename_i hi
    cases r
    refine ⟨rfl, ?_⟩
    intro Op s Γ _ v R ok
    simp only [Circuit.Holds, BindingLookup]
    rw [List.getElem?_append_left (by simpa using hi), List.getElem?_map, List.getElem?_ofFn]
    simp [hi]
    exact ok _ _
  · rename_i hi
    obtain ⟨x, get, rfl⟩ := Option.map_eq_some_iff.mp r
    have known : ctx[i - n]? = some (some x) := by
      cases eq : ctx[i - n]? <;> simp [eq] at get ⊢
      exact get
    constructor
    · split <;> rfl
    · intro Op s Γ h v R _
      have found := h (i - n) x known
      simp only [BindingLookup]
      rw [List.getElem?_append_right (by simpa using Nat.le_of_not_gt hi),
        List.length_map, List.length_ofFn, found]
      split <;> rename_i ok <;> simp [Circuit.Holds, ← checkComp_iff, ok]

private theorem trace_spec {ctx : Locals C} {t : Trace C} {q : Circuit α}
    (r : reifyTrace slot ctx t = some q) :
    eitherCount q = 0 ∧ Correct slot ctx q (fun E => Covers E t) := by
  induction t generalizing q with
  | nil =>
    cases r
    exact ⟨rfl, by simp [Correct, Covers, Circuit.Holds]⟩
  | cons x xs ih =>
    cases xs with
    | nil =>
      obtain ⟨size, ok⟩ := use_spec (u := x) r
      refine ⟨size, ?_⟩
      intro Op s Γ h v R okSlot
      simp only [Covers, List.forall_mem_singleton]
      exact ok s Γ h v R okSlot
    | cons y ys =>
      rw [reifyTrace] at r
      obtain ⟨p, hp, rest⟩ := Option.bind_eq_some_iff.mp r
      obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp rest
      obtain ⟨np, left⟩ := use_spec hp
      obtain ⟨nq, right⟩ := ih hq
      refine ⟨by simp [eitherCount, np, nq], ?_⟩
      intro Op s Γ h v R okSlot
      dsimp only
      rw [Circuit.Holds, Covers, List.forall_mem_cons]
      exact and_congr (left s Γ h v R okSlot) (right s Γ h v R okSlot)

private theorem reify_spec {ctx : Locals C} {p : Plan C} {budget : Nat}
    {q : Circuit α} {rest : Nat} (r : reifyWith slot ctx p budget = some (q, rest)) :
    eitherCount q + rest = budget ∧ Correct slot ctx q (fun E => Holds E p) := by
  induction p generalizing budget q rest with
  | no =>
    cases r
    exact ⟨Nat.zero_add _, fun _ _ _ _ _ _ => Iff.rfl⟩
  | need => cases r
  | done t =>
    rw [reifyWith] at r
    obtain ⟨u, hu, eq⟩ := Option.map_eq_some_iff.mp r
    cases eq
    obtain ⟨count, ok⟩ := trace_spec hu
    exact ⟨by simp [count], ok⟩
  | joint p₁ p₂ ih₁ ih₂ =>
    rw [reifyWith] at r
    obtain ⟨⟨l, mid⟩, hl, tail⟩ := Option.bind_eq_some_iff.mp r
    obtain ⟨⟨u, last⟩, hu, eq⟩ := Option.map_eq_some_iff.mp tail
    cases eq
    obtain ⟨nl, left⟩ := ih₁ hl
    obtain ⟨nu, right⟩ := ih₂ hu
    refine ⟨by simp only [eitherCount]; omega, ?_⟩
    intro Op s Γ h v R okSlot
    simp only [Circuit.Holds, joint_iff]
    exact and_congr (left s Γ h v R okSlot) (right s Γ h v R okSlot)
  | fork f ih =>
    cases budget with
    | zero => cases r
    | succ b =>
      rw [reifyWith] at r
      obtain ⟨⟨l, mid⟩, hl, tail⟩ := Option.bind_eq_some_iff.mp r
      obtain ⟨⟨u, last⟩, hu, eq⟩ := Option.map_eq_some_iff.mp tail
      cases eq
      obtain ⟨nl, left⟩ := ih true hl
      obtain ⟨nu, right⟩ := ih false hu
      refine ⟨by simp only [eitherCount]; omega, ?_⟩
      intro Op s Γ h v R okSlot
      simp only [Circuit.Holds, fork_iff]
      exact or_congr (left s Γ h v R okSlot) (right s Γ h v R okSlot)

end Translation

/-- Reify one local with its computation as the only atom payload. -/
def reify (ctx : Locals C) : Plan C → Nat → Option (Circuit C × Nat) :=
  reifyWith (n := 1) (fun _ c => c) ctx

theorem reify_budget {ctx : Locals C} {p : Plan C} {budget : Nat}
    {q : Circuit C} {rest : Nat} (r : reify ctx p budget = some (q, rest)) :
    eitherCount q + rest = budget :=
  (reify_spec (slot := fun (_ : Fin 1) c => c) r).1

theorem reify_iff {Op : Type} {s : Op → Signature M K}
    {Γ : List (Binding M Op K (Fin d))} {ctx : Locals C} {p : Plan C}
    {budget : Nat} {q : Circuit C} {rest : Nat} (h : Matches ctx Γ)
    (r : reify ctx p budget = some (q, rest)) (a : C) :
    q.Holds (Comp.le M a) ↔ Holds (BindingLookup M V s (.mono a :: Γ)) p := by
  have ok := (reify_spec (slot := fun (_ : Fin 1) c => c) r).2
    s Γ h (fun _ => a) (Comp.le M a) (fun _ _ => Iff.rfl)
  simpa only [List.ofFn_succ, List.ofFn_zero, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append] using ok

/-- Each occurrence of one of the first n locals constrains its own slot.
The outer table starts at de Bruijn index n, including when n is zero. -/
def reifyMany (n : Nat) (ctx : Locals C) :
    Plan C → Nat → Option (Circuit (Bound (Fin n) C) × Nat) :=
  reifyWith (n := n) Bound.hi ctx

theorem reifyMany_budget {n : Nat} {ctx : Locals C} {p : Plan C} {budget : Nat}
    {q : Circuit (Bound (Fin n) C)} {rest : Nat}
    (r : reifyMany n ctx p budget = some (q, rest)) :
    eitherCount q + rest = budget :=
  (reify_spec (slot := Bound.hi) r).1

theorem reifyMany_iff {Op : Type} {s : Op → Signature M K}
    {Γ : List (Binding M Op K (Fin d))} {n : Nat} {ctx : Locals C} {p : Plan C}
    {budget : Nat} {q : Circuit (Bound (Fin n) C)} {rest : Nat} (h : Matches ctx Γ)
    (r : reifyMany n ctx p budget = some (q, rest)) (v : Fin n → C) :
    q.Holds (Bound.Holds v) ↔
      Holds (BindingLookup M V s (((List.ofFn v).map Binding.mono) ++ Γ)) p :=
  (reify_spec (slot := Bound.hi) r).2 s Γ h v (Bound.Holds v) (fun _ _ => Iff.rfl)

end Yulang.Demand.Plan
