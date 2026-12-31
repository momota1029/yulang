import Yulang.DemandDagOrder
import Yulang.DemandProjectForm

/-!
# Use a shared computation at a new consumer

Discharge the body guard once. It dominates every consumer, so each
consumer can start with its assumptions. The final state from checking
one consumer is never passed to an independent consumer.
-/
namespace Yulang.Demand.Interface.Dag

open RecursiveEffects SignedStructural
open Inference (Comp)

variable {d k : Nat} {K Op : Type}
local notation "M" => model d K
local notation "V" => rowView d K
local notation "C" => Comp M
local notation "E" => Expr Op K (Fin d)
local notation "X" => Fin k ⊕ Nat
local notation "F" => Form (Fin k ⊕ Nat) d K

structure Graph (k d : Nat) (K : Type) where
  arena : Arena k d K
  port : Port (Fin k ⊕ Nat) d K
  guard : Circuit (Test (Fin k) d K)
  assumed : Seen d K
  guardWork : Nat

local notation "G" => Arena k d K

variable [DecidableEq K]
variable {s : Op → Signature (model d K) K} {Γ : List (Binding (model d K) Op K (Fin d))}
  {v : (Fin k ⊕ Nat) → Comp (model d K)} {p : Form (Fin k ⊕ Nat) d K}
  {x : Expr Op K (Fin d)} {a : Arena k d K}

local notation "I" => Fin k
local notation "Q" => Circuit (Test (Fin k) d K)
local notation "U" => Circuit (Test (Fin k ⊕ Nat) d K)
local notation "H" => Graph k d K

def inputs (v : X → C) : Fin k → C := fun i => v (.inl i)

def pack (a : G) (p : F) : Option H := do
  let (guard, seen, work) ← discharge a.lookup a.size p.guard
  return ⟨a, p.port, guard, seen, work⟩

def Graph.project (g : H) (t : U) : Option (Q × Nat) := do
  let (r, _, work) ← walk (step g.arena.lookup g.arena.size) t g.assumed
  return (g.guard.conj r, work)

def Graph.result (g : H) (t : C) := g.project (g.port.test t)

def Graph.expand (g : H) (p : Circuit (Spine.Goal k C)) : U :=
  p.subst fun
    | .inl (i,c) => .atom (.lo (.inl i) c)
    | .inr c => g.port.test c

def Graph.goals (g : H) (q : Circuit C) : U :=
  g.expand (q.subst (Spine.describe k (Nat.le_refl k)))

def Graph.shared (g : H) (q : Circuit C) := g.project (g.goals q)

variable {ctx : Locals (Comp (model d K))} {g : Graph k d K}
  {j : Nat} {u : Circuit (Test (Fin k) d K)}

structure Represents (s : Op → Signature M K) (ctx : Locals C) (x : E) (g : H) : Prop where
  valid : g.arena.Valid
  size_le : g.arena.size ≤ Interface.Scale.visits x
  root : Earlier g.arena.size g.port
  earlier : ∀ i t, g.arena.lookup i = some t → Earlier i t
  assumptions : ∀ v, g.arena.Fits v → g.guard.Holds (Test.Holds (inputs v)) →
    g.assumed.Holds (fun i => v (.inr i))
  body : ∀ {Γ v}, Matches ctx Γ → g.arena.Fits v → ∀ t,
    Typing M V s (((List.ofFn (inputs v)).map Binding.mono) ++ Γ) x t ↔
      g.guard.Holds (Test.Holds (inputs v)) ∧ Comp.le M (g.port.read v) t

theorem pack_exact (h : build s (start k ctx) .empty x = some (a,p))
    (done : pack a p = some g) : Represents s ctx x g := by
  have built := build_exact Arena.valid_empty (start_safe k ctx) h
  obtain ⟨⟨guard, seen, work⟩, walked, eq⟩ := Option.bind_eq_some_iff.mp done
  cases eq
  refine ⟨built.valid, (build_start h).1, (build_earlier h).1, (build_earlier h).2, ?_, ?_⟩
  · intro v fits
    exact (walk_correct _ _ _ _ (step_correct fits a.size) p.guard _ _ _ _ walked
      (Seen.empty_holds _)).2
  · intro Γ v known fits t
    refine (built.exact fits (start_agrees v known) t).trans ?_
    exact and_congr (discharge_iff fits walked).symm Iff.rfl

theorem Represents.project_iff (ok : Represents s ctx x g) (fits : g.arena.Fits v)
    {t : U} (hit : g.project t = some (u,j)) :
    u.Holds (Test.Holds (inputs v)) ↔
      g.guard.Holds (Test.Holds (inputs v)) ∧ t.Holds (Test.Holds v) := by
  obtain ⟨⟨out, seen, work⟩, walked, eq⟩ := Option.bind_eq_some_iff.mp hit
  cases eq
  rw [Circuit.conj_iff]
  exact and_congr_right fun guard => (walk_correct _ _ _ _ (step_correct fits _) _ _ _ _ _
    walked (ok.assumptions v fits guard)).1

theorem Represents.result_iff (ok : Represents s ctx x g) (known : Matches ctx Γ)
    (w : I → C) {t : C} (hit : g.result t = some (u,j)) :
    u.Holds (Test.Holds w) ↔ Typing M V s (((List.ofFn w).map Binding.mono) ++ Γ) x t := by
  obtain ⟨v, fits, eq⟩ := ok.valid.total w
  change inputs v = w at eq
  rw [← eq, ok.body known fits, ok.project_iff fits hit, Port.test_iff]

omit [DecidableEq K] in
private theorem narrow (w : I → C) (q : Circuit (Spine.Goal k C)) {t b : C}
    (le : Comp.le M t b) : q.Holds (Spine.Fits w b) → q.Holds (Spine.Fits w t) := by
  apply Circuit.Holds_mono
  rintro (⟨i,c⟩ | c) h
  · exact h
  · exact ⟨.trans le.1 h.1, fun o ho => h.2 o (le.2 o ho)⟩

def Feasible (s : Op → Signature M K) (Γ : List (Binding M Op K (Fin d))) (x : E)
    (p : Circuit (Spine.Goal k C)) : Prop :=
  ∃ (w : I → C) (b : C), Typing M V s (((List.ofFn w).map Binding.mono) ++ Γ) x b ∧
    p.Holds (Spine.Fits w b)

theorem feasible_iff (known : Matches ctx Γ) {uses : Plan C} {budget rest : Nat} {q : Circuit C}
    (reify : Plan.reify ctx uses budget = some (q, rest)) :
    Feasible s Γ x (q.subst (Spine.describe k (Nat.le_refl k))) ↔
      Shared s Γ (Spine.lams k x) uses := by
  rw [Spine.shared_iff]
  exact exists_congr fun w => exists_congr fun b =>
    and_congr Iff.rfl (Spine.goals_iff known reify w b)

theorem Graph.expand_iff (g : H) (p : Circuit (Spine.Goal k C)) (v : X → C) :
    (g.expand p).Holds (Test.Holds v) ↔ p.Holds (Spine.Fits (inputs v) (g.port.read v)) := by
  apply Circuit.subst_iff
  rintro (⟨i,c⟩ | c)
  · rfl
  · exact Port.test_iff v g.port c

theorem Represents.feasible (ok : Represents s ctx x g) (known : Matches ctx Γ)
    {p : Circuit (Spine.Goal k C)} (hit : g.project (g.expand p) = some (u,j)) :
    (∃ w, u.Holds (Test.Holds w)) ↔ Feasible s Γ x p := by
  refine exists_congr fun w => ?_
  obtain ⟨v, fits, eq⟩ := ok.valid.total w
  change inputs v = w at eq
  rw [← eq, ok.project_iff fits hit, Graph.expand_iff]
  constructor
  · rintro ⟨guard, accepts⟩
    exact ⟨_, (ok.body known fits _).mpr ⟨guard, .refl _, row_refl _⟩, accepts⟩
  · rintro ⟨b, typed, used⟩
    obtain ⟨guard, le⟩ := (ok.body known fits b).mp typed
    exact ⟨guard, narrow _ _ le used⟩

theorem Represents.shared_iff (ok : Represents s ctx x g) (known : Matches ctx Γ)
    {uses : Plan C} {budget rest : Nat} {q : Circuit C}
    (reify : Plan.reify ctx uses budget = some (q, rest))
    (hit : g.shared q = some (u,j)) :
    (∃ w, u.Holds (Test.Holds w)) ↔ Shared s Γ (Spine.lams k x) uses :=
  (ok.feasible known hit).trans (feasible_iff known reify)

end Yulang.Demand.Interface.Dag
