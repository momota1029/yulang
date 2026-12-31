import Yulang.DemandProbeBounds

/-!
# Symbolic decisions for a lambda at one or many use sites

A successful translation needs one unknown computation for the lambda
input. A table limit permits only one batch of at most the requested
width. An unrestricted solve can split larger disjunctions. Neither
translation failure nor exceeding the table limit licenses rejection.
-/

namespace Yulang.Demand.Symbolic

open RecursiveEffects SignedStructural
open Inference (Comp)

structure Limits where
  forks : Nat
  maxPairs : Option Nat

variable {d : Nat} {K Op : Type} [DecidableEq K]
local notation "M" => model d K
local notation "V" => rowView d K
local notation "C" => Comp M
local notation "B" => Bound Unit C

def constraints (s : Op → Signature M K) (mode : Policy) (ctx : Locals C)
    (body : Expr Op K (Fin d)) (uses : Plan C) (budget : Nat) :
    Option (Circuit B × Nat) :=
  if directedIn ctx body then do
    let (goals, left) ← Plan.reify ctx uses budget
    project s mode ctx body (goals.subst fun c => arrowCircuit c.1) left
  else none

def within {α : Type} (limit : Nat) : Search Bool (Batch α) → Bool
  | .fail => true
  | .ok b => b.choices.isEmpty || b.clauses.length ≤ limit
  | .step _ => false

def decide (limit : Option Nat) (p : Circuit B) : Option Bool :=
  match probe p with
  | some b => some b
  | none =>
    let search := p.batches {}
    if limit.all (fun n => within n search) then
      some (Circuit.anyBatch (Batch.solve (.isolated Unit)) search)
    else none

def tryShared (s : Op → Signature M K) (mode : Policy) (limit : Limits) :
    Expr Op K (Fin d) → Locals C → Plan C → Option Bool
  | .lam body, ctx, uses => do
    let (p, _) ← constraints s mode ctx body uses limit.forks
    decide limit.maxPairs p
  | _, _, _ => none

variable {s : Op → Signature (model d K) K} {Γ : List (Binding (model d K) Op K (Fin d))}
  {ctx : Locals (Comp (model d K))} {mode : Policy} {body : Expr Op K (Fin d)}
  {uses : Plan (Comp (model d K))} {p : Circuit (Bound Unit (Comp (model d K)))}
  {budget rest : Nat}

private theorem uses_iff (h : Matches ctx Γ) {goals : Circuit C}
    (r : Plan.reify ctx uses budget = some (goals, rest)) (a b : C) :
    (goals.subst fun c => arrowCircuit c.1).Holds (Fits a b) ↔
      Plan.Holds (BindingLookup M V s (.mono (Comp.pure M (Comp.arrow M a b)) :: Γ)) uses := by
  rw [← Plan.reify_iff h r]
  apply Circuit.subst_iff
  intro t
  exact (arrowCircuit_iff a b t.1).trans (and_iff_left (row_bottom t.2)).symm

theorem constraints_iff (h : Matches ctx Γ)
    (r : constraints s mode ctx body uses budget = some (p, rest)) :
    (∃ a, Accept p a) ↔ Shared s Γ (.lam body) uses := by
  unfold constraints at r
  split at r <;> try contradiction
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists] at r
  rename_i eligible
  obtain ⟨goals, n, reified, projected⟩ := r
  constructor
  · rintro ⟨a, ok⟩
    obtain ⟨b, typed, sat⟩ := (project_iff h eligible projected a).mp ok
    exact ⟨_, .lam typed ⟨.refl _, row_refl _⟩, (uses_iff h reified a b).mp sat⟩
  · rintro ⟨w, typed, sat⟩
    obtain ⟨a, b, te, le⟩ := (Typing.lam_iff ..).mp typed
    exact ⟨a, (project_iff h eligible projected a).mpr
      ⟨b, te, (uses_iff h reified a b).mpr (narrow_close le sat)⟩⟩

theorem constraints_budget (r : constraints s mode ctx body uses budget = some (p, rest)) :
    rest ≤ budget := by
  unfold constraints at r
  split at r <;> try contradiction
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists] at r
  obtain ⟨_, _, reified, projected⟩ := r
  have := Plan.reify_budget reified
  have := project_budget projected
  omega

theorem solve_iff (q : Circuit B) :
    q.solve (.isolated Unit) = true ↔ ∃ a, Accept q a := by
  rw [Circuit.solve_iff]
  constructor
  · rintro ⟨v, _, sat⟩
    have eq : v = fun _ => v () := by funext i; cases i; rfl
    exact ⟨v (), by unfold Accept; rw [← eq]; exact sat⟩
  · rintro ⟨a, sat⟩
    exact ⟨fun _ => a, fun _ _ _ => ⟨.refl _, row_refl _⟩, sat⟩

theorem decide_iff {limit : Option Nat} {b : Bool} (h : decide limit p = some b) :
    b = true ↔ ∃ a, Accept p a := by
  unfold decide at h
  split at h
  · rename_i x hit
    cases h
    exact probe_iff hit
  · dsimp only at h
    split at h
    · cases h; exact solve_iff p
    · contradiction

theorem unlimited (q : Circuit B) :
    decide none q = some (q.solve (.isolated Unit)) := by
  unfold decide
  split
  · rename_i _ hit
    exact congrArg some (Bool.eq_iff_iff.mpr ((probe_iff hit).trans (solve_iff q).symm))
  · rfl

/-- A single arrow fixes the parameter immediately in compileWith.
Recompiling that body under an unknown would lose information. -/
def direct : Plan C → Bool
  | .done [(0, (.arrow .., _))] => true
  | _ => false

def method (s : Op → Signature M K) (mode : Policy) (limit : Limits) : Method s where
  tryShared x ctx uses := if direct uses then none else tryShared s mode limit x ctx uses
  exact := by
    intro x ctx uses b Γ h found
    split at found <;> try contradiction
    cases x <;> simp only [tryShared, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Prod.exists, reduceCtorEq] at found
    obtain ⟨_, _, r, hit⟩ := found
    exact (decide_iff hit).trans (constraints_iff h r)

end Yulang.Demand.Symbolic
