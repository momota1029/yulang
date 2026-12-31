import Yulang.DemandDagFixed

/-!
# Choices of whole input assignments

An outer disjunction can choose separate witnesses. Within each
alternative a conjunction still requires a single assignment. If
there are further choices under that conjunction, leave them intact
for the symbolic solver instead of distributing the formula.
-/
namespace Yulang.Demand.Interface.Dag

open RecursiveEffects SignedStructural
open Inference (Comp)

variable {d k : Nat} {K Op : Type} [DecidableEq K]
local notation "M" => model d K
local notation "C" => Comp M
local notation "H" => Graph k d K
local notation "G" => Circuit (Spine.Goal k C)

variable {s : Op → Signature (model d K) K} {Γ : List (Binding (model d K) Op K (Fin d))}
  {ctx : Locals (Comp (model d K))} {x : Expr Op K (Fin d)} {g : Graph k d K}
  {ans : Bool} {cap : Option Nat} {p : Circuit (Spine.Goal k (Comp (model d K)))}

def decide (cap : Option Nat) (t : Circuit (Test (Fin k) d K)) :=
  match probe t with
  | some b => some b
  | none => solve cap t

theorem decide_iff {t : Circuit (Test (Fin k) d K)} (hit : decide cap t = some ans) :
    ans = true ↔ ∃ v, t.Holds (Test.Holds v) := by
  unfold decide at hit
  split at hit
  · rename_i _ ok
    cases hit
    exact probe_iff ok
  · exact solve_iff hit

def Graph.joint (g : H) (cap : Option Nat) (p : G) : Option Bool :=
  match collect p with
  | some (v,r) => g.fixed v r
  | none => do
    let (t, _) ← g.project (g.expand p)
    decide cap t

theorem Represents.joint_iff (spec : Represents s ctx x g) (known : Matches ctx Γ)
    (hit : g.joint cap p = some ans) : ans = true ↔ Feasible s Γ x p := by
  unfold Graph.joint at hit
  split at hit
  · rename_i v t picked
    exact (spec.fixed_iff known hit).trans (collect_feasible picked).symm
  · obtain ⟨⟨t, _⟩, done, ok⟩ := Option.bind_eq_some_iff.mp hit
    exact (decide_iff ok).trans (spec.feasible known done)

private def alternative (l : Option Bool) (r : Unit → Option Bool) : Option Bool :=
  match l with
  | some true => some true
  | some false => r ()
  | none => if r () == some true then some true else none

private theorem alternative_iff {l : Option Bool} {r : Unit → Option Bool} {a b : Prop}
    (left : ∀ {y}, l = some y → (y = true ↔ a))
    (right : ∀ {y}, r () = some y → (y = true ↔ b))
    (hit : alternative l r = some ans) : ans = true ↔ a ∨ b := by
  cases l with
  | none =>
    simp only [alternative, beq_iff_eq] at hit
    split at hit <;> try contradiction
    rename_i hr
    cases hit
    exact iff_of_true rfl (.inr ((right hr).mp rfl))
  | some x =>
    have h := left rfl
    cases x
    · exact (right hit).trans (or_iff_right (mt h.mpr Bool.false_ne_true)).symm
    · cases hit
      exact iff_of_true rfl (.inl (h.mp rfl))

def Graph.choose (g : H) (cap : Option Nat) : G → Option Bool
  | .either l r => alternative (g.choose cap l) (fun _ => g.choose cap r)
  | p => g.joint cap p

theorem Represents.choose_iff (spec : Represents s ctx x g) (known : Matches ctx Γ)
    (hit : g.choose cap p = some ans) : ans = true ↔ Feasible s Γ x p := by
  induction p generalizing ans with
  | either l r left right =>
    rw [Graph.choose] at hit
    refine (alternative_iff (fun h => left h) (fun h => right h) hit).trans ?_
    constructor
    · rintro (⟨v, b, t, h⟩ | ⟨v, b, t, h⟩)
      · exact ⟨v, b, t, .inl h⟩
      · exact ⟨v, b, t, .inr h⟩
    · rintro ⟨v, b, t, h⟩
      rcases h with h | h
      · exact .inl ⟨v, b, t, h⟩
      · exact .inr ⟨v, b, t, h⟩
  | _ => exact spec.joint_iff known hit

end Yulang.Demand.Interface.Dag
