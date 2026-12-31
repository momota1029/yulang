import Yulang.DemandPlan
import Yulang.DemandApply

/-!
# Binding constraints without unfolding sibling choices

An entry in the local table is a known monomorphic computation. Looking
up such an argument eliminates the application witness by contravariance.
-/
namespace Yulang.Demand

open RecursiveEffects SignedStructural
open Inference (Comp)

variable {d : Nat} {K Op : Type} [DecidableEq K]
local notation "M" => model d K
local notation "V" => rowView d K
local notation "C" => Comp M

abbrev Locals (α : Type) := List (Option α)

def Matches (ctx : Locals C) (Γ : List (Binding M Op K (Fin d))) : Prop :=
  ∀ (i : Nat) (a : C), ctx[i]? = some (some a) → Γ[i]? = some (.mono a)

variable {s : Op → Signature (model d K) K}
  {Γ : List (Binding (model d K) Op K (Fin d))}
  {ctx : Locals (Comp (model d K))} {a c : Comp (model d K)}
  {x f e : Expr Op K (Fin d)}

omit [DecidableEq K] in
theorem Matches.any (h : Matches ctx Γ) (b) : Matches (none :: ctx) (b :: Γ) := by
  rintro (_ | i) a found
  · simp at found
  · exact h i a found

omit [DecidableEq K] in
theorem Matches.known (h : Matches ctx Γ) (a) :
    Matches (some a :: ctx) (.mono a :: Γ) := by
  rintro (_ | i) b found
  · simp at found; subst b; rfl
  · exact h i b found

def argument (s : Op → Signature M K) (ctx : Locals C) (x : Expr Op K (Fin d)) : Option C :=
  match x with
  | .var i => ctx[i]?.join
  | _ => principal s x

theorem argument_exact (h : Matches ctx Γ) (bound : argument s ctx x = some a) :
    Typing M V s Γ x c ↔ Typing M V s Γ x a ∧ Comp.le M a c := by
  unfold argument at bound
  split at bound
  · rename_i i
    have atIndex : ctx[i]? = some (some a) := by
      cases hi : ctx[i]? <;> simp [hi] at bound ⊢
      exact bound
    have found := h i a atIndex
    constructor
    · intro hx
      obtain ⟨v, eq, hv⟩ := (Typing.var_iff ..).mp hx
      rw [found] at eq
      cases eq
      exact ⟨.var found (.mono ⟨.refl _, row_refl _⟩), (BindingTyping.mono_iff ..).mp hv⟩
    · exact fun ok => widen ok.1 ok.2
  · exact principal_exact bound Γ c

private def domain : Ty d K → Option C
  | .arrow t r _ _ => some (t, r)
  | _ => none

/-- Either a least possible argument or a greatest admissible domain
can witness the application. Both residual checks are still necessary. -/
def pivot (s : Op → Signature M K) (ctx : Locals C) (f x : Expr Op K (Fin d)) : Option C :=
  match argument s ctx x with
  | some a => some a
  | none => (argument s ctx f).bind fun p => domain p.1

theorem known_app (h : Matches ctx Γ) (bound : pivot s ctx f x = some a) :
    Typing M V s Γ (.app f x) c ↔
    Typing M V s Γ f (Comp.arrow M a c, c.2) ∧ Typing M V s Γ x a := by
  rw [app_iff]
  refine ⟨?_, fun ok => ⟨a, ok⟩⟩
  rintro ⟨b, hf, hx⟩
  unfold pivot at bound
  split at bound
  · rename_i arg
    cases bound
    obtain ⟨tx, le⟩ := (argument_exact h arg).mp hx
    exact ⟨widen hf ⟨.arrow le.1 le.2 (.refl _) (row_refl _), row_refl _⟩, tx⟩
  · obtain ⟨⟨t, r⟩, eq, dom⟩ := Option.bind_eq_some_iff.mp bound
    obtain ⟨u, out, rfl, rfl⟩ : ∃ u v : C, t = Comp.arrow M u v ∧ u = a := by
      change domain t = some a at dom
      cases t <;> simp only [domain] at dom <;> try contradiction
      rename_i i ri o ro
      exact ⟨(i, ri), (o, ro), rfl, Option.some.inj dom⟩
    obtain ⟨tf, le⟩ := (argument_exact h eq).mp hf
    obtain ⟨ba, outLe⟩ := arrowBounds (p := u) (q := out) (a := b) (b := c) le.1
    exact ⟨widen tf ⟨.arrow (.refl _) (row_refl _) outLe.1 outLe.2, le.2⟩, widen hx ba⟩

namespace Plan

def under (a : C) (body : Plan C) := body.restrict (checkComp a)

@[simp] theorem under_iff (a : C) (body : Plan C) :
    Holds (BindingLookup M V s Γ) (under a body) ↔
      Holds (BindingLookup M V s (.mono a :: Γ)) body := by
  rw [under, lookup_push]
  exact restrict_iff _ _ (fun b => (checkComp_iff ..).trans (BindingTyping.mono_iff ..).symm) _

def applyTo (body : Plan C) (arg : C → Plan C) : Plan C :=
  body.bindUses fun ds =>
    match lower ds with
    | some a => arg a
    | none => .need arg

theorem applyTo_iff {body : Plan C} {arg : C → Plan C}
    (he : ∀ a, Holds (BindingLookup M V s (.mono a :: Γ)) body ↔ Typing M V s (.mono a :: Γ) e c)
    (hx : ∀ a, Holds (BindingLookup M V s Γ) (arg a) ↔ Typing M V s Γ x a) :
    Holds (BindingLookup M V s Γ) (body.applyTo arg) ↔ Typing M V s Γ (.app (.lam e) x) c := by
  rw [applyTo, bindUses_iff, ← sat_applyBody (body := body.erase)
    (arg := fun a => (arg a).erase) he hx, applyBody]
  have eq (ds : List C) :
      (match lower ds with | some b => arg b | none => Plan.need arg).erase =
      (match lower ds with | some b => (arg b).erase | none => pick fun a => (arg a).erase) := by
    cases lower ds <;> rfl
  simp only [eq]
  rfl

def atLet (mode : Policy) (val : Bool) (r : Directed.Row d K) (rhs : C → Plan C)
    (body : Plan C) : Plan C :=
  body.bindUses fun ds => someOf (every rhs) (schedule val r (mode.select ds))

theorem atLet_iff (mode : Policy) {rhs : C → Plan C} {body : Plan C}
    (hx : ∀ a, Holds (BindingLookup M V s Γ) (rhs a) ↔ Typing M V s Γ x a)
    (he : ∀ b, Holds (BindingLookup M V s (b :: Γ)) body ↔ Typing M V s (b :: Γ) e c) :
    Holds (BindingLookup M V s Γ) (atLet mode x.isValue c.2 rhs body) ↔
      Typing M V s Γ (.letE x e) c := by
  unfold atLet
  rw [bindUses_iff, ← sat_discharge mode (body := body.erase)
    (rhs := fun a => (rhs a).erase) hx he]
  unfold discharge
  rw [sat_plug, sat_plug]
  refine exists_congr fun t => and_congr_right fun _ => and_congr_right fun _ => ?_
  exact (someOf_iff _ _ (E := BindingLookup M V s Γ)).trans
    ((exists_congr fun _ => and_congr_right fun _ => every_iff _ _).trans (sat_plans ..).symm)

end Plan
end Yulang.Demand
