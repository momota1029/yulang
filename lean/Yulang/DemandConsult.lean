import Yulang.DemandLocal

/-!
# A checked decision at a monomorphic use

The supplier must admit one computation satisfying the entire consumer
plan. A decision is only valid if it holds for all environments matching
the known locals. A declined decision forces the unchanged continuation.
-/

namespace Yulang.Demand

open RecursiveEffects SignedStructural
open Inference (Comp)

variable {d : Nat} {K Op : Type} [DecidableEq K]
local notation "M" => model d K
local notation "V" => rowView d K
local notation "C" => Comp M

def Shared (s : Op → Signature M K) (Γ : List (Binding M Op K (Fin d)))
    (x : Expr Op K (Fin d)) (uses : Plan C) :=
  ∃ a, Typing M V s Γ x a ∧ Plan.Holds (BindingLookup M V s (.mono a :: Γ)) uses

/-- One preparation, many independent result types. A decision must
be valid in every matching completion of the captured environment. -/
structure Prepared (s : Op → Signature M K) (x : Expr Op K (Fin d)) (ctx : Locals C) where
  answer : C → Option Bool
  exact : ∀ {c b Γ}, Matches ctx Γ → answer c = some b →
    (b = true ↔ Typing M V s Γ x c)

structure Strategy (s : Op → Signature M K) where
  tryShared : Expr Op K (Fin d) → Locals C → Plan C → Option Bool
  exact : ∀ {x ctx uses b Γ}, Matches ctx Γ → tryShared x ctx uses = some b →
    (b = true ↔ Shared s Γ x uses)

structure Method (s : Op → Signature M K) extends Strategy s where
  prepare : ∀ x ctx, Option (Prepared s x ctx) := fun _ _ => none
  /-- The strategy at a fresh expression and the one for the remaining
  contiguous lambda prefix after the first strategy declined. -/
  routes : Option (Strategy s × Strategy s) := none

namespace Method

variable {s : Op → Signature (model d K) K} {Γ : List (Binding (model d K) Op K (Fin d))}
  {ctx : Locals (Comp (model d K))} {e x : Expr Op K (Fin d)} {c : Comp (model d K)}

/-- A failed whole-prefix check covers its suffixes. Restore the
normal strategy at the first non-lambda body. -/
def afterPrefix (m : Method s) (x : Expr Op K (Fin d)) : Method s :=
  match m.routes with
  | none => m
  | some (fresh, rest) =>
    {m with toStrategy := match x with | .lam _ => rest | _ => fresh}

def skip (s : Op → Signature M K) : Method s where
  tryShared _ _ _ := none
  exact := by intros; contradiction

/-- Take the already prepared value as an explicit argument.
Returning a function from a match on m.prepare would allow eta
expansion to move the preparation inside each invocation. -/
def reuse (prepared : Option (Prepared s x ctx))
    (fallback : C → Plan C) (a : C) : Plan C :=
  match prepared with
  | none => fallback a
  | some f => match f.answer a with
    | some b => .guard b
    | none => fallback a

theorem reuse_iff (m : Method s) (h : Matches ctx Γ) {fallback : C → Plan C}
    (old : ∀ a, Plan.Holds (BindingLookup M V s Γ) (fallback a) ↔ Typing M V s Γ x a) :
    ∀ a, Plan.Holds (BindingLookup M V s Γ) (reuse (m.prepare x ctx) fallback a) ↔ Typing M V s Γ x a := by
  intro a
  unfold reuse
  cases m.prepare x ctx with
  | none => exact old _
  | some f =>
    cases hit : f.answer a with
    | none => simpa only [hit] using old a
    | some b => simp only [hit, Plan.guard_iff, f.exact h hit]

def consult (m : Method s) (x : Expr Op K (Fin d)) (ctx : Locals C) (uses : Plan C)
    (fallback : Unit → Plan C) : Plan C :=
  match m.tryShared x ctx uses with
  | some b => .guard b
  | none => fallback ()

theorem consult_iff (m : Method s) (h : Matches ctx Γ) {uses : Plan C}
    {fallback : Unit → Plan C} {P : Prop} (spec : Shared s Γ x uses ↔ P)
    (old : Plan.Holds (BindingLookup M V s Γ) (fallback ()) ↔ P) :
    Plan.Holds (BindingLookup M V s Γ) (m.consult x ctx uses fallback) ↔ P := by
  unfold consult
  split
  · rename_i _ decision
    rw [Plan.guard_iff, m.exact h decision, spec]
  · exact old

theorem target : Shared s Γ x (.require 0 c) ↔ Typing M V s Γ x c := by
  simp only [Shared, Plan.require_iff, lookup_push, push, BindingTyping.mono_iff]
  exact ⟨fun ⟨_, typed, le⟩ => widen typed le, fun typed => ⟨_, typed, .refl _, row_refl _⟩⟩

theorem application {uses : Plan C}
    (body : ∀ a, Plan.Holds (BindingLookup M V s (.mono a :: Γ)) uses ↔
      Typing M V s (.mono a :: Γ) e c) :
    Shared s Γ x uses ↔ Typing M V s Γ (.app (.lam e) x) c := by
  rw [Shared, app_iff]
  refine exists_congr fun a => ?_
  rw [and_comm, body]
  refine and_congr (Iff.symm ?_) Iff.rfl
  apply direct_lam
  intro p q le h
  exact (body p).mp (narrow_close le ((body q).mpr h))

end Method
end Yulang.Demand
