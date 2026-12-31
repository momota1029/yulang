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

structure Method (s : Op → Signature M K) where
  tryShared : Expr Op K (Fin d) → Locals C → Plan C → Option Bool
  exact : ∀ {x ctx uses b Γ}, Matches ctx Γ → tryShared x ctx uses = some b →
    (b = true ↔ Shared s Γ x uses)

namespace Method

variable {s : Op → Signature (model d K) K} {Γ : List (Binding (model d K) Op K (Fin d))}
  {ctx : Locals (Comp (model d K))} {e x : Expr Op K (Fin d)} {c : Comp (model d K)}

def skip (s : Op → Signature M K) : Method s where
  tryShared _ _ _ := none
  exact := by intros; contradiction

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
