import Fresh.EffectRoleRequirements

/-! Inputs for scalar actions may contain unresolved role uses. Keep
    the source judgment separate from the cached plan, including on
    failure. The same catalog and prerequisites serve a tail caller. -/
namespace Fresh.Interval.UnionFlow
open Fresh.Effect.Branch.Method (Source Plan)
open Fresh.Effect.Branch.Method.Mixed (Catalog Chain)
variable {n : Nat}

namespace Tail
structure Roles (n : Nat) where
  catalog : Catalog n := ⟨fun _ => 0,fun _ _ => [],fun _ => 0,fun _ _ => none⟩
  needs : Components.Graph := []

end Tail

inductive ActionInput (n : Nat) where
  | plain (x : Source n)
  | mixed (roles : Tail.Roles n) (x : Chain n)

namespace ActionInput

def lower : ActionInput n → Option (Plan n)
  | .plain x => x.lower
  | .mixed w x => x.lower (w.catalog.indexed w.needs)

def Typing : ActionInput n → Plan n → Prop
  | .plain x,p => x.Typing p
  | .mixed w x,p => x.Typing w.catalog p ∧ x.Supported w.catalog w.needs

theorem exact (x : ActionInput n) (p) : x.lower = some p ↔ x.Typing p := by
  cases x with
  | plain x => exact x.exact p
  | mixed w x => rw [lower,Catalog.indexed_eq,Chain.lower_iff,Chain.exact,Typing]

theorem expansion {x : ActionInput n} {p} (ok : x.Typing p) :
    p.expanded.Typing {} p.summary := by
  cases x with
  | plain => exact Source.expansion ok
  | mixed => exact Chain.expansion ok.1

end ActionInput
end Fresh.Interval.UnionFlow
