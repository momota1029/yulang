import Yulang.GeneralDeclarativeWitnessFullIntervals357

namespace Yulang.I107FixedGoals550
open CommonDeclaredNominalInspection (Registry Parameter)
open CommonRecursiveNominalIntervals (Endpoint Argument Bounds)
open GeneralDeclarativeWitnessFullIntervals357 (ContextDerives)

abbrev Assignment550 := Nat → Core.PresenceGeneration.Comp CommonNominalFullCarrier.model

/-- Declared comparison is taken in both directions, not raw graph identity. -/
def DeclaredSame (table : Registry) (m : Assignment550) (first last : Endpoint Nat) : Prop :=
  ContextDerives table m false first last ∧ ContextDerives table m false last first

/-- A written nominal position is active only when the declaration uses it.
The actual child bounds, not a witness-provided replacement, are the targets. -/
inductive ActiveNativeChild (table : Registry) : Endpoint Nat → Endpoint Nat → Prop where
  | lower {key i : Nat} {ps : List Parameter} {xs : List (Argument Nat)} {p : Parameter} {a : Bounds (Endpoint Nat)} :
      table[key]? = some ps → ps[i]? = some p → p.kind = .value → p.variance ≠ .unused →
      xs[i]? = some (.inl a) → ActiveNativeChild table (.nominal key xs) a.lower
  | upper {key i : Nat} {ps : List Parameter} {xs : List (Argument Nat)} {p : Parameter} {a : Bounds (Endpoint Nat)} :
      table[key]? = some ps → ps[i]? = some p → p.kind = .value → p.variance ≠ .unused →
      xs[i]? = some (.inl a) → ActiveNativeChild table (.nominal key xs) a.upper

/-- A quotient path must contain a real structural step. Equality hops alone
cannot cause refusal. This predicate is about one assignment, not a policy
for mixing witnesses belonging to different fitting models. -/
inductive DeclaredQuotientPath (table : Registry) (m : Assignment550)
    (extraOriginal : Endpoint Nat → Endpoint Nat → Prop) :
    Bool → Endpoint Nat → Endpoint Nat → Prop where
  | nil (x) : DeclaredQuotientPath table m extraOriginal false x x
  | equiv {x y z strict} : DeclaredSame table m x y →
      DeclaredQuotientPath table m extraOriginal strict y z →
      DeclaredQuotientPath table m extraOriginal strict x z
  | structural {x y z strict} : ActiveNativeChild table x y ∨ extraOriginal x y →
      DeclaredQuotientPath table m extraOriginal strict y z →
      DeclaredQuotientPath table m extraOriginal true x z

def DeclaredStrictReturn (table : Registry) (m : Assignment550)
    (extraOriginal : Endpoint Nat → Endpoint Nat → Prop) (root : Endpoint Nat) : Prop :=
  DeclaredQuotientPath table m extraOriginal true root root

end Yulang.I107FixedGoals550
