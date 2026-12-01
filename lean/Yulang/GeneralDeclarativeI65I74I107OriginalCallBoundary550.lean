import Yulang.GeneralDeclarativeI65I74I107DeclaredK2Boundary550
import Yulang.GeneralDeclarativeI65I74G21AuthoredKindInput535
import Yulang.GeneralDeclarativeI65I74SourceSupply522
import Yulang.GeneralDeclarativeI65I74RefPositionEntry441

namespace Yulang.I107FixedGoals550
open GeneralDeclarativeI65 (State Request Model Fits visible)
open GeneralDeclarativeI65.I72 (Event SourcePrimitives SourceTrace)
open GeneralDeclarativeI65.I72.Checker408 (Problem Result)
open CommonRecursiveNominalIntervals (Endpoint)
open GeneralDeclarations (Declaration)
open Yulang.G21OriginalKind535 (OriginalKindWire OriginalKindInput)

/-- Local positive K2 certificates. Extra edges from the raw carrier still
require a source producer; they cannot add back a nominal unused edge.
No converse or cross-model choice of a return path is in this contract. -/
structure PositiveK2Boundary (s : State) where
  extraOriginal : Endpoint Nat → Endpoint Nat → Prop
  extraOrdinary : ∀ a b, extraOriginal a b → ∃ t, a = .ordinary t
  check : Endpoint Nat → Bool
  noReturn : ∀ a, check a = true → ∀ m : Model, Fits s m →
    ¬ DeclaredStrictReturn s.modes m.assignment extraOriginal a

/-- The old entry supplies the election of the original declaration, not a
proof of its G20 windows or of its G21 argument positions. -/
def OldOriginalSelected (localRules : SourcePrimitives) (p : Problem) (r : Result) (ordinal : Nat) : Prop :=
  ∃ (d : Declaration) (e : Event p.state p.root),
    (visible p.state.core p.root)[ordinal]? = some d ∧ e.frame.decl = d ∧
    Nonempty (SourceTrace localRules p.state p.root r.tree (some e)) ∧
    ∃ children, r.verdict = .selected (.node d.id children)

/-- This is intentionally a named input from older exact election/trace
work. It does not compare a single G20/G21 endpoint or declare a rejection. -/
structure OldElectionBoundary (localRules : SourcePrimitives) where
  accepts : Problem → Result → Nat → Bool
  exactSelection : ∀ p r i, accepts p r i = true ↔ OldOriginalSelected localRules p r i

/-- Coverage is for genuinely declared nominal positions, rather than
incorrectly asking ordinary sibling arguments for nominal proofs. -/
def declaredWindowOrdinals (s : State) (d : Declaration) : List Nat :=
  (List.range d.head.length).filter fun i =>
    match d.head[i]? with
    | some (.app key children) =>
      match GeneralDeclarativeWitnessConstructorModes357.readUse s.current.environment key children.length with
      | some u =>
        match u.mode with
        | .declared _ => true
        | _ => false
      | none => false
    | _ => false

end Yulang.I107FixedGoals550
