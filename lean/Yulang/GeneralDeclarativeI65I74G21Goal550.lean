import Yulang.GeneralDeclarativeI65I74I107OriginalCallBoundary550
import Yulang.GeneralDeclarativeI65I74G21WholeKindTape535

namespace Yulang.I107FixedGoals550
open GeneralDeclarativeI65 (State Request Fits visible)
open GeneralDeclarativeI65.I72 (SourcePrimitives)
open GeneralDeclarativeI65.I72.Checker408 (Problem Result)
open GeneralDeclarativeI65.I72.SourceSupport502 (SourceSupply522)
open GeneralDeclarationPatterns (Pattern)
open GeneralDeclarations (Declaration)
open CommonRecursiveNominalIntervals (Endpoint Argument)
open Yulang.G21OriginalKind535
open GeneralDeclarativeWitnessFullIntervals357 (ContextDerivesArgument rowPart)
open CommonRecursiveNominalIntervals (childContext effectiveParameter)

/-- The upstream layer provides *one* declared position's original pattern
lowering, with an independently authenticated comparison wire. Neither
candidate election, whole argument ordering, nor output validity is supplied. -/
structure G21SlotSupply where
  written : State → (Nat × Nat) → Pattern → Site →
    Argument Nat → Argument Nat → List Nat → Prop
  test : State → (Nat × Nat) → Pattern → Site →
    Argument Nat → Argument Nat → List Nat → Bool
  exact : ∀ s loc raw st a b wire, test s loc raw st a b wire = true ↔ written s loc raw st a b wire
  semantics : ∀ s loc raw st a b wire, written s loc raw st a b wire →
    ∀ m, Fits s m →
      ContextDerivesArgument s.modes m.assignment
        (childContext false st.parameter) (effectiveParameter false st.parameter) a b

structure G21Cell where
  physical : InputKindCell
  payloads : List (List Nat)

def ActualLocalPosition21 (s : State) (q : Request) (candidate : Nat)
    (K : PositiveK2Boundary s) (U : G21SlotSupply) (c : G21Cell) : Prop :=
  ∃ (a : OriginalKindInput s q (c.physical.wire candidate)) (key : Nat) (children : List Pattern),
    a.written = .app key children ∧
    K.check a.left.endpoint = true ∧ K.check a.right.endpoint = true ∧
    (∃ ps, s.modes[key]? = some ps ∧ ps.length = children.length) ∧
    actualArity key children.length a.left.endpoint = true ∧
    actualArity key children.length a.right.endpoint = true ∧
    c.physical.kinds.map Site.ordinal = List.range children.length ∧
    c.payloads.length = children.length ∧
    ∀ st ∈ c.physical.kinds, ∃ raw x y wire,
      Nonempty (ModeEvidence s.current.environment s.modes key children.length st) ∧
      children[st.ordinal]? = some raw ∧
      atPosition key st.ordinal a.left.endpoint = some x ∧
      atPosition key st.ordinal a.right.endpoint = some y ∧
      physicalKind x = st.parameter.kind ∧ physicalKind y = st.parameter.kind ∧
      c.payloads[st.ordinal]? = some wire ∧
      U.written s (c.physical.ordinal,st.ordinal) raw st x y wire

def G21AuthenticSelected (rules : SourcePrimitives) (p : Problem) (r : Result)
    (K : PositiveK2Boundary p.state.core) (U : G21SlotSupply)
    (candidate : Nat) (tape : List G21Cell) : Prop :=
  OldOriginalSelected rules p r candidate ∧
  ∃ d : Declaration, (visible p.state.core p.root)[candidate]? = some d ∧
    d.head.length = p.root.demand.arguments.length ∧
    tape.map (fun c => c.physical.ordinal) = declaredWindowOrdinals p.state.core d ∧
    tape ≠ [] ∧
    ∀ c ∈ tape, ActualLocalPosition21 p.state.core p.root candidate K U c

abbrev G21FiniteChecker (rules : SourcePrimitives) :=
  (p : Problem) → Result → PositiveK2Boundary p.state.core →
    G21SlotSupply → OldElectionBoundary rules → Nat → List G21Cell → Bool

/-- I-107 fixed target. Code authenticates every actual written argument
ordinal and every declared kind position, including rigid/compound payload
receipts; actual selection and spec-based local positive K2 facts are carried
by named earlier inputs. False is a certificate failure, not a new reject. -/
def G21Goal : Prop :=
  SourceSupply522 →
    ∀ rules, ∃ check : G21FiniteChecker rules,
      ∀ p r K U old candidate tape,
        check p r K U old candidate tape = true ↔ G21AuthenticSelected rules p r K U candidate tape

end Yulang.I107FixedGoals550
