import Yulang.GeneralDeclarativeI65I74I107OriginalCallBoundary550
import Yulang.GeneralDeclarativeI65I74G21OrderedKindTape535

namespace Yulang.I107FixedGoals550
open GeneralDeclarativeI65 (State Request Fits visible)
open GeneralDeclarativeI65.I72 (SourcePrimitives)
open GeneralDeclarativeI65.I72.Checker408 (Problem Result)
open GeneralDeclarativeI65.I72.SourceSupport502 (SourceSupply522)
open GeneralDeclarationPatterns (Pattern)
open GeneralDeclarations (Declaration)
open CommonDeclaredNominalInspection (Parameter)
open CommonRecursiveNominalIntervals
open GeneralDeclarativeWitnessFullIntervals357 (ContextDerives)
open Yulang.G21OriginalKind535

inductive G20Tree where
  | valueLeaf (wire : List Nat)
  | rowLeaf (wire : List Nat)
  | nominal (key : Nat) (sites : List (Site × List G20Tree))

structure G20OrdinarySupply where
  leaf : State → Obligation Nat → List Nat → Prop
  test : State → Obligation Nat → List Nat → Bool
  exact : ∀ s obligation wire, test s obligation wire = true ↔ leaf s obligation wire
  valueMeaning : ∀ s a b wire, leaf s (.value (.ordinary a) (.ordinary b)) wire →
    ∀ m, Fits s m → ∀ context, ContextDerives s.modes m.assignment context (.ordinary a) (.ordinary b)
  rowMeaning : ∀ s a b wire, leaf s (.row a b) wire → ∀ m, Fits s m →
    Common.rowLe (a.eval CommonNominalFullCarrier.model m.assignment)
      (b.eval CommonNominalFullCarrier.model m.assignment)

mutual
  /-- The independent judgment checks syntax read at the actual bounds,
  local declared mode, and each mandatory direction or crossing. -/
  inductive G20TreeMeaning (s : State) (U : G20OrdinarySupply) : Bool → Obligation Nat → G20Tree → Prop where
    | value {context a b wire} :
        U.leaf s (.value (.ordinary a) (.ordinary b)) wire →
        G20TreeMeaning s U context (.value (.ordinary a) (.ordinary b)) (.valueLeaf wire)
    | row {context a b wire} :
        U.leaf s (.row a b) wire → G20TreeMeaning s U context (.row a b) (.rowLeaf wire)
    | nominal {context key ps xs ys tape} :
        s.modes[key]? = some ps →
        G20SlotsMeaning s U context key ps.length 0 ps xs ys tape →
        G20TreeMeaning s U context (.value (.nominal key xs) (.nominal key ys)) (.nominal key tape)

  inductive G20SlotsMeaning (s : State) (U : G20OrdinarySupply) :
      Bool → Nat → Nat → Nat → List Parameter → List (Argument Nat) → List (Argument Nat) →
        List (Site × List G20Tree) → Prop where
    | nil (context : Bool) (key arity i : Nat) :
        G20SlotsMeaning s U context key arity i [] [] [] []
    | cons {context : Bool} {key arity i : Nat} {p : Parameter} {ps : List Parameter}
        {a b : Argument Nat} {xs ys : List (Argument Nat)} {crosses : List (Obligation Nat)}
        {proofs : List G20Tree} {tail : List (Site × List G20Tree)} :
        Nonempty (ModeEvidence s.current.environment s.modes key arity ⟨i,p⟩) →
        decomposeArgument (effectiveParameter context p) a b = some crosses →
        G20ObligationsMeaning s U (childContext context p) crosses proofs →
        G20SlotsMeaning s U context key arity (i+1) ps xs ys tail →
        G20SlotsMeaning s U context key arity i (p::ps) (a::xs) (b::ys) ((⟨i,p⟩,proofs)::tail)

  inductive G20ObligationsMeaning (s : State) (U : G20OrdinarySupply) :
      Bool → List (Obligation Nat) → List G20Tree → Prop where
    | nil (context : Bool) : G20ObligationsMeaning s U context [] []
    | cons {context : Bool} {ob : Obligation Nat} {rest : List (Obligation Nat)}
        {tree : G20Tree} {trees : List G20Tree} :
        G20TreeMeaning s U context ob tree →
        G20ObligationsMeaning s U context rest trees →
        G20ObligationsMeaning s U context (ob::rest) (tree::trees)

end

structure G20WindowCell where
  ordinal : Nat
  lower : Nat
  upper : Nat
  root : G20Tree

def G20WindowCell.wire (candidate : Nat) (c : G20WindowCell) : OriginalKindWire :=
  ⟨candidate,c.ordinal,c.lower,c.upper⟩

def ActualNestedWindow20 (s : State) (q : Request) (candidate : Nat)
    (K : PositiveK2Boundary s) (U : G20OrdinarySupply) (c : G20WindowCell) : Prop :=
  ∃ (a : OriginalKindInput s q (c.wire candidate)) (key : Nat) (children : List Pattern) (argsL argsR : List (Argument Nat)),
    a.written = .app key children ∧ argsL.length = children.length ∧ argsR.length = children.length ∧
    a.left.endpoint = .nominal key argsL ∧ a.right.endpoint = .nominal key argsR ∧
    K.check a.left.endpoint = true ∧ K.check a.right.endpoint = true ∧
    G20TreeMeaning s U false (.value a.left.endpoint a.right.endpoint) c.root

def G20AuthenticSelected (rules : SourcePrimitives) (p : Problem) (r : Result)
    (K : PositiveK2Boundary p.state.core) (U : G20OrdinarySupply)
    (candidate : Nat) (tape : List G20WindowCell) : Prop :=
  OldOriginalSelected rules p r candidate ∧
  ∃ d : Declaration, (visible p.state.core p.root)[candidate]? = some d ∧
    d.head.length = p.root.demand.arguments.length ∧
    tape.map G20WindowCell.ordinal = declaredWindowOrdinals p.state.core d ∧
    tape ≠ [] ∧
    ∀ c ∈ tape, ActualNestedWindow20 p.state.core p.root candidate K U c

abbrev G20FiniteChecker (rules : SourcePrimitives) :=
  (p : Problem) → Result → PositiveK2Boundary p.state.core →
    G20OrdinarySupply → OldElectionBoundary rules → Nat → List G20WindowCell → Bool

/-- I-107 fixed target: arbitrary finite trees and distinct original
windows, with inherited invariant kept distinct from the declared variance
through both the child context and the exact obligation list. -/
def G20Goal : Prop :=
  SourceSupply522 →
    ∀ rules, ∃ check : G20FiniteChecker rules, ∀ p r K U old candidate tape,
      (check p r K U old candidate tape = true ↔ G20AuthenticSelected rules p r K U candidate tape) ∧
      (check p r K U old candidate tape = true → ∀ c ∈ tape, ∀ m, Fits p.state.core m →
        ∃ a : OriginalKindInput p.state.core p.root (c.wire candidate),
          m.nativeSyntax a.input.lower = some a.left.endpoint ∧
          m.nativeSyntax a.input.upper = some a.right.endpoint ∧
          ContextDerives p.state.core.modes m.assignment false a.left.endpoint a.right.endpoint)

end Yulang.I107FixedGoals550
