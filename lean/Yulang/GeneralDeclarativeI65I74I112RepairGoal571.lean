import Yulang.GeneralDeclarativeI65I74G13Goal527
import Yulang.GeneralDeclarativeI65I74G14Goal528
import Yulang.GeneralDeclarativeI65I74G16Journal530
import Yulang.GeneralDeclarativeI65I74G21OriginalRowSlot550

/-! I-112, one frozen repair stage. Old goals are untouched.
These are boundaries, not an implementation or a proof of the stage. -/
namespace Yulang.GeneralDeclarativeI65.I72.I112Repair571
open GeneralDeclarativeI65 (AuthoredBodyFrame393 visible)
open GeneralDeclarationPatterns (Pattern)
open GeneralDeclarativeWhere319 (Capture)
open RetainedFull445 (FullProblem)
open Checker408 (Problem Result)
open OriginalCenters527
open OriginalProjection528
open OriginalWhere529 (SameSourceWhere529)
open OriginalHandoff530
open Yulang.G21OriginalKind535 (Site OriginalKindWire OriginalKindInput ModeEvidence atPosition physicalKind actualArity)
open Yulang.I107FixedGoals550 (basicPositionMeaning21 originalCovariantRowSlot21)
open CommonRecursiveNominalIntervals (Argument childContext effectiveParameter)
open GeneralDeclarativeWitnessFullIntervals357 (ContextDerivesArgument)
open CommonNominalFullCarrier (Ty Equivalent)

/-- An original authored frame at the one real visible seat; this does
not itself certify general election or a typed shape. In particular it
has no grouped/default head restriction. -/
structure Frame (p : Problem) where
  frame : AuthoredBodyFrame393 p.state.core p.root
  originalVisible : visible p.state.core p.root = [frame.decl]
  header : RoleDefault420.checkHeader p.state.core.current.environment = true
  rawSafe : ¬ RootCycle p.state p.root

/-- Post-selection equality installation for a real, entirely variable
head. The endpoint fit is the old fit, not a fit after the ties. -/
def G13Reopened : Prop :=
  ∀ (p : FullProblem) (f : Frame p.old) (row : RepeatedRow403 p.old.root f.frame.decl),
    f.frame.input = selectedInput403 p.old.root row →
    ∃ (rows : List CenterReceipt527) (check : List CenterReceipt527 → Bool),
      ExactCenterTape527 Capture.center row.binders p.old.root.demand.arguments rows ∧
      (∀ offered, check offered = true ↔
        ExactCenterTape527 Capture.center row.binders p.old.root.demand.arguments offered) ∧
      (∀ m, FitsWithCenterTape527 p rows m ↔
        FitsFull p.state m ∧ AgreementAtEverySameNamedSource527 p.old.root row m)

/-- The same authored frame boundary admits real record head projections
and the original result targets of the same pre-write model. -/
def G14Reopened : Prop :=
  ∀ (p : FullProblem) (f : Frame p.old)
    (sources : ∀ i : Fin p.old.root.demand.outputs.length, OriginalProjection528 f.frame i),
    ∃ (rows : List ProjectionWire528) (check : List ProjectionWire528 → Bool),
      ExactProjectionTape528 sources rows ∧
      (∀ offered, check offered = true ↔ ExactProjectionTape528 sources offered) ∧
      (∀ m, FitsFull p.state m → ∀ i, ∃ v : Ty,
        readActualProjection528 (sources i).wire m = some v ∧
        BoundAtOriginalEndpoints528 (sources i) m v) ∧
      (∀ m, FitsWithProjections528 p rows m ↔
        FitsFull p.state m ∧ ∀ i, ∃ v : Ty,
          readActualProjection528 (sources i).wire m = some v ∧
          BoundAtOriginalEndpoints528 (sources i) m v ∧
          Equivalent (m.assignment p.old.root.demand.outputs[i].target).1 v)

/-- Coverage of the original two-route representation at this same
frame boundary, not enumeration of every eligible route. -/
def G16AtReopenedBoundary : Prop :=
  ∀ (R : SourcePrimitives) (p : FullProblem) (f : Frame p.old)
    (x : SameSourceWhere529 R p f.frame) (routes : List (OriginalRoute530 x)),
    routes ≠ [] → ∃ check : HandoffReport530 → Bool,
      (∀ offered, check offered = true ↔ offered = originalHandoffReport530 x routes) ∧
      (∀ m, FitsFull (retainOriginalNamedWrites530 x) m ↔
        FitsFull p.state m ∧ ∀ r ∈ traceRows530 x.trace, r.Means m) ∧
      (∀ r ∈ routes, ∀ m, FitsFull (retainOriginalNamedWrites530 x) m →
        r.source.Means m ∧ r.receiver.Means m)

/-- Evidence of election is distinct from the untrusted displayed result.
The same trace fixes the tree and the recursively selected children. -/
structure Elected (R : SourcePrimitives) (p : Problem) where
  chosen : Event p.state p.root
  visibleOrdinal : Nat
  visibleAt : (visible p.state.core p.root)[visibleOrdinal]? = some chosen.frame.decl
  tree : CommonRoleOutermostResolver.Tree
  trace : SourceTrace R p.state p.root tree (some chosen)
  dictionary : CommonRoleOutermostResolver.Dictionary
  summary : CommonRoleOutermostResolver.Summarizes tree (.selected dictionary)

/-- Serialize the fixed original trace, not the offered report. Support
proofs are not report children and contribute no independent writes. -/
noncomputable def traceTape {R s q t e} (trace : SourceTrace R s q t e) : List Check408.Write :=
  StructuralWhere428.namedTraceWrites428 trace

noncomputable def reportOf {R p} (source : Elected R p) : Result :=
  ⟨source.tree,.selected source.dictionary,traceTape source.trace⟩

/-- The verifier compares finite ordered reports. This is the shared
result layer of the G20/G21 repairs, downstream of actual election. -/
def ExactResultGate (check : Result → Result → Bool) : Prop :=
  ∀ (R : SourcePrimitives) (p : Problem) (e : Elected R p) (offered : Result),
    check (reportOf e) offered = true ↔
      offered.tree = e.tree ∧ offered.verdict = .selected e.dictionary ∧
        offered.writes = traceTape e.trace

def G20ExactResult : Prop :=
  ∃ check : Result → Result → Bool, ExactResultGate check

/-- Raw child and both endpoint bounds are read back from the original
four addresses. In the finite mixed fragment the lowering evidence is
the independent basic or authored-row relation; there is no parameter
that can choose an arbitrary relation between a raw tag and endpoints. -/
structure OriginalChild (s : GeneralDeclarativeI65.State) (q : Request)
    (whereAt : OriginalKindWire) (site : Site) (raw : Pattern) (wire : List Nat) where
  input : OriginalKindInput s q whereAt
  key : Nat
  children : List Pattern
  written : input.written = .app key children
  mode : Nonempty (ModeEvidence s.current.environment s.modes key children.length site)
  originalChildAt : children[site.ordinal]? = some raw
  leftArity : actualArity key children.length input.left.endpoint = true
  rightArity : actualArity key children.length input.right.endpoint = true
  left : Argument Nat
  right : Argument Nat
  leftAt : atPosition key site.ordinal input.left.endpoint = some left
  rightAt : atPosition key site.ordinal input.right.endpoint = some right
  leftKind : physicalKind left = site.parameter.kind
  rightKind : physicalKind right = site.parameter.kind
  payload : basicPositionMeaning21 s raw site left right wire ∨
    originalCovariantRowSlot21 s raw site left right wire

abbrev ChildCheck :=
  GeneralDeclarativeI65.State → Request → OriginalKindWire → Site → Pattern → List Nat → Bool

/-- Both directions for the original raw position and a semantic
statement for the exact same decoded endpoint pair in every old fit.
This does not decide K2 or reinterpret an unrelated source position. -/
def G21RawLowering : Prop :=
  ∃ lower : ChildCheck,
    (∀ s q loc site raw wire, lower s q loc site raw wire = true ↔
      Nonempty (OriginalChild s q loc site raw wire)) ∧
    ∀ s q loc site raw wire, lower s q loc site raw wire = true →
      ∃ decoded : OriginalChild s q loc site raw wire,
        ∀ m, GeneralDeclarativeI65.Fits s m →
          ContextDerivesArgument s.modes m.assignment (childContext false site.parameter)
            (effectiveParameter false site.parameter) decoded.left decoded.right

/-- G21 shares the very same exact result gate; it does not carry a
second result or grant authority to a user-selected raw lowering. -/
def G21ExactResultAndRaw : Prop :=
  ∃ check : Result → Result → Bool, ExactResultGate check ∧ G21RawLowering

def OriginalRepairStage571 : Prop :=
  G13Reopened ∧ G14Reopened ∧ G16AtReopenedBoundary ∧ G20ExactResult ∧ G21ExactResultAndRaw

end Yulang.GeneralDeclarativeI65.I72.I112Repair571
