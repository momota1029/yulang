import Yulang.GeneralDeclarativeI65I74FlatDispatch481
import Yulang.GeneralDeclarativeI65I74OriginalRoster485
import Yulang.GeneralDeclarativeI65I74TypedHeadMismatchBoundary496
import Yulang.GeneralDeclarativeI65B6PairedTreeReplay400

namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498
open GeneralDeclarations (Clause Declaration)
open GeneralDeclarationPatterns (Pattern normalize)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeOrigins321 (Supported restriction)
open GeneralDeclarativeLowerKnown321 (Knows)
open GeneralDeclarativeWitnessOrigins350 (Table Attached)
open GeneralDeclarativeI65 (AuthoredBodyFrame393 DeepHead frameWhereKids400)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralSourceMetadataRows291 (interpretation)
open GeneralDeclarativeDemand320 (WhereArg WhereMeaning)
open CommonRoleOutermostResolver (All₂)
open CommonNominalFullDemand (Head)
open RetainedFull445 (FullProblem)
open CandidateTape485 (OriginalRosterCell485)
open OpenTail414 (exactExpressionHead496)

/-- Independent written open-binder positions. A normalized tail variable
is not confused with an arbitrary variable in a payload. This does not
declare another constructor visited by the compiler. -/
inductive OpenBinder498 : Pattern → Nat → Prop where
  | tail : OpenBinder498 (.record label field (.var name)) name
  | field : OpenBinder498 field name → OpenBinder498 (.record label field rest) name
  | rest : OpenBinder498 rest name → OpenBinder498 (.record label field rest) name
  | app : x ∈ args → OpenBinder498 x name → OpenBinder498 (.app ctor args) name
  | variant : OpenBinder498 x name → OpenBinder498 (.variant tag x) name
  | joinLeft : OpenBinder498 a name → OpenBinder498 (.join a b) name
  | joinRight : OpenBinder498 b name → OpenBinder498 (.join a b) name

abbrev captureKey498 (a : Capture) : Nat × Nat × Nat := (a.lower,a.center,a.upper)

structure G06SiteKey498 where
  index : Nat
  ordinal : Nat
  headArgument : Nat
  binder : Nat
  clauseIndex : Nat
  clauseId : Nat
  whereArgument : Nat
  whereOccurrence : List Nat
  whereRole : Nat
  originalTail : Nat × Nat × Nat
  whereArgumentNames : List (Nat × Nat × Nat)
  whereOutputs : List (Nat × Nat)
  deriving DecidableEq

/-- Placement and physical source identity, not a readiness result, a
decision that the input matches, or a claim of where emission. -/
structure G06OriginalSite498 (p : FullProblem) where
  index : Nat
  frame : AuthoredBodyFrame393 p.old.state.core p.old.root
  original : OriginalRosterCell485 p index (frame.ordinal,frame.decl)
  headArgument : Nat
  headPattern : Pattern
  headAt : frame.decl.head[headArgument]? = some headPattern
  binder : Nat
  openAt : OpenBinder498 (normalize headPattern) binder
  clauseIndex : Nat
  clause : Clause
  clauseAt : frame.decl.requirements[clauseIndex]? = some clause
  whereArgument : Nat
  argumentPattern : Pattern
  patternAt : clause.arguments[whereArgument]? = some argumentPattern
  usesTail : binder ∈ (normalize argumentPattern).variables
  child : Request
  childAt : (frameWhereKids400 frame)[clauseIndex]? = some child
  argument : Capture
  argumentAt : child.demand.arguments[whereArgument]? = some argument

def G06OriginalSite498.key {p : FullProblem} (a : G06OriginalSite498 p) : G06SiteKey498 :=
  ⟨a.index,a.frame.ordinal,a.headArgument,a.binder,a.clauseIndex,a.clause.id,a.whereArgument,
    a.child.occurrence,a.child.demand.role,captureKey498 (a.frame.input a.binder),
    a.child.demand.arguments.map captureKey498,a.child.demand.outputs.map (fun x => (x.name,x.target))⟩

abbrev G06ReadFrame498 (p : FullProblem) := List Nat → Option (G06OriginalSite498 p)
abbrev G06FrameAuthority498 (p : FullProblem) := G06OriginalSite498 p → Prop

def G06FrameInputExact498 {p : FullProblem} (read : G06ReadFrame498 p)
    (Allowed : G06FrameAuthority498 p) : Prop :=
  ∀ site, Allowed site ↔ ∃ token, read token = some site

def G06SupportExact498 {p : FullProblem} {completed : Nat → Prop}
    (provenance : Supported p.old.state.core.current.ordinary completed) (t : Table) : Prop :=
  Nonempty (Attached p.old.state.core.current.ordinary t) ∧
  (∀ pair ∈ t.produced, pair.2 ∈ t.released ↔ completed pair.2) ∧
  ∀ row, row ∈ GeneralDeclarativeWitnessOrigins350.visible t ↔
    row ∈ (restriction provenance).equations

def G06CorrelatedRead498 {p : FullProblem} (a : G06OriginalSite498 p) : Prop :=
  let cur := p.old.state.core.current
  let cat := (authoredRegistry cur).constructors
  let interp := interpretation cur.environment.source.snapshot
  a.frame.names.input a.binder = a.frame.input a.binder ∧
  All₂ (DeepHead p.old.state.core a.frame.input) p.old.root.demand.arguments a.frame.decl.head ∧
  All₂ (WhereArg cur.ordinary cat interp a.frame.names.input) a.child.demand.arguments a.clause.arguments

structure G06ConflictKey498 where
  index : Nat
  ordinal : Nat
  headArgument : Nat
  originalArgument : Nat × Nat × Nat
  originalSite : Nat
  equation : Equation
  expected : Head
  found : Head
  deriving DecidableEq

abbrev G06ReadConflict498 := G06ConflictKey498 → List Nat → Bool

/-- The existing positive local conflict responsibility is independent.
It must cite an actual candidate/head, usable row and supported alias.
Inability to read a candidate is not a positive witness. -/
def G06ConflictInputExact498 {p : FullProblem} {completed : Nat → Prop}
    (provenance : Supported p.old.state.core.current.ordinary completed)
    (read : G06ReadConflict498) (Known : G06ConflictKey498 → Prop) : Prop :=
  (∀ key, Known key ↔ ∃ token, read key token = true) ∧
  ∀ key, Known key →
    (∃ d pattern root,
      OriginalRosterCell485 p key.index (key.ordinal,d) ∧
      d.head[key.headArgument]? = some pattern ∧ p.old.root.demand.arguments[key.headArgument]? = some root ∧
      captureKey498 root = key.originalArgument ∧
      key.equation ∈ (restriction provenance).equations ∧
      GeneralDeclarativeLowerKnown321.Alias (restriction provenance) key.originalSite key.equation.left ∧
      exactExpressionHead496 key.equation.right = some key.found ∧ key.found ≠ key.expected ∧
      ∀ m : I72.Model, Fits p.old.state m → ∀ capture,
        ¬ All₂ (DeepHead p.old.state.core capture) p.old.root.demand.arguments d.head)

inductive G06Report498 where
  | rawRoot
  | positiveMismatch (key : G06ConflictKey498)
  | delayed (site : G06SiteKey498)
  | ready (site : G06SiteKey498)
  deriving DecidableEq

structure G06FiniteWitness498 where
  original : List Nat
  localData : List Nat

def G06LocalMeaning498 {p : FullProblem} {completed : Nat → Prop}
    (source : Supported p.old.state.core.current.ordinary completed)
    (allowed : G06FrameAuthority498 p) (known : G06ConflictKey498 → Prop) : G06Report498 → Prop
  | .rawRoot => RootCycle p.old.state p.old.root
  | .positiveMismatch key => ¬ RootCycle p.old.state p.old.root ∧ known key
  | .delayed key => ¬ RootCycle p.old.state p.old.root ∧
      ∃ a : G06OriginalSite498 p, allowed a ∧ a.key = key ∧ G06CorrelatedRead498 a ∧
        ∀ tag, ¬ Knows (restriction source) a.argument.lower tag
  | .ready key => ¬ RootCycle p.old.state p.old.root ∧
      ∃ a : G06OriginalSite498 p, allowed a ∧ a.key = key ∧ G06CorrelatedRead498 a ∧
        ∃ tag, Knows (restriction source) a.argument.lower tag

def G06SameFrameEvidence498 {p : FullProblem} (m : I72.Model)
    (a : G06OriginalSite498 p) : Prop :=
  let cur := p.old.state.core.current
  All₂ (WhereMeaning (authoredRegistry cur).constructors
    (interpretation cur.environment.source.snapshot) a.frame.names.input m.assignment)
    a.child.demand.arguments a.clause.arguments

def G06OriginalModelEvidence498 {p : FullProblem} (m : I72.Model)
    (allowed : G06FrameAuthority498 p) : G06Report498 → Prop
  | .rawRoot => RootCycle p.old.state p.old.root
  | .positiveMismatch key =>
      ∃ d, OriginalRosterCell485 p key.index (key.ordinal,d) ∧
        ∀ capture, ¬ All₂ (DeepHead p.old.state.core capture) p.old.root.demand.arguments d.head
  | .delayed key | .ready key =>
      ∃ a : G06OriginalSite498 p, allowed a ∧ a.key = key ∧ G06CorrelatedRead498 a ∧
        G06SameFrameEvidence498 m a

/-- I-101 target, fixed until cycle 503. Independent input authority,
positive conflict and completion are explicit premises; local availability,
exact priority and same-frame source meaning are requirements on the result.
This declaration is neither a theorem nor an assumption of the goal. -/
def G06Goal : Prop :=
  ∀ (p : FullProblem),
  ∃ check : Table → G06ReadFrame498 p → G06ReadConflict498 →
      Sum Flat481.FlatReport G06Report498 → Sum Flat481.FlatWitness G06FiniteWitness498 → Bool,
    (∀ t frame conflict r w, check t frame conflict (.inl r) (.inl w) = Flat481.check_full_flat p r w) ∧
    (∀ t frame conflict old report oldWire newWire,
      check t frame conflict (.inl old) (.inr newWire) = false ∧
      check t frame conflict (.inr report) (.inl oldWire) = false) ∧
    (∀ t frame conflict, (∃ w, check t frame conflict (.inr .rawRoot) (.inr w) = true) ↔
      RootCycle p.old.state p.old.root) ∧
    (∀ t frame conflict r w, RootCycle p.old.state p.old.root → r ≠ .rawRoot →
      check t frame conflict (.inr r) (.inr w) = false) ∧
    ∀ t frame conflict (completed : Nat → Prop)
        (source : Supported p.old.state.core.current.ordinary completed)
        (allowed : G06FrameAuthority498 p) (known : G06ConflictKey498 → Prop),
      G06SupportExact498 source t →
      G06FrameInputExact498 frame allowed →
      G06ConflictInputExact498 source conflict known →
      (∀ r w, check t frame conflict (.inr r) (.inr w) = true →
        G06LocalMeaning498 source allowed known r ∧
        ∀ m : I72.Model, Fits p.old.state m → G06OriginalModelEvidence498 m allowed r) ∧
      (∀ r, G06LocalMeaning498 source allowed known r →
        ∃ w, check t frame conflict (.inr r) (.inr w) = true)

end Yulang.GeneralDeclarativeI65.I72.G06Scope498
