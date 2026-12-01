import Yulang.GeneralDeclarativeI65I74GuardedSourceSupply507
import Yulang.GeneralDeclarativeI65I74G06OriginalLocation498
import Yulang.GeneralDeclarativeI65I72AuthoredNativeSelection405

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open RetainedFull445 (FullProblem)
open GeneralDeclarativeI65 (AuthoredBodyFrame393 AuthoredOutput393 OriginRoute originalOfWrite)
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeWitnessOrigins350 (Attached)
open GeneralDeclarativeWitnessNativeValue360 (Write)
open GeneralDeclarativeInlineTrace331 (Read)
open GeneralDeclarativeTermWalk322 (Occurrence)
open InputCoordinates475 (FirstIs PairedOldRows478 SourceIndexPair478 StampedRead rawAt recoverOldStamps478)
open NativeProducer465 (CheckedPhase PhaseOriginAt)
open PreparedDeclarations463 (CheckedTable PrecheckedHead)
open Producer479 (CompletedAssociation PriorPhase)
open CandidateTape485 (OriginalRosterCell485)
open G06Scope498
open CommonRoleOutermostResolver (Dictionary Summarizes Tree)

/-- Input of the author-emission stage, in order. The proof checks its
physical attachment; it does not promote an equal ordinary row to source. -/
structure AuthoredEquationEvent561 (p : FullProblem) where
  rawOrdinal : Nat
  row : Equation
  placed : (rawAt p).equations[rawOrdinal]? = some row

/-- The old owner label is recorded alongside its actual original issuer.
It is neither inferred from the target nor identified with a native stamp. -/
structure OriginalIssuer561 where
  owner : Nat
  occurrence : List Nat
  role : Nat
  declarationOrdinal : Nat
  deriving DecidableEq

/-- Original output placement, independent of downstream comparison. A
native placement does not itself provide a current release grant. -/
inductive OutputPlacement561 {p : FullProblem} {issuer : I72.Request}
    (frame : AuthoredBodyFrame393 p.old.state.core issuer)
    (ordinal : Fin issuer.demand.outputs.length) (row : Equation) : Type where
  | ordinary (w : AuthoredOutput393 frame ordinal)
      (emitted : w.write = .ordinary row)
  | native (w : Write) (originOrdinal : Nat)
      (occurrence : w.address.owner.path = issuer.occurrence)
      (role : w.address.owner.role = issuer.demand.role)
      (declaration : w.address.declarationOrdinal = frame.ordinal)
      (output : w.address.outputOrdinal = ordinal.val)
      (name : w.address.name = issuer.demand.outputs[ordinal].name)
      (target : w.address.target = issuer.demand.outputs[ordinal].target)
      (placed : p.old.state.core.origins[originOrdinal]? = some (originalOfWrite w))
      (route : OriginRoute p.old.state.core (originalOfWrite w) row.left)

def OutputPlacement561.nativeRef {p : FullProblem} {issuer : I72.Request}
    {frame : AuthoredBodyFrame393 p.old.state.core issuer}
    {ordinal : Fin issuer.demand.outputs.length} {row : Equation} :
    OutputPlacement561 frame ordinal row → Option (Write × Nat)
  | .ordinary .. => none
  | .native w o .. => some (w,o)

structure OutputEquationEvent561 (p : FullProblem) where
  rawOrdinal : Nat
  row : Equation
  atRaw : (rawAt p).equations[rawOrdinal]? = some row
  owner : Nat
  issuer : I72.Request
  frame : AuthoredBodyFrame393 p.old.state.core issuer
  index : Nat
  original : OriginalRosterCell485 (focusSource502 p issuer) index (frame.ordinal,frame.decl)
  output : Fin issuer.demand.outputs.length
  placement : OutputPlacement561 frame output row

def OutputEquationEvent561.issuerMark {p : FullProblem} (e : OutputEquationEvent561 p) :
    OriginalIssuer561 := ⟨e.owner,e.issuer.occurrence,e.issuer.demand.role,e.frame.ordinal⟩

/-- A completion entry points to the same old issuer and its exact
source frame. A finite independent derivation on the earlier producer
lane must actually finish selected; mere row placement or equality of
targets cannot grant completion. No dispatcher report for the focused
consumer is needed, and the source rule is not a free parameter. -/
structure CompletedOutputEvent561 (p : FullProblem) (outputs : List (OutputEquationEvent561 p)) where
  which : Fin outputs.length
  event : I72.Event p.old.state outputs[which].issuer
  sameFrame : event.frame = outputs[which].frame
  tree : Tree
  dictionary : Dictionary
  source : I72.SourceTrace I72.authoredNativeSelectedSource405 p.old.state
    outputs[which].issuer tree (some event)
  completed : Summarizes tree (.selected dictionary)

def CompletedOutputEvent561.issuerMark {p : FullProblem} {outs : List (OutputEquationEvent561 p)}
    (e : CompletedOutputEvent561 p outs) : OriginalIssuer561 := outs[e.which].issuerMark

def AuthoredRows561 {p : FullProblem} (events : List (AuthoredEquationEvent561 p)) :
    List Equation := events.map (·.row)

def InputReadPairs561 (offered : List StampedRead) : List SourceIndexPair478 :=
  offered.map StampedRead.indexPair478

/-- A lexical read before a signed diagnostic. The original source order
and first observed row come from the event, not a later search over equal
payloads. No terminal bit, dispatch result, or diagnostic is supplied. -/
structure AuthoredInputEvent561 (p : FullProblem) (authors : List (AuthoredEquationEvent561 p)) where
  gd : CheckedTable p.old.state.core.current
  head : PrecheckedHead (p := p.old) gd
  declarationOrdinal : Nat
  original : OriginalRosterCell485 p head.orig.location.visibleOrdinal
    (declarationOrdinal,head.orig.declaration)
  offered : List StampedRead
  exactOffer : ∀ point ∈ offered,
    ∃ emitted, authors[point.author]? = some emitted ∧
      emitted.rawOrdinal = point.raw ∧ emitted.row = point.row
  first : StampedRead
  chosen : FirstIs head.orig.capture.lower offered first
  uses : List Occurrence
  read : Read ⟨(rawAt p).normal,offered.map StampedRead.row⟩ .actual
    (.variable head.orig.capture.lower) head.orig.code uses

/-- The observed phase, old output occurrence and independent completion
mark are all needed. This is not an emitted wire or successfully read report. -/
structure ReleasedInputEvent561 (p : FullProblem) (outputs : List (OutputEquationEvent561 p))
    (completed : List (CompletedOutputEvent561 p outputs)) where
  which : Fin outputs.length
  write : Write
  originOrdinal : Nat
  original : outputs[which].placement.nativeRef = some (write,originOrdinal)
  grantedIssuer : ∃ mark ∈ completed, mark.issuerMark = outputs[which].issuerMark
  phase : CheckedPhase p.old.state.core
  released : PhaseOriginAt phase write outputs[which].row.left originOrdinal

def ReleasedInputEvent561.association {p : FullProblem} {outs : List (OutputEquationEvent561 p)}
    {completed : List (CompletedOutputEvent561 p outs)} (e : ReleasedInputEvent561 p outs completed) :
    CompletedAssociation :=
  let o := outs[e.which]
  ⟨o.owner,o.rawOrdinal,o.row,e.write,e.originOrdinal⟩

/-- The finite stream is read at the original stage. Completion marks are
original stage inputs, cross-checked to the same issuer, not outputs of
this ledger producer. This does not assert a front end always retains it. -/
structure OriginalFiniteSourceStage561 (p : FullProblem) where
  authors : List (AuthoredEquationEvent561 p)
  outputs : List (OutputEquationEvent561 p)
  completionMarks : List (CompletedOutputEvent561 p outputs)
  ownerCoherent : ∀ a ∈ outputs, ∀ b ∈ outputs, a.owner = b.owner →
    a.issuer = b.issuer ∧ a.issuerMark = b.issuerMark
  whereLocations : List (AuthoredBodyFrame393 p.old.state.core p.old.root × G06Location498)
  authoredReads : List (AuthoredInputEvent561 p authors)
  releasedReads : List (ReleasedInputEvent561 p outputs completionMarks)

def StageCorrespondence561 {p : FullProblem} (stage : OriginalFiniteSourceStage561 p)
    (s : SourceLedger502 p) : Prop :=
  s.table.authored = AuthoredRows561 stage.authors ∧
  s.table.produced = stage.outputs.map (fun out => (out.row,out.owner)) ∧
  s.table.released = stage.completionMarks.map (·.issuerMark.owner) ∧
  (∀ owner, s.done owner ↔ ∃ mark ∈ stage.completionMarks, mark.issuerMark.owner = owner) ∧
  (∀ row, s.backed.derivesFrom row .source ↔ ∃ a ∈ stage.authors, a.row = row) ∧
  (∀ row owner, s.backed.derivesFrom row (.output owner) ↔
    ∃ out ∈ stage.outputs, out.row = row ∧ out.owner = owner) ∧
  s.frames = stage.whereLocations.filterMap (fun loc => readG06OriginalLocation498 p loc.1 loc.2)

def StagePrior561 {p : FullProblem} (stage : OriginalFiniteSourceStage561 p)
    (s : SourceLedger502 p) (prior : PriorPhase) : Prop :=
  prior.authors = s.table ∧
  prior.completed = stage.releasedReads.map ReleasedInputEvent561.association

def StageInputEventsRetained561 {p : FullProblem} (stage : OriginalFiniteSourceStage561 p)
    (s : SourceLedger502 p) : Prop :=
  (∀ event ∈ stage.authoredReads, ∃ prior : PriorPhase, StagePrior561 stage s prior ∧
    prior.recordedReads = some (InputReadPairs561 event.offered) ∧
    PairedOldRows478 (rawAt p).equations prior.authors.authored (InputReadPairs561 event.offered) event.offered ∧
    recoverOldStamps478 (rawAt p).equations prior.authors.authored
      (InputReadPairs561 event.offered) = some event.offered ∧
    FirstIs event.head.orig.capture.lower event.offered event.first ∧
    s.backed.derivesFrom event.first.row .source ∧
    Read ⟨(rawAt p).normal,prior.authors.authored⟩ .actual
      (.variable event.head.orig.capture.lower) event.head.orig.code event.uses) ∧
  (∀ event ∈ stage.releasedReads, ∃ prior : PriorPhase, StagePrior561 stage s prior ∧
    prior.recordedReads = none ∧ event.association ∈ prior.completed ∧
    s.backed.derivesFrom event.association.row (.output event.association.supportOwner) ∧
    s.done event.association.supportOwner ∧
    PhaseOriginAt event.phase event.write event.association.row.left event.originOrdinal)

/-- I-109 stage 3: a single ledger for the focused, finite, report-free
source stage, plus exact outer prior data for every recorded input event.
It does not demand the old independent ledger or a completed report as
input. Scope is the retained source event stream, not all old snapshots. -/
def OriginalSourceLedgerProducerGoal561 : Prop :=
  ∀ (p : FullProblem) (request : I72.Request),
    OriginalRequest502 p.old.state p.old.root request →
    ∀ stage : OriginalFiniteSourceStage561 (focusSource502 p request),
      ∃ s : SourceLedger502 (focusSource502 p request),
        StageCorrespondence561 stage s ∧ StageInputEventsRetained561 stage s ∧
        SourceAuthority507 s ∧ SourceCertificates507 s ∧ SourceModelSound507 s ∧
        ∀ key (token : List Nat), readGuardedSourceClash507 s key token = true →
          ∃ d, OriginalRosterCell485 (focusSource502 p request) key.index (key.ordinal,d) ∧
            NoCompatibleDeclaredHead504 (focusSource502 p request) key d

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502
