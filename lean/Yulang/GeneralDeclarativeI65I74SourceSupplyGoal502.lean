import Yulang.GeneralDeclarativeI65I74SourceSupplyOrigins502

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open RetainedFull445 (FullProblem)
open PreparedDeclarations463 (CheckedTable)
open ObservationAlternatives473 (Positions)
open LiteralVisits473 (GuardedObservationInput)
open TypedRootSafety482 (AllRootSafe)
open Producer479 (PriorPhase TypedInput InputPhaseEmission InputInspectionWire IssueIsFaithful)
open InputCoordinates475 (rawAt SourceIndexPair478 StampedRead FirstIs recoverOldStamps478)
open GeneralDeclarativeInlineTrace331 (Read)
open GeneralDeclarativeWitnessOrigins350 (Attached)
open GeneralDeclarations (Declaration)
open CommonRoleOutermostResolver (All₂)
open CandidateTape485
open G06Scope498

def sourceVisitPermission502 {n : Nat} (keys : List (Nat × CandidateVisitKey485 n)) :
    Nat → CandidateVisitKey485 n → Bool := fun ord key => decide ((ord,key) ∈ keys)

structure VisitStage502 (p : FullProblem) {n : Nat} (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (coords : List (Fin n)) where
  sourceVisits : List (Nat × CandidateVisitKey485 n)
  actual : ∀ (ord : Nat) (key : CandidateVisitKey485 n), (ord,key) ∈ sourceVisits →
    ∃ i d root, OriginalRosterCell485 p i (ord,d) ∧
      coords[key.argument]? = some root ∧
      ∃ head : OriginalArgumentStart486 p gd pos i key.argument root,
        IndependentScopedVisit487 rel key.argument head.site (fun _ => True) key
  prefixClosed : OriginalRosterPermissionIsPrefixCoherent487 p gd pos rel
    (computedOriginalPalette486 p.old.state.core pos rel) (sourceVisitPermission502 sourceVisits)
  safe : AllRootSafe p.old.state.core pos (p.old.root.demand.arguments.map (·.lower)) coords
  guarded : ∀ site ∈ coords, GuardedObservationInput p.old.state.core pos rel site
  started : ∀ i : Fin (visible485 p).length, ∀ argument root, coords[argument]? = some root →
    Nonempty (OriginalArgumentStart486 p gd pos i.val argument root)

def InitialSourceGrant502 {n p gd} {pos : Positions n} {rel}
    (basis : PriorPhase) (e : TypedInput p gd pos rel) : Prop :=
  match e.backing with
  | .source _ =>
    Nonempty (Attached (rawAt p) basis.authors) ∧
    (∀ row, row ∈ basis.authors.authored ↔ e.support.derivesFrom row .source) ∧
    Read ⟨(rawAt p).normal,basis.authors.authored⟩ .actual
      (.variable e.head.orig.capture.lower) e.head.orig.code e.uses ∧
    (∀ recorded : List SourceIndexPair478, basis.recordedReads = some recorded →
      ∃ rows : List StampedRead,
        recoverOldStamps478 (rawAt p).equations basis.authors.authored recorded = some rows ∧
        (∃ start, FirstIs e.head.orig.capture.lower rows start ∧ start.raw = e.rawOrdinal) ∧
        Read ⟨(rawAt p).normal,rows.map StampedRead.row⟩ .actual
          (.variable e.head.orig.capture.lower) e.head.orig.code e.uses)
  | .released owner _ write original _ _ _ =>
    ⟨owner,e.rawOrdinal,e.rootRow,write,original⟩ ∈ basis.completed

structure CandidateReceipt502 where
  index : Nat
  ordinal : Nat
  declaration : Declaration
  token : List Nat
  verdict : G05LocalVerdict487

def readCandidateReceipt502 (rows : List CandidateReceipt502) : G05LocalChecker487 :=
  fun i ord d token =>
    (rows.find? fun row => decide
      (row.index = i ∧ row.ordinal = ord ∧ row.declaration = d ∧ row.token = token)).map (·.verdict)

def readSourceFrame502 {p : FullProblem} (s : SourceLedger502 p) : G06ReadFrame498 p
  | [index] => s.frames[index]?
  | _ => none

def readClashReceipt502 (rows : List (G06ConflictKey498 × List Nat)) : G06ReadConflict498 :=
  fun key token => decide ((key,token) ∈ rows)

structure SourceCertificates502 {p : FullProblem} (s : SourceLedger502 p) : Prop where
  signed : ∃ emit : InputPhaseEmission,
    ∀ (n : Nat) (gd : CheckedTable p.old.state.core.current)
      (pos : Positions n) (rel : List (Fin n × Fin n))
      (basis : PriorPhase) (event : TypedInput p gd pos rel),
      (∀ wire, emit n p gd pos rel basis event = some wire →
        InitialSourceGrant502 basis event ∧ IssueIsFaithful basis event wire) ∧
      (InitialSourceGrant502 basis event →
        ∃ wire, emit n p gd pos rel basis event = some wire ∧ IssueIsFaithful basis event wire)
  localReceipt : ∃ rows : List CandidateReceipt502,
    (∀ i ord d token v, readCandidateReceipt502 rows i ord d token = some v → LocalVerdict502 s i ord d v) ∧
    (∀ i ord d v, LocalVerdict502 s i ord d v →
      ∃ token, readCandidateReceipt502 rows i ord d token = some v)
  clash : ∃ rows : List (G06ConflictKey498 × List Nat),
    (∀ key token, readClashReceipt502 rows key token = true → KnownClash502 s key) ∧
    (∀ key, KnownClash502 s key → ∃ token, readClashReceipt502 rows key token = true)

def ModelHead502 (p : FullProblem) (m : I72.Model) (d : Declaration) : Prop :=
  ∃ capture, All₂ (GeneralDeclarativeI65.DeepHeadMeaning p.old.state.core m capture)
    p.old.root.demand.arguments d.head

/-- Unresolved is evidence of a particular unbacked source read, not
a claim that no model can assign a head to that occurrence. -/
def LocalModelEvidence502 {p : FullProblem} (s : SourceLedger502 p) : G05LocalEvidence487 :=
  fun m i ord d v => OriginalRosterCell485 p i (ord,d) ∧
    match v with
    | .rigidMatch => ModelHead502 p m d
    | .rigidMismatch => ¬ ModelHead502 p m d
    | .unresolved => HasSourceUnknown502 s d

structure SourceModelSound502 {p : FullProblem} (s : SourceLedger502 p) : Prop where
  candidateMismatch : ∀ (m : I72.Model), FitsFull p.state m →
    ∀ i ord d, OriginalRosterCell485 p i (ord,d) → HasCandidateClash502 s i ord →
      ¬ ModelHead502 p m d
  oldClash : ∀ key, KnownClash502 s key → ∀ d, OriginalRosterCell485 p key.index (key.ordinal,d) →
    ∀ m : I72.Model, Fits p.old.state m → ∀ capture,
      ¬ All₂ (GeneralDeclarativeI65.DeepHead p.old.state.core capture)
        p.old.root.demand.arguments d.head

/-- One fixed I-102 obligation. The independently indexed authority
ledger and the original visit scope are the data of a local source
stage, not outputs defined by a dispatcher. Certificates and model
interpretation are separate obligations. No theorem asserts total
availability of this supply. -/
def SourceSupply : Prop :=
  ∀ (p : FullProblem) (request : I72.Request),
    OriginalRequest502 p.old.state p.old.root request →
    ∀ (s : SourceLedger502 (focusSource502 p request)),
      (∀ (n : Nat) (gd : CheckedTable (focusSource502 p request).old.state.core.current)
        (pos : Positions n) (rel : List (Fin n × Fin n)) (coords : List (Fin n))
        (visit : VisitStage502 (focusSource502 p request) gd pos rel coords),
        G05ExactVisitInputs487 (focusSource502 p request) gd pos rel coords
          (sourceVisitPermission502 visit.sourceVisits) (fun ord key => (ord,key) ∈ visit.sourceVisits)) ∧
      SourceCertificates502 s ∧ SourceModelSound502 s

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502
