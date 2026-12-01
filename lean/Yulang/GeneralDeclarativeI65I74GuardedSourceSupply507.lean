import Yulang.GeneralDeclarativeI65I74BinderEndpointNativeWindow505
import Yulang.GeneralDeclarativeI65I74SourceSupplySignedReplay502

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open RetainedFull445 (FullProblem)
open PreparedDeclarations463 (CheckedTable)
open ObservationAlternatives473 (Positions)
open Producer479 (PriorPhase TypedInput InputPhaseEmission IssueIsFaithful)
open GeneralDeclarations (Declaration)
open CommonRoleOutermostResolver (All₂)
open CandidateTape485
open G06Scope498

/-- Independent source meaning: an old ordinary clash at the exact original
cell, with no native reading there for any capture and any actual window. -/
def GuardedSourceClash507 {p : FullProblem} (s : SourceLedger502 p)
    (key : G06ConflictKey498) : Prop :=
  SelectedClashWithScope504 s (NoCompatibleDeclaredHead504 p) key

def HasGuardedCandidateClash507 {p : FullProblem} (s : SourceLedger502 p) (i ord : Nat) : Prop :=
  ∃ key : G06ConflictKey498, key.index = i ∧ key.ordinal = ord ∧ GuardedSourceClash507 s key

/-- I-103 narrows only the positive mismatch evidence. In particular the
old unresolved evidence is not manufactured when a clash is withheld. -/
def GuardedLocalVerdict507 {p : FullProblem} (s : SourceLedger502 p) : G05LocalMeaning487 :=
  fun i ord d verdict =>
    OriginalRosterCell485 p i (ord,d) ∧
    match verdict with
    | .rigidMatch => HasRigidMatch502 p d
    | .rigidMismatch => HasGuardedCandidateClash507 s i ord
    | .unresolved => HasSourceUnknown502 s d ∧ ¬ HasRigidMatch502 p d ∧
        ¬ HasCandidateClash502 s i ord

/-- Data-only replay at the same old real key; refusal to issue this packet
is not a language-level pending, rejection or selection rule. -/
def readGuardedSourceClash507 {p : FullProblem} (s : SourceLedger502 p) : G06ReadConflict498 :=
  readClashWithScope504 s (checkNoActualNativeByBinderEnds505 p)

structure SourceAuthority507 {p : FullProblem} (s : SourceLedger502 p) : Prop where
  visits : ∀ (n : Nat) (gd : CheckedTable p.old.state.core.current) (pos : Positions n)
    (rel : List (Fin n × Fin n)) (coords : List (Fin n)) (visit : VisitStage502 p gd pos rel coords),
    G05ExactVisitInputs487 p gd pos rel coords
      (sourceVisitPermission502 visit.sourceVisits) (fun ord key => (ord,key) ∈ visit.sourceVisits)
  frames : G06FrameInputExact498 (readSourceFrame502 s) s.allowed
  support : G06SupportExact498 s.backed s.table

structure SourceCertificates507 {p : FullProblem} (s : SourceLedger502 p) : Prop where
  signed : ∃ emit : InputPhaseEmission,
    ∀ (n : Nat) (gd : CheckedTable p.old.state.core.current) (pos : Positions n)
      (rel : List (Fin n × Fin n)) (basis : PriorPhase) (event : TypedInput p gd pos rel),
      (∀ wire, emit n p gd pos rel basis event = some wire →
        InitialSourceGrant502 basis event ∧ IssueIsFaithful basis event wire) ∧
      (InitialSourceGrant502 basis event →
        ∃ wire, emit n p gd pos rel basis event = some wire ∧ IssueIsFaithful basis event wire)
  localReceipt : ∃ rows : List CandidateReceipt502,
    G05ExactLocalProtocol487 (readCandidateReceipt502 rows) (GuardedLocalVerdict507 s)
  clash : ∀ key, GuardedSourceClash507 s key ↔ ∃ token, readGuardedSourceClash507 s key token = true

structure SourceModelSound507 {p : FullProblem} (s : SourceLedger502 p) : Prop where
  candidateMismatch : ∀ (m : I72.Model), FitsFull p.state m →
    ∀ i ord d, OriginalRosterCell485 p i (ord,d) → HasGuardedCandidateClash507 s i ord →
      ¬ ModelHead502 p m d
  oldClash : ∀ key, GuardedSourceClash507 s key → ∀ d, OriginalRosterCell485 p key.index (key.ordinal,d) →
    ∀ m : I72.Model, Fits p.old.state m → ∀ capture,
      ¬ All₂ (GeneralDeclarativeI65.DeepHead p.old.state.core capture)
        p.old.root.demand.arguments d.head

/-- The fixed I-103 obligation. Only independently given ledgers and actual
requests are quantified here. The old (false) SourceSupply is not edited. -/
def SourceSupply507 : Prop :=
  ∀ (p : FullProblem) (request : I72.Request),
    OriginalRequest502 p.old.state p.old.root request →
    ∀ s : SourceLedger502 (focusSource502 p request),
      SourceAuthority507 s ∧ SourceCertificates507 s ∧ SourceModelSound507 s

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502
