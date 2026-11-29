import Yulang.GeneralDeclarativeI65I74SourceSupply522
import Yulang.GeneralDeclarativeI65I74G08GuardedOriginalRoster520

set_option maxHeartbeats 30000000
namespace Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522

open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502 SourceSupply522)
open WholeMerge517
open GeneralDeclarativeI65 (AuthoredBodyFrame393 RigidCandidateMiss PendingCandidate)
open GeneralDeclarations (Declaration)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralDeclarativeWitnessClassifyVariance357 (DeclarationReady)
open CandidateTape485 (OriginalRosterCell485 visible485 PreElection485)
open GeneralDeclarativePriority321 (RootRecurs)

/-- Supplied by the surrounding stable-source phase, never decoded from
an ambiguity report. This row does not prove sibling stabilization. -/
inductive G09Epoch522 where
  | provisional
  | stableFileEnd
  deriving DecidableEq

/-- Input-only whole matching. Requiring a successful B6 output here
would use a requested output to choose between implementations. -/
structure GroupedG09Match522 {p : FullProblem} (s : SourceLedger502 p) (i raw : Nat) (d : Declaration) where
  frame : AuthoredBodyFrame393 p.old.state.core p.old.root
  original : frame.ordinal = raw ∧ frame.decl = d
  ready : DeclarationReady (authoredRegistry p.old.state.core.current) frame.decl
  reports : List FrozenGroupReport521
  nonempty : 0 < reports.length
  actualCount : reports.length = p.old.root.demand.arguments.length
  writtenCount : reports.length = frame.decl.head.length
  tape : OrderedFrozenGroups521 s frame i 0 reports

inductive Assessment522 {p : FullProblem} (s : SourceLedger502 p) (i raw : Nat) (d : Declaration) where
  | originalMatch (proof : PositiveOriginalCandidate518 p (PlainSourceRows518 s) raw d)
  | groupedMatch (proof : GroupedG09Match522 s i raw d)
  | rigidMiss (proof : RigidCandidateMiss p.old.state.core p.old.root d)
  | guardedMiss (proof : GuardedOuterRival520 s i raw d)
  | waiting (proof : PendingCandidate p.old.state.core p.old.root d)

inductive G09Roster522 {p : FullProblem} (s : SourceLedger502 p) : Nat → List Declaration → Type where
  | nil {i} : G09Roster522 s i []
  | cons {i raw d ds} (original : OriginalRosterCell485 p i (raw,d))
      (a : Assessment522 s i raw d) (rest : G09Roster522 s (i+1) ds) : G09Roster522 s i (d::ds)

def Assessment522.isMatch {p : FullProblem} {s : SourceLedger502 p} {i raw d} : Assessment522 s i raw d → Bool
  | .originalMatch _ | .groupedMatch _ => true
  | .rigidMiss _ | .guardedMiss _ | .waiting _ => false

def Assessment522.isWaiting {p : FullProblem} {s : SourceLedger502 p} {i raw d} : Assessment522 s i raw d → Bool
  | .waiting _ => true
  | _ => false

def G09Roster522.rawOrdinals {p : FullProblem} {s : SourceLedger502 p} {i ds} :
    G09Roster522 s i ds → List Nat
  | .nil => []
  | @G09Roster522.cons _ _ _ raw _ _ _ _ rest => raw :: rest.rawOrdinals

def G09Roster522.matchIds {p : FullProblem} {s : SourceLedger502 p} {i ds} :
    G09Roster522 s i ds → List Nat
  | .nil => []
  | @G09Roster522.cons _ _ _ _ d _ _ a rest =>
    if a.isMatch then d.id :: rest.matchIds else rest.matchIds

def G09Roster522.waiting {p : FullProblem} {s : SourceLedger502 p} {i ds} :
    G09Roster522 s i ds → Bool
  | .nil => false
  | .cons _ a rest => a.isWaiting || rest.waiting

def G09Roster522.canonicalIds {p : FullProblem} {s : SourceLedger502 p} {i ds}
    (t : G09Roster522 s i ds) : List Nat := t.matchIds.eraseDups

/-- Original finite diagnostic, for a settled demand in a supplied
stable phase and exact positive lanes. This is not a total solver. -/
def ExactG09Ambiguity522 {p : FullProblem} {s : SourceLedger502 p}
    (t : G09Roster522 s 0 (visible485 p)) (epoch : G09Epoch522)
    (gate : Option PreElection485) (claimed : List Nat) (report : Checker408.Result) : Prop :=
  epoch = .stableFileEnd ∧ ¬ RootRecurs p.old.state.core.current.ordinary p.old.root.demand ∧
  gate = some (.allSafe t.rawOrdinals) ∧ t.waiting = false ∧
  2 ≤ t.canonicalIds.length ∧ claimed = t.canonicalIds ∧
  report.tree = .ambiguous ∧ report.verdict = .ambiguous ∧ report.writes = []

/-- C443 G09 scoped target. The previous source layers, original
typed candidate tape, and stable file-end epoch are supplied. Do not
turn a missing or unstable premise into a language verdict. -/
def G09Goal : Prop :=
  SourceSupply522 → ∀ (p : FullProblem) (s : SourceLedger502 p)
    (t : G09Roster522 s 0 (visible485 p)),
    ∃ check : G09Epoch522 → Option PreElection485 → List Nat → Checker408.Result → Bool,
      ∀ epoch gate claimed report,
        check epoch gate claimed report = true ↔ ExactG09Ambiguity522 t epoch gate claimed report

end Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522
