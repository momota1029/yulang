import Yulang.GeneralDeclarativeI65I74G08WholePlainFrameHead518
import Yulang.GeneralDeclarativeI65I74G07ReplaySettledRoster517

set_option maxHeartbeats 21000000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517
open GeneralDeclarativeI65 (AuthoredBodyFrame393 AuthoredCandidate Assessment RigidCandidateMiss PendingCandidate)
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarations (Declaration)
open GeneralDeclarativeWitnessClassifyVariance357 (DeclarationReady)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open RetainedFull445 (FullProblem)
open CandidateTape485 (OriginalRosterCell485 rosterCell485 roster_cell_reads_exactly_its_two_original_slots485 visible485)

structure PlainCandidateAtOriginalSlot518 (p : FullProblem) (rows : List Equation)
    (ordinal : Nat) (declaration : Declaration) where
  frame : AuthoredBodyFrame393 p.old.state.core p.old.root
  exactOrdinal : frame.ordinal = ordinal
  exactDecl : frame.decl = declaration
  ready : DeclarationReady (authoredRegistry p.old.state.core.current) frame.decl
  packets : List PlainArgumentPacket518
  completeHead : PlainWholeHead518 (s:=p.old.state) frame rows packets

def readPlainCandidateAtOriginalSlot518 {p : FullProblem} (rows : List Equation) (ordinal : Nat)
    (declaration : Declaration) (f : AuthoredBodyFrame393 p.old.state.core p.old.root)
    (ready : DeclarationReady (authoredRegistry p.old.state.core.current) f.decl)
    (packets : List PlainArgumentPacket518) :
    Option (PlainCandidateAtOriginalSlot518 p rows ordinal declaration) := do
  if same : f.ordinal = ordinal ∧ f.decl = declaration then
    let complete ← readPlainWholeHead518 (s:=p.old.state) f rows packets
    some ⟨f,same.1,same.2,ready,packets,complete⟩
  else none

theorem checked_plain_candidate_is_read_back_at_its_actual_registry_slot518
    {p rows ordinal declaration} (a : PlainCandidateAtOriginalSlot518 p rows ordinal declaration) :
    readPlainCandidateAtOriginalSlot518 rows ordinal declaration a.frame a.ready a.packets = some a := by
  cases a with
  | mk f sameDecl sameOrdinal ready packets complete =>
    unfold readPlainCandidateAtOriginalSlot518
    rw [dite_eq_left (And.intro sameDecl sameOrdinal)]
    simp [readiness_in_every_original_plain_argument_is_exact_for_the_full_head_reader518 complete]

theorem verified_whole_plain_candidate_and_an_original_native_miss_at_the_same_row_are_disjoint518
    {p rows ord d} (a : PlainCandidateAtOriginalSlot518 p rows ord d)
    (miss : RigidCandidateMiss p.old.state.core p.old.root d) : False :=
  a_full_plain_head_cannot_be_the_same_written_nominal_miss_or_pending_site518 a.completeHead
    miss.index miss.name miss.written (a.exactDecl.symm ▸ miss.exactHead)

inductive PositiveOriginalCandidate518 (p : FullProblem) (rows : List Equation)
    (ordinal : Nat) (declaration : Declaration) where
  | legacy (old : AuthoredCandidate p.old.state.core p.old.root declaration)
  | wholePlain (actual : PlainCandidateAtOriginalSlot518 p rows ordinal declaration)

inductive ActualCandidateAssessment518 (p : FullProblem) (rows : List Equation)
    (ordinal : Nat) (declaration : Declaration) where
  | matched (positive : PositiveOriginalCandidate518 p rows ordinal declaration)
  | incompatible (miss : RigidCandidateMiss p.old.state.core p.old.root declaration)
  | waiting (pending : PendingCandidate p.old.state.core p.old.root declaration)

def liftLegacyAssessment518 {p rows ordinal declaration}
    (a : Assessment p.old.state.core p.old.root declaration) :
    ActualCandidateAssessment518 p rows ordinal declaration :=
  match a with
  | .matched c => .matched (.legacy c)
  | .incompatible m => .incompatible m
  | .waiting w => .waiting w

abbrev OriginalCandidateReader518 (p : FullProblem) (rows : List Equation) :=
  (i ordinal : Nat) → (d : Declaration) → OriginalRosterCell485 p i (ordinal,d) →
    Option (ActualCandidateAssessment518 p rows ordinal d)

inductive ActualG08Roster518 (p : FullProblem) (rows : List Equation) :
    Nat → List Declaration → Type where
  | nil {i} : ActualG08Roster518 p rows i []
  | cons {i ord d ds} (atSource : OriginalRosterCell485 p i (ord,d))
      (one : ActualCandidateAssessment518 p rows ord d)
      (rest : ActualG08Roster518 p rows (i+1) ds) :
      ActualG08Roster518 p rows i (d::ds)

def readActualG08Roster518 {p : FullProblem} {rows : List Equation}
    (read : OriginalCandidateReader518 p rows) :
    (i : Nat) → (ds : List Declaration) → Option (ActualG08Roster518 p rows i ds)
  | _,[] => some .nil
  | i,d::ds => do
    let (ord,_) ← rosterCell485 p i
    if orig : rosterCell485 p i = some (ord,d) then
      let atSource := (roster_cell_reads_exactly_its_two_original_slots485 ..).mp orig
      let one ← read i ord d atSource
      let rest ← readActualG08Roster518 read (i+1) ds
      pure (.cons atSource one rest)
    else none

inductive HasReadAllActualG08Slots518 {p rows} (read : OriginalCandidateReader518 p rows) :
    {i : Nat} → {ds : List Declaration} → ActualG08Roster518 p rows i ds → Prop where
  | nil : HasReadAllActualG08Slots518 read .nil
  | cons {i ord d ds} {atSource : OriginalRosterCell485 p i (ord,d)}
      {one : ActualCandidateAssessment518 p rows ord d} {rest : ActualG08Roster518 p rows (i+1) ds}
      (got : read i ord d atSource = some one) (all : HasReadAllActualG08Slots518 read rest) :
      HasReadAllActualG08Slots518 read (.cons atSource one rest)

theorem complete_candidate_tape_is_serialized_in_the_original_visible_order518
    {p rows i ds} (read : OriginalCandidateReader518 p rows) (t : ActualG08Roster518 p rows i ds)
    (all : HasReadAllActualG08Slots518 read t) :
    readActualG08Roster518 read i ds = some t := by
  induction all with
  | nil => rfl
  | @cons i ord d ds atSource one rest got all ih =>
    have located := (roster_cell_reads_exactly_its_two_original_slots485 ..).mpr atSource
    simp [readActualG08Roster518,located,got,ih]

theorem successful_G08_roster_reads_each_actual_candidate_without_substituting_a_diagnostic518
    {p rows i ds} (read : OriginalCandidateReader518 p rows) (t : ActualG08Roster518 p rows i ds)
    (ran : readActualG08Roster518 read i ds = some t) :
    HasReadAllActualG08Slots518 read t := by
  induction ds generalizing i with
  | nil =>
    cases Option.some.inj ran
    exact .nil
  | cons d ds ih =>
    obtain ⟨⟨ord,ignored⟩,seat,ran⟩ := Option.bind_eq_some_iff.mp ran
    dsimp only at ran
    by_cases same : rosterCell485 p i = some (ord,d)
    · rw [dite_eq_left same] at ran
      obtain ⟨one,atOne,ran⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨rest,atRest,tied⟩ := Option.bind_eq_some_iff.mp ran
      cases Option.some.inj tied
      exact .cons atOne (ih rest atRest)
    · rw [dite_eq_right same] at ran
      contradiction

theorem omission_of_one_original_candidate_is_not_a_successful_tape518
    {p rows} (read : OriginalCandidateReader518 p rows) (i j : Nat) (ds : List Declaration)
    {ord : Nat} {d : Declaration} (listed : ds[j]? = some d)
    (atSource : OriginalRosterCell485 p (i+j) (ord,d)) (absent : read (i+j) ord d atSource = none) :
    readActualG08Roster518 read i ds = none := by
  induction ds generalizing i j with
  | nil => simp at listed
  | cons first rest ih =>
    cases j with
    | zero =>
      simp at listed
      subst first
      change OriginalRosterCell485 p i (ord,d) at atSource
      change read i ord d atSource = none at absent
      have ordAt := (roster_cell_reads_exactly_its_two_original_slots485 ..).mpr atSource
      simp [readActualG08Roster518,ordAt,absent]
    | succ j =>
      have addr : i+j.succ = (i+1)+j := by omega
      have whereIn : rest[j]? = some d := by simpa using listed
      have tail := ih (i+1) j whereIn (addr ▸ atSource) (by simpa only [← addr] using absent)
      simp [readActualG08Roster518,tail]

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
