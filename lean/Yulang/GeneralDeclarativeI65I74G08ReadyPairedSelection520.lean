import Yulang.GeneralDeclarativeI65I74G08ReadyPairedRival520
import Yulang.GeneralDeclarativeI65I74G08ExactReadyMixedReport520

set_option maxHeartbeats 30000000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517

open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarations (Declaration)
open CandidateTape485
open PreparedDeclarations463 (CheckedTable)
open ObservationAlternatives473 (Positions)

abbrev PairedAssessment520 {p : FullProblem} (s : SourceLedger502 p) (rows : List Equation)
    (i ord : Nat) (d : Declaration) :=
  Sum (ActualCandidateAssessment518 p rows ord d) (ReadyPairedNegative520 s i ord d)

def readExplicitPairedAssmt520 {p : FullProblem} (s : SourceLedger502 p) {rows : List Equation}
    (ask : ExplicitOriginalRivalRequests520 p rows) {i ord d}
    (cell : OriginalRosterCell485 p i (ord,d)) : Option (PairedAssessment520 s rows i ord d) := do
  match ← ask i ord d cell with
  | .inl old => some (.inl old)
  | .inr () => (produceReadyPairedNegative520 s cell).map .inr

inductive ReadyPairedRoster520 {p : FullProblem} (s : SourceLedger502 p) (rows : List Equation) :
    Nat → List Declaration → Type where
  | nil {i} : ReadyPairedRoster520 s rows i []
  | cons {i ord d ds} (cell : OriginalRosterCell485 p i (ord,d))
      (evidence : PairedAssessment520 s rows i ord d) (rest : ReadyPairedRoster520 s rows (i+1) ds) :
      ReadyPairedRoster520 s rows i (d::ds)

def readReadyPairedRoster520 {p : FullProblem} (s : SourceLedger502 p) {rows : List Equation}
    (ask : ExplicitOriginalRivalRequests520 p rows) :
    (i : Nat) → (ds : List Declaration) → Option (ReadyPairedRoster520 s rows i ds)
  | _,[] => some .nil
  | i,d::ds => do
    let (ord,_) ← rosterCell485 p i
    if found : rosterCell485 p i = some (ord,d) then
      let cell := (roster_cell_reads_exactly_its_two_original_slots485 ..).mp found
      let evidence ← readExplicitPairedAssmt520 s ask cell
      let rest ← readReadyPairedRoster520 s ask (i+1) ds
      some (.cons cell evidence rest)
    else none

def ReadyPairedRoster520.summary {p s rows i ds} :
    @ReadyPairedRoster520 p s rows i ds → GuardedG08Summary520 p rows
  | .nil => ⟨[],false,[]⟩
  | @ReadyPairedRoster520.cons _ _ _ i ord d _ atCell evidence rest =>
    let later := rest.summary
    match evidence with
    | .inl (.matched a)  => ⟨ord :: later.raw,later.waiting,⟨i,ord,d,atCell,a⟩ :: later.positives⟩
    | .inl (.waiting _)  => ⟨ord :: later.raw,true,later.positives⟩
    | .inl (.incompatible _) | .inr _ => ⟨ord :: later.raw,later.waiting,later.positives⟩

inductive HasReadCompletePairedRoster520 {p : FullProblem} {s : SourceLedger502 p} {rows : List Equation}
    (ask : ExplicitOriginalRivalRequests520 p rows) :
    {i : Nat} → {ds : List Declaration} → ReadyPairedRoster520 s rows i ds → Prop where
  | nil : HasReadCompletePairedRoster520 ask .nil
  | cons {i ord d ds} {cell : OriginalRosterCell485 p i (ord,d)}
      {a : PairedAssessment520 s rows i ord d} {rest : ReadyPairedRoster520 s rows (i+1) ds}
      (atCell : readExplicitPairedAssmt520 s ask cell = some a)
      (tail : HasReadCompletePairedRoster520 ask rest) :
      HasReadCompletePairedRoster520 ask (.cons cell a rest)

theorem a_paired_roster_roundtrips_iff_every_actual_visible_cell_has_its_same_explicit_assessment520
    {p : FullProblem} (s : SourceLedger502 p) {rows : List Equation} {i ds}
    (ask : ExplicitOriginalRivalRequests520 p rows) (t : ReadyPairedRoster520 s rows i ds) :
    readReadyPairedRoster520 s ask i ds = some t ↔ HasReadCompletePairedRoster520 ask t := by
  constructor
  · induction ds generalizing i with
    | nil =>
      intro ran
      cases Option.some.inj ran
      exact .nil
    | cons d ds ih =>
      intro ran
      obtain ⟨⟨ord,_⟩,_,tail⟩ := Option.bind_eq_some_iff.mp ran
      dsimp only at tail
      split at tail
      · obtain ⟨a,checked,other⟩ := Option.bind_eq_some_iff.mp tail
        obtain ⟨ts,later,joined⟩ := Option.bind_eq_some_iff.mp other
        cases Option.some.inj joined
        exact .cons checked (ih ts later)
      · contradiction
  · intro semantic
    induction semantic with
    | nil => rfl
    | @cons i ord d ds cell a rest atCell tail ih =>
      have slot := (roster_cell_reads_exactly_its_two_original_slots485 ..).mpr cell
      simp [readReadyPairedRoster520,slot,atCell,ih]

theorem no_paired_mismatch_is_produced_by_an_omission_or_an_already_pending_original_assessment520
    {p : FullProblem} (s : SourceLedger502 p) {rows : List Equation}
    (ask : ExplicitOriginalRivalRequests520 p rows) {i ord d} (cell : OriginalRosterCell485 p i (ord,d)) :
    (ask i ord d cell = none → readExplicitPairedAssmt520 s ask cell = none) ∧
    (∀ old, ask i ord d cell = some (.inl old) →
      readExplicitPairedAssmt520 s ask cell = some (.inl old)) ∧
    (∀ n, readExplicitPairedAssmt520 s ask cell = some (.inr n) →
      ask i ord d cell = some (.inr ()) ∧ produceReadyPairedNegative520 s cell = some n) := by
  refine ⟨fun h => by simp [readExplicitPairedAssmt520,h],fun old h => by simp [readExplicitPairedAssmt520,h],?_⟩
  intro n yes
  obtain ⟨asked,code,rest⟩ := Option.bind_eq_some_iff.mp yes
  cases asked with
  | inl old => cases rest
  | inr input =>
    cases input
    obtain ⟨n',exact,eq⟩ := Option.map_eq_some_iff.mp rest
    cases Sum.inr.inj eq
    exact ⟨code,exact⟩

def includeOuterAsPairedRoster520 {p : FullProblem} {s : SourceLedger502 p} {rows : List Equation}
    (ready : GeneralDeclarativeLowerKnown321.Ready s.backed p.old.root.demand) :
    {i : Nat} → {ds : List Declaration} → GuardedG08Roster520 s rows i ds → ReadyPairedRoster520 s rows i ds
  | _,_,.nil => .nil
  | _,_,.cons seat evidence rest =>
    let a := match evidence with
      | .unchanged old => Sum.inl old
      | .guarded neg => Sum.inr ⟨neg.key,seat,neg.sameSlot,ready,neg.guarded⟩
    .cons seat a (includeOuterAsPairedRoster520 ready rest)

theorem the_paired_election_view_keeps_every_preexisting_outer_roster_cell_and_result520
    {p : FullProblem} {s : SourceLedger502 p} {rows : List Equation} {i ds}
    (ready : GeneralDeclarativeLowerKnown321.Ready s.backed p.old.root.demand)
    (old : GuardedG08Roster520 s rows i ds) :
    (includeOuterAsPairedRoster520 ready old).summary = old.summary := by
  induction old with
  | nil => rfl
  | cons seat a rest ih =>
    cases a with
    | guarded neg => simp [includeOuterAsPairedRoster520,GuardedG08Roster520.summary,ReadyPairedRoster520.summary,ih]
    | unchanged previous =>
      cases previous <;> simp [includeOuterAsPairedRoster520,GuardedG08Roster520.summary,ReadyPairedRoster520.summary,ih]

def electReadyPairedRoster520 {p : FullProblem} {s : SourceLedger502 p} {rows : List Equation}
    (t : ReadyPairedRoster520 s rows 0 (visible485 p))
    {n : Nat} (gd : CheckedTable p.old.state.core.current) (pos : Positions n)
    (rel : List (Fin n × Fin n)) (coords : List (Fin n)) (permit : Nat → CandidateVisitKey485 n → Bool)
    (receipt : G05SignedReceipt489 n) : Option (SelectedG08Cell518 p rows) :=
  electGuardedSummary520 t.summary (gateOpenRoster519 p gd pos rel coords permit receipt)

theorem an_independently_authorized_signed_return_still_blocks_every_ready_paired_election520
    {p : FullProblem} {s : SourceLedger502 p} {rows : List Equation}
    (t : ReadyPairedRoster520 s rows 0 (visible485 p))
    {n : Nat} (gd : CheckedTable p.old.state.core.current) (pos : Positions n)
    (rel : List (Fin n × Fin n)) (coords : List (Fin n)) (permit : Nat → CandidateVisitKey485 n → Bool)
    (receipt : G05SignedReceipt489 n) (Authorized : Nat → CandidateVisitKey485 n → Prop)
    (law : ∀ o k, permit o k = true ↔ Authorized o k)
    (i : Fin (visible485 p).length) (actual : IndependentOpenReturn519 p gd pos rel coords Authorized i.val) :
    electReadyPairedRoster520 t gd pos rel coords permit receipt = none := by
  cases result : electReadyPairedRoster520 t gd pos rel coords permit receipt with
  | none => rfl
  | some c =>
    have gate := ((the_guarded_summary_selects_exactly_one_actual_positive_after_raw_and_signed_safety520 ..
      ).mp result).2.1
    cases ran : readOpenSignedRoster519 p gd pos rel coords permit receipt with
    | none => simp [gateOpenRoster519,ran] at gate
    | some signs =>
      obtain ⟨ord,d,flag,cell,atSign,link⟩ := (the_open_signed_roster_is_exact_for_every_independent_original_return519
        p gd pos rel coords permit receipt Authorized law ran).2 i
      have positive : (ord,true) ∈ signs := List.mem_of_getElem? (link.mpr actual ▸ atSign)
      simp [gateOpenRoster519,ran,(every_real_positive_is_kept_before_any_election485 signs ord positive).1] at gate

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
