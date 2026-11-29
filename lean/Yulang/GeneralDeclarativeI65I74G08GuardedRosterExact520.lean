import Yulang.GeneralDeclarativeI65I74G08GuardedOriginalRoster520

set_option maxHeartbeats 22000000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517

open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open GeneralDeclarations (Declaration)
open GeneralDeclarativeHead320 (Equation)
open CandidateTape485
open PreparedDeclarations463 (CheckedTable)
open ObservationAlternatives473 (Positions)

inductive EveryGuardedSlotRead520 {p : FullProblem} {s : SourceLedger502 p} {rows : List Equation}
    (rd : GuardedG08Reader520 s rows) :
    {i : Nat} → {ds : List Declaration} → GuardedG08Roster520 s rows i ds → Prop where
  | nil : EveryGuardedSlotRead520 rd .nil
  | cons {i ord d ds} {cell : OriginalRosterCell485 p i (ord,d)}
      {one : GuardedG08Assessment520 s rows i ord d} {rest : GuardedG08Roster520 s rows (i+1) ds}
      (reading : rd i ord d cell = some one) (later : EveryGuardedSlotRead520 rd rest) :
      EveryGuardedSlotRead520 rd (.cons cell one rest)

theorem complete_guarded_tape_roundtrips_iff_every_actual_slot_reads_back520
    {p : FullProblem} {s : SourceLedger502 p} {rows : List Equation} {i ds}
    (rd : GuardedG08Reader520 s rows) (t : GuardedG08Roster520 s rows i ds) :
    readGuardedG08Roster520 rd i ds = some t ↔ EveryGuardedSlotRead520 rd t := by
  constructor
  · induction ds generalizing i with
    | nil =>
      intro ran
      cases Option.some.inj ran
      exact .nil
    | cons d ds ih =>
      intro ran
      obtain ⟨⟨ord,ignored⟩,located,ran⟩ := Option.bind_eq_some_iff.mp ran
      dsimp only at ran
      by_cases literal : rosterCell485 p i = some (ord,d)
      · rw [dite_eq_left literal] at ran
        obtain ⟨one,here,rest⟩ := Option.bind_eq_some_iff.mp ran
        obtain ⟨tail,later,got⟩ := Option.bind_eq_some_iff.mp rest
        cases Option.some.inj got
        exact .cons here (ih tail later)
      · rw [dite_eq_right literal] at ran
        contradiction
  · intro all
    induction all with
    | nil => rfl
    | @cons i ord d ds cell one rest reads later ih =>
      have here := (roster_cell_reads_exactly_its_two_original_slots485 ..).mpr cell
      simp [readGuardedG08Roster520,here,reads,ih]

theorem omitting_or_refusing_an_actual_guarded_slot_cannot_make_a_settled_roster520
    {p : FullProblem} {s : SourceLedger502 p} {rows : List Equation}
    (rd : GuardedG08Reader520 s rows) (i j : Nat) (ds : List Declaration)
    {ord : Nat} {d : Declaration} (listed : ds[j]? = some d)
    (atSource : OriginalRosterCell485 p (i+j) (ord,d)) (absent : rd (i+j) ord d atSource = none) :
    readGuardedG08Roster520 rd i ds = none := by
  induction ds generalizing i j with
  | nil => simp at listed
  | cons first rest ih =>
    cases j with
    | zero =>
      simp at listed
      subst first
      change OriginalRosterCell485 p i (ord,d) at atSource
      change rd i ord d atSource = none at absent
      have exact := (roster_cell_reads_exactly_its_two_original_slots485 ..).mpr atSource
      simp [readGuardedG08Roster520,exact,absent]
    | succ j =>
      have next : i+j.succ = (i+1)+j := by omega
      have found : rest[j]? = some d := by simpa using listed
      have relocate (a b : Nat) (same : a = b) (cell : OriginalRosterCell485 p a (ord,d)) :
          rd a ord d cell = none → rd b ord d (same ▸ cell) = none := by
        subst b
        exact id
      have no := ih (i+1) j found (next ▸ atSource) (relocate _ _ next atSource absent)
      simp [readGuardedG08Roster520,no]

theorem genuine_pending_at_an_original_slot_remains_waiting_and_never_requests_a_clash520
    {p : FullProblem} {s : SourceLedger502 p} {rows : List Equation}
    (wire : OriginalAssessmentInput520 p rows) {i ord d}
    (cell : OriginalRosterCell485 p i (ord,d))
    (pending : GeneralDeclarativeI65.PendingCandidate p.old.state.core p.old.root d)
    (sent : wire i ord d cell = some (.inl (.waiting pending))) :
    readGuardedAssessment520 s wire i ord d cell = some (.unchanged (.waiting pending)) := by
  simp [readGuardedAssessment520,sent]

theorem only_an_explicit_accepted_packet_puts_a_guarded_negative_at_the_original_slot520
    {p : FullProblem} {s : SourceLedger502 p} {rows : List Equation}
    (wire : OriginalAssessmentInput520 p rows) {i ord d}
    (cell : OriginalRosterCell485 p i (ord,d))
    (r : GuardedOuterRival520 s i ord d) :
    readGuardedAssessment520 s wire i ord d cell = some (.guarded r) ↔
    wire i ord d cell = some (.inr (literalOuterWire520 r)) := by
  constructor
  · intro ran
    obtain ⟨input,sent,tail⟩ := Option.bind_eq_some_iff.mp ran
    cases input with
    | inl original => cases tail
    | inr packet =>
      simp only at tail
      obtain ⟨other,checked,mark⟩ := Option.map_eq_some_iff.mp tail
      cases GuardedG08Assessment520.guarded.inj mark
      rw [an_accepted_outer_rival_wire_is_exactly_the_canonical_center_wire520 checked] at sent
      exact sent
  · intro got
    simp [readGuardedAssessment520,got,every_guarded_outer_rival_has_its_exact_same_center_wire520]

theorem every_signed_guarded_winner_has_no_independently_authorized_original_return520
    {n : Nat} {p : FullProblem} {s : SourceLedger502 p} {rows}
    (t : GuardedG08Roster520 s rows 0 (visible485 p)) (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (permit : Nat → CandidateVisitKey485 n → Bool) (receipt : G05SignedReceipt489 n)
    (Allowed : Nat → CandidateVisitKey485 n → Prop)
    (lawful : ∀ ord key, permit ord key = true ↔ Allowed ord key)
    (c : SelectedG08Cell518 p rows) (chosen : electGuardedOpenRoster520 t gd pos rel coords permit receipt = some c) :
    ∀ i : Fin (visible485 p).length, ¬ IndependentOpenReturn519 p gd pos rel coords Allowed i.val := by
  have gated := ((the_guarded_summary_selects_exactly_one_actual_positive_after_raw_and_signed_safety520 ..
    ).mp chosen).2.1
  intro i recur
  cases seen : readOpenSignedRoster519 p gd pos rel coords permit receipt with
  | none => simp [gateOpenRoster519,seen] at gated
  | some bits =>
    have scope := the_open_signed_roster_is_exact_for_every_independent_original_return519
      p gd pos rel coords permit receipt Allowed lawful seen
    obtain ⟨ord,d,flag,_at,atBit,fact⟩ := scope.2 i
    have member : (ord,true) ∈ bits := List.mem_of_getElem? (fact.mpr recur ▸ atBit)
    have raw := (every_real_positive_is_kept_before_any_election485 bits ord member).1
    simp [gateOpenRoster519,seen,raw] at gated

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
