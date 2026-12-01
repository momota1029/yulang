import Yulang.GeneralDeclarativeI65I74G10SignedElection524
import Yulang.GeneralDeclarativeI65I74G09SignedAmbiguity522

namespace Yulang.GeneralDeclarativeI65.I72.OriginalElection524

open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open CandidateTape485
open MergedAmbiguity522
open PreparedDeclarations463 (CheckedTable)
open ObservationAlternatives473 (Positions)

theorem g10_match_ids_are_the_same_original_g09_positive_multiset_in_order524
    {p : FullProblem} {s : SourceLedger502 p} {i ds} (t : G09Roster522 s i ds) :
    ((sourceMarksOfTape524 t).filter (·.mark == .matched)).map (·.seat.id) = t.matchIds := by
  induction t with
  | nil => rfl
  | cons seat seen rest ih =>
    cases seen <;> simp [sourceMarksOfTape524,markOfAssessment524,
      G09Roster522.matchIds,Assessment522.isMatch,ih]

theorem g10_defer_flag_is_exactly_the_same_evidence_as_the_original_g09_waiting_flag524
    {p : FullProblem} {s : SourceLedger502 p} {i ds} (t : G09Roster522 s i ds) :
    (∀ row ∈ sourceMarksOfTape524 t, row.mark ≠ .deferred) ↔ t.waiting = false := by
  induction t with
  | nil => simp [sourceMarksOfTape524,G09Roster522.waiting]
  | cons seat a rest ih =>
    cases a <;> simp [sourceMarksOfTape524,markOfAssessment524,
      G09Roster522.waiting,Assessment522.isWaiting,ih]

theorem a_shared_source_roster_cannot_certify_both_a_g10_winner_and_a_g09_ambiguity524
    {p : FullProblem} {s : SourceLedger502 p} {read : G09OriginalReader522 s}
    (t : G09Roster522 s 0 (visible485 p)) (written : EveryOriginalG09CellRead522 read t)
    (epoch : G09Epoch522) (ambiguityGate electionGate : Option PreElection485)
    (ids : List Nat) (report : Checker408.Result)
    (ambiguous : ExactG09Ambiguity522 t epoch ambiguityGate ids report) :
    electOriginalSeat524 read electionGate = none := by
  cases ran : electOriginalSeat524 read electionGate with
  | none => rfl
  | some selected =>
    obtain ⟨marks,independent,_,_,_,one⟩ :=
      (original_election_is_exactly_unique_matched_seat_of_complete_independent_list524 ..).mp ran
    have marksSame := exact_original_marks_are_unique_across_proofs_for_the_same_original_reader524
      (complete_actual_tape_has_its_exact_original_marks524 read t written) independent
    have idsSame := g10_match_ids_are_the_same_original_g09_positive_multiset_in_order524 t
    rw [marksSame] at idsSame
    have only : ((marks.filter (·.mark == .matched)).map (·.seat.id)) = [selected.id] := by
      simpa only [List.map_map,Function.comp_def,List.map_cons,List.map_nil] using
        congrArg (List.map Seat524.id) one
    have actual := idsSame.symm.trans only
    have impossible := ambiguous.2.2.2.2.1
    have single : ([selected.id] : List Nat).eraseDups = [selected.id] := rfl
    simp only [G09Roster522.canonicalIds,actual,single,List.length_cons,List.length_nil] at impossible
    omega

theorem accepting_a_real_signed_G09_diagnostic_prevents_G10_election_with_even_a_different_gate524
    {p : FullProblem} {s : SourceLedger502 p} {n : Nat}
    (read : G09OriginalReader522 s) (epoch : G09Epoch522)
    (gd : CheckedTable p.old.state.core.current) (pos : Positions n) (rel : List (Fin n × Fin n))
    (coords : List (Fin n)) (permit : Nat → CandidateVisitKey485 n → Bool)
    (receipt : G05SignedReceipt489 n) (ids : List Nat) (report : Checker408.Result)
    (g10Gate : Option PreElection485)
    (accepted : checkOriginalSignedG09Ambiguity522 read epoch gd pos rel coords permit receipt ids report = true) :
    electOriginalSeat524 read g10Gate = none := by
  obtain ⟨t,known,ambiguous⟩ :=
    (the_signed_g09_entry_is_equivalent_to_complete_original_assessments_and_exact_stable_report522 ..).mp accepted
  exact a_shared_source_roster_cannot_certify_both_a_g10_winner_and_a_g09_ambiguity524
    t known epoch _ g10Gate ids report ambiguous

/-- This classifier merely exposes the distinction inside a complete
typed source; it never invents a final language diagnostic. -/
def ExactG10MatchIds524 {p : FullProblem} {s : SourceLedger502 p} (read : G09OriginalReader522 s) :
    Option (List Nat) :=
  (readOriginalMarks524 read 0 (visible485 p)).map fun marks =>
    (marks.filter (·.mark == .matched)).map (·.seat.id)

theorem two_or_more_actual_matching_seats_can_never_be_selected_as_one524
    {p : FullProblem} {s : SourceLedger502 p} {read : G09OriginalReader522 s}
    (ids : List Nat) (seen : ExactG10MatchIds524 read = some ids) (atLeast : 2 ≤ ids.length)
    (gate : Option PreElection485) :
    electOriginalSeat524 read gate = none := by
  obtain ⟨marks,exact,record⟩ := Option.map_eq_some_iff.mp seen
  cases picked : electOriginalSeat524 read gate with
  | none => rfl
  | some chosen =>
    obtain ⟨other,independent,_,_,_,one⟩ :=
      (original_election_is_exactly_unique_matched_seat_of_complete_independent_list524 ..).mp picked
    have eq : marks = other := exact_original_marks_are_unique_across_proofs_for_the_same_original_reader524
      ((read_reflects_the_entire_independent_visible_and_raw_mark_list524 ..).mp exact) independent
    rw [eq] at record
    have only : ((other.filter (·.mark == .matched)).map (·.seat.id)) = [chosen.id] := by
      simpa only [List.map_map,Function.comp_def,List.map_cons,List.map_nil] using
        congrArg (List.map Seat524.id) one
    have known := record.symm.trans only
    simp [known] at atLeast

end Yulang.GeneralDeclarativeI65.I72.OriginalElection524
