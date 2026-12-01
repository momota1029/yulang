import Yulang.GeneralDeclarativeI65I74G10ElectedMixedBody524

namespace Yulang.GeneralDeclarativeI65.I72.OriginalElection524

open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open MergedAmbiguity522
open WholeMerge517
open CandidateTape485
open ResidualScope508

def emitElectedMixedFromFrames524 {p : FullProblem} {s : SourceLedger502 p}
    (read : G09OriginalReader522 s) (gate : Option PreElection485)
    (frames : List (PhysicalOriginalFrame509 p)) : Option Checker408.Result := do
  let chosen ← electOriginalSeat524 read gate
  let literal ← readMixedBodyAtSeat524 read chosen
  let events ← realizeG09PhysicalFrameTable523 frames
  let forest ← producePlainForestFromCatalogue524 events literal.body.kids
  emitFromPlainBody524 (readOriginalEventTable509 events) literal.body forest

theorem original_mixed_frames_emit_exactly_a_same_seat_election_with_its_actual_literal_report524
    {p : FullProblem} {s : SourceLedger502 p} (read : G09OriginalReader522 s)
    (gate : Option PreElection485) (frames : List (PhysicalOriginalFrame509 p))
    (table : List (PhysicalEvent509 p)) (real : realizeG09PhysicalFrameTable523 frames = some table)
    (distinct : checkDistinctActualSiblingRequests523 table = true) (r : Checker408.Result) :
    emitElectedMixedFromFrames524 read gate frames = some r ↔
      ∃ (selected : Seat524) (body : OriginalMixedBody524 read selected),
        ExactG10Winner524 read gate selected ∧
        ExactPlainRootWithOriginalWhere518 (readEventFromActualFrameTable509 frames) body.body r := by
  have views := (actual_frame_realization_keeps_each_whole_request_at_its_literal_index523 frames table real).2
  rw [←views]
  constructor
  · intro yes
    obtain ⟨selected,elected,rest⟩ := Option.bind_eq_some_iff.mp yes
    obtain ⟨body,_,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨actual,found,rest⟩ := Option.bind_eq_some_iff.mp rest
    have eq := Option.some.inj (found.symm.trans real)
    subst actual
    obtain ⟨w,_,checked⟩ := Option.bind_eq_some_iff.mp rest
    refine ⟨selected,body,(original_election_is_exactly_unique_matched_seat_of_complete_independent_list524 ..).mp elected,?_⟩
    exact (plain_root_and_legacy_kids_have_a_numeric_where_witness_iff_the_exact_original_report518 ..).mp
      ⟨w,(emitted_plain_result_is_exactly_the_report_checked_against_the_same_literal_forest524 ..).mp checked⟩
  · rintro ⟨selected,body,elected,safe,forest,known,tree,verdict,writes⟩
    obtain ⟨w,built,back⟩ :=
      every_exact_child_forest_reconstructs_without_claimed_numeric_addresses524 table distinct forest.2 known
    have raw : rawRootBit508 p = false := Bool.eq_false_iff.mpr fun cycle =>
      safe ((OpenTail414.check_raw_K2_is_original_RootCycle496 p).mp cycle)
    have exact : exactPlainG10Result524 body.body forest = r := by
      cases r
      simp only at tree verdict writes
      subst_vars
      rfl
    refine Option.bind_eq_some_iff.mpr ⟨selected,
      (original_election_is_exactly_unique_matched_seat_of_complete_independent_list524 ..).mpr elected,?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨body,the_elected_mixed_body_replays_at_the_same_physical_seat524 body,?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨table,real,?_⟩
    exact Option.bind_eq_some_iff.mpr ⟨w,built,by simp [emitFromPlainBody524,raw,back,exact]⟩

end Yulang.GeneralDeclarativeI65.I72.OriginalElection524
