import Yulang.GeneralDeclarativeI65I74G10PlainEmitter524
import Yulang.GeneralDeclarativeI65I74G09SiblingWireDepth523
import Yulang.GeneralDeclarativeI65I74G09FrameCatalogue523

namespace Yulang.GeneralDeclarativeI65.I72.OriginalElection524

open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open MergedAmbiguity522
open WholeMerge517
open CandidateTape485
open PreparedDeclarations463 (CheckedTable)
open ObservationAlternatives473 (Positions)
open ResidualScope508

theorem every_addressed_original_child_forest_has_a_bound_from_its_actual_table524
    {p : FullProblem} (table : List (PhysicalEvent509 p)) {qs ds}
    (forest : OriginalSelectedForest508 p qs ds)
    (here : OriginalForestAddressed509 (readOriginalEventTable509 table) forest) :
    originalG09ForestHeight523 forest ≤ g09PhysicalDepth523 table + 1 := by
  cases forest with
  | nil => simp [originalG09ForestHeight523]
  | cons head rest =>
    have a := actual_addressed_tree_height_is_bounded_by_the_original_catalogue_depth523 table head here.1
    have b := every_addressed_original_child_forest_has_a_bound_from_its_actual_table524 table rest here.2
    change max (originalG09TreeHeight523 head) (originalG09ForestHeight523 rest) ≤ _
    omega
termination_by structural forest

def producePlainForestFromCatalogue524 {p : FullProblem}
    (table : List (PhysicalEvent509 p)) (requests : List I72.Request) : Option ForestCode509 :=
  if checkDistinctActualSiblingRequests523 table then
    produceG09ForestWire523 table (g09PhysicalDepth523 table + 1) requests
  else none

theorem every_exact_child_forest_reconstructs_without_claimed_numeric_addresses524
    {p : FullProblem} (table : List (PhysicalEvent509 p))
    (distinct : checkDistinctActualSiblingRequests523 table = true) {qs ds}
    (forest : OriginalSelectedForest508 p qs ds)
    (here : OriginalForestAddressed509 (readOriginalEventTable509 table) forest) :
    ∃ w, producePlainForestFromCatalogue524 table qs = some w ∧
      replayOriginalForest509 (readOriginalEventTable509 table) qs w = some ⟨ds,forest⟩ := by
  obtain ⟨w,found,back⟩ := production_reconstructs_every_addressed_forest_with_enough_original_height523
    table distinct (g09PhysicalDepth523 table+1) forest here
    (every_addressed_original_child_forest_has_a_bound_from_its_actual_table524 table forest here)
  exact ⟨w,by simpa only [producePlainForestFromCatalogue524,distinct,ite_true] using found,back⟩

def emitG10FromEventCatalogue524 {p : FullProblem} {s : SourceLedger502 p} {n : Nat}
    (read : G09OriginalReader522 s) (table : List (PhysicalEvent509 p))
    (gd : CheckedTable p.old.state.core.current) (pos : Positions n)
    (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (permit : Nat → CandidateVisitKey485 n → Bool) (receipt : G05SignedReceipt489 n) :
    Option Checker408.Result := do
  let b ← readSignedG10PlainBody524 read gd pos rel coords permit receipt
  let wire ← producePlainForestFromCatalogue524 table b.2.body.kids
  emitFromPlainBody524 (readOriginalEventTable509 table) b.2.body wire

theorem automatic_g10_emission_is_exact_for_the_original_signed_choice_and_addressed_forest524
    {p : FullProblem} {s : SourceLedger502 p} {n : Nat}
    (read : G09OriginalReader522 s) (table : List (PhysicalEvent509 p))
    (distinct : checkDistinctActualSiblingRequests523 table = true)
    (gd : CheckedTable p.old.state.core.current) (pos : Positions n)
    (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (permit : Nat → CandidateVisitKey485 n → Bool) (receipt : G05SignedReceipt489 n)
    (report : Checker408.Result) :
    emitG10FromEventCatalogue524 read table gd pos rel coords permit receipt = some report ↔
      ∃ (chosen : Seat524) (b : OriginalPlainBody524 read chosen),
        signedOriginalSeat524 read gd pos rel coords permit receipt = some chosen ∧
        ExactPlainRootWithOriginalWhere518 (readOriginalEventTable509 table) b.body report := by
  constructor
  · intro ran
    obtain ⟨actual,got,rest⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨wire,_made,emitted⟩ := Option.bind_eq_some_iff.mp rest
    have chosen := any_g10_plain_body_comes_after_the_same_source_winner524
      read gd pos rel coords permit receipt actual.1 actual.2 got
    have checked := (emitted_plain_result_is_exactly_the_report_checked_against_the_same_literal_forest524 ..).mp emitted
    exact ⟨actual.1,actual.2,chosen,
      (plain_root_and_legacy_kids_have_a_numeric_where_witness_iff_the_exact_original_report518 ..).mp ⟨wire,checked⟩⟩
  · rintro ⟨chosen,b,yes,safe,forest,source,tree,verdict,writes⟩
    have readBody : readSignedG10PlainBody524 read gd pos rel coords permit receipt = some ⟨chosen,b⟩ := by
      simp [readSignedG10PlainBody524,yes,precise_plain_body_replays_at_its_original_elected_seat524 b]
    obtain ⟨wire,built,back⟩ :=
      every_exact_child_forest_reconstructs_without_claimed_numeric_addresses524 table distinct forest.2 source
    have raw : rawRootBit508 p = false := Bool.eq_false_iff.mpr fun cycle =>
      safe ((OpenTail414.check_raw_K2_is_original_RootCycle496 p).mp cycle)
    have shape : exactPlainG10Result524 b.body forest = report := by
      cases report
      simp only at tree verdict writes
      subst_vars
      rfl
    exact Option.bind_eq_some_iff.mpr ⟨⟨chosen,b⟩,readBody,Option.bind_eq_some_iff.mpr ⟨wire,built,
      by simp [emitFromPlainBody524,raw,back,shape]⟩⟩

def emitG10FromOriginalFrames524 {p : FullProblem} {s : SourceLedger502 p} {n : Nat}
    (read : G09OriginalReader522 s) (frames : List (PhysicalOriginalFrame509 p))
    (gd : CheckedTable p.old.state.core.current) (pos : Positions n)
    (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (permit : Nat → CandidateVisitKey485 n → Bool) (receipt : G05SignedReceipt489 n) :
    Option Checker408.Result := do
  let table ← realizeG09PhysicalFrameTable523 frames
  emitG10FromEventCatalogue524 read table gd pos rel coords permit receipt

theorem exact_original_frames_and_distinct_child_requests_suffice_for_the_same_emitted_report524
    {p : FullProblem} {s : SourceLedger502 p} {n : Nat}
    (read : G09OriginalReader522 s) (frames : List (PhysicalOriginalFrame509 p))
    (table : List (PhysicalEvent509 p)) (built : realizeG09PhysicalFrameTable523 frames = some table)
    (distinct : checkDistinctActualSiblingRequests523 table = true)
    (gd : CheckedTable p.old.state.core.current) (pos : Positions n)
    (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (permit : Nat → CandidateVisitKey485 n → Bool) (receipt : G05SignedReceipt489 n)
    (report : Checker408.Result) :
    emitG10FromOriginalFrames524 read frames gd pos rel coords permit receipt = some report ↔
      ∃ (chosen : Seat524) (b : OriginalPlainBody524 read chosen),
        signedOriginalSeat524 read gd pos rel coords permit receipt = some chosen ∧
        ExactPlainRootWithOriginalWhere518 (readEventFromActualFrameTable509 frames) b.body report := by
  have same := (actual_frame_realization_keeps_each_whole_request_at_its_literal_index523 frames table built).2
  rw [←same]
  simpa only [emitG10FromOriginalFrames524,built,Bind.bind,Option.bind] using
    automatic_g10_emission_is_exact_for_the_original_signed_choice_and_addressed_forest524
      read table distinct gd pos rel coords permit receipt report

end Yulang.GeneralDeclarativeI65.I72.OriginalElection524
