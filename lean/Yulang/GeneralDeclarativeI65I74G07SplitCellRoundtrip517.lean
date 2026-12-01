import Yulang.GeneralDeclarativeI65I74G07SplitCellReader517

set_option maxHeartbeats 16000000
namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open GeneralDeclarativeI65 (AuthoredBodyFrame393)
open GeneralDeclarativeProducedNames325 (exact_input)
open GeneralDeclarativeWhere319 (Capture)
open RetainedFull445 (FullProblem)

def restoredPhysicalCell517 {p : FullProblem} {q : I72.Request} (cell : ActualEventCell509 p q) :
    ActualEventCell509 p q :=
  ⟨restoreOriginalEventWithFiniteFrame516 cell.1 cell.2.node,restoreOriginalSelectedEvent516 cell.1 cell.2⟩

def cellHeader517 {p : FullProblem} {q : I72.Request} (cell : ActualEventCell509 p q) :
    OriginalHeadHeader517 p q :=
  headHeaderOf517 (extractOriginalSelectedFrame516 cell)

def bodyWordsOf517 {s q} (f : AuthoredBodyFrame393 s q) : List Nat :=
  flattenPositionalFrameWords516 (encodePositionalFrameWords516 f)

theorem original_finite_body_centers_pass_the_independent_head_test517
    {p : FullProblem} {q : I72.Request} (f : OriginalSelectedFrame509 p q) :
    bodyCentersAgree517 (headHeaderOf517 f) (captureOriginalFootprint516 f.frame) = true := by
  apply List.all_eq_true.mpr
  intro n hit
  apply beq_iff_eq.mpr
  rw [decoding_finite_captures_keeps_all_original_input_binders516 f.frame n hit]
  have reads := exact_input (placed := GeneralDeclarativeFrameReadback325.placeById f.frame.decl f.frame.placement)
    (resolved := f.frame.input) f.checked hit
  rw [← congrArg Capture.center reads]
  have good := f.captures
  cases h : f.origin.pick.head <;>
    simp only [h] at good <;>
    simp only [headerCenter517,headHeaderOf517,h] <;>
    exact good n hit

theorem original_header_and_independent_words_build_the_normalized_cell_without_outputs517
    {p : FullProblem} {q : I72.Request} (cell : ActualEventCell509 p q) :
    frameFromSeparateFootprint517 (cellHeader517 cell) (captureOriginalFootprint516 cell.1.frame) =
        some (extractOriginalSelectedFrame516 (restoredPhysicalCell517 cell)) := by
  have good := original_finite_body_centers_pass_the_independent_head_test517 (extractOriginalSelectedFrame516 cell)
  change bodyCentersAgree517 (cellHeader517 cell) (captureOriginalFootprint516 cell.1.frame) = true at good
  simp only [frameFromSeparateFootprint517,good,↓reduceDIte]
  rcases cell with ⟨⟨⟨ord,d,auth,scope,pl,input⟩,head,output⟩,tape,pick,orig,selOrd,selHead,node,raw⟩
  cases orig with
  | mk candidate visible rawOrd stored rawAt actual =>
    change rawOrd = ord at selOrd
    subst ord
    rfl

theorem separate_original_head_and_words_replay_exactly_the_normalized_original_cell517
    {p : FullProblem} {q : I72.Request} (cell : ActualEventCell509 p q) :
    loadSplitCell517 (cellHeader517 cell) (bodyWordsOf517 cell.1.frame) =
      some (restoredPhysicalCell517 cell) := by
  have ready := literal_payload_without_extra_words_recovers_the_exact_finite_footprint516 cell.1.frame
  change readLiteralFramePayload516 (cellHeader517 cell).decl (bodyWordsOf517 cell.1.frame) =
    some (captureOriginalFootprint516 cell.1.frame) at ready
  simp only [loadSplitCell517,ready,Option.bind_some,
    original_header_and_independent_words_build_the_normalized_cell_without_outputs517,
    every_exact_cell_roundtrips_through_its_output_free_original_frame516]

theorem split_source_replay_preserves_the_entire_where_list_and_the_exact_literal_output517
    {p : FullProblem} {q : I72.Request} (cell : ActualEventCell509 p q) :
    ∃ replayed, loadSplitCell517 (cellHeader517 cell) (bodyWordsOf517 cell.1.frame) = some replayed ∧
      replayed.1.kids = cell.1.kids ∧ Check408.encodedEventWrites replayed.1 = Check408.encodedEventWrites cell.1 :=
  ⟨restoredPhysicalCell517 cell,separate_original_head_and_words_replay_exactly_the_normalized_original_cell517 cell,
    finite_original_event_preserves_the_entire_written_child_request_list516 cell.1 cell.2.node,
    finite_original_event_preserves_every_literal_output_row_and_its_order516 cell.1 cell.2.node⟩

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
