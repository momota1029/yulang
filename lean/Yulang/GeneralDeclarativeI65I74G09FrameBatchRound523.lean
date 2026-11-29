import Yulang.GeneralDeclarativeI65I74G09OriginalFrameTransport523

set_option maxHeartbeats 55000000
namespace Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522
open RetainedFull445 (FullProblem)
open ResidualScope508

/-- Read a complete finite original sibling batch. Missing frames,
B6 data or an ambiguous source-table observation are unavailability
of this adapter, not a declaration of rejection. -/
def collectG09OriginalFrameBatch523 {p : FullProblem}
    (frames : List (PhysicalOriginalFrame509 p))
    (owner : I72.Request) (ownerSlot whereIdx : Nat) :
    Option (List (RetainedEquation p.state.base)) := do
  let events ← realizeG09PhysicalFrameTable523 frames
  let wire ← produceG09ObservedSiblingPass523 events owner ownerSlot whereIdx
  readG09SiblingRows523 (readOriginalEventTable509 events) owner ownerSlot whereIdx wire

theorem collected_g09_frame_rows_are_the_independently_read_original_wheres523
    {p : FullProblem} (frames : List (PhysicalOriginalFrame509 p))
    (owner : I72.Request) (ownerSlot whereIdx : Nat)
    (rows : List (RetainedEquation p.state.base))
    (found : collectG09OriginalFrameBatch523 frames owner ownerSlot whereIdx = some rows) :
    OriginalG09SiblingRows523 (readEventFromActualFrameTable509 frames) owner ownerSlot whereIdx rows := by
  obtain ⟨table,atTable,trace⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨wire,_,resolved⟩ := Option.bind_eq_some_iff.mp trace
  have source := a_read_g09_sibling_pass_has_all_other_literal_children_and_exact_original_rows523
    (readOriginalEventTable509 table) owner ownerSlot whereIdx wire rows resolved
  rw [(actual_frame_realization_keeps_each_whole_request_at_its_literal_index523 frames table atTable).2] at source
  exact source

/-- Repeat the same independent authored scope, now with its actual
new rows retained. The original frames are not changed, and B6 is
read again. The conclusion is a retained-row phase, not global
stability across a change in source assignments or author scope. -/
theorem applying_the_actual_new_b6_rows_and_rereading_identical_source_frames_verifies_a_quiet_round523
    {p : FullProblem} (frames : List (PhysicalOriginalFrame509 p))
    (owner : I72.Request) (ownerSlot whereIdx : Nat)
    (rows : List (RetainedEquation p.state.base))
    (found : collectG09OriginalFrameBatch523 frames owner ownerSlot whereIdx = some rows) :
    let added := novelG09Rows523 p rows
    let after := retargetG09PhysicalFrameTable523 added frames
    ∃ observed, collectG09OriginalFrameBatch523 after owner ownerSlot whereIdx = some observed ∧
      observed.map decodeRowWrite509 = rows.map decodeRowWrite509 ∧
      g09EpochFromRetainedRows523 (applyNovelG09Rows523 p rows) true observed = .stableFileEnd := by
  obtain ⟨table,atTable,trace⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨wire,readWire,seen⟩ := Option.bind_eq_some_iff.mp trace
  have known := a_read_g09_sibling_pass_has_all_other_literal_children_and_exact_original_rows523
    (readOriginalEventTable509 table) owner ownerSlot whereIdx wire rows seen
  have anchored := the_original_sibling_table_can_reproduce_the_same_batch_after_installing_only_its_fresh_rows523 table known
  have ok : checkG09TableObservations523 table = true := by
    cases h : checkG09TableObservations523 table with
    | true => rfl
    | false => simp [produceG09ObservedSiblingPass523,h] at readWire
  let added := novelG09Rows523 p rows
  let after := retargetG09PhysicalFrameTable523 added frames
  let events := retargetG09PhysicalTable523 added table
  have realized : realizeG09PhysicalFrameTable523 after = some events := by
    simp [after,events,the_entire_ordered_original_frame_table_can_be_reread_after_retained_only_additions523,atTable]
  have accepted : checkG09TableObservations523 events = true :=
    (the_exact_g09_event_observations_are_unchanged_in_a_retained_only_move523 added table).trans ok
  obtain ⟨w,observed,replayed,rowsFound,physicallyEqual⟩ :=
    any_independently_addressed_sibling_slice_replays_its_exact_physical_observation_after_automatic_generation523
      events accepted owner ownerSlot whereIdx rows anchored.1
  have stable := (g09_retained_epoch_is_final_iff_at_file_end_with_no_novel_literal_sibling_write523 ..).mpr
    ⟨rfl,anchored.2⟩
  have afterRead : collectG09OriginalFrameBatch523 after owner ownerSlot whereIdx = some observed := by
    simp [collectG09OriginalFrameBatch523,realized,replayed,rowsFound]
  exact ⟨observed,afterRead,physicallyEqual,
    (same_exact_physical_write_observations_give_the_same_final_retained_phase523 true physicallyEqual).trans stable⟩

end Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522
