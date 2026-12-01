import Yulang.GeneralDeclarativeI65I74G07FiniteSplitTables517
import Yulang.GeneralDeclarativeI65I74G07SeparateHeadBodyCaptures516

set_option maxHeartbeats 20000000
namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508

theorem a_body_suffix_is_not_a_source_packet517 {p q}
    (cell : ActualEventCell509 p q) (suffix : List Nat) (extra : suffix ≠ []) :
    loadSplitCell517 (cellHeader517 cell) (bodyWordsOf517 cell.1.frame ++ suffix) = none := by
  have no := the_original_payload_rejects_any_nonempty_trailing_data516 cell.1.frame suffix extra
  change readLiteralFramePayload516 (cellHeader517 cell).decl
    (bodyWordsOf517 cell.1.frame ++ suffix) = none at no
  simp only [loadSplitCell517,no,Option.bind_none]

namespace Counterexample509

def separatedPhysicalLeaf517 : ActualEventCell509 problem509 child509 :=
  ⟨separatedLeafEvent516,separatedLeafSelection516⟩

def separatedC509Rows517 : List (PhysicalEvent509 problem509) :=
  originalEventPreorder509 separateHeadBodyTree516

def separatedC509Read517 : SeparateOriginalInputs517 problem509 :=
  let cols := columnsOfPhysicalCells517 separatedC509Rows517
  makeSplitInputs517 cols.1 cols.2

theorem for_C509_one_original_split_source_replays_the_old_wire_even_with_different_bounds517 :
    ∃ w, checkPostwriteFlat516 ledger509 (readFromSeparateInputs517 separatedC509Read517)
      (.inr selectedReport509) (.inr w) = true := by
  let fresh := restoreFiniteOriginalReportAnchor516 exactSeparateHeadBodyAnchor516
  apply any_addressed_exact_report_anchor_is_sufficient_for_an_unchanged_wire516 _ _ _ _ _ _ _ fresh
  apply (addressed_tree_iff_every_original_cell_can_be_read_at_some_slot516 ..).mpr
  apply same_source_slots_for_one_original_anchor_cover_all_its_normalized_cells517
  intro row member
  obtain ⟨i,atI⟩ := List.mem_iff_getElem?.mp member
  change separatedC509Rows517[i]? = some row at atI
  refine ⟨i,?_,?_⟩
  · apply (physical_table_reads_just_that_original_full_request_and_slot517 ..).mpr
    simpa [separatedC509Rows517,columnsOfPhysicalCells517,List.getElem?_map] using
      congrArg (Option.map (fun old : PhysicalEvent509 problem509 =>
        (⟨old.1,cellHeader517 old.2⟩ : Sigma (OriginalHeadHeader517 problem509)))) atI
  · apply (physical_table_reads_just_that_original_full_request_and_slot517 ..).mpr
    simpa [separatedC509Rows517,columnsOfPhysicalCells517,List.getElem?_map] using
      congrArg (Option.map (fun old : PhysicalEvent509 problem509 =>
        (⟨old.1,bodyWordsOf517 old.2.1.frame⟩ : Sigma (fun _ : I72.Request => List Nat)))) atI

theorem C509_distinct_body_bounds_survive_head_and_body_readback517 :
    (readFromSeparateInputs517 separatedC509Read517 child509 1).map
      (fun e => e.1.frame.input 10) = some ⟨95,21,96⟩ := by
  have seen := finite_columns_replay_each_given_cell_without_any_computed_output_in_the_columns517
    separatedC509Rows517 1 ⟨child509,separatedPhysicalLeaf517⟩ rfl
  change readFromSeparateInputs517 separatedC509Read517 child509 1 =
    some (restoredPhysicalCell517 separatedPhysicalLeaf517) at seen
  rw [seen]
  exact congrArg some (decoding_finite_captures_keeps_all_original_input_binders516
    separatedLeafBody516 10 (by decide +kernel))

def corruptLeafWords517 : List Nat := (bodyWordsOf517 separatedLeafBody516).set 1 22

theorem the_same_leaf_source_refuses_a_replacement_center_even_when_the_shape_parses517 :
    (readLiteralFramePayload516 leaf509 corruptLeafWords517).isSome = true ∧
      (loadSplitCell517 (cellHeader517 separatedPhysicalLeaf517) corruptLeafWords517).isSome = false := by
  constructor <;> decide +kernel

end Counterexample509
end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
