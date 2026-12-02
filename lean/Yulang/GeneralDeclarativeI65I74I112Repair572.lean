import Yulang.GeneralDeclarativeI65I74I112RepairGoal571
import Yulang.GeneralDeclarativeI65I74G13ActualPostfit527
import Yulang.GeneralDeclarativeI65I74G14SameModel528
import Yulang.GeneralDeclarativeI65I74G09SiblingEventObservables523

/-! I-112 round 2: use the original variable/record frame, and
authenticate the displayed result separately from election. -/
namespace Yulang.GeneralDeclarativeI65.I72.I112Repair571
open GeneralDeclarativeWhere319 (Capture)
open OriginalCenters527
open OriginalProjection528
open OriginalHandoff530
open GeneralDeclarativeWitnessTree349 (eqTree eqResult eq_tree eq_result)
open MergedAmbiguity522 (eqG09WriteSequence523 exact_sibling_write_sequence_keeps_every_literal_row_and_its_order523)

theorem reopened_G13_preserves_the_actual_repetitions572 : G13Reopened := by
  intro p f row _input
  let rows := produceCenterTape527 Capture.center row.binders p.old.root.demand.arguments
  have source := produce_center_tape_has_every_original_repetition_in_source_order527
    Capture.center row.binders p.old.root.demand.arguments
  exact ⟨rows,checkOrderedCenterTape527 Capture.center row.binders p.old.root.demand.arguments,source,
    (fun offered => center_checker_rejects_each_missing_extra_reordered_or_forged_receipt527 _ _ _ offered),
    all_exact_post_choice_center_rows_preserve_old_full_constraints_and_enforce_only_the_real_groups527 p row source⟩

theorem reopened_G14_preserves_the_same_prefit_model572 : G14Reopened := by
  intro p f sources
  exact ⟨produceProjectionTape528 sources,checkProjectionTape528 sources,rfl,
    checker_reflects_exact_original_occurrence_mask_channel_and_target_tape528 sources,
    (fun m h i => observed_required_optional_and_residual_values_exist_without_a_literal_center_read528 p (sources i) m h),
    the_full_state_after_exact_projection_writes_retains_old_constraints_and_the_real_targets528 p sources rfl⟩

theorem reopened_G16_checks_the_routes_at_that_frame572 : G16AtReopenedBoundary := by
  intro R p f x routes _nonempty
  exact ⟨checkOriginalHandoffReport530 x routes, checks_full_original_tree_and_handoffs_exactly530 x routes,
    all_and_only_original_and_new_row_obligations_after_append530 p.state (traceRows530 x.trace),
    fun route _here m fit => all_handoff_rows_are_checked_in_the_exact_original_successor530 route m fit⟩

/-- An executable check of a displayed result against an independently
produced result. In particular neither ordering nor multiplicity is
discarded from the literal writes and recursively selected children. -/
def checkReopenedResult572 (expected offered : Checker408.Result) : Bool :=
  (eqTree offered.tree expected.tree && eqResult offered.verdict expected.verdict) &&
    eqG09WriteSequence523 offered.writes expected.writes

theorem result_check_reads_the_whole_ordered_result572 (expected offered : Checker408.Result) :
    checkReopenedResult572 expected offered = true ↔ offered = expected := by
  cases offered
  cases expected
  simp [checkReopenedResult572,eq_tree,eq_result,
    exact_sibling_write_sequence_keeps_every_literal_row_and_its_order523,and_assoc]

theorem result_check_is_exact_for_the_same_original_trace572 :
    ExactResultGate checkReopenedResult572 := by
  intro R p e offered
  cases offered
  simp [result_check_reads_the_whole_ordered_result572, reportOf]

theorem reopened_G20_checks_the_original_ordered_result572 : G20ExactResult :=
  ⟨checkReopenedResult572,result_check_is_exact_for_the_same_original_trace572⟩

end Yulang.GeneralDeclarativeI65.I72.I112Repair571
