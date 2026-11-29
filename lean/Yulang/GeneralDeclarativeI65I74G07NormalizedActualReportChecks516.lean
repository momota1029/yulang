import Yulang.GeneralDeclarativeI65I74G07ReachableSourceCellCoverage516
import Yulang.GeneralDeclarativeI65I74G07FrameCoverageIsNotAllProofTerms516

set_option maxHeartbeats 16000000
namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508.Counterexample509

def theFiniteActualC509Anchor516 := restoreFiniteOriginalReportAnchor516 oldC509WriteAnchor515

def theActualC509FrameOnlyReader516 : ReadActualEvents509 problem509 :=
  readEventFromActualFrameTable509 (erasePrecomputedOutputs516
    (originalEventPreorder509 theFiniteActualC509Anchor516.tree))

theorem restoring_observed_leaf_slots_identifies_the_irrelevant_target_variants516 (n m : Nat) :
    restoreFiniteOriginalFrame516 (leafFrameWithUnusedTarget516 n) =
      restoreFiniteOriginalFrame516 (leafFrameWithUnusedTarget516 m) := by
  rfl

theorem the_actual_finite_frame_only_reader_accepts_the_unchanged_C509_report516 :
    ∃ w, checkPostwriteFlat516 ledger509 theActualC509FrameOnlyReader516
      (.inr selectedReport509) (.inr w) = true := by
  exact any_addressed_exact_report_anchor_is_sufficient_for_an_unchanged_wire516
    ledger509 theActualC509FrameOnlyReader516 site509.key originalEndpoint509 originalEndpoint509
    actualUse509.key selectedResult509 theFiniteActualC509Anchor516
    (a_given_original_tree_is_addressable_by_its_own_frames_without_precomputed_writes516
      theFiniteActualC509Anchor516.tree)

theorem the_actual_finite_anchored_report_excludes_the_same_str_model_but_retains_int516 :
    ¬ FitsFull theFiniteActualC509Anchor516.post.state (model509 .str) ∧
    FitsFull theFiniteActualC509Anchor516.post.state (model509 .int) ∧
    theFiniteActualC509Anchor516.rows.map decodeRowWrite509 = selectedResult509.writes := by
  have str := (finite_anchoring_alters_neither_the_original_literal_report_nor_the_postfit_models516
    oldC509WriteAnchor515 (model509 .str)).2
  have int := (finite_anchoring_alters_neither_the_original_literal_report_nor_the_postfit_models516
    oldC509WriteAnchor515 (model509 .int)).2
  refine ⟨fun bad => the_str_countermodel_no_longer_fits_after_its_original_row_is_written509 (str.mp bad),
    int.mpr the_int_twin_model_really_fits_after_materialization509,?_⟩
  exact (anchor_uses_the_actual_literal_rows_in_the_original_order515 theFiniteActualC509Anchor516).1

theorem the_new_exact_postwrite_entry_checks_the_report_without_permitting_a_new_target_or_omitted_child516 :
    checkPostwriteFlat516 ledger509 proposalSource509
        (.inr (.selected site509.key originalEndpoint509 originalEndpoint509 actualUse509.key wrongDestinationReport509))
        (.inr finalWire509) = false ∧
    checkPostwriteFlat516 ledger509 proposalSource509 (.inr selectedReport509)
        (.inr (encodeSelectedPackets509 site509.key
          {cataloguedWire509 with visits := .node 0 .nil})) = false := by
  have raw : rawRootBit508 problem509 = false := by decide +kernel
  simpa only [checkPostwriteFlat516,selectedReport509,raw,Bool.false_eq_true,↓reduceIte] using
    the_prewrite_proposal_rejects_altered_actual_target_and_omitted_where_children509

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508.Counterexample509
