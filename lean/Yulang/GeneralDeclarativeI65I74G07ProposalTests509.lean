import Yulang.GeneralDeclarativeI65I74G07ProposalCatalogue509
import Yulang.GeneralDeclarativeI65I74G07FlatRetainedTests509

set_option maxHeartbeats 8000000
namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508.Counterexample509

def proposalSource509 := readOriginalEventTable509 (originalEventPreorder509 selectedTree509)

theorem original_unretained_fixture_proposes_its_real_typed_write_before_any_update509 :
    proposeFlatWrites509 ledger509 proposalSource509 site509.key
      originalEndpoint509 originalEndpoint509 actualUse509.key selectedResult509 finalWire509 =
      some (originalTreeRows509 selectedTree509) := by
  have atRoot : proposalSource509 root509 0 = some ⟨parentEvent509,selectedParent509⟩ :=
    (physical_event_table_replays_its_whole_same_request_and_no_other509 ..).mpr rfl
  have atChild : proposalSource509 child509 1 = some ⟨leafEvent509,selectedLeaf509⟩ :=
    (physical_event_table_replays_its_whole_same_request_and_no_other509 ..).mpr rfl
  have exactForest : replayOriginalForest509 proposalSource509 [child509] (.cons (.node 1 .nil) .nil) =
      some ⟨[.node 82 []],.cons (.node leafEvent509 selectedLeaf509 .nil) .nil⟩ := by
    simp [replayOriginalForest509,replayOriginalTree509,atChild,
      Bind.bind,Option.bind]
    rfl
  have exactTree : replayOriginalTree509 proposalSource509 root509 orderedVisit509 =
      some ⟨fullDict509,selectedTree509⟩ := by
    simp [orderedVisit509,replayOriginalTree509,atRoot,Bind.bind,Option.bind]
    rfl
  have exactSite := each_actual_selected_frame_site_has_the_same_physical_locator509 site509
    (show site509.frame = selectedTree509.frame from rfl)
  have decoded := selected_packets_roundtrip_using_only_the_old_three_nat_fields509 site509.key cataloguedWire509
  unfold finalWire509 proposeFlatWrites509
  rw [decoded]
  change proposeCataloguedWrites509 ledger509 proposalSource509 site509.key originalEndpoint509
    originalEndpoint509 actualUse509.key selectedResult509 cataloguedWire509 = _
  unfold proposeCataloguedWrites509
  change (match replayOriginalTree509 proposalSource509 root509 orderedVisit509 with
    | none => none
    | some ⟨_,t⟩ =>
      match readSiteInSelectedFrame509 (p := problem509) t.frame
          site509.index site509.headArgument with
      | none => none
      | some found => proposePreparedWrites509 ledger509 found.val t found.property.symm
        site509.key originalEndpoint509 originalEndpoint509 actualUse509.key selectedResult509 preparedWire509) = _
  rw [exactTree]
  change (match readSiteInSelectedFrame509 (p := problem509) selectedTree509.frame site509.index site509.headArgument with
    | none => none
    | some found => proposePreparedWrites509 ledger509 found.val selectedTree509 found.property.symm
      site509.key originalEndpoint509 originalEndpoint509 actualUse509.key selectedResult509 preparedWire509) = _
  rw [exactSite]
  let rows := originalTreeRows509 selectedTree509
  have afterCheck : checkPreparedSelected509 (appendSourceLedger509 rows ledger509)
      (appendValueSite509 rows site509) (moveSelectedTree509 rows selectedTree509) rfl site509.key
      originalEndpoint509 originalEndpoint509 actualUse509.key selectedResult509 preparedWire509 = true := by decide +kernel
  change (if checkPreparedSelected509 (appendSourceLedger509 rows ledger509)
      (appendValueSite509 rows site509) (moveSelectedTree509 rows selectedTree509) _ site509.key
      originalEndpoint509 originalEndpoint509 actualUse509.key selectedResult509 preparedWire509 then some rows else none) =
    some rows
  rw [afterCheck]
  rfl

def wrongDestinationReport509 : Checker408.Result :=
  {selectedResult509 with writes := [{(decodeRowWrite509 authoredFixedRow509) with target := ⟨76,90⟩}]}

theorem the_prewrite_proposal_rejects_altered_actual_target_and_omitted_where_children509 :
    (proposeFlatWrites509 ledger509 proposalSource509 site509.key
      originalEndpoint509 originalEndpoint509 actualUse509.key wrongDestinationReport509 finalWire509).isSome = false ∧
    (proposeFlatWrites509 ledger509 proposalSource509 site509.key
      originalEndpoint509 originalEndpoint509 actualUse509.key selectedResult509
        (encodeSelectedPackets509 site509.key {cataloguedWire509 with visits := .node 0 .nil})).isSome = false := by
  decide +kernel

theorem prewrite_acceptance_and_preserved_full_soundness_are_distinct_snapshots509 :
    FitsFull problem509.state (model509 .str) ∧
    ¬ ExactResidualEvidence508 problem509 ledger509 (model509 .str) selectedReport509 := by
  exact ⟨both_target_assignments_fit_the_full_snapshot_with_no_retention509 .str,
    original_selected_report_has_no_evidence_in_a_real_full_model509⟩

theorem accepting_the_literal_proposal_is_nonempty_in_the_postwrite_models509 :
    ∃ m, FitsFull twin509.state m ∧
      ExactResidualEvidence508 twin509 (appendSourceLedger509 (originalTreeRows509 selectedTree509) ledger509)
        m selectedReport509 := by
  refine ⟨model509 .int,the_int_twin_model_really_fits_after_materialization509,?_⟩
  exact (a_successful_flat_proposal_means_the_same_report_in_every_postwrite_fit509 ledger509 proposalSource509
    site509.key originalEndpoint509 originalEndpoint509 actualUse509.key selectedResult509 finalWire509
    (originalTreeRows509 selectedTree509)
    original_unretained_fixture_proposes_its_real_typed_write_before_any_update509).2
    (model509 .int) the_int_twin_model_really_fits_after_materialization509

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508.Counterexample509
