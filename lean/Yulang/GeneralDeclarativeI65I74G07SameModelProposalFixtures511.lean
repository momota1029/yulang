import Yulang.GeneralDeclarativeI65I74G07SameModelProposedWrites511
import Yulang.GeneralDeclarativeI65I74G07FiniteCatalogueFixture510

set_option maxHeartbeats 24000000

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508.Counterexample509
open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)

theorem the_unretained_int_model_already_reads_the_exact_original_report511 :
    problem509.state.retained = [] ∧ FitsFull problem509.state (model509 .int) ∧
      ExactResidualEvidence508 problem509 ledger509 (model509 .int) selectedReport509 := by
  have fits := both_target_assignments_fit_the_full_snapshot_with_no_retention509 .int
  have rowMean :=
    ((appending_original_target_rows_keeps_all_old_constraints509 problem509
      (originalTreeRows509 selectedTree509) (model509 .int)).mp
      the_int_twin_model_really_fits_after_materialization509).2
  exact ⟨rfl,fits,
    an_accepted_prewrite_packet_has_pointwise_original_meaning_without_mutating_the_snapshot511 ledger509
      proposalSource509 site509.key originalEndpoint509 originalEndpoint509 actualUse509.key selectedResult509
      finalWire509 (originalTreeRows509 selectedTree509)
      original_unretained_fixture_proposes_its_real_typed_write_before_any_update509 (model509 .int) fits.1 rowMean⟩

theorem the_same_unretained_str_model_still_has_no_report_meaning511 :
    FitsFull problem509.state (model509 .str) ∧
       ¬ ExactResidualEvidence508 problem509 ledger509 (model509 .str) selectedReport509 :=
  ⟨both_target_assignments_fit_the_full_snapshot_with_no_retention509 .str,
    original_selected_report_has_no_evidence_in_a_real_full_model509⟩

def rootWithoutOutput511 : I72.Request := {root509 with demand := {root509.demand with outputs := []}}
def noWriteProblem511 : FullProblem := atOriginalRequest510 problem509 rootWithoutOutput511

def ledgerNoWrite511 : SourceLedger502 noWriteProblem511 :=
  ⟨ledger509.done,ledger509.backed,ledger509.table,[],ledger509.tableAttached,ledger509.released,ledger509.visible⟩

def noWriteParent511 : PinnedFrameInputs510 noWriteProblem511 rootWithoutOutput511 :=
  ⟨⟨originalFixturePlacement510,visibleParentChecked510,fun _ _ _ _ => none⟩,
    [some {parentBinders510 with request := rootWithoutOutput511}]⟩

def noWriteLeaf511 : PinnedFrameInputs510 noWriteProblem511 child509 :=
  ⟨⟨originalFixturePlacement510,visibleLeafChecked510,fun _ _ _ _ => none⟩,[some leafBinders510]⟩

def noWriteInputs511 : List (PhysicalPinnedSource510 noWriteProblem511) :=
  [⟨rootWithoutOutput511,noWriteParent511⟩,⟨child509,noWriteLeaf511⟩]

def computedOutputlessProposal511 :=
  deriveProposalAtTableBound510 ledgerNoWrite511 noWriteInputs511 site509.key originalEndpoint509
    originalEndpoint509 actualUse509.key preparedWire509

theorem the_scoped_source_reader_also_has_a_real_outputless_proposal511 :
    computedOutputlessProposal511.map (fun r => (packVisitTree509 r.visits,r.report.writes.length)) =
      some (packVisitTree509 orderedVisit509,0) := by decide +kernel

theorem actual_outputless_scoped_proposal_has_same_state_meaning_even_in_the_old_str_model511 :
    ∃ actual : DerivedOriginalProposal510 noWriteProblem511,
      computedOutputlessProposal511 = some actual ∧ actual.report.writes = [] ∧
      FitsFull noWriteProblem511.state (model509 .str) ∧
      ExactResidualEvidence508 noWriteProblem511 ledgerNoWrite511 (model509 .str)
        (.selected site509.key originalEndpoint509 originalEndpoint509 actualUse509.key actual.report) := by
  obtain ⟨a,read,equal⟩ := Option.map_eq_some_iff.mp the_scoped_source_reader_also_has_a_real_outputless_proposal511
  have empty : a.report.writes = [] :=
    List.length_eq_zero_iff.mp (congrArg Prod.snd equal)
  have ends := produced_proposal_has_the_same_original_tree_and_checked_old_wire510
    ledgerNoWrite511 noWriteInputs511 _ site509.key originalEndpoint509 originalEndpoint509
    actualUse509.key preparedWire509 a read
  have fits : FitsFull noWriteProblem511.state (model509 .str) :=
    both_target_assignments_fit_the_full_snapshot_with_no_retention509 .str
  exact ⟨a,read,empty,fits,an_accepted_report_without_writes_already_has_meaning_in_all_old_full_fits511
    ledgerNoWrite511 (readEventsFromPinnedInputs510 noWriteInputs511) site509.key originalEndpoint509 originalEndpoint509
    actualUse509.key a.report a.wire a.rows ends.2.2.2 empty _ fits⟩

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508.Counterexample509
