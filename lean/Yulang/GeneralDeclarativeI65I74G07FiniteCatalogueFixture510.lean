import Yulang.GeneralDeclarativeI65I74G07FiniteClosedCatalogue510
import Yulang.GeneralDeclarativeI65I74G07DerivedProposalFixture510

set_option maxHeartbeats 30000000

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508.Counterexample509

theorem actual_request_depth_computes_two_without_owner_fuel510 :
    tableVisitDepth510 exactPinnedSources510 root509 = 2 ∧
      (planAtTableBound510 exactPinnedSources510 root509).map packVisitTree509 =
        some (packVisitTree509 orderedVisit509) := by
  decide +kernel

theorem original_named_fixture_catalogue_is_closed_for_its_actual_where_requests510 :
    SourceCatalogueClosed510 (locateUniquePinnedEvent510 exactPinnedSources510) root509 := by
  apply (finite_table_planner_has_a_result_exactly_when_original_requests_are_closed510 ..).mp
  decide +kernel

theorem deleting_the_actual_where_row_leaves_the_source_catalogue_not_closed510 :
    ¬ SourceCatalogueClosed510 (locateUniquePinnedEvent510 (exactPinnedSources510.take 1)) root509 := by
  intro claimed
  have actual := (finite_table_planner_has_a_result_exactly_when_original_requests_are_closed510 ..).mpr claimed
  have no : (planAtTableBound510 (exactPinnedSources510.take 1) root509).isSome = false := by
    decide +kernel
  exact Bool.noConfusion (no.symm.trans actual)

theorem end_to_end_prewrite_proposal_needs_no_numeric_bound_from_the_witness510 :
    (deriveProposalAtTableBound510 ledger509 exactPinnedSources510 site509.key
      originalEndpoint509 originalEndpoint509 actualUse509.key preparedWire509).map
      (fun a => a.report.writes.map fun w => w.target.target) = some [89] := by
  decide +kernel

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508.Counterexample509
