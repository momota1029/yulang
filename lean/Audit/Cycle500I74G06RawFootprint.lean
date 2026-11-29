import Yulang.GeneralDeclarativeI65I74G06RawFootprint500
import Yulang.GeneralDeclarativeI65I74G06MixedFrameFixture500

namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498.Fixture500

theorem all_mixed_changes_keep_raw_and_projected_graph_input_unchanged500
    (change : Perturbation500) :
    G06ObservedGraphsAgree500 (ordinary500 .none) (ordinary500 change) := by
  cases change <;> exact ⟨rfl,rfl⟩

theorem neither_raw_k2_nor_support_lookup_accounts_for_native_rejection500
    (change : Perturbation500) (t : GeneralDeclarativeWitnessOrigins350.Table)
    (slot : Nat) (q : GeneralDeclarativeDemand320.Demand) :
    OpenTail414.checkRawDemandCycle496 (ordinary500 .none) q =
      OpenTail414.checkRawDemandCycle496 (ordinary500 change) q ∧
    OpenTail414.checkProjectedConstructor496 (ordinary500 .none) t slot =
      OpenTail414.checkProjectedConstructor496 (ordinary500 change) t slot :=
  let same := all_mixed_changes_keep_raw_and_projected_graph_input_unchanged500 change
  ⟨g06_raw_request_test_reads_only_the_retained_graph_footprint500 same q,
    g06_projected_lower_computation_reads_only_the_retained_graph_footprint500 same t slot⟩

#print axioms g06_projected_lower_computation_reads_only_the_retained_graph_footprint500
#print axioms g06_raw_site_test_reads_only_the_retained_graph_footprint500
#print axioms g06_raw_request_test_reads_only_the_retained_graph_footprint500
#print axioms all_mixed_changes_keep_raw_and_projected_graph_input_unchanged500
#print axioms neither_raw_k2_nor_support_lookup_accounts_for_native_rejection500

end Yulang.GeneralDeclarativeI65.I72.G06Scope498.Fixture500
