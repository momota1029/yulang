import Yulang.GeneralDeclarativeI65I74G14OriginalEndpointRead528
import Yulang.GeneralDeclarativeI65I74G14FixtureSource528

namespace Yulang.GeneralDeclarativeI65.I72.OriginalProjection528.Fixture

theorem different_authors_replay_from_their_exact_original_origin_and_row_ordinals528 :
    readOriginalProjectionEndpoints528 actualCore528 a528 5 realEndpoints528.bounds
      ⟨0,0⟩ ⟨1,1⟩ = some realEndpoints528 := by
  apply two_original_endpoint_reads_reconstruct_the_exact_pair_without_a_center_origin528
  · exact original_endpoint_and_retained_row_can_be_replayed_at_their_exact_original_addresses528 lo528 ⟨0,0⟩ rfl rfl
  · exact original_endpoint_and_retained_row_can_be_replayed_at_their_exact_original_addresses528 hi528 ⟨1,1⟩ rfl rfl

theorem immutable_reads_decline_wrong_source_row_slot_and_the_unwritten_center528 :
    (readOriginalEndpoint528 actualCore528 10 5 ⟨1,0⟩).isNone = true ∧
    (readOriginalEndpoint528 actualCore528 10 5 ⟨0,1⟩).isNone = true ∧
    (readOriginalEndpoint528 actualCore528 11 5 ⟨0,0⟩).isNone = true ∧
    (readOriginalEndpoint528 actualCore528 12 5 ⟨2,1⟩).isNone = true := by
  decide +kernel

end Yulang.GeneralDeclarativeI65.I72.OriginalProjection528.Fixture
