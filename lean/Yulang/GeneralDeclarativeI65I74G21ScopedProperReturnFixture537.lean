import Yulang.GeneralDeclarativeI65I74G21ScopedProperGroundVisit537
import Yulang.GeneralDeclarativeI65I74G21AuthoredMixedRecursiveModel537

set_option maxRecDepth 31000
set_option maxHeartbeats 16000000
namespace Yulang.G21OriginalKind535.Actual.Cyclic537

open Yulang.QuotientObservation471 (ReturnsUpToEquality Wire)

def scopedProper537 :=
  readProperGroundVisit537 recursiveState537 positions537 mixedGraphTable537 mixedNodeWires537 0

theorem original_structural_root_returns_but_inspected_int_leaf_does_not537 :
    ReturnsUpToEquality mixedGraphTable537.graph 0 ∧
    scopedProper537 3 = some (.int,4) ∧ scopedProper537 1 = none ∧
    ¬ ReturnsUpToEquality mixedGraphTable537.graph 4 := by
  have site : scopedProper537 3 = some (.int,4) := by decide +kernel
  exact ⟨actual_source_backed_mixed_shape_returns_to_an_equal_observation_not_the_same_vertex537.1,
    site,by decide +kernel,selected_ground_rigid_child_cannot_supply_a_return_in_the_scoped_graph537 site⟩

theorem same_exact_table_supports_root_positive_and_proper_ground_negative537 :
    (∃ (k : Nat) (w : Wire 5 k), replayNativeTable537 recursiveState537 positions537
        mixedGraphTable537 mixedNodeWires537 0 w = some true) ∧
    (∃ (k : Nat) (w : Wire 5 k), replayNativeTable537 recursiveState537 positions537
        mixedGraphTable537 mixedNodeWires537 4 w = some false) := by
  exact ⟨actual_source_backed_mixed_shape_returns_to_an_equal_observation_not_the_same_vertex537.2,
    (accepted_proper_ground_operand_has_only_negative_exact_quotient_packets537
      original_structural_root_returns_but_inspected_int_leaf_does_not537.2.1).1⟩

theorem unsupported_other_slot_prevents_even_a_good_literal_from_minting_a_global_signed_answer537 :
    readProperGroundVisit537 unusedMissingState537 positions537 mixedGraphTable537 mixedNodeWires537 0 3 = none := by
  decide +kernel

end Yulang.G21OriginalKind535.Actual.Cyclic537
