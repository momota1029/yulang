import Yulang.GeneralDeclarativeI65I74G21AutomaticTapeReplay536
import Yulang.GeneralDeclarativeI65I74G21TwoOriginalArguments535

set_option maxRecDepth 20000
set_option maxHeartbeats 12000000
namespace Yulang.G21OriginalKind535.ActualPair

def originPairs (xs : List DiscoveredProjection536) : List (Nat × Nat) :=
  xs.map fun c => (c.wire.lowerOrigin,c.wire.upperOrigin)

def staticReplay536 :=
  (discoverEveryInput536 s q 0).bind fun xs =>
    projectAllAuthoredInputs536 s q 0 (xs.map DiscoveredProjection536.cell)

theorem authored_pair_is_computed_and_replays_without_receipt536 :
    (discoverEveryInput536 s q 0).map originPairs = some [(0,1),(2,3)] ∧
    staticReplay536.isSome = true ∧
    discoverEveryInput536 {s with origins := s.origins.take 3} q 0 = none ∧
    discoverEveryInput536 s q 1 = none := by
  exact ⟨rfl,rfl,rfl,rfl⟩
end Yulang.G21OriginalKind535.ActualPair

#print axioms Yulang.G21OriginalKind535.every_argument_discovery_exists_iff_the_original_scoped_source_is_complete536
#print axioms Yulang.G21OriginalKind535.selecting_the_first_receipt_does_not_change_any_fitted_authored_code536
#print axioms Yulang.G21OriginalKind535.discover_input_reads_exact_source536
#print axioms Yulang.G21OriginalKind535.complete_discovery_retains_every_candidate_input_index536
#print axioms Yulang.G21OriginalKind535.generated_original_tape_replays_without_a_supplied_origin_cert536
#print axioms Yulang.G21OriginalKind535.ActualPair.authored_pair_is_computed_and_replays_without_receipt536
