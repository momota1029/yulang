import Yulang.GeneralDeclarativeI65I74G21ProjectionDiscovery536
import Yulang.GeneralDeclarativeI65I74G21TwoOriginalArguments535

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Yulang.G21OriginalKind535.ActualPair

def physicalPairs536 (xs : List DiscoveredProjection536) : List (Nat × Nat) :=
  xs.map fun x => (x.wire.lowerOrigin,x.wire.upperOrigin)

theorem independently_discover_two_original_arguments536 :
    physicalPairs536 (discoverAuthoredProjections536 s q 0 0) = [(0,1)] ∧
    physicalPairs536 (discoverAuthoredProjections536 s q 0 1) = [(2,3)] ∧
    physicalPairs536 (discoverAuthoredProjections536 s q 0 2) = [] ∧
    physicalPairs536 (discoverAuthoredProjections536 s q 1 0) = [] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem duplicate_source_receipts_are_kept_but_a_forged_issuer_is_not536 :
    let lo : GeneralDeclarativeI65.Origin := ⟨1,q.occurrence,Actual.left⟩
    let forged := { lo with issuer := [999] }
    let updated := { s with origins := s.origins ++ [lo,forged] }
    physicalPairs536 (discoverAuthoredProjections536 updated q 0 0) = [(0,1),(4,1)] := by
  rfl
end Yulang.G21OriginalKind535.ActualPair

#print axioms Yulang.G21OriginalKind535.infer_the_full_declared_tape_from_every_accepted_source536
#print axioms Yulang.G21OriginalKind535.discovery_is_exact_for_all_authored_origin_pairs536
#print axioms Yulang.G21OriginalKind535.discovery_cannot_succeed_without_two_actual_source_origins536
#print axioms Yulang.G21OriginalKind535.ActualPair.independently_discover_two_original_arguments536
#print axioms Yulang.G21OriginalKind535.ActualPair.duplicate_source_receipts_are_kept_but_a_forged_issuer_is_not536
