import Yulang.GeneralDeclarativeI65I74G07FlatRetainedEntry509
import Yulang.GeneralDeclarativeI65I74G07ScopedEnvelopeExamples509

set_option maxHeartbeats 8000000
namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508.Counterexample509

def finalWire509 : G07Wire508 := encodeSelectedPackets509 site509.key cataloguedWire509

theorem same_original_report_replays_after_writing_with_only_three_nat_lists509 :
    checkFlatRetained509 ledger509 (readOriginalEventTable509 (originalEventPreorder509 selectedTree509))
      (.inr selectedReport509) (.inr finalWire509) = false ∧
    checkFlatRetained509 twinLedger509 (readOriginalEventTable509 (originalEventPreorder509 twinTree509))
      (.inr selectedReport509) (.inr finalWire509) = true := by decide +kernel

theorem flat_nested_tree_rejects_leftover_tokens_and_missing_order_packet509 :
    (decodeCompleteVisitTree509 (packVisitTree509 orderedVisit509 ++ [91])).isSome = false ∧
    checkFlatRetained509 twinLedger509 (readOriginalEventTable509 (originalEventPreorder509 twinTree509))
      (.inr selectedReport509) (.inr {finalWire509 with orderedTree := []}) = false ∧
    checkFlatRetained509 twinLedger509 (readOriginalEventTable509 (originalEventPreorder509 twinTree509))
      (.inr selectedReport509) (.inr {finalWire509 with orderedTree := [0]}) = false := by decide +kernel

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508.Counterexample509
