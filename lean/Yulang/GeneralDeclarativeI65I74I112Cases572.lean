import Yulang.GeneralDeclarativeI65I74I112Raw572
import Yulang.GeneralDeclarativeI65I74I112Report572
import Yulang.GeneralDeclarativeI65I74I112OldBoundaryControl571

set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
namespace Yulang.GeneralDeclarativeI65.I72.I112Repair571.Verified
open Positive
open OldControl
open Yulang.I107FixedGoals550.MixedOriginal (authoredRowState)
open Yulang.G21OriginalKind535.Actual (q)

theorem the_exact_checker_accepts_real_result_and_rejects_three_mutations572 :
    TestsResult checkReopenedResult572 :=
  actual_result_case_for_exact_gate _ result_check_is_exact_for_the_same_original_trace572

theorem same_election_emits_three_writes_and_rejects_the_report_substitutions572 :
    checkElectedResult572 resultSource (reportOf resultSource) = true ∧
    checkElectedResult572 resultSource droppedWrites = false ∧
    checkElectedResult572 resultSource reversedWrites = false ∧
    checkElectedResult572 resultSource swappedVerdictChildren = false := by
  simpa only [checkElectedResult572,independently_encoded_result_is_the_frozen_result572,TestsResult]
    using the_exact_checker_accepts_real_result_and_rejects_three_mutations572

/-- The executable Bool, on the real four-position source. The two
failed comparisons are separate: spoof the written child, or read
the actual other candidate (whose literal disagrees with its bounds). -/
theorem the_real_mixed_raw_lowering_accepts_four_positions_not_the_spoofs572 :
    checkOriginalChild572 authoredRowState q rawLoc rowSite (.var 6) [6,0] = true ∧
    checkOriginalChild572 authoredRowState q rawLoc unusedSite (.var 10) [0] = true ∧
    checkOriginalChild572 authoredRowState q rawLoc nextUnusedSite (.var 11) [0] = true ∧
    checkOriginalChild572 authoredRowState q rawLoc rawSite (.app 20 []) [1] = true ∧
    checkOriginalChild572 authoredRowState q rawLoc rawSite (.app 21 []) [1] = false ∧
    checkOriginalChild572 authoredRowState q otherCandidateWire rawSite (.app 21 []) [1] = false := by
  decide +kernel

end Yulang.GeneralDeclarativeI65.I72.I112Repair571.Verified
