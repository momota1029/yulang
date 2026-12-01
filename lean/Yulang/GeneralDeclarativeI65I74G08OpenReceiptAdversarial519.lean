import Yulang.GeneralDeclarativeI65I74G08ActualMixedOpenRoster519

set_option maxHeartbeats 44000000
set_option maxRecDepth 52000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517.Fixture
open CandidateTape485

theorem the_same_mixed_numeric_receipt_cannot_drop_swap_or_misbind_a_physical_candidate519 :
    (mixedOpenReceipt519.map (fun out =>
      let (coords,r) := out
      let check := readOpenSignedRoster519 mixedOpenProblem519 mixedOpenChecked519 mixedOpenPositions519
          openLowerDefinedRel519 coords mixedOpenPermission519
      ((check {r with authoredTape := r.authoredTape.drop 1}).isSome,
       (check {r with authoredTape := r.authoredTape.reverse}).isSome,
       (check {r with authoredTape := r.authoredTape.map (fun (raw,w) =>
         (raw,{w with visibleOrdinal := 1 - w.visibleOrdinal}))}).isSome))) = some (false,false,false) := by
  decide +kernel

theorem the_signed_mixed_roster_rejects_the_wrong_authored_authority_and_the_missing_requested_guard519 :
    (mixedOpenReceipt519.map (fun out =>
      let (coords,r) := out
      ((readOpenSignedRoster519 mixedOpenProblem519 mixedOpenChecked519 mixedOpenPositions519
        openLowerDefinedRel519 coords (fun raw key => decide (raw = 1 ∧ key = exactOpenTagKey519)) r).isSome,
       (readOpenSignedRoster519 mixedOpenProblem519 mixedOpenChecked519 mixedOpenPositions519
        openLowerDefinedRel519 coords mixedOpenPermission519 {r with roots := []}).isSome))) = some (false,false) := by
  decide +kernel

theorem the_same_real_open_mixed_receipt_has_no_old_point_interpretation519 :
    (mixedOpenReceipt519.map fun r => (gateG05FixedReceipt491 mixedOpenProblem519 mixedOpenChecked519
      mixedOpenPositions519 openLowerDefinedRel519 r.1 mixedOpenPermission519 r.2).isSome) = some false := by
  decide +kernel

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517.Fixture
