import Yulang.GeneralDeclarativeI65I74G21ReplaceFiniteCapturePresentation548
import Yulang.GeneralDeclarativeI65I74G21ActualBalancedLocalEvidence548

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
namespace Yulang.G21OriginalKind535.FixedEffect545

def offerDuplicatedFixtureEvidence (k : CapturedArrow) :
    Option (LocalCaptureEvidence fixedCaptureSeed.assignment k) :=
  (offerFixtureLocalEvidence k).map (fun first =>
    replaceCaptureOccurrencePresentation first
      (first.rows.1.reverse ++ first.rows.1,first.rows.2 ++ first.rows.2)
      (fun x => by simp)
      (fun x => by simp))

theorem duplicate_and_reordered_support_lists_make_a_different_actual_packed_table :
    (prepareLocalCaptureFrame (samePlaceSource actualSecondCompatibleCapture) fixedCaptureSeed
      offerDuplicatedFixtureEvidence).map PreparedLocalCaptureFrame.table ≠
      (prepareLocalCaptureFrame (samePlaceSource actualSecondCompatibleCapture) fixedCaptureSeed
      offerFixtureLocalEvidence).map PreparedLocalCaptureFrame.table := by decide

theorem duplicates_in_the_provider_do_not_change_the_answer_on_the_real_scrambled_source :
    answerOriginalWithBalancedLocalEvidence (scrambledBaseSource actualSecondCompatibleCapture)
      fixedCaptureSeed offerDuplicatedFixtureEvidence 1 sharedFreeRowsQuery = some .refuted ∧
    answerOriginalWithBalancedLocalEvidence (scrambledBaseSource actualSecondCompatibleCapture)
      fixedCaptureSeed offerFixtureLocalEvidence 1 sharedFreeRowsQuery = some .refuted := by decide

end Yulang.G21OriginalKind535.FixedEffect545
