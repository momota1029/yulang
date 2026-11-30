import Yulang.GeneralDeclarativeI65I74G21BalancedSourceGroundAnswers547
import Yulang.GeneralDeclarativeI65I74G21ActualGroundSharedPlace546

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
namespace Yulang.G21OriginalKind535.FixedEffect545
open GeneralDeclarativeI65 (State)

def scrambledNestedSource (second : CapturedArrow) : State :=
  withWrittenViews (nestedSharedState second)
    [nestedCaptureLeft.before,second.before,nestedCaptureLeft.after,second.after]

theorem the_original_adjacent_reader_does_not_silently_skip_the_scrambled_halves :
    (sharedBundleFrameData (scrambledNestedSource nestedCaptureCompatible)).isNone = true := by decide

theorem balanced_recovery_reads_every_original_scrambled_half :
    recoverBalancedWrittenCaptures (scrambledNestedSource nestedCaptureCompatible).current.visible =
    some (nestedCaptureLeft.views ++ nestedCaptureCompatible.views) := rfl

theorem scrambled_original_rows_still_yield_an_actual_countermodel :
    answerBalancedSourceGround (scrambledNestedSource nestedCaptureCompatible)
      compatibleSharedTable sharedFreeRowsQuery = some .refuted ∧
    ∃ m, ScopedFit (scrambledNestedSource nestedCaptureCompatible) nestedSharedSeed m ∧
      ¬ sourceQueryHolds sharedFreeRowsQuery m := by
  obtain ⟨verdict,m,old,notHolds⟩ :=
    equal_nested_values_are_not_rejected_and_keep_an_actual_fitting_refutation
  refine ⟨by decide,m,?_,notHolds⟩
  exact (the_recovered_balanced_bundle_preserves_an_actual_old_fit_exactly
    balanced_recovery_reads_every_original_scrambled_half nestedSharedSeed m).mpr old

theorem a_scrambled_actual_same_place_conflict_is_not_unknown_or_a_false_countermodel :
    answerBalancedSourceGround (scrambledNestedSource nestedCaptureRight)
      compatibleSharedTable sharedFreeRowsQuery = some .noModel ∧
    ¬ ∃ m, ScopedFit (scrambledNestedSource nestedCaptureRight) nestedSharedSeed m := by
  refine ⟨by decide,?_⟩
  have recovered : recoverBalancedWrittenCaptures (scrambledNestedSource nestedCaptureRight).current.visible =
      some (nestedCaptureLeft.views ++ nestedCaptureRight.views) := rfl
  rintro ⟨m,fit⟩
  exact reversed_nesting_is_a_genuine_conflict_in_the_original_fixed_value_frame.2
    ⟨m,(the_recovered_balanced_bundle_preserves_an_actual_old_fit_exactly recovered nestedSharedSeed m).mp fit⟩

theorem an_unmatched_real_written_half_is_left_unclassified :
    answerBalancedSourceGround
      (withWrittenViews (nestedSharedState nestedCaptureCompatible) [nestedCaptureLeft.before])
      compatibleSharedTable sharedFreeRowsQuery = none := rfl

end Yulang.G21OriginalKind535.FixedEffect545
