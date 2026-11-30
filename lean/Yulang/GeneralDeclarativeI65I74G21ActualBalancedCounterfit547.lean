import Yulang.GeneralDeclarativeI65I74G21BalancedGroundCounterfit547
import Yulang.GeneralDeclarativeI65I74G21ActualScrambledVisibleCaptures547

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
namespace Yulang.G21OriginalKind535.FixedEffect545
open GeneralDeclarativeI65 (State Model Fits)
open Yulang.G21OriginalKind535.Actual.Cyclic537

def scrambledBaseSource (second : CapturedArrow) : State :=
  withWrittenViews (samePlaceSource second) [realCapture.before, second.before, realCapture.after, second.after]

theorem a_materialized_balanced_counterexample_fits_the_real_scrambled_source_and_preserves_native_syntax :
    ∃ m, materializeBalancedGroundCounterfit (scrambledBaseSource actualSecondCompatibleCapture)
      fixedCaptureSeed compatibleSharedTable sharedFreeRowsQuery = some m ∧
      ScopedFit (scrambledBaseSource actualSecondCompatibleCapture) fixedCaptureSeed m ∧
      m.nativeSyntax = fixedCaptureSeed.nativeSyntax ∧ ¬ sourceQueryHolds sharedFreeRowsQuery m := by
  have gather : recoverBalancedWrittenCaptures (scrambledBaseSource actualSecondCompatibleCapture).current.visible
      = some (realCapture.views ++ actualSecondCompatibleCapture.views) := rfl
  have data := actual_two_compatible_captures_constrain_distinct_free_rows_at_one_place.1
  have cap := actual_two_compatible_captures_constrain_distinct_free_rows_at_one_place.2
  have bad : answerBalancedSourceGround (scrambledBaseSource actualSecondCompatibleCapture)
    compatibleSharedTable sharedFreeRowsQuery = some .refuted := by decide
  obtain ⟨m,got⟩ := any_refuted_balanced_answer_has_a_concretely_materialized_candidate
    fixedCaptureSeed gather data bad
  have checked := actual_old_native_seed_conditions_do_not_set_the_new_free_rows goodOriginalRows
  exact ⟨m,got,a_balanced_ground_counterfit_keeps_the_exact_original_visible_state_and_native_syntax
    gather data cap checked got⟩

def differentTagCapture : CapturedArrow := {actualSecondCompatibleCapture with tag := 77}

theorem balanced_syntax_at_two_headers_does_not_bypass_original_single_place_consistency :
    (recoverBalancedWrittenCaptures (scrambledBaseSource differentTagCapture).current.visible).isSome = true ∧
    answerBalancedSourceGround (scrambledBaseSource differentTagCapture) compatibleSharedTable
      sharedFreeRowsQuery = some .noModel ∧
    ¬ ∃ m, ScopedFit (scrambledBaseSource differentTagCapture) fixedCaptureSeed m := by
  have gather : recoverBalancedWrittenCaptures (scrambledBaseSource differentTagCapture).current.visible
      = some (realCapture.views ++ differentTagCapture.views) := rfl
  have read : sharedBundleFrameData
      (withWrittenViews (scrambledBaseSource differentTagCapture) (realCapture.views ++ differentTagCapture.views)) =
      some ([realCapture,differentTagCapture],goodOriginalRows,[actualRetainedSourceAtom543]) := rfl
  have evaluated : knownCapturedEffects fixedCaptureSeed.assignment (supportRows compatibleSharedTable) 0
      [realCapture,differentTagCapture] := ⟨rfl,rfl,trivial⟩
  have bad := (exact_ground_slots_validate_original_representatives_without_a_value_oracle
    fixedCaptureSeed.assignment compatibleSharedTable 0 [realCapture,differentTagCapture] evaluated).2
      (by decide)
  refine ⟨by decide,by decide,?_⟩
  rintro ⟨m,fit⟩
  exact original_shared_place_value_conflict_has_no_scoped_fit read bad
    ⟨m,(the_recovered_balanced_bundle_preserves_an_actual_old_fit_exactly gather fixedCaptureSeed m).mp fit⟩

end Yulang.G21OriginalKind535.FixedEffect545
