import Yulang.GeneralDeclarativeI65I74G21ActualOlderBoundPayload549

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16000
set_option maxHeartbeats 9000000
namespace Yulang.G21OriginalKind535.FixedEffect545
open Yulang.G21OriginalKind535.Actual.Cyclic537

def hidePreviousOutputEffect : Nat → Option ResolvedEffectTree :=
  fun n => if n = 7 then none else oldFixtureRows n

theorem removing_evidence_does_not_modify_the_actual_older_effect_assignment :
    OlderResolvedRowFrame hidePreviousOutputEffect previousPayloadFixtureAssignment := by
  intro n t got
  by_cases erased : n = 7
  · simp [hidePreviousOutputEffect,erased] at got
  · have gotOld : oldFixtureRows n = some t := by simpa [hidePreviousOutputEffect,erased] using got
    exact previousPayloadRows_ok n t gotOld

theorem missing_older_output_effect_is_unclassified_even_though_the_actual_original_has_a_model :
    answerOlderOriginWithoutPayloadTables (scrambledBaseSource actualNonliteralCapture)
      actualFrameGroundSeed previousPayloadFixtureDecls previousPayloadFixtureAssignment hidePreviousOutputEffect
      the_old_written_payload_variable_matches_the_same_fixed_arrow_in_the_current_value_frame
      removing_evidence_does_not_modify_the_actual_older_effect_assignment 1 1 1 sharedFreeRowsQuery = none ∧
    ∃ m, ScopedFit (scrambledBaseSource actualNonliteralCapture) actualFrameGroundSeed m ∧
      ¬ sourceQueryHolds sharedFreeRowsQuery m :=
  ⟨rfl,the_payload_read_refutation_has_an_actual_original_fitting_counterexample.2⟩

theorem guessing_empty_fixed_effects_can_return_an_actually_false_implication :
    answerCaptured (fixedCaptureSource goodOriginalRows) [[],[]] negativeQuery = some .implied ∧
    ∃ m, ScopedFit (fixedCaptureSource goodOriginalRows) fixedCaptureSeed m ∧
      ¬ sourceQueryHolds negativeQuery m := by
  obtain ⟨m,_,fit,_,bad⟩ := the_actual_executable_captured_counterexample_is_an_original_fit_preserving_the_nonempty_arrow
  exact ⟨by decide,m,fit,bad⟩

end Yulang.G21OriginalKind535.FixedEffect545
