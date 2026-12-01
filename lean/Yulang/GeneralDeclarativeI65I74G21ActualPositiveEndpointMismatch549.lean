import Yulang.GeneralDeclarativeI65I74G21ReadPositiveEndpointMismatch549
import Yulang.GeneralDeclarativeI65I74G21ActualOlderBoundPayload549

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16000
set_option maxHeartbeats 9000000
namespace Yulang.G21OriginalKind535.FixedEffect545

theorem a_pair_payload_replacing_the_old_scalar_is_an_actual_obstruction_in_the_unmodified_written_source :
    checkClosedEndpointMismatch noFixturePayload actualResolvedCaptureBinding wrongFixturePayload = true ∧
    ¬ ∃ m, ScopedFit (scrambledBaseSource wrongFixturePayload) fixedCaptureSeed m := by
  let s := scrambledBaseSource wrongFixturePayload
  have val : (fixedCaptureSeed.assignment wrongFixturePayload.valueName).1 = actualResolvedCaptureBinding.meaning :=
    the_written_closed_effects_describe_the_preexisting_fixed_assignment _ (List.Mem.head _)
  have left : wrongFixturePayload.before ∈ s.current.visible := List.Mem.tail _ (List.Mem.head _)
  have right : wrongFixturePayload.after ∈ s.current.visible :=
    List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  refine ⟨rfl,?_⟩
  exact a_positive_code_mismatch_is_a_real_obstruction_for_the_exact_original_visible_pair
    s fixedCaptureSeed noFixturePayload noFixturePayload_ok actualResolvedCaptureBinding wrongFixturePayload
    val left right rfl rfl rfl

theorem an_unread_payload_neither_claims_a_mismatch_nor_eliminates_a_real_fit :
    checkClosedEndpointMismatch noFixturePayload actualResolvedCaptureBinding actualNonliteralCapture = false ∧
    ∃ m, ScopedFit (scrambledBaseSource actualNonliteralCapture) actualFrameGroundSeed m :=
  ⟨rfl,by
    obtain ⟨m,h,_⟩ := the_payload_read_refutation_has_an_actual_original_fitting_counterexample.2
    exact ⟨m,h⟩⟩

end Yulang.G21OriginalKind535.FixedEffect545
