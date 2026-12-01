import Yulang.GeneralDeclarativeI65I74G21ActualResolvedCaptureSource549

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Yulang.G21OriginalKind535.FixedEffect545
open GeneralDeclarativeI65 (Fits)
open Yulang.G21OriginalKind535.Actual.Cyclic537

def secondResolvedCaptureBinding : ResolvedArrowBinding :=
  ⟨.base .int,.base .int,.occurrence firstMarker,.union (.nil) (.occurrence thirdMarker)⟩

def twoResolvedOriginalBindings : ResolvedBindingDatabase :=
  [(43,secondResolvedCaptureBinding),(42,actualResolvedCaptureBinding)]

theorem the_two_closed_binding_records_match_the_two_distinct_original_fixed_values :
    twoResolvedOriginalBindings.AgreesWith originalBundleSeed.assignment := by
  intro e h
  simp only [twoResolvedOriginalBindings,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · have incoming : secondResolvedCaptureBinding.incoming.row = (fun o => o ∈ [firstMarker]) :=
      (the_collected_effect_row_is_the_independent_written_occurrence_predicate rfl).symm
    have outgoing : secondResolvedCaptureBinding.outgoing.row = (fun o => o ∈ [thirdMarker]) :=
      (the_collected_effect_row_is_the_independent_written_occurrence_predicate rfl).symm
    change (originalBundleSeed.assignment 43).1 = secondResolvedCaptureBinding.meaning
    unfold ResolvedArrowBinding.meaning
    rw [incoming,outgoing]
    rfl
  · change (originalBundleSeed.assignment 42).1 = actualResolvedCaptureBinding.meaning
    change (fixedCaptureSeed.assignment 42).1 = actualResolvedCaptureBinding.meaning
    exact the_written_closed_effects_describe_the_preexisting_fixed_assignment _ (List.Mem.head _)

theorem noFixturePayload_bundle_ok : groundedValueFrame noFixturePayload originalBundleSeed.assignment := by
  intro _ _ h
  cases h

def answersTwoClosedBindings (s : GeneralDeclarativeI65.State) (q : SourceQuery) : Option Answer :=
  answerOriginalResolvedCapture s originalBundleSeed twoResolvedOriginalBindings noFixturePayload
    the_two_closed_binding_records_match_the_two_distinct_original_fixed_values noFixturePayload_bundle_ok 1 q

theorem the_two_distinct_bindings_compute_all_three_answers_using_actual_original_places :
    answersTwoClosedBindings (scrambledBaseSource secondRealCapture) (.var 19,.var 5) = some .implied ∧
    answersTwoClosedBindings (scrambledBaseSource secondRealCapture) (.var 27,.var 7) = some .refuted ∧
    answersTwoClosedBindings (scrambledBaseSource actualSecondSharedCapture) negativeQuery = some .noModel := by decide

theorem the_closed_binding_same_place_no_model_is_a_genuine_original_conflict :
    answersTwoClosedBindings (scrambledBaseSource actualSecondSharedCapture) negativeQuery = some .noModel ∧
    ¬ ∃ m, ScopedFit (scrambledBaseSource actualSecondSharedCapture) originalBundleSeed m := by
  refine ⟨the_two_distinct_bindings_compute_all_three_answers_using_actual_original_places.2.2,?_⟩
  intro h
  apply two_original_shared_place_arrows_with_incompatible_effects_have_no_scoped_fit.2
  obtain ⟨m,fit⟩ := h
  have recovered : recoverBalancedWrittenCaptures (scrambledBaseSource actualSecondSharedCapture).current.visible =
      some (realCapture.views ++ actualSecondSharedCapture.views) := rfl
  exact ⟨m,(the_recovered_balanced_bundle_preserves_an_actual_old_fit_exactly recovered originalBundleSeed m).mp fit⟩

end Yulang.G21OriginalKind535.FixedEffect545
