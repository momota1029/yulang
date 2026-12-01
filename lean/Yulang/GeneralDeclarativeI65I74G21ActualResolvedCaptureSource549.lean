import Yulang.GeneralDeclarativeI65I74G21OriginalResolvedBindingBoundary549
import Yulang.GeneralDeclarativeI65I74G21ActualBalancedLocalEvidence548

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
namespace Yulang.G21OriginalKind535.FixedEffect545
open GeneralDeclarativeI65 (Fits)
open Yulang.G21OriginalKind535.Actual.Cyclic537

def actualResolvedCaptureBinding : ResolvedArrowBinding :=
  ⟨.base .int,.base .int,.union (.occurrence firstMarker) (.union (.nil) (.occurrence secondMarker)),
    .occurrence secondMarker⟩

def actualResolvedCaptureDb : ResolvedBindingDatabase := [(42,actualResolvedCaptureBinding)]

theorem the_written_closed_effects_describe_the_preexisting_fixed_assignment :
    actualResolvedCaptureDb.AgreesWith fixedCaptureSeed.assignment := by
  intro e h
  have eEq : e = (42,actualResolvedCaptureBinding) := List.mem_singleton.mp h
  cases eEq
  have incoming : actualResolvedCaptureBinding.incoming.row = (fun o => o ∈ [firstMarker,secondMarker]) :=
    (the_collected_effect_row_is_the_independent_written_occurrence_predicate rfl).symm
  have outgoing : actualResolvedCaptureBinding.outgoing.row = (fun o => o ∈ [secondMarker]) :=
    (the_collected_effect_row_is_the_independent_written_occurrence_predicate rfl).symm
  change (fixedCaptureSeed.assignment 42).1 = actualResolvedCaptureBinding.meaning
  unfold ResolvedArrowBinding.meaning
  rw [incoming,outgoing]
  rfl

def noFixturePayload (ignored : Nat) : Option GroundPayloadCode :=
  match ignored with | _ => none

theorem noFixturePayload_ok : groundedValueFrame noFixturePayload fixedCaptureSeed.assignment := by
  intro _ _ h
  cases h

def actualResolvedSourceOffer (k : CapturedArrow) : Option (LocalCaptureEvidence fixedCaptureSeed.assignment k) :=
  offerFiniteResolvedBindings actualResolvedCaptureDb noFixturePayload
    the_written_closed_effects_describe_the_preexisting_fixed_assignment noFixturePayload_ok k

theorem actual_disjoint_written_halves_get_their_effects_from_the_old_binding_directly :
    answerOriginalResolvedCapture (scrambledBaseSource actualSecondCompatibleCapture)
      fixedCaptureSeed actualResolvedCaptureDb noFixturePayload
      the_written_closed_effects_describe_the_preexisting_fixed_assignment noFixturePayload_ok
      1 sharedFreeRowsQuery = some .refuted := by decide

theorem a_missing_fixed_binding_is_not_guessed_from_the_visible_half :
    answerOriginalResolvedCapture (scrambledBaseSource actualSecondSharedCapture)
      fixedCaptureSeed actualResolvedCaptureDb noFixturePayload
      the_written_closed_effects_describe_the_preexisting_fixed_assignment noFixturePayload_ok
      1 sharedFreeRowsQuery = none := rfl

def wrongFixturePayload : CapturedArrow :=
  {actualSecondCompatibleCapture with codomain := .pair (.base .int) (.base .int)}

theorem the_same_old_binding_with_a_mismatching_written_payload_is_not_reinterpreted :
    wrongFixturePayload.valueName = realCapture.valueName ∧
    answerOriginalResolvedCapture (scrambledBaseSource wrongFixturePayload)
      fixedCaptureSeed actualResolvedCaptureDb noFixturePayload
      the_written_closed_effects_describe_the_preexisting_fixed_assignment noFixturePayload_ok
      1 sharedFreeRowsQuery = none := ⟨rfl,rfl⟩

theorem duplicated_binding_records_leave_the_actual_source_unclassified :
    answerOriginalResolvedCapture (scrambledBaseSource actualSecondCompatibleCapture)
      fixedCaptureSeed (actualResolvedCaptureDb ++ actualResolvedCaptureDb) noFixturePayload
      (fun e h => the_written_closed_effects_describe_the_preexisting_fixed_assignment e
        (Or.elim (List.mem_append.mp h) id id)) noFixturePayload_ok 1 sharedFreeRowsQuery = none := rfl

theorem a_counterfit_from_the_written_closed_binding_preserves_the_actual_scrambled_source_and_native_syntax :
    ∃ (p : PreparedBalancedLocalCapture (scrambledBaseSource actualSecondCompatibleCapture) fixedCaptureSeed), ∃ m,
      prepareBalancedLocalCapture (scrambledBaseSource actualSecondCompatibleCapture) fixedCaptureSeed
        actualResolvedSourceOffer = some p ∧
      materializePreparedLocalCapture p.frame 1 sharedFreeRowsQuery = some m ∧
      ScopedFit (scrambledBaseSource actualSecondCompatibleCapture) fixedCaptureSeed m ∧
      m.nativeSyntax = fixedCaptureSeed.nativeSyntax ∧ ¬ sourceQueryHolds sharedFreeRowsQuery m := by
  have answer : answerOriginalWithBalancedLocalEvidence
      (scrambledBaseSource actualSecondCompatibleCapture) fixedCaptureSeed actualResolvedSourceOffer
      1 sharedFreeRowsQuery = some .refuted :=
    actual_disjoint_written_halves_get_their_effects_from_the_old_binding_directly
  unfold answerOriginalWithBalancedLocalEvidence at answer
  obtain ⟨p,gathered,outcome⟩ := Option.bind_eq_some_iff.mp answer
  obtain ⟨m,built⟩ := a_refuted_prepared_local_capture_can_materialize_a_concrete_candidate
    p.frame 1 sharedFreeRowsQuery outcome
  have recovered : recoverBalancedWrittenCaptures (scrambledBaseSource actualSecondCompatibleCapture).current.visible =
      some (realCapture.views ++ actualSecondCompatibleCapture.views) := rfl
  have state : withWrittenViews (scrambledBaseSource actualSecondCompatibleCapture) p.views =
      samePlaceSource actualSecondCompatibleCapture := by
    rw [Option.some.inj (p.recover.symm.trans recovered)]
    rfl
  have read := (congrArg sharedBundleFrameData state).symm.trans p.frame.sourceReads
  rw [actual_two_compatible_captures_constrain_distinct_free_rows_at_one_place.1] at read
  have kept : p.frame.kept = [actualRetainedSourceAtom543] :=
    (congrArg (fun x => x.2.2) (Option.some.inj read)).symm
  have seed : Fits (retainedValueSeedFrame543
    (withWrittenViews (scrambledBaseSource actualSecondCompatibleCapture) p.views) p.frame.kept)
      fixedCaptureSeed := by
    have eq := (congrArg (fun x => retainedValueSeedFrame543 x p.frame.kept) state).trans
      (congrArg (retainedValueSeedFrame543 (samePlaceSource actualSecondCompatibleCapture)) kept)
    rw [eq]
    exact actual_old_native_seed_conditions_do_not_set_the_new_free_rows goodOriginalRows
  exact ⟨p,m,gathered,built,the_balanced_materialized_model_fits_the_source_before_any_reordering
    p 1 sharedFreeRowsQuery seed built⟩

end Yulang.G21OriginalKind535.FixedEffect545
