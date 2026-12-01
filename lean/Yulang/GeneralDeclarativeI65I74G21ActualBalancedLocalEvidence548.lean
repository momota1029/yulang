import Yulang.GeneralDeclarativeI65I74G21BalancedLocalCaptureEvidence548
import Yulang.GeneralDeclarativeI65I74G21ActualLocalEvidenceCapture548

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
namespace Yulang.G21OriginalKind535.FixedEffect545
open GeneralDeclarativeI65 (Fits)
open Yulang.G21OriginalKind535.Actual.Cyclic537

theorem locally_certified_effects_follow_the_genuinely_scrambled_original_source :
    answerOriginalWithBalancedLocalEvidence (scrambledBaseSource actualSecondCompatibleCapture)
      fixedCaptureSeed offerFixtureLocalEvidence 1 sharedFreeRowsQuery = some .refuted := by decide

theorem even_a_balanced_scrambled_source_without_all_actual_effect_evidence_is_unclassified :
    answerOriginalWithBalancedLocalEvidence (scrambledBaseSource actualSecondSharedCapture)
      fixedCaptureSeed offerFixtureLocalEvidence 1 sharedFreeRowsQuery = none := rfl

theorem a_materialized_locally_certified_scrambled_model_preserves_original_views_and_native_syntax :
    ∃ (p : PreparedBalancedLocalCapture (scrambledBaseSource actualSecondCompatibleCapture) fixedCaptureSeed), ∃ m,
      prepareBalancedLocalCapture (scrambledBaseSource actualSecondCompatibleCapture) fixedCaptureSeed
        offerFixtureLocalEvidence = some p ∧
      materializePreparedLocalCapture p.frame 1 sharedFreeRowsQuery = some m ∧
      ScopedFit (scrambledBaseSource actualSecondCompatibleCapture) fixedCaptureSeed m ∧
      m.nativeSyntax = fixedCaptureSeed.nativeSyntax ∧ ¬ sourceQueryHolds sharedFreeRowsQuery m := by
  have answer := locally_certified_effects_follow_the_genuinely_scrambled_original_source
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
