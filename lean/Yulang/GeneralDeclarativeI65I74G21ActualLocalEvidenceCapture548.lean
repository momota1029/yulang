import Yulang.GeneralDeclarativeI65I74G21LocalEvidenceCounterfit548
import Yulang.GeneralDeclarativeI65I74G21ActualBalancedCounterfit547

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
namespace Yulang.G21OriginalKind535.FixedEffect545
open GeneralDeclarativeI65 (Fits)
open Yulang.G21OriginalKind535.Actual.Cyclic537

def sampleLocalPair : EffectOccurrencePair := ([firstMarker,secondMarker],[secondMarker])

def offerFixtureLocalEvidence (k : CapturedArrow) :
    Option (LocalCaptureEvidence fixedCaptureSeed.assignment k) :=
  if binder : k.valueName = 42 then
    match d : k.domain, e : k.codomain with
    | .base .int, .base .int =>
        some ⟨sampleLocalPair,by
          unfold CapturedArrow.assigns
          rw [binder,d,e]
          rfl⟩
    | _,_ => none
  else none

theorem individual_certificates_assemble_the_real_compatible_fixture_table :
    (prepareLocalCaptureFrame (samePlaceSource actualSecondCompatibleCapture) fixedCaptureSeed
        offerFixtureLocalEvidence).map PreparedLocalCaptureFrame.table = some compatibleSharedTable := rfl

theorem the_two_actual_certificates_yield_a_refutation_without_passing_any_global_table :
    answerWithLocalCaptureEvidence (samePlaceSource actualSecondCompatibleCapture) fixedCaptureSeed
        offerFixtureLocalEvidence 1 sharedFreeRowsQuery = some .refuted := by decide

theorem one_uncertified_original_capture_is_unclassified_even_with_a_valid_first_certificate :
    answerWithLocalCaptureEvidence (samePlaceSource actualSecondSharedCapture) fixedCaptureSeed
        offerFixtureLocalEvidence 1 sharedFreeRowsQuery = none := rfl

theorem the_fixture_locally_certified_counterfit_preserves_actual_source_and_native_syntax :
    ∃ (p : PreparedLocalCaptureFrame (samePlaceSource actualSecondCompatibleCapture) fixedCaptureSeed), ∃ m,
      prepareLocalCaptureFrame (samePlaceSource actualSecondCompatibleCapture) fixedCaptureSeed
        offerFixtureLocalEvidence = some p ∧
      materializePreparedLocalCapture p 1 sharedFreeRowsQuery = some m ∧
      ScopedFit (samePlaceSource actualSecondCompatibleCapture) fixedCaptureSeed m ∧
      m.nativeSyntax = fixedCaptureSeed.nativeSyntax ∧
      ¬ sourceQueryHolds sharedFreeRowsQuery m := by
  have bad := the_two_actual_certificates_yield_a_refutation_without_passing_any_global_table
  unfold answerWithLocalCaptureEvidence at bad
  obtain ⟨p,gathered,refuted⟩ := Option.bind_eq_some_iff.mp bad
  obtain ⟨out,computed⟩ := a_refuted_prepared_local_capture_can_materialize_a_concrete_candidate
    p 1 sharedFreeRowsQuery refuted
  have raw := p.sourceReads
  rw [actual_two_compatible_captures_constrain_distinct_free_rows_at_one_place.1] at raw
  have keep : p.kept = [actualRetainedSourceAtom543] :=
    (congrArg (fun xx => xx.2.2) (Option.some.inj raw)).symm
  have oldSeed : Fits (retainedValueSeedFrame543 (samePlaceSource actualSecondCompatibleCapture) p.kept)
      fixedCaptureSeed := by
    rw [keep]
    exact actual_old_native_seed_conditions_do_not_set_the_new_free_rows goodOriginalRows
  exact ⟨p,out,gathered,computed,every_materialized_local_evidence_counterfit_is_an_actual_original_fit
    p 1 sharedFreeRowsQuery oldSeed computed⟩

end Yulang.G21OriginalKind535.FixedEffect545
