import Yulang.GeneralDeclarativeI65I74G21ActualMaterializedOrigin549

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000
namespace Yulang.G21OriginalKind535.FixedEffect545
open Core.PresenceGeneration (RowTerm)
open GeneralDeclarativeI65 (Fits Model)
open Yulang.G21OriginalKind535.Actual.Cyclic537

def sameNumeralResolvedCapture : CapturedArrow :=
  {realCapture with outgoing := .var realCapture.valueName}

def sameNumeralResolvedSource :=
  withWrittenViews (fixedCaptureSource goodOriginalRows) sameNumeralResolvedCapture.views

def sameNumeralResolvedQuery : SourceQuery := (.var sameNumeralResolvedCapture.valueName,.empty)

theorem the_same_numeral_can_identify_an_opaque_fixed_value_and_a_separate_free_row :
    sameNumeralResolvedCapture.valueName = 42 ∧ sameNumeralResolvedCapture.outgoing = .var 42 ∧
    answerOlderOriginWithoutPayloadTables sameNumeralResolvedSource
      actualFrameGroundSeed previousPayloadFixtureDecls previousPayloadFixtureAssignment oldFixtureRows
      the_old_written_payload_variable_matches_the_same_fixed_arrow_in_the_current_value_frame
      previousPayloadRows_ok 1 1 1 sameNumeralResolvedQuery = some .refuted :=
  ⟨rfl,rfl,by decide⟩

theorem the_refutation_changes_the_free_row_without_overwriting_the_same_numbered_original_value :
    ∃ m : Model,
      materializeOlderOriginNoPayloadTable sameNumeralResolvedSource
        actualFrameGroundSeed previousPayloadFixtureDecls previousPayloadFixtureAssignment oldFixtureRows
        the_old_written_payload_variable_matches_the_same_fixed_arrow_in_the_current_value_frame
        previousPayloadRows_ok 1 1 1 sameNumeralResolvedQuery = some m ∧
      ScopedFit sameNumeralResolvedSource actualFrameGroundSeed m ∧
      (m.assignment 42).1 = (actualFrameGroundSeed.assignment 42).1 ∧
      (m.assignment 42).2 secondMarker ∧ m.nativeSyntax = actualFrameGroundSeed.nativeSyntax := by
  obtain ⟨p,m,prep,_,made⟩ :=
    every_old_origin_refutation_produces_an_executable_original_candidate_without_a_support_table
      the_same_numeral_can_identify_an_opaque_fixed_value_and_a_separate_free_row.2.2
  have got : recoverBalancedWrittenCaptures sameNumeralResolvedSource.current.visible =
      some sameNumeralResolvedCapture.views := rfl
  have gs : withWrittenViews sameNumeralResolvedSource p.views = sameNumeralResolvedSource := by
    rw [Option.some.inj (p.recover.symm.trans got)]
    rfl
  have source : sharedBundleFrameData sameNumeralResolvedSource =
      some ([sameNumeralResolvedCapture],goodOriginalRows,[actualRetainedSourceAtom543]) := rfl
  have fields := ((congrArg sharedBundleFrameData gs).symm.trans p.frame.sourceReads)
  rw [source] at fields
  have kept : p.frame.kept = [actualRetainedSourceAtom543] :=
    (congrArg (fun x => x.2.2) (Option.some.inj fields)).symm
  have seed : Fits (retainedValueSeedFrame543 (withWrittenViews sameNumeralResolvedSource p.views) p.frame.kept)
      actualFrameGroundSeed := by
    have eq := (congrArg (fun s => retainedValueSeedFrame543 s p.frame.kept) gs).trans
      (congrArg (retainedValueSeedFrame543 sameNumeralResolvedSource) kept)
    rw [eq]
    exact retained_native_obligations_still_hold_in_the_actual_older_payload_example
  obtain ⟨oldFit,nativeEq,_⟩ :=
    every_materialized_old_origin_counterfit_retains_the_original_source_values_and_native_syntax prep seed made
  have captured : capturedFrameData sameNumeralResolvedSource =
      some (sameNumeralResolvedCapture,goodOriginalRows,[actualRetainedSourceAtom543]) := rfl
  have cap : sameNumeralResolvedCapture.assigns actualFrameGroundSeed.assignment (supportRows sampleTable) := rfl
  have rows := every_scoped_original_fit_checks_its_derived_fixed_row_constraints captured cap oldFit
  have eq : (Term.fixed 1,Term.free 42) ∈ sameNumeralResolvedCapture.constraints :=
    List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  have subset := (fixed_constraints_append _ _ _ _).mp rows
  have witness := subset.2 _ eq secondMarker
  exact ⟨m,made,oldFit,(oldFit.2 42).symm,witness (by simp [Term.rows,supportRows,sampleTable]),nativeEq⟩

end Yulang.G21OriginalKind535.FixedEffect545
