import Yulang.GeneralDeclarativeI65I74G21MaterializeFromOlderOrigins549
import Yulang.GeneralDeclarativeI65I74G21ActualOlderBoundPayload549

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16000
set_option maxHeartbeats 11000000
namespace Yulang.G21OriginalKind535.FixedEffect545
open GeneralDeclarativeI65 (Fits Model)
open Yulang.G21OriginalKind535.Actual
open Yulang.G21OriginalKind535.Actual.Cyclic537

abbrev olderPayloadSource549 := scrambledBaseSource actualNonliteralCapture

theorem retained_native_obligations_still_hold_in_the_actual_older_payload_example :
    Fits (retainedValueSeedFrame543 (samePlaceSource actualNonliteralCapture)
      [actualRetainedSourceAtom543]) actualFrameGroundSeed := by
  have prior := actual_old_native_seed_conditions_do_not_set_the_new_free_rows goodOriginalRows
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,prior.2⟩
  · intro a ha
    change a ∈ [actualRetainedSourceAtom543] at ha
    obtain rfl := List.mem_singleton.mp ha
    exact CommonNominalFullCarrier.subtype_refl _
  · intro _ h
    cases h
  · intro eq h
    change eq ∈ [sameNumberRaw537,secondRawNominal537,rawLeaf] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    · exact existing_kernel_recursive_block_is_equivalent_to_its_one_step_unfolding537
    · exact existing_kernel_recursive_block_is_equivalent_to_its_one_step_unfolding537
    · exact ⟨CommonNominalFullCarrier.subtype_refl _,CommonNominalFullCarrier.subtype_refl _⟩
  · intro _ h
    cases h

theorem the_direct_old_binding_reader_constructs_a_native_preserving_fit_of_the_real_original_scrambled_source :
    ∃ m : Model,
      materializeOlderOriginNoPayloadTable olderPayloadSource549
        actualFrameGroundSeed previousPayloadFixtureDecls previousPayloadFixtureAssignment oldFixtureRows
        the_old_written_payload_variable_matches_the_same_fixed_arrow_in_the_current_value_frame
        previousPayloadRows_ok 1 1 1 sharedFreeRowsQuery = some m ∧
      ScopedFit olderPayloadSource549 actualFrameGroundSeed m ∧
      m.nativeSyntax = actualFrameGroundSeed.nativeSyntax ∧ ¬ sourceQueryHolds sharedFreeRowsQuery m := by
  have verdict := actual_old_and_new_written_variables_are_read_automatically_from_two_preserved_value_frames.1
  unfold actualPreviousPayloadAnswer at verdict
  obtain ⟨p,m,prep,_,built⟩ :=
    every_old_origin_refutation_produces_an_executable_original_candidate_without_a_support_table verdict
  have gather : recoverBalancedWrittenCaptures olderPayloadSource549.current.visible =
      some (realCapture.views ++ actualNonliteralCapture.views) := rfl
  have ordered : withWrittenViews olderPayloadSource549 p.views = samePlaceSource actualNonliteralCapture := by
    rw [Option.some.inj (p.recover.symm.trans gather)]
    rfl
  have read := (congrArg sharedBundleFrameData ordered).symm.trans p.frame.sourceReads
  rw [unsupported_value_type_in_an_original_capture_is_unknown_not_a_false_rejection.1] at read
  have kept : p.frame.kept = [actualRetainedSourceAtom543] :=
    (congrArg (fun x => x.2.2) (Option.some.inj read)).symm
  have seed : Fits (retainedValueSeedFrame543 (withWrittenViews olderPayloadSource549 p.views) p.frame.kept)
      actualFrameGroundSeed := by
    have eq := (congrArg (fun s => retainedValueSeedFrame543 s p.frame.kept) ordered).trans
      (congrArg (retainedValueSeedFrame543 (samePlaceSource actualNonliteralCapture)) kept)
    rw [eq]
    exact retained_native_obligations_still_hold_in_the_actual_older_payload_example
  exact ⟨m,built,every_materialized_old_origin_counterfit_retains_the_original_source_values_and_native_syntax
    prep seed built⟩

end Yulang.G21OriginalKind535.FixedEffect545
