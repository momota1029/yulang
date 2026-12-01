import Yulang.GeneralDeclarativeI65I74G21CheckedPositiveHeadsAndFiniteRows549
import Yulang.GeneralDeclarativeI65I74G21MissingOriginIsNotEmpty549

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16000
set_option maxHeartbeats 11000000
namespace Yulang.G21OriginalKind535.FixedEffect545
open GeneralDeclarativeI65 (State)
open Yulang.G21OriginalKind535.Actual.Cyclic537

def actualOldHeadLaneFixture (s : State) (od nd : Nat) : Option Answer :=
  checkPositiveHeadsThenFiniteRows s actualFrameGroundSeed previousPayloadFixtureDecls
    previousPayloadFixtureAssignment hidePreviousOutputEffect
    the_old_written_payload_variable_matches_the_same_fixed_arrow_in_the_current_value_frame
    removing_evidence_does_not_modify_the_actual_older_effect_assignment od nd 1 sharedFreeRowsQuery

theorem the_original_typed_clash_is_detected_even_with_the_old_output_effect_evidence_absent :
    actualOldHeadLaneFixture (scrambledBaseSource wrongFixturePayload) 1 1 = some .noModel ∧
    answerOlderOriginWithoutPayloadTables (scrambledBaseSource wrongFixturePayload)
      actualFrameGroundSeed previousPayloadFixtureDecls previousPayloadFixtureAssignment hidePreviousOutputEffect
      the_old_written_payload_variable_matches_the_same_fixed_arrow_in_the_current_value_frame
      removing_evidence_does_not_modify_the_actual_older_effect_assignment 1 1 1 sharedFreeRowsQuery = none ∧
    ¬ ∃ m, ScopedFit (scrambledBaseSource wrongFixturePayload) actualFrameGroundSeed m := by
  refine ⟨rfl,rfl,?_⟩
  exact a_positive_original_source_obstruction_without_a_row_table_excludes_all_actual_original_fits
    (scrambledBaseSource wrongFixturePayload) actualFrameGroundSeed previousPayloadFixtureAssignment
    previousPayloadFixtureDecls the_old_written_payload_variable_matches_the_same_fixed_arrow_in_the_current_value_frame
    1 1 rfl

theorem a_missing_old_row_or_an_unread_old_type_is_not_mistaken_for_an_actual_head_mismatch :
    actualOldHeadLaneFixture (scrambledBaseSource actualNonliteralCapture) 1 1 = none ∧
    actualOldHeadLaneFixture (scrambledBaseSource wrongFixturePayload) 0 1 = none ∧
    ∃ m, ScopedFit (scrambledBaseSource actualNonliteralCapture) actualFrameGroundSeed m := by
  obtain ⟨m,fit,_⟩ := missing_older_output_effect_is_unclassified_even_though_the_actual_original_has_a_model.2
  exact ⟨rfl,rfl,m,fit⟩

end Yulang.G21OriginalKind535.FixedEffect545
