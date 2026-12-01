import Yulang.GeneralDeclarativeI65I74G21ReadPayloadFromOlderAndCurrent549
import Yulang.GeneralDeclarativeI65I74G21ActualOlderOrigin549
import Yulang.GeneralDeclarativeI65I74G21ActualFrameVariableGroundAnswer547

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000
namespace Yulang.G21OriginalKind535.FixedEffect545
open Core.PresenceGeneration (TyTerm)
open Yulang.G21OriginalKind535.Actual.Cyclic537

def previousPayloadFixtureAssignment : AuthoredAssignment541 :=
  fun n => ((actualFrameGroundSeed.assignment n).1,(oldFixtureAssignment n).2)

theorem previousPayloadRows_ok : OlderResolvedRowFrame oldFixtureRows previousPayloadFixtureAssignment :=
  the_old_fixture_rows_are_closed_within_the_previous_frame

def previousPayloadFixtureArrow : TyTerm Nat :=
  .arrow (.var 1000) (.join (.var 5) (.var 13)) (.base .int) (.join .empty (.var 7))

def previousPayloadFixtureDecls : OlderBindingDeclarations := [(42,previousPayloadFixtureArrow)]

theorem the_old_written_payload_variable_matches_the_same_fixed_arrow_in_the_current_value_frame :
    OlderBindingProvenance previousPayloadFixtureDecls previousPayloadFixtureAssignment
      actualFrameGroundSeed.assignment := by
  intro e mem
  have eq : e = (42,previousPayloadFixtureArrow) := List.mem_singleton.mp mem
  cases eq
  have oldVal := older_fixture_arrows_describe_the_same_actual_fixed_values_without_writing_current_rows
    (42,realFirstOlderArrow) (List.Mem.tail _ (List.Mem.head _))
  change (fixedCaptureSeed.assignment 42).1 =
    realFirstOlderArrow.eval CommonNominalFullCarrier.model oldFixtureAssignment at oldVal
  change (fixedCaptureSeed.assignment 42).1 =
    realFirstOlderArrow.eval CommonNominalFullCarrier.model oldFixtureAssignment
  exact oldVal

def actualPreviousPayloadAnswer (od nd : Nat) : Option Answer :=
  answerOlderOriginWithoutPayloadTables (scrambledBaseSource actualNonliteralCapture)
    actualFrameGroundSeed previousPayloadFixtureDecls previousPayloadFixtureAssignment oldFixtureRows
    the_old_written_payload_variable_matches_the_same_fixed_arrow_in_the_current_value_frame
    previousPayloadRows_ok od nd 1 sharedFreeRowsQuery

theorem actual_old_and_new_written_variables_are_read_automatically_from_two_preserved_value_frames :
    actualPreviousPayloadAnswer 1 1 = some .refuted ∧
    actualPreviousPayloadAnswer 0 1 = none ∧ actualPreviousPayloadAnswer 1 0 = none := by decide

theorem the_payload_read_refutation_has_an_actual_original_fitting_counterexample :
    actualPreviousPayloadAnswer 1 1 = some .refuted ∧
    ∃ m, ScopedFit (scrambledBaseSource actualNonliteralCapture) actualFrameGroundSeed m ∧
      ¬ sourceQueryHolds sharedFreeRowsQuery m := by
  refine ⟨actual_old_and_new_written_variables_are_read_automatically_from_two_preserved_value_frames.1,?_⟩
  obtain ⟨m,fit,no⟩ := a_written_input_type_variable_can_use_one_certified_old_value_without_assigning_a_new_value.2
  have recovered : recoverBalancedWrittenCaptures (scrambledBaseSource actualNonliteralCapture).current.visible =
    some (realCapture.views ++ actualNonliteralCapture.views) := rfl
  exact ⟨m,(the_recovered_balanced_bundle_preserves_an_actual_old_fit_exactly recovered actualFrameGroundSeed m).mpr fit,no⟩

end Yulang.G21OriginalKind535.FixedEffect545
