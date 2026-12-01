import Yulang.GeneralDeclarativeI65I74G21OneKnownHeadAndFiniteRows549
import Yulang.GeneralDeclarativeI65I74G21ActualHeadClashWithMissingOldRows549

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16000
set_option maxHeartbeats 11000000
namespace Yulang.G21OriginalKind535.FixedEffect545
open Core.PresenceGeneration (TyTerm)
open GeneralDeclarativeI65 (State)
open Yulang.G21OriginalKind535.Actual.Cyclic537

def oneHeadFixtureOlderArrow : TyTerm Nat :=
  .arrow (.base .int) (.join (.var 5) (.var 13)) (.var 1000) (.join .empty (.var 7))

def oneHeadFixtureDecls : OlderBindingDeclarations := [(42,oneHeadFixtureOlderArrow)]

theorem older_output_alias_is_the_same_original_value_even_when_its_code_is_not_read_at_depth_zero :
    OlderBindingProvenance oneHeadFixtureDecls previousPayloadFixtureAssignment actualFrameGroundSeed.assignment := by
  intro x mem
  have ex : x = (42,oneHeadFixtureOlderArrow) := List.mem_singleton.mp mem
  cases ex
  have base := the_old_written_payload_variable_matches_the_same_fixed_arrow_in_the_current_value_frame
     (42,previousPayloadFixtureArrow) (List.Mem.head _)
  exact base

def actualSingleHeadClash : CapturedArrow :=
  {actualSecondCompatibleCapture with domain := .pair (.base .int) (.base .int), codomain := .var 1000}

def oldSingleHeadQueryAtZero (s : State) : Option Answer :=
  answerFromOneKnownHeadOrFiniteRows s actualFrameGroundSeed oneHeadFixtureDecls
    previousPayloadFixtureAssignment hidePreviousOutputEffect
    older_output_alias_is_the_same_original_value_even_when_its_code_is_not_read_at_depth_zero
    removing_evidence_does_not_modify_the_actual_older_effect_assignment 0 0 1 sharedFreeRowsQuery

theorem original_input_mismatch_is_detected_while_both_outputs_and_one_real_effect_are_unreadable :
    olderNamedHeads oneHeadFixtureDecls (finiteCodesFromActualValues 0 previousPayloadFixtureAssignment) 42 = none ∧
    readFrameGroundPayload (finiteCodesFromActualValues 0 actualFrameGroundSeed.assignment) actualSingleHeadClash.codomain = none ∧
    checkOriginalOlderEndpointObstruction (scrambledBaseSource actualSingleHeadClash) actualFrameGroundSeed
      previousPayloadFixtureAssignment oneHeadFixtureDecls 0 0 = some false ∧
    oldSingleHeadQueryAtZero (scrambledBaseSource actualSingleHeadClash) = some .noModel ∧
    ¬ ∃ m, ScopedFit (scrambledBaseSource actualSingleHeadClash) actualFrameGroundSeed m := by
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  exact checking_either_known_endpoint_finds_only_real_obstructions_in_the_original_visible_views
    (scrambledBaseSource actualSingleHeadClash) actualFrameGroundSeed previousPayloadFixtureAssignment oneHeadFixtureDecls
    older_output_alias_is_the_same_original_value_even_when_its_code_is_not_read_at_depth_zero 0 0 rfl

theorem the_same_missing_outputs_with_no_witnessed_input_disagreement_do_not_produce_a_rejection :
    oldSingleHeadQueryAtZero (scrambledBaseSource actualNonliteralCapture) = none ∧
      ∃ m, ScopedFit (scrambledBaseSource actualNonliteralCapture) actualFrameGroundSeed m := by
  obtain ⟨m,fit,_⟩ := the_payload_read_refutation_has_an_actual_original_fitting_counterexample.2
  exact ⟨rfl,m,fit⟩

end Yulang.G21OriginalKind535.FixedEffect545
