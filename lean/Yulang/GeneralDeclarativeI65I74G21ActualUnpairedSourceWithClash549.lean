import Yulang.GeneralDeclarativeI65I74G21RawOriginalPairObstruction549
import Yulang.GeneralDeclarativeI65I74G21ActualOneKnownHeadClash549

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16000
set_option maxHeartbeats 11000000
namespace Yulang.G21OriginalKind535.FixedEffect545
open GeneralDeclarativeI65 (State)
open Yulang.G21OriginalKind535.Actual.Cyclic537

def addUnpairedOriginalHalf (s : State) : State :=
  withWrittenViews s (secondRealCapture.before :: s.current.visible)

def actualRawPairScreenFixture (s : State) : Option Answer :=
  answerFromRawKnownPairOrFiniteRows s actualFrameGroundSeed oneHeadFixtureDecls
    previousPayloadFixtureAssignment hidePreviousOutputEffect
    older_output_alias_is_the_same_original_value_even_when_its_code_is_not_read_at_depth_zero
    removing_evidence_does_not_modify_the_actual_older_effect_assignment 0 0 1 sharedFreeRowsQuery

theorem an_unrelated_unpaired_half_does_not_hide_an_actual_original_pair_mismatch :
    let s := addUnpairedOriginalHalf (scrambledBaseSource actualSingleHeadClash)
    recoverBalancedWrittenCaptures s.current.visible = none ∧
    checkOriginalOneKnownEndpointObstruction s actualFrameGroundSeed previousPayloadFixtureAssignment oneHeadFixtureDecls 0 0 = none ∧
    actualRawPairScreenFixture s = some .noModel ∧
    ¬ ∃ m, ScopedFit s actualFrameGroundSeed m := by
  dsimp only
  refine ⟨rfl,rfl,rfl,?_⟩
  exact one_real_raw_original_pair_is_sufficient_even_if_other_visible_pairs_cannot_be_recovered
    (addUnpairedOriginalHalf (scrambledBaseSource actualSingleHeadClash)) actualFrameGroundSeed
    previousPayloadFixtureAssignment oneHeadFixtureDecls
    older_output_alias_is_the_same_original_value_even_when_its_code_is_not_read_at_depth_zero 0 0 rfl

theorem an_unpaired_half_itself_is_not_mistaken_for_a_witnessed_original_pair_mismatch :
    let s := addUnpairedOriginalHalf (scrambledBaseSource actualNonliteralCapture)
    recoverBalancedWrittenCaptures s.current.visible = none ∧
    checkAnyWrittenOldArrowObstruction s actualFrameGroundSeed previousPayloadFixtureAssignment oneHeadFixtureDecls 0 0 = false ∧
    actualRawPairScreenFixture s = none :=
  ⟨rfl,rfl,rfl⟩

end Yulang.G21OriginalKind535.FixedEffect545
