import Yulang.GeneralDeclarativeI65I74G10G09Compatibility524
import Yulang.GeneralDeclarativeI65I74G09ThreeSourceFixture522

set_option maxHeartbeats 42000000
namespace Yulang.GeneralDeclarativeI65.I72.OriginalElection524.Fixture

open MergedAmbiguity522 MergedAmbiguity522.Fixture
open CandidateTape485
open WholeMerge517

def runG10OnActualSharedSource524 (reverse target skip : Bool) : Option (Option Seat524) := do
  let (coords,receipt) ← g09ThreeSigned522 reverse target
  pure (signedOriginalSeat524 (g09ThreeRead522 reverse target skip) (g09Checked522 reverse)
    g09Positions522 g09Rel522 coords g09Permit522 receipt)

theorem real_three_way_original_source_matches_still_refuse_a_g10_winner_for_either_output_target524 :
    ExactG10MatchIds524 (g09ThreeRead522 false false) = some [57,58,59] ∧
    ExactG10MatchIds524 (g09ThreeRead522 false true) = some [57,58,59] ∧
    ExactG10MatchIds524 (g09ThreeRead522 true false) = some [59,58,57] ∧
    ExactG10MatchIds524 (g09ThreeRead522 true true) = some [59,58,57] ∧
    ∀ rev target, runG10OnActualSharedSource524 rev target false = some none := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro rev target
  cases rev <;> cases target <;> decide +kernel

theorem omitting_the_actual_grouped_or_rigid_match_neither_makes_one_nor_any_fake_g10_diagnostic524 :
    ExactG10MatchIds524 (g09ThreeRead522 false false true) = none ∧
    runG10OnActualSharedSource524 false false true = some none ∧
    runG09Triplet522 false false .stableFileEnd [57,58,59] X6Ambiguous417.report417 true = false := by
  decide +kernel

end Yulang.GeneralDeclarativeI65.I72.OriginalElection524.Fixture
