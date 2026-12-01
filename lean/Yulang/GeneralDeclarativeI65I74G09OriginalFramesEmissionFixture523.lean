import Yulang.GeneralDeclarativeI65I74G09FromFramesEmitter523
import Yulang.GeneralDeclarativeI65I74G09OriginalFramesFixture523

set_option maxHeartbeats 61000000
set_option maxRecDepth 50000
set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522.Fixture
open ResidualScope508
open WholeMerge517

def emitG09ActualOriginalFrames523 (applied atEnd : Bool) : Option (List Nat × Bool) := do
  let batch ← g09RowsFromOriginalSiblingFrames523
  let rows := if applied then (applyNovelG09Rows523 g09SiblingProblem523 batch).state.retained else []
  let p := g09SiblingAt523 rows
  let (coords,receipt) ← produceOpenSignedReceipt519 p g09SiblingChecked523
    g09ScalarPositions522 g09Rel522 g09Permit522
  let (ids,report) ← emitG09FromOriginalSiblingFrames523 (g09OriginalSiblingFrames523 rows)
    g09SiblingOwner523 0 0 atEnd (g09SiblingReadCandidates523 rows)
    g09SiblingChecked523 g09ScalarPositions522 g09Rel522 coords g09Permit522 receipt
  pure (ids,Check408.matchesNoWrites report .ambiguous .ambiguous)

theorem the_actual_scoped_g09_emitter_after_b6_frame_replay_takes_neither_outputs_nor_claimed_ids523 :
    emitG09ActualOriginalFrames523 false true = none ∧
    emitG09ActualOriginalFrames523 true false = none ∧
    emitG09ActualOriginalFrames523 true true = some ([57,58,59],true) := by
  decide +kernel

end Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522.Fixture
