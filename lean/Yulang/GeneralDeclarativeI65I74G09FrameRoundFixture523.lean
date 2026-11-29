import Yulang.GeneralDeclarativeI65I74G09FrameBatchRound523
import Yulang.GeneralDeclarativeI65I74G09OriginalFramesEmissionFixture523

set_option maxHeartbeats 61000000
set_option maxRecDepth 50000
set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522.Fixture
open ResidualScope508

def runG09OriginalFrameRoundTrip523 : Option (Nat × Nat × Bool) := do
  let before := g09OriginalSiblingFrames523 []
  let initial ← collectG09OriginalFrameBatch523 before g09SiblingOwner523 0 0
  let added := novelG09Rows523 g09SiblingProblem523 initial
  let after := retargetG09PhysicalFrameTable523 added before
  let second ← collectG09OriginalFrameBatch523 after g09SiblingOwner523 0 0
  let p := applyNovelG09Rows523 g09SiblingProblem523 initial
  pure (added.length,(novelG09Rows523 p second).length,
    eqG09WriteSequence523 (initial.map decodeRowWrite509) (second.map decodeRowWrite509))

theorem the_real_authored_frame_batch_is_recomputed_with_exactly_one_then_zero_new_writes523 :
    runG09OriginalFrameRoundTrip523 = some (1,0,true) := by
  decide +kernel

end Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522.Fixture
