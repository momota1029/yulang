import Yulang.GeneralDeclarativeI65I74G09FrameCatalogue523
import Yulang.GeneralDeclarativeI65I74G09ObservedSiblingRealFixture523

set_option maxHeartbeats 58000000
set_option maxRecDepth 50000
set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522.Fixture
open ResidualScope508
open WholeMerge517
open RetainedFull445 (FullProblem liftProblem)

def g09OriginalSiblingFrames523 (rows : List (RetainedEquation g09SiblingState523)) :
    List (PhysicalOriginalFrame509 (g09SiblingAt523 rows)) :=
  let p := g09SiblingAt523 rows
  let owner := g09SiblingOwnerSelected523 p rfl
  let sibling := g09SiblingWriterSelected523 p rfl
  [⟨g09SiblingOwner523,⟨g09SiblingOwnerFrame523,owner.tape,owner.picked,owner.origin,
    owner.ordinal,owner.node.checked,fun _ _ => rfl⟩⟩,
   ⟨g09SiblingWriter523,⟨g09SiblingWriterFrame523,sibling.tape,sibling.picked,sibling.origin,
    sibling.ordinal,sibling.node.checked,fun _ _ => rfl⟩⟩]

def g09RowsFromOriginalSiblingFrames523 : Option (List (RetainedEquation g09SiblingState523)) := do
  let actual ← realizeG09PhysicalFrameTable523 (g09OriginalSiblingFrames523 [])
  let wire ← produceG09ObservedSiblingPass523 actual g09SiblingOwner523 0 0
  readG09SiblingRows523 (readOriginalEventTable509 actual) g09SiblingOwner523 0 0 wire

theorem b6_from_original_frames_reconstructs_the_real_sibling_write_without_a_preloaded_event523 :
    (g09RowsFromOriginalSiblingFrames523.map fun rows =>
      eqG09WriteSequence523 (rows.map decodeRowWrite509) [g09ExactSiblingWrite523]) = some true := by
  decide +kernel

def runG09OriginalSiblingFrames523 (applied atEnd : Bool) : Option Bool := do
  let batch ← g09RowsFromOriginalSiblingFrames523
  let rows := if applied then (applyNovelG09Rows523 g09SiblingProblem523 batch).state.retained else []
  let p := g09SiblingAt523 rows
  let (coords,receipt) ← produceOpenSignedReceipt519 p g09SiblingChecked523
    g09ScalarPositions522 g09Rel522 g09Permit522
  pure (checkG09FromOriginalSiblingFrames523 (g09OriginalSiblingFrames523 rows) g09SiblingOwner523 0 0 atEnd
    (g09SiblingReadCandidates523 rows) g09SiblingChecked523 g09ScalarPositions522
    g09Rel522 coords g09Permit522 receipt [57,58,59] X6Ambiguous417.report417)

theorem original_frames_and_the_live_atlas_suffice_for_the_real_scoped_ambiguity_without_sibling_outputs_as_inputs523 :
    runG09OriginalSiblingFrames523 false true = some false ∧
    runG09OriginalSiblingFrames523 true false = some false ∧
    runG09OriginalSiblingFrames523 true true = some true := by
  decide +kernel

private def g09NoSiblingAtlas523 : I72.State := ⟨g09SiblingCore523,⟨fun _ _ _ _ => none⟩⟩
private def g09NoAtlasProblem523 : FullProblem := liftProblem ⟨g09NoSiblingAtlas523,g09SiblingFocus523⟩
private def g09NoAtlasOriginalFrames523 : List (PhysicalOriginalFrame509 g09NoAtlasProblem523) :=
  let owner := g09SiblingOwnerSelected523 g09SiblingProblem523 rfl
  let sibling := g09SiblingWriterSelected523 g09SiblingProblem523 rfl
  [⟨g09SiblingOwner523,⟨g09SiblingOwnerFrame523,owner.tape,owner.picked,owner.origin,
    owner.ordinal,owner.node.checked,fun _ _ => rfl⟩⟩,
   ⟨g09SiblingWriter523,⟨g09SiblingWriterFrame523,sibling.tape,sibling.picked,sibling.origin,
    sibling.ordinal,sibling.node.checked,fun _ _ => rfl⟩⟩]

theorem a_missing_original_b6_stops_realization_instead_of_becoming_a_quiet_empty_sibling_pass523 :
    (realizeG09PhysicalFrameTable523 g09NoAtlasOriginalFrames523).isSome = false ∧
    (realizeG09PhysicalFrameTable523 (g09NoAtlasOriginalFrames523.take 1)).isSome = true := by
  decide +kernel

end Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522.Fixture
